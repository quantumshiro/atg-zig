import AtgCheck.ZigGroupProduct

/-! Success holds precisely for valid groups whose per-group
products all fit, given an allocation grant. The full tensor size
need not fit a machine word. -/
namespace AtgCheck.Zig
open Kernels

namespace Group
variable {p n : ℕ} {v : ℕ → ℕ} {ds gs : List ℕ} {ys : Buffer ℕ}

def Within (p n : ℕ) (v : ℕ → ℕ) : Prop := ∀ j < n, Fits p (v j)

theorem scan_success (hv : Within p n v) :
    scan p n v ds gs = .ok ys ↔
      ValidGroups n ds gs ∧ Within p n (values v ds gs) ∧ ys = table n (values v ds gs) := by
  induction ds generalizing v gs with
  | nil =>
    cases gs with
    | nil =>
      have e : values v [] [] = v := by funext j; simp [values,product]
      simp [scan,ValidGroups,e,hv,eq_comm]
    | cons => simp [scan,ValidGroups]
  | cons d ds ih =>
    cases gs with
    | nil => simp [scan,ValidGroups]
    | cons g gs =>
      rw [scan,step,valid_cons,adjust]
      by_cases hg : g < n
      · rw [if_pos hg]
        by_cases hd : d = 0
        · simp [hd,err_bind]
        rw [if_neg hd]
        by_cases hx : v g * d < 2^p
        · have hv' : Within p n (pushed v g d) := by
            intro j hj
            by_cases e : j = g
            · simpa [pushed,e,Fits] using hx
            simpa [pushed,e] using hv j hj
          simp only [if_pos hx,ok_bind,ih hv',hg,Nat.pos_of_ne_zero hd,true_and]
        rw [if_neg hx,err_bind]
        refine ⟨fun e => (nomatch e),?_⟩
        rintro ⟨⟨_,_,h⟩,w,_⟩
        have t : Fits p (pushed v g d g) := (grows h _ g).trans_lt (w g hg)
        exact (hx (by simpa [pushed,Fits] using t)).elim
      simp [hg,err_bind]

theorem success (hp : 0 < p) (a : Bool) :
    result p a ds gs n = .ok ys ↔
      a = true ∧ ValidGroups n ds gs ∧ Within p n (product ds gs) ∧
        ys = table n (product ds gs) := by
  have hv : Within p n (fun _ => 1) := fun _ _ =>
    one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne'
  by_cases shape : ds.length = gs.length
  · have e : values (fun _ => 1) ds gs = product ds gs := by funext j; simp [values]
    cases a <;> simp [result,shape,scan_success hv,e]
  simp [result,shape,ValidGroups]

def Correct (fnc : Fn Kernels.Group .buffer) : Prop :=
  ∀ p fuel f (a : Bool) (ds gs : List ℕ) (n : ℕ), 0 < p →
    let out := fnc.run p fuel f (a,ds,gs,n,())
    out = ((a,ds,gs,n,()),result p a ds gs n) ∧
    ∀ ys, out.2 = .ok ys ↔ a = true ∧ ValidGroups n ds gs ∧
      Within p n (product ds gs) ∧ ys = table n (product ds gs) ∧
      (∏ i ∈ Finset.range n, product ds gs i) = ds.prod

theorem correct : Correct groupedShape := by
  intro p fuel f a ds gs n hp
  rw [execute hp]
  refine ⟨rfl,fun ys => ?_⟩
  change result p a ds gs n = .ok ys ↔ _
  rw [success hp]
  exact ⟨fun ⟨e,h,w,t⟩ => ⟨e,h,w,t,total h⟩,fun ⟨e,h,w,t,_⟩ => ⟨e,h,w,t⟩⟩

end Group
end AtgCheck.Zig
