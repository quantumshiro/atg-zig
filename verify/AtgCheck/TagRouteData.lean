import AtgCheck.TagRoutePolicy

/-! The input phase. Data demands receive exactly w bits each. On successful ticks the mean distance is at most three halves, and the fallback covers all remaining cases. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Settings
open Tests
variable [NeZero l] {P : Params} {D : Settings} {A : Layout P.M n N k l}

variable {p : Ledger (Item n N k)}

def execute (T : Policy D A) (b : ℕ) (R : Phase (Item n N k)) :=
  R.execute P.atom n D.m D.w D.H D.L
    (fun j => D.cheap P (R.time D.m j)) (fun j => act T (b*D.m+j) (R.time D.m j))

def input (D : Settings) : Phase (Item n N k) :=
  ⟨1,0,Sum.elim (fun _ => D.w) (fun _ => 0),1,0⟩

lemma input_time (D : Settings) (m j : ℕ) :
    (D.input (n:=n) (N:=N) (k:=k)).time m j = 1 := by simp [input,Phase.time]

lemma input_rate (D : Settings) (h : 0 < D.w) :
    (D.input (n:=n) (N:=N) (k:=k)).rate D.w = injectData := by
  ext i
  cases i <;> simp [input,Phase.rate,Ledger.scaled,injectData,
    div_self (show (D.w:ℝ) ≠ 0 by positivity)]

lemma input_exact (D : Settings) (h : 0 < D.m) (i : Item n N k) :
    ∑ j ∈ range D.m, D.input.send D.m j i = D.input.source i := by
  simpa [input,Phase.send] using Mesh.release (D.input.source i) h

lemma Good.input_fits (h : D.Good A) :
    (D.input (n:=n) (N:=N) (k:=k)).Fits D.m D.w D.H (D.stop/2) := by
  refine ⟨by simp [input],by simp [input],?_,by simp [input],?_⟩
  · rintro (_|_)
    · simpa [input] using Nat.mul_le_mul_left D.w h.cap
    exact Nat.zero_le _
  intro j _
  rw [input_time]
  exact ⟨by linarith [D.unit],le_rfl⟩

variable [NeZero n] [NeZero N] [NeZero k]

omit [NeZero n] [NeZero k] in
lemma Good.excess_le (h : D.Good A) (hs : 0 < s) (a : D.cheap P s p) :
    P.excess s (p.proposal P.atom D.w s) ≤ 1/2 :=
  low h.reg (Box.feasible P.atom hs (p.nn _)) h.grid h.excess a

theorem Good.data (h : D.Good A) (T : Policy D A) (hp : p.capped D.w D.H) :
    (execute T 0 D.input p).capped D.w D.H ∧
    (execute T 0 D.input p).score P.atom n D.w 1 ≤ p.score P.atom n D.w 1 + 2 := by
  have d : Phase.Work D.input P.atom n D.m D.w D.H D.L (D.stop/2) D.γ (1/2)
      (fun j => D.cheap P ((D.input (n:=n) (N:=N) (k:=k)).time D.m j))
      (fun j => act T (0*D.m+j) ((D.input (n:=n) (N:=N) (k:=k)).time D.m j)) (fun _ => 3/2) := by
    refine ⟨h.input_fits,h.reg,h.fuel,h.decrease.le,half_pos D.pos,h.outer,?_,?_,?_⟩
    · intro j _
      rw [input_time]
      exact h.reduces T _ D.unit le_rfl
    · intro _ _
      exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    intro j _ y _ a
    rw [input_time] at a ⊢
    have e := h.excess_le zero_lt_one a
    rw [Params.excess,if_pos rfl] at e
    dsimp only
    rw [input_rate D h.mesh.width,mean_eq]
    change mean _ - 0*_ ≤ _
    rw [zero_mul,sub_zero]
    linarith only [(max_le_iff.mp e).2]
  obtain ⟨a,b⟩ := d.result hp
  refine ⟨a,?_⟩
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr h.mesh.steps.ne')] at b
  change (execute T 0 D.input p).score P.atom n D.w (1+0) ≤
    p.score P.atom n D.w 1 + 3/2 + 1/2 at b
  rw [add_zero] at b
  linarith

end Settings

end AtgCheck.TagRoute
