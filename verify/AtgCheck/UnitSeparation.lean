import AtgCheck.MenuPoint
import OAI.NumberTheory.HeckeWeil.T.Exact.Laws

/-! A nonzero modular point on any finite set with two distinct sites.
For number fields we pull back a planar price. Otherwise every dual
vector is admissible and the two-site slice gives a rank obstruction. -/
noncomputable section
namespace AtgCheck.MenuPoint
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter
open scoped Classical Pointwise

variable {K S A : Type} [Field K] [Fintype S] [Nontrivial S] [Fintype A]

private lemma slice_bound (hK : ¬ NumberField K) {c : ℝ}
    (W : Finset ((S → A) → K)) (pieces : ∀ w ∈ W, (Layout.shared id A).Pure w)
    (test : ∀ f : (S → A) → K, (∀ x, ShortEntry c (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * shared S A K x = 0) :
    Fintype.card A ≤ W.card := by
  obtain ⟨s,t,hst⟩ := exists_pair_ne S
  choose g hg eq using fun w : W => (pieces w.val w.property).factor_all
  let v : A → W → K := fun a w => g w s (fun _ => a)
  by_contra! h
  have dep : ¬ LinearIndependent K v := by
    intro lin
    have le := lin.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at le
    exact h.not_ge le
  obtain ⟨d,hd,b,hb⟩ := Fintype.not_linearIndependent_iff.mp dep
  let path (a : A) (u : S) := if u = s then a else b
  let dual (x : S → A) := ∑ a, if path a = x then d a else 0
  have eval (w : (S → A) → K) : ∑ x, dual x * w x = ∑ a, d a * w (path a) := by
    simp only [dual, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  have vanish (w : W) : ∑ x, dual x * w.val x = 0 := by
    let tail := ∏ u ∈ Finset.univ.erase s, g w u (fun _ => b)
    have row (a : A) : w.val (path a) = v a w * tail := by
      rw [eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      congr 1
      · apply hg w s
        intro u hu
        simp [path,show u = s from (show s = id u from hu).symm]
      · apply Finset.prod_congr rfl
        intro u hu
        apply hg w u
        intro i hi
        have e : u = i := hi
        subst i
        simp [path,(Finset.mem_erase.mp hu).1]
    rw [eval]
    simp_rw [row,← mul_assoc,← Finset.sum_mul]
    have e : (∑ a, d a * v a w) = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hd w
    rw [e,zero_mul]
  have val (a : A) : shared S A K (path a) = if a = b then 1 else 0 := by
    by_cases e : a = b
    · simp [shared,path,e]
    · have ne : ¬ ∀ i j, path a i = path a j := by
        intro hall
        exact e (by simpa [path,hst.symm] using hall s t)
      simp [shared,ne,e]
  have ht := test dual (fun _ field => (hK field).elim) (fun w hw => vanish ⟨w,hw⟩)
  rw [eval] at ht
  exact hb (by simpa [val] using ht)

omit [Nontrivial S] [Fintype S] in
private lemma unit_words {A : Alpha K S} (h : A ⊆ Packets {1}) {n : ℕ}
    {x : Obj K S} (hx : x ∈ Words A n) : (1 : Obj K S).Res x := by
  obtain ⟨I,_,l,f,_,mem,_,rfl⟩ := hx
  have each (i : I) : (1 : Obj K S).Res (f i) := by
    obtain ⟨y,hy,r⟩ := h (mem i)
    change y ∈ ({1} : Set (Obj K S)) ^ l i at hy
    rw [Set.singleton_pow,one_pow] at hy
    rwa [show (1 : Obj K S) = y from (show y = 1 from hy).symm]
  simpa using Obj.Res.prod (s := Finset.univ) (fun i _ => each i)

private lemma no_coin (hK : ¬ NumberField K) : ¬ BelowMod (coin K S) 1 := by
  intro h
  have tx := (show AsymptoticOrder {coin K S} {1} from h).buy (Set.mem_singleton _)
  obtain ⟨A,_,sub,ev⟩ := tx 0 (1/2) (by norm_num)
  obtain ⟨n,hn,hpos⟩ := (ev.and (eventually_gt_atTop 0)).exists
  rw [coin,Raw.label_pow] at hn
  obtain ⟨W,hW,mem,kill⟩ := hn _ (Layout.shared id (Fin n → Fin 2))
    (shared S (Fin n → Fin 2) K) rfl
  have pieces (w) (hw : w ∈ W) : (Layout.shared id (Fin n → Fin 2)).Pure w := by
    have hr := unit_words sub (mem w hw)
    rw [← Raw.one_obj, Obj.res_obj] at hr
    exact ((Raw.one K S).lay.pure_const 1).res hr
  have size := slice_bound hK W pieces kill
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at size
  have bound : (2:ℝ)^n ≤ 2^((1/2:ℝ)*n) := le_trans (by exact_mod_cast size) hW
  rw [← Real.rpow_natCast] at bound
  have : 0 < (n:ℝ) := by exact_mod_cast hpos
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (show 1/2*(n:ℝ) < n by linarith)).not_ge bound

theorem positive (K S : Type) [Field K] [Finite S] [Nontrivial S] :
    ∃ p : Price K S, 0 < p.width id := by
  by_cases hK : NumberField K
  · let := Laws.hwAssembled
    obtain ⟨p,hp⟩ := Laws.plane K
    obtain ⟨s,t,hs⟩ := exists_pair_ne S
    obtain ⟨a,b,hab⟩ := exists_pair_ne Plane
    let f (u : S) := if u = s then a else b
    refine ⟨p.pull f, lt_of_lt_of_le ?_ ((p.pull f).d_width id s t)⟩
    simpa [Price.d_pull,hp,f,hs.symm] using (dist_pos.mpr hab)
  · let := Fintype.ofFinite S
    by_contra! all
    apply no_coin (S := S) hK
    exact AsymptoticOrder.of_prices {coin K S} {1} (Set.finite_singleton _)
      (Live.singleton coin_ne) (Set.finite_singleton _) (Live.singleton one_ne_zero)
      (by rintro p _ rfl; exact ⟨1,rfl,by rw [p.one]; exact all p⟩)

theorem exists_modular (K S : Type) [Field K] [Finite S] [Nontrivial S] :
    ∃ φ : Point K S, φ.Modular := by
  obtain ⟨p,h⟩ := positive K S
  let q := Full.normalized p h
  have hq := Full.norm_width p h
  exact ⟨⟨q.ρ, Full.isPoint q hq⟩, fun _ _ h => price_modular q h⟩

end AtgCheck.MenuPoint
