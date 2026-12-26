import AtgCheck.Stamped

/-! Restrict a reader to a set of words of fixed composition. Their
common price is the sum of the individual prices along any such word. -/
noncomputable section
namespace AtgCheck.Readable
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Filter Finset
variable {K S X A J I C : Type} [Field K]

variable [Finite X] [Fintype J] [Nonempty J]

omit [Finite X] [Fintype J] [Nonempty J] in
lemma subset_read {t : J → X → K} {L : Layout S X} {s : S} (read : Reads L t s)
    {e : I → J} (inj : Function.Injective e) : Reads L (fun i => t (e i)) s :=
  fun _ _ _ _ hx hy rel => inj (read _ _ _ _ hx hy rel)

lemma subsum [Fintype I] (p : Price K S) (L : Layout S X) (t : J → X → K)
    (s : S) (read : Reads L t s) {e : I → J} (inj : Function.Injective e) :
    p (Raw.of L (∑ i, t (e i))).obj ≤ p (Raw.of L (∑ j, t j)).obj := by
  obtain ⟨d,localD,good⟩ := read.decode
  let mask (x : X) := if d x ∈ Set.range e then (1:K) else 0
  have pure : L.Pure mask := (show L.At s mask from
    fun x y h => by simp only [mask,localD x y h]).pure
  apply p.res
  rw [Obj.res_obj]
  have h := Layout.res_mul (∑ j, t j) pure
  have eq : (fun x => (∑ j, t j) x * mask x) = ∑ i, t (e i) := by
    funext x
    simp only [Finset.sum_apply]
    rw [sum_eq_single_of_mem (d x) (mem_univ _) (fun j _ ne =>
      Classical.byContradiction fun hn => ne (good j x hn).symm)]
    by_cases hit : d x ∈ Set.range e
    · obtain ⟨i,hi⟩ := hit
      rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ ne =>
        Classical.byContradiction fun hn => ne (inj ((good (e k) x hn).symm.trans hi.symm)))]
      simp [mask,← hi]
    have zero : ∀ i ∈ univ, t (e i) x = 0 :=
      fun i _ => Classical.byContradiction fun h => hit ⟨i,(good _ _ h).symm⟩
    simp only [mask,if_neg hit,sum_eq_zero zero,mul_zero]
  rw [eq] at h
  exact h

variable {n : ℕ}

def word (t : J → X → K) (f : Fin n → J) : (Fin n → X) → K :=
  tpi fun i => t (f i)

omit [Finite X] [Nonempty J] in
lemma word_sum (t : J → X → K) (n : ℕ) :
    (∑ f : Fin n → J, word t f) = tpow (∑ j, t j) n := by
  funext x
  simp only [Finset.sum_apply,Fintype.prod_sum,word,tpi_apply]

omit [Finite X] [Fintype J] [Nonempty J] in
lemma word_read {L : Layout S X} {t : J → X → K} {s : S}
    (read : Reads L t s) (n : ℕ) : Reads (L.pow n) (fun f => word t f) s := by
  intro j k x y hx hy rel
  funext i
  simp only [word,tpi_apply] at hx hy
  exact read _ _ _ _ (prod_ne_zero_iff.mp hx i (mem_univ _))
    (prod_ne_zero_iff.mp hy i (mem_univ _)) (rel i)

omit [Fintype J] [Nonempty J] in
lemma cost (p : Price K S) (L : Layout S X) (t : J → X → K)
    (nonzero : ∀ j, t j ≠ 0) (f : Fin n → J) :
    word t f ≠ 0 ∧
      p (Raw.of (L.pow n) (word t f)).obj = ∑ i, p (Raw.of L (t (f i))).obj := by
  have eq : (Raw.of (L.pow n) (word t f)).obj = ∏ i, (Raw.of L (t (f i))).obj :=
    Raw.pi_obj (fun i => Raw.of L (t (f i)))
  have live : ∀ i ∈ univ, (Raw.of L (t (f i))).obj ≠ 0 :=
    fun i _ => Raw.obj_ne.mpr (nonzero _)
  exact ⟨Raw.obj_ne.mp (eq ▸ prod_ne_zero_iff.mpr live :
    (Raw.of (L.pow n) (word t f)).obj ≠ 0), eq ▸ p.prod _ _ live⟩

variable [Infinite K] [Finite A] [Nonempty A]

theorem type_cost (p : Price K S) (L : Layout S X) (t : J → X → K) (a : A → S)
    (read : ∀ i, Reads L t (a i)) (nonzero : ∀ j, t j ≠ 0) (f : Fin n → J) :
    (∑ i, p (Raw.of L (t (f i))).obj) + p.width a * bits {g // wordType g = wordType f} ≤
      n * p (Raw.of L (∑ j, t j)).obj := by
  let C := {g // wordType g = wordType f}
  have : Nonempty C := ⟨⟨f,rfl⟩⟩
  let u (g : C) := word t g.val
  have val (g : C) :
      (∑ i, p (Raw.of L (t (f i))).obj) ≤ p (Raw.of (L.pow n) (u g)).obj := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property.symm
    rw [(cost p L t nonzero g.val).2]
    exact (Fintype.sum_equiv e _ _ fun i => by rw [he]).le
  have rd (i : A) := word_read (read i) n
  have h := common p (L.pow n) u a
    (fun i => subset_read (rd i) (Subtype.val_injective : Function.Injective (Subtype.val : C → _)))
    (fun g => (cost p L t nonzero g.val).1) _ val
  apply h.trans
  apply (subsum p _ _ _ (rd Classical.ofNonempty)
    (Subtype.val_injective : Function.Injective (Subtype.val : C → _))).trans
  rw [word_sum]
  have eq : (Raw.of (L.pow n) (tpow (∑ j, t j) n)).obj = ∏ _ : Fin n, (Raw.of L (∑ j, t j)).obj :=
    Raw.pi_obj (fun _ : Fin n => Raw.of L (∑ j, t j))
  rw [eq]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    p.prod_le univ (fun _ : Fin n => (Raw.of L (∑ j, t j)).obj)

end AtgCheck.Readable
