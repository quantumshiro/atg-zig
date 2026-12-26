import AtgCheck.TileBudget
import AtgCheck.VolumeFloor

/-! The two-error theorem for arbitrary nonempty alphabets, including
singleton and colocated supports. -/
noncomputable section
namespace AtgCheck.Barrier
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {E K : Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E] [RCLike K]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma binary (b : Bundle E) (y : b.Index) : b.Y K y = 0 ∨ b.Y K y = 1 := by
  rw [b.Y_apply]
  split <;> simp

theorem sharp_bound (flat : AdmitsRationalPrice E) (s : Finset E)
    (b : Bundle E) (on : b.On s) (Z L G : b.Index → K) (α β : ℝ)
    (h : Split (b.Y K) Z L G α β) :
    Z ≠ 0 ∧ (1-α-β) * (b.charge W - P (tensorObj b.layout Z)) ≤
      α * excess b L + β * excess b G + W s * entropy α β := by
  let := Volume.volume_bound
  refine ⟨nonzero h (b.Y_ne _) (binary _),?_⟩
  obtain ⟨ha,hb⟩ := fractions h
  obtain ⟨m,B,Q,pos,be,ht⟩ := validated h (b.Y_ne _) (binary _)
  apply le_of_forall_pos_le_add
  intro ε he
  have hw := W_nonneg s
  have den : 0 < W s + 1 := by positivity
  let δ := ε / (W s+1)
  have hd : 0 < δ := div_pos he den
  obtain ⟨l,hl,hlen⟩ := lengths α β ha hb h.pos.le hd
  have lim : W s * δ ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
      (mul_div_cancel₀ _ den.ne')
  have bill := pay flat on h ht pos be hl
  dsimp only at bill
  linarith only [lim,bill,mul_le_mul_of_nonneg_left hlen hw]

theorem parity (flat : AdmitsRationalPrice E) (b : Bundle E) (Z : b.Index → K)
    (h : ∀ i, Grid 2 1 (b.Y K i - Z i)) :
    Z ≠ 0 ∧ b.charge W ≤ P (tensorObj b.layout Z) := by
  have split : Split (b.Y K) Z 0 (b.Y K - Z) 0 0 := by
    have hz (i) : Grid 2 (-(0:ℤ)) (Z i) := by
      have y : Grid 2 0 (b.Y K i) := by
        rcases binary b i (K := K) with e|e
        · rw [e]; exact Grid.zero
        rw [e]; exact Grid.one
      have v := y.sub ((h i).weaken (by norm_num [Valid]) (by decide : (0:ℤ) ≤ 1))
      simpa using v
    exact ⟨by abel, by simp [fro_norm], .inr ⟨2,0,1,by norm_num [Valid],one_ne_zero,hz,h,by simp⟩,
      by norm_num⟩
  simpa [entropy,entr] using sharp_bound flat b.sites b b.on_sites _ _ _ _ _ split

theorem sharp (flat : AdmitsRationalPrice E) : Sharp K E where
  bound := sharp_bound flat
  geometry s b hb := geometry b (High.basics.all K E) flat s hb
  parity := parity flat
  trace_bound s b hb Z L G α β h := by
    obtain ⟨hl,hg⟩ := fractions h
    obtain ⟨star,_,o,_,limit⟩ := geometry b (High.basics.all K E) flat s hb
    have z := (sharp_bound flat s b hb Z L G α β h).2
    rw [add_mul, add_mul, mul_assoc α, mul_assoc β]
    exact z.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left ((star L o).trans limit) hl)
      (mul_le_mul_of_nonneg_left ((star G o).trans limit) hg))
      (mul_le_mul_of_nonneg_left (entropy_bound _ _ hl hg (by linarith only [h.pos]))
        (W_nonneg _)))

theorem barrier : Copy.Barrier where
  sharp _ _ _ _ _ _ _ _ _ := sharp
  entropy_bound := entropy_bound

end AtgCheck.Barrier
