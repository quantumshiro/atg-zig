import AtgCheck.Poles

/-! Interpolate a whole family of grouped legs with one common coin. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {I S U E K : Type} {D : I → Type}

namespace Plot
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype S] [Fintype U]
    (p : Plot S U E)
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem interpolate (K : Type) [RCLike K] (u₀ : U)
    {m : Mode} (hm : Valid m) (R ε : ℝ) (hε : 0 < ε) :
    ∃ C n₀ : ℕ, ∀ n ≥ n₀, ∀ (I : Type) [Fintype I] (D : I → Type)
      [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)],
      (∑ i, bits (D i)) ≤ R*n → ∀ (o : I → S) (b b' : Word D → K)
      [Nonempty (Codes b)] (M : ℝ), Uniform p.base (tensorObj (legs D (p.x ∘ o)) b') M →
      ∀ (q h : ℕ), Near m ((q+C)*n) h b b' →
      ∃ r : Bundle E, Returned p.terminals (C*n) r ∧
      ∃ y : Rep U o D × r.Index → K,
        Cost W p.terminals (tensorObj ((legs (Packet o D) p.z).prod r.layout) y)
          (p.H*W p.V*bits (Codes b) + M + ε*n + r.charge W) ∧
        Near m (q*n) h (tmul (duplicate o u₀ b) (r.Y K)) y := by
  obtain ⟨C,n₀,build⟩ := (Motion.moves K E).interpolate p.terminals (U × S)
    (Fintype.card U * R) ε hε
  refine ⟨C,n₀,?_⟩
  intro n hn I _ D _ _ load o b b' _ M uniform q h near
  have len : (∑ j : U × S, bits (Packet o D j)) ≤ Fintype.card U * R * n := by
    rw [total_bits,mul_assoc]
    exact mul_le_mul_of_nonneg_left load (Nat.cast_nonneg _)
  let c (e : Bool) := if e then 2*M else 2*p.H*W p.V*bits (Codes b)
  let μ (_ : Bool) : ℝ := 1/2
  let t (_ : U × S) := ∑ e : Bool, if e then μ e else 0
  let z (j : U × S) := (1-t j) • p.remote j.1 + t j • ((2:ℝ) • p.x j.2)
  have pos : z = p.z := by
    funext j
    have ht : t j = 1/2 := by simp [t,μ]
    rw [show z j = (1-t j) • p.remote j.1 + t j • ((2:ℝ) • p.x j.2) from rfl,ht]
    exact p.midpoint j
  have places (j : U × S) :
      p.remote j.1 ∈ p.terminals ∧ (2:ℝ) • p.x j.2 ∈ p.terminals ∧ z j ∈ p.terminals :=
    ⟨p.remote_sub (Finset.mem_image_of_mem _ (Finset.mem_univ j.1)),
      p.double_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j.2)),pos.symm ▸ p.z_mem j⟩
  obtain ⟨r,hr,f,mass,eq,fee⟩ := build n hn (Packet o D) len Bool (fun e _ => e)
    μ c (by intro; unfold μ; norm_num) (by norm_num [μ]) (fun j => p.remote j.1)
      (fun j => (2:ℝ) • p.x j.2) places
  let input (e : Bool) := if e then duplicate o u₀ b' else duplicate o u₀ b
  refine ⟨r,hr,mix f input,?_,?_⟩
  · intro π test
    have bill := fee π test input 0 (by
      intro e
      cases e with
      | false => simpa only [add_zero, Bool.false_eq_true, ↓reduceIte, input, c] using p.endpoint_a o u₀ b π test
      | true => simpa only [add_zero, ↓reduceIte, input, c] using p.endpoint_b o u₀ uniform π test)
    have avg : (∑ e, μ e * c e) + 0 = p.H*W p.V*bits (Codes b) + M := by
      simp [μ,c]
      ring
    rw [← pos,← avg]
    exact bill
  rw [← eq]
  refine near_mix m hm f (C*n) mass _ input _ _ (fun e => ?_)
  rw [add_mul] at near
  cases e with
  | false =>
    intro i
    change Noise _ _ _ (duplicate o u₀ b i - duplicate o u₀ b i)
    rw [sub_self]
    exact Noise.zero
  | true => exact dup_near o u₀ near

end Plot
end AtgCheck.Flux
