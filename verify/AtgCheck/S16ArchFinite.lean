import AtgCheck.S16Reserve

/-! Every finite instance satisfying the hypotheses of Theorem 16.4
and the explicit size cutoffs yields a forbidden decomposition. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

open OAI.NumberTheory.Transcendence.TensorRate.Copy Multiplier
open NumberField.InfinitePlace
open Tensor Tensor.Robust


variable {P : Bound I} {d h q k t : ℕ} {M w g H A Q U δ e ε : ℝ}
variable {X Y : I → ℂ} {x y : I → K}

namespace Arch

variable {p : ℝ} {s : Finset (InfinitePlace K)}

def Witness (I : Type) [Fintype I] (s : Finset (InfinitePlace K)) (d h q : ℕ)
    (M w₀ p H Q g : ℝ) :=
  ∃ (P : Bound I) (X : I → ℂ) (x : I → K) (τ : Trace.Emb K),
    Framework P X w₀ ∧ Height.size x ≤ H ∧
    (∀ σ : Trace.Emb K, Certified P d h M (σ ∘ x) (w₀+1)) ∧
    Distinguished P d h q M w₀ p H g X x τ ∧
    mk τ ∉ s ∧ 0 < Multiplier.mass s ∧ H/g^4 ≤ Multiplier.mass s*Q ∧
    ∀ w ∈ s, ∃ (σ : Trace.Emb K) (Y : I → ℂ), mk σ = w ∧
      Certified P d h M Y (w₀-g) ∧ fro (σ ∘ x - Y) ≤ (2:ℝ)^(-Q)

def count (s : Finset (InfinitePlace K)) (g : ℝ) (t : ℕ) :=
  Fintype.card (Trace.Chosen s × Power.Word t (Power.limit g t))

def magnitude (M g : ℝ) (t : ℕ) (Q : ℝ) := M+(2:ℝ)^allowance g t Q

theorem finite (witness : Witness I s d h q M w p H Q g)
    (hg : 0 < g) (hs : g ≤ 1/8) (ht : 1 ≤ t)
    (hH : p ≤ H) (hp : 2 ≤ p) (hq : (q:ℝ) ≤ p)
    (hk : threshold K ≤ H) (hw : bits I + 2 ≤ H) (hm : 0 ≤ M)
    (plain_bits : (t:ℝ)+(|bits I|+1)*t+q ≤ p^((5:ℝ)⁻¹)) :
    Growth.Decomposable I t q (count s g t) d h (magnitude M g t Q) g ((loss K q)^2) := by
  obtain ⟨P,X,x,τ,F,size,price,target,out,positive,gain,approx⟩ := witness
  have Hpos : 0 ≤ H := by linarith
  have Qpos := nonneg_of_mul_nonneg_right ((div_nonneg Hpos (by positivity)).trans gain) positive
  have bulk := bulk_height size hw
  obtain ⟨Y,y,equiv,wide,small,integral,special⟩ :=
    aim F target price bulk hg hs ht hH hp hq plain_bits
  let N := magnitude M g t Q
  have hN : M ≤ N := le_add_of_nonneg_right (by positivity)
  have chosen (σ : Trace.Chosen s) :
      ∃ v : Factor P d h N, v.price ≤ w-g ∧ fro (σ.val ∘ x - v.value) ≤ (2:ℝ)^(-Q) := by
    obtain ⟨u,V,hv,cert,close⟩ := approx _ σ.property
    obtain ⟨Z,a,b⟩ := representatives hv cert close
    obtain ⟨v,rfl,hv⟩ := a.increase hN
    exact ⟨v,hv,b⟩
  choose v cheap close using chosen
  choose a ha hx using fun σ : Trace.Chosen s => (price σ.val).increase hN
  choose b hb hy using fun σ : Trace.Chosen s => (wide σ.val).increase hN
  exact assemble_arch s (mk τ) out positive F equiv integral hg.le (Power.slack t hg.le hs)
    a b v hx hy cheap ha hb special (global bulk small)
    (fun σ => save bulk small _ (close σ) (hp.trans hH) Qpos)
    (by positivity) (by positivity) (by positivity) (le_add_of_nonneg_left hm)
    (pays s hg hs ht Hpos (hq.trans hH) hk ((Height.debt_le x).trans size) gain)
    (negligible s hg hs ht Hpos (hq.trans hH) Qpos gain)

end Arch
end AtgCheck.Transfer
