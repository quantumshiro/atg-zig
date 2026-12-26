import AtgCheck.RouteRepair

/-! Two applications of §17.3's column subtraction. The first
correction is re-encoded as a whole matrix when controllers are
split. Its rank is not multiplied by the number of proposals. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open AtgCheck.Laurent
open scoped Matrix
variable {M N Y R : Type} {w t : ℝ}
open AtgCheck.Circuit
variable {V : Type}

namespace Event
variable [Fintype M]
variable {e : Event I M V X} {a : Matrix M X ℂ} {b : Matrix X M ℂ}
variable {es : Schedule I M V X} {m : Rules I M V X}
variable {D : Ports I M} {L : Layout Plane X}

def allowance (M : Type) [Fintype M] (s : ℝ) := (Fintype.card M : ℝ) * (s^3000)⁻¹

lemma triple (s : ℝ) (hs : 3 ≤ s) (M : Type) [Fintype M] :
    3 * allowance M s ≤ Fintype.card M * (s^2000)⁻¹ := by
  have sp : 0 < s := by linarith
  rw [allowance,← mul_assoc,mul_comm 3,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_inv_le_iff₀ (by positivity),le_inv_mul_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hs (show 0 ≤ s^2000 by positivity)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ (by linarith) (by decide)

structure Lift (I M V X : Type) [Fintype M] where
  basis : ℂ → Decode I M V X
  raw : ℂ → Rules I M V X
  bad : Event I M V X → Finset M

namespace Lift
variable (F : Lift I M V X)
variable (A K : Rules I M V X) (t : ℂ)

def model := (F.basis t).logical (F.raw t)

def repair : Rules I M V X := fun e =>
  K e + columns (A e - F.model t e) (F.bad e)

def fixed := F.model t + F.repair A K t
def extra := (F.basis t).physical (F.repair A K t)

structure Works (s : ℝ) (es : Schedule I M V X) : Prop where
  compatible : ∀ t, t ≠ 0 → (F.basis t).Compatible es
  size : ∀ e ∈ es, ((F.bad e).card : ℝ) ≤ allowance M s
  ordinary : ∀ e ∈ es, ∀ i j, j ∉ F.bad e →
    Tendsto (fun t => F.model t e i j) (𝓝[≠] 0) (𝓝 (A e i j))

theorem encoded : (F.basis t).physical (F.fixed A K t) = F.raw t + F.extra A K t := by
  rw [fixed,Decode.physical_add,model,Decode.redo]
  rfl

theorem rank (e) : (F.extra A K t e).rank ≤ (K e).rank + (F.bad e).card := by
  rw [extra,Decode.rank_eq,repair]
  exact (rank_sum _ _).trans (Nat.add_le_add_left (rank_columns _ _) _)

theorem column (e) (i j : M) :
    F.fixed A K t e i j = (if j ∈ F.bad e then A e i j else F.model t e i j) + K e i j := by
  simp only [fixed,repair,columns,Pi.add_apply,Matrix.add_apply,Matrix.of_apply,Matrix.sub_apply]
  split <;> ring

variable {F A}

theorem Works.approaches (h : F.Works A s es) :
    Approaches es (𝓝[≠] 0) (F.fixed A K) (A+K) := by
  intro e he i j
  simp only [column,Pi.add_apply,Matrix.add_apply]
  by_cases bad : j ∈ F.bad e
  · simp only [if_pos bad]
    exact tendsto_const_nhds
  simp only [if_neg bad]
  exact (h.ordinary _ he i j bad).add tendsto_const_nhds

variable (F A) (G : ℂ → Lift I M V X) (z : ℂ)

/-- The outer coefficient is held fixed throughout the inner limit. -/
def second := (G t).fixed (F.raw t) (F.extra A K t) z

def both := (F.basis t).logical (F.second A K t G z)

lemma encoded_twice :
    ((F.basis t).stack ((G t).basis z)).physical (F.both A K t G z) =
      (G t).raw z + (G t).extra (F.raw t) (F.extra A K t) z := by
  rw [both,Decode.physical_stack,Decode.redo,second,encoded]

lemma combined_rank (e) :
    ((G t).extra (F.raw t) (F.extra A K t) z e).rank ≤
      (K e).rank + (F.bad e).card + ((G t).bad e).card := by
  exact ((G t).rank _ _ _ _).trans (Nat.add_le_add_right (F.rank _ _ _ _) _)

theorem inner (ok : (G t).Works (F.raw t) s es) :
    Approaches es (𝓝[≠] 0) (F.both A K t G) (F.fixed A K t) := by
  have h := (F.basis t).logical_limit (ok.approaches (F.extra A K t))
  rw [← F.encoded,Decode.undo] at h
  exact h

variable {F G A K t z}

theorem assemble (hs : 3 ≤ s)
    (hF : F.Works A s es)
    (hG : ∀ t, t ≠ 0 → (G t).Works (F.raw t) s es)
    (small : ∀ e ∈ es, ((K e).rank : ℝ) ≤ allowance M s)
    (locality : ∀ t z, t ≠ 0 → z ≠ 0 → ∀ e ∈ es, D.Acts e.active e.step ((G t).raw z e)) :
    Ordered D s es (A+K) := by
  refine ⟨fun t z => F.both A K t G z,F.fixed A K,?_,
    fun t ht => F.inner A K t G (hG t ht),hF.approaches K⟩
  intro t z ht hz
  refine ⟨_,(hF.compatible t ht).stack ((hG t ht).compatible z hz),?_⟩
  rw [F.encoded_twice]
  intro e he
  refine ⟨_,_,rfl,locality t z ht hz e he,?_⟩
  have r := (Nat.cast_le (α:=ℝ)).mpr (F.combined_rank A K t G z e)
  push_cast at r
  apply r.trans
  linarith only [hF.size e he,(hG t ht).size e he,small e he,triple s hs M]

end Lift
end Event
end AtgCheck.Route
