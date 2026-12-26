import AtgCheck.RouteLift

/-! Monomial encodings and regular terms. Negative exponents are
allowed on the nonzero family. The nonnegative sign is needed only
after decoding, and only on regular columns. -/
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

structure Encoding (M : Type) where
  permutation : M ≃ M
  gamma : M → ℤ

namespace Encoding

def nonzero (t : ℂ) := if t = 0 then 1 else t
lemma nz (t : ℂ) : nonzero t ≠ 0 := by unfold nonzero;split <;> simp_all

variable (S T : Encoding M) (t : ℂ)

def read : Matrix M M ℂ := Matrix.of fun i j =>
  if S.permutation i = j then (nonzero t)^(S.gamma i) else 0
def write : Matrix M M ℂ := Matrix.of fun i j =>
  if S.permutation j = i then (nonzero t)^(-S.gamma j) else 0

theorem read_write : S.read t * S.write t = 1 := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_eq_single (S.permutation i)]
  · by_cases h : i = j
    · subst j
      simp only [read,write,Matrix.of_apply,if_true,← zpow_add₀ (nz t),
        add_neg_cancel,zpow_zero,Matrix.one_apply]
    simp [read,write,h,Ne.symm h]
  intro k ne
  simp [read,Ne.symm ne]

theorem write_read : S.write t * S.read t = 1 := by
  ext i j
  obtain ⟨x,rfl⟩ := S.permutation.surjective i
  rw [Matrix.mul_apply,Fintype.sum_eq_single x]
  · by_cases h : S.permutation x = j
    · subst j
      simp only [read,write,Matrix.of_apply,if_true,← zpow_add₀ (nz t),
        neg_add_cancel,zpow_zero,Matrix.one_apply]
    simp [read,write,h]
  intro k ne
  simp [write,ne]

def basis : Basis M where
  read := S.read t
  write := S.write t
  cancel := S.read_write t
  invert := S.write_read t

lemma keeps (h : ∀ x i, e.seen x i = e.seen x (S.permutation i)) :
    e.Preserves (S.basis t).read := by
  intro x i j ne
  by_cases eq : S.permutation i = j
  · exact eq ▸ h x i
  exact (ne (by simp [basis,read,eq])).elim

theorem decoded (A : Matrix M M ℂ) (i j : M) :
    ((T.basis t).read * A * (S.basis t).write) i j =
      A (T.permutation i) (S.permutation j) * (nonzero t)^(T.gamma i - S.gamma j) := by
  rw [Matrix.mul_apply,Fintype.sum_eq_single (S.permutation j)]
  · rw [Matrix.mul_apply,Fintype.sum_eq_single (T.permutation i)]
    · simp only [basis,read,write,Matrix.of_apply,if_true,sub_eq_add_neg,zpow_add₀ (nz t)]
      ring
    intro k ne
    simp [basis,read,Ne.symm ne]
  intro k ne
  simp [basis,write,Ne.symm ne]

end Encoding

structure Term where
  coefficient : ℂ
  power : ℤ

namespace Term
variable (u : Term) (t : ℂ)

def evaluate := u.coefficient * (Encoding.nonzero t)^u.power
def shift (k : ℤ) := Term.mk u.coefficient (u.power + k)
def constant := if u.power = 0 then u.coefficient else 0
def Safe (a : ℂ) := (u.coefficient ≠ 0 → 0 ≤ u.power) ∧ u.constant = a

lemma eval_shift (k : ℤ) :
    u.evaluate t * (Encoding.nonzero t)^k = (u.shift k).evaluate t := by
  simp only [evaluate,shift,zpow_add₀ (Encoding.nz t),mul_assoc]

lemma Safe.limit {u : Term} {a : ℂ} (h : u.Safe a) :
    Tendsto u.evaluate (𝓝[≠] 0) (𝓝 a) := by
  change Tendsto (fun z => u.evaluate z) (𝓝[≠] 0) (𝓝 a)
  rw [← h.2]
  by_cases zero : u.coefficient = 0
  · simpa only [evaluate,constant,zero,zero_mul,ite_self] using
      (tendsto_const_nhds (x:=(0:ℂ)) (f:=𝓝[≠] (0:ℂ)))
  rcases (h.1 zero).eq_or_lt with hz|hp
  · simp only [evaluate,constant,hz.symm,zpow_zero,mul_one,if_true]
    exact tendsto_const_nhds
  have h0 : (0:ℂ)^u.power.toNat = 0 := zero_pow (by omega)
  have e := (tendsto_const_nhds (x:=u.coefficient)).mul
      ((tendsto_id (x:=𝓝 (0:ℂ))).pow u.power.toNat)
  rw [h0,mul_zero] at e
  rw [constant,if_neg hp.ne']
  refine (tendsto_nhdsWithin_of_tendsto_nhds e).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ 0 at hz
  simp only [id_eq,evaluate,Encoding.nonzero,if_neg hz,← zpow_natCast,
    Int.toNat_of_nonneg hp.le]

end Term

def readTerm (S T : Encoding M) (A : M → M → Term) (i j : M) :=
  (A (T.permutation i) (S.permutation j)).shift (T.gamma i - S.gamma j)

theorem read_term (S T : Encoding M) (A : M → M → Term) (i j : M) (z : ℂ) :
    ((T.basis z).read * Matrix.of (fun x y => (A x y).evaluate z) *
      (S.basis z).write) i j = (readTerm S T A i j).evaluate z := by
  rw [Encoding.decoded,Matrix.of_apply,Term.eval_shift]
  rfl

end Event
end AtgCheck.Route
