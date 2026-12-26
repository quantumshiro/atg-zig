import AtgCheck.ProbeSubdivide

/-! All slots, cables and samplers are chosen before the permutation is supplied. A single pair of degree bounds applies to every group at every height. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Subdivision
open Ribbon AtgCheck.Probe.Dyadic
variable {W g l : ℕ} {P : Params}

abbrev Order (g : ℕ) := Equiv.Perm (Fin (2^g))
abbrev Rule (W g : ℕ) := Strategy (colors W g)

def position (g : ℕ) : Unit × Fin (2^g) ≃ Fin (2^g) :=
  ⟨Prod.snd,fun i => ((),i),fun _ => rfl,fun _ => rfl⟩

def program (p : Rule W g) : (fixed W g).Control (stages W) := by
  rw [← count]
  exact (factory W g).route p

def harness (W g : ℕ) := (fixed W g).harness (position g)

variable (p : Rule W g) (τ : Order g)

def path := program p (position g).symm.injective
  ((position g).symm.injective.comp τ.injective) (fun _ => Subsingleton.elim ..)

def slots := (path p τ).positions

theorem supports : Express (harness W g) (slots p τ) τ := by
  constructor
  · intro i
    simpa [harness,slots,convert,Trip.positions] using
      apply_wire (position g) ((path p τ).first i 0 rfl)
  · exact fun i u v h => apply_wire (position g) ((path p τ).middle i u v h)
  · intro i j h
    simpa [harness,slots,convert,Trip.positions] using
      apply_wire (position g) ((path p τ).last i j h)

def allowance (W : ℕ) : ℝ := cost (levels W)

def gap (P : Params) (k W l : ℕ) := P.fraction k l (allowance W)

def threshold (P : Params) (k W l g : ℕ) (j : (fixed W g).Group) :=
  ⌈(gap P k W l) * (fixed W g).size j⌉₊

lemma allowance_pos (W : ℕ) : 0 < allowance W := Nat.cast_pos.mpr (cost_pos _)

lemma size_pos (j : (fixed W g).Group) : 0 < (fixed W g).size j :=
  lt_of_lt_of_le (by positivity) ((bounds W g) j).1

variable [NeZero k] [NeZero l]

lemma threshold_pos (P : Params) (k W l g : ℕ) [NeZero k] [NeZero l] (j : (fixed W g).Group) :
    0 < threshold P k W l g j :=
  Nat.ceil_pos.mpr (mul_pos (P.fraction_pos (allowance_pos _)) (Nat.cast_pos.mpr (size_pos j)))

structure Kit (P : Params) (k W l : ℕ) where
  D : ℕ
  E : ℕ
  tables (g : ℕ) : Samplers (fixed W g).size (threshold P k W l g) D E

def build (P : Params) (k W l : ℕ) [NeZero k] [NeZero l] : Kit P k W l := by
  let h := Joins.advice (P.fraction_pos (k:=k) (l:=l) (allowance_pos W))
  exact ⟨h.choose,h.choose_spec.choose,fun _ j =>
    Classical.choice (h.choose_spec.choose_spec _ (size_pos j))⟩

def Kit.grid (K : Kit P k W l) := (supports p τ).grid (K.tables g) (threshold_pos P k W l g)

def Kit.layout (K : Kit P k W l) : Layout P.M (2^g) (stages W) k l :=
  (K.grid p τ).layout k l P.radius.le

end Subdivision

end AtgCheck.Probe
