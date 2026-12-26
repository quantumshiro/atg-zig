import AtgCheck.ProbeCounters
import AtgCheck.ProbeStrings
import AtgCheck.ProbeControl

/-! The fast selector tries the first free bit in the common mask, then the first unsaturated color. The table key uses exactly the low two radix digits of each position. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Masks
variable {D n r d g : ℕ}

open Ribbon
variable {R : Type}

def cut (D : ℕ) : Fin (space D) ≃ Fin (D^7) × Fin (D^2) :=
  (finCongr (by unfold space;rw [← pow_add])).trans finProdFinEquiv.symm

def pair (D : ℕ) : Fin (D^2) × Fin (D^2) ≃ Fin (D^4) :=
  finProdFinEquiv.trans (finCongr (by rw [← pow_add]))

def key (u v : R → Fin (space D)) (i : R) :=
  pair D ((cut D (u i)).2,(cut D (v i)).2)

lemma digit (u : Fin (space D)) : (cut D u).2.val = u.val % (D^2) := rfl

lemma key_val (u v : R → Fin (space D)) (i : R) :
    (key u v i).val = (u i).val % (D^2) * D^2 + (v i).val % (D^2) := by
  change (finProdFinEquiv ((cut D (u i)).2,(cut D (v i)).2)).val = _
  simp [digit,mul_comm,add_comm]

def free (f : String D n) (s t : Finset (Fin D)) := (bits f s ∪ bits f t)ᶜ

lemma test {f : String D n} {s t : Finset (Fin D)} {j} :
    j ∈ free f s t ↔ f j ∉ s ∪ t := by
  simp [free,bits]

lemma charge {f : String D n} {s t : Finset (Fin D)} (h : ¬ (free f s t).Nonempty) :
    n ≤ (bits f s).card ∨ n ≤ (bits f t).card := by
  have e : bits f s ∪ bits f t = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra e
    exact h ⟨i,mem_compl.mpr e⟩
  have m := card_union_le (bits f s) (bits f t)
  rw [e,card_univ,Fintype.card_fin] at m
  omega

variable [NeZero D]

def scan (s t : Finset (Fin D)) : Fin D :=
  if h : (s ∪ t)ᶜ.Nonempty then (s ∪ t)ᶜ.min' h else 0

lemma scanned (s t : Finset (Fin D)) (hs : 4*s.card ≤ D) (ht : 4*t.card ≤ D) :
    scan s t ∉ s ∪ t := by
  have m : (s ∪ t)ᶜ.Nonempty := by
    rw [← card_pos,card_compl,Fintype.card_fin]
    have := card_union_le s t
    have := NeZero.pos D
    omega
  rw [scan,dif_pos m]
  exact mem_compl.mp (min'_mem _ _)

def choose (f : String D n) (s t : Finset (Fin D)) : Fin D :=
  if h : (free f s t).Nonempty then f ((free f s t).min' h) else scan s t

def Advice.pick (F : Advice D n) (u v : R → Fin (space D)) : Colors.Pick R D where
  get i := choose (F.table (key u v i))
  valid i s t hs ht := by
    unfold choose
    split
    · exact test.mp (min'_mem _ _)
    · exact scanned s t hs ht

def Advice.strategy (F : Advice D n) : Strategy D := fun _ u v => F.pick u v

end Masks

end AtgCheck.Probe
