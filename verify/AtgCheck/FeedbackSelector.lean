import AtgCheck.FeedbackBarrier

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! Canonical variable-length selectors and the unreduced contraction.
The accepted selector type may be empty. A code consists of its length
and exactly the transmitted bits. -/

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Code (m : ℕ) := Σ l : Fin (m+1), Word l

theorem words (n : ℕ) : Fintype.card (Word n) = 2^n := by simp [Word]

theorem codes (m : ℕ) : Fintype.card (Code m) + 1 = 2^(m+1) := by
  rw [Fintype.card_sigma]
  simp only [words]
  rw [Fin.sum_univ_eq_sum_range (fun n => 2^n)]
  simpa using geom_sum_mul_add (1:ℕ) (m+1)

structure Size where
  E : ℕ
  m : ℕ
  limit : ℕ
  Q : ℕ
  pos : 0 < E
  unit : 0 < Q

def Size.bits (s : Size) := s.m+1+s.limit

/-- The accepted outputs for a fixed advice and program. A selector
has at most one legal output. The auxiliary pins and both copies of
the message bits have already been routed at pin. -/
structure Controller {F X : Type} (L : Layout F X) (A : Type) (s : Size) where
  Label : Type
  [finite : Fintype Label]
  code : Label ↪ Code s.m
  exponent : Label → ℤ
  shift : ∀ d, |exponent d| ≤ (100*s.E:ℤ)
  length : Label → ℕ
  room : ∀ d, length d ≤ s.limit
  block : ∀ d, s.Q ∣ length d
  perm : Label → Equiv.Perm X
  stays : ∀ d, L.Local L (perm d)
  pin : ∀ d, Word (length d) → A

attribute [instance] Controller.finite

namespace Controller
variable {F X A : Type} {L : Layout F X} {s : Size}
variable (c : Controller L A s)

abbrev Ticket := Σ d : c.Label, Word (c.length d)
def shiftAt (t : c.Ticket) := c.exponent t.1
def point (t : c.Ticket) := c.pin t.1 t.2
def entry (v : A → X → ℝ) (t : c.Ticket) := v (c.point t) ∘ (c.perm t.1)
def Z (v : A → X → ℝ) := AtgCheck.Rail.weighted c.shiftAt (c.entry v)

theorem labels : Fintype.card c.Label < 2^(s.m+1) := by
  rw [←codes]
  exact Nat.lt_succ_of_le (Fintype.card_le_of_injective _ c.code.injective)

theorem count : Fintype.card c.Ticket < 2^s.bits := by
  rw [Fintype.card_sigma,Size.bits,pow_add]
  have h (d : c.Label) (_ : d ∈ univ) : Fintype.card (Word (c.length d)) ≤ 2^s.limit := by
    rw [words]
    exact Nat.pow_le_pow_right (by decide) (c.room d)
  exact (sum_le_sum h).trans_lt (by
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_lt_mul_of_pos_right c.labels (by positivity))

theorem formula (v : A → X → ℝ) (x : X) :
    c.Z v x = ∑ d, (2:ℝ)^(c.exponent d) * ∑ w, v (c.pin d w) (c.perm d x) := by
  rw [Z,AtgCheck.Rail.weighted,Finset.sum_apply,Fintype.sum_sigma]
  simp only [entry,point,Function.comp_apply,shiftAt,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..

/-- Each permutation is local to the terminal sites. No spectral
charge is incurred by moving a whole interval at its endpoint. -/
theorem restore [Finite X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : ℕ} {d : ℝ} {v u : A → X → ℝ}
    (h : ∀ a, Saved (Frame.cost L) s.E B d (v a) (u a)) (t : c.Ticket) :
    Saved (Frame.cost L) s.E B d (c.entry v t) (c.entry u t) := by
  obtain ⟨C,G,H,e,p,hc,hg,hl⟩ := h (c.point t)
  refine ⟨C ∘ c.perm t.1,G ∘ c.perm t.1,H ∘ c.perm t.1,?_,?_,
    fun i => hc _,fun i => hg _,fun i => hl _⟩
  · exact funext fun i => congrFun e (c.perm t.1 i)
  intro q
  rw [tensorObj_equiv (x:=C ∘ c.perm t.1) (y:=C) (c.perm t.1) (c.stays _) (fun _ => rfl)]
  exact p q

end Controller
end AtgCheck.Feedback
