import AtgCheck.ProbeJoinCount

/-! Sparse sampler advice simultaneously bounds both input and output incidence. Pruning costs less than half of the target threshold. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Joins
open AtgCheck.Compact
variable {m b r a D : ℕ}

def incoming (f : Table m m D) (y : Fin m) :=
  univ.filter (fun z : Fin m × Fin D => f z.1 z.2 = y)

def heavy (b : ℕ) (f : Table m m D) :=
  univ.filter (fun y => b*D < (incoming f y).card)

def graph (b : ℕ) (f : Table m m D) (x y : Fin m) :=
  y ∉ heavy b f ∧ ∃ i, f x i = y

lemma sparse (f : Table m m D) (d : 0 < D) : b*(heavy b f).card ≤ m := by
  have low : ∑ _y ∈ heavy b f, b*D ≤ ∑ y ∈ heavy b f, (incoming f y).card :=
    sum_le_sum (fun _ h => (mem_filter.mp h).2.le)
  have cost : (∑ y ∈ heavy b f, (incoming f y).card) ≤ m*D := by
    unfold incoming
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le ..).trans_eq (by simp)
  rw [sum_const,smul_eq_mul,← mul_assoc,mul_comm (heavy b f).card] at low
  exact Nat.le_of_mul_le_mul_right (low.trans cost) d

lemma targets (f : Table m m D) (b : ℕ) (y : Fin m) :
    (univ.filter (fun x => graph b f x y)).card ≤ b*D := by
  by_cases h : y ∈ heavy b f
  · simp [graph,h]
  have inc : (incoming f y).card ≤ b*D :=
    le_of_not_gt fun hi => h (mem_filter.mpr ⟨mem_univ _,hi⟩)
  refine le_trans ?_ (card_image_le.trans inc : ((incoming f y).image Prod.fst).card ≤ b*D)
  apply card_le_card
  intro x hx
  obtain ⟨i,r⟩ := (mem_filter.mp hx).2.2
  exact mem_image.mpr ⟨(x,i),mem_filter.mpr ⟨mem_univ _,r⟩,rfl⟩

lemma narrowed (f : Table m m D) (d : 0 < D) (t : Finset (Fin m))
    (size : 2*m ≤ b*t.card) : m ≤ b*(t \ heavy b f).card := by
  have cost := sparse (b:=b) f d
  have bd : t.card ≤ (t \ heavy b f).card + (heavy b f).card := by
    have := le_card_sdiff (heavy b f) t
    omega
  have e := Nat.mul_le_mul_left b bd
  rw [mul_add] at e
  omega

lemma mixed (f : Table m m D) (d : 0 < D)
    (eligible : ∀ s t : Finset (Fin m), m ≤ b*s.card → m ≤ b*t.card →
      ∃ x ∈ s, ∃ i, f x i ∈ t)
    (a : ℕ) (enough : 2*m ≤ b*a) : Covers (graph b f) univ a := by
  intro s _ hs t _ ht
  obtain ⟨x,hx,i,h⟩ := eligible s _ ((by omega : m ≤ b*a).trans (Nat.mul_le_mul_left _ hs))
    (narrowed f d t (enough.trans (Nat.mul_le_mul_left _ ht)))
  obtain ⟨a,h⟩ := mem_sdiff.mp h
  exact ⟨x,hx,_,a,h,i,rfl⟩

structure Advice (m a D E : ℕ) where
  edge : Fin m → Fin m → Prop
  ports : Ports edge D
  bounded (y : Fin m) : (univ.filter fun x => edge x y).card ≤ E
  sampler : Covers edge univ a

lemma real_threshold (h : 0 < δ) : ∃ b : ℕ, 0 < b ∧ 2 ≤ (b:ℝ)*δ := by
  obtain ⟨b,e⟩ := exists_nat_gt (2/δ)
  rw [div_lt_iff₀ h] at e
  exact ⟨b,Nat.cast_pos (α:=ℝ) |>.mp (pos_of_mul_pos_left (by linarith) h.le),e.le⟩

/-- The two degree constants depend only on the relative threshold.
Choose a separate table per group before reading any tag. -/
theorem advice (h : 0 < δ) :
    ∃ D E : ℕ, ∀ m : ℕ, 0 < m → Nonempty (Advice m ⌈δ*m⌉₊ D E) := by
  obtain ⟨b,pos,e⟩ := real_threshold h
  obtain ⟨r,d,small⟩ := ample b pos
  refine ⟨r*b,b*(r*b),?_⟩
  intro m hm
  obtain ⟨f,g⟩ := raw pos hm small
  have w : 2*m ≤ b*⌈δ*m⌉₊ := by
    have v : 2*(m:ℝ) ≤ b*(⌈δ*m⌉₊:ℝ) := by
      apply (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg m)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil (δ*m)) (Nat.cast_nonneg b)
    exact_mod_cast v
  exact ⟨⟨graph b f,⟨f,fun {_ _} g => g.2⟩,targets f b,mixed f (by positivity) g _ w⟩⟩

end Joins

end AtgCheck.Probe
