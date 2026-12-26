import AtgCheck.AppScoredSegment

/-! Iterate the common-segment identity. Zonotopes are represented
by the finite set of all endpoint sums, allowing degenerate summands. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

variable [NormedAddCommGroup E]

def mink (s t : Finset (Pos E)) := image₂ (· + ·) s t

lemma mink_mem {q : Pos E} :
    q ∈ mink s t ↔ ∃ x ∈ s, ∃ y ∈ t, x + y = q := mem_image₂

lemma mink_ne (hs : s.Nonempty) (ht : t.Nonempty) : (mink s t).Nonempty :=
  ⟨_,mem_image₂.mpr ⟨_,hs.choose_spec,_,ht.choose_spec,rfl⟩⟩

lemma mink_comm (s t : Finset (Pos E)) : mink s t = mink t s := by
  ext q
  rw [mink_mem,mink_mem]
  constructor <;> rintro ⟨a,h,b,g,rfl⟩ <;> exact ⟨b,g,a,h,add_comm _ _⟩

inductive Zonotope : Finset (Pos E) → Prop
  | segment (x y : Pos E) : Zonotope {x,y}
  | add {s t : Finset (Pos E)} : Zonotope s → Zonotope t → Zonotope (mink s t)

lemma Zonotope.point (x : Pos E) : Zonotope {x} := by simpa using Zonotope.segment x x

lemma Zonotope.ne (h : Zonotope s) : s.Nonempty := by
  induction h with
  | segment => simp
  | add _ _ a b => exact mink_ne a b

omit [Field K] in
lemma spread_mink [Fintype R] (A : Family K R E) (s t : Finset (Pos E)) :
    spread A (mink s t) = spread (spread A s) t := by
  ext q
  constructor
  · intro h
    obtain ⟨a,g,z,hz,rfl⟩ := mem_image₂.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := mink_mem.mp hz
    exact mem_image₂.mpr ⟨_,mem_image₂.mpr ⟨a,g,x,hx,rfl⟩,y,hy,by simp [slide,add_assoc]⟩
  intro h
  obtain ⟨b,g,y,hy,rfl⟩ := mem_image₂.mp h
  obtain ⟨a,ha,x,hx,rfl⟩ := mem_image₂.mp g
  exact mem_image₂.mpr ⟨a,ha,_,mink_mem.mpr ⟨x,hx,y,hy,rfl⟩,by simp [slide,add_assoc]⟩

lemma spread_line (K : Type) [Field K] (s t : Finset (Pos E)) :
    spread (line K s) t = line K (mink s t) := by
  ext q
  constructor
  · intro h
    obtain ⟨z,g,y,hy,rfl⟩ := mem_image₂.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp g
    exact mem_image.mpr ⟨_,mink_mem.mpr ⟨x,hx,y,hy,rfl⟩,rfl⟩
  intro h
  obtain ⟨z,g,rfl⟩ := mem_image.mp h
  obtain ⟨x,hx,y,hy,rfl⟩ := mink_mem.mp g
  exact mem_image₂.mpr ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,y,hy,rfl⟩

variable [NormedSpace ℝ E] (p : Price K E)

def Common (s : Finset (Pos E)) := ∀ {R : Type} [Fintype R] [LinearOrder R]
  (A : Family K R E), full A → cost p (spread A s) = cost p A + Fintype.card R * scalar p s

omit [NormedSpace ℝ E] in
lemma scalar_add (hs : s.Nonempty) (ht : Common p t) :
    scalar p (mink s t) = scalar p s + scalar p t := by
  simpa [spread_line,scalar] using ht _ (line_full K hs)

lemma scalar_point (hp : Conic p) (x : Pos E) : scalar p {x} = x.2 := by
  have z : scalar p {0} = 0 := by
    simpa using scalar_scale p hp 0 0 (show (0:ℝ) ≤ 0 from le_rfl)
  simpa [z] using scalar_shift p hp.dist_eq 0 0 x

theorem common_zonotope (hp : Conic p) (hs : Zonotope s) : Common p s := by
  induction hs with
  | segment x y => exact fun _ h => common_segment p h hp x y
  | add a b i j =>
    intro R _ _ A h
    rw [spread_mink,j _ (h.spread a.ne),i _ h,scalar_add p a.ne j,mul_add,add_assoc]

end AtgCheck.Scored
