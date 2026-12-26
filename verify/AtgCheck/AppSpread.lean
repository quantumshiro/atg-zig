import AtgCheck.AppLines

/-! Simultaneous placement on a finite set. Cardinalities of the
alphabets need not agree, labels are removed only after presentation. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype R]

def slide (y : Pos E) (q : Offer K R E) : Offer K R E := (q.1,q.2+y)
def translate (A : Family K R E) (y : Pos E) := A.image (slide y)
def mirror (A : Family K R E) := A.image fun q => (q.1,-q.2)
def spread (A : Family K R E) (s : Finset (Pos E)) :=
  image₂ (fun q y => slide y q) A s

omit [NormedSpace ℝ E] [Field K] in
lemma translate_zero (A : Family K R E) : translate A 0 = A := by
  rw [translate,show slide (K := K) (R := R) (0 : Pos E) = id by funext q; simp [slide],image_id]

omit [NormedSpace ℝ E] [Field K] in
lemma translate_add (A : Family K R E) (x y : Pos E) :
    translate (translate A x) y = translate A (x+y) := by
  simp [translate,slide,image_image,add_assoc,Function.comp_def]
  rfl

omit [NormedSpace ℝ E] [Field K] in
lemma translate_union (A B : Family K R E) (y : Pos E) :
    translate (A ∪ B) y = translate A y ∪ translate B y := image_union _ _

omit [NormedSpace ℝ E] [Field K] in
lemma spread_pair (A : Family K R E) (y : Pos E) :
    spread A {0,y} = A ∪ translate A y := by
  ext q
  simp [spread,translate,slide]

omit [NormedSpace ℝ E] [Field K] in
lemma spread_one (A : Family K R E) (y : Pos E) : spread A {y} = translate A y := by
  ext q; simp [spread,translate]

omit [NormedSpace ℝ E] [Field K] in
lemma spread_union (A B : Family K R E) (s : Finset (Pos E)) :
    spread (A ∪ B) s = spread A s ∪ spread B s := by
  ext q; simp [spread,mem_image₂,or_and_right,exists_or]

omit [NormedSpace ℝ E] in
lemma full.translate (h : full A) (y : Pos E) : full (translate A y) := by
  apply spans.of_comp (v := vec (Scored.translate A y))
    (fun i : A => ⟨slide y i,mem_image.mpr ⟨_,i.prop,rfl⟩⟩)
  exact h

omit [NormedSpace ℝ E] in
lemma full.spread (h : full A) (hs : s.Nonempty) : full (spread A s) := by
  obtain ⟨x,hx⟩ := hs
  apply (h.translate x).mono
  intro q hq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
  exact mem_image₂.mpr ⟨a,ha,x,hx,rfl⟩

variable [LinearOrder R] (p : Price K E)

theorem translate_cost (h : full A) (hp : p.d = dist) (y : Pos E) :
    cost p (translate A y) = cost p A + Fintype.card R * y.2 := by
  let := enumerate A
  have eq : translate A y = offers (vec A) (fun i => pos A i + y) := by
    ext q
    constructor
    · intro hq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
      exact offered (vec A) (fun i => pos A i + y) ⟨a,ha⟩
    intro hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨_,i.prop,rfl⟩
  rw [eq,present _ _ _ h,shift _ _ _ h hp]
  rfl

theorem spread_bounds (h : full A) (hp : Conic p) (hs : s.Nonempty) :
    cost p (spread A s) ≤ cost p A + Fintype.card R * scalar p s ∧
    Fintype.card R * scalar p s ≤ cost p (spread A s) + cost p (mirror A) := by
  let := enumerate (A × s)
  let v (i : A × s) := vec A i.1
  let b (i : A × s) := pos A i.1
  let f (i : A × s) := i.2.val
  obtain ⟨y,hy⟩ := hs
  have hv : spans v := spans.of_comp (fun i : A => (i,(⟨y,hy⟩ : s))) h
  have base : offers v b = A := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact i.1.prop
    exact fun hq => offered v b (⟨q,hq⟩,⟨y,hy⟩)
  have neg : offers v (fun i => -b i) = mirror A := by
    refine Eq.trans ?_ (congrArg mirror base)
    rw [mirror,offers,offers,image_image]
    rfl
  have sp : offers v (fun i => b i + f i) = spread A s := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact mem_image₂.mpr ⟨_,i.1.prop,_,i.2.prop,rfl⟩
    intro hq
    obtain ⟨z,hz,x,hx,rfl⟩ := mem_image₂.mp hq
    exact offered v (fun i => b i + f i) (⟨z,hz⟩,⟨x,hx⟩)
  have co : offers v f = lines (vec A) (fun _ => s) := by
    ext q
    rw [mem_lines]
    constructor
    · intro hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact ⟨i.1,i.2.prop,rfl⟩
    rintro ⟨i,hi,e⟩
    exact mem_image.mpr ⟨(i,⟨q.2,hi⟩),mem_univ _,Prod.ext e rfl⟩
  have t := common p (vec A) h (show s.Nonempty from ⟨_,hy⟩)
  rw [← co,present _ _ _ hv] at t
  have u := add_le v p b f hv hp
  have g := add_le v p (fun i => b i + f i) (fun i => -b i) hv hp
  rw [show (fun i => b i + f i + -b i) = f by funext i; abel] at g
  have e := present p v b hv
  rw [base] at e
  rw [← t,← sp,← neg,e,present _ _ _ hv,present _ _ _ hv]
  exact ⟨u,g⟩

end AtgCheck.Scored
