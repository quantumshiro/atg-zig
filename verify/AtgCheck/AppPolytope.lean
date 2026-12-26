import AtgCheck.AppSoftplus

/-! The scalar optimum depends only on the convex hull. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def dilate (c : ℝ) (s : Finset (Pos E)) := s.image (fun b => c • b)

lemma dilate_ne (c : ℝ) (h : s.Nonempty) : (dilate c s).Nonempty := h.image _

lemma dilate_mink (c : ℝ) (s t : Finset (Pos E)) :
    dilate c (mink s t) = mink (dilate c s) (dilate c t) := by
  ext q
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := mink_mem.mp hz
    exact mink_mem.mpr ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,_,mem_image.mpr ⟨y,hy,rfl⟩,(smul_add ..).symm⟩
  intro h
  obtain ⟨u,hu,v,hv,rfl⟩ := mink_mem.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨_,mink_mem.mpr ⟨x,hx,y,hy,rfl⟩,smul_add ..⟩

lemma Zonotope.dilate {s : Finset (Pos E)} (h : Zonotope s) (c : ℝ) :
    Zonotope (Scored.dilate c s) := by
  induction h with
  | segment x y => simpa [Scored.dilate] using Zonotope.segment (c • x) (c • y)
  | add _ _ i j => rw [dilate_mink]; exact i.add j

variable (p : Price K E)

lemma scalar_dilate (hp : Conic p) (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    scalar p (dilate c s) = c * scalar p s := by
  let := enumerate s
  let := hs.to_subtype
  have eq : univ.image (fun q : s => q.val) = s := by ext; simp
  have e : dilate c s = univ.image (fun q : s => c • q.val) := by
    exact (congrArg (dilate c) eq.symm).trans (image_image ..)
  rw [e,scalar_present,scale _ _ (fun q : s => q.val) (ones_span K s) hp hc,← scalar_present,eq]

lemma scalar_mink_le (hp : Conic p) (hs : s.Nonempty) (ht : t.Nonempty) :
    scalar p (mink s t) ≤ scalar p s + scalar p t := by
  simpa [spread_line,scalar] using (spread_bounds p (line_full K hs) hp ht).1

lemma scalar_insert (hp : Conic p) {x : Pos E} (h : x ∈ convexHull ℝ (s : Set (Pos E))) :
    scalar p (insert x s) ≤ scalar p s := by
  suffices convexHull ℝ (s : Set (Pos E)) ⊆ {x | scalar p (insert x s) ≤ scalar p s} from this h
  apply convexHull_min
  · intro y hy
    simp [Finset.insert_eq_of_mem (show y ∈ s from hy)]
  rintro y (hy : scalar p (insert y s) ≤ scalar p s) z (hz : scalar p (insert z s) ≤ scalar p s)
    a b ha hb hsum
  let U := dilate a (insert y s)
  let V := dilate b (insert z s)
  have g : insert (a • y + b • z) s ⊆ mink U V := by
    intro q hq
    rw [mink_mem]
    rcases mem_insert.mp hq with rfl|ht
    · exact ⟨_,mem_image.mpr ⟨y,mem_insert_self ..,rfl⟩,_,
        mem_image.mpr ⟨z,mem_insert_self ..,rfl⟩,rfl⟩
    exact ⟨_,mem_image.mpr ⟨q,mem_insert_of_mem ht,rfl⟩,_,
      mem_image.mpr ⟨q,mem_insert_of_mem ht,rfl⟩,by rw [← add_smul,hsum,one_smul]⟩
  refine (scalar_mono p (insert_nonempty ..) g).trans
    ((scalar_mink_le p hp (dilate_ne _ (insert_nonempty ..))
      (dilate_ne _ (insert_nonempty ..))).trans ?_)
  rw [scalar_dilate p hp (insert_nonempty ..) ha,scalar_dilate p hp (insert_nonempty ..) hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)).trans
    (by rw [← add_mul,hsum,one_mul])

theorem scalar_hull (hp : Conic p) (hs : s.Nonempty)
    (h : ∀ x ∈ s, x ∈ convexHull ℝ (t : Set (Pos E))) : scalar p s ≤ scalar p t := by
  refine (scalar_mono p hs (show s ⊆ s ∪ t from subset_union_left)).trans ?_
  clear hs
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s _ ih =>
    rw [Finset.insert_union]
    apply le_trans _ (ih (fun _ hq => h _ (mem_insert_of_mem hq)))
    exact scalar_insert _ hp (convexHull_mono (Finset.coe_subset.mpr subset_union_right)
      (h x (mem_insert_self ..)))

end AtgCheck.Scored
