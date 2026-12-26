import AtgCheck.ProbePositions

/-! Greedy color separation for the fixed subdivision. The two endpoint blocks can veto at most half of the colors together. The selector is abstract so a fast table and a full scan have the same capacity proof. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Colors
variable {D K L : ℕ} {B R : Type} [Fintype R] [NeZero D]

def Load (f : R → B) (L : ℕ) := ∀ b, (univ.filter fun i => f i = b).card ≤ L

def slot (f : R → B) (b : B) (c : R → Fin D) (u : Fin D) (s : Finset R) :=
  s.filter fun i => f i = b ∧ c i = u

def Fits (f : R → B) (c : R → Fin D) (s : Finset R) (K : ℕ) :=
  ∀ b u, (slot f b c u s).card ≤ K

def full (f : R → B) (b : B) (c : R → Fin D) (s : Finset R) (K : ℕ) :=
  univ.filter fun u => K ≤ (slot f b c u s).card

omit [NeZero D] in
lemma block (h : D*K = 4*L) (k : 0 < K) {f : R → B} (size : Load f L)
    (b : B) (c : R → Fin D) (s : Finset R) : 4*(full f b c s K).card ≤ D := by
  let t := s.filter (fun i => f i = b)
  have eq (u : Fin D) : slot f b c u s = t.filter (fun i => c i = u) := by
    simp [slot,t,filter_filter]
  have e : (full f b c s K).card * K ≤ ∑ u ∈ full f b c s K, (slot f b c u s).card := by
    exact (card_nsmul_le_sum _ _ _ (fun _ h => (mem_filter.mp h).2))
  simp only [eq] at e
  have bound : (full f b c s K).card * K ≤ L := by
    refine e.trans ?_
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le ..).trans ((card_le_card (filter_subset_filter _ (subset_univ s))).trans
      (size b))
  exact Nat.le_of_mul_le_mul_right (by rw [mul_assoc,h];exact Nat.mul_le_mul_left 4 bound) k

structure Pick (R : Type) (D : ℕ) where
  get : R → Finset (Fin D) → Finset (Fin D) → Fin D
  valid (i : R) (s t : Finset (Fin D)) : 4*s.card ≤ D → 4*t.card ≤ D →
    get i s t ∉ s ∪ t

def first (R : Type) (D : ℕ) [NeZero D] : Pick R D where
  get _ s t := ((s ∪ t)ᶜ.toList.head?).getD 0
  valid i s t a b := by
    have d := NeZero.pos D
    have h : ((s ∪ t)ᶜ).Nonempty := by
      rw [← card_pos,card_compl,Fintype.card_fin]
      have := card_union_le s t
      omega
    have z : ((s ∪ t)ᶜ).toList ≠ [] := by simpa using h.ne_empty
    rw [List.head?_eq_some_head z,Option.getD_some]
    exact mem_compl.mp (mem_toList.mp (List.head_mem z))

def assign (f g : R → B) (p : Pick R D) (K : ℕ) : List R → R → Fin D
  | [] => fun _ => 0
  | i :: l =>
    let c := assign f g p K l
    Function.update c i (p.get i (full f (f i) c l.toFinset K) (full g (g i) c l.toFinset K))

omit [Fintype R] [NeZero D] in
lemma insert {s : Finset R} {i : R} {f : R → B} {c : R → Fin D} {a : Fin D}
    (h : Fits f c s K) (absent : i ∉ s) (ok : a ∉ full f (f i) c s K) :
    Fits f (Function.update c i a) (insert i s) K := by
  intro b u
  have prev : slot f b (Function.update c i a) u s = slot f b c u s := by
    apply filter_congr
    intro j hj
    rw [Function.update_of_ne (show j ≠ i by intro e;exact absent (e ▸ hj))]
  unfold slot at prev ⊢
  rw [filter_insert,prev,Function.update_self]
  split
  next e =>
    obtain ⟨rfl,rfl⟩ := e
    have le : (slot f (f i) c a s).card < K :=
      lt_of_not_ge (fun t => ok (mem_filter.mpr ⟨mem_univ _,t⟩))
    exact (card_insert_le ..).trans le
  exact h b u

theorem fit (h : D*K = 4*L) (k : 0 < K) {f g : R → B} (a : Load f L) (b : Load g L)
    (p : Pick R D) (l : List R) (hl : l.Nodup) :
    Fits f (assign f g p K l) l.toFinset K ∧ Fits g (assign f g p K l) l.toFinset K := by
  induction l with
  | nil => simp [Fits,slot]
  | cons i l ih =>
    obtain ⟨e,n⟩ := List.nodup_cons.mp hl
    have x : i ∉ l.toFinset := by simpa using e
    let c := assign f g p K l
    have y := p.valid i _ _ (block h k a (f i) c l.toFinset) (block h k b (g i) c l.toFinset)
    rw [assign,List.toFinset_cons]
    exact ⟨insert (ih n).1 x (fun z => y (mem_union_left _ z)),
      insert (ih n).2 x (fun z => y (mem_union_right _ z))⟩

end Colors

end AtgCheck.Probe
