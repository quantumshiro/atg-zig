import AtgCheck.CompactBanks

/-! Lemma 10.2. Bounds include both endpoint degrees, a greedy scan,
insertion and deletion of reserve incidences, and a queue with at most
one insertion per reserve output. The fixed advice is prepared offline. -/
noncomputable section
namespace AtgCheck.Compact
open scoped Classical
open Finset
variable {n m d c M t a b : ℕ}

def cap (C : ℕ) := 128*C + (32*C+1)*(degree (32*C)+6)
def Bounded (A : Fin n → Fin m → Prop) (k : ℕ) :=
  (∀ i, (univ.filter (A i)).card ≤ k) ∧ (∀ j, (univ.filter fun i => A i j).card ≤ k)

lemma outside {u : ℕ} (f : Table n m d) (h : Capped f u) (v : ℕ) :
    (univ.filter fun i => ∃ j, (f i j).val = v).card ≤ u := by
  by_cases e : v<m
  · apply le_trans _ (h ⟨v,e⟩)
    apply le_trans _ (card_image_le (f:=Prod.fst))
    apply card_le_card
    intro i hi
    obtain ⟨j,r⟩ := (mem_filter.mp hi).2
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,Fin.ext r⟩,rfl⟩
  have none : (univ.filter fun i => ∃ j, (f i j).val = v) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨j,r⟩ := (mem_filter.mp hi).2
    exact e (r ▸ (f i j).isLt)
  simp [none]

lemma Banks.bounds (p : Banks n m c M) :
    Bounded (Adjacent p) ((c+1)*(degree c+6)) := by
  constructor
  · intro i
    let v (k : Fin (degree c)) := (p.main i k).val
    let w (l : Fin 6) := 10*M+M+(p.reserve i l).val
    have bound : (univ.image v ∪ univ.image w).card ≤ degree c+6 :=
      (card_union_le ..).trans (by
        simpa only [card_univ,Fintype.card_fin] using
          Nat.add_le_add (card_image_le (s:=univ) (f:=v)) (card_image_le (s:=univ) (f:=w)))
    apply le_trans _ (Nat.le_mul_of_pos_left (degree c+6) (Nat.succ_pos c))
    apply le_trans _ bound
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro j hj
    rcases (mem_filter.mp hj).2 with ⟨k,h⟩ | ⟨l,h⟩
    · exact mem_union_left _ (mem_image.mpr ⟨k,mem_univ _,h.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨l,mem_univ _,h.symm⟩)
  intro j
  have d := outside _ p.cap j.val
  have e := outside _ p.limit (j.val-(10*M+M))
  apply le_trans _ (show c*degree c+c*6 ≤ (c+1)*(degree c+6) by nlinarith)
  apply le_trans _ ((card_union_le ..).trans (Nat.add_le_add d e))
  apply card_le_card
  intro i hi
  rcases (mem_filter.mp hi).2 with ⟨k,h⟩ | ⟨l,h⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,k,h.symm⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,l,by omega⟩)

/-- Including an initial read of every stored edge. Charges are
linear in the number of outputs for a fixed ratio C. -/
theorem work {C : ℕ} (hn : n ≤ C*m) (hd : d ≤ cap C) :
    3*n*d + 2*n + 4*m ≤ (3*C*cap C + 2*C + 4)*m := by
  have := Nat.mul_le_mul hn hd
  nlinarith

lemma complete (hm : 0<m) (s : Finset (Fin n)) (hs : s.card ≤ m/2) :
    Feasible (fun _ : Fin n => fun _ : Fin m => True) s := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card s ≤ Fintype.card (Fin m) by simp only [Fintype.card_coe,Fintype.card_fin]; omega)
  let g (i) := if h : i ∈ s then e ⟨i,h⟩ else (⟨0,hm⟩ : Fin m)
  refine ⟨g,?_,fun _ _ => trivial⟩
  intro i hi j hj h
  exact congrArg Subtype.val (e.injective (by simpa only [g,dif_pos (mem_coe.mp hi),dif_pos (mem_coe.mp hj)] using h :
    e ⟨i,hi⟩ = e ⟨j,hj⟩))

/-- For all positive sizes, choose the graph once, before seeing the
active set. Use the complete graph only in the bounded-size case. -/
theorem compaction {C : ℕ} (hc : 1 ≤ C) (hn : 0<n) (hm : 0<m) (h : n ≤ C*m) :
    ∃ A : Fin n → Fin m → Prop, Bounded A (cap C) ∧
      (∀ s : Finset (Fin n), s.card ≤ m/2 → Feasible A s) ∧
      (128 ≤ m → ∃ p : Banks n m (32*C) (m/16), A = Adjacent p) := by
  by_cases big : 128 ≤ m
  · have le : n ≤ 32*C*(m/16) := by
      have k := Nat.mul_le_mul_left C (show m ≤ 32*(m/16) by omega)
      exact h.trans (k.trans_eq (by ring))
    obtain ⟨p⟩ := banks (by positivity : 0 < 32*C) big rfl le
    refine ⟨Adjacent p,⟨?_,?_⟩,p.assign hn (by positivity),fun _ => ⟨p,rfl⟩⟩
    · intro i
      exact (p.bounds.1 i).trans (Nat.le_add_left ..)
    intro j
    exact (p.bounds.2 j).trans (Nat.le_add_left ..)
  refine ⟨fun _ _ => True,⟨?_,?_⟩,complete hm,fun h => (big h).elim⟩
  · intro i
    simp only [filter_true,card_univ,Fintype.card_fin,cap]
    omega
  intro j
  simp only [filter_true,card_univ,Fintype.card_fin,cap]
  have le := Nat.mul_le_mul_left C (show m≤128 by omega)
  rw [mul_comm C 128] at le
  omega

theorem real_ratio (C : ℝ) (hn : 0<n) (hm : 0<m) (h : (n:ℝ) ≤ C*m) :
    ∃ A : Fin n → Fin m → Prop, Bounded A (cap (max 1 ⌈C⌉₊)) ∧
      (∀ s : Finset (Fin n), s.card ≤ m/2 → Feasible A s) := by
  have c : C ≤ ((max 1 ⌈C⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil C).trans (by exact_mod_cast (le_max_right 1 ⌈C⌉₊))
  have size : n ≤ max 1 ⌈C⌉₊*m := by
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg m))
  obtain ⟨A,b,f,_⟩ := compaction (le_max_left ..) hn hm size
  exact ⟨A,b,f⟩

end AtgCheck.Compact
