import AtgCheck.AppBlockDet

/-! A literal determinant of the tensor-product columns in the order
(input, color) equals the signed product of color minors. This is the
formula implemented by exterior.coefficient over any field. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

structure Relabel (f : I → J) (s : Row I) (t : Row J) : Prop where
  inj : Function.Injective f
  kept (i) : t (f i) = s i
  dropped (j) : j ∉ Set.range f → t j = 0

variable {s : Row I} {z : Row J} {f : I → J}

lemma Relabel.map (h : Relabel f s z) {e : R → I} (p : Picks e s) : Picks (f ∘ e) z := by
  refine ⟨h.inj.comp p.inj,fun j => ?_⟩
  constructor
  · intro hz
    have t : j ∈ Set.range f := by
      by_contra bad
      exact zero_ne_one ((h.dropped j bad).symm.trans hz)
    obtain ⟨i,rfl⟩ := t
    obtain ⟨r,rfl⟩ := (p.hit i).mp ((h.kept i).symm.trans hz)
    exact ⟨r,rfl⟩
  rintro ⟨r,rfl⟩
  exact (h.kept _).trans (p.on r)

lemma Relabel.descend (h : Relabel f s z) {g : R → J} (p : Picks g z) :
    ∃ e : R → I, Picks e s ∧ f ∘ e = g := by
  have t (r) : g r ∈ Set.range f := by
    by_contra bad
    exact zero_ne_one ((h.dropped _ bad).symm.trans (p.on r))
  choose e he using t
  refine ⟨e,⟨fun a b eq => p.inj ((he a).symm.trans ((congrArg f eq).trans (he b))),?_⟩,funext he⟩
  intro i
  rw [← h.kept,p.hit]
  exact exists_congr fun r => by rw [← he,h.inj.eq_iff]

variable [Fintype I] [LinearOrder I] [LinearOrder J] [Fintype R] [LinearOrder R]

lemma relabel_det (v : Columns K J R) (h : Relabel f s z) :
    determinant (v ∘ f) s = phase K (inversions f s) * determinant v z := by
  by_cases hp : ∃ e : R → I, Picks e s
  · obtain ⟨e,p⟩ := hp
    rw [determinant_eq _ p,determinant_eq _ (h.map p),p.compose h.inj,phase_add]
    have eq : minor (v ∘ f) e = minor v (f ∘ e) := rfl
    rw [eq,← mul_assoc,mul_left_comm,phase_sq,mul_one]
  have no : ¬ ∃ g : R → J, Picks g z := by
    rintro ⟨g,p⟩
    obtain ⟨e,q,_⟩ := h.descend p
    exact hp ⟨e,q⟩
  simp [determinant,hp,no]

def turn (p : I ×ₗ J) : J ×ₗ I := toLex ((ofLex p).2,(ofLex p).1)

lemma transpose_sign (s : Sheet I n) :
    inversions (turn : I ×ₗ Fin n → Fin n ×ₗ I) (collect s) = braid s := by
  rw [inversions,upper_lex]
  have same (i : I) :
      upper (fun a b : Fin n => revBit turn (toLex (i,a)) (toLex (i,b)) *
        (s i a * s i b)) = 0 := by
    apply Eq.trans (ExteriorCost.upper_congr (g := fun _ _ => 0) ?_)
    · simp [upper]
    intro a b l
    simp [revBit,turn,Prod.Lex.toLex_lt_toLex,l.not_gt]
  simp only [collect,ofLex_toLex,same,sum_const_zero,zero_add]
  refine ExteriorCost.upper_congr fun i j h => ?_
  rw [sum_comm,cross,upper]
  simp [revBit,turn,Prod.Lex.toLex_lt_toLex,h.not_gt,sum_filter]

def tensorColumns (v : Columns K I R) (n : ℕ) : Columns K (I ×ₗ Fin n) (Fin n ×ₗ R) :=
  block (fun _ => v) ∘ turn

theorem coefficient (v : Columns K I R) (s : Sheet I n) :
    determinant (tensorColumns v n) (collect s) = signed (determinant v) s := by
  have e : Relabel turn (collect s) (collect (row s)) := by
    refine ⟨fun i j h => congrArg turn h,fun _ => rfl,fun j bad => ?_⟩
    exact (bad ⟨turn j,rfl⟩).elim
  rw [tensorColumns,relabel_det _ e,transpose_sign,determinant_block,group_collect]
  rfl

end AtgCheck.Scored
