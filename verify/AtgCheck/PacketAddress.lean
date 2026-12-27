import AtgCheck.PacketProgram

/-! A uniform script writes the initial key tape once, then reads
it in query order. The unused marker and answer cells are harmless
initialization overhead. -/
noncomputable section
namespace AtgCheck.Packets
open Tasks Finset
open scoped Classical

def storage (n : ℕ) (x : ℕ → Bool) (u t : ℕ) : Tape where
  top := u
  low := t
  address i := if i.val < n then i.val else i.val-n
  init i := if i.val < n then some (x i.val) else none

variable {n j u t : ℕ} (x : ℕ → Bool)
def writeRead (h : 2*n ≤ 2^(u+t)) (small : j<n) :
    (storage n x u t).Source (n+j) (x j) where
  write := ⟨j,by change j < 2^(u+t);omega⟩
  read := ⟨n+j,by change n+j < 2^(u+t);omega⟩
  time := rfl
  early := by change j<n+j;omega
  data := by simp [storage,small]
  fetch := by simp [storage]
  same := by simp [storage,small]
  readonly := by
    intro i l r e
    change j < i.val at l
    change i.val < n+j at r
    simp only [storage] at e ⊢
    split_ifs at * <;> first | rfl | omega

structure Order (P T : Type) where
  rank : P → ℕ
  distinct : Function.Injective rank
  owner : P → T
  list : P → List Bool

namespace Order
variable {P T : Type} [Fintype P] (s : Order P T)

def weight (p : P) := (s.list p).length+2
def owned (t : T) := univ.filter fun p => s.owner p=t
def before (p : P) := (s.owned (s.owner p)).filter fun q => s.rank q < s.rank p
def volume (t : T) := ∑ p ∈ s.owned t, s.weight p
def atKey (p : P) := ∑ q ∈ s.before p, s.weight q

lemma end_le {p : P} {U : Finset P} (inc : insert p (s.before p) ⊆ U) :
    s.atKey p + s.weight p ≤ ∑ q ∈ U, s.weight q := by
  have miss : p ∉ s.before p := by simp [before]
  rw [atKey,add_comm,←sum_insert miss]
  exact sum_le_sum_of_subset inc

theorem fits (p : P) : s.atKey p + s.weight p ≤ s.volume (s.owner p) :=
  s.end_le (insert_subset (by simp [owned]) (filter_subset ..))

theorem earlier {p q : P} (same : s.owner p = s.owner q) (lt : s.rank p < s.rank q) :
    s.atKey p + s.weight p ≤ s.atKey q := by
  apply s.end_le
  refine insert_subset (by simp [before,owned,same,lt]) ?_
  intro j hj
  obtain ⟨a,b⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨same ▸ a,b.trans lt⟩

abbrev Index := Σ p : P, Fin (s.list p).length
def loc (i : s.Index) := (s.owner i.1,s.atKey i.1+(i.2.val+1))

theorem nonoverlap : Function.Injective s.loc := by
  rintro ⟨p,i⟩ ⟨q,j⟩ e
  obtain ⟨h,f⟩ := Prod.mk.inj e
  change s.owner p=s.owner q at h
  change s.atKey p+(i.val+1)=s.atKey q+(j.val+1) at f
  rcases lt_trichotomy (s.rank p) (s.rank q) with l|u|l
  · have z := s.earlier h l
    unfold weight at z
    omega
  · obtain rfl := s.distinct u
    have : i=j := Fin.ext (by omega)
    rw [this]
  · have z := s.earlier h.symm l
    unfold weight at z
    omega

def tape (t : T) (i : ℕ) :=
  Function.extend s.loc (fun q => (s.list q.1).get q.2) (fun _ => false) (t,i)

theorem tape_at (p : P) (i : Fin (s.list p).length) :
    s.tape (s.owner p) (s.atKey p+(i.val+1)) = (s.list p).get i :=
  s.nonoverlap.extend_apply _ _ ⟨p,i⟩

end Order
end AtgCheck.Packets
