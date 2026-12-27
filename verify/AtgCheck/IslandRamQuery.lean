import AtgCheck.IslandRamAdvice

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! A full dictionary lookup. The compiler folds constant pins into
the table base, writes the address to scratch and follows that pointer.
A zero row rejects before the parity update. -/

structure Query where
  fields : List Piece
  table : Advice.Table
  plus : ℕ

namespace Query
open Fields
variable {b slot : ℕ} {m : Mem} {s : State} (q : Query)

def offset := q.table.base + constant q.fields
def key (m : Mem) := q.table.base + Word.binary (digits m q.fields)

def add : List Act :=
  if active q.fields then if q.offset=0 then [] else [.add q.plus] else [.lit q.offset]

def address (b slot : ℕ) := code b slot false q.fields ++ q.add

def fetch (slot : ℕ) : List Act := [.store slot,.follow slot,.guard,.sign]

def issue (b slot : ℕ) := q.address b slot ++ fetch slot

structure Valid (b slot : ℕ) (m : Mem) : Prop where
  ready : Fields.Valid b slot m q.fields
  count : size q.fields = q.table.len
  installed : q.table.Resident b slot m
  operands : active q.fields = true → q.offset ≠ 0 → q.plus ≠ slot ∧ m q.plus = q.offset

variable {q}
lemma Valid.small (h : q.Valid b slot m) : size q.fields ≤ b := by
  rw [h.count]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_left _ _).trans h.installed.1)

lemma Valid.range (h : q.Valid b slot m) :
    q.key m < 2^b ∧ q.key m < slot := by
  have w := Word.bound (digits m q.fields)
  rw [length,h.count] at w
  exact ⟨(Nat.add_lt_add_left w _).trans_le h.installed.1,
    (Nat.add_lt_add_left w _).trans_le h.installed.2.1⟩

theorem Valid.compute (h : q.Valid b slot m) (r : Stable slot m s) :
    Stable slot m (state b s (q.address b slot)) ∧
    weight b s (q.address b slot) = 1 ∧
    (state b s (q.address b slot)).acc = q.key m := by
  obtain ⟨z,w,c⟩ := result q.fields h.ready h.small r
  rw [address,state_append,weight_append,w,one_mul]
  have e : q.key m = q.offset + dynamic m q.fields := by
    rw [key,offset,binary,Nat.add_assoc]
  by_cases a : active q.fields = true
  · rw [if_pos a] at c
    by_cases d : q.offset=0
    · rw [add,if_pos a,if_pos d,state,weight,e,d,Nat.zero_add]
      exact ⟨z,rfl,c⟩
    obtain ⟨i,j⟩ := h.operands a d
    rw [add,if_pos a,if_neg d,state,state,State.update]
    refine ⟨z.put _,rfl,?_⟩
    rw [State.put,c,z _ i,j,Nat.add_comm,←e,Nat.mod_eq_of_lt h.range.1]
  rw [if_neg a] at c
  rw [add,if_neg a,state,state,State.update]
  exact ⟨z.put _,rfl,by rw [State.put,e,←c,Nat.add_zero]⟩

lemma fetch_value (r : Stable slot m s) (diff : s.acc ≠ slot) :
    Stable slot m (state b s (fetch slot)) ∧
    weight b s (fetch slot) = Advice.score (m s.acc) := by
  have e : Function.update s.mem slot s.acc s.acc = m s.acc :=
    (Function.update_of_ne diff _ _).trans (r _ diff)
  refine ⟨r.write (b:=b),?_⟩
  simp [fetch,weight,State.weight,State.update,State.put,Advice.score,e]

theorem Valid.terminal (h : q.Valid b slot m) (r : Stable slot m s)
    (args : Tasks.Code.Vec Bool q.table.len) (eq : digits m q.fields = args.val)
    (known : (⟨q.table.nodes,args⟩ : Tasks.Key) ∈ q.table.keys) :
    Stable slot m (state b s (q.issue b slot)) ∧
    weight b s (q.issue b slot) = Tasks.answer ⟨q.table.nodes,args⟩ := by
  obtain ⟨z,w,c⟩ := h.compute r
  obtain ⟨u,v⟩ := fetch_value (b:=b) z (c ▸ h.range.2.ne)
  rw [issue,state_append,weight_append,w,one_mul,v,c,key,eq]
  exact ⟨u,q.table.lookup h.installed (Stable.init (s:=⟨0,m⟩) rfl) args known⟩

end Query
end AtgCheck.IslandRam
