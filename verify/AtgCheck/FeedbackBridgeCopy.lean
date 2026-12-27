import AtgCheck.FeedbackBridgeReduction

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! The deterministic copy routine. The first d cycles initialize
one cell for each read-only bit. The second d cycles execute a copy
or a zero instruction. No side trace is evaluated by this routine. -/
namespace Copy
variable {d : ℕ} (p q : Word d)

def height (d : ℕ) := Nat.clog 2 (2*d)
def pc (d j : ℕ) := if j<d then j else j-d

def transition (n : ℕ) (u : Word d) (v : ℕ) : Word d × ℕ :=
  if h : n<d then (u,(q ⟨n,h⟩).toNat) else
    (fun i => if d+i.val=n then p i && decide (v=1) else u i,v)

def machine : RAM (Word d) ℕ ℕ (height d) where
  initial _ := false
  address i _ := pc d i.val
  step i := transition p q i.val

def memory (n : ℕ) (j : ℕ) :=
  if h : j<d ∧ j<n then (q ⟨j,h.1⟩).toNat else 0

def state (n : ℕ) : Word d :=
  fun i => if d+i.val<n then p i && q i else false

lemma read (i : Fin d) (n : ℕ) (h : d ≤ n) :
    memory q n i.val = (q i).toNat := by
  rw [memory,dif_pos ⟨i.isLt,i.isLt.trans_le h⟩]

lemma cycle (n : ℕ) :
    (transition p q n (state p q n) (memory q n (pc d n))).1 = state p q (n+1) := by
  ext i
  by_cases j : n<d
  · simp [transition,j,state,show ¬d+i.val<n by omega,show ¬d+i.val<n+1 by omega]
  rw [transition,dif_neg j]
  by_cases h : d+i.val=n
  · have r : pc d n = i.val := by rw [pc,if_neg j];omega
    simp [h,state,r,read q i n (not_lt.mp j)]
  simp [state,h,show (d+i.val<n+1) ↔ (d+i.val<n) by omega]

lemma access (n : ℕ) :
    (fun j => if pc d n=j then (transition p q n (state p q n) (memory q n (pc d n))).2
      else memory q n j) = memory q (n+1) := by
  funext i
  by_cases h : n<d
  · rw [pc,if_pos h,transition,dif_pos h]
    by_cases k : n=i
    · subst i
      simp [memory,h]
    rw [if_neg k,memory,memory]
    simp [show (i<n+1) ↔ (i<n) by omega]
  rw [transition,dif_neg h]
  have a : memory q (n+1) i = memory q n i := by
    by_cases k : i<d
    · exact (read q ⟨i,k⟩ _ (by omega)).trans (read q ⟨i,k⟩ _ (by omega)).symm
    simp [memory,k]
  rw [a]
  split
  · exact congrArg (memory q n) ‹_›
  rfl

lemma dec {P : Prop} (u v : Decidable P) (x y : ℕ) :
    @ite ℕ P u x y = @ite ℕ P v x y := by rw [Subsingleton.elim u v]

theorem replay (i : RAM.Clock (height d)) :
    (machine p q).run i = (state p q i.val,memory q i.val) := by
  induction i using Fin.induction with
  | zero =>
    rw [RAM.start]
    apply Prod.ext <;> ext <;> simp [machine,memory,state]
  | succ i ih =>
    rw [RAM.next,ih]
    refine Prod.ext (cycle p q i.val) ?_
    ext j
    have h := congrFun (access p q i.val) j
    apply Eq.trans _ h
    exact dec _ _ _ _

def output := (machine p q).states (Fin.last _)
def program (d : ℕ) : Word d := fun _ => true

theorem copies : output (program d) q = q := by
  rw [output,RAM.states,replay]
  ext i
  have m : 2*d ≤ 2^height d := Nat.le_pow_clog (by decide) _
  simp [state,program,show d+i.val < 2^height d by omega]

end Copy

namespace Copy
variable {d : ℕ}

theorem self (q : Word d) : output q q = q := by
  rw [output,RAM.states,replay]
  ext i
  have m : 2*d ≤ 2^height d := Nat.le_pow_clog (by decide) _
  simp [state,show d+i.val < 2^height d by omega]

theorem cycles (q : 0<d) : 2*d ≤ 2^height d ∧ 2^height d ≤ 4*d := by
  have p : 0 < height d := Nat.clog_pos (by decide) (by omega)
  have e : 2^(height d-1) < 2*d := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  rw [show 2^height d = 2^(height d-1)*2 by rw [←pow_succ,Nat.sub_add_cancel p]]
  omega
end Copy
end Bridge
end AtgCheck.Feedback
