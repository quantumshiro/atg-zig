import AtgCheck.FeedbackTransfer

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Balance

/-! Concatenation counts a local message once in the public word
and twice at its own processor. Empty matrix entries stay empty. -/

namespace Messages
variable {T Q limit : ℕ}

def pad (Q b : ℕ) : ℕ := Q*(b/Q) + if b%Q=0 then 0 else Q

lemma bounds (hq : 0 < Q) (b : ℕ) : b ≤ pad Q b ∧ pad Q b ≤ b+Q := by
  have u := Nat.mod_add_div b Q
  have k := Nat.mod_lt b hq
  rw [pad]
  split <;> omega

lemma aligned (Q b : ℕ) : Q ∣ pad Q b := by
  apply dvd_add (dvd_mul_right _ _)
  split <;> simp

abbrev Matrix (T : ℕ) := Fin T → Fin T → ℕ

def total (m : Matrix T) := ∑ i, ∑ j, m i j
def incident (m : Matrix T) (i : Fin T) := ∑ j, (m i j + m j i)
def packed (Q : ℕ) (m : Matrix T) : Matrix T := fun i j => pad Q (m i j)

theorem double (m : Matrix T) : ∑ i, incident m i = 2 * total m := by
  simp only [incident,sum_add_distrib,total,two_mul]
  exact congrArg (_ + ·) (sum_comm)

lemma total_le (m : Matrix T) (t : 0 < T) (h : ∀ i, incident m i * T ≤ limit) :
    2 * total m ≤ limit := by
  have q := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [←sum_mul,double,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm T] at q
  exact le_of_mul_le_mul_right q t

theorem total_pad (m : Matrix T) (hq : 0 < Q) :
    total (packed Q m) ≤ total m + T*T*Q := by
  have q := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => (bounds hq (m i j)).2))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,←mul_assoc] at q
  exact q

theorem incident_pad (m : Matrix T) (hq : 0 < Q) (i : Fin T) :
    incident (packed Q m) i ≤ incident m i + 2*T*Q := by
  have l := sum_le_sum (s:=univ) (fun j _ => add_le_add
    (bounds hq (m i j)).2 (bounds hq (m j i)).2)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at l
  simp only [incident,packed,sum_add_distrib]
  linarith only [l]

theorem room (m : Matrix T) (hq : 0 < Q) (t : 0 < T)
    (h : ∀ i, incident m i * T ≤ limit) (w : 2*T*T*Q ≤ limit) :
    total (packed Q m) ≤ limit ∧ Q ∣ total (packed Q m) ∧
    ∀ i, incident (packed Q m) i*T ≤ 2*limit ∧ Q ∣ incident (packed Q m) i := by
  refine ⟨?_,dvd_sum fun i _ => dvd_sum fun j _ => aligned _ _,fun i =>
    ⟨?_,dvd_sum fun j _ => dvd_add (aligned _ _) (aligned _ _)⟩⟩
  · linarith only [w,total_le m t h,total_pad m hq]
  linarith only [w,h i,Nat.mul_le_mul_right T (incident_pad m hq i)]

end Messages
end Balance
end AtgCheck.Feedback
