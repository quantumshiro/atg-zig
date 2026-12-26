import AtgCheck.FeedbackIncident

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Balance

namespace Messages
variable {T Q limit pw : ℕ} (m : Matrix T)

/-- A route of the entire tape, in whole Q-bit units, including
all filler positions. The unordered choice of local port is free. -/
structure Placement (m : Matrix T) (Q limit pw : ℕ) where
  tape : Tape (total (units m Q))
  limit_eq : tape.capacity*Q = limit
  size_eq : tape.size*Q = T*pw
  route : Fin tape.size ≃ Fin T × Fin (pw/Q)
  sends : ∀ x, (route (source (units m Q) tape x)).1 = (ends (units m Q) x).1

lemma Placement.layout (p : Placement m Q limit pw) (x : Raw (units m Q)) :
    (p.route (p.tape.first (concat (units m Q) x))).1 = x.1 ∧
    (p.route (p.tape.second (concat (units m Q) x))).1 = x.2.1 :=
  ⟨p.sends (.inl x),p.sends (.inr x)⟩

theorem place_units (t : 0 < T) (q : 0 < Q) (div : Q ∣ limit) (port : Q ∣ pw)
    (cap : 2*limit ≤ T*pw) (h : total (packed Q m) ≤ limit)
    (each : ∀ i, incident (packed Q m) i*T ≤ 2*limit) :
    Nonempty (Placement m Q limit pw) := by
  have a : total (units m Q) ≤ limit/Q :=
    (Nat.le_div_iff_mul_le q).mpr ((intervals m Q).1.trans_le h)
  have b : T*(pw/Q)*Q = T*pw := by rw [mul_assoc,Nat.div_mul_cancel port]
  have c : 2*(limit/Q) ≤ T*(pw/Q) := by
    apply Nat.le_of_mul_le_mul_right _ q
    rwa [b,mul_assoc,Nat.div_mul_cancel div]
  let tape : Tape (total (units m Q)) := ⟨limit/Q,T*(pw/Q),a,c⟩
  have d (i) : incident (units m Q) i ≤ pw/Q := by
    rw [Nat.le_div_iff_mul_le q,(intervals m Q).2]
    exact Nat.le_of_mul_le_mul_right (((each i).trans cap).trans_eq (mul_comm ..)) t
  obtain ⟨e,h'⟩ := buckets _ d tape rfl
  exact ⟨⟨tape,Nat.div_mul_cancel div,b,e,fun x => (congrArg Prod.fst (h' x)).trans rfl⟩⟩

end Messages
end Balance
end AtgCheck.Feedback
