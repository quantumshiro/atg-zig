import AtgCheck.RoutePaths

/-! Every detour needed by a read or reset is present at the
operation site, including all controller accesses during resets. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
variable {P : Drawing}

namespace Drawing

lemma early (P : Drawing) : P.last ≤ 2/3-P.δ := by
  linarith only [P.small,P.endA]
lemma late (P : Drawing) : 2/3-P.δ ≤ 2/3 := by linarith only [P.positive]

open Track

lemma first (lo : 1/3 ≤ x) (hi : x ≤ P.last) :
    (viaA P.η).y x = 1-x ∧ (viaF P.η P.δ P.last).y x = 1-x ∧
      (viaAux P.η P.δ P.last).y x = 1-x := by
  have p := (main_A (η:=P.η) lo (by linarith only [hi,P.endA])).finish
  have q : (toR P.η P.δ P.last).y x = 1-x := (joinLeft hi).1.trans p
  exact ⟨p,(joinLeft (hi.trans P.early)).1.trans q,
    (joinLeft (hi.trans P.early)).1.trans q⟩

lemma controller (P : Drawing) :
    (viaB P.η).y (2/3-P.δ) = (2/3-P.δ)/2 :=
  (main_B (by linarith only [P.small]) P.late).start

lemma reset (P : Drawing) :
    (viaD P.η P.δ).y (2/3-P.δ) = (2/3-P.δ)/2 ∧
    (viaF P.η P.δ P.last).y (2/3-P.δ) = (2/3-P.δ)/2 ∧
    (viaAux P.η P.δ P.last).y (2/3-P.δ) = (2/3-P.δ)/2 := by
  have q := (middle (η:=P.η) P.positive P.small P.beginA P.endA).finish
  exact ⟨(joinLeft le_rfl).1.trans ((uphill (by linarith only [P.small])
    (by linarith only [P.positive])).finish),(joinLeft le_rfl).1.trans q,
    (joinLeft le_rfl).1.trans q⟩

lemma last_phase (P : Drawing) (lo : 2/3 ≤ x) (hi : x ≤ 1) :
    (viaA P.η).y x = 1-x ∧ (viaB P.η).y x = 1-x ∧
      (viaAux P.η P.δ P.last).y x = 1-x := by
  have p : (viaB P.η).y x = 1-x := by
    have e : (shallow P.η).y (2/3) = (down P.η).y (2/3) := by
      norm_num [shallow,down,straight]
    rw [viaB,(joinRight e lo).1]
    simp [down,straight,sub_eq_add_neg]
  have q := (middle (η:=P.η) P.positive P.small P.beginA P.endA).finish
  exact ⟨(main_A (by linarith) hi).finish,p,
    (joinRight (q.trans P.controller.symm) (P.late.trans lo)).1.trans p⟩

end Drawing

namespace Bank
variable (B : Bank J K)

lemma auxA (h : P.single = false) (l : 1/3 ≤ x) (u : x ≤ P.last) :
    atTime (B.tracks P) P.η x none = line P.η x := by
  simp [atTime,tracks,h,Track.point,(Drawing.first l u).2.2,line]

lemma auxB (P : Drawing) (l : 2/3 ≤ x) (u : x ≤ 1) :
    atTime (B.tracks P) P.η x none = line P.η x := by
  obtain ⟨_,b,c⟩ := P.last_phase l u
  cases h : P.single <;> simp [atTime,tracks,h,Track.point,b,c,line]

theorem siteA (h : P.single = false) (l : 1/3 ≤ x) (u : x ≤ P.last) (n : ℕ) :
    B.Available (.A n) (atTime (B.tracks P) P.η x) (line P.η x) := by
  rintro (_|⟨b,i⟩) hu
  · exact B.auxA h l u
  cases b
  · exact hu.elim
  rcases i with _|j
  · cases hu
  obtain ⟨a,f,_⟩ := Drawing.first l u
  cases g : B.group j <;> simp [atTime,tracks,h,g,Track.point,a,f,line]

theorem siteF (h : P.single = false) :
    B.Available .resetF (atTime (B.tracks P) P.η (2/3-P.δ)) (hub P.η P.δ) := by
  obtain ⟨d,f,k⟩ := P.reset
  rintro (_|⟨b,i⟩) hu
  · simp [atTime,tracks,h,Track.point,k,hub,rise]
  cases b
  · exact hu.elim
  rcases i with i|j
  · cases i <;> simp [atTime,tracks,h,Track.point,d,P.controller,hub,rise]
  cases g : B.group j
  · simp [atTime,tracks,h,g,Track.point,f,hub,rise]
  simp [uses,Operation.follower,g] at hu

theorem siteB (h : P.single = false) (l : 2/3 ≤ x) (u : x ≤ 1)
    (o : Operation) (e : o = .resetE ∨ ∃ n, o = .B n) :
    B.Available o (atTime (B.tracks P) P.η x) (line P.η x) := by
  obtain ⟨a,b,_⟩ := P.last_phase l u
  rintro (_|⟨q,i⟩) hu
  · exact B.auxB P l u
  cases q
  · exact hu.elim
  rcases i with (_|_)|j
  · rcases e with rfl|⟨n,rfl⟩ <;> cases hu
  · simp [atTime,tracks,Track.point,b,line]
  cases g : B.group j
  · rcases e with rfl|⟨n,rfl⟩ <;> simp [uses,Operation.follower,g] at hu
  simp [atTime,tracks,h,g,Track.point,a,line]

theorem site_alone (P : Drawing) (l : 2/3 ≤ x) (u : x ≤ 1) (n : ℕ) :
    B.Available (.alone n) (atTime (B.tracks P) P.η x) (line P.η x) := by
  rintro (_|⟨q,i⟩) hu
  · exact B.auxB P l u
  cases q
  · exact hu.elim
  rcases i with (_|_)|j
  · cases hu
  · simp [atTime,tracks,Track.point,(P.last_phase l u).2.1,line]
  simp [uses,Operation.follower] at hu

end Bank
end AtgCheck.Route
