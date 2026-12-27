import AtgCheck.PlatformGuards

/-! A chain of three-pin tests with exactly n live assignments.
One additional idle assignment can fork at the next binary digit.
This realizes the recurrence n ↦ 2n + r for r in {0,1}. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Link
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

structure Scan where
  Bit : Type
  Name : Type
  Row : Type
  [bits : Fintype Bit]
  [names : Fintype Name]
  [rows : Fintype Row]
  flag : Bit
  word : Option Name ↪ (Bit → Bool)
  idle : ∀ i, word i flag = i.isNone
  probe : Row → Fin 3 → Bit
  complete : ∀ w : Bit → Bool, (∀ r, ∃ i, word i ∘ probe r = w ∘ probe r) → ∃ i, word i = w

attribute [instance] Scan.bits Scan.names Scan.rows

namespace Scan

def start : Scan where
  Bit := Unit
  Name := Empty
  Row := Unit
  flag := ()
  word := ⟨fun _ _ => true,fun _ _ _ => Subsingleton.elim ..⟩
  idle i := by cases i with
    | none => rfl
    | some i => exact i.elim
  probe _ _ := ()
  complete w h := by
    obtain ⟨_,eq⟩ := h ()
    exact ⟨none,funext fun _ => congrFun eq 0⟩

variable (c : Scan) {r : ℕ}

abbrev Next (r : ℕ) := (c.Name × Bool) ⊕ Fin r
abbrev More := Option (Option c.Bit)
def old : Option (c.Next r) → Option c.Name
  | some (.inl p) => some p.1
  | _ => none

def data : Option (c.Next r) → Bool
  | none => false
  | some (.inl p) => p.2
  | some (.inr _) => true

def append (i : Option (c.Next r)) : c.More → Bool
  | none => i.isNone
  | some none => c.data i
  | some (some j) => c.word (c.old i) j

theorem unique (hr : r ≤ 1) : Function.Injective (c.append (r:=r)) := by
  intro x y e
  have a : c.old x = c.old y := c.word.injective (funext fun j => congrFun e (some (some j)))
  have b : c.data x = c.data y := congrFun e (some none)
  have d : x.isNone = y.isNone := congrFun e none
  have sub : Subsingleton (Fin r) := ⟨fun i j => Fin.ext (by omega)⟩
  rcases x with _|⟨⟨i,z⟩|i⟩ <;> rcases y with _|⟨⟨j,t⟩|j⟩ <;>
    simp_all [old,data]
  exact Subsingleton.elim ..

def tap : Option c.Row → Fin 3 → c.More
  | none => ![some (some c.flag),some none,none]
  | some z => fun i => some (some (c.probe z i))

theorem close (w : c.More → Bool)
    (h : ∀ z, ∃ i : Option (c.Next r), c.append i ∘ c.tap z = w ∘ c.tap z) :
    ∃ i : Option (c.Next r), c.append i = w := by
  obtain ⟨x,hx⟩ := c.complete (fun j => w (some (some j))) (fun z => by
    obtain ⟨i,e⟩ := h (some z)
    exact ⟨c.old i,e⟩)
  obtain ⟨i,e⟩ := h none
  have ha : c.word (c.old i) c.flag = c.word x c.flag :=
    (congrFun e 0).trans (congrFun hx c.flag).symm
  rw [c.idle,c.idle] at ha
  have hb : c.data i = w (some none) := congrFun e 1
  have hd : i.isNone = w none := congrFun e 2
  suffices ∃ y : Option (c.Next r), c.old y = x ∧ c.data y = c.data i ∧ y.isNone = i.isNone by
    obtain ⟨y,a,b,d⟩ := this
    refine ⟨y,funext ?_⟩
    rintro (_|(_|j))
    · exact d.trans hd
    · exact b.trans hb
    · exact (congrFun (congrArg c.word a) j).trans (congrFun hx j)
  rcases i with _|⟨⟨i,z⟩|i⟩ <;> cases x <;> simp [old] at ha
  · exact ⟨none,rfl,rfl,rfl⟩
  · exact ⟨some (.inl (_,z)),rfl,rfl,rfl⟩
  · exact ⟨some (.inr i),rfl,rfl,rfl⟩

def step (hr : r ≤ 1) : Scan where
  Bit := c.More
  Name := c.Next r
  Row := Option c.Row
  flag := none
  word := ⟨c.append,c.unique hr⟩
  idle _ := rfl
  probe := c.tap
  complete := c.close

theorem build (m n : ℕ) (h : n < 2^m) :
    ∃ d : Scan, Fintype.card d.Name = n ∧ Fintype.card d.Bit = 2*m+1 ∧
      Fintype.card d.Row = m+1 := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by simp at h; omega
    exact ⟨start,by subst n; decide⟩
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨d,a,b,e⟩ := ih (n/2) (by omega)
    refine ⟨d.step (r:=n%2) (by omega),?_⟩
    change Fintype.card (d.Next (n%2)) = n ∧ Fintype.card d.More = _ ∧
      Fintype.card (Option d.Row) = _
    simp only [Next,More,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,Fintype.card_option,a,b,e]
    simp only [and_true]
    omega

end Scan
end AtgCheck.Feedback.Bridge.Link
