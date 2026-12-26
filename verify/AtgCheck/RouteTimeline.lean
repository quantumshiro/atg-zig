import AtgCheck.RouteFigure
import AtgCheck.RouteProgram

/-! Every physical port is moved along its own track. Telescoping
the cumulative distances pays for all slab boundaries, operation
points and output points on a chronologically ordered schedule. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open AtgCheck.Laurent
open scoped Matrix
variable {M N Y R : Type} {w t : ℝ}
open AtgCheck.Circuit
variable {V : Type}

namespace Event
variable [Fintype I]
variable {e : Event I M V X} {a : Matrix M X ℂ} {b : Matrix X M ℂ}
variable {es : Schedule I M V X} {m : Rules I M V X}
variable {D : Ports I M} {L : Layout Plane X}
abbrev Tracks (I : Type) := I → Track

def atTime (p : Tracks I) (η t : ℝ) (i : I) := (p i).point η t

def spending (D : Ports I M) (p : Tracks I) (t : ℝ) :=
  ∑ i, (p i).paid t * bits (D.alphabet i)

def total (D : Ports I M) (fare : I → ℝ) :=
  ∑ i, fare i * bits (D.alphabet i)

def off (e : Event I M V X) : ℝ := e.output 0
def elapsed : Schedule I M V X → ℝ
  | [] => 0
  | e :: _ => off e

def disjoint : Schedule I M V X → Prop
  | [] => True
  | e :: rest => elapsed rest ≤ e.low ∧ disjoint rest

structure Placed (p : Tracks I) (η s : ℝ) (e : Event I M V X) : Prop where
  start : 0 ≤ e.low
  ready : e.low + slab s ≤ off e
  nonneg : 0 ≤ off e
  finish : off e ≤ 1
  entry : e.entry = atTime p η e.low
  step : e.active = atTime p η (e.low + slab s/2)
  exit : e.exit = atTime p η (e.low + slab s)
  after : e.after = atTime p η (off e)

variable {p : Tracks I} {fare : I → ℝ}

def ValidTracks (p : Tracks I) (η : ℝ) (fare : I → ℝ) :=
  ∀ i, (p i).Priced η (fare i)

namespace ValidTracks

omit [Fintype I] in
lemma endpoints (valid : ValidTracks p η fare) :
    atTime p η 0 = (fun _ => origin) ∧ atTime p η 1 = (fun _ => goal) := by
  constructor
  · funext i
    obtain ⟨_,_,h⟩ := valid i
    rw [atTime,Track.point,h.start,left]
  funext i
  obtain ⟨_,_,h⟩ := valid i
  rw [atTime,Track.point,h.finish,right]

omit [Fintype I] in
lemma cuts (valid : ValidTracks p η fare) (h : 0 ≤ x) (l : x ≤ 1) :
    ∀ i, atTime p η x i ∈ interval x η := by
  intro i
  obtain ⟨_,_,leg⟩ := valid i
  exact ⟨_,leg.low _ h l,rfl⟩

lemma charges (valid : ValidTracks p η fare)
    (h : 0 ≤ x) (xy : x ≤ y) (ly : y ≤ 1) :
    D.charge (atTime p η x) (atTime p η y) ≤ spending D p y - spending D p x := by
  rw [spending,spending,← Finset.sum_sub_distrib]
  apply sum_le_sum
  intro i _
  obtain ⟨_,_,leg⟩ := valid i
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (leg.spans x y h xy ly) (bits_nonneg _)

lemma budget (valid : ValidTracks p η fare) :
    spending D p 1 - spending D p 0 ≤ total D fare := by
  rw [spending,spending,← Finset.sum_sub_distrib]
  apply sum_le_sum
  intro i _
  obtain ⟨_,le,leg⟩ := valid i
  rw [← sub_mul,leg.charge]
  exact mul_le_mul_of_nonneg_right le (bits_nonneg _)

omit [Fintype I] in
lemma boundary (valid : ValidTracks p η fare) (place : ∀ e ∈ es, Placed p η s e) :
    Event.boundary es = atTime p η (elapsed es) ∧ 0 ≤ elapsed es ∧ elapsed es ≤ 1 := by
  cases es with
  | nil => exact ⟨valid.endpoints.1.symm,le_rfl,zero_le_one⟩
  | cons a tail =>
    have e := place a List.mem_cons_self
    exact ⟨e.after,e.nonneg,e.finish⟩

theorem partial_cost (valid : ValidTracks p η fare) (hs : 3 ≤ s)
    (place : ∀ e ∈ es, Placed p η s e) (separate : disjoint es) :
    accumulated D es ≤ spending D p (elapsed es) - spending D p 0 := by
  induction es with
  | nil => simp [accumulated,elapsed]
  | cons e tail ih =>
    obtain ⟨first,rest⟩ := separate
    have next : ∀ a ∈ tail, Placed p η s a := fun _ h => place _ (List.mem_cons_of_mem e h)
    have a := place e List.mem_cons_self
    obtain ⟨start,early,_⟩ := valid.boundary next
    have step := positive_slab hs
    have m : e.low ≤ e.low + slab s/2 := by linarith
    have n : e.low + slab s/2 ≤ e.low + slab s := by linarith
    have k := a.ready.trans a.finish
    rw [accumulated,elapsed,segment,start,a.entry,a.step,a.exit,a.after]
    linarith only [ih next rest,valid.charges (D:=D) early first (m.trans (n.trans k)),
      valid.charges (D:=D) a.start m (n.trans k),valid.charges (D:=D) (a.start.trans m) n k,
      valid.charges (D:=D) (a.start.trans (m.trans n)) a.ready a.finish]

theorem wire_cost (valid : ValidTracks p η fare) (hs : 3 ≤ s)
    (place : ∀ e ∈ es, Placed p η s e) (separate : disjoint es) :
    wires es D ≤ total D fare := by
  obtain ⟨finish,start,last⟩ := valid.boundary place
  rw [wires,finish,← valid.endpoints.2]
  exact (add_le_add (valid.partial_cost hs place separate)
    (valid.charges start last le_rfl)).trans
      ((le_of_eq (by ring)).trans valid.budget)

end ValidTracks

end Event
end AtgCheck.Route
