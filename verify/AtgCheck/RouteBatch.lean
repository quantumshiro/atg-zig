import AtgCheck.RouteDates

/-! Correctness of concatenated calendars. All cut locations,
rank constraints and access checks stay attached to the particular
gate throughout concatenation. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
namespace Bank
variable {B : Bank J K} {P : Drawing} {Q : Execution B A V X}
variable {L : Layout Plane X} {es : B.Program A V X} {e : B.Tick A V X}

def packet (B : Bank J K) (P : Drawing) (s : ℝ) (k : ℕ)
    (G : Option (Gate (B.Store A) V X)) (x y : ℝ) (site : Plane) : B.Tick A V X where
  serial := k
  spec := G
  low := beginCut s x
  entry := atTime (B.tracks P) P.η (beginCut s x)
  active := atTime (B.tracks P) P.η x
  exit := atTime (B.tracks P) P.η (endCut s x)
  after := atTime (B.tracks P) P.η y
  step := site
  output := line P.η y

variable {k : ℕ} {site : Plane} {G : Option (Gate (B.Store A) V X)}

@[simp] lemma packet_off : off (B.packet P s k G x y site) = y := by
  simp [off,packet,line,pt]

theorem packet_placed (hs : 3 ≤ s) (hl : 0 ≤ beginCut s x)
    (ok : beginCut s x + slab s ≤ y) (hu : y ≤ 1) :
    Placed (B.tracks P) P.η s (B.packet P s k G x y site) := by
  have y0 : 0 ≤ y := by linarith only [hl,ok,positive_slab hs]
  refine ⟨hl,by rw [packet_off];exact ok,by rw [packet_off];exact y0,
    by rw [packet_off];exact hu,rfl,?_,?_,by rw [packet_off];rfl⟩
  · simp [packet,beginCut]
  simp only [packet,endCut,beginCut]
  rw [show x-slab s/2+slab s = x+slab s/2 by ring]

variable [Fintype J] [Fintype K] [Fintype A]

structure Ready (Q : Execution B A V X) (P : Drawing) (L : Layout Plane X) (s : ℝ)
    (e : B.Tick A V X) : Prop where
  tied : B.Tied e (Q.op e) (Q.table e)
  copy : ∀ x (i j : B.Store A), i.2.2 = j.2.2 → e.seen x i = e.seen x j
  steps : ((Q.op e).count : ℝ) ≤ s^5+2
  available : B.Available (Q.op e) e.active e.step
  placed : Placed (B.tracks P) P.η s e
  recorded : ∀ x y i j, L.rel e.output x y →
    ((B.ports A).layout e.after).rel e.output i j → e.seen x i = e.seen y j
  rank : ∀ g, e.spec = some g → (g.rank:ℝ) ≤ allowance (B.Store A) s

structure Calendar (Q : Execution B A V X) (P : Drawing)
    (L : Layout Plane X) (s : ℝ) (es : B.Program A V X) : Prop where
  time : Q.successive es
  separate : Event.disjoint es
  valid : ∀ e ∈ es, Ready Q P L s e

namespace Calendar

theorem start : Calendar Q P L s [] :=
  ⟨trivial,trivial,fun _ h => (List.not_mem_nil h).elim⟩

theorem push (h : Calendar Q P L s es) (g : Ready Q P L s e)
    (next : (Q.op e).start = Q.previous es) (date : elapsed es ≤ e.low) :
    Calendar Q P L s (e :: es) := by
  refine ⟨⟨next,h.time⟩,⟨date,h.separate⟩,?_⟩
  intro d hd
  rcases List.mem_cons.mp hd with rfl|a
  · exact g
  exact h.valid d a

theorem execution (h : Calendar Q P L s es) : Q.Valid es s :=
  ⟨h.time,fun _ he => (h.valid _ he).tied,fun _ he => (h.valid _ he).copy,
    fun _ he => (h.valid _ he).steps,fun _ he => (h.valid _ he).available⟩

theorem rank (h : Calendar Q P L s es) :
    ∀ g ∈ es.filterMap Event.spec, (g.rank:ℝ) ≤ allowance (B.Store A) s := by
  intro g hg
  obtain ⟨d,hd,eq⟩ := List.mem_filterMap.mp hg
  exact (h.valid d hd).rank _ eq

theorem width (h : Calendar Q P L s es) (hs : 3 ≤ s) :
    ∀ g ∈ es.filterMap Event.spec, g.rank ≤ Fintype.card (B.Store A) := by
  intro g hg
  have one : 1 ≤ s^3000 := one_le_pow₀ (by linarith)
  have w := h.rank g hg
  exact Nat.cast_le (α:=ℝ) |>.mp (w.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (inv_le_one_of_one_le₀ one)))

theorem locations (h : Calendar Q P L s es) (hs : 3 ≤ s)
    (ht : P.η = height s (bits (B.Store A))) :
    ∀ e ∈ es, Located e (B.ports A) L s := by
  intro d hd
  have ok := h.valid d hd
  have p := ok.placed
  have range := p.ready.trans p.finish
  have zero := p.start
  have step := positive_slab hs
  refine ⟨?_,?_,ok.recorded⟩
  · rw [p.entry]
    unfold Ports.AtCut
    rw [← ht]
    exact (B.priced P).cuts zero (by linarith)
  rw [p.exit]
  unfold Ports.AtCut
  rw [← ht]
  exact (B.priced P).cuts (by linarith) range

theorem fare (h : Calendar Q P L s es) (hs : 3 ≤ s) :
    wires es (B.ports A) ≤ total (B.ports A) (B.unitCost P) :=
  (B.priced P).wire_cost hs (fun _ he => (h.valid _ he).placed) h.separate

end Calendar
end Bank
end AtgCheck.Route
