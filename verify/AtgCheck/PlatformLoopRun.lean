import AtgCheck.PlatformLoopCode

/-! Install the selected route and its tests. The public layout is
constructed once and the same code runs for every source word. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset Platform
open scoped Classical

variable {b : Budget} {D A : ℕ → ℕ} {n m : ℕ} {F : Type}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (p : Plan b A n) (a : Platform F b (fun _ => 0) n) (seats : b.E n ≤ T n*m)
  (chip : Chip (Bank.board a seats))
  (rom : 824*m+12 ≤ a.board.commands) (time : 824*m+11 ≤ a.board.steps)
  {y : Display (Bank.board a seats).Input a.frame.Index (V n) (D n)}
  (s : Recipe (D:=D) (u:=Bank.board a seats) p y)

def layout : Layout (D:=D) (Bank.board a seats) s.catalog :=
  Bank.layoutFor a seats _ s.capacity.header chip rom time (fun k => p.loadFor s k)

def choices : (p.layout a seats chip rom time s).Choices := fun k => p.choice s k

set_option maxHeartbeats 1200000 in
def tests (q : Word ((h n)^2)) (k : s.catalog.Kept (b.E n)) :
    (p.layout a seats chip rom time s).Tests p.win (p.choices a seats chip rom time s) q k := by
  let L := p.layout a seats chip rom time s
  let v := p.choices a seats chip rom time s
  let book := ((L.processor p.win v).boot (L.script p.win v)).draw q
  let r := book.checker q (s.catalog.old k.val)
  let w : Panel r (s.catalog.jobs k.val) p.assignment p.win.alignment := p.cluster s k
  let o := p.owner s k
  let π := Equiv.refl a.frame.Index
  have localπ : a.frame.layout.Local a.frame.layout π := fun _ _ _ h => h
  refine {
    wires := Panel.channel w o
    Rule := Option r.scan.Row
    fields := Panel.fields w o π localπ q
    gates := s.gates k
    schedule := ?_
    gate := ?_ }
  · refine (p.program s k).trans ?_
    let f := Panel.fields (p.cluster s k) o π localπ (fun _ => false)
    let g := Panel.fields w o π localπ q
    have same : ∀ i, (f.route i).worker = (g.route i).worker := by
      rintro (e|i|i)
      · exact Empty.elim e
      · rfl
      · rfl
    have check : ∀ i, (f.route i).check = (g.route i).check := by
      rintro (e|i|i)
      · exact Empty.elim e
      · rfl
      · rfl
    change f.schedule (p.work s k) = g.schedule (p.work s k)
    funext i
    simp only [Link.Fields.schedule,Link.Readable.checks,Link.Readable.owned,same,check]
    rfl
  · intro x z pair _
    let a₀ := ((L.processor p.win v).boot (L.script p.win v)).main q
    let port := (L.script p.win v).work k
    exact s.gate k (a₀.pins pair) x port z o _

def install : Installation (D:=D) b n y where
  catalog := s.catalog
  capacity := s.capacity
  reduced := Display.reduce s.pass
  script := (p.layout a seats chip rom time s).script p.win (p.choices a seats chip rom time s)
  engine := .routed _ ((p.layout a seats chip rom time s).routed p.win
    (p.choices a seats chip rom time s) (p.tests a seats chip rom time s))

end AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan
