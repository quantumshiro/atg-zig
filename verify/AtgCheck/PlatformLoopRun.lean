import AtgCheck.PlatformLoopCode

/-! Install the selected route and its tests. The public layout is
constructed once and the same code runs for every source word. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset Platform
open scoped Classical

variable {b : Budget} {D : ℕ → ℕ} {n m : ℕ} {F : Type}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (p : Plan b D n) (a : Platform F b (fun _ => 0) n) (seats : b.E n ≤ T n*m)
  (chip : Chip (Bank.board a seats))
  (rom : 824*m+12 ≤ a.board.commands) (time : 824*m+11 ≤ a.board.steps)
  {y : Display (Bank.board a seats).Input a.frame.Index (V n) (D n)}
  (s : Sample (D:=D) (u:=Bank.board a seats) y)

def layout : Layout (D:=D) (Bank.board a seats) (binary y p.adm) :=
  Bank.layoutFor a seats _ p.header chip rom time (fun k => p.loadFor k s)

def choices : (p.layout a seats chip rom time s).Choices := fun k => p.choice k s

set_option maxHeartbeats 1200000 in
def tests (q : Word ((h n)^2)) (k : (binary y p.adm).Kept (b.E n)) :
    (p.layout a seats chip rom time s).Tests p.win (p.choices a seats chip rom time s) q k := by
  let L := p.layout a seats chip rom time s
  let v := p.choices a seats chip rom time s
  let book := ((L.processor p.win v).boot (L.script p.win v)).draw q
  let r := book.checker q ((binary y p.adm).old k.val)
  let w : Panel r ((binary y p.adm).jobs k.val) p.assignment p.win.alignment := p.cluster y k
  let o := p.owner y k
  let π := Equiv.refl a.frame.Index
  have localπ : a.frame.layout.Local a.frame.layout π := fun _ _ _ h => h
  refine {
    wires := Panel.channel w o
    Rule := Option r.scan.Row
    fields := Panel.fields w o π localπ q
    gates := BitTask.gates (s.op p.adm k)
    schedule := ?_
    gate := ?_ }
  · refine (p.program k s).trans ?_
    let f := Panel.fields (p.cluster y k) o π localπ (fun _ => false)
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
    change f.schedule (p.work k s) = g.schedule (p.work k s)
    funext i
    simp only [Link.Fields.schedule,Link.Readable.checks,Link.Readable.owned,same,check]
    rfl
  · intro x z pair _
    let a₀ := ((L.processor p.win v).boot (L.script p.win v)).main q
    let port := (L.script p.win v).work k
    exact BitTask.score (digit y p.adm k) (a₀.pins pair) x _ (s.op p.adm k)
      (fun i => port.visible q (o i) x z)
      (s.test p.adm k (a₀.pins pair) x port (o (some ())) z)

def install : Installation (D:=D) b n y where
  catalog := binary y p.adm
  capacity := ⟨p.header,traffic y p.adm⟩
  reduced := Display.reduce (pass y p.adm).some
  script := (p.layout a seats chip rom time s).script p.win (p.choices a seats chip rom time s)
  engine := .routed _ ((p.layout a seats chip rom time s).routed p.win
    (p.choices a seats chip rom time s) (p.tests a seats chip rom time s))

end AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan
