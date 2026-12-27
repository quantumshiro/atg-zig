import AtgCheck.FeedbackBridgeLoaded

/-! A fixed decoder for signed local rules. The program holds a pair of
bits per observable pattern and rule class. It is chosen only after the
pin maps, decoder and communication schedule have been fixed. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

namespace Projection
variable {l k : ℕ} (π : Fin l → Fin k)

def gate : Gate l → Gate k
  | .pin i => .pin (π i)
  | .fixed b => .fixed b
  | .neg i => .neg i
  | .meet i j => .meet i j
  | .join i j => .join i j

def step (a : Step l) : Step k := (a.1,gate π a.2)

def pull (c : Circuit l) : Circuit k := ⟨c.gates.map (step π),c.accept,c.negative⟩

theorem run (x : Word k) (gs : List (Step l)) (r : Bits) :
    Gate.after x r (gs.map (step π)) = Gate.after (x ∘ π) r gs := by
  induction gs generalizing r with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,Gate.after,List.foldl_cons,← Gate.after,ih]
    have h : Gate.next x r (step π g) = Gate.next (x ∘ π) r g := by
      obtain ⟨i,b⟩ := g
      cases b <;> rfl
    rw [h]
    rfl

theorem answer (c : Circuit l) (x : Word k) :
    (pull π c).answer x = c.answer (x ∘ π) := by
  simp only [Circuit.answer,Circuit.result,pull,run]

theorem top (c : Circuit l) : (pull π c).top ≤ c.top := by
  unfold Circuit.top pull
  refine max_le_max le_rfl (Finset.sup_le fun g hg => ?_)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
  have e : (step π a).2.top = a.2.top := by
    obtain ⟨i,b⟩ := a
    cases b <;> rfl
  rw [e]
  exact Finset.le_sup (f:=fun g : Step l => max g.1 g.2.top) (List.mem_toFinset.mpr ha)

end Projection

variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} {y : Display u.Input frame.Index v D}
  {p : Catalog y.Port frame.Index}

open Placement

structure Decoder (p : Catalog y.Port frame.Index) (l n : ℕ) where
  group : Key p → Fin t → Fin n
  pins : Key p → Fin t → Fin l → Fin u.pins
  bits : n * 2^l * 2 ≤ d
  code : 4*((3*l+3)*2^l)+8 ≤ u.commands
  time : 4*((3*l+3)*2^l)+7 ≤ u.steps
  rom : u.commands < 2^u.width
  regs : u.addr 3 < 2^u.width

namespace Decoder
variable {l n : ℕ} (r : Decoder p l n)
abbrev Slot (l n : ℕ) := (Fin n × Word l) × Bool

def address : Slot l n ↪ Fin d :=
  (Function.Embedding.nonempty_of_card_le (by
    simpa only [Slot,Fintype.card_prod,Fintype.card_fin,words,Fintype.card_bool] using r.bits)).some

def read (q : Word d) (j : Fin n) (w : Word l) : ℤ :=
  sign (q (r.address ((j,w),false))) (q (r.address ((j,w),true)))

def gates (q : Word d) (k : Key p) (i : Fin t) :=
  Projection.pull (r.pins k i) (Lookup.table (r.read q (r.group k i)))

theorem fits (q : Word d) (k : Key p) (i : Fin t) : u.Space (r.gates q k i) := by
  have hg : (r.gates q k i).gates.length ≤ (3*l+3)*2^l := by
    simp only [gates,Projection.pull,List.length_map]
    apply Lookup.gates
  have ht : (r.gates q k i).top ≤ 3 :=
    (Projection.top _ _).trans (Lookup.registers _)
  exact ⟨(Nat.add_le_add_right (Nat.mul_le_mul_left _ hg) _).trans r.code,
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hg) _).trans r.time,
    r.rom,(Nat.add_le_add_left ht _).trans_lt r.regs⟩

def image (q : Word d) : Image p :=
  ⟨r.gates q,fun k i => (r.fits q k i).capacity⟩

def boot (script : Script p) : Boot p :=
  ⟨script,fun q => (r.image q).firmware⟩

theorem answer (q : Word d) (k : Key p) (i : Fin t) (w : Word u.pins) :
    ((r.image q).gates k i).answer w = r.read q (r.group k i) (w ∘ r.pins k i) := by
  change (r.gates q k i).answer w = _
  rw [gates,Projection.answer]
  apply Lookup.works
  intro x
  simp only [read,sign]
  split_ifs <;> norm_num

variable {script : Script p} (a : Placement (r.boot script))

def pattern (k : Key p) (i : Fin t) (w : Word u.pins) := (r.group k i,w ∘ r.pins k i)

def Consistent := ∀ k i w k' i' w', r.pattern k i w = r.pattern k' i' w' →
  a.charge k i w = a.charge k' i' w'

abbrev Queries (p : Catalog y.Port frame.Index) := Key p × Fin t × Word u.pins
def index (z : Queries p) := r.pattern z.1 z.2.1 z.2.2

def entry (x : Fin n × Word l) : ℤ :=
  if h : x ∈ Set.range r.index then a.charge h.choose.1 h.choose.2.1 h.choose.2.2 else 0

def payload (z : Slot l n) : Bool :=
  if z.2 then decide (r.entry a z.1 < 0) else decide (r.entry a z.1 ≠ 0)

def program := Function.extend r.address (r.payload a) (fun _ => false)

theorem fetch (z : Slot l n) : r.program a (r.address z) = r.payload a z :=
  r.address.injective.extend_apply _ _ _

theorem good (ok : r.Consistent a) : a.Good (r.image (r.program a)) := by
  intro k i w
  rw [r.answer,read,r.fetch,r.fetch]
  have he : r.entry a (r.pattern k i w) = a.charge k i w := by
    have hx : r.pattern k i w ∈ Set.range r.index := ⟨(k,i,w),rfl⟩
    rw [entry,dif_pos hx]
    exact ok _ _ _ _ _ _ hx.choose_spec
  unfold pattern at he
  simp only [payload,Bool.false_eq_true,if_false,if_true,he,sign,decide_eq_true_eq]
  have unit := a.unit k i w
  rw [abs_le] at unit
  split_ifs <;> omega

theorem universal (ok : r.Consistent a) :
    ∀ q, Loaded ((r.boot script).system.run (r.boot script).system.advice (r.program a) q)
      ((r.boot script).system.plan q) q u.devices :=
  a.executes (r.good a ok) rfl

theorem self (ok : r.Consistent a) :
    ((r.boot script).system.controller (r.program a)).Z (network u.devices) =
      frame.Y ℝ + ((r.boot script).system.plan (r.program a)).reduced :=
  (r.universal a ok _).exact

end Decoder
end AtgCheck.Feedback.Bridge
