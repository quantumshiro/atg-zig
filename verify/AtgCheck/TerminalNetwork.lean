import AtgCheck.TerminalSlice
import AtgCheck.FusionRouting

/-! A graph is supplied to the terminal compiler by its finite
positions, edges and postfix programs. The local readback proof
mentions only input indices and the constructors of each tree. -/
noncomputable section
namespace AtgCheck.Terminal
open Tasks Tasks.Panel Finset
open scoped Classical

/-- A slice of an XOR bundle can use local lane numbers. Truncating
the receiver and shift to the same low bits still addresses the sender. -/
theorem restrict (src shift n : ℕ) :
    ((src ^^^ shift) % 2^n ^^^ shift % 2^n) = src % 2^n := by
  rw [Nat.xor_mod_two_pow,Nat.xor_xor_cancel_right]

structure Network (V X T : Type) (n : ℕ) where
  ports : Ports V X (Fin n) T
  table : V → Table
  builds : ∀ v, Builds (ports.nodes v) [table v]

variable {V X T I : Type} {n : ℕ}

namespace Network
variable (d : Network V X T n)

def row (x : X → Bool) (m : Fin n → Bool) (v : V) : Bits :=
  List.ofFn (fun i => Ports.deliver x m (d.ports.wires ⟨v,i⟩))

theorem entry (x : X → Bool) (m : Fin n → Bool) (v : V) :
    answer (d.ports.packet x m v) = (d.table v).eval (d.row x m v) :=
  evaluate (k:=d.ports.packet x m v) (d.builds v)

variable [Fintype V] [Fintype T]
def factor (x : X → Bool) (m : Fin n → Bool) := ∏ v, (d.table v).eval (d.row x m v)

def compile (c : Catalog) (used : ∀ v, d.ports.nodes v ∈ c.headers) (x : X → Bool) : Block :=
  { P := V, X := X, T := T, bits := n, ports := d.ports, input := x,
    keys := c.keys, covers := c.covers d.ports used }

theorem run (c : Catalog) (used : ∀ v, d.ports.nodes v ∈ c.headers) (x : X → Bool)
    (m : Fin n → Bool) : (d.compile c used x).run m = d.factor x m := by
  refine ((d.compile c used x).run_eq m).trans ?_
  exact prod_congr rfl fun v _ => d.entry x m v
end Network

variable [Fintype I] [Fintype V] [Fintype T] {s : I → ℕ}
  (d : ∀ i, Network V X T (s i))

def program (x : X → Bool) (i : I) : Block :=
  (d i).compile (collect (fun j => (d j).ports)) (used _ i) x

theorem signed (x : X → Bool) (i : I) :
    (program d x i).signed = ∑ m, (d i).factor x m :=
  sum_congr rfl fun m _ => (d i).run _ _ _ m

theorem support (x : X → Bool) (i : I) :
    (program d x i).paths = ∑ m, |(d i).factor x m| :=
  sum_congr rfl fun m _ => congrArg abs ((d i).run _ _ _ m)

theorem ram (e : I → ℤ) (x : X → Bool) :
    (IslandRam.Cells.direct (desc e (program d x))).signed =
      ∑ i, (2:ℚ)^(e i) * ((∑ m, (d i).factor x m:ℤ):ℚ) ∧
    ((IslandRam.Cells.direct (desc e (program d x))).support.card:ℤ) =
      ∑ i, ∑ m, |(d i).factor x m| := by
  obtain ⟨u,w⟩ := realize e (program d x)
  simpa only [signed,support] using And.intro u w

end AtgCheck.Terminal
