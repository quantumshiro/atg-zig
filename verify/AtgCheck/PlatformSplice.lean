import AtgCheck.TagRouteDescent

/-! Assemble a geometric restriction from the cell pins and the signed
exterior path table. All edge lengths are checked on individual rails. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Call
open TensorRate TensorRate.Copy StageDescent Digit
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {φ : Euc.Space k →ₗᵢ[ℝ] F} {axis : Z → Fin k}
  [Fintype Z] [Fintype J] [Fintype I]
  {g w m j r β : ℕ} {p : Substitution.Parameters}
  {S : Digit.Stage p (Fleet I J g w Z) l}

variable {cost B₀ c U : ℕ}

namespace Protocol

variable {H : History axis m S} {D : S.Display β} {B : Budget p l}
  {win : Window} {geo : Geometry} {L : Tensor.Layout F X}
  {E : Exterior win X (I → Row J Z g w)}

structure Patch (E : Exterior win X (I → Row J Z g w)) (d : E.Desc)
    (axis : Z → Fin k) (L : Tensor.Layout F X) (geo : Geometry) (N : ℕ) where
  splice : Splice geo N
  board : Tensor.Layout F E.Path
  φ : I → Euc.Space k →ₗᵢ[ℝ] F
  center : I → F
  cells : ∀ i, ((L.map (fun a => (geo.L₀*splice.q) • a)).prod board).Local
    ((cell (φ i) axis J g w).map (center i + ·)) (fun x => E.pins x.2 x.1 i)
  Edge : Type
  [finite : Fintype Edge]
  ends : Edge → F × F
  route : Edge → Fin N
  bill : ∀ j, ∑ i ∈ univ.filter (route · = j), dist (ends i).1 (ends i).2 ≤
    (splice.rail j).length
  addr : X × E.Path → Edge → Fin 2 × Fin 2
  ports : ∀ i, ((L.map (fun a => (geo.L₀*splice.q) • a)).prod board).Local
    (Tensor.Layout.wire (ends i).1 (ends i).2 (Fin 2)) (fun x => addr x i)
  weight : X × E.Path → ℝ
  gates : ((L.map (fun a => (geo.L₀*splice.q) • a)).prod board).Pure weight
  signed : ∀ x j, (∏ i, wire (Fin 2) ℝ (addr (x,j) i)) * weight (x,j) =
    if E.owner j = d then (E.sign j x:ℝ) else 0

attribute [instance] Patch.finite

namespace Patch
variable {d : E.Desc} (a : Patch E d axis L geo N)

omit [Fintype Z] [Fintype J] [Fintype I] in
theorem distance :
    ∑ i, dist (a.ends i).1 (a.ends i).2 ≤ a.splice.length := by
  rw [←sum_fiberwise univ a.route]
  exact sum_le_sum fun j _ => a.bill j

variable [Finite X] (R : Protocol H D B cost B₀ win.c win.U)
def connect (z : Output D B)
    (credit : geo.η*a.splice.q*N ≤ win.U/(2*(B.M:ℝ)))
    (count : a.splice.pairs = B.reserve) :
    Connection D B axis L geo N win.U z ((R.assembly E).group d z) where
  rails := a.splice
  rebate := credit
  count := count.trans R.radius
  φ := a.φ
  center := a.center
  Edge := a.Edge
  edges := a.ends
  distance := a.distance
  build := by
    let old := (L.map (fun v => (geo.L₀*a.splice.q) • v)).prod a.board
    let C := fun i => (cell (a.φ i) axis J g w).map (a.center i + ·)
    let W := fun i => Tensor.Layout.wire (a.ends i).1 (a.ends i).2 (Fin 2)
    let val := fun i => Kernel.value (D.tensor z.val i)
    let links := fun _ : a.Edge => wire (Fin 2) ℝ
    let pull := fun x : X × E.Path => (E.pins x.2 x.1,a.addr x)
    have loc : old.Local ((Tensor.Layout.pi C).prod (Tensor.Layout.pi W)) pull :=
      fun _ _ _ h => ⟨fun i => a.cells i _ h,fun i => a.ports i _ h⟩
    have eq : (R.assembly E).group d z = fun x =>
        ∑ j, tmul (tpi val) (tpi links) (pull (x,j)) * a.weight (x,j) := by
      funext x
      change (∑ j ∈ univ.filter (E.owner · = d),
        ((E.sign j x * D.product z.val (E.pins j x):ℤ):ℝ)) = _
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      change (if E.owner j = d then ((E.sign j x * D.product z.val (E.pins j x):ℤ):ℝ) else 0) =
        (∏ i, val i (E.pins j x i)) * (∏ i, wire (Fin 2) ℝ (a.addr (x,j) i)) * a.weight (x,j)
      rw [mul_assoc,a.signed]
      split <;> simp [Digit.Stage.Display.product,val,Kernel.value,mul_comm]
    have h := Tensor.Layout.res_pull_contract (tmul (tpi val) (tpi links)) loc a.gates
    rw [eq,←tensorObj_map]
    have h' : (tensorObj ((Tensor.Layout.pi C).prod (Tensor.Layout.pi W))
        (tmul (tpi val) (tpi links))).Res
        (tensorObj (L.map (fun v => (geo.L₀*a.splice.q) • v))
          (fun x => ∑ j, tmul (tpi val) (tpi links) (pull (x,j)) * a.weight (x,j))) :=
      Obj.res_obj.mpr h
    rw [tensorObj_prod,tensorObj_pi,tensorObj_pi] at h'
    exact h'

end Patch
end Protocol
end Call
end AtgCheck.TagRoute
