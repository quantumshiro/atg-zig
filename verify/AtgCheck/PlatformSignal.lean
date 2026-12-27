import AtgCheck.PlatformGather

/-! Populate an invocation at any scheduled height. The path is
the exterior argument, copied once, and a trivalent witness. -/
noncomputable section
namespace AtgCheck.TagRoute.Call.Center
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open OAI.NumberTheory.HeckeWeil.Flats
open StageDescent Finset
open scoped Classical

variable {k g w U : ℕ} {I J A : Type} [Fintype I] [Fintype J]
  {par : StageDescent.Parameters} (v : Fin par.E → Euc.Space k) (geo : Geometry)
  {i : ℕ}
  (f : A → Point par.E → I → ℤ) (bound : ∀ a x r, Coeff 0 (f a x r))
  (capacity : 2^(2*par.E)*Fintype.card I ≤ 2^(par.C*volume par.base i))

def signal (a : A) (x : Point par.E) : ℝ := ∑ r, (f a x r:ℝ)

set_option maxHeartbeats 1500000 in
def invoke (unit : ∀ j, ‖v j‖ = 1) (J : Type) [Fintype J] (hu : 0 < U)
    (hw : g ≤ w) (fee : 4*k*g ≤ w) (eq : U = Fintype.card J*(2^g*w))
    (lo : volume par.base i ≤ U) (hi : U ≤ 2*volume par.base i) :
    Protocol.Invocation k g w (frame v).layout geo par i (signal f) (signal f) := by
  let win := par.window i U lo
  let d := Seed.display J g w par.c hu
  let b := Seed.funds par.c hu
  let t := Seed.runs hu hw fee eq par.c
  let extn := fun a => exterior (win:=win) (f a) (bound a) capacity J g w
  refine {
    Cells := Unit
    Jobs := J
    Pins := Empty
    axis := Empty.elim
    depth := 0
    memory := 0
    β := 0
    cost := 0
    buffers := 0
    U := U
    low := lo
    high := hi
    spec := Seed.spec par.c hu
    stage := Seed.initial J g w par.c hu
    history := first Empty.elim _ _ _ _ _ _
    display := d
    budget := b
    runs := t
    exterior := extn
    descriptors := ?_
    shift := by simp
    patch := fun a z _ => patch v geo (f a) (bound a) (win:=win) capacity unit J g w z
    credit := fun _ _ _ => by
      change geo.η*(splice geo par.E).q*par.E ≤ U/(2*(↑(1:ℕ):ℝ))
      rw [Nat.cast_one]
      exact credit geo ((par.floor.trans (volume.lower ..)).trans lo)
    pairs := ?_
    start := ?_
    finish := ?_ }
  · intro a
    funext x
    change signal f a x = ∑ p : Point par.E × I,
      (2:ℝ)^(0:ℤ) * ((sign (f a) p x * tensor (Seed.pins J g w):ℤ):ℝ)
    simp only [Seed.one,mul_one,zpow_zero,one_mul,evaluate,signal]
  · intro a
    funext x
    have kept : (t.assembly (extn a)).present () := by
      change win.low ≤ 0 ∧ (0:ℤ) < win.high
      have : 0 < win.E := win.pos
      unfold Window.low Window.high
      omega
    have live (z : Output d b) : ¬discard d b z := by
      simp only [discard,Budget.discard,Budget.cost,Budget.K,b,Seed.funds,Seed.spec,
        Nat.cast_one,Nat.cast_zero,div_one,mul_zero]
      have := Nat.cast_nonneg (α:=ℝ) (d.record z.val).cross
      have := Nat.cast_nonneg (α:=ℝ) U
      linarith
    have power (z : Output d b) : d.power (publish d b) z = 0 := by
      simp [Digit.Stage.Display.power,Meter.exponent]
    let R := t.assembly (extn a)
    change signal f a x = R.next x
    let u : R.Desc := ()
    let _ : Unique R.Desc := ⟨⟨u⟩,fun y => Subsingleton.elim (α:=Unit) _ _⟩
    rw [Layer.next,Fintype.sum_unique]
    have term (z : Output d b) : R.piece () z x =
        signal f a x * (d.product z.val (Seed.pins J g w):ℝ) := by
      have kp : R.present () := kept
      unfold Layer.piece
      split
      case isFalse h => exact (h kp).elim
      change ((2:ℝ)^((0:ℤ)+d.power (publish d b) z) • R.group () z) x = _
      rw [power,add_zero,zpow_zero,one_smul]
      unfold Layer.group
      have same (p : R.Path) : R.owner p = () := Subsingleton.elim ..
      rw [sum_filter]
      refine Eq.trans (b:=∑ p : R.Path, R.output p z x) (sum_congr rfl (fun p _ => if_pos (same p))) ?_
      change (∑ p : Point par.E × I,
        ((sign (f a) p x * d.product z.val (Seed.pins J g w):ℤ):ℝ)) = _
      simp only [Int.cast_mul,←sum_mul,evaluate,signal]
    let Q := fun z : Output d b => (d.product z.val (Seed.pins J g w):ℝ)
    have unity : ∑ z, Q z = 1 := Seed.unity hu t
    refine (show signal f a x = ∑ z, signal f a x * Q z by rw [←mul_sum,unity,mul_one]).trans ?_
    apply sum_congr
    · show (univ : Finset (Output d b)) = @univ R.Setting _
      ext z; exact iff_of_true (mem_univ _) (@mem_univ R.Setting R.settings z)
    intro z _
    have no : ¬ R.discard () z = true := by
      change ¬ decide (discard d b z) = true
      simp [live]
    split
    case isTrue h => exact (no h).elim
    exact (term z).symm

  · intro a
    change Fintype.card Unit * 2^(Fintype.card Unit * (4 * (0+1)*0)) ≤ 2^par.d
    simp; exact Nat.one_le_two_pow
  · intro a z h
    change (splice geo par.E).pairs = 0
    simp [Splice.pairs,splice,Contact.count]

end AtgCheck.TagRoute.Call.Center
