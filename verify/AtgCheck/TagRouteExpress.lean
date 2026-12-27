import AtgCheck.TagRouteFlatten

/-! Every certified book gives an actual kernel pattern. No realization hypothesis is needed for the digit maps. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Kernel
open TensorRate TensorRate.Copy StageDescent Digit Substitution
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {φ : Euc.Space k →ₗᵢ[ℝ] F} {L : Tensor.Layout F X}
  {m : ℕ} {A B : Cable k} {p : Substitution.Parameters}

variable {T : Tray p} {op : Blocks p}

open Motif Motif.Picture Templates

namespace Codec
variable {S D E : Type} [Fintype S] [Fintype D] [Fintype E]
  {G : Picture D E} {q j h s : ℕ} {B : Ball S D E} {R : G.Book q m}
  (ok : Digit.Input.Fits p R B s ρ)

variable (z : S → LayerAt k)

def stock (B : Ball S D E) (w : R.Token) :=
  band z (cables B) (R.wires w)
def sign (w : R.Token) : Table (demand z G B q m).Pins (stock z B w).Pins :=
  fun t => ∏ i, digit ok w i (assemble z (cables B) (R.wires w) t.2)
    (source z G B q m t.1)

lemma ordinary (w : R.Token) (x : (demand z G B q m).Pins) :
    eval (sign ok z w) (stock z B w).delta x = ok.strip.entry w (source z G B q m x) := by
  apply Int.cast_injective (α:=ℚ)
  have h := (possible ok w).choose_spec.2
  change (maps ok w).run Stamp.ask = R.data w at h
  let v := source z G B q m x
  let e := assemble z (cables B) (R.wires w)
  change (eval _ _ x:ℚ) = ok.table w v
  rw [ok.cast,← h,Paper.Maps.run,eval,Int.cast_sum]
  refine Eq.trans ?_ (e.sum_comp (fun y =>
    Stamp.ask y * ∏ i, (maps ok w).entry i y v))
  refine sum_congr rfl fun y _ => ?_
  have d := attach z (cables B) (R.wires w) y
  change ((stock z B w).delta y:ℚ) = _ at d
  rw [Int.cast_mul,mul_comm,d,sign,Int.cast_prod]
  exact congrArg (Stamp.ask _ * ·) (prod_congr rfl fun i _ => cast ok w i _ v)

lemma unit (w : R.Token) (t : (demand z G B q m).Pins × (stock z B w).Pins) :
    |sign ok z w t| ≤ 1 := by
  rw [sign,Finset.abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => small ok w i _ _)

def pattern : Pattern k ok.strip where
  target := demand z G B q m
  read := source z G B q m
  bits := read z
  stock := stock z B (R:=R)
  sign := sign ok z
  signed := unit ok z
  closed := ordinary ok z

lemma situated (φ : Euc.Space k →ₗᵢ[ℝ] F) : (pattern ok z).situated φ := by
  intro w
  let y := assemble z (cables B) (R.wires w)
  let x := source z G B q m
  let f := fun i (t : (demand z G B q m).Pins × (stock z B w).Pins) =>
    (digit ok w i (y t.2) (x t.1):ℝ)
  have e : value (sign ok z w) = fun t => ∏ i, f i t := by
    funext t
    simp [value,sign,f,x,y]
  change (((demand z G B q m).layout φ).prod ((stock z B w).layout φ)).Pure (value (sign ok z w))
  rw [e]
  refine Tensor.Layout.pure_prod fun i _ => Tensor.Layout.At.pure (s:=Space.spot φ (z i)) ?_
  intro t u g
  have a := (maps ok w).site i (y t.2) (y u.2) (x t.1) (x u.1)
    (grouped z _ _ _ _ _ g.2) (atSite z _ _ _ g.1)
  rw [← cast ok w,← cast ok w] at a
  unfold f
  exact congrArg (Int.cast : ℤ → ℝ) (Int.cast_injective (α:=ℚ) a)

end Codec
end Kernel

end AtgCheck.TagRoute
