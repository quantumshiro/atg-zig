import AtgCheck.TagRouteHarnessUse

/-! For each ordinary or correction letter recover ok genuine signed map on its prescribed bundle. A zero supply has exactly one state. -/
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

def realizable (B : Ball S D E) (w : R.Token) :=
  ∃ f : Paper.Maps (Stamp.rim (cables B) (R.wires w)) (G.ports B q m),
    f.Signed ∧ f.run Stamp.ask = R.data w

omit [Fintype D] [Fintype E] in
lemma zero {v : X → ℕ} [Fintype X] [DecidableEq X] (h : v = 0) :
    Fintype.card (Stamp.Pins v) = 1 ∧ ∀ y : Stamp.Pins v, Stamp.ask y = 1 := by
  subst v
  constructor
  · simp
  intro y
  exact if_pos fun _ => funext fun j => Fin.elim0 j

lemma trivial (w : R.Token) (u : R.wires w = 0)
    (v : Simple (G.ports B q m) (R.data w)) : realizable B w := by
  obtain ⟨f,loc,b,r⟩ := v
  let t : Paper.Maps (Stamp.rim (cables B) (R.wires w)) (G.ports B q m) :=
    ⟨fun s _ x => f s x,fun s _ _ _ _ _ e => loc s _ _ e⟩
  refine ⟨t,fun s _ x => b s x,?_⟩
  funext x
  rw [r,Paper.Maps.run]
  simp only [(zero u).2,t,one_mul,sum_const,card_univ]
  rw [(zero u).1,one_smul]

include ok

lemma possible (w : R.Token) : realizable B w := by
  rcases w with ⟨⟨_|_,_|_⟩,i⟩
  · exact (ok.sound.main_uses i).2
  · exact trivial _ (ok.sound.high_simple i).1 (ok.sound.high_simple i).2
  · exact trivial _ (ok.sound.low_simple i).1 (ok.sound.low_simple i).2
  exact Empty.elim (show Empty from i)

def maps (w : R.Token) := (possible ok w).choose

def digit (w : R.Token) (site : S) (y : Stamp.Pins (R.wires w)) (x : G.Target q m) :=
  ((possible ok w).choose_spec.1 site y x).whole.choose

lemma cast (w : R.Token) (site : S) (y : Stamp.Pins (R.wires w)) (x : G.Target q m) :
    (digit ok w site y x:ℚ) = (maps ok w).entry site y x :=
  ((possible ok w).choose_spec.1 site y x).whole.choose_spec.symm

lemma small (w : R.Token) (site : S) (y : Stamp.Pins (R.wires w)) (x : G.Target q m) :
    |digit ok w site y x| ≤ 1 := by
  have d := ((possible ok w).choose_spec.1 site y x).bound
  change |(maps ok w).entry site y x| ≤ 2^(0:ℕ) at d
  rw [← cast ok w,pow_zero] at d
  exact_mod_cast d

end Codec
end Kernel

end AtgCheck.TagRoute
