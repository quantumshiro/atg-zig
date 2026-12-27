import AtgCheck.PlatformRails
import AtgCheck.PlatformBoundary

/-! Negative controls for the two platform predicates. These test the
scope of the definitions independently of any next-flat proof. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware
variable {k W l : ℕ} [NeZero k] [NeZero l] {P : Params} {K : Kit P k W l}
  {C : ClockFor K} {r : Series.Rate} {c : Config r} {b : Budget}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {D : ℕ → ℕ} {n L H m j : ℕ} {g : Geometry}

namespace Platform.Limits
variable (a : Platform F b D n)

def emptyArchive : Platform F b D n :=
  { a with archive := ⟨Empty, Empty.elim⟩ }

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem noStorage (margin : r.ε < c.A) (pos : 0 < n)
    (eq : e c.A n * StageDescent.Series.H c.A n = T n * V n)
    (align : c.A = b.A) (ok : b.Aligned n) {z u : ℕ}
    (t : Threshold c g (Poles.ceiling F) b.K z j u n)
    (route : Covers C r.κ L H m n) :
    ¬(emptyArchive a).Supply c g j C L H m := by
  intro s
  obtain ⟨i,_⟩ := (emptyArchive a).successor margin pos eq align ok t route s
  exact Empty.elim i

theorem noSources (margin : r.ε < c.A) (pos : 0 < n)
    (eq : e c.A n * StageDescent.Series.H c.A n = T n * V n)
    (align : c.A = b.A) (ok : b.Aligned n) {z u : ℕ}
    (t : Threshold c g (Poles.ceiling F) b.K z j u n)
    (route : Covers C r.κ L H m n) :
    ¬(emptyArchive a).Sources c g j C L H m :=
  fun src => noStorage a margin pos eq align ok t route ((emptyArchive a).supply src)

def limited (slots : ℕ) (positive : 0 < slots) : Platform F b D n :=
  let board := { a.board with commands := slots, nonempty := positive }
  { a with board := board, archive := {
      State := Unit
      graph _ := {
        size := 0
        occupied := 0
        a := {
          Desc := Empty
          bits := 0
          code := ⟨Empty.elim,fun i => i.elim⟩
          power := Empty.elim
          bound i := i.elim
          term := Empty.elim }
        short := Nat.zero_le _
        integer i := i.elim } } }

def tiny := limited a 1 (by decide)

omit [NeZero k] [NeZero l] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem zeroFits (c : Config r) (b : Budget) (z : ℕ) :
    ∀ᶠ n in atTop, ∀ (a : Platform F b D n) j slots (positive : 0 < slots),
      (limited a slots positive).Fits c j z (some ()) := by
  filter_upwards [switch_size r c.A z,replicas 0 b.K] with n size rep a j slots positive
  refine ⟨?_,Nat.zero_le _,rep 0 (Nat.zero_le _)⟩
  change (↑(0:ℕ):ℝ) + _ ≤ _
  apply le_trans _ size
  exact add_le_add_left (by simp only [Nat.cast_zero,Rate.target]
                            exact mul_nonneg (Nat.cast_nonneg _) hp_pos.le) _

omit [NeZero k] [NeZero l] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem tooSmall (c : Config r) (b : Budget) (z : ℕ) :
    ∀ᶠ n in atTop, ∀ (a : Platform F b D n) (j : ℕ), ¬(tiny a).Install c j z := by
  filter_upwards [zeroFits (D:=D) (F:=F) c b z] with n fits a j install
  exact (by decide : ¬(12 ≤ (1:ℕ))) ((tiny a).capacity install (fits a j 1 (by decide))).1

omit [NeZero k] [NeZero l] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem noTargets (c : Config r) (b : Budget) (z : ℕ) :
    ∀ᶠ n in atTop, ∀ (a : Platform F b D n) j slots (positive : 0 < slots),
      T n*slots ≤ b.B n → ¬(limited a slots positive).Targets c j z := by
  filter_upwards [zeroFits (D:=D) (F:=F) c b z,b.eventual] with n fits ok a j slots pos cap tgt
  exact cap.not_gt ((limited a slots pos).exceeds_auxiliary ok tgt (fits a j slots pos))

/-- Preserve the board dimensions, ROM and timing, but disconnect
the frame inputs. No instruction budget repairs this loss. -/
def blind : Platform F b D n :=
  { a with board := { a.board with read := fun _ _ _ => false },
           archive := ⟨a.archive.State,a.archive.graph⟩ }

omit [NeZero k] [NeZero l] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem disconnected {z : ℕ} {i} (fit : (blind a).Fits c j z (some i)) :
    ¬(blind a).Targets c j z := by
  intro tgt
  obtain ⟨s⟩ := tgt i fit
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (a.count ▸ b.Epos n : 0 < Fintype.card a.frame.J)
  let x : Bool → a.frame.Index := fun v t _ => (Bank.letter a t).symm (fun _ => v)
  let l := s.placement
  let p := (Bank.port a u).symm 0
  have h (v : Bool) := l.read _ (x v) (fun _ => false) (fun _ => false) u rfl p
  have same : x false u p = x true u p := by
    apply (l.rails.letter u).injective
    funext r
    exact (h false r).symm.trans (h true r)
  have eq := congrArg (Bank.letter a u) same
  simp only [x,Equiv.apply_symm_apply] at eq
  exact Bool.false_ne_true (congrFun eq 0)

/- Both counterexamples at the very same scales, even after choosing
the routing policy from the gap. No Section 15 price hypothesis. -/
omit [NeZero l] in
theorem counterexamples_from_gap {bits : ℕ} (gap : AtgCheck.Mesh.Gap (k+1) bits)
    (p₀ : ℚ) (hp : 1 < p₀) (minW L H : ℕ) (g : Geometry) (z : ℕ)
    (align : c.A = b.A) (margin : r.ε < c.A) :
    ∃ W : ℕ, minW ≤ W ∧ 13 ≤ r.κ*W ∧
      ∃ (P : Params) (K : Kit P k W (length k W)) (C : ClockFor K) (m j : ℕ),
        (c.A:ℝ) < j*r.drop ∧
        ∀ᶠ n in atTop, Covers C r.κ L H m n ∧
          ∀ (a : Platform F b D n) (i : ℕ), j ≤ i →
            ¬(emptyArchive a).Sources c g i C L H m ∧
            ∀ slots (pos : 0 < slots),
              ¬(blind (limited a slots pos)).Targets c i z := by
  obtain ⟨W,mn,growth,_,all⟩ := scales gap p₀ hp r.pos minW
  obtain ⟨_,P,_,_,_,_,K,C,works⟩ := all.exists
  obtain ⟨m,route⟩ := works L H
  obtain ⟨j,u,le,h⟩ := uniform c g (Poles.ceiling F) b.K z
  refine ⟨W,mn,growth,P,K,C,m,j,le,?_⟩
  filter_upwards [route,h,b.eventual,e_eq c.A,eventually_gt_atTop 0,
    zeroFits (D:=D) (F:=F) c b z] with n cover th ok eq pos fits
  exact ⟨cover,fun a i more =>
    ⟨fun src => noSources a margin pos eq align ok th cover (src.mono more),
     fun slots p => by
       have f := fits a i slots p
       exact disconnected (limited a slots p) (i:=()) ⟨f.size,f.switches,f.broadcast⟩⟩⟩

end Platform.Limits
end AtgCheck.Feedback.Bridge

#print axioms AtgCheck.Feedback.Bridge.Platform.Limits.noStorage
#print axioms AtgCheck.Feedback.Bridge.Platform.Limits.tooSmall
#print axioms AtgCheck.Feedback.Bridge.Platform.Limits.noSources
#print axioms AtgCheck.Feedback.Bridge.Platform.Limits.noTargets
#print axioms AtgCheck.Feedback.Bridge.Platform.Limits.disconnected
#print axioms AtgCheck.Feedback.Bridge.Platform.Limits.counterexamples_from_gap
