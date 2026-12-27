import AtgCheck.PlatformPaths

/-! Apply the dyadic construction to the original archive and board
types, including arbitrary signed terms and the boot graph. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical

variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} {A X : Type}

theorem Output.finite (u : Board frame s d t) : Finite (Output u) := by
  let encode := fun o : Output u =>
    (o.firmware,(⟨o.length,Nat.lt_succ_of_le o.room⟩ : Fin (s.limit+1)),o.transfer,o.perm)
  apply Finite.of_injective encode
  rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ h
  simp only [encode,Prod.mk.injEq,Fin.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

namespace Display
variable (y : Display A X v D)

def numerator (p : A) (x : X) :=
  ∑ i, Dyadic.lift (v^3) (y.a.power i) (y.integer i p x).choose

theorem rational (p : A) (x : X) :
    y.a.value p x = (Dyadic.scaled (v^3) (y.numerator p x) : ℝ) := by
  unfold Accelerator.value numerator
  have term (i : y.a.Desc) := Dyadic.lift_eq (r:=v^3) (y.a.power i)
    (y.integer i p x).choose (by exact_mod_cast (abs_le.mp (y.a.bound i)).1)
  simp only [Dyadic.scaled,Int.cast_sum,mul_sum,Rat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  refine (congrArg ((2:ℝ)^y.a.power i * ·) (y.integer i p x).choose_spec).trans ?_
  simpa only [Dyadic.scaled,Rat.cast_mul,Rat.cast_zpow,Rat.cast_ofNat,Rat.cast_intCast] using
    congrArg (fun q : ℚ => (q:ℝ)) (term i)

def initial (z : ℕ) (p : A) (x : X) :=
  Dyadic.scaled (v^3) (Dyadic.residue (v^3) z (y.numerator p x))

def launch {z : ℕ} (hz : 0 < z) (p : A) (x : X) :
    Islands.Reduction z (Dyadic.scaled (v^3) (y.numerator p x)) (y.initial z p x) :=
  (Dyadic.reduce _ hz _).some

end Display

namespace Dispatch
variable {b : Budget} {n : ℕ} {D : ℕ → ℕ}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  (y : Display u.Input frame.Index (V n) (D n))

theorem room (adm : b.Admits n) : 2*b.z n ≤ V n ^ 4 := by
  have := adm.old
  unfold Budget.z
  omega

def binary (adm : b.Admits n) := Dyadic.table y.graph (room adm)

theorem pass (adm : b.Admits n) :
    Nonempty (Passes y.graph (binary y adm) (V n) (b.m n+1+y.a.bits) (b.z n)) := by
  let : Finite (Output u) := Output.finite u
  exact Dyadic.pass _ (Nat.mul_pos (by decide : 0 < 20) (b.Epos _)) _ _

theorem traffic (adm : b.Admits n) (i : (binary y adm).Setting) :
    (((binary y adm).jobs i).graph.bits:ℝ) ≤ b.X n + (b.S n:ℝ)*hp (-0.01) n := by
  change ((0:ℕ):ℝ) ≤ _
  rw [Nat.cast_zero]
  exact add_nonneg (b.Xpos _).le (mul_nonneg (Nat.cast_nonneg _) hp_pos.le)

theorem universal (b : Budget) :
    ∀ᶠ n in atTop, ∀ {F : Type} {frame : Bundle F} {D : ℕ → ℕ}
      {u : Board frame (b.controller n) ((h n)^2) (T n)}
      (y : Display u.Input frame.Index (V n) (D n)),
      ∃ p : Catalog y.Port frame.Index, Bounded b n p ∧
        Nonempty (Passes y.graph p (V n) (b.m n+1+y.a.bits) (b.z n)) ∧ y.Reduced p (b.z n) := by
  filter_upwards [b.admits,Menu.room b Budget.exponent_bits] with n adm header F frame D u y
  have generated := pass y adm
  exact ⟨binary y adm,⟨header,traffic y adm⟩,generated,Display.reduce generated.some⟩

end Dispatch
end AtgCheck.Feedback.Bridge
