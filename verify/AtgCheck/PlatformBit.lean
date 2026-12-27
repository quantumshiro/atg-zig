import AtgCheck.PlatformCompile
import AtgCheck.PlaneBinary

/-! A unary dictionary entry with no internal traffic. The source
of the bit is separate from its local truth table. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.BitTask
open Tasks Finset
open scoped Classical

def leaf : Leaf := ⟨1,1,⟨[0],rfl⟩,true,⟨[none,some false],rfl⟩⟩

def ports : Ports Unit Unit (Fin 0) Unit where
  owner := id
  nodes _ := [(1,.inl leaf)]
  wires := {
    toFun _ := .inl ()
    invFun _ := ⟨(),⟨0,by decide⟩⟩
    left_inv := by
      rintro ⟨⟨⟩,i⟩
      change Fin 1 at i
      obtain rfl : i = 0 := Subsingleton.elim ..
      rfl
    right_inv := by
      rintro (⟨⟩|⟨_,i⟩)
      · rfl
      · exact i.elim0 }

def block : Panel.Block where
  P := Unit
  T := Unit
  X := Unit
  bits := 0
  ports := ports
  input _ := false
  keys := [ports.packet (fun _ => false) Fin.elim0 (),ports.packet (fun _ => true) Fin.elim0 ()]
  covers x b p := by
    have e : x = fun _ => x () := by ext i; cases i; rfl
    have f : b = Fin.elim0 := by ext i; exact i.elim0
    cases p
    rw [e,f]
    cases x () <;> simp

variable {B X : Type}

def read (f : B → X → Bool) : Task B X where
  graph := block
  external b x _ := f b x
  negative := false

theorem value (f : B → X → Bool) (b : B) (x : X) :
    (read f).integer b x = ((f b x).toNat:ℤ) := by
  change 1 * (IslandRam.inputOf block (fun _ => f b x)).signed = _
  rw [one_mul,Panel.Block.signed,sum_eq_single_of_mem (fun _ => false) (mem_univ _)]
  · rw [Panel.Block.run_eq]
    change ports.value (fun _ => f b x) (fun _ => false) = _
    rw [Ports.value,Fintype.prod_unique]
    cases f b x <;> rfl
  · intro w _ ne; exact (ne (funext fun i => Fin.elim0 i)).elim

theorem bits (r z : ℕ) (v : ℕ) (h : v < 2^(r+2*z)) :
    (2:ℚ)^(-(r:ℤ)) * v =
      ∑ i : Fin (r+2*z), (2:ℚ)^((i.val:ℤ)-r) * ((v.testBit i.val).toNat:ℚ) := by
  have decoded : (∑ i : Fin (r+2*z), (2:ℚ)^i.val*((v.testBit i.val).toNat:ℚ)) = v := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℚ)^i*((v.testBit i).toNat:ℚ))]
    exact_mod_cast Planes.recover h
  rw [←decoded,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_eq_add_neg,add_comm (i.val:ℤ),zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),zpow_natCast,mul_assoc]

end AtgCheck.Feedback.Bridge.BitTask
