import AtgCheck.PlatformDyadic
import AtgCheck.PlatformBit

/-! Numerical source and target compilers. The bit test at the end of
the pass still has to be accessible to its assigned worker. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical

namespace Dyadic
variable {r z : ℕ}

def lift (r : ℕ) (j v : ℤ) := (2:ℤ)^(j+r).toNat * v

lemma lift_eq (j v : ℤ) (lo : -(r:ℤ) ≤ j) :
    (2:ℚ)^j*v = scaled r (lift r j v) := by
  simp only [scaled,lift,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [←mul_assoc,←zpow_natCast,←zpow_add₀ (by norm_num)]
  rw [show -(r:ℤ)+(↑(j+r).toNat:ℤ) = j by omega]

variable {B X : Type} {n : ℕ}

def number (f : B → X → ℤ) (n z : ℕ) (j : ℤ) (b : B) (x : X) :=
  residue (V n ^ 4) z (lift (V n ^ 4) j (f b x))

def bit (f : B → X → ℤ) (z : ℕ) (j : Menu.Powers n) (i : Fin (V n ^ 4 + 2*z)) :=
  BitTask.read (fun b x => (number f n z j.val b x).toNat.testBit i.val)

theorem card (h : 2*z ≤ V n ^ 4) :
    Fintype.card (Fin (V n ^ 4 + 2*z)) ≤ 2^(4*Series.h n+2) := by
  rw [Fintype.card_fin,pow_add,show 2^(4*Series.h n) = V n ^ 4 by
    rw [V,←pow_mul,mul_comm]]
  omega

def table (f : B → X → ℤ) (h : 2*z ≤ V n ^ 4) :=
  Menu.catalog (card h) (fun _ : Menu.Powers n => fun i => (i.val:ℤ) - (V n ^ 4:ℕ)) (bit f z)

theorem entry (f : B → X → ℤ) (h : 2*z ≤ V n ^ 4) (j : ℤ) (b : B) (x : X)
    (hj : |j| ≤ (V n:ℤ)^4) :
    scaled (V n ^ 4) (number f n z j b x) = (table f h).entry j b x := by
  let a : Menu.Powers n := ⟨j,mem_Icc.mpr (abs_le.mp hj)⟩
  let v := number f n z j b x
  have pos : 0 ≤ v := Int.emod_nonneg _ (by positivity)
  have lt : v < (2:ℤ)^(V n ^ 4 + 2*z) := Int.emod_lt_of_pos _ (by positivity)
  have small : v.toNat < 2^(V n ^ 4 + 2*z) := by
    exact_mod_cast (show (v.toNat:ℤ) < 2^(V n ^ 4 + 2*z) by rwa [Int.toNat_of_nonneg pos])
  unfold table
  rw [Menu.entry _ _ _ a]
  have eq := BitTask.bits _ _ _ small
  rw [← Int.cast_natCast (R:=ℚ) v.toNat,Int.toNat_of_nonneg pos] at eq
  refine eq.trans (sum_congr rfl fun i _ => ?_)
  rw [bit,BitTask.value,Int.cast_natCast]

theorem pass [Finite B] [Finite X] (f : B → X → ℤ) (hz : 0 < z)
    (h : 2*z ≤ V n ^ 4) (bits : ℕ) :
    Nonempty (Passes f (table f h) (V n) bits z) := by
  let R := V n ^ 4
  let num := fun j b x => lift R j (f b x)
  let fee := fun i : Menu.Powers n × B × X => cost R z (num i.1.val i.2.1 i.2.2)
  obtain ⟨cap,upper⟩ := (Set.finite_range fee).bddAbove
  obtain ⟨p,e,low,room⟩ := parameters R hz (2^bits * max 0 cap)
  refine ⟨{
    rounds := 1
    count := Halving.Scale.positive _
    spec _ := p
    prec _ _ := e
    cap _ := max 0 cap
    positive _ := le_max_left ..
    space _ _ := room
    value i j b x := if i = 0 then (2:ℚ)^j * f b x else scaled R (number f n z j b x)
    first _ _ _ := rfl
    last := entry f h
    size _ _ _ _ := 2
    paths _ _ _ _ := paths p R
    weight _ j b x := weight R z (num j b x)
    before := ?_
    after := ?_
    bound := ?_ }⟩
  · intro i hi j b x hj
    obtain rfl : i = 0 := by omega
    have lo := (abs_le.mp hj).1
    rw [←Nat.cast_pow] at lo
    exact (lift_eq j _ lo).trans (before p e _)
  · intro i hi j b x hj
    exact after p e low _
  · intro i hi j b x hj
    let a : Menu.Powers n := ⟨j,mem_Icc.mpr (abs_le.mp hj)⟩
    exact le_trans (upper (Set.mem_range_self (f:=fee) (a,b,x))) (le_max_right ..)

end Dyadic
end AtgCheck.Feedback.Bridge
