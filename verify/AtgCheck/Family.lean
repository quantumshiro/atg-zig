import AtgCheck.Crossing
import AtgCheck.WalkScale

/-! Fixed degree and common bound at arbitrarily large dyadic orders.
All exponents and padding sizes are specified. The cube hypothesis is
used for the sparse power only. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

open OAI.NumberTheory.Transcendence Schanuel CAT
variable {X A Y : Type} [Fintype X] [Fintype A]
variable {P D B : Type} [Fintype P] [Fintype D] [Fintype B]
  {n : ℕ}

def loops (A : Type) : Walk Unit A where
  edge _ := id
  rev _ _ := rfl

theorem stages [Nonempty B] [Nonempty D] [Nonempty P]
    {h : Walk P B} {b : ℝ} (code : P ≃ Ticket (Bool × B) D n)
    (hb : Bound h b) (lo : 1 ≤ b) (hi : 3456*b ≤ n) (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V), Fintype.card V = (Fintype.card P)^m ∧
      ∃ w : Walk V (Bool × B), Bound w n := by
  induction m with
  | zero =>
    refine ⟨Unit,inferInstance,by simp,loops _,from_hull ?_⟩
    intro Y _ _ _ _ _ f
    simp [scatter,chargeWalk,loops]
  | succ m ih =>
    obtain ⟨V,_,size,w,hw⟩ := ih
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by rw [size]; positivity)
    refine ⟨V × P,inferInstance,?_,cloud w h code,replacement code hw hb lo hi⟩
    rw [Fintype.card_prod,size,pow_succ]

def Family (v d : ℕ) (c : ℝ) : Prop :=
  ∀ m : ℕ, ∃ (V A : Type) (_ : Fintype V) (_ : Fintype A),
    Fintype.card V = 2^(m*v+1) ∧ Fintype.card A = 2^d ∧
      ∃ w : Walk V A, Loopless w ∧ Connected w ∧ Bound w c

theorem family_of_sparse {v d e : ℕ} {b : ℝ}
    (sp : Sparse v d b) (lo : 1≤b) (hi : 3456*b ≤ 2^e)
    (cap : 1+(d+2)*2^e ≤ v) :
    Family v (d+2) ((2:ℝ)^(e+6)) := by
  obtain ⟨H,C,_,_,_,hv,hc,_,h,hb⟩ := sp
  let _ : Nonempty C := Fintype.card_pos_iff.mp (by rw [hc];positivity)
  let pad := v-(1+(d+2)*2^e)
  let D := Fin (2^pad)
  have same : Fintype.card H = Fintype.card (Ticket (Bool × C) D (2^e)) := by
    simp only [Ticket,Word,D,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fun,Fintype.card_fin,hv,hc]
    rw [show 2*(2*2^d)=2^(d+2) by ring,← pow_mul,← pow_add,← pow_succ']
    congr 1
    unfold pad
    omega
  let code := Fintype.equivOfCardEq same
  intro m
  obtain ⟨V,_,hs,w,hw⟩ := stages code hb lo (by push_cast;exact hi) m
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by rw [hs];positivity)
  have h' := crossed hw (by push_cast;exact one_le_pow₀ (by norm_num))
  refine ⟨V × Bool,Bool × Bool × C,inferInstance,inferInstance,?_,?_,crossing w,
    loopless w,connected h',?_⟩
  · rw [Fintype.card_prod,hs,hv,Fintype.card_bool,← pow_mul,Nat.mul_comm v m,pow_succ]
  · simp only [Fintype.card_prod,Fintype.card_bool,hc]
    ring
  · push_cast at h'
    rw [show (2:ℝ)^(e+6) = 64*2^e by ring]
    exact h'

variable {k g : ℕ}

def familyWidth (k g : ℕ) := portBits k g (levels k g)
def degreeBits (k g : ℕ) := insideBits k g (levels k g)+2
def gainBits (k g : ℕ) := lengthBits k (levels k g)+6

theorem fixed_degree (k2 : 2 ≤ k) (gap : Mesh.Gap k g) :
    0 < familyWidth k g ∧
    Family (familyWidth k g) (degreeBits k g) ((2:ℝ)^gainBits k g) := by
  have lev := level_bound k2 g
  have one : 1 ≤ lengthBits k (levels k g) := by unfold lengthBits;omega
  have room := space lev g
  refine ⟨by unfold familyWidth;omega,?_⟩
  exact family_of_sparse (sparse k2 gap _ _) (large_beta k2 _)
    (small_beta k2 g) ((Nat.add_le_add_right one _).trans room)

theorem excluded (k2 : 2 ≤ k) (no_cube : ¬ Euc.Flat k) :
    ∃ g, 0 < familyWidth k g ∧
    Family (familyWidth k g) (degreeBits k g) ((2:ℝ)^gainBits k g) := by
  obtain ⟨g,h⟩ := Mesh.missing_iff.mp no_cube
  exact ⟨g,fixed_degree k2 h⟩

end AtgCheck.Poincare
