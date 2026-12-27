import AtgCheck.PlatformCompile

/-! One substitution round on a signed dyadic numerator. Split off
the high multiple before materializing the short residue. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dyadic
open Finset Substitution
open scoped Classical
variable {r z : ℕ}

def residue (r z : ℕ) (v : ℤ) := v % (2:ℤ)^(r+2*z)
def carry (r z : ℕ) (v : ℤ) := v / (2:ℤ)^(r+2*z)
def scaled (r : ℕ) (v : ℤ) := (2:ℚ)^(-(r:ℤ)) * v

lemma split (v : ℤ) :
    scaled r v = scaled r (residue r z v) + (2:ℚ)^((2*z:ℕ):ℤ)*carry r z v := by
  have eq : (residue r z v:ℚ) + 2^(r+2*z)*(carry r z v:ℚ) = v := by
    exact_mod_cast Int.emod_add_mul_ediv v ((2:ℤ)^(r+2*z))
  unfold scaled
  rw [←eq,mul_add,←mul_assoc,←zpow_natCast,←zpow_add₀ (by norm_num)]
  simp

def path (p : Parameters) (j : ℤ) : Path p where
  I := Empty
  w := Empty.elim
  fee := Empty.elim
  j := j
  demand := Empty.elim
  z := Empty.elim
  G := Empty.elim
  l := Empty.elim
  pw i := i.elim
  positive i := i.elim
  cap i := i.elim
  mass := by simp
  integral i := i.elim
  row i := i.elim

theorem cut (p : Parameters) (j : ℤ) :
    (path p j).kept = if p.bottom ≤ j ∧ j < p.z then (2:ℚ)^j else 0 := by
  have h := mul_pos p.allowance (zero_lt_one.trans_le p.u)
  let : IsEmpty (path p j).I := inferInstanceAs (IsEmpty Empty)
  have fits (f) : (path p j).fits f := by rw [Path.fits,Fintype.sum_empty]; exact h.le
  rw [Path.kept,Templates.Batch.retained,Fintype.sum_unique,if_pos (fits _),
    Fintype.sum_unique,if_pos (fits _),Fintype.prod_empty,mul_one]
  simp [Path.inside,path]
  congr 1

theorem full (p : Parameters) (j : ℤ) : (path p j).exactValue = (2:ℚ)^j := by
  let : IsEmpty (path p j).I := inferInstanceAs (IsEmpty Empty)
  rw [Path.exactValue,Fintype.prod_empty,mul_one]
  rfl

def paths (p : Parameters) (r : ℕ) : Fin 2 → Path p :=
  ![path p (-(r:ℤ)),path p p.z]

def weight (r z : ℕ) (v : ℤ) : Fin 2 → ℤ := ![residue r z v,carry r z v]

def cost (r z : ℕ) (v : ℤ) := ∑ i, |(weight r z v i:ℝ)|

lemma before (p : Parameters) (hz : p.z = 2*z) (v : ℤ) :
    scaled r v = contract (paths p r) (weight r z v) Path.exactValue := by
  rw [split (z:=z)]
  simp [contract,Fin.sum_univ_two,paths,weight,full,hz,scaled,mul_comm]

lemma after (p : Parameters) (hz : p.z = 2*z) (room : p.bottom ≤ -(r:ℤ)) (v : ℤ) :
    scaled r (residue r z v) = contract (paths p r) (weight r z v) Path.kept := by
  have lt : -(r:ℤ) < p.z := by have := p.precision; omega
  simp [contract,Fin.sum_univ_two,paths,weight,cut,room,lt,scaled,mul_comm]

theorem parameters (r : ℕ) (hz : 0 < z) (cap : ℝ) :
    ∃ p : Parameters, p.z = 2*z ∧ p.bottom ≤ -(r:ℤ) ∧ cap ≤ 2^(p.b*p.U) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt cap (by norm_num : (1:ℝ)<2)
  let t := r + 2*z + k
  let p : Parameters := ⟨1,(t:ℝ),1,1,2*z,0,le_rfl,by unfold t; positivity,
    by norm_num,by norm_num,by omega,by rw [mul_one]; exact_mod_cast (show 2*z ≤ t by omega)⟩
  refine ⟨p,rfl,Int.ceil_le.mpr ?_,?_⟩
  · simp only [p,t,Int.cast_neg,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) z]
  · change cap ≤ (2:ℝ)^((t:ℝ)*1)
    rw [mul_one,Real.rpow_natCast]
    exact hk.le.trans (pow_le_pow_right₀ (by norm_num) (by unfold t; omega))

theorem reduce (r : ℕ) (hz : 0 < z) (v : ℤ) :
    Nonempty (Islands.Reduction z (scaled r v) (scaled r (residue r z v))) := by
  obtain ⟨p,e,h,b⟩ := parameters r hz (cost r z v)
  exact ⟨{
    n := 1
    f i := if i = 0 then scaled r v else scaled r (residue r z v)
    start := rfl
    finish := rfl
    count := Halving.Scale.positive _
    p _ := p
    prec _ _ := e
    size _ := 2
    paths _ := paths p r
    amount _ := weight r z v
    input i hi := by obtain rfl : i = 0 := by omega
                     exact before p e v
    output _ _ := after p e h v
    budget _ _ := b }⟩

end AtgCheck.Feedback.Bridge.Dyadic
