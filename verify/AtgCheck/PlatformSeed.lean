import AtgCheck.PlatformItinerary

/-! An exact initial tagged layer for an unmodified signal. All
permutation slots are live. No substitution or discard is necessary. -/
noncomputable section
namespace AtgCheck.TagRoute.Call.Seed
open OAI.NumberTheory.Transcendence Tensor
open StageDescent Digit Finset
open scoped Classical
variable {k g w c U : ℕ} {J : Type} [Fintype J]

def spec (c : ℕ) (hu : 0 < U) : Substitution.Parameters :=
  ⟨U,c+1,1,1,(c+1)*U,0,by exact_mod_cast hu,by positivity,by norm_num,by norm_num,
    Nat.mul_pos (Nat.succ_pos _) hu,by push_cast; exact le_rfl⟩

def funds (c : ℕ) (hu : 0 < U) : Budget (spec c hu) 0 :=
  ⟨1,0,1,0,0,by decide,by decide,le_rfl,by simp⟩

abbrev initial (J : Type) [Fintype J] (g w c : ℕ) (hu : 0 < U) :=
  prepare (spec c hu) Unit J (Fin (2^g)) (Bits w) Empty

def display (J : Type) [Fintype J] (g w c : ℕ) (hu : 0 < U) :
    (initial J g w c hu).Display 0 where
  cost _ _ := ⟨0,0,0,0⟩
  fits _ _ := ⟨fun i => Fin.elim0 i,Nat.zero_lt_one,Nat.zero_lt_one,Nat.zero_lt_one,Nat.zero_lt_one⟩

theorem runs (hu : 0 < U) (hw : g ≤ w) (fee : 4*k*g ≤ w)
    (eq : U = Fintype.card J*(2^g*w)) (c : ℕ) :
    Protocol (first (Empty.elim : Empty → Fin k) (spec c hu) Unit J g w 0)
      (display J g w c hu) (funds c hu) 0 0 c U where
  stage := .start
  radius := by simp [funds]
  amount := by simp [Hardware.Rates.volume,eq]
  volume := rfl
  registered h _ := by
    unfold publish
    rw [Digit.Stage.Display.join]
    simp [Budget.allow,Budget.K,Budget.layout,Budget.length,Budget.cost,Budget.transport,
      Budget.volume,Meter.join,Meter.report,display,funds,spec]
  settled := by
    intro F _ _ φ i a
    have zero : (live (Empty.elim : Empty → Fin k) J g w).cost φ = 0 := by
      apply sum_eq_zero
      rintro ⟨j,x|x⟩ _
      · exact dist_self _
      exact x.elim
    simp [first,zero,display]
  buffers := by simp
  bits := by
    simp only [logHist,Stage.size,zero_mul,add_zero,size,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)
  fee := by
    simp only [Fintype.card_unit,Nat.cast_one,one_mul,funds,spec,
      logHist,Stage.size,zero_mul,add_zero]
    rw [le_div_iff₀ (by norm_num)]
    have h := Nat.mul_le_mul_left (Fintype.card J*2^g) fee
    rw [eq,←Nat.mul_assoc]
    push_cast
    have le : (Fintype.card J:ℝ)*2^g*(4*k*g) ≤ Fintype.card J*2^g*w := by exact_mod_cast h
    linarith only [le]
  limits := by
    simp only [Hardware.Rates.volume,Fintype.card_unit,zero_add,one_mul,spec,←eq]
    nlinarith [Nat.cast_nonneg (α:=ℝ) U,Nat.cast_nonneg (α:=ℝ) c]
  margin := ⟨Nat.zero_le _,le_rfl⟩

def packet (g w : ℕ) : Packet g w Empty :=
  ⟨id,fun _ _ => false,fun _ _ => false,Empty.elim,Empty.elim⟩

def pins (J : Type) (g w : ℕ) : Unit → Row J Empty g w := fun _ _ => packet g w

theorem one (J : Type) [Fintype J] (g w : ℕ) : tensor (pins J g w) = 1 := by
  have e : (packet g w).value = 1 := by
    rw [value,Tag.entry,if_pos ⟨Function.bijective_id,fun _ => rfl⟩,reserve,if_pos (show (packet g w).left = (packet g w).right from rfl),one_mul]
  simp [tensor,product,pins,e]

set_option maxHeartbeats 1200000 in
theorem unity (hu : 0 < U)
    (R : Protocol (first (Empty.elim : Empty → Fin k) (spec c hu) Unit J g w 0)
      (display J g w c hu) (funds c hu) 0 0 c U) :
    ∑ z : Output (display J g w c hu) (funds c hu),
      ((display J g w c hu).product z.val (pins J g w):ℝ) = 1 := by
  let d := display J g w c hu
  let f := publish d (funds c hu)
  have eq := d.restrict f R.registered (pins J g w)
  have a : (initial J g w c hu).value (pins J g w) = 1 := by
    rw [initial,prepare,Stage.input]
    have h := congrArg (Int.cast (R:=ℚ)) (one J g w)
    simpa only [tensor,Int.cast_prod,Call.pin,Int.cast_sum,Int.cast_one] using h
  rw [a] at eq
  have zero (z : d.Outputs f) : d.power f z = 0 := by
    simp [Digit.Stage.Display.power,Meter.exponent]
  simp only [Digit.Stage.Display.equation,zero,zpow_zero,one_mul] at eq
  have e := congrArg (Rat.cast (K:=ℝ)) eq.symm
  change ∑ z : d.Outputs f, (d.product z.val (pins J g w):ℝ) = 1
  simp only [Digit.Stage.Display.product,Int.cast_prod,Rat.cast_sum,Rat.cast_prod,
    Rat.cast_intCast,Rat.cast_one] at e ⊢
  convert e using 2
  ext; simp only [mem_univ]

end AtgCheck.TagRoute.Call.Seed
