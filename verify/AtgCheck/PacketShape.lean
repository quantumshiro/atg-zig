import AtgCheck.PacketCost

/-! Automatic choice of the largest admissible power-of-two
packet and the least padded multiple of that packet. -/
namespace AtgCheck.Packets
variable {n h r b a u c z : ℕ}

def length (h r : ℕ) := Nat.log 2 (h / (100*r))
def height (n b : ℕ) := Nat.clog 2 n - b

lemma volume (n b : ℕ) :
    n ≤ 2^b*2^height n b ∧ 2^b*2^height n b ≤ 2^b+2*n := by
  by_cases p : Nat.clog 2 n ≤ b
  · have t := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp p
    rw [height,Nat.sub_eq_zero_of_le p,pow_zero,mul_one]
    exact ⟨t,Nat.le_add_right ..⟩
  have q : 1 < n := by
    by_contra! le
    exact p ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
      (le.trans (Nat.one_le_pow _ _ (by decide))))
  have k := Nat.clog_pos (by decide : 1 < 2) q
  rw [height,←pow_add,Nat.add_sub_of_le (by omega)]
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  have prev := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) q
  have e : 2^Nat.clog 2 n = 2^(Nat.clog 2 n).pred*2 := by
    rw [← pow_succ,show (Nat.clog 2 n).pred + 1 = Nat.clog 2 n from Nat.succ_pred_eq_of_pos k]
  rw [e]
  exact (show 2^(Nat.clog 2 n).pred*2 ≤ 2*n by omega).trans (Nat.le_add_left ..)

lemma automatic (hr : 0 < r) (fits : 100*r ≤ h) (n : ℕ) :
    Fit h r n (height n (length h r)) (length h r) := by
  have q : 0 < 100*r := by omega
  have pos : 1 ≤ h/(100*r) := (Nat.le_div_iff_mul_le q).mpr (by simpa)
  have lo := (Nat.le_div_iff_mul_le q).mp
    (Nat.pow_log_le_self 2 (show h/(100*r) ≠ 0 by omega))
  have hi := (Nat.div_lt_iff_lt_mul q).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (h/(100*r)))
  rw [pow_succ] at hi
  refine ⟨?_,?_,(volume ..).2⟩
  · rw [length,mul_comm 100,mul_assoc]
    exact lo
  · unfold length
    linarith only [hi]

lemma height_bound (size : n ≤ 2^(c*u)) (hc : 0<c) (r : ℕ) :
    height n (length (2^u) r) + length (2^u) r ≤ c*u := by
  have k := Nat.log_mono_right (b:=2) (Nat.div_le_self (2^u) (100*r))
  rw [Nat.log_pow (by decide)] at k
  have q := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr size
  have e := Nat.le_mul_of_pos_left u hc
  unfold height length
  omega

lemma square {m : ℕ} (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [pow_succ 2]
    nlinarith

/-- A sufficient uniform threshold. Finite instances may use
much smaller sizes by testing the inequalities directly. -/
theorem space (hc : 0 < c) (large : 50000*c ≤ u) (rsmall : r ≤ c*u) :
    200*r ≤ 2^(u/10) := by
  let m := u/10
  have pos : 4 ≤ m := by unfold m;omega
  have su : u ≤ 11*m := by unfold m;omega
  have sc : 2200*c ≤ m := by unfold m;omega
  calc
    _ ≤ 200*(c*(11*m)) := Nat.mul_le_mul_left _ (rsmall.trans (Nat.mul_le_mul_left _ su))
    _ = 2200*c*m := by ring
    _ ≤ m^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ sc
    _ ≤ _ := square pos

theorem key_length (hc : 0 < c) (large : 50000*c ≤ u)
    (hr : 0 < r) (rsmall : r ≤ c*u) (key : z^5 ≤ (2^u)^4) :
    z+2 ≤ 2^length (2^u) r := by
  have s := space hc large rsmall
  have u10 : 10 ≤ u := by omega
  have e : 100*r ≤ 2^u := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show u/10 ≤ u by omega)
    omega
  have f := automatic hr e 0
  have b : u < length (2^u) r + u/10 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact f.largest.trans_le (by rw [mul_comm 200,mul_assoc];exact Nat.mul_le_mul_left _ s)
  have width : z ≤ 2^((4*u+4)/5) := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
    rw [←pow_mul]
    rw [←pow_mul] at key
    exact key.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have next := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (4*u+4)/5+1 ≤ length (2^u) r by omega)
  have pos := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ (4*u+4)/5 by omega)
  rw [pow_succ] at next
  omega

end AtgCheck.Packets
