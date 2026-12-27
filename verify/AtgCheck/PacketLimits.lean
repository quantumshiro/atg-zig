import AtgCheck.PacketShape

/-! Uniform advice and visits. Each common-table argument can
contain two trace packets and two corresponding instruction packets.
The remaining bits cover the layer, the indices and the operation. -/
namespace AtgCheck.Packets
variable {c u n r a b h L : ℕ}
def keyBits (u a b r : ℕ) := 4*r*2^b + (64+4*(a+b)+4*u)

lemma advice_limit (hc : 0 < c) (large : 50000*c ≤ u)
    (traces : n ≤ 2^(c*u)) (hr : 0 < r) (rsmall : r ≤ c*u) :
    let t := length (2^u) r
    let w := keyBits u (height n t) t r
    w < 2^u/4 ∧ w+u ≤ 2^u/2 := by
  dsimp only [keyBits]
  have q := space hc large (le_refl (c*u))
  have lim := Nat.pow_le_pow_right (by decide : 0<2) (show u/10 ≤ u by omega)
  have pos : u ≤ c*u := Nat.le_mul_of_pos_left u hc
  have e : 100*r ≤ 2^u := by omega
  have cnt := height_bound traces hc r
  have s := (automatic hr e n).small
  rw [mul_right_comm,mul_assoc 100] at s
  rw [mul_assoc 4 r]
  omega

theorem regular (hc : 0 < c) (large : 50000*c ≤ u)
    (traces : n ≤ 2^(c*u)) (hr : 0 < r) (rsmall : r ≤ c*u)
    (tasks : n ≤ 2*L) :
    let t := length (2^u) r
    let a := height n t
    (∀ z : ℕ, z^5 ≤ (2^u)^4 → z+2 ≤ 2^t) ∧
    2^u*count a t ≤ (2^u+800*L*(c*u))*(6+2*(c*u)^2) ∧
    keyBits u a t r < 2^u/4 ∧
    2^keyBits u a t r * 2^u ≤ 2^(2^u/2) := by
  have v := space hc large rsmall
  have lim := Nat.pow_le_pow_right (by decide : 0<2) (show u/10 ≤ u by omega)
  have fits := automatic hr (show 100*r ≤ 2^u by omega) n
  have adv := advice_limit hc large traces hr rsmall
  exact ⟨fun _ z => key_length hc large hr rsmall z,
    short fits tasks rsmall (height_bound traces hc r),adv.1,advice _ _ adv.2⟩

end AtgCheck.Packets
