import AtgCheck.SignedMaps

/-! Spectators and postcomposition. A rational kernel implements the
restriction on every power, including on inputs that do not factor across
the copies. A single common denominator makes the kernel and output
integral after rescaling. -/
noncomputable section
namespace AtgCheck.Paper
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
variable {X Y Z S T : Type}

lemma clear_values [Fintype X] (u : X → ℚ) :
    ∃ (D : ℚ) (q : ℕ), D ≠ 0 ∧ ∀ x, Coeff q (D * u x) := by
  let d := ∏ x, (u x).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (u i).den_nz)
  have integral (x : X) : ∃ z : ℤ, (d:ℚ) * u x = z := by
    obtain ⟨a,h⟩ := Finset.dvd_prod_of_mem (fun i => (u i).den) (Finset.mem_univ x)
    change d = (u x).den * a at h
    exact ⟨(u x).num * a, by rw [h,Nat.cast_mul,mul_right_comm,Rat.den_mul_eq_num]; simp⟩
  choose z hz using integral
  let q := ∑ x, (z x).natAbs
  refine ⟨d,q,by exact_mod_cast hd,fun x => ⟨⟨z x,hz x⟩,?_⟩⟩
  rw [hz]
  have le : (z x).natAbs ≤ q := Finset.single_le_sum (f := fun i => (z i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have e : (z x).natAbs ≤ 2^q := le.trans (Nat.lt_two_pow_self.le)
  have h := (show ((z x).natAbs:ℚ) ≤ 2^q by exact_mod_cast e)
  simpa using h

namespace Kernel
variable [Fintype X]

def act (K : X → Z → ℚ) (n : ℕ) (v : (Fin n → X) → ℚ) (y : Fin n → Z) : ℚ :=
  ∑ x, v x * ∏ j, K (x j) (y j)

lemma pure_power {K : X → Z → ℚ} {u : X → ℚ} {z : Z → ℚ}
    (eq : ∀ y, z y = ∑ x, u x * K x y) (n : ℕ) :
    act K n (tpow u n) = tpow z n := by
  funext y
  simp only [act, tpow_apply, eq, Fintype.prod_sum, Finset.prod_mul_distrib]

variable [Fintype Y] [Fintype Z]
variable {L : Layout S X} {M : Layout T Y} {N : Layout T Z}
  {u : X → ℚ} {s : Y → ℚ} {z : Z → ℚ} {f : S → T}

lemma res_power (g : (Y × X) × Z → ℚ)
    (hg : ((M.prod (L.map f)).prod N).Pure g) (D : ℚ) (s : Y → ℚ)
    (n : ℕ) (v : (Fin n → X) → ℚ) :
    ((Raw.of M s).obj^n * Obj.map f (Raw.of (L.pow n) v).obj).Res
      (Raw.of (N.pow n) (act (fun x z => D * ∑ y, s y * g ((y,x),z)) n v)).obj := by
  rw [← Raw.power_obj, ← Raw.map_obj, ← Raw.prod_obj, Obj.res_obj]
  change ((M.pow n).prod ((L.pow n).map f)).Res (tmul (tpow s n) v) (N.pow n) _
  rw [Layout.res_iff]
  let R := ((M.pow n).prod ((L.pow n).map f)).prod (N.pow n)
  let p (i : Fin n) (a : ((Fin n → Y) × (Fin n → X)) × (Fin n → Z)) :=
    ((a.1.1 i, a.1.2 i), a.2 i)
  have hp (i : Fin n) : R.Local ((M.prod (L.map f)).prod N) (p i) :=
    fun _ _ _ h => ⟨⟨h.1.1 i,fun a e => h.1.2 a e i⟩,h.2 i⟩
  refine ⟨fun a => ∏ i, D * g (p i a),
    Layout.pure_prod (fun i _ => (R.pure_const D).mul (hg.pull (hp i))),fun y => ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [p, tmul_apply, tpow_apply, Finset.prod_mul_distrib, Fintype.prod_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The fixed map may have arbitrary rational entries and arbitrary
spectator amplitudes. The exponent cost is constant per copy. -/
theorem extract (res : ((Raw.of M s).obj * Obj.map f (Raw.of L u).obj).Res
    (Raw.of N z).obj) :
    ∃ (K : X → Z → ℚ) (D : ℚ) (q : ℕ), D ≠ 0 ∧ (∀ x y, Coeff q (K x y)) ∧
      (∀ y, Coeff q (D * z y)) ∧ (∀ y, D * z y = ∑ x, u x * K x y) ∧
      ∀ n (v : (Fin n → X) → ℚ),
        ((Raw.of M s).obj^n * Obj.map f (Raw.of (L.pow n) v).obj).Res
          (Raw.of (N.pow n) (act K n v)).obj := by
  rw [← Raw.map_obj, ← Raw.prod_obj, Obj.res_obj] at res
  change (M.prod (L.map f)).Res (tmul s u) N z at res
  rw [Layout.res_iff] at res
  obtain ⟨g,hg,eq⟩ := res
  let G (p : X × Z) := ∑ y, s y * g ((y,p.1),p.2)
  obtain ⟨D,q,hd,hq⟩ := clear_values (Sum.elim G z)
  refine ⟨fun x y => D * G (x,y),D,q,hd,fun x y => hq (.inl (x,y)),fun y => hq (.inr y),
    fun y => ?_,fun n v => res_power g hg D s n v⟩
  rw [eq, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [tmul_apply, G, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Kernel
end AtgCheck.Paper
