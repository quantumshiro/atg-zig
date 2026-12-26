import AtgCheck.ProbeSteps

/-! Choosing the rational quadratic coefficient and one tolerance for both types of ball. Every sufficiently large integer M works. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Dyadic
variable {W : ℕ} {p : ℝ} {P : Params}

def coefficient (k W m : ℕ) : ℚ :=
  (1 / (W:ℚ)^4) /
    ((stages W:ℚ)^2 + 2*k*stages W*((m:ℚ)+1)^2)

theorem coefficient_pos (k m : ℕ) (ok : 0 < W) : 0 < coefficient k W m := by
  have d : 0 < stages W := NeZero.pos _
  unfold coefficient
  positivity

def parameters (h : Large k W p) (m : ℕ) (hm : 0 < m) : Params :=
  ⟨m,coefficient k W m,W,step W,p,Nat.cast_pos.mpr hm,Rat.cast_pos.mpr
    (coefficient_pos _ _ h.positive),Nat.cast_pos.mpr h.positive,step_pos _⟩

theorem chosen (h : Large k W p) (m : ℕ) (hm : 0 < m) : Chosen k W p (parameters h m hm) := by
  refine ⟨h,rfl,rfl,rfl,?_⟩
  simp only [parameters,coefficient,Params.base,Params.α,Rat.cast_div,Rat.cast_one,
    Rat.cast_pow,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat]
  have d : 0 < stages W := NeZero.pos _
  exact (div_mul_cancel₀ _ (by positivity)).le

lemma tolerance {P Q : Params} (t : P.t = Q.t) (k : ℕ) : P.tol k = Q.tol k := by
  rw [Params.tol,Params.tol,Params.T,Params.T,t]

theorem all_radii [Laws] [NeZero k] (short : ¬ Flat (k+1)) (W : ℕ) (p : ℝ) :
    ∃ M₀ δ : ℝ, 0 < M₀ ∧ 0 < δ ∧
      ∀ P : Params, Chosen k W p P → M₀ ≤ P.M →
        P.Ready k (stages W) (length k W) δ := by
  let η := step W ^ 2 / (100 * (k:ℝ))
  have ep : 0 < η := by
    have := step_pos W
    have := NeZero.pos k
    unfold η
    positivity
  obtain ⟨m,a,t,b,f⟩ := accuracy short (stages W) ep
  obtain ⟨n,d,u,e,g⟩ := accuracy short (length k W) ep
  refine ⟨max m n,min t u,a.trans_le (le_max_left ..),lt_min b e,?_⟩
  intro P v r
  have he : P.tol k = η := by rw [Params.tol,Params.T,v.scale]
  refine ⟨v.budget,lt_min b e,?_,?_⟩
  · rw [he]
    intro X T q x w l
    exact f _ ((le_max_left ..).trans r) T q x w (l.trans (min_le_left ..))
  · rw [he]
    intro X T q x w l
    exact g _ ((le_max_right ..).trans r) T q x w (l.trans (min_le_right ..))

theorem ready [Laws] [NeZero k] (short : ¬ Flat (k+1)) (h : Large k W p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∃ hm : 0 < m,
      (parameters h m hm).Ready k (stages W) (length k W) δ := by
  obtain ⟨M₀,δ,pos,d,v⟩ := all_radii short W p
  refine ⟨δ,d,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop M₀] with m a
  have hm : 0 < m := Nat.cast_pos (α:=ℝ) |>.mp (pos.trans_le a)
  exact ⟨hm,v _ (chosen h m hm) a⟩

lemma powers (q : ℚ) (h : 1 < q) :
    ∀ m : ℕ, ∃ a : ℕ, ((q.den*m : ℕ):ℝ)*(q:ℝ) = a := by
  intro m
  have hn : 0 < q.num := Rat.num_pos.mpr (by linarith)
  refine ⟨q.num.toNat*m,?_⟩
  have e : (q.den:ℚ)*q = q.num := by
    calc
      _ = q.den * ((q.num:ℚ)/q.den) := by rw [Rat.num_div_den]
      _ = _ := by field_simp [ne_of_gt q.den_pos]
  have f : (q.den:ℝ)*(q:ℝ) = (q.num.toNat:ℝ) := by
    exact_mod_cast e.trans (by exact_mod_cast (Int.toNat_of_nonneg hn.le).symm)

  rw [Nat.cast_mul,Nat.cast_mul,mul_right_comm,f]

lemma infinitely_many (k : ℕ) (q : ℚ) (h : 1 < q) :
    ∀ᶠ m in atTop, Large k (q.den*m) (q:ℝ) ∧
      ∃ a : ℕ, ((q.den*m : ℕ):ℝ)*(q:ℝ) = a := by
  have t : Tendsto (fun m => q.den*m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m q.den_pos) tendsto_id
  filter_upwards [t.eventually (eventually_large k (show 1 < (q:ℝ) by exact_mod_cast h))]
    with m hm
  exact ⟨hm,powers q h m⟩

lemma exponents (h : 0 < ε) :
    ∃ q : ℚ, 1 < q ∧ (q:ℝ) < 1 + ε/2 := by
  obtain ⟨q,a,b⟩ := exists_rat_btwn (show (1:ℝ) < 1+ε/2 by linarith)
  exact ⟨q,by exact_mod_cast a,b⟩

end Dyadic

end AtgCheck.Probe
