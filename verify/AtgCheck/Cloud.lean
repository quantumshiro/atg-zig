import AtgCheck.Shuttle

/-! Replacement of one regular graph by clouds controlled by a second
regular graph. Both halves have equal weight and exactly the same number
of labels. -/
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

def mix (w : Walk X A) (T : X → X) (rev : Function.Involutive T) :
    Walk X (Bool × A) where
  edge a := if a.1 then T else w.edge a.2
  rev a := by
    split
    · exact rev
    · exact w.rev a.2

def inside (X : Type) (h : Walk P B) : Walk (X × P) B where
  edge b x := (x.1,h.edge b x.2)
  rev b x := Prod.ext rfl (h.rev b x.2)

def cloud (w : Walk X A) (h : Walk P B) (code : P ≃ Ticket A D n) :=
  mix (inside X h) (shuttle w code) (shuttle_back w code)

variable [MetricSpace Y]

lemma average_bool (f : Bool → ℝ) : (𝔼 b, f b) = (f true+f false)/2 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]

lemma mix_energy [Nonempty A] (w : Walk X A) (T : X → X) (rev : Function.Involutive T)
    (f : X → Y) :
    2*chargeWalk (mix w T rev) f f =
      (𝔼 x, dist (f (T x)) (f x)^2) + chargeWalk w f f := by
  unfold chargeWalk
  rw [mul_expect,← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  rw [pair,average_bool]
  simp [mix]
  ring

def Applies (w : Walk X A) (c : ℝ) : Prop :=
  ∀ (Z : Type) (_ : MetricSpace Z) (_ : Space Z) (_ : CompleteSpace Z)
    (r : Price ℚ Z), r.d = dist → ∀ f : X → Z, scatter f ≤ c*chargeWalk w f f

theorem from_hull {w : Walk X A} {c : ℝ} (hyp : Applies w c) : Bound w c := by
  intro p
  obtain ⟨Z,_,_,_,r,f,hr,rfl⟩ := TensorRate.Crossing.hull p
  have t := hyp Z inferInstance inferInstance inferInstance r hr f
  unfold cost move
  rw [expect_comm]
  simpa only [spread,hop,Price.d_pull,hr,scatter,chargeWalk,
    dist_comm (f _) (f _)] using t

variable [Space Y] [CompleteSpace Y] [Nonempty P]

def middle (f : X × P → Y) (x : X) := center (fun i => f (x,i))

lemma middle_cost {b : ℝ} {h : Walk P B} (hb : Bound h b)
    (r : Price ℚ Y) (hr : r.d=dist) (f : X × P → Y) :
    (𝔼 x, dist (f x) (middle f x.1)^2) ≤ b * chargeWalk (inside X h) f f := by
  unfold chargeWalk
  rw [pair,pair,mul_expect]
  apply expect_le_expect
  intro x _
  let g (i : P) := f (x,i)
  apply le_trans _ (placed h g hb r hr)
  change mse g (center g) ≤ scatter g
  rw [← Fintype.expect_const (ι:=P) (mse g (center g)),scatter,expect_comm]
  apply expect_le_expect
  intro j _
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (variance g (g j))

omit [Space Y] [CompleteSpace Y] in
lemma charge_nonneg (w : Walk X A) (f : X → Y) :
    0≤chargeWalk w f f := expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

theorem replacement [Nonempty X] [Nonempty A] [Nonempty B] [Nonempty D]
    {w : Walk X A} {h : Walk P B} (code : P ≃ Ticket A D n) {b : ℝ}
    (hw : Bound w n) (hb : Bound h b) (lo : 1 ≤ b) (hi : 3456*b ≤ n) :
    Bound (cloud w h code) n := by
  apply from_hull
  intro Z _ _ _ r hr f
  have hn : (0:ℝ)<n := by linarith
  let u := middle f
  have v := middle_cost hb r hr f
  have e := mix_energy (inside X h) (shuttle w code) (shuttle_back w code) f
  have t := transfer_move (shuttle w code) (shuttle_back w code) f (u ∘ Prod.fst)
  have a := compare f (u ∘ Prod.fst)
  rw [scatter_map u Prod.fst (by intro t; rw [pair]; simp only [Fintype.expect_const])] at a
  have z := long_walk w u r hr hw hn.le (Nat.cast_pos.mp hn)
  rw [← transit w code,mul_div_cancel_right₀ _ hn.ne'] at z
  simp only [Function.comp_apply,u] at t a z
  unfold cloud
  have i := charge_nonneg (inside X h) f
  have m : 0 ≤ 𝔼 x, dist (f (shuttle w code x)) (f x)^2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  have cap := mul_le_mul_of_nonneg_right hi
    (charge_nonneg (mix (inside X h) (shuttle w code) (shuttle_back w code)) f)
  have p := mul_le_mul_of_nonneg_right lo m
  have q := mul_nonneg (le_trans zero_le_one lo) i
  linarith [congrArg (fun x => b*x) e]

end AtgCheck.Poincare
