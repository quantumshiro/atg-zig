import AtgCheck.Cloud
import AtgCheck.CubeGap

/-! A loopless double cover with extra edges between the two copies.
Invariance along all edges forces constancy by testing the real line. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

open OAI.NumberTheory.Transcendence Schanuel CAT
variable {X A Y : Type} [Fintype X] [Fintype A]

def twin (x : X × Bool) := (x.1,!x.2)

omit [Fintype X] in
lemma back_twin : Function.Involutive (twin (X:=X)) := by intro x;simp [twin]

def acrossEdge (w : Walk X A) : Walk (X × Bool) A where
  edge a x := (w.edge a x.1,!x.2)
  rev a x := by simp [w.rev a x.1]

def crossing (w : Walk X A) := mix (acrossEdge w) twin back_twin

def Loopless (w : Walk X A) := ∀ a x, w.edge a x ≠ x

omit [Fintype X] [Fintype A] in
lemma loopless (w : Walk X A) : Loopless (crossing w) := by
  rintro ⟨(_|_),a⟩ ⟨x,(_|_)⟩ <;> simp [crossing,mix,twin,acrossEdge]

variable [Nonempty A] [Nonempty X]

omit [Nonempty X] in
lemma transfer_walk [MetricSpace Y] (w : Walk X A) (f g : X → Y) :
    chargeWalk w g g ≤ 3*(2*(𝔼 x, dist (f x) (g x)^2)+chargeWalk w f f) := by
  have h := expect_le_expect (s:=univ) fun a _ => transfer_move (w.edge a) (w.rev a) f g
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const,expect_comm,
    expect_comm (f:=fun a x => dist (f (w.edge a x)) (f x)^2)] at h
  exact h

theorem crossed {w : Walk X A} {c : ℝ} (hw : Bound w c) (pos : 1≤c) :
    Bound (crossing w) (64*c) := by
  apply from_hull
  intro Z _ _ _ r hr f
  let u x := f (x,true)
  let z := u ∘ Prod.fst (β:=Bool)
  let E := 𝔼 x, dist (f (twin x)) (f x)^2
  have a : (𝔼 x, dist (f x) (z x)^2) ≤ E := by
    apply expect_le_expect
    rintro ⟨x,(_|_)⟩
    · simp [twin,z,u,dist_comm]
    · simp [twin,z,u]
  have cover := compare f z
  rw [show scatter z = scatter u from scatter_map u Prod.fst (by
    intro h;rw [pair];simp only [Fintype.expect_const])] at cover
  have i := placed w u hw r hr
  have h := transfer_walk (acrossEdge w) f z
  have j : chargeWalk (acrossEdge w) z z = chargeWalk w u u := by
    rw [chargeWalk,pair]
    simp only [acrossEdge,z,Function.comp_apply,Fintype.expect_const,chargeWalk]
  rw [j] at h
  have m : 2*chargeWalk (crossing w) f f = E+chargeWalk (acrossEdge w) f f :=
    mix_energy ..
  have e : 0 ≤ E := expect_nonneg fun _ _ => sq_nonneg _
  have p : 0≤c := by linarith
  linarith [mul_le_mul_of_nonneg_left h p,mul_le_mul_of_nonneg_left a p,
    mul_le_mul_of_nonneg_right pos e,mul_nonneg p (charge_nonneg (acrossEdge w) f),
    congrArg (fun x => c*x) m]

def Connected (w : Walk X A) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun i j => ∃ a, w.edge a i = j) x y

theorem connected {w : Walk X A} {c : ℝ} (hw : Bound w c) : Connected w := by
  obtain ⟨r,h,_⟩ := Box.line
  intro x y
  let R (i j : X) := ∃ a, w.edge a i = j
  let C := Relation.ReflTransGen R x
  let f (i : X) : ℝ := if C i then 0 else 1
  have same (a : A) (i : X) : C (w.edge a i) ↔ C i :=
    ⟨fun t => t.tail ⟨a,w.rev a i⟩,fun t => t.tail ⟨a,rfl⟩⟩
  have cut (a : A) (i : X) : f (w.edge a i) = f i := by simp only [f,same]
  have e := hw (r.pull f)
  simp only [spread,hop,Price.d_pull,h,cost,move,cut,dist_self,zero_pow (by decide : 2≠0),
    Fintype.expect_const,mul_zero] at e
  have zero : ∀ i j, dist (f i) (f j)^2 = 0 := by
    have s : (∑ i, ∑ j, dist (f i) (f j)^2) ≤ 0 := by
      simp only [Fintype.expect_eq_sum_div_card,← sum_div] at e
      have hc : (0:ℝ)<Fintype.card X := by positivity
      simpa only [div_le_iff₀ hc,zero_mul] using e
    intro i j
    exact le_antisymm ((single_le_sum (f:=fun j => dist (f i) (f j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)).trans ((single_le_sum
        (f:=fun i => ∑ j, dist (f i) (f j)^2) (fun _ _ => sum_nonneg fun _ _ =>
          sq_nonneg _) (mem_univ i)).trans s)) (sq_nonneg _)
  change C y
  by_contra bad
  have good : C x := .refl
  simpa [f,bad,good] using zero x y

end AtgCheck.Poincare
