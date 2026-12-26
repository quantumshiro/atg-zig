import AtgCheck.WalkEnergy

/-! A matching on the port clouds implements the long walk exactly.
Only a direction bit changes in the port. The padding is carried along. -/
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

abbrev Ticket (A D : Type) (n : ℕ) := Bool × Word (Bool × A) n × D

def travel (w : Walk X A) (a : Word (Bool × A) n) (b : Bool) : Equiv.Perm X :=
  if b then along (stay w) n a else (along (stay w) n a).symm

variable (w : Walk X A) (code : P ≃ Ticket A D n)

def shuttle (x : X × P) : X × P :=
  let z := code x.2
  (travel w z.2.1 z.1 x.1, code.symm (!z.1,z.2))

omit [Fintype X] [Fintype A] [Fintype P] [Fintype D] in
lemma shuttle_back : Function.Involutive (shuttle w code) := by
  rintro ⟨x,i⟩
  obtain ⟨⟨(_|_),a,d⟩,rfl⟩ := code.symm.surjective i <;> simp [shuttle,travel]

variable [MetricSpace Y] [Nonempty D]

omit [Fintype A] [Fintype P] [Fintype D] [Nonempty D] in
lemma return_trip (u : X → Y) (a : Word (Bool × A) n) (b : Bool) :
    (𝔼 x, dist (u (travel w a b x)) (u x)^2) =
      𝔼 x, dist (u (along (stay w) n a x)) (u x)^2 := by
  cases b
  · apply Fintype.expect_equiv (along (stay w) n a).symm
    intro x
    simp [travel,dist_comm]
  · rfl

theorem transit (u : X → Y) :
    (𝔼 z, dist (u (shuttle w code z).1) (u z.1)^2) = journey (stay w) n u u := by
  rw [pair,expect_comm]
  let f (y : Ticket A D n) := 𝔼 x, dist (u (travel w y.2.1 y.1 x)) (u x)^2
  have h : (𝔼 i, f (code i)) = 𝔼 y, f y := Fintype.expect_equiv code _ _ (fun _ => rfl)
  change (𝔼 i, f (code i)) = _
  rw [h,pair]
  have h' (b : Bool) : (𝔼 y, f (b,y)) = journey (stay w) n u u := by
    rw [pair]
    simp only [f,return_trip,Fintype.expect_const,journey]
    rw [expect_comm]
  simp only [h',Fintype.expect_const]

omit [Fintype A] [Fintype P] [Fintype D] [Nonempty D] in
lemma transfer_move (T : X → X) (rev : Function.Involutive T) (f u : X → Y) :
    (𝔼 x, dist (u (T x)) (u x)^2) ≤
      3*(2*(𝔼 x, dist (f x) (u x)^2)+(𝔼 x, dist (f (T x)) (f x)^2)) := by
  have h := expect_le_expect (s:=univ) fun x _ => triple (u (T x)) (f (T x)) (f x) (u x)
  have e : (𝔼 x, dist (u (T x)) (f (T x))^2) = 𝔼 x, dist (u x) (f x)^2 :=
    Fintype.expect_equiv (Function.Involutive.toPerm T rev) _ _ (fun _ => rfl)
  rw [← mul_expect,expect_add_distrib,expect_add_distrib,e] at h
  simp_rw [dist_comm (f _) (u _)]
  linarith

end AtgCheck.Poincare
