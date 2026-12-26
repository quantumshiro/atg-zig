import AtgCheck.FeedbackMargins

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

/-! The old exponent is public. The old selector and descriptor
belong to the short exterior sum. Their encoding does not include
the long word summed inside the main graph. -/

variable (b : Budget)

def price := 10240*(2:ℝ)^b.r

lemma index (n : ℕ) :
    (Icc (-((V n:ℤ)^4)) ((V n:ℤ)^4)).card ≤ 2^(4*h n+2) := by
  rw [Int.card_Icc]
  have eq : (V n:ℤ)^4 = 2^(4*h n) := by
    rw [V,Nat.cast_pow,Nat.cast_ofNat,mul_comm 4,←pow_mul]
  rw [eq,pow_add]
  have v : 0 < (2:ℤ)^(4*h n) := by positivity
  rw [Int.toNat_le]
  push_cast
  linarith only [v]

lemma exponent_bits : Slow J (fun n => ((4*h n+2:ℕ):ℝ)) := by
  simpa using ((Slow.const J 4).mul hslow).add (Slow.const J 2)

structure Admits (b : Budget) (n : ℕ) : Prop where
  levels : 1 ≤ b.depth n ∧ (b.depth n:ℝ) ≤ b.a*n
  load : (b.limit n:ℝ)/512 < b.X n ∧ b.X n ≤ (b.limit n:ℝ)/256
  size : (V n:ℝ)^(0.9:ℝ) ≤ b.s n ∧ (b.S n:ℝ) ≤ (V n:ℝ)^(1.2:ℝ)
  precision : h n ≤ b.z n ∧ (b.z n:ℝ) ≤ b.price * b.X n
  old : 100*b.E n+(V n)^3 ≤ (V n)^4
  shared : b.X n + b.S n * hp (-0.01) n < (b.limit n:ℝ)/128

theorem admits : ∀ᶠ n in atTop, b.Admits n := by
  filter_upwards [b.eventual,b.depths,b.sizes,b.traffic,path_room b.A,
    (b.valuesE (Spare.slow hslow b.A)).le] with n g d s t room h'
  refine ⟨d,g.range.2,s,⟨?_,?_⟩,room _ g.valid.upper,t.1⟩
  · unfold z
    have e' : h n ≤ b.E n := by exact_mod_cast h'
    omega
  have l' : (b.E n:ℝ) ≤ b.limit n*2^b.r := by rw [g.exact]; exact_mod_cast g.valid.upper
  rw [z,Nat.cast_mul,Nat.cast_ofNat,price]
  linarith only [l',mul_lt_mul_of_pos_right g.range.2.1
    (by positivity : (0:ℝ)<2^b.r)]

variable {A B F X : Type} {L : Layout F X} {f : ℕ → ℝ}

theorem compression (loss : Spare f b.X) :
    ∀ᶠ n in atTop, ∀ {a : Accelerator A X (V n)} {c : Controller L A (b.controller n)}
      {m : Main c a B} (p : Plan m),
    (∀ x, Close (b.z n) (b.z n)
      (∑ j ∈ Icc (-((V n:ℤ)^4)) ((V n:ℤ)^4), (2:ℝ)^j * m.exterior j m.graph x) (p.total x)) →
    (∀ x, (p.pathCount x:ℝ) ≤ (2:ℝ)^(b.X n + f n)) → p.Compression := by
  filter_upwards [b.eventual,b.admits,loss.le] with n g i l
  intro a c m p near paths
  refine ⟨i.old,near,fun x => ?_⟩
  suffices (p.pathCount x:ℝ) ≤ (2:ℝ)^(9*b.E n) by exact_mod_cast this
  apply (paths x).trans
  rw [←Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
  have e' : 100*(b.limit n:ℝ) < b.E n := by exact_mod_cast g.sparse
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith only [e',i.load.2,l,Nat.cast_nonneg (α:=ℝ) (b.limit n)])

end Budget
end AtgCheck.Feedback
