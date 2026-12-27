import AtgCheck.PlatformInstall

/-! Build a public catalog from signed task graphs. Old exponents
receive disjoint labels. In the exact case a single graph expansion
suffices for every exponent, exterior, and prescribed precision. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

open StageDescent.Series Budget
namespace Menu
variable {B X R : Type} [Fintype R] {n bits : ℕ}

abbrev Powers (n : ℕ) := ↥(Icc (-((V n:ℤ)^4)) ((V n:ℤ)^4))
def width (n bits : ℕ) := 4*h n+2+bits

theorem room (b : Budget) {f : ℕ → ℕ} (small : Slow J (fun n => f n)) :
    ∀ᶠ n in atTop, width n (f n) ≤ b.D n := by
  filter_upwards [(Spare.slow (exponent_bits.add small) (b.A+(b.K-b.c))).le] with n hn
  unfold width Budget.D
  exact_mod_cast hn

def encode (n : ℕ) (card : Fintype.card R ≤ 2^bits) :
    Powers n × R ↪ Word (width n bits) :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [words,width,pow_add,Fintype.card_prod,Fintype.card_coe]
    exact Nat.mul_le_mul (Budget.index n) card)).some

def catalog (card : Fintype.card R ≤ 2^bits) (shift : Powers n → R → ℤ)
    (jobs : Powers n → R → Task B X) : Catalog B X where
  Setting := Powers n × R
  bits := width n bits
  code := encode _ card
  old i := i.1.val
  shift i := shift i.1 i.2
  jobs i := jobs i.1 i.2

theorem entry (card : Fintype.card R ≤ 2^bits) (shift : Powers n → R → ℤ)
    (jobs : Powers n → R → Task B X) (j : Powers n) (b : B) (x : X) :
    (catalog card shift jobs).entry j.val b x =
      ∑ i, (2:ℚ)^(shift j i)*((jobs j i).integer b x:ℚ) := by
  change (∑ i : Powers n × R, if j.val = i.1.val then
    ((jobs i.1 i.2).panel (shift i.1 i.2) b x).signed else 0) = _
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single j]
  · refine sum_congr rfl fun i _ => ?_
    rw [if_pos rfl,Tasks.Panel.Term.signed,Task.value]
    rfl
  · intro k _ h
    exact sum_eq_zero fun i _ => if_neg (fun e => h (Subtype.ext e.symm))
  · simp

variable (card : Fintype.card R ≤ 2^bits) (off : R → ℤ) (jobs : R → Task B X)

def fixed (n : ℕ) := catalog card (fun j : Powers n => fun i => j.val + off i) (fun _ => jobs)

theorem fixed_entry (f : B → X → ℤ)
    (expand : ∀ b x, (f b x:ℚ) = ∑ i, (2:ℚ)^(off i)*((jobs i).integer b x:ℚ))
    (j : ℤ) (b : B) (x : X) (h : |j| ≤ (V n:ℤ)^4) :
    (2:ℚ)^j * (f b x:ℚ) = (fixed card off jobs n).entry j b x := by
  let u : Powers n := ⟨j,mem_Icc.mpr (abs_le.mp h)⟩
  unfold fixed
  rw [entry card _ _ u,expand,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),mul_assoc]

def exact (n exterior precision : ℕ) (f : B → X → ℤ)
    (expand : ∀ b x, (f b x:ℚ) = ∑ i, (2:ℚ)^(off i)*((jobs i).integer b x:ℚ)) :
    Passes f (fixed card off jobs n) (V n) exterior precision where
  rounds := 0
  count := Nat.zero_le _
  spec _ := ⟨1,1,1,1,1,0,le_rfl,by norm_num,by norm_num,by norm_num,le_rfl,by norm_num⟩
  prec i hi := (Nat.not_lt_zero i hi).elim
  cap _ := 0
  positive _ := le_rfl
  space i hi := (Nat.not_lt_zero i hi).elim
  value _ j b x := (2:ℚ)^j * (f b x:ℚ)
  first _ _ _ := rfl
  last := fixed_entry card off jobs f expand
  size _ _ _ _ := 0
  paths _ _ _ _ := Fin.elim0
  weight _ _ _ _ := Fin.elim0
  before i hi := (Nat.not_lt_zero i hi).elim
  after i hi := (Nat.not_lt_zero i hi).elim
  bound i hi := (Nat.not_lt_zero i hi).elim

end Menu
end AtgCheck.Feedback.Bridge
