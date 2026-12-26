import AtgCheck.ZigFraction
import AtgCheck.ZigScalarResult

/-! The private rational normalizer on its full i256 input domain.
The natural gcd is linked to the proved Euclidean loop. Explicit
cast and signed division checks are retained at the boundary values. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}

theorem int_run (p fuel : ℕ) (f : Links) (x : ℤ) :
    int.run p fuel f (x,()) = .ok (x,1) := by
  have one : signed p .w128 1 = .ok 1 := checked (by change SignedFits 128 1; unfold SignedFits; decide)
  simp [int,Method.result,Code.result_ret,Term.eval,Ref.read,ok_bind,one,Binary.eval]

def IntCorrect (m : Method N Q) : Prop :=
  ∀ p fuel f (x : ℤ), SignedFits 128 x →
    m.run p fuel f (x,()) = .ok (pair (x : ℚ)) ∧ Representable (x : ℚ)

theorem int_correct : IntCorrect int := by
  intro p fuel f x h
  simp [pair,Representable,h]
  exact ⟨int_run p fuel f x,by unfold SignedFits; decide⟩

def foundations (p fuel : ℕ) (f : Links) : Links :=
  { f with
    int := fun n => int.run p fuel f (n,())
    gcd := fun a b => (Kernels.gcd.run p fuel {} (a,b,())).2 }

theorem gcd_call (p : ℕ) (f : Links) (enough : 512 ≤ fuel)
    (x y : ℕ) (hx : Fits 256 x) (hy : Fits 256 y) :
    (foundations p fuel f).gcd x y = .ok (Nat.gcd x y) :=
  congrArg Prod.snd (Gcd.correct p fuel {} x y hx hy enough).1

theorem zero_call (p fuel : ℕ) (f : Links) :
    (foundations p fuel f).int 0 = .ok (0,1) := int_run p fuel f 0

def rawQuotient (p : ℕ) (x d : ℤ) : Result ℤ := do
  let a ← Integer.divTrunc.eval p .w256 x d
  signed p .w128 a (.err .overflow)

def raw (p : ℕ) (n d : ℤ) : Result Pair :=
  if d = 0 then .error (.err .divisionByZero)
  else if n = 0 then .ok (0,1)
  else do
    let g ← signed p .w256 (Int.gcd n d : ℤ)
    let s ← (if d < 0 then signed p .w256 (-g) else .ok g : Result ℤ)
    let a ← rawQuotient p n s
    let b ← rawQuotient p d s
    .ok (a,b)

private abbrev G : Ctx := ("g",.i .w256)::Wide
private abbrev S : Ctx := ("signed",.i .w256)::G

private def compute : Code Q S :=
  .ret (.binary (.fraction true) (quotient s₂ s₀) (quotient s₃ s₀))

private def giveSign : Code Q G :=
  .decl (t := .i .w256) "signed" false false
    (.ite (.binary (.cmpI .lt) s₂ (.lit 0)) (.unary .neg s₀) s₀) compute

private def findG : Term Wide (I .w256) :=
  .unary (.toI .intCast) (.binary .gcd (.unary .abs s₀) (.unary .abs s₁))

private def common : Code Q Wide :=
  .decl (t := .i .w256) "g" false true findG giveSign

private def guarded : Code Q Wide :=
  .guard (.binary (.cmpI .eq) s₁ (.lit 0)) (.err .divisionByZero) <|
  .guard (.binary (.cmpI .eq) s₀ (.lit 0)) (.ret .qZero) common

private theorem computed (p fuel : ℕ) (f : Links) (n d g s : ℤ) :
    compute.result p fuel f (s,g,n,d,()) =
      (do let a ← rawQuotient p n s; let b ← rawQuotient p d s; .ok (a,b)) := by
  simp only [compute,Code.result_ret,quotient,Term.eval,Ref.read,Unary.eval,Binary.eval,
    Cast.failure,ok_bind,rawQuotient]

private theorem giveSign_eq (p fuel : ℕ) (f : Links) (n d g : ℤ) :
    giveSign.result p fuel f (g,n,d,()) =
      (do let s ← (if d < 0 then signed p .w256 (-g) else .ok g : Result ℤ)
          let a ← rawQuotient p n s
          let b ← rawQuotient p d s
          .ok (a,b)) := by
  have z : signed p .w256 0 = .ok 0 := checked (by change SignedFits 256 0; unfold SignedFits; decide)
  simp only [giveSign,Code.result_decl,Term.eval,Ref.read,Unary.eval,Binary.eval,
    ok_bind,Cmp.eval,Nat.cast_zero,z,decide_eq_true_eq,computed]

private theorem find_eq (p : ℕ) (f : Links) {g : ℕ}
    (hg : f.gcd n.natAbs d.natAbs = .ok g) :
    findG.eval p f (n,d,()) = signed p .w256 (g : ℤ) := by
  change (f.gcd n.natAbs d.natAbs >>= fun v => signed p .w256 (v : ℤ)) =
    signed p .w256 (g : ℤ)
  rw [hg]
  exact ok_bind g (fun v => signed p .w256 (v : ℤ))

private theorem common_eq (p fuel : ℕ) (f : Links) {g : ℕ}
    (hg : f.gcd n.natAbs d.natAbs = .ok g) :
    common.result p fuel f (n,d,()) =
      (signed p .w256 (g : ℤ) >>= fun g => giveSign.result p fuel f (g,n,d,())) := by
  rw [common,Code.result_decl,find_eq p f hg]

private theorem guarded_eq (p fuel : ℕ) (f : Links)
    (h0 : f.int 0 = .ok (0,1)) :
    guarded.result p fuel f (n,d,()) = if d = 0 then .error (.err .divisionByZero)
      else if n = 0 then .ok (0,1) else common.result p fuel f (n,d,()) := by
  have z : signed p .w256 0 = .ok 0 := checked (by change SignedFits 256 0; unfold SignedFits; decide)
  simp only [guarded,Code.result_guard_error,Code.result_guard_return,Term.eval,Ref.read,
    Binary.eval,Cmp.eval,ok_bind,Nat.cast_zero,z,h0,decide_eq_true_eq]

private theorem with_calls (p fuel : ℕ) (f : Links)
    (h0 : f.int 0 = .ok (0,1))
    (hg : f.gcd n.natAbs d.natAbs = .ok (n.natAbs.gcd d.natAbs)) :
    normalized.run p fuel f (n,d,()) = raw p n d := by
  rw [Method.result,show normalized.body = guarded from rfl,guarded_eq p fuel f h0,common_eq p fuel f hg]
  simp only [giveSign_eq,raw,Int.gcd_def]

theorem normalized_raw (p : ℕ) (f : Links) (enough : 512 ≤ fuel)
    (hn : SignedFits 256 n) (hd : SignedFits 256 d) :
    normalized.run p fuel (foundations p fuel f) (n,d,()) = raw p n d :=
  with_calls p fuel _ (zero_call p fuel f) (gcd_call p f enough _ _ (abs256 hn) (abs256 hd))

end Fraction
end AtgCheck.Zig.Scalar
