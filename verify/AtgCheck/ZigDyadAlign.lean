import AtgCheck.ZigDyadShift

/-! Execution of the alignment block in Dyadic.combine. The two
branches share a single proof for the common exponent, the signed
shifts and the checked normalization call. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}

abbrev AlignCtx : Ctx := ("e",.i .w64)::ABM
abbrev LeftCtx : Ctx := ("lhs",.i .w256)::AlignCtx
abbrev RightCtx : Ctx := ("rhs",.i .w256)::LeftCtx

def both : Term RightCtx (I .w256) :=
  .ite s₅ (.binary (.int .sub) s₁ s₀) (.binary (.int .add) s₁ s₀)

def align : Code D AlignCtx :=
  .decl (t := .i .w256) "lhs" false false (shift s₁ s₀) <|
  .decl (t := .i .w256) "rhs" false false (shift s₃ s₁) <|
  .ret (.binary (.normalize false) both s₂)

def dist : Term AlignCtx (I .w64) :=
  .binary (.int .sub)
    (.unary (.castI .asTy) (.binary (.int .max) (.unary .exponent s₁) (.unary .exponent s₂))) s₀

def checkGap : Code D AlignCtx :=
  .guard (.binary (.cmpI .ge) dist (.lit 128)) (.err .overflow) align

def common : Code D ABM :=
  .decl (t := .i .w64) "e" false true
    (.unary (.castI .implicit) (.binary (.int .min) (.unary .exponent s₀) (.unary .exponent s₁)))
      checkGap

theorem both_eq (p : ℕ) (f : Links) (x y : Pair) (e : ℤ) (minus : Bool)
    (h : Safe 256 (coeff minus m n)) :
    both.eval p f (n,m,e,x,y,minus,()) = .ok (coeff minus m n) := by
  cases minus <;> simp only [both,Term.eval,Ref.read,ok_bind,Bool.false_eq_true,
    if_false,if_true,Binary.eval,Integer.eval,coeff]
  · exact checked (w := .w256) (p := p) h.fits
  exact checked (w := .w256) (p := p) h.fits

theorem align_eq (p fuel : ℕ) (f : Links) (minus : Bool)
    (hx : Valid x) (hy : Valid y) (hg : gap x y < 128) :
    align.result p fuel (base p fuel f) (min x.2 y.2,x,y,minus,()) =
      result (combineValue minus (value x) (value y)) := by
  let e := min x.2 y.2
  have hxe : e ≤ x.2 := min_le_left _ _
  have hye : e ≤ y.2 := min_le_right _ _
  have hxl : x.2-e < 128 := by unfold gap at hg; unfold e; omega
  have hyl : y.2-e < 128 := by unfold gap at hg; unfold e; omega
  have hs := coeff_safe minus (scaled_small hx hxl) (scaled_small hy hyl)
  rw [align,Code.result_decl,shift_eval rfl rfl hx hxe hxl,ok_bind,Code.result_decl,
    shift_eval rfl rfl hy hye hyl,ok_bind,Code.result_ret,← combine_scaled minus hxe hye]
  exact call_normalize (both_eq _ _ x y e minus hs) rfl hs.fits (pad (min_fits hx hy))

lemma dist_eq (p : ℕ) (f : Links) (minus : Bool) (hx : Valid x) (hy : Valid y) :
    dist.eval p f (min x.2 y.2,x,y,minus,()) = .ok (gap x y) := by
  rw [dist,Term.eval,promote _ rfl (max_fits hx hy),ok_bind,Term.eval,ok_bind,Binary.eval,
    Integer.eval]
  exact checked (w := .w64) (p := p) (extend33 (exponent_diff (max_fits hx hy) (min_fits hx hy)))

lemma signed128 (p : ℕ) : signed p .w64 128 = .ok 128 :=
  checked (by change SignedFits 64 128; unfold SignedFits; decide)

theorem checkGap_eq (p fuel : ℕ) (f : Links) (minus : Bool)
    (hx : Valid x) (hy : Valid y) (ha : x.1 ≠ 0) (hb : y.1 ≠ 0) :
    checkGap.result p fuel (base p fuel f) (min x.2 y.2,x,y,minus,()) =
      result (combineValue minus (value x) (value y)) := by
  simp [checkGap,Code.result_guard_error,Term.eval,dist_eq p _ minus hx hy,ok_bind,
    signed128,Binary.eval,Cmp.eval]
  by_cases hg : 128 ≤ gap x y
  · rw [if_pos hg,gap_overflow minus hx hy ha hb hg]
  rw [if_neg hg,align_eq p fuel f minus hx hy (lt_of_not_ge hg)]

theorem common_eq (p fuel : ℕ) (f : Links) (minus : Bool)
    (hx : Valid x) (hy : Valid y) (ha : x.1 ≠ 0) (hb : y.1 ≠ 0) :
    common.result p fuel (base p fuel f) (x,y,minus,()) =
      result (combineValue minus (value x) (value y)) := by
  rw [common,Code.result_decl,promote _ rfl (min_fits hx hy),ok_bind,
    checkGap_eq p fuel f minus hx hy ha hb]

end AtgCheck.Zig.Scalar.Dyad
