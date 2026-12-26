import AtgCheck.GateBudget

/-! Complete movement and copying operators from Section 7.1.
Interpolation uses a grid of signed exterior transfers. Copying uses
OpenAI's exact mask for consistent readings and its bound on all inputs. -/
noncomputable section
namespace AtgCheck.Motion
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical Pointwise RealInnerProductSpace

open Interpolation

theorem copying : CopyOp :=
  ⟨LabelMask.clone,LabelMask.readable,LabelMask.detector⟩

variable (K E : Type) [RCLike K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem moves : Moves K E where
  interpolate s I _ R ε hε := by
    let d := Metric.diam (s : Set E)
    obtain ⟨m,hm,n₀,h₀,room⟩ :=
      choose_scale (abs_nonneg R) hε (D := d) Metric.diam_nonneg (W_nonneg s) (Fintype.card I)
    obtain ⟨g,bitsA,good⟩ := Gate.grid m hm
    obtain ⟨w,hw,row⟩ := g.row_size
    obtain ⟨C,hC⟩ := exists_nat_gt (|R| + (|R|+Fintype.card I)*(bits g.Alt+bits g.Reg+w))
    refine ⟨C,n₀,?_⟩
    intro n hn D _ hD Ω _ choice μ v nonneg one a b t z loc X places
    have load := hD.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg n))
    obtain ⟨c,hc⟩ := cut D (Nat.mul_pos hm hm)
    have count := hc.trans (add_le_add_left (div_le_div_of_nonneg_right load
      (Nat.cast_nonneg (m*m))) _)
    have hfee := room n hn _ count
    obtain ⟨rsize,limit⟩ := cap_bound (abs_nonneg R) (bits_nonneg g.Alt) (bits_nonneg g.Reg)
      hw hm (h₀.trans_le hn) (leg_bits.trans load) count (Nat.cast_nonneg _) hC.le
    let r := c.tags g a b
    have returns : Returned s (C*n) r :=
      c.tag_return g a b (fun i => ⟨(places i).1,(places i).2.1⟩) rsize
    let M := (legs D z).prod r.layout
    have supp : M.supp ⊆ s := (Layout.supp_prod ..).trans
      (Set.union_subset (legs_supp fun i => (places i).2.2) returns.1.supp)
    have bit_count : bits (c.B → g.Alt) = Fintype.card c.B * bits g.Alt := by
      rw [bits_fun,Nat.card_eq_fintype_card]
    obtain ⟨sel,op⟩ := operate (K := K) (L := fun e => legs D (loc e))
      (f := c.kernel g a b) (v := v) nonneg one supp (budget := ε*n + r.charge W)
      (fun k => by
        obtain ⟨B,avg,fit⟩ := c.price (K := K) g a b (by positivity) good choice nonneg one k places
        refine ⟨B,?_,fit⟩
        rw [bit_count,bitsA]
        unfold r
        linarith only [avg,hfee])
    refine ⟨r,returns,stack (c.kernel g a b) sel,fun y => ?_,
      transfer_identity (c.unity g a b) sel,fun p hp x u hx => ?_⟩
    · have size := stack_mass sel y (f := c.kernel g a b)
        (fun k x => c.growth g a b row k y x)
      rw [bit_count] at size
      refine size.trans ?_
      rw [← Real.rpow_natCast,Nat.cast_mul]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) limit
    simpa only [add_assoc] using op p hp x u hx
  clone s R ε hε := by
    obtain ⟨C,n₀,build⟩ := copying.copy K E s R ε hε
    refine ⟨C,n₀,?_⟩
    intro n hn a ha sub y hy X J _ _ _ hX L _ x j reads
    obtain ⟨r,q,D,_,_,maskCost⟩ :=
      build n hn a ha sub y hy X J ((min_le_left ..).trans hX) j
    choose f localF eq _ using fun i : a =>
      copying.read E X J L i Classical.ofNonempty (fun u k => x u ≠ 0 ∧ j u = k)
        (by rintro u v _ _ ⟨hu,rfl⟩ ⟨hv,rfl⟩; exact reads i i.prop u v hu hv)
    refine ⟨r,maskCost.returned,mask q f,maskCost.identity f x (fun i u hu => eq i u _ ⟨hu,rfl⟩),
      fun _ hm => maskCost.sparse _ hm, fun x' c hx p hp => ?_⟩
    refine (maskCost.cost L f localF x' c hx p hp).mono ?_
    linarith only [maskCost.charge]

theorem tools : Copy.Tools where
  moves F V _ _ _ _ _ _ _ := moves F V
  near := near_mix

end AtgCheck.Motion
