import AtgCheck.ProbeThresholds

/-! Sufficient large-scale checks by integer arithmetic. The finite margin applies to any valid maximal chain list, including a grouped scan for complete join tables. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Exact
open AtgCheck.Probe.Dyadic
variable {n N W m g j : ℕ}

namespace Setup
variable (p : Setup)

def ample (k : ℕ) :=
  10+2*k ≤ p.W ∧ 74 ≤ p.d ∧ 1152*k*p.W^4 ≤ 2^(p.power-p.W)

instance (k : ℕ) : Decidable (p.ample k) := by unfold ample;infer_instance

variable {p} (h : p.Valid)
include h

lemma step_eq' (k : ℕ) :
    (p.parameters h k).t = AtgCheck.Probe.Dyadic.step p.W := by
  rw [parameters,step_eq]
  simp [Setup.d]

lemma ample_iff : p.ample k ↔ Large k p.W p.price := by
  have rate_eq : rate p.price ^ p.W = 1/(2:ℝ)^(p.power-p.W) := by
    rw [rate,← Real.rpow_mul_natCast (by norm_num),price,sub_mul,
      div_mul_cancel₀ _ (show (p.W:ℝ)≠0 from (Nat.cast_pos.mpr h.scale).ne'),
      one_mul,← Nat.cast_sub h.rising.le,Real.rpow_natCast,div_pow,one_pow]
  have pos : 0 < (2:ℝ)^p.W := by positivity
  have a : (10+2*k ≤ p.W) ↔ (10+2*(k:ℝ) ≤ p.W) := by exact_mod_cast Iff.rfl
  have b : 74 ≤ p.d ↔ 74*AtgCheck.Probe.Dyadic.step p.W ≤ 1 := by
    rw [step_eq,mul_one_div,div_le_one pos,d]
    exact_mod_cast Iff.rfl
  have z : 1152*k*p.W^4 ≤ 2^(p.power-p.W) ↔
      1152*k*((p.W:ℝ)^4*(rate p.price)^p.W) ≤ 1 := by
    rw [rate_eq,← mul_assoc,mul_one_div,div_le_one (by positivity)]
    exact_mod_cast Iff.rfl
  rw [ample,a,b,z]
  exact ⟨fun t => ⟨t.1,t.2.1,t.2.2⟩,fun t => ⟨t.many,t.short,t.cheap⟩⟩

lemma chosen_grid (e : p.ample k) : Chosen k p.W p.price (p.parameters h k) := by
  refine ⟨(ample_iff h).mp e,step_eq' h k,rfl,rfl,?_⟩
  exact (chosen ((ample_iff h).mp e) p.M h.radius).initial

local instance : Laws := Laws.hwAssembled
variable [NeZero k]

theorem margin_bound {l : ℕ} [NeZero l] (A : Layout (p.parameters h k).M p.n p.N k l)
    (x y : p.Values k) (S : Finset (Chain (Tile p.n p.N) l))
    (r : (p.parameters h k).Ready k p.N l δ)
    (spare : (p.parameters h k).Spare l A.board k)
    (box : p.bounded x) (ex : 0 < (p.excess x).value)
    (pack : Packing (A.board.Good (p.mark x)) S)
    (core : A.discrepancy (p.decode x) ≤ δ/(2*p.N))
    (post : Survey.total (A.tested S) (p.decode y)/p.n ≤
      (p.parameters h k).density k p.N l*δ/4) :
    (p.parameters h k).fee*(p.parameters h k).density k p.N l/2 ≤
      (p.margin S.card x y).value := by
  rw [excess_eq h] at ex
  have proof : A.board.Proper S := ⟨pack.disjoint,fun w hw =>
    ⟨(pack.valid w hw).1,(pack.valid w hw).2.1⟩⟩
  rw [mark_eq h] at pack
  rw [margin_eq h]
  have e := Params.heavy (within h x box) A.data r.control r.short r.pre
    r.pos core h.spos h.unit ex
  exact Params.reward r h.spos.le h.unit pack (A.probes _ proof)
    (Params.many spare pack e (within h x box) h.unit) post

end Setup
end Exact

end AtgCheck.Probe
