import AtgCheck.ProbeArithmetic

/-! A bijection between demanded occurrences and the contiguous buffer in Zig. First come the external pairs, then the tile-major pairs with two consecutive signs for every axis. -/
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

def count (k : ℕ) := p.n + p.n*p.N*(k*2)

def axesIndex (k : ℕ) : Axis k ≃ Fin (k*2) :=
  (((Equiv.prodComm Bool (Fin k)).trans
    ((Equiv.refl (Fin k)).prodCongr finTwoEquiv.symm))).trans finProdFinEquiv

def index (k : ℕ) : Item p.n p.N k ≃ Fin (p.count k) :=
  ((Equiv.refl (Fin p.n)).sumCongr
    ((finProdFinEquiv.prodCongr (axesIndex k)).trans finProdFinEquiv)).trans finSumFinEquiv

lemma axes_val (u : Axis k) : (axesIndex k u).val = 2*u.2.val + u.1.toNat := by
  rcases u with ⟨b,j⟩
  change (finProdFinEquiv (j,finTwoEquiv.symm b)).val = _
  rw [finProdFinEquiv_apply_val,add_comm]
  cases b <;> rfl

lemma first (i : Fin p.n) : (p.index k (.inl i)).val = i.val := rfl

lemma second (i : Fin p.n) (l : Fin p.N) (u : Axis k) :
    (p.index k (.inr ((i,l),u))).val =
      p.n+(i.val*p.N+l.val)*(2*k)+(2*u.2.val+u.1.toNat) := by
  change (finSumFinEquiv (Sum.inr (finProdFinEquiv (finProdFinEquiv (i,l), axesIndex k u))) :
    Fin (p.n+p.n*p.N*(k*2))).val = _
  rw [finSumFinEquiv_apply_right,Fin.val_natAdd,finProdFinEquiv_apply_val]
  dsimp only
  rw [finProdFinEquiv_apply_val,axes_val]
  ring

abbrev Values (p : Setup) (k : ℕ) := Item p.n p.N k → ℕ

def decode (x : p.Values k) : Distances p.n p.N k := fun i => p.unscale (x i)
def array (k : ℕ) (x : ℕ → ℕ) : p.Values k := fun i => x (p.index k i).val

lemma sum (k : ℕ) (x : ℕ → ℕ) :
    ∑ i, p.array k x i = ∑ i ∈ range (p.count k), x i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (p.index k).sum_comp (fun i => x i.val)

def bounded (x : p.Values k) :=
  (∀ i, x (.inl i) ≤ p.dataBound) ∧ ∀ u, x (.inr u) ≤ p.signedBound

def mark (x : p.Values k) (i : Tile p.n p.N) :=
  (axes k).find? fun u => decide (p.hit k (x (.inr (i,u))))

variable {p} (h : p.Valid) (x : p.Values k)
include h

lemma within (a : p.bounded x) : (p.parameters h k).Box (p.decode x) := by
  have e : 0 < (p.step:ℝ) := Nat.cast_pos.mpr h.nonzero
  rintro (i|u)
  · change 0 ≤ (x (.inl i):ℝ)/p.step ∧ (x (.inl i):ℝ)/p.step ≤ p.N
    exact ⟨by positivity,(div_le_iff₀ e).mpr (by exact_mod_cast a.1 i)⟩
  · change 0 ≤ (x (.inr u):ℝ)/p.step ∧ (x (.inr u):ℝ)/p.step ≤ p.M+1
    have z := a.2 u
    rw [signedBound,pivot,← Nat.succ_mul] at z
    exact ⟨by positivity,(div_le_iff₀ e).mpr (by exact_mod_cast z)⟩

lemma hit_iff (i : Tile p.n p.N) (u : Axis k) :
    p.hit k (x (.inr (i,u))) ↔ (p.parameters h k).Eligible p.s (p.decode x) i u := by
  have e : 0 < (p.step:ℝ) := Nat.cast_pos.mpr h.nonzero
  have d : 0 < (p.d:ℝ) := by unfold Setup.d; positivity
  have b : 0 < (p.b:ℝ) := Nat.cast_pos.mpr h.den
  rw [Params.Eligible,Params.T,Params.v,signed,decode]
  dsimp only [parameters]
  rw [h.hinge_eq,s]
  field_simp
  unfold hit
  norm_cast
  rw [show 4*k*p.a*p.d^4=p.d^4*4*k*p.a by ring]

lemma mark_eq : p.mark x = (p.parameters h k).mark p.s (p.decode x) := by
  funext i
  exact List.find?_congr (fun u _ => decide_eq_decide.mpr (hit_iff h x i u))

end Setup
end Exact

end AtgCheck.Probe
