import AtgCheck.CircuitMass
import AtgCheck.Replay

/-! Definition 16.1 for the matrix product in §17. The same label in
two entries means the same variable, and the correction always has the
prescribed inner dimension. The list starts at the output end. -/
noncomputable section
namespace AtgCheck.Circuit
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Finset
open scoped Classical Matrix
variable {I O M V A J X R : Type}

structure Gate (M V X : Type) where
  read : M → M → Option V
  rank : ℕ
  left : M → Fin rank → V
  right : Fin rank → M → V
  seen : X → M → Bool

namespace Gate
variable (g : Gate M V X) [CommSemiring R]

def block (z : V → R) (i j : M) :=
  match g.read i j with
  | none => 0
  | some v => z v

def extra (z : V → R) : Matrix M M R :=
  (Matrix.of fun i l => z (g.left i l)) * (Matrix.of fun l j => z (g.right l j))

def step (z : V → R) (x : X) : Matrix M M R := Matrix.of fun i j =>
  if g.seen x i then g.block z i j + g.extra z i j else 0

theorem rank_bound [Fintype M] (z : V → ℂ) : (g.extra z).rank ≤ g.rank := by
  unfold extra
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _ |>.trans
    (by rw [Fintype.card_fin]))

theorem degree_mass [Fintype M] (h : g.rank ≤ Fintype.card M) (x : X) (i j : M) :
    Budget (g.step MvPolynomial.X x i j) 2 (1 + Fintype.card M) := by
  have r : Budget (g.block MvPolynomial.X i j) 2 1 := by
    unfold block
    split
    · exact Budget.zero
    exact (Budget.atom _).mono (by decide) le_rfl
  have e : Budget (g.extra MvPolynomial.X i j) 2 (Fintype.card M) := by
    rw [extra,Matrix.mul_apply]
    exact (Budget.sum (fun k => (Budget.atom (g.left i k)).mul
      (Budget.atom (g.right k j)))).mono le_rfl (by simpa using h)
  rw [step,Matrix.of_apply]
  split
  · exact r.add e
  exact Budget.zero

theorem eval_step (z : V → ℂ) (x : X) (i j : M) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) z (g.step MvPolynomial.X x i j) =
    g.step z x i j := by
  change (MvPolynomial.eval₂Hom _ _) _ = _
  simp only [step,block,extra,Matrix.of_apply,Matrix.mul_apply]
  split
  · split <;> simp
  simp

end Gate

structure Scheme (M V X : Type) where
  start : M → X → V
  finish : X → M → V
  stages : List (Gate M V X)

namespace Scheme
variable [Fintype M] (s : Scheme M V X)

def layers [CommSemiring R] (z : V → R) (x : X) :
    List (Gate M V X) → M → R
  | [], i => z (s.start i x)
  | g :: rest, i => ∑ k, g.step z x i k * layers z x rest k

def output [CommSemiring R] (z : V → R) (x : X) :=
  ∑ i, z (s.finish x i) * s.layers z x s.stages i

def polynomials (x : X) : Ring V := s.output MvPolynomial.X x

def Volume (gs : List (Gate M V X)) :=
  (Fintype.card M * (1 + Fintype.card M))^gs.length

lemma layer_budget (gs : List (Gate M V X)) (rank : ∀ g ∈ gs, g.rank ≤ Fintype.card M)
    (x : X) (i : M) :
    Budget (s.layers MvPolynomial.X x gs i) (2*gs.length+1) (Volume gs) := by
  induction gs generalizing i with
  | nil => simpa only [layers,List.length_nil,mul_zero,zero_add,Volume,pow_zero]
      using Budget.atom (s.start i x)
  | cons g rest ih =>
    rw [layers]
    have p := Budget.sum fun k =>
      (g.degree_mass (rank _ (List.mem_cons_self ..)) x i k).mul
        (ih (fun j hj => rank j (List.mem_cons_of_mem _ hj)) k)
    exact p.mono (by simp;omega) (by simp only [Volume,List.length_cons,pow_succ']; rw [mul_assoc])

theorem budget (rank : ∀ g ∈ s.stages, g.rank ≤ Fintype.card M) (x : X) :
    Budget (s.polynomials x) (2*s.stages.length+2) (Fintype.card M * Volume s.stages) := by
  have b := Budget.sum fun i =>
    (Budget.atom (s.finish x i)).mul (s.layer_budget _ rank x i)
  exact b.mono (by omega) (by simp)

theorem specialize (z : V → ℂ) (x : X) :
    s.output z x = MvPolynomial.eval₂ (Int.castRingHom ℂ) z (s.polynomials x) := by
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) z
  have stage (g : Gate M V X) (i j) : ev (g.step MvPolynomial.X x i j) = g.step z x i j :=
    g.eval_step z x i j
  have all (gs : List (Gate M V X)) (i) : ev (s.layers MvPolynomial.X x gs i) =
      s.layers z x gs i := by
    induction gs generalizing i with
    | nil => exact MvPolynomial.eval₂Hom_X' ..
    | cons g gs ih =>
      simp only [layers,map_sum,map_mul,stage,ih]
  change _ = ev (s.output MvPolynomial.X x)
  rw [output,output,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,all,MvPolynomial.eval₂Hom_X']

theorem certificate {P : (X → ℂ) → ℝ → Prop} {u N : ℝ} (z : V → ℂ)
    (rank : ∀ g ∈ s.stages, g.rank ≤ Fintype.card M)
    (norm : ∀ v, ‖z v‖ ≤ N) (price : ∀ w, P (s.output w) u) :
    ∃ c : Transfer.Certificate P (s.output z) u V,
      c.Fits (2*s.stages.length+2) (Fintype.card M * Volume s.stages) N := by
  have valid (w) : P (fun x => MvPolynomial.eval₂ (Int.castRingHom ℂ) w (s.polynomials x)) u := by
    rw [← funext (s.specialize w)]
    exact price w
  exact ⟨⟨s.polynomials,z,s.specialize z,valid⟩,
    fun x => (s.budget rank x).degree,fun x => (s.budget rank x).mass,norm⟩

end Scheme
end AtgCheck.Circuit
