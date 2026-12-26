import AtgCheck.ProbeReadings

/-! Following a data path or a chain inside one ball. At a junction either representative can be used, with the error of each fixed join charged once. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {l : ℕ}

/-- Representatives of the l+1 columns and the actual tile positions.
The two possible zero-length ties include the external endpoints. -/
structure Track (X : Type) (k l : ℕ) where
  node : Fin (l+1) → Layer k → X
  src : Fin l → Layer k → X
  dst : Fin l → Layer k → X

namespace Track
variable (P : Track X k l) (p : Price ℚ X)

def pull := p.pull (Function.uncurry P.node)

@[simp] lemma pull_d (i j : Fin (l+1)) (u v : Layer k) :
    (P.pull p).d (i,u) (j,v) = p.d (P.node i u) (P.node j v) :=
  Price.d_pull _ _ _ _

def separation := p.d (P.node 0 none) (P.node (Fin.last l) none)

structure Fits (M δ : ℝ) (x : Fin l → Axis k → ℝ) : Prop where
  slack : 0 ≤ δ
  arm (j : Fin (l+1)) (u : Axis k) : p.d (P.node j none) (P.node j (some u)) ≤ M + δ
  catalyst (j : Fin (l+1)) (i : Fin k) :
    2*M ≤ p.d (P.node j (some (true,i))) (P.node j (some (false,i))) + δ
  cross (j : Fin (l+1)) (u v : Axis k) : u.2 ≠ v.2 →
    p.d (P.node j (some u)) (P.node j (some v)) ≤ (⌈√2*M⌉:ℤ) + δ
  start (i : Fin l) (u : Layer k) : p.d (P.node i.castSucc u) (P.src i u) ≤ δ
  finish (i : Fin l) (u : Layer k) : p.d (P.dst i u) (P.node i.succ u) ≤ δ
  tile (i : Fin l) (u : Layer k) : p.d (P.src i u) (P.dst i u) ≤ 1 + δ
  read (i : Fin l) (u : Axis k) : |p.d (P.src i none) (P.dst i (some u)) - x i u| ≤ δ

def width (l : ℕ) : ℝ := 8*l+1

lemma width_pos : 0 < width l := by unfold width; positivity

variable [Laws] {P p} {x : Fin l → Axis k → ℝ} (h : P.Fits p M δ x)

include h in
lemma Fits.columns (m : 0 < M) (small : δ ≤ 1) :
    Columns (P.pull p) M (width l) δ := by
  refine Columns.of_caps m h.slack ?_ ?_ ?_ ?_
  · simpa only [pull_d] using h.arm
  · simpa only [pull_d] using h.catalyst
  · simpa only [pull_d] using h.cross
  intro i j α
  rw [pull_d]
  have cost (a : Fin (l+1)) : p.d (P.node 0 α) (P.node a α) ≤ 4*a.val := by
    induction a using Fin.induction with
    | zero => simp [d_self]
    | succ b ih =>
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      rw [Fin.val_castSucc] at ih
      have t := d_rect p (P.node b.castSucc α) (P.src b α) (P.dst b α) (P.node b.succ α)
      linarith [h.start b α,h.tile b α,h.finish b α,
        d_tri p (P.node 0 α) (P.node b.castSucc α) (P.node b.succ α)]
  unfold width
  linarith [d_tri p (P.node i α) (P.node 0 α) (P.node j α),d_comm p (P.node i α) (P.node 0 α),
    cost i,cost j,show (i.val:ℝ) ≤ l by exact_mod_cast (show i.val ≤ l from Fin.le_last i),
    show (j.val:ℝ) ≤ l by exact_mod_cast (show j.val ≤ l from Fin.le_last j)]

include h in
lemma Fits.near (i : Fin l) (u : Axis k) :
    |(P.pull p).d (i.castSucc,none) (i.succ,some u) - x i u| ≤ 3*δ := by
  rw [pull_d]
  let a := P.node i.castSucc none
  let b := P.node i.succ (some u)
  have right := d_rect p a (P.src i none) (P.dst i (some u)) b
  have left := d_rect p (P.src i none) a b (P.dst i (some u))
  have e := abs_le.mp (h.read i u)
  rw [d_comm p (P.src i none) a,d_comm p b (P.dst i (some u))] at left
  unfold a b at right left
  rw [abs_le]
  constructor <;> linarith [h.start i none,h.finish i (some u)]

end Track

end AtgCheck.Probe
