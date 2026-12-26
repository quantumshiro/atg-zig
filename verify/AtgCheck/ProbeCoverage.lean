import AtgCheck.ProbeMarks
import AtgCheck.ProbeSurvey

/-! The finite incidences required of a core ball. Only the path and chain constraints matter here. Additional tests elsewhere can only increase the discrepancy. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {n N l : ℕ}

namespace Scope
variable (B : Scope I)

def Wire (u v : B.X) (a : ℝ) :=
  ∃ i, (B.ball.link i = (u,v) ∨ B.ball.link i = (v,u)) ∧ B.ball.length i ≤ a

def Read (u v : B.X) (r : I ⊕ ℝ) :=
  ∃ i, (B.ball.pair i = (u,v) ∨ B.ball.pair i = (v,u)) ∧ B.key i = r

variable [Laws] {B} {x : I → ℝ} {p : Price ℚ B.X} {u v : B.X}

lemma Wire.met (h : B.Wire u v a) (test : B.ball.Pass (B.values x) p ε) :
    p.d u v ≤ a + ε := by
  obtain ⟨i,link,b⟩ := h
  have e := (test.cap i).trans (add_le_add b le_rfl)
  rcases link with m|m <;> rw [m] at e
  · exact e
  · rw [d_comm]
    exact e

lemma Read.met {r : I ⊕ ℝ} (h : B.Read u v r) (test : B.ball.Pass (B.values x) p ε) :
    |p.d u v - Sum.elim x id r| ≤ ε := by
  obtain ⟨i,link,b⟩ := h
  have e := test.equality i
  rw [values,b] at e
  rcases link with m|m <;> rw [m] at e
  · exact e
  · rw [d_comm]
    exact e

end Scope

def scores (x : Distances n N k) (w : Fin l → Tile n N) (i : Fin l) := signed x (w i)

structure Contains (B : Scope (Item n N k)) (M : ℝ) (w : Fin l → Tile n N) where
  path : Track B.X k l
  arm (j : Fin (l+1)) (u : Axis k) : B.Wire (path.node j none) (path.node j (some u)) M
  catalyst (j : Fin (l+1)) (i : Fin k) :
    B.Read (path.node j (some (true,i))) (path.node j (some (false,i))) (.inr (2*M))
  cross (j : Fin (l+1)) (u v : Axis k) : u.2 ≠ v.2 →
    B.Wire (path.node j (some u)) (path.node j (some v)) (⌈√2*M⌉:ℤ)
  start (i : Fin l) (u : Layer k) : B.Wire (path.node i.castSucc u) (path.src i u) 0 ∨
    path.node i.castSucc u = path.src i u
  finish (i : Fin l) (u : Layer k) : B.Wire (path.dst i u) (path.node i.succ u) 0 ∨
    path.dst i u = path.node i.succ u
  tile (i : Fin l) (u : Layer k) : B.Wire (path.src i u) (path.dst i u) 1
  read (i : Fin l) (u : Axis k) : B.Read (path.src i none) (path.dst i (some u)) (.inl (.inr (w i,u)))

def DataTest (B : Scope (Item n N k)) (M : ℝ) (j : Fin n) :=
  ∃ h : Contains B M (fun i => (j,i) : Fin N → Tile n N),
    B.Read (h.path.node 0 none) (h.path.node (Fin.last N) none) (.inl (.inl j))

def ProbeTest (B : Scope (Item n N k)) (M : ℝ) (w : Chain (Tile n N) l) :=
  ∃ h : Contains B M w,
    B.Wire (h.path.node 0 none) (h.path.node (Fin.last l) none) 1

variable [Laws] {B : Scope (Item n N k)} {w : Fin l → Tile n N}
  {x : Distances n N k} {p : Price ℚ B.X}

lemma Contains.observed (h : Contains B M w) (test : B.ball.Pass (B.values x) p ε) :
    h.path.Fits p M ε (scores x w) := by
  refine ⟨test.slack,fun j u => (h.arm j u).met test,?_,
    fun j u v e => (h.cross j u v e).met test,?_,?_,fun i u => (h.tile i u).met test,
    fun i u => (h.read i u).met test⟩
  · intro j i
    have e := (abs_le.mp ((h.catalyst j i).met test)).1
    simp only [Sum.elim_inr,id_eq] at e
    linarith
  · intro i u
    rcases h.start i u with m|m
    · simpa only [zero_add] using m.met test
    · rw [m,d_self]
      exact test.slack
  · intro i u
    rcases h.finish i u with m|m
    · simpa only [zero_add] using m.met test
    · rw [m,d_self]
      exact test.slack

lemma DataTest.short {i : Fin n} (test : DataTest B M i) (r : Accurate k N M η δ)
    (e : 0 ≤ η) (small : B.test x ≤ δ) :
    data x i ≤ η + lengths M (scores x (fun j => (i,j))) + N * (√(2*(k:ℝ))*η) := by
  obtain ⟨q,pass⟩ := B.best x
  obtain ⟨track,read⟩ := test
  exact r.data e small (track.observed pass) (read.met pass)

lemma ProbeTest.short {w : Chain (Tile n N) l}
    (test : ProbeTest B M w) (r : Accurate k l M η δ) (small : B.test x ≤ δ)
    (u : Axis k) (gap : 0 < b-η) (long : 1+η < (l:ℝ)*(b-η)) :
    ∃ i, hinge M (signed x (w i) u) ≤ b := by
  obtain ⟨q,pass⟩ := B.best x
  obtain ⟨track,wire⟩ := test
  exact r.probe small (track.observed pass) (wire.met pass) u gap long

end AtgCheck.Probe
