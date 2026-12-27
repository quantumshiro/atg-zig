import AtgCheck.IslandLimit

/-! Equation (11.3). This accounting separates the cost of moving
whole input words from per-endpoint shifts, advice and worker startup. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open Packets
variable {h c u l s F W K : ℕ}

structure Task (h c u : ℕ) where
  cap : ℕ
  bits : ℕ
  rows : ℕ
  top : ℕ
  low : ℕ
  fit : Fit h bits rows top low
  record : bits ≤ c*u
  shape : top+low ≤ c*u
  short : rows ≤ 2*cap

def layerFactor (c u : ℕ) := 6+2*(c*u)^2
def Task.visits (q : Task h c u) := count q.top q.low
lemma Task.cost (q : Task h c u) :
    h*q.visits ≤ (h+800*q.cap*(c*u))*layerFactor c u :=
  Packets.short q.fit q.short q.record q.shape

def factor (c u K : ℕ) := 13+(1+800*K*(c*u))*layerFactor c u

/-- K includes the polylogarithm for uniform-table work. The caller
counts the two endpoints of every message even on a self-loop.
The constant twelve allows four operations per whole word in each
of three streams. Starts include partial words, shifts and masks. -/
structure Block (h c u K : ℕ) where
  F : ℕ
  W : ℕ
  slack : ℕ
  starts : ℕ
  workers : ℕ
  task : Fin workers → Task h c u
  startup : h*(starts+workers) ≤ slack
  uniform : ∑ i, (task i).cap ≤ K*(F+W+slack)

namespace Block
variable (s : Block h c u K)
def cap := 12*((s.F+s.W)/h) + s.starts + ∑ i, (s.task i).visits
def load := s.F+s.W+s.slack

theorem total :
    h*(∑ i, (s.task i).visits) ≤
      (h*s.workers+800*(∑ i, (s.task i).cap)*(c*u))*layerFactor c u := by
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  have e : h*s.workers = ∑ _ : Fin s.workers, h := by simp [mul_comm]
  rw [e,←sum_add_distrib,sum_mul]
  exact sum_le_sum fun i _ => (s.task i).cost

theorem island :
    h * s.cap ≤ s.load * factor c u K := by
  have hs : h*s.starts ≤ s.load ∧ h*s.workers ≤ s.load := by
    have k := s.startup
    unfold load
    rw [mul_add] at k
    omega
  have wrap : h*((s.F+s.W)/h) ≤ s.load :=
    (Nat.mul_div_le _ _).trans (Nat.le_add_right ..)
  have t : h*s.workers+800*(∑ i, (s.task i).cap)*(c*u) ≤
      s.load * (1+800*K*(c*u)) := by
    have z : ∑ i, (s.task i).cap ≤ K*s.load := s.uniform
    linarith only [hs.2,Nat.mul_le_mul_right (800*(c*u)) z]
  have m := s.total.trans (Nat.mul_le_mul_right (layerFactor c u) t)
  rw [cap,factor]
  linarith only [wrap,m,hs.1]

end Block
end AtgCheck.Islands
