import AtgCheck.Family

/-! The factored expressions returned by poincare.Parameters.sizes.
No integer of the full vertex width is required to name the family. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

structure Encoding (k g : ℕ) where
  height : ℕ
  repetition : ℕ
  levelLog : ℕ
  leafRate : ℕ
  degreeRate : ℕ
  padRate : ℕ
  height_ok : height = depth k g
  repetition_ok : repetition = copies k g
  levelLog_ok : levelLog = levelBits k g
  leaf_ok : leafRate = 2*k+repetition
  degree_ok : degreeRate = 3*k+2*repetition
  pad_ok : padRate = 5*k+2*repetition

variable {k g : ℕ} (p : Encoding k g)

def Encoding.count := 2^p.levelLog
def Encoding.logPath := k*p.count-2
def Encoding.leaf := p.leafRate*p.count+2
def Encoding.degree := p.degreeRate*p.count+4
def Encoding.gamma := k*p.count+4
def Encoding.width := p.leaf*2^(k*p.count)
def Encoding.padding := (p.padRate*p.count+4)*2^p.logPath-1

theorem Encoding.path : p.logPath = lengthBits k (levels k g) := by
  simp only [logPath,lengthBits,count,levels,p.levelLog_ok]

theorem Encoding.base : p.leaf = leafBits k g (levels k g) := by
  simp only [leaf,leafBits,p.leaf_ok,p.repetition_ok,count,levels,p.levelLog_ok]
  ring

theorem Encoding.arity : p.degree = degreeBits k g := by
  simp only [degree,degreeBits,insideBits,leafBits,p.degree_ok,p.repetition_ok,count,
    levels,p.levelLog_ok]
  ring

theorem Encoding.size : p.width = familyWidth k g := by
  rw [width,p.base,familyWidth,portBits,← pow_mul]
  simp only [count,p.levelLog_ok,levels]

theorem Encoding.bound (k2 : 2≤k) : p.gamma = gainBits k g := by
  unfold gamma gainBits lengthBits
  have h : p.count = levels k g := by rw [count,p.levelLog_ok,levels]
  rw [h]
  have := level_bound k2 g
  omega

theorem Encoding.room (k2 : 2≤k) :
    1 + p.degree*2^p.logPath + p.padding = p.width := by
  have h : 2^(k*p.count) = 4*2^p.logPath := by
    rw [p.path,count,p.levelLog_ok,← levels, pow_mul]
    exact length_card (level_bound k2 g)
  have hp : 1 ≤ (p.padRate*p.count+4)*2^p.logPath := by
    have := Nat.two_pow_pos p.logPath
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [padding,width,h,degree,leaf,p.pad_ok,p.degree_ok,p.leaf_ok]
  rw [p.pad_ok] at hp
  rw [Nat.add_comm 1, Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hp]
  ring

theorem Encoding.verified (k2 : 2≤k) (gap : Mesh.Gap k g) :
    Family p.width p.degree ((2:ℝ)^p.gamma) := by
  rw [p.size,p.arity,p.bound k2]
  exact (fixed_degree k2 gap).2

end AtgCheck.Poincare
