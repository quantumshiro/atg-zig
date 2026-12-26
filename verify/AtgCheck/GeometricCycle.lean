import AtgCheck.Mesh
import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Strategy
import OAI.NumberTheory.HeckeWeil.Flats.Press.Result
import OAI.NumberTheory.HeckeWeil.Flats.Stamp
import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Result

/-! Connect our quantitative mesh to the original OpenAI compression
technique. The cycle length and port count are explicit. The packing
scale of a move still uses the upstream series theorem. -/
noncomputable section
namespace AtgCheck.Cycle
open OAI.NumberTheory.HeckeWeil.Flats Press Geo
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Filter
open scoped Classical
local instance : Laws := Laws.hwAssembled
variable {k g i : ℕ}

def rounds : ℕ := 1000000*14
def exponent (i : ℕ) := (10 * 4^i)*2
def bits (i : ℕ) := 2*exponent i
def words (k g i : ℕ) := bits i * Mesh.weight k g (bits i)

lemma high : 10000 ≤ rise^rounds := by
  have h : 2 ≤ rise^(1000000:ℕ) := by
    rw [show rise = 1+1/1000000 by unfold rise; norm_num]
    refine le_trans ?_ (one_add_mul_le_pow (a:=(1:ℝ)/1000000) (by norm_num) 1000000)
    norm_num
  rw [rounds,pow_mul]
  exact le_trans (by norm_num : (10000:ℝ) ≤ 2^14) (pow_le_pow_left₀ (by norm_num) h 14)

lemma ports (k2 : 2 ≤ k) (gap : Mesh.Gap k g) (j : ℕ) :
    ∃ a : Refresh.Batch, a.M = 2^(bits j*words k g j) ∧ Refresh.Room a (dirs a j) := by
  let r := exponent j
  let b := bits j
  let n := words k g j
  have rp : 0 < r := by unfold r exponent; positivity
  have bp : 0 < b := by unfold b bits exponent; positivity
  have kp : 0 < k := by omega
  have np : 0 < n := by unfold n words Mesh.weight; change 0 < b*(k^_*2^_); positivity
  have large : r ≤ b*n := (by change r ≤ 2*r; omega : r ≤ b).trans (Nat.le_mul_of_pos_right _ np)
  let d := Fintype.card (Euc.Box.Ports n b (Mesh.weight k g b))
  obtain ⟨sizeBound,⟨graph⟩⟩ := Mesh.construct (n:=n) (b:=b) k2 gap rp rfl rfl
  let a : Refresh.Batch := ⟨2^(b*n),d,Nat.le_self_pow (by omega) _,graph⟩
  have big : Geo.size a j ^ 2 ≤ a.M := by
    refine (Nat.pow_le_pow_left (size_le a j) 2).trans ?_
    rw [← pow_mul]
    change (max 2 d)^r ≤ 2^(b*n)
    rcases max_choice 2 d with h|h
    · rw [h]; exact Nat.pow_le_pow_right (by decide) large
    rw [h]
    exact sizeBound
  refine ⟨a,rfl,?_⟩
  unfold Refresh.Room Refresh.g
  norm_cast
  refine le_trans ?_ big
  simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Geo.size]
  rw [show 16 = (4:ℕ)^2 by decide,← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem strategy (k2 : 2 ≤ k) (gap : Mesh.Gap k g) (cost : Market → ℕ) :
    ∃ s : Strategy cost, s.last = rounds := by
  obtain ⟨a,_,room⟩ := ports k2 gap rounds
  have grow (j) : Nonempty (Series cost 0 (dirs a j) (dirs a (j+1))) := by
    have := nonempty_dir a j
    exact Shrink.exists_series (dirs a j) cost
  let shrink j := Classical.choice (grow j)
  obtain ⟨refresh⟩ : Nonempty (Series cost 1 (dirs a rounds) (dirs a 0)) :=
    Refresh.exists_series a _ room cost
  obtain ⟨pack,h⟩ := (eventually_all.mpr (Geo.step shrink refresh high)).exists
  choose move sound using h
  exact ⟨⟨pack,rounds,fun j => dirs a j,starts a,fun j => Geo.weight shrink refresh j,
    move,sound⟩,rfl⟩

/-- The upstream run theorem specializes to the cycle just constructed.
The only geometric input is the stated gap for the next dimension. -/
theorem compressed (kp : 1 ≤ k) (gap : Mesh.Gap (k+1) g) :
    Scale.Large k Press.Compressed := by
  let explicit : Technique := {
    exists_strategy := fun _ _ cost => ⟨(strategy (by omega) gap cost).choose⟩ }
  exact @Tune.compressed explicit _ k (Mesh.missing_iff.mpr ⟨g,gap⟩)

theorem feedback (kp : 1 ≤ k) (gap : Mesh.Gap (k+1) g) :
    Scale.Large k Scale.Feedback :=
  ((compressed kp gap).and (Scale.DeployAPI.large k)).mono
    fun _ _ h => Press.feedback h.1 h.2

end AtgCheck.Cycle
