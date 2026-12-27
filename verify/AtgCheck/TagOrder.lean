import AtgCheck.Tag
import AtgCheck.ColumnStable

/-! Exact stable sorting by one guessed permutation in §11.
The comparison key includes the original row position. Local source
addresses resolve all remaining ties including repeated sentinels. -/
noncomputable section
namespace AtgCheck.Tag
open Column Finset
open scoped Classical
variable {I R W J : Type} {n g w : ℕ}

theorem fields [Nonempty J] (a : I → I) (x y : I → J → W) :
    Valid a x y ↔ ∀ j, Valid a (fun i => x i j) (fun i => y i j) := by
  constructor
  · exact fun h j => ⟨h.1,fun i => congrFun (h.2 i) j⟩
  intro h
  exact ⟨(h (Classical.arbitrary _)).1,fun i => funext fun j => (h j).2 i⟩

def widen [Zero W] (r : Fin g → W) (j : Fin w) : W :=
  if h : j.val < g then r ⟨j.val,h⟩ else 0

theorem widened [Zero W] (le : g ≤ w) (a : I → I) (x y : I → Fin g → W) :
    Valid a (widen (w:=w) ∘ x) (widen ∘ y) ↔ Valid a x y := by
  constructor
  · intro h
    refine ⟨h.1,fun i => funext fun j => ?_⟩
    simpa [widen,j.isLt] using congrFun (h.2 i) (Fin.castLE le j)
  exact fun h => ⟨h.1,fun i => congrArg widen (h.2 i)⟩

variable [LinearOrder R]
abbrev Guess (R : Type) (n : ℕ) := (Fin n → Fin n) × (Fin n → R)
def Ordered (x : Fin n → R) (p : Guess R n) : Prop :=
  Valid p.1 x p.2 ∧ Monotone p.2 ∧
    ∀ i j, i < j → p.2 i = p.2 j → p.1 i < p.1 j

def ordered (x : Fin n → R) : Guess R n := (Tuple.sort x,x ∘ Tuple.sort x)

theorem ordered_iff (x : Fin n → R) (p : Guess R n) :
    Ordered x p ↔ p = ordered x := by
  rcases p with ⟨a,y⟩
  constructor
  · rintro ⟨h,m,t⟩
    change Valid a x y at h
    have e := h.eq
    subst y
    have eq : Equiv.ofBijective a h.1 = Tuple.sort x := Tuple.eq_sort_iff.mpr ⟨m,t⟩
    rw [ordered,← eq]
    rfl
  · intro h
    rw [h]
    exact ⟨⟨(Tuple.sort x).bijective,fun i => rfl⟩,
      (Tuple.eq_sort_iff (σ:=Tuple.sort x)).mp rfl⟩

theorem ordered_sum [Fintype R] (x : Fin n → R) (f : Guess R n → ℤ) :
    ∑ p, (if Ordered x p then f p else 0) = f (ordered x) := by
  simp only [ordered_iff]
  exact sum_ite_eq' _ _ _ |>.trans (if_pos (mem_univ _))

theorem ordered_sorts (x : Fin n → R) : Sorts x (ordered x).2 :=
  ⟨⟨Tuple.sort x,fun _ => rfl⟩,Tuple.monotone_sort x⟩

def device (R : Type) [LinearOrder R] (g : ℕ) : Device R g :=
  fun x => (ordered x).2

theorem lifting (hg : 4 ≤ g) (le : 2^g ≤ n) :
    ∃ w, Plan g (Nat.clog 2 n) w ∧
    (∀ c : ℕ, n ≤ (2^g)^c → w.layers ≤ 4*c^8 ∧ w.calls*2^g ≤ 8*n*c^8) ∧
    ∀ x : Fin n → R, ∃ y, Circuit (device (Key R n) g) w
      (pad (r:=2^Nat.clog 2 n) x) y ∧
      ∀ i : Fin n, y (Fin.castLE (Nat.le_pow_clog (by decide : 1<2) n) i) =
        ↑(toLex (x (Tuple.sort x i),Tuple.sort x i)) := by
  obtain ⟨w,p,_,cost,exec⟩ := Column.lifting hg le
  exact ⟨w,p,cost,exec R (device _ _) ordered_sorts⟩

end AtgCheck.Tag
