import AtgCheck.StageDescentBenes

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! Reading a one-bit permutation as a bank of identical SIMD switches.
Each switch setting is shared by both endpoints. -/

namespace Binary
open Equiv
variable {n : ℕ}

def toggle (i : Fin n) (x : Address n) : Address n :=
  fun j => x j ^^ decide (j=i)

lemma toggle_twice (i : Fin n) (x : Address n) : toggle i (toggle i x) = x := by
  funext j
  simp [toggle]

lemma toggle_ne (i : Fin n) (x : Address n) : toggle i x ≠ x := by
  intro h
  have g := congrFun h i
  simp [toggle] at g

variable {p : Perm (Address n)} {i : Fin n}

lemma One.partner (h : One i p) (x : Address n) (e : p x ≠ x) : p x = toggle i x := by
  have z : x i ≠ p x i := by
    intro a
    apply e
    funext j
    by_cases he : j = i
    · rw [he,a]
    exact h x j he
  funext j
  by_cases he : j = i
  · rw [he]
    simpa only [toggle,decide_true,Bool.xor_true] using (Bool.not_eq.mpr z).symm
  simp [toggle,he,h x j he]

def cross (p : Perm (Address n)) (x : Address n) := decide (p x ≠ x)

theorem One.switch (h : One i p) (x : Address n) :
    p x = if cross p x then toggle i x else x := by
  by_cases he : p x = x
  · simp [cross,he]
  simp only [cross,decide_eq_true he,if_true]
  exact h.partner x he

lemma One.fixed (h : One i p) (x : Address n) (he : p x = x) :
    p (toggle i x) = toggle i x := by
  by_contra e
  have k := h.partner _ e
  rw [toggle_twice] at k
  exact toggle_ne i x (p.injective (k.trans he.symm))

theorem One.shared (h : One i p) (x : Address n) :
    cross p (toggle i x) = cross p x := by
  have g : p (toggle i x) = toggle i x ↔ p x = x :=
    ⟨fun e => by simpa only [toggle_twice] using h.fixed (toggle i x) e,h.fixed x⟩
  simp only [cross, ne_eq,g]

/-- Arbitrary lanes of data are routed without any per-bit choice. -/
theorem One.copy {D : Type} (h : One i p) (data : Address n → D) (x : Address n) :
    data (p x) = if cross p x then data (toggle i x) else data x := by
  rw [h.switch x]
  split <;> rfl

variable {a b : ℕ}

def lane (x : Address (a+b)) : Address a := fun i => x (Fin.castAdd b i)
def base (x : Address (a+b)) : Address b := fun i => x (Fin.natAdd a i)

theorem replica (x : Address (a+b)) (j : Fin a) :
    lane (toggle (Fin.castAdd b j) x) = toggle j (lane x) ∧
    base (toggle (Fin.castAdd b j) x) = base x := by
  constructor
  · funext i
    simp [lane,toggle]
  funext i
  have h : Fin.natAdd a i ≠ Fin.castAdd b j := by
    intro e
    have : a + i.val = j.val := congrArg Fin.val e
    omega
  simp [base,toggle,h]

theorem vertex (x : Address (a+b)) (j : Fin b) :
    lane (toggle (Fin.natAdd a j) x) = lane x ∧
    base (toggle (Fin.natAdd a j) x) = toggle j (base x) := by
  constructor
  · funext i
    have h : Fin.castAdd b i ≠ Fin.natAdd a j := by
      intro e
      have : i.val = a + j.val := congrArg Fin.val e
      omega
    simp [lane,toggle,h]
  funext i
  simp [base,toggle]

end Binary
end AtgCheck.StageDescent
