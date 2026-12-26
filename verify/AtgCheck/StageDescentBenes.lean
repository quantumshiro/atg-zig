import AtgCheck.StageDescentMatching

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! A fixed list of 2n−1 address bits suffices for every permutation.
The switch settings may vary, while the wiring is descriptor-independent. -/

namespace Binary
open Equiv
abbrev Address (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def One (i : Fin n) (p : Perm (Address n)) :=
  ∀ x j, j ≠ i → p x j = x j

def Routes : List (Fin n) → Perm (Address n) → Prop
  | [], p => ∀ x, p x = x
  | i :: l, p => ∃ a b, One i a ∧ Routes l b ∧ ∀ x, p x = b (a x)

lemma single {i : Fin n} {p : Perm (Address n)} (h : One i p) :
    Routes [i] p := ⟨p,Equiv.refl _,h,fun _ => rfl,fun _ => rfl⟩

lemma routes_append {l r : List (Fin n)} {p q : Perm (Address n)}
    (a : Routes l p) (b : Routes r q) : Routes (l ++ r) (p.trans q) := by
  induction l generalizing p with
  | nil =>
    have e : p = Equiv.refl _ := Equiv.ext a
    simpa only [e,List.nil_append,refl_trans] using b
  | cons i l ih =>
    obtain ⟨f,g,hf,hg,he⟩ := a
    exact ⟨f,g.trans q,hf,ih hg,fun x => congrArg q (he x)⟩

def pack (n : ℕ) : Bool × Address n ≃ Address (n+1) :=
  Fin.consEquiv (fun _ => Bool)

def embed (p : Perm (Bool × Address n)) : Perm (Address (n+1)) :=
  (pack n).symm.trans (p.trans (pack n))

lemma apply_embed (p : Perm (Bool × Address n)) (x : Bool × Address n) :
    embed p (pack n x) = pack n (p x) := by simp [embed]

lemma first (f : Address n → Bool) : One 0 (embed (stage f)) := by
  intro x j hj
  obtain ⟨x,rfl⟩ := (pack n).surjective x
  rw [apply_embed]
  cases j using Fin.cases with
  | zero => contradiction
  | succ j => simp only [pack,Fin.consEquiv_apply,Fin.cons_succ]; rfl

lemma other_bit {i : Fin n} {q : Bool → Perm (Address n)} (h : ∀ b, One i (q b)) :
    One i.succ (embed (parallel q)) := by
  intro x j hj
  obtain ⟨x,rfl⟩ := (pack n).surjective x
  rw [apply_embed,parallel_apply]
  cases j using Fin.cases with
  | zero => simp [pack]
  | succ j =>
    simp only [pack, Fin.consEquiv_apply, Fin.cons_succ]
    exact h x.1 x.2 j (fun e => hj (congrArg Fin.succ e))

lemma together {l : List (Fin n)} {q : Bool → Perm (Address n)} (h : ∀ b, Routes l (q b)) :
    Routes (l.map Fin.succ) (embed (parallel q)) := by
  induction l generalizing q with
  | nil =>
    intro x
    obtain ⟨x,rfl⟩ := (pack n).surjective x
    rw [apply_embed,parallel_apply,show q x.1 x.2 = x.2 from h x.1 x.2]
  | cons i l ih =>
    simp only [Routes] at h
    choose a b ha hb he using h
    refine ⟨embed (parallel a),embed (parallel b),other_bit ha,ih hb,fun x => ?_⟩
    obtain ⟨x,rfl⟩ := (pack n).surjective x
    simp only [apply_embed, parallel_apply, he]

def bits : (n : ℕ) → List (Fin n)
  | 0 => []
  | 1 => [0]
  | n+2 => 0 :: ((bits (n+1)).map Fin.succ ++ [0])

theorem depth (n : ℕ) : (bits n).length = 2*n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [bits, List.length_cons, List.length_append, List.length_map, ih]
      simp only [List.length_singleton]
      omega

theorem rearrangeable (p : Perm (Address n)) : Routes (bits n) p := by
  induction n with
  | zero =>
    intro x
    exact funext fun j => Fin.elim0 j
  | succ n ih =>
    cases n with
    | zero =>
      apply single
      intro x j hj
      exact (hj (by omega)).elim
    | succ n =>
      let e := pack (n+1)
      obtain ⟨f,g,q,hq⟩ := factor (e.trans (p.trans e.symm))
      refine ⟨embed (stage f), (embed (parallel q)).trans (embed (stage g)),
        first _,routes_append (together (fun b => ih (q b))) (single (first _)),fun x => ?_⟩
      obtain ⟨x,rfl⟩ := (pack (n+1)).surjective x
      rw [trans_apply,apply_embed,apply_embed,apply_embed,← hq]
      exact (e.apply_symm_apply (p (e x))).symm

end Binary
end AtgCheck.StageDescent
