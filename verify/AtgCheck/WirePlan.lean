import AtgCheck.WireTemplates
import OAI.NumberTheory.Transcendence.TensorRate.Restriction

/-! Soundness of disjoint path certificates. Reversals and permutation
preserve the supply tensor. Path concatenation is an exact restriction.
Consequently the selected menu dominates at every ordinary point. -/
noncomputable section
namespace AtgCheck.Transport
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
variable {S K : Type} [LinearOrder S] [Field K]
abbrev Wire (S : Type) := S × S
abbrev Bundle (S : Type) := List (Wire S)

def normal (e : Wire S) : Wire S := if e.1 ≤ e.2 then e else e.swap

def reaches (a b : S) : Bundle S → Bool
  | [] => decide (a=b)
  | e :: rest => decide (a=e.1) && reaches e.2 b rest

def routes : Bundle S → List (Bundle S) → Bool
  | [], [] => true
  | e::es, p::ps => reaches e.1 e.2 p && routes es ps
  | _,_ => false

def valid (d : Bundle S) (w ps : List (Bundle S)) (spare : Bundle S) : Prop :=
  w ≠ [] ∧ routes (List.replicate w.length d).flatten ps = true ∧
    ((ps.flatten ++ spare).map normal).Perm (w.flatten.map normal)

def wire (K : Type) [Field K] (e : Wire S) :=
  (Raw.edge K e.1 e.2 (Fin 2)).obj

def pack (K : Type) [Field K] (d : Bundle S) := (d.map (wire K)).prod

omit [LinearOrder S] in
lemma pack_ne (d : Bundle S) : pack K d ≠ 0 := by
  induction d with
  | nil => simp [pack]
  | cons e l ih =>
    exact (show pack K (e::l) = wire K e * pack K l by simp [pack]) ▸
      mul_ne_zero (Raw.edge_ne _ _ _ _) ih

lemma normalize (d : Bundle S) : pack K (d.map normal) = pack K d := by
  have eq : wire K ∘ (normal : Wire S → _) = wire K := by
    funext e
    simp only [Function.comp_apply,normal]
    split
    · rfl
    exact Raw.edge_symm K _ _
  rw [pack,List.map_map,eq]
  rfl

lemma path (K : Type) [Field K] (a b : S) (l : Bundle S) (h : reaches a b l = true) :
    (pack K l).Res (wire K (a,b)) := by
  induction l generalizing a with
  | nil =>
    simp [reaches] at h
    subst b
    rw [show pack K ([] : Bundle S) = 1 by simp [pack]]
    exact Obj.Res.pure (r := Raw.edge K a a (Fin 2)) one_ne_zero
      (Layout.At.pure (s := a) (fun _ _ e =>
        congrArg (Tensor.wire _ K) (Prod.ext (e.1 rfl) (e.2 rfl))))
  | cons e l ih =>
    simp only [reaches,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [h.1,show pack K (e::l) = wire K e * pack K l by simp [pack]]
    exact ((Obj.Res.refl _).mul (ih e.2 h.2)).trans
      (wiring.join e.1 e.2 b (Fin 2))

lemma all_paths (K : Type) [Field K] (d : Bundle S) (ps : List (Bundle S))
    (h : routes d ps = true) : (pack K ps.flatten).Res (pack K d) := by
  induction d generalizing ps with
  | nil =>
    cases ps with
    | nil => exact Obj.Res.refl _
    | cons => simp [routes] at h
  | cons e d ih =>
    cases ps with
    | nil => simp [routes] at h
    | cons p ps =>
      simp only [routes,Bool.and_eq_true] at h
      simpa only [pack,List.flatten_cons,List.map_append,List.prod_append,List.map_cons,
        List.prod_cons] using (path K _ _ p h.1).mul (ih ps h.2)

omit [LinearOrder S] in
lemma flatten (w : List (Bundle S)) : pack K w.flatten = (w.map (pack K)).prod := by
  simp [pack,List.map_flatten,List.prod_flatten,Function.comp_def]
  rfl

theorem restrict (K : Type) [Field K] {d : Bundle S} {w ps : List (Bundle S)}
    {spare : Bundle S} (p : valid d w ps spare) :
    (pack K w.flatten).Res (pack K d ^ w.length) := by
  have eq : pack K (ps.flatten ++ spare) = pack K w.flatten := by
    rw [← normalize (ps.flatten ++ spare),← normalize w.flatten]
    exact (p.2.2.map (wire K)).prod_eq
  have r := (all_paths K _ _ p.2.1).mul (Obj.Res.one (pack_ne (K := K) spare))
  rw [flatten (List.replicate _ _),List.map_replicate,List.prod_replicate,mul_one] at r
  rw [← eq]
  simpa only [pack,List.map_append,List.prod_append] using r

omit [LinearOrder S] in
private lemma strict (φ : Point K S) (d : Bundle S) (w : List (Bundle S))
    (h : ∀ y ∈ w, φ (pack K y) < φ (pack K d)) :
    φ (pack K w.flatten) ≤ φ (pack K d)^w.length ∧
      (w ≠ [] → φ (pack K w.flatten) < φ (pack K d)^w.length) := by
  induction w with
  | nil => simp [pack,φ.property.one]
  | cons y ys ih =>
    have next := (ih (fun z hz => h z (List.mem_cons_of_mem y hz))).1
    have lt := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos next (h y (by simp))
      (φ.nonneg _) (pow_pos (φ.pos (pack_ne d)) _)
    have e : φ (pack K (y::ys).flatten) < φ (pack K d)^(y::ys).length := by
      rw [List.length_cons,pow_succ,show pack K (y::ys).flatten =
        pack K y * pack K ys.flatten by simp [pack],φ.mul,mul_comm]
      exact lt
    exact ⟨e.le,fun _ => e⟩

theorem spectral {d : Bundle S} {w ps : List (Bundle S)} {spare : Bundle S}
    (p : valid d w ps spare) (φ : Point K S) :
    ∃ y ∈ w, φ (pack K d) ≤ φ (pack K y) := by
  by_contra! small
  have le := φ.res (restrict K p)
  rw [φ.pow] at le
  exact ((strict φ d w small).2 p.1).not_ge le

end AtgCheck.Transport
