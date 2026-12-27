import AtgCheck.PlatformScan

/-! Encode every old pair injectively and test one exponent with
linear space and linearly many three-pin projections. The accepted
words are exactly the image of the requested fiber. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Link
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

namespace Scan
variable (c : Scan)

def terminal : Option c.Row → Fin 3 → c.Bit
  | none => fun _ => c.flag
  | some z => c.probe z

theorem live : Projection.Separates (fun w => ∃ i, w = c.word (some i))
    (fun z w => w ∘ c.terminal z) := by
  intro w bad
  by_contra! no
  obtain ⟨i,hi⟩ := c.complete w (fun r => by
    obtain ⟨_,⟨x,rfl⟩,e⟩ := no (some r)
    exact ⟨some x,e⟩)
  obtain ⟨_,⟨x,rfl⟩,e⟩ := no none
  cases i with
  | some i => exact bad ⟨i,hi.symm⟩
  | none =>
    have h : c.word (some x) c.flag = c.word none c.flag :=
      (congrFun e 0).trans (congrFun hi c.flag).symm
    simp [c.idle] at h

end Scan

structure Report {P : Type} (ok : P → Prop) (m : ℕ) where
  scan : Scan
  width : Fintype.card scan.Bit = 2*m+1
  count : Fintype.card scan.Row = m+1
  send : P ↪ (scan.Bit → Bool)
  image : ∀ w, (∃ i, ok i ∧ w = send i) ↔ ∃ x, w = scan.word (some x)

namespace Report
variable {P : Type} {ok : P → Prop} {m : ℕ}

theorem compile [Fintype P] (ok : P → Prop) (small : Fintype.card P < 2^m) :
    Nonempty (Report ok m) := by
  obtain ⟨c,h,hw,hr⟩ := Scan.build m (Fintype.card {p // ok p})
    (lt_of_le_of_lt (Fintype.card_subtype_le _) small)
  let e := Fintype.equivOfCardEq h.symm
  let f : P ↪ (c.Bit → Bool) := (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun,Fintype.card_bool,hw]
    exact small.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))).some
  let g : {p // ok p} → (c.Bit → Bool) := fun p => c.word (some (e p))
  obtain ⟨π,agree⟩ := Equiv.Perm.exists_extending_pair (fun i : {p // ok p} => f i.val) g
    (fun _ _ eq => Subtype.ext (f.injective eq))
    (fun _ _ eq => e.injective (Option.some.inj (c.word.injective eq)))
  refine ⟨⟨c,hw,hr,f.trans π.toEmbedding,fun w => ?_⟩⟩
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨e ⟨i,hi⟩,agree ⟨i,hi⟩⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨p,rfl⟩ := e.surjective i
    exact ⟨p,p.property,(agree p).symm⟩

theorem separates (d : Report ok m) :
    Projection.Separates (fun w => ∃ i, ok i ∧ w = d.send i)
      (fun r w => w ∘ d.scan.terminal r) := by
  simp_rw [d.image]
  exact d.scan.live

end Report
end AtgCheck.Feedback.Bridge.Link
