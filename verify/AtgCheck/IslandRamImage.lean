import AtgCheck.IslandRamRegion

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Construct the immutable image. Only the leading open words vary
with the assignment. Repeated dictionary tables may be shared in the
executable representation. -/

namespace Region
variable {I : Type} [Fintype I] {g : I → Graph} {k b : ℕ}

abbrev Ports (g : I → Graph) (k : ℕ) := ∀ i, (g i).X → Fin k ⊕ Bool

def Agrees (p : Ports g k) (x : Fin k → Bool) :=
  ∀ i j, Sum.elim x id (p i j) = (g i).input j

variable (hb : 0<b) (p : Ports g k)
def ext (g : I → Graph) (hb : 0 < b) : Fin k ⊕ Bool → Source b
  | .inr v => .fixed v
  | .inl i =>
    let u := ((Contiguous.plan hb k).place i).1
    .pin (input g k b u.1) u.2

def build (i : I) : Wiring b (g i) where
  slot := scratch g k b i
  n := Contiguous.count b (g i).bits
  wiring := Contiguous.plan hb (g i).bits
  masks := mask g k b i
  one := one g k b
  pin j := ext g hb (p i j)
  order := (Fintype.equivFin _).symm
  table j := start g k b ⟨i,j⟩
  plus j := plus g k b ⟨i,j⟩

def data (x : Fin k → Bool) : Cell g k b → ℕ
  | .inl i => (Word.code ((Contiguous.plan hb k).fill x i)).val
  | .inr (.inl ()) => 1
  | .inr (.inr (.inl ⟨i,j⟩)) =>
    if h : j.val < Contiguous.count b (g i).bits then
      (Contiguous.plan hb (g i).bits).bad ⟨j,h⟩ else 0
  | .inr (.inr (.inr (a,j))) =>
    if j.val=0 then ((build hb p a.1).calls.atPos a.2).offset
    else if h : j.val-1 < rows g a then
      Advice.project (g a.1).keys ((g a.1).ports.nodes a.2) ⟨j.val-1,h⟩
    else 0

def memory (x : Fin k → Bool) : Mem :=
  Function.extend (fun c => (locate g k b c).val) (data hb p x) (fun _ => 0)

lemma eq (x : Fin k → Bool) (c : Cell g k b) :
    memory hb p x (locate g k b c).val = data hb p x c := by
  have h : Function.Injective (fun c => (locate g k b c).val) :=
    Fin.val_injective.comp (locate g k b).injective
  exact h.extend_apply _ _ c

lemma stable (x y : Fin k → Bool) (i : ℕ) (a : Contiguous.count b k ≤ i) :
    memory hb p x i = memory hb p y i := by
  by_cases h : i < size g k b
  · obtain ⟨c,e⟩ := (locate g k b).surjective ⟨i,h⟩
    have l : (locate g k b c).val = i := congrArg Fin.val e
    rw [←l,eq,eq]
    rcases c with j | (_ | (_|_))
    · have u : input g k b j = i := l
      rw [first] at u
      omega
    all_goals rfl
  have t : ¬ ∃ a, (locate g k b a).val = i :=
    fun w => h (w.choose_spec ▸ (locate g k b w.choose).isLt)
  simp [memory,Function.extend,t]

lemma mask_eq (x : Fin k → Bool) (i : I) (j : Fin (Contiguous.count b (g i).bits)) :
    memory hb p x (mask g k b i j) = (Contiguous.plan hb (g i).bits).bad j := by
  rw [mask,eq,data]
  simp

lemma one_eq (x : Fin k → Bool) : memory hb p x (one g k b) = 1 := by
  rw [one,eq]
  rfl

lemma plus_eq (x : Fin k → Bool) (a : Point g) :
    memory hb p x (plus g k b a) = ((build hb p a.1).calls.atPos a.2).offset := by
  rw [plus,index,eq,data,if_pos rfl]

lemma table_eq (x : Fin k → Bool) (a : Point g) (i : Fin (rows g a)) :
    memory hb p x (start g k b a+i.val) =
      Advice.project (g a.1).keys ((g a.1).ports.nodes a.2) i := by
  rw [address,index,eq,data,if_neg (show (access g a i).val ≠ 0 from Nat.succ_ne_zero _)]
  have lt : (access g a i).val-1 < rows g a := i.isLt
  rw [dif_pos lt]
  rfl

lemma pins (x : Fin k → Bool) (u : Fin k ⊕ Bool) :
    Source.input (size g k b) (memory hb p x) (ext g hb u) ∧
    (ext g hb u).signal (memory hb p x) = Sum.elim x id u := by
  cases u with
  | inr c => exact ⟨trivial,rfl⟩
  | inl i =>
    let r := Contiguous.plan hb k
    let z := (r.place i).1
    have h : memory hb p x (input g k b z.1) = (Word.code (r.fill x z.1)).val := by
      rw [input,eq]
      rfl
    exact ⟨⟨(locate g k b (.inl z.1)).isLt,h.trans_lt (Fin.isLt _)⟩,
      (Source.exposed (i:=z.2) h).trans (r.component x i)⟩

end Region
end AtgCheck.IslandRam
