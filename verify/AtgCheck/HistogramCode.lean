import AtgCheck.Histogram

/-! Ordinary selectors have a fixed header. High and low each get
one reserved header followed by a class-dependent fixed-width suffix.
The data after the selector need not be a prefix code. -/
namespace AtgCheck.Histogram
variable {K : Type}

structure Code (K : Type) where
  width : ℕ
  tag : K → List Bool
  extra : K → List Bool
  width_ok : ∀ i, (tag i).length = width
  positive : 0 < width
  size : ∀ i j, tag i = tag j → (extra i).length = (extra j).length
  identifies : ∀ i j, tag i = tag j → extra i = extra j → i=j

namespace Code
variable (c : Code K)

def word (k : K) := c.tag k ++ c.extra k
def pack (xs : List K) := xs.flatMap c.word

lemma header (i : K) (rest : List Bool) :
    (c.word i ++ rest).take c.width = c.tag i := by
  rw [word,List.append_assoc, ← c.width_ok i,List.take_left]

lemma step {i j : K} {p q : List Bool}
    (h : c.word i ++ p = c.word j ++ q) : i = j ∧ p=q := by
  have t : c.tag i = c.tag j := by
    rw [← c.header i p, h, c.header]
  rw [word,word,List.append_assoc,List.append_assoc,t] at h
  have e := List.append_cancel_left h
  have z : c.extra i = c.extra j := by
    rw [← List.take_left (l₁:=c.extra i) (l₂:=p), e,c.size i j t,List.take_left]
  rw [z] at e
  exact ⟨c.identifies i j t z,List.append_cancel_left e⟩

lemma nonempty (i : K) (p : List Bool) : c.word i ++ p ≠ [] := by
  intro h
  have q := congrArg List.length h
  simp only [word,List.length_append,c.width_ok,List.length_nil] at q
  have := c.positive
  omega

theorem injective : Function.Injective c.pack := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons i tail => exact ((c.nonempty i (c.pack tail)) h.symm).elim
  | cons i tail ih =>
    intro ys h
    cases ys with
    | nil => exact ((c.nonempty i (c.pack tail)) h).elim
    | cons j js =>
      obtain ⟨e,t⟩ := c.step (i:=i) (j:=j) (p:=c.pack tail) (q:=c.pack js) h
      exact congr (congrArg List.cons e) (ih t)

theorem take_pack (xs : List K) (rest : List Bool) :
    (c.pack xs ++ rest).take (c.pack xs).length = c.pack xs := List.take_left

theorem forces {xs ys : List K} {p q : List Bool}
    (h : c.pack xs ++ p = c.pack ys ++ q) (len : (c.pack xs).length = (c.pack ys).length) :
    xs=ys ∧ p=q := by
  have e : c.pack xs = c.pack ys := by
    rw [← c.take_pack xs p,h,len,c.take_pack]
  rw [e] at h
  exact ⟨c.injective e,List.append_cancel_left h⟩

end Code
end AtgCheck.Histogram
