import AtgCheck.TaskGamma

/-! Closure of prefix codes under products, tags, dependent lengths
and finite sequences. This avoids a uniform width per integer. -/
namespace AtgCheck.Tasks

structure Code (α : Type) where
  put : α → Bits
  unique : Prefix put

namespace Code
variable {α β : Type}

def bit : Code Bool := ⟨fun b => [b],by
  intro x y v w h
  simpa only [List.cons_append,List.nil_append,List.cons.injEq] using h⟩

def number : Code ℕ := ⟨gamma,gamma_prefix⟩

def prod (f : Code α) (g : Code β) : Code (α × β) where
  put p := f.put p.1 ++ g.put p.2
  unique := by
    rintro ⟨x,y⟩ ⟨a,b⟩ v w h
    simp only [List.append_assoc] at h
    obtain ⟨rfl,t⟩ := f.unique h
    obtain ⟨rfl,e⟩ := g.unique t
    exact ⟨rfl,e⟩

def dep {T : α → Type} (f : Code α) (g : ∀ i, Code (T i)) : Code (Sigma T) where
  put p := f.put p.1 ++ (g p.1).put p.2
  unique := by
    rintro ⟨x,y⟩ ⟨a,b⟩ v w h
    simp only [List.append_assoc] at h
    obtain ⟨rfl,t⟩ := f.unique h
    obtain ⟨rfl,e⟩ := (g x).unique t
    exact ⟨rfl,e⟩

def alt (f : Code α) (g : Code β) : Code (α ⊕ β) where
  put := Sum.elim (fun x => false::f.put x) (fun y => true::g.put y)
  unique := by
    intro x y v w h
    cases x <;> cases y <;> simp at h
    · obtain ⟨rfl,e⟩ := f.unique h
      exact ⟨rfl,e⟩
    · obtain ⟨rfl,e⟩ := g.unique h
      exact ⟨rfl,e⟩

lemma of_length (f : Code α) {x y : List α} {v w : Bits} (e : x.length = y.length)
    (h : x.flatMap f.put ++ v = y.flatMap f.put ++ w) : x=y ∧ v=w := by
  induction x generalizing y with
  | nil =>
    cases y
    · exact ⟨rfl,h⟩
    · simp at e
  | cons a x ih =>
    cases y with
    | nil => simp at e
    | cons b y =>
      simp only [List.flatMap_cons,List.append_assoc] at h
      obtain ⟨rfl,t⟩ := f.unique h
      obtain ⟨rfl,u⟩ := ih (by simpa using e) t
      exact ⟨rfl,u⟩

abbrev Vec (α : Type) (n : ℕ) := { l : List α // l.length = n }

def fixed (f : Code α) (n : ℕ) : Code (Vec α n) where
  put l := l.val.flatMap f.put
  unique := by
    intro x y v w h
    obtain ⟨e,t⟩ := f.of_length (x.property.trans y.property.symm) h
    exact ⟨Subtype.ext e,t⟩

def seq (f : Code α) : Code (List α) where
  put l := gamma l.length ++ l.flatMap f.put
  unique := by
    intro x y v w h
    simp only [List.append_assoc] at h
    obtain ⟨e,h⟩ := gamma_prefix h
    exact f.of_length e h

end Code
end AtgCheck.Tasks
