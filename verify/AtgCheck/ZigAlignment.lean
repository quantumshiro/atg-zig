import AtgCheck.ZigTyping

/-! Source alignment. Besides the parser's syntax and explicit
declarations, check distinct lexical names, writable locals, loop
context and error propagation. Mutation of a slice *element* is
independent of rebinding the slice itself. -/
namespace AtgCheck.Zig
variable {Γ : Ctx} {t r : Ty} {w : Width}

def reserved : List String :=
  ["std","math","contains","checkSet","binomial","gcd","true","false","null","error"]

def fresh (Γ : Ctx) (n : String) : Bool :=
  !((Γ.map Prod.fst).contains n) && !reserved.contains n

def separate : Ctx → Bool
  | [] => true
  | (n,_)::Γ => fresh Γ n && separate Γ

theorem separate_names {Γ : Ctx} (h : separate Γ = true) :
    (Γ.map Prod.fst).Nodup := by
  induction Γ with
  | nil => simp
  | cons a Γ ih =>
    rcases a with ⟨n,t⟩
    simp [separate,fresh] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1.1,ih h.2⟩

theorem Ref.unique {u : Ty} (i : Ref Γ t) (j : Ref Γ u)
    (h : separate Γ = true) (e : i.name = j.name) :
    t = u ∧ HEq i j := by
  induction i generalizing u with
  | here =>
    cases j with
    | here => exact ⟨rfl,HEq.rfl⟩
    | next j =>
      have notMem := (List.nodup_cons.mp (separate_names h)).1
      rw [Ref.name,Ref.name] at e
      apply False.elim
      apply notMem
      rw [e]
      clear e notMem h
      induction j with
      | here => exact List.mem_cons_self ..
      | next _ ih => exact List.mem_cons_of_mem _ ih
  | next i ih =>
    cases j with
    | here =>
      have notMem := (List.nodup_cons.mp (separate_names h)).1
      rw [Ref.name,Ref.name] at e
      apply False.elim
      apply notMem
      rw [← e]
      clear e notMem h ih
      induction i with
      | here => exact List.mem_cons_self ..
      | next _ ih => exact List.mem_cons_of_mem _ ih
    | next j =>
      have hs := (Bool.and_eq_true _ _).mp h
      obtain ⟨rfl,hij⟩ := ih j hs.2 e
      obtain rfl := eq_of_heq hij
      exact ⟨rfl,HEq.rfl⟩

def Ty.copyable : Ty → Bool
  | .allocator | .flags | .buffer | .void => false
  | _ => true

def Cmd.coherent (fallible : Bool) :
    {Γ : Ctx} → List String → Bool → Cmd r Γ → Bool
  | _, _, _, .done => true
  | _, _, _, .ret x => (x.origin fallible).accepts
  | _, _, _, .err _ => fallible
  | _, _, b, .leave | _, _, b, .again => b
  | Γ, m, b, .decl (t := t) n var_ annot x k =>
      fresh Γ n && t.copyable &&
      (if annot then (x.origin fallible).accepts else (x.origin fallible).known) &&
      k.coherent fallible (if var_ then n::m else m) b
  | _, m, b, .assign i x k =>
      m.contains i.name && (x.origin fallible).accepts && k.coherent fallible m b
  | _, m, b, .update i _ x k =>
      m.contains i.name && (x.origin fallible).accepts && k.coherent fallible m b
  | _, m, b, .put _ i x k =>
      (i.origin fallible).accepts && (x.origin fallible).accepts && k.coherent fallible m b
  | _, m, b, .mark _ i x k =>
      (i.origin fallible).accepts && (x.origin fallible).known && k.coherent fallible m b
  | _, m, b, .invoke x k => (x.origin fallible).known && k.coherent fallible m b
  | _, m, b, .guard c body k =>
      (c.origin fallible).known && body.coherent fallible m b && k.coherent fallible m b
  | Γ, m, b, .each xs n body k =>
      fresh Γ n && (xs.origin fallible).known &&
      body.coherent fallible m true && k.coherent fallible m b
  | Γ, m, b, .zip xs ys i j body k =>
      fresh Γ i && fresh Γ j && i != j && (xs.origin fallible).known &&
      (ys.origin fallible).known && body.coherent fallible m true && k.coherent fallible m b
  | Γ, m, b, .indexed xs i j body k =>
      fresh Γ i && fresh Γ j && i != j && (xs.origin fallible).known &&
      body.coherent fallible m true && k.coherent fallible m b
  | Γ, m, b, .range lo hi n body k =>
      fresh Γ n && (lo.origin fallible).accepts && (hi.origin fallible).accepts &&
      body.coherent fallible m true && k.coherent fallible m b
  | _, m, b, .loop c inc body k =>
      (c.origin fallible).known && inc.coherent fallible m false &&
      body.coherent fallible m true && k.coherent fallible m b
  | Γ, m, b, .allocWords _ n name x k =>
      fallible && fresh Γ name && (n.origin fallible).accepts &&
      (x.origin fallible).accepts && k.coherent fallible m b
  | Γ, m, b, .allocFlags _ n name x k =>
      fallible && fresh Γ name && (n.origin fallible).accepts &&
      (x.origin fallible).known && k.coherent fallible m b

def Fn.coherent (fnc : Fn Γ r) : Bool :=
  separate Γ && fnc.body.coherent (fnc.errors != .none) [] false

def Aligned (source : Tokens) (fnc : Fn Γ r) (claim : Fn Γ r → Prop) : Prop :=
  fnc.tokens = source ∧ fnc.coherent = true ∧ claim fnc

theorem Aligned.validates {source : Tokens} {fnc : Fn Γ r} {claim : Fn Γ r → Prop}
    (h : Aligned source fnc claim) : Validates source fnc claim := ⟨h.1,h.2.2⟩

end AtgCheck.Zig
