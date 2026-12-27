import AtgCheck.ZigDenseTyping

/-! Lexical and control-flow checks for dense programs. Mutation of
a record variable is checked separately from mutation through its
writable slice. Only the latter is permitted through a const record. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}

def Term.addressable (m : List String) : Term Γ a → Bool
  | .read i => m.contains i.name
  | _ => false

def Write.legal (q : Scope) (m : List String) : Write Γ → Bool
  | .guard c => c.legal q
  | .fill v x => v.legal q && x.legal q
  | .fillWords v x => v.legal q && x.legal q
  | .copy v w => v.legal q && w.legal q
  | .store v i x => v.legal q && i.legal q && x.legal q
  | .storeWord v i x => v.legal q && i.legal q && x.legal q
  | .through v x => v.legal q && x.legal q
  | .index v x | .offset v x => v.legal q && x.legal q
  | .swap v w => v.legal q && w.legal q
  | .set d i j x => d.legal q && i.legal q && j.legal q && x.legal q
  | .tSet d v x => q.fallible && d.legal q && v.legal q && x.legal q
  | .free a v => a.legal q && v.legal q
  | .freeWords a v => a.legal q && v.legal q
  | .freeIndices a v => a.legal q && v.legal q
  | .freeFlags a v => a.legal q && v.legal q
  | .deinit d => d.addressable m
  | .tDeinit d => d.addressable m
  | .decode d i v => q.fallible && d.legal q && i.legal q && v.legal q
  | .attempt x => x.legal q

def Write.cleanup : Write Γ → Bool
  | .free .. | .freeWords .. | .freeIndices .. | .freeFlags ..
  | .deinit _ | .tDeinit _ => true
  | _ => false

def allowed (name : String) : Bool :=
  !["std","alg","math","layout","K","R","Self","M","Matrix","Allocator",
    "init","fromSlice","identity","clone","deinit","undefined","true","false"].contains name

def available (Γ : Env) (name : String) :=
  allowed name && !(Γ.map Prod.fst).contains name

def writable (m : List String) (mv : Bool) (name : String) :=
  if mv then name::m else m

def Code.bodyForm (q : Scope) (braces : Bool) (c : Code r Γ) : Bool :=
  braces || (c.items q.receiver).length == 1

def Code.coherent (q : Scope) : {Γ : Env} → List String → Bool → Code r Γ → Bool
  | _, _, _, .done => true
  | _, _, l, .again | _, _, l, .leave => l
  | _, _, _, .ret v => v.legal q
  | _, _, _, .tail call => q.fallible && call.legal q
  | _, _, _, .err _ => q.fallible
  | Γ, m, l, .decl (a := a) n mv annot v k =>
    available Γ n && a.legal q.receiver &&
      (if annot then v.legal q else (v.origin q).known) &&
      k.coherent q (writable m mv n) l
  | Γ, m, l, .bind (a := a) n mv call k =>
    available Γ n && a.legal q.receiver && q.fallible && call.legal q &&
      k.coherent q (writable m mv n) l
  | _, m, l, .assign i v k => m.contains i.name && v.legal q && k.coherent q m l
  | _, m, l, .update _ i v k => m.contains i.name && v.legal q && k.coherent q m l
  | _, m, l, .poisonM _ k => q.receiver == .matrix && k.coherent q m l
  | _, m, l, .poisonT _ k => q.receiver == .tensor && k.coherent q m l
  | _, m, l, .write w k => w.legal q m && k.coherent q m l
  | _, m, l, .cleanup onlyError w k =>
    (!onlyError || q.fallible) && w.cleanup && w.legal q m && k.coherent q m l
  | _, m, l, .guard br c b k =>
    c.legal q && b.bodyForm q br && b.coherent q m l && k.coherent q m l
  | _, m, l, .branch c yes no k =>
    c.legal q && yes.coherent q m l && no.coherent q m l && k.coherent q m l
  | _, m, l, .loop c b k => c.legal q && b.coherent q m true && k.coherent q m l
  | Γ, m, l, .each br x xs b k =>
    available Γ x && xs.bounded && xs.legal q && b.bodyForm q br &&
      b.coherent q m true && k.coherent q m l
  | Γ, m, l, .zip br x y xs ys b k =>
    available Γ x && available Γ y && x != y && (xs.bounded || ys.bounded) &&
      xs.legal q && ys.legal q && b.bodyForm q br &&
      b.coherent q m true && k.coherent q m l
  | Γ, m, l, .triple br x y z xs ys zs b k =>
    available Γ x && available Γ y && available Γ z && decide [x,y,z].Nodup &&
      (xs.bounded || ys.bounded || zs.bounded) && xs.legal q && ys.legal q && zs.legal q &&
      b.bodyForm q br && b.coherent q m true && k.coherent q m l

def Method.coherent (m : Method Γ r) : Bool :=
  decide (Γ.map Prod.fst).Nodup && Γ.all (fun d => allowed d.1 && d.2.legal m.receiver) &&
    r.legal m.receiver && m.body.coherent ⟨m.receiver,m.fallible⟩ [] false

def Aligned (source : Tokens) (m : Method Γ r) (claim : Method Γ r → Prop) : Prop :=
  m.tokens = source ∧ m.coherent = true ∧ claim m

end AtgCheck.Zig.Dense
