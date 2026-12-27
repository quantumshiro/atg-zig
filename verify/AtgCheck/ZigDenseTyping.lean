import AtgCheck.ZigDenseSource

/-! Alignment constraints on implicit operations. The receiver fixes
the meaning of Self and the unqualified init call. Widths inferred
from context require a typed operand, parameter or result. A checked
operation cannot introduce a try into an infallible method. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}

structure Scope where
  receiver : Receiver
  fallible : Bool

def Kind.legal (q : Receiver) : Kind → Bool
  | .tensor | .tensorRef | .maps => q == .tensor
  | .matRef => q == .matrix
  | _ => true

def Unary.origin (q : Scope) (x : Origin) : {a b : Kind} → Unary a b → Origin
  | _, _, .count | _, _, .readonly | _, _, .frozen =>
    if x.known then .context else .invalid
  | _, _, .size => .required (q.fallible && x.accepts)
  | _, _, .group => x
  | _, _, _ => .required x.known

def Binary.origin (q : Scope) (x y : Origin) : {a b c : Kind} → Binary a b c → Origin
  | _, _, _, .cmp _ | _, _, _, .bin _ => .peer x y
  | _, _, _, .checked _ | _, _, _, .arithmetic _ | _, _, _, .div
  | _, _, _, .pow | _, _, _, .encode | _, _, _, .permutation =>
    .required (q.fallible && x.accepts && y.accepts)
  | _, _, _, .drop | _, _, _, .index | _, _, _, .dropIndices | _, _, _, .word
  | _, _, _, .slot | _, _, _, .flag | _, _, _, .row => .required (x.known && y.accepts)
  | _, _, _, _ => .required (x.known && y.known)

def Term.origin (q : Scope) : {a : Kind} → Term Γ a → Origin
  | _, .read i => .required (i.name != "_")
  | _, .bool _ | _, .zero | _, .one => .fixed
  | _, .nat _ => .context
  | _, .unary op x => op.origin q (x.origin q)
  | _, .binary op x y => op.origin q (x.origin q) (y.origin q)
  | _, .either x y => .required ((x.origin q).known && (y.origin q).known)
  | _, .branch c x y => if (c.origin q).known then .alternatives (x.origin q) (y.origin q)
      else .invalid
  | _, .slice v i j => .required ((v.origin q).known && (i.origin q).accepts && (j.origin q).accepts)
  | _, .get d i j => .required ((d.origin q).known && (i.origin q).accepts && (j.origin q).accepts)
  | _, .matrix a m n v =>
    if q.receiver == .matrix && (a.origin q).known && (m.origin q).accepts &&
      (n.origin q).accepts && (v.origin q).known then .context else .invalid
  | _, .tensor a d v =>
    if q.receiver == .tensor && (a.origin q).known && (d.origin q).accepts && (v.origin q).known
    then .context else .invalid

def Term.legal (q : Scope) (x : Term Γ a) := (x.origin q).accepts

def Call.legal (q : Scope) : {a : Kind} → Call Γ a → Bool
  | _, .alloc a n | _, .allocWords a n => a.legal q && n.legal q
  | _, .dupe a v => a.legal q && v.legal q
  | _, .init qualified a m n =>
    (qualified == (q.receiver == .tensor)) && a.legal q && m.legal q && n.legal q
  | _, .fromSlice a m n v => q.receiver == .matrix &&
    a.legal q && m.legal q && n.legal q && v.legal q
  | _, .clone d a => d.legal q && a.legal q
  | _, .identity a n => q.receiver == .matrix && a.legal q && n.legal q
  | _, .tInit a d => q.receiver == .tensor && a.legal q && d.legal q
  | _, .tFromSlice a d v => q.receiver == .tensor && a.legal q && d.legal q && v.legal q
  | _, .tClone d a => d.legal q && a.legal q
  | _, .combine d a e minus => d.legal q && a.legal q && e.legal q && minus.legal q
  | _, .mask a n v => a.legal q && n.legal q && v.legal q
  | _, .groupedShape a d g n => a.legal q && d.legal q && g.legal q && n.legal q
  | _, .group d a g n => d.legal q && a.legal q && g.legal q && n.legal q
  | _, .product d a e => d.legal q && a.legal q && e.legal q
  | _, .applyMap d a i m => d.legal q && a.legal q && i.legal q && m.legal q

def Source.legal (q : Scope) : {a : Kind} → Source Γ a → Bool
  | _, .range lo hi => lo.legal q && hi.legal q
  | _, .counter => true
  | _, .values v | _, .addresses v => v.legal q
  | _, .indices v => v.legal q
  | _, .positions v => v.legal q
  | _, .flags v => v.legal q
  | _, .maps v => v.legal q
  | _, .two x y => q.receiver == .tensor && x.legal q && y.legal q

def Source.bounded : {a : Kind} → Source Γ a → Bool
  | _, .counter => false
  | _, _ => true

end AtgCheck.Zig.Dense
