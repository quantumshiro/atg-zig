import AtgCheck.ZigKernels

/-! Check type information that is implicit in the compiler's syntax
tree. Indices on Expr and Cmd already enforce operand agreement and
lexical lookup. Here a non-literal expression must determine each
arithmetic type. A hidden promotion must occur opposite an operand
that forces the widened type. -/
namespace AtgCheck.Zig
variable {Γ : Ctx} {t r : Ty} {w : Width}

inductive Origin
  | fixed
  | context
  | promote
  | invalid
  deriving DecidableEq, Repr

namespace Origin

def required (b : Bool) : Origin := if b then .fixed else .invalid

def known : Origin → Bool
  | .fixed => true
  | _ => false

def accepts : Origin → Bool
  | .fixed | .context => true
  | _ => false

def peer : Origin → Origin → Origin
  | .invalid, _ | _, .invalid => .invalid
  | .fixed, _ | _, .fixed => .fixed
  | _, _ => .invalid

def alternatives : Origin → Origin → Origin
  | .context, .context => .context
  | .promote, _ | _, .promote => .invalid
  | a, b => peer a b

end Origin

def Expr.origin (fallible : Bool) : {t : Ty} → Expr Γ t → Origin
  | _, .var _ => .fixed
  | _, .lit _ | _, .int _ => .context
  | _, .neg x => x.origin fallible
  | _, .boolean _ => .fixed
  | _, .len x => .required (x.origin fallible).known
  | _, .capacity x => .required (x.origin fallible).known
  | _, .index x i => .required ((x.origin fallible).known && (i.origin fallible).accepts)
  | _, .slot x i => .required ((x.origin fallible).known && (i.origin fallible).accepts)
  | _, .flag x i => .required ((x.origin fallible).known && (i.origin fallible).accepts)
  | _, .slice x i j => .required ((x.origin fallible).known &&
      (i.origin fallible).accepts && (j.origin fallible).accepts)
  | _, .cmp _ x y => .peer (x.origin fallible) (y.origin fallible)
  | _, .bin _ x y => .peer (x.origin fallible) (y.origin fallible)
  | _, .checked _ x y => .required (fallible && (x.origin fallible).accepts &&
      (y.origin fallible).accepts)
  | _, .trunc (s := s) (w := w) x =>
    if s == .ptr && w == .w1 && (x.origin fallible).known then .context else .invalid
  | _, .asType x => .required (x.origin fallible).accepts
  | _, .widen explicit x =>
    if (x.origin fallible).known then (if explicit then .fixed else .promote) else .invalid
  | _, .narrow x => .required (fallible && (x.origin fallible).known)
  | _, .divExact x y => .peer (x.origin fallible) (y.origin fallible)
  | _, .min x y => .peer (x.origin fallible) (y.origin fallible)
  | _, .parens x => x.origin fallible
  | _, .not x => .required (x.origin fallible).known
  | _, .and x y => .required ((x.origin fallible).known && (y.origin fallible).known)
  | _, .or x y => .required ((x.origin fallible).known && (y.origin fallible).known)
  | _, .ite c x y => if (c.origin fallible).known then
      .alternatives (x.origin fallible) (y.origin fallible) else .invalid
  | _, .indexFound x i => .required ((x.origin fallible).known && (i.origin fallible).accepts)
  | _, .contains x i => .required ((x.origin fallible).known && (i.origin fallible).accepts)
  | _, .binomial n k => .required (fallible && (n.origin fallible).accepts &&
      (k.origin fallible).accepts)
  | _, .gcd a b => .required ((a.origin fallible).accepts && (b.origin fallible).accepts)
  | _, .checkSet n x => .required (fallible && (n.origin fallible).accepts &&
      (x.origin fallible).known)

end AtgCheck.Zig
