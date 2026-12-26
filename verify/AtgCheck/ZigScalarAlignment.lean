import AtgCheck.ZigScalarSource

/-! Scalar source checks. Invisible conversions must be widening and
have a type supplied by a peer or by the receiving context. A cast
with @intCast requires an identifiable destination. -/
namespace AtgCheck.Zig.Scalar
variable {Γ : Ctx} {t : Ty} {w u v : Width} {a b c r : Kind}

def supplied : Origin → Bool
  | .invalid => false
  | _ => true

def widen (u v : Width) (strict : Bool := false) : Bool :=
  u != .ptr && v != .ptr && if strict then u.bits 0 < v.bits 0 else u.bits 0 ≤ v.bits 0

def Cast.origin (fallible allowed : Bool) (x : Origin) : Cast → Origin
  | .asTy => .required (allowed && x.accepts)
  | .implicit => if allowed && x.known then .promote else .invalid
  | .intCast => if x.known then .context else .invalid
  | .checked => .required (fallible && x.known)

def Unary.origin (fallible : Bool) (x : Origin) :
    {a b : Kind} → Unary a b → Origin
  | _, _, .castI (u := u) (v := v) m =>
    m.origin fallible (widen u v && (x.known || u == v)) x
  | _, _, .castU (u := u) (v := v) m =>
    m.origin fallible (widen u v && (x.known || u == v)) x
  | _, _, .toI (u := u) (v := v) m => m.origin fallible (widen u v true && x.known) x
  | _, _, .toU m => m.origin fallible false x
  | _, _, .countU m | _, _, .countI m => m.origin fallible (m != .implicit) x
  | _, _, .neg => x
  | _, _, .negate | _, _, .dyNeg => .required (fallible && x.known)
  | _, _, .some => if x.known then .context else .invalid
  | _, _, .rationalInt => .required (supplied x)
  | _, _, _ => .required x.known

def Binary.origin (fallible : Bool) (x y : Origin) :
    {a b c : Kind} → Binary a b c → Origin
  | _, _, _, .int _ | _, _, _, .nat _ | _, _, _, .cmpI _ | _, _, _, .cmpU _ =>
    .peer x y
  | _, _, _, .order => .required (x.known && y.known)
  | _, _, _, .shl (w := w) | _, _, _, .shr (w := w) =>
    .required (x.known && supplied y && ShiftWidth w != .ptr)
  | _, _, _, .fraction _ | _, _, _, .dyadic _ =>
    if supplied x && supplied y then .context else .invalid
  | _, _, _, .gcd => .required (supplied x && supplied y)
  | _, _, _, .normalized | _, _, _, .normalize _ | _, _, _, .init | _, _, _, .combine _ =>
    .required (fallible && supplied x && supplied y)

def Term.origin (fallible : Bool) : {a : Kind} → Term Γ a → Origin
  | _, .read _ | _, .bool _ | _, .qZero | _, .dZero => .fixed
  | _, .lit _ | _, .nat _ | _, .null => .context
  | _, .unary op x => op.origin fallible (x.origin fallible)
  | _, .binary op x y => op.origin fallible (x.origin fallible) (y.origin fallible)
  | _, .parens x => x.origin fallible
  | _, .and x y | _, .or x y => .required ((x.origin fallible).known && (y.origin fallible).known)
  | _, .ite c x y => if (c.origin fallible).known then
      .alternatives (x.origin fallible) (y.origin fallible) else .invalid

def allowedName (n : String) : Bool :=
  !["normalized","normalize","Rational","Dyadic","combine","zero","one","Error","int"].contains n

def Code.coherent (fallible : Bool) : {Γ : Ctx} → List String → Code r Γ → Bool
  | _, _, .done => true
  | _, _, .ret x => supplied (x.origin fallible)
  | _, _, .err _ => fallible
  | Γ, m, .decl (t := t) n mutable ann x k =>
    fresh Γ n && allowedName n && t.copyable &&
    (if ann then supplied (x.origin fallible) else (x.origin fallible).known) &&
    k.coherent fallible (if mutable then n::m else m)
  | _, m, .updateI i op x k =>
    m.contains i.name && op.update.2 != "" && supplied (x.origin fallible) && k.coherent fallible m
  | _, m, .updateU i _ x k =>
    m.contains i.name && supplied (x.origin fallible) && k.coherent fallible m
  | _, m, .guard c b k =>
    (c.origin fallible).known && b.coherent fallible m && k.coherent fallible m
  | _, m, .loop c inc b k =>
    (c.origin fallible).known && inc.coherent fallible m && b.coherent fallible m &&
      k.coherent fallible m

def Method.coherent (m : Method Γ r) : Bool :=
  separate Γ && Γ.all (fun d => allowedName d.1) && !r.tokens.isEmpty &&
    m.body.coherent m.fallible []

def Aligned (source : Tokens) (m : Method Γ r) (claim : Method Γ r → Prop) : Prop :=
  m.tokens = source ∧ m.coherent = true ∧ claim m

end AtgCheck.Zig.Scalar
