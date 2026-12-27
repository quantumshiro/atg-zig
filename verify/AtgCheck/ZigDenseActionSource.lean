import AtgCheck.ZigDenseTokens

/-! Syntax of effectful calls, writes and synchronized captures. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
open Tokens Syntax

def Call.tokens : {a : Kind} → Call Γ a → Tokens
  | _, .alloc a n => call2 (field a.tokens "alloc") scalar n.tokens
  | _, .allocWords a n => call2 (field a.tokens "alloc") natural n.tokens
  | _, .dupe a v => call2 (field a.tokens "dupe") natural v.tokens
  | _, .init q a m n =>
    call3 (if q then field (ident "M") "init" else ident "init") a.tokens m.tokens n.tokens
  | _, .fromSlice a m n v => call4 (ident "fromSlice") a.tokens m.tokens n.tokens v.tokens
  | _, .clone d a => call1 (field d.tokens "clone") a.tokens
  | _, .identity a n => call2 (ident "identity") a.tokens n.tokens
  | _, .tInit a d => call2 (ident "init") a.tokens d.tokens
  | _, .tFromSlice a d v => call3 (ident "fromSlice") a.tokens d.tokens v.tokens
  | _, .tClone d a => call1 (field d.tokens "clone") a.tokens
  | _, .combine d a e minus => call3 (field d.tokens "combine") a.tokens e.tokens minus.tokens
  | _, .mask a n v => call3 (layout "mask") a.tokens n.tokens v.tokens
  | _, .groupedShape a d g n => call4 (layout "groupedShape") a.tokens d.tokens g.tokens n.tokens
  | _, .group d a g n => call3 (field d.tokens "group") a.tokens g.tokens n.tokens
  | _, .product d a e => call2 (field d.tokens "product") a.tokens e.tokens
  | _, .applyMap d a i m => call3 (field d.tokens "apply") a.tokens i.tokens m.tokens

def Write.tokens : Write Γ → Tokens
  | .guard c => call1 (field (field (ident "std") "debug") "assert") c.tokens
  | .fill v x => builtin "@memset" (comma v.tokens x.tokens)
  | .fillWords v x => builtin "@memset" (comma v.tokens x.tokens)
  | .copy v w => builtin "@memcpy" (comma v.tokens w.tokens)
  | .store v i x => assign (Tokens.index v.tokens i.tokens) x.tokens
  | .storeWord v i x => assign (Tokens.index v.tokens i.tokens) x.tokens
  | .through v x => assign (deref v.tokens) x.tokens
  | .index v x => assign (deref v.tokens) x.tokens
  | .offset v x => binary (update .add) (deref v.tokens) x.tokens
  | .swap v w => call3 (mem "swap") scalar v.tokens w.tokens
  | .set d i j x => call3 (field d.tokens "set") i.tokens j.tokens x.tokens
  | .tSet d v x => checked (call2 (field d.tokens "set") v.tokens x.tokens)
  | .free a v => call1 (field a.tokens "free") v.tokens
  | .freeWords a v => call1 (field a.tokens "free") v.tokens
  | .freeIndices a v => call1 (field a.tokens "free") v.tokens
  | .freeFlags a v => call1 (field a.tokens "free") v.tokens
  | .deinit d => call0 (field d.tokens "deinit")
  | .tDeinit d => call0 (field d.tokens "deinit")
  | .decode d i v => checked (call3 (layout "decode") d.tokens i.tokens v.tokens)
  | .attempt x => x.tokens

def Source.tokens : {a : Kind} → Source Γ a → Tokens
  | _, .range lo hi => node "for_range" (lo.tokens ++ [".."] ++ hi.tokens)
  | _, .counter => node "for_range" (num 0 ++ [".."])
  | _, .values v => v.tokens
  | _, .addresses v => v.tokens
  | _, .indices v => v.tokens
  | _, .positions v => v.tokens
  | _, .flags v => v.tokens
  | _, .maps v => v.tokens
  | _, .two x y => node "array_init"
    (node "array_type" (["["] ++ ident "_" ++ ["]"] ++ ident "Self") ++
      ["{"] ++ comma x.tokens y.tokens ++ ["}"])

def Source.capture (n : String) : {a : Kind} → Source Γ a → Tokens
  | _, .addresses _ | _, .positions _ => ["*",n]
  | _, _ => [n]

end AtgCheck.Zig.Dense
