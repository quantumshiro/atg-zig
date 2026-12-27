import AtgCheck.ZigDenseInvariant

/-! Rules for entering one, two or three loop captures while keeping
the outer lexical environment fixed. The body may change the heap.
Applying these rules to nested loops composes the resulting frame
and error guarantees. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}

namespace Stable

variable {S T U : Type} {again : Bool} {P : Heap K → Prop} {E : Heap K → Stop → Prop}

theorem push {s : S} {x : T} {body : Action ((T × S) × Heap K) A}
    (hb : Stable again (x,s) P E (body ((x,s),h))) :
    Stable again s P E (Control.push x body (s,h)) := by
  unfold Control.push
  generalize body ((x,s),h) = y at hb ⊢
  cases hb with
  | @next z hz => exact Progress.next ⟨congrArg Prod.snd hz.1,hz.2⟩
  | @again z hg hz => exact Progress.again hg ⟨congrArg Prod.snd hz.1,hz.2⟩
  | @halt z _ hz => exact Progress.halt ⟨congrArg Prod.snd hz.1,hz.2⟩

theorem finish {x : Run (State K Γ) (Value K r)}
    (hx : Stable false s P E x) :
    Stable again s P E (Run.bind x ((Code.done : Code r Γ).exec p fuel f)) := by
  apply Stable.bind hx
  intro g hp
  rw [Code.exec]
  exact Stable.next hp

theorem one (P : ℕ → Heap K → Prop) (E : Heap K → Stop → Prop)
    (xs : Source Γ a) {name : String} (body : Code r ((name,a)::Γ))
    {tr : Track K (Value K a)} (hs : xs.eval p h f s = .ok tr)
    (ht : tr.count = some m) (initial : P 0 h)
    (advance : ∀ j, j < m → ∀ g, P j g →
      ∃ x, tr.fetch j g = .ok x ∧ Stable true (x,s) (P (j+1)) E
        (body.exec p fuel f ((x,s),g))) :
    Stable false s (P m) E (Track.loop (xs.eval p h f s)
      (fun x => Control.push x (body.exec p fuel f)) (s,h)) := by
  rw [hs]
  refine Stable.loop _ _ P E ht initial ?_
  intro j hj g hg
  obtain ⟨x,hx,hb⟩ := advance j hj g hg
  exact ⟨x,hx,Stable.push hb⟩

theorem two (P : ℕ → Heap K → Prop) (E : Heap K → Stop → Prop)
    (xs : Source Γ a) (ys : Source Γ b) {n₁ n₂ : String}
    (body : Code r ((n₁,a)::(n₂,b)::Γ))
    {tr : Track K (Value K a × Value K b)} (hs : xs.zip p h f s ys = .ok tr)
    (ht : tr.count = some m) (initial : P 0 h)
    (advance : ∀ j, j < m → ∀ g, P j g →
      ∃ x y, tr.fetch j g = .ok (x,y) ∧ Stable true (x,y,s) (P (j+1)) E
        (body.exec p fuel f ((x,y,s),g))) :
    Stable false s (P m) E (Track.loop (xs.zip p h f s ys)
      (fun t => Control.push t.2 (Control.push t.1 (body.exec p fuel f))) (s,h)) := by
  rw [hs]
  refine Stable.loop _ _ P E ht initial ?_
  intro j hj g hg
  obtain ⟨x,y,hx,hb⟩ := advance j hj g hg
  exact ⟨(x,y),hx,Stable.push (Stable.push hb)⟩

theorem three (P : ℕ → Heap K → Prop) (E : Heap K → Stop → Prop)
    (xs : Source Γ a) (ys : Source Γ b) (zs : Source Γ c) {n₁ n₂ n₃ : String}
    (body : Code r ((n₁,a)::(n₂,b)::(n₃,c)::Γ))
    {tr : Track K (Value K a × Value K b × Value K c)}
    (hs : xs.triple p h f s ys zs = .ok tr)
    (ht : tr.count = some m) (initial : P 0 h)
    (advance : ∀ j, j < m → ∀ g, P j g →
      ∃ x y z, tr.fetch j g = .ok (x,y,z) ∧ Stable true (x,y,z,s) (P (j+1)) E
        (body.exec p fuel f ((x,y,z,s),g))) :
    Stable false s (P m) E (Track.loop (xs.triple p h f s ys zs)
      (fun t => Control.push t.2.2 (Control.push t.2.1 (Control.push t.1
        (body.exec p fuel f)))) (s,h)) := by
  rw [hs]
  refine Stable.loop _ _ P E ht initial ?_
  intro j hj g hg
  obtain ⟨x,y,z,hx,hb⟩ := advance j hj g hg
  exact ⟨(x,y,z),hx,Stable.push (Stable.push (Stable.push hb))⟩

end Stable

namespace Track

def start (n : ℕ) : Track K ℕ := ⟨some n,fun i _ => .ok i⟩

theorem range_zero (n : ℕ) : range (K := K) 0 n = .ok (start n) := by
  simp [range,start]

theorem pair_fetch {t : Track K A} {u : Track K B} {x : A} {y : B}
    (hx : t.fetch i h = .ok x) (hy : u.fetch i h = .ok y) (len : Option ℕ) :
    (t.pair u len).fetch i h = .ok (x,y) := by
  simp only [pair,hx,hy,ok_bind]
  rfl

theorem indexed {t : Track K A} {x : A} (hx : t.fetch i h = .ok x) :
    (t.pair counter t.count).fetch i h = .ok (x,i) := pair_fetch hx rfl _

end Track

end AtgCheck.Zig.Dense
