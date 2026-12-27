import AtgCheck.PacketRun
import AtgCheck.PacketLimits

/-! Each shared assignment of a §10 graph block has exactly one
packet verification receipt. Signed sums and unsigned counts therefore
survive the conversion to the §11 verifier. -/
noncomputable section
namespace AtgCheck.Packets
open Tasks Tasks.Panel Finset
open scoped Classical

structure Program (b : Block) (w : b.Wire) where
  tape : b.T → Tape
  start : b.P → ℕ
  wired : ∀ p, (tape (b.ports.owner p)).Connects (start p) (b.ports.packet b.input w p)

namespace Program
variable {b : Block} {w : b.Wire} (g : Program b w)
abbrev Evidence := (∀ t, (g.tape t).Witness) × (b.P → ℤ)
def lookup (z : ∀ t, (g.tape t).Witness) (p : b.P) :=
  let t := b.ports.owner p
  (Trie.compile answer b.keys).scan (decode ((g.tape t).reads (z t)) (g.start p) (g.wired p).room)

def Valid (e : g.Evidence) :=
  (∀ t, (g.tape t).Valid (e.1 t)) ∧ ∀ p, e.2 p = g.lookup e.1 p

theorem exact_value {z : ∀ t, (g.tape t).Witness}
    (ok : ∀ t, (g.tape t).Valid (z t)) (p : b.P) :
    g.lookup z p = b.ports.trace b.keys b.input w p := by
  simp only [lookup,Ports.trace]
  rw [(g.tape _).key_read (g.wired p) (ok _)]

private theorem joint {T P : Type} {X : T → Type} (V : ∀ t, X t → Prop)
    (a : ∀ t, ∃! v, V t v) (f : (∀ t, X t) → P → ℤ) :
    ∃! e : (∀ t, X t) × (P → ℤ), (∀ t, V t (e.1 t)) ∧ ∀ p, e.2 p = f e.1 p := by
  choose z v using fun t => (a t).exists
  refine ⟨⟨z,f z⟩,⟨v,fun _ => rfl⟩,?_⟩
  rintro ⟨u,x⟩ h
  have eq : u = z := funext fun t => (a t).unique (h.1 t) (v t)
  subst u
  exact Prod.ext rfl (funext h.2)

theorem unique : ∃! e, g.Valid e :=
  joint (fun t => (g.tape t).Valid) (fun t => (g.tape t).unique) g.lookup

abbrev Receipt := {e : g.Evidence // g.Valid e}
instance only : Unique g.Receipt where
  default := ⟨_,g.unique.choose_spec.1⟩
  uniq x := Subtype.ext (g.unique.choose_spec.2 x.val x.property)

def score (v : g.Receipt) : ℤ := ∏ p, v.val.2 p

theorem sign (v : g.Receipt) : g.score v = b.run w := by
  rw [Block.run_eq,Ports.value,score]
  exact prod_congr rfl fun p _ =>
    ((v.property.2 p).trans (g.exact_value v.property.1 p)).trans
      (b.ports.agrees b.covers _ _ p)

end Program

variable {b : Block} (g : ∀ w, Program b w)
abbrev Paths := Σ w, (g w).Receipt

def project : Paths g ≃ b.Wire where
  toFun := Sigma.fst
  invFun w := ⟨w,default⟩
  left_inv x := by rcases x with ⟨w,v⟩;exact congrArg (Sigma.mk w) (Subsingleton.elim ..)
  right_inv _ := rfl

instance finitePaths : Fintype (Paths g) := Fintype.ofEquiv _ (project g).symm

theorem contraction (f : ℤ → ℤ) :
    (∑ x : Paths g, f ((g x.1).score x.2)) = ∑ w, f (b.run w) := by
  simp only [Program.sign]
  exact (project g).sum_comp (fun w => f (b.run w))

theorem preserve :
    (∑ x : Paths g, (g x.1).score x.2) = b.signed ∧
    (∑ x : Paths g, |(g x.1).score x.2|) = b.paths :=
  ⟨contraction g id, contraction g abs⟩
end AtgCheck.Packets
