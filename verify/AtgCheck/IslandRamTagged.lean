import AtgCheck.IslandRamShape

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Uniform signed compilation of a family of settings. The clock
and alphabet are chosen before the pin assignment. Unused opcode,
message and padding slots never multiply the count. -/
namespace Collection
variable {n b k steps : ℕ} (f : Collection n)
  (hb : 0 < b) (p : f.Ports k)

def link (steps : ℕ) (x : Fin k → Bool) : Link b steps where
  code := Program.instructions (f.program hb p) ++ [.accept]
  size := Region.size f.all k b
  data := Region.memory hb p x
  zero := Region.zero hb p x

theorem common (x y : Fin k → Bool) :
    (f.link hb p steps x).code = (f.link hb p steps y).code ∧
      (f.link hb p steps x).size = (f.link hb p steps y).size ∧
      ∀ i, Contiguous.count b k ≤ i →
        (f.link hb p steps x).data i = (f.link hb p steps y).data i :=
  ⟨rfl,rfl,fun i h => Region.stable hb p x y i h⟩

theorem raw (x : Fin k → Bool) (r : Slots b steps) :
    (f.link hb p steps x).value r = f.run hb p x r := by
  unfold Link.value link
  simp only [List.append_assoc]
  rfl

variable {s : Shape b steps} {x : Fin k → Bool}
  (h : s.Fits (f.link hb p steps x)) (small : f.space k b ≤ 2^b)
  (time : f.cost hb p < steps)

include small time in
theorem tagged : (∑ g, h.score g) = (f.feed p x).signed ∧
    (∑ g, |h.score g|) = (f.feed p x).count := by
  rw [h.evaluate,h.absolute]
  simp only [raw]
  exact f.uniform hb p small time x

include small time in
theorem exact (coherent : Region.Agrees p x) :
    (∑ g, h.score g) = f.signed ∧ (∑ g, |h.score g|) = f.count := by
  rw [h.evaluate,h.absolute]
  simp only [raw]
  exact contraction hb small coherent time

def cpu := Shape.assemble (f.link hb p (f.cost hb p + 1))

theorem checked (x : Fin k → Bool) : (f.cpu hb p).Fits (f.link hb p (f.cost hb p + 1) x) :=
  Shape.compiled _ x

include small in
theorem compile (x : Fin k → Bool) :
    (∑ g, (f.checked hb p x).score g) = (f.feed p x).signed ∧
    (∑ g, |(f.checked hb p x).score g|) = (f.feed p x).count :=
  f.tagged hb p _ small (Nat.lt_succ_self _)

end Collection
end AtgCheck.IslandRam
