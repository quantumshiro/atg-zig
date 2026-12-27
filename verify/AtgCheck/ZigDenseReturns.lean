import AtgCheck.ZigDenseOutcome

/-! Multi-allocation frame rules. The predicate records all slots
that may still be live after the call. Retiring a temporary removes
its identifier from that set, leaving caller storage unchanged. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
namespace Heap
variable {k : Medium} {g : Heap K} {x : K}
variable {ids more : ℕ → Prop} {u : ℕ}

structure Returns (h g : Heap K) (ids : ℕ → Prop) : Prop where
  keeps : Keeps h.next h g
  live : ∀ i, h.next ≤ i → i < g.next → g.table i ≠ none → ids i

theorem Fresh.returns (hf : Fresh h g owner k v) : Returns h g (· = v.id) := by
  refine ⟨hf.keeps,?_⟩
  intro i lo hi _
  rw [hf.id]
  rw [hf.next] at hi
  omega

theorem Restored.returns (x : Restored h g) : Returns h g (fun _ => False) :=
  ⟨x.keeps,fun _ hl hu he => he (x.clean _ hl hu)⟩

namespace Returns

theorem restored (hf : Returns h g ids) (empty : ∀ i, ids i → False) : Restored h g := by
  refine ⟨hf.keeps,?_⟩
  intro i lo hi
  by_contra hn
  exact empty i (hf.live i lo hi hn)

theorem map (hf : Returns h g ids) (inc : ∀ i, ids i → more i) : Returns h g more :=
  ⟨hf.keeps,fun i lo hi he => inc i (hf.live i lo hi he)⟩

theorem seq (x : Returns h g ids) (y : Returns g h' more) :
    Returns h h' (fun i => ids i ∨ more i) := by
  refine ⟨x.keeps.trans (y.keeps.weaken x.keeps.next),?_⟩
  intro i lo hi hn
  rcases lt_or_ge i g.next with l | l
  · exact Or.inl (x.live i lo l ((y.keeps.same i l).1 ▸ hn))
  exact Or.inr (y.live i l hi hn)

theorem post (x : Returns h g ids) (y : Restored g h') : Returns h h' ids :=
  (x.seq y.returns).map (fun _ h => h.elim id False.elim)

theorem pre (x : Returns g h' ids) (y : Restored h g) : Returns h h' ids :=
  (y.returns.seq x).map (fun _ h => h.elim False.elim id)

theorem retire (x : Returns h g ids) (fresh : h.next ≤ v.id) :
    Returns h (g.retire v) (fun i => ids i ∧ i ≠ v.id) := by
  refine ⟨x.keeps.trans ((retire_keeps g v).weaken fresh),?_⟩
  intro i lo hi hn
  have ne : i ≠ v.id := by
    intro he
    exact hn (if_pos he)
  exact ⟨x.live i lo hi (fun he => hn ((if_neg ne).trans he)),ne⟩

theorem replace (x : Returns h g ids) (fresh : h.next ≤ u) (f : ℕ → Option K) :
    Returns h (g.replace u f) ids :=
  ⟨x.keeps.trans ((replace_keeps g u f).weaken fresh),x.live⟩

theorem put (a : Returns h g ids) (fresh : h.next ≤ v.id) (i : ℕ) (x : K) :
    Returns h (g.put v i x) ids := a.replace fresh _

theorem overwrite (a : Returns h g ids) (fresh : h.next ≤ v.id) (f : ℕ → Option K) :
    Returns h (g.overwrite v f) ids := a.replace fresh _

end Returns

theorem owns.retire (a : h.owns owner k v) (ne : v.id ≠ w.id) : (h.retire w).owns owner k v :=
  ⟨a.1,(if_neg ne).trans a.2.1,a.2.2⟩

theorem owns.distinct {k' : Medium} {b : ℕ} (a : h.owns owner k v) (c : h.owns b k' w)
    (ne : k ≠ k') : v.id ≠ w.id := by
  intro he
  have x := a.2.1
  rw [he,c.2.1] at x
  exact ne (congrArg Allocation.kind (Option.some.inj x.symm))

theorem valid_other (a : h.valid k v = true) (ne : v.id ≠ w.id) :
    (h.retire w).valid k v = true := by
  rw [valid,show (h.retire w).table v.id = h.table v.id from if_neg ne]
  exact a

end Heap
end AtgCheck.Zig.Dense
