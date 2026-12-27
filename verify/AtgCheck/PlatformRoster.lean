import AtgCheck.GeometricCycle

/-! Keep the public path table, local dictionary and physical allocation
of the second pass. The worker and all routes precede the exterior input. -/
noncomputable section
namespace AtgCheck.Cycle
open OAI.NumberTheory.HeckeWeil.Flats Press Scale Scale.Theater
open scoped Classical
variable {c : Scale}

structure RosterProof (g : c.Prepared) where
  tasks : c.Tasks
  key : c.Keypad
  opens : key.Opens tasks.dictionary
  near : ∀ x, Near (10*c.r*c.E) (g.eval (Seed.unlane c) x) (tasks.eval x)

theorem roster (h : Compressed c) (g : c.Prepared) : Nonempty (RosterProof g) := by
  obtain ⟨f,s,w,n,hn,r⟩ := h g
  obtain ⟨p,placeOK⟩ := place (c := c) (B := f.B) n (by omega) (by oom)
  let k : Press.Index f := ⟨s,w,p⟩
  obtain ⟨t,spec⟩ := Press.Index.tasks
    (r.trans (k.advance (by omega) placeOK) (by decide) (by omega)) (by omega)
  obtain ⟨keys,read⟩ := keypad t.dictionary
  exact ⟨t,keys,read,spec⟩

namespace RosterProof
variable {g : c.Prepared} (a : RosterProof g)

def plan := schedule a.tasks a.key

theorem eval (x : c.Exterior) :
    a.tasks.eval x = a.plan.eval (Player.worker c) x :=
  schedule_eval a.tasks a.opens Player.presents x

theorem feedback (x : c.Exterior) :
    Near (10*c.r*c.E) (g.eval (Seed.unlane c) x) (a.plan.eval (Player.worker c) x) := by
  rw [←a.eval]; exact a.near x

/-- Rejecting rosters need no space. For every contributing roster
the allocation is fixed even if the exterior or scratch bits change. -/
theorem route (i : Bits a.tasks.bits) (r : c.Roster a.tasks.n)
    (old : a.tasks.plan i = some r)
    (live : ∃ x, r.eval a.tasks.dictionary x ≠ 0) :
    ∃ (t : Tree c a.tasks.n) (l : Theater.Layout c a.tasks.n),
      (assign r t).1 ∧ (∀ t', (assign r t').1 → t' = t) ∧
      Balanced r (assign r t).2 ∧ Safe r l ∧
      issue a.key r t = some (Theater.compile r l a.key) ∧
      (∀ j, content r l (l.seat j) = some ((r.jobs j).size,(r.jobs j).key)) ∧
      (∀ o, active r o → sockets r l (shifted l o) = (jack r l o).2 ∧
        patch r l (l.seat o.1).1 (jack r l o).2 = ((r.jobs o.1).src o.2).2) ∧
      ∀ x, r.eval a.tasks.dictionary x = (Theater.compile r l a.key).eval (Player.worker c) x := by
  obtain ⟨x,hx⟩ := live
  obtain ⟨t,ok,unique⟩ := assign_unique r
  have load := balanced r a.tasks.small t ok (fun p => a.tasks.uses i r x p old hx)
  have fits := pack_ok _ _ load
  have safe := pack_safe _ _ fits
  exact ⟨t,_,ok,unique,load,safe,by simp only [issue,ok,fits,and_self,if_true],
    safe.filled,fun _ h => ⟨safe.tick_reads h,safe.tick_addr h⟩,
    safe.eval_eq a.opens Player.presents⟩

end RosterProof
end AtgCheck.Cycle
