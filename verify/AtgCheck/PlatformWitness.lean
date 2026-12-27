import AtgCheck.PlatformTrace
import AtgCheck.PlatformRoster

/-! One compiler, with the same physical scale on both sides. The
diagram below retains the actual circuit, path table and program used
for cancellation. No appeal to a flat existence or barrier theorem. -/
noncomputable section
namespace AtgCheck.Acceleration
open OAI.NumberTheory.HeckeWeil.Flats Scale Diag
open scoped Classical
variable {c : Scale}

structure Compiler (c : Scale) where
  source : Builder c
  target : ∀ g : c.Prepared, Cycle.RosterProof g

namespace Compiler
variable (m : Compiler c)

def run := m.source.stream c.partition (Player.worker c) Player.taggable

structure Loop (m : Compiler c) where
  graph : c.Prepared
  test : ∀ x, graph.eval (Press.Seed.unlane c) x =
    echoAll (Press.Seed.unlane c) x +
      machine (software (Press.Seed.unlane c) x) (Diag.weight m.run.fast.eval x)
  image : Software c
  load : ∀ w, machine image w = ∑ b, ((m.target graph).plan.cmd b).elim 0 w

def loop : Loop m := Classical.choice (by
  obtain ⟨g,h⟩ := test_graph (Press.Seed.unlane c) m.run.fast
  obtain ⟨a,ha⟩ := load_plan (m.target g).plan
  exact ⟨g,h,a,ha⟩)

namespace Loop
variable {m} (a : Loop m)

def residual (r : Tip c.k → Rail c) :=
  observe (m.target a.graph).plan m.run.correction (plant (Press.Seed.unlane c) a.image r)

theorem cancel (r : Tip c.k → Rail c) :
    Near (c.r*c.E) (returnRail r) (a.residual r) := by
  let x := plant (Press.Seed.unlane c) a.image r
  let p := (m.target a.graph).plan
  let v := observe p m.run.fast.eval x
  have test := (m.target a.graph).feedback x
  dsimp only [x] at test
  rw [a.test,echo_plant,software_plant,a.load,← observe_eq,add_comm (returnRail r)] at test
  have eq : Near (c.r*c.E) (v + returnRail r) (v + a.residual r) :=
    test.trans (observe_two p m.run.near x) (by oom)
  simpa using eq.add_left (-v)

include a in
theorem trip : c.Trip :=
  ⟨Diag.length c,(length_bound c).1,(length_bound c).2,Rail c,inferInstance,rail_card c,
    a.residual,a.cancel,fun _ => observe_bound (m.target a.graph).plan m.run.price.bound _,
    observe_price (m.target a.graph).plan m.run.price.price (Press.Seed.unlane c) a.image⟩

end Loop
end Compiler

theorem compile {k g : ℕ} (hk : 2 ≤ k) (gap : Mesh.Gap (k+1) g) :
    Scale.Large k (fun c => Nonempty (Compiler c)) := by
  refine ((builders hk gap).and (Cycle.compressed (by omega) gap)).mono ?_
  rintro c _ ⟨⟨b⟩,compressed⟩
  exact ⟨b,fun graph => (Cycle.roster compressed graph).some⟩

theorem cofinal {k g : ℕ} (hk : 2 ≤ k) (gap : Mesh.Gap (k+1) g) (minimum : ℕ) :
    ∃ c : Scale, c.k = k ∧ minimum ≤ c.dS ∧
      ∃ m : Compiler c, Nonempty m.Loop ∧ c.Trip := by
  have late : Scale.Large k (fun c => minimum ≤ c.dS) := by
    refine Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ =>
      Filter.Eventually.of_forall fun _ => (Filter.eventually_ge_atTop minimum).mono ?_
    rintro _ h c _ _ _ _ rfl
    exact h
  obtain ⟨c,e,l,⟨m⟩⟩ := (late.and (compile hk gap)).exists_scale (by omega)
  exact ⟨c,e,l,m,⟨m.loop⟩,m.loop.trip⟩

end AtgCheck.Acceleration
