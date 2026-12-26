import AtgCheck.RouteAllowance

/-! Turn a list of digit instructions into an actual family of
basis changes and matrices for the rank-and-limit proof. -/
noncomputable section
namespace AtgCheck.Route
open scoped Classical
open Finset Radix Event
variable {I M A X V : Type} {D : I → Radix}
variable {J : Type} {R : J → Radix} {s : ℝ}

/-- One pass encodes a group of labels. The other memory factors
form the auxiliary space A for this pass. -/
structure Pass (R : J → Radix) (A I M V X : Type) where
  initial : A → States R
  step : Event I M V X → Channel R A

namespace Pass

variable (P : Pass R A I M V X) (E : Decomposition R M A)
variable {es : Schedule I M V X}

def previous : Schedule I M V X → A → States R
  | [] => P.initial
  | e :: _ => (P.step e).right

def chain : Schedule I M V X → Prop
  | [] => True
  | e :: rest => (P.step e).left = P.previous rest ∧ chain rest

def Untouched (es : Schedule I M V X) :=
  ∀ e ∈ es, ∀ x i j, (E i).2 = (E j).2 → e.seen x i = e.seen x j

variable [Fintype J] [Fintype M]

def basis (t : ℂ) : Decode I M V X where
  initial := (Channel.code E P.initial).basis t
  before e := (Channel.code E (P.step e).left).basis t
  after e := (Channel.code E (P.step e).right).basis t

def raw (t : ℂ) : Rules I M V X := fun e => (P.step e).raw E t
def goal : Rules I M V X := fun e => (P.step e).actual E
def lift : Lift I M V X where
  basis := P.basis E
  raw := P.raw E
  bad e := (P.step e).errors E

lemma compatible (h : P.chain es) (seen : Untouched E es) (t : ℂ) :
    (P.basis E t).Compatible es := by
  induction es with
  | nil => trivial
  | cons e rest ih =>
    obtain ⟨link,tail⟩ := h
    refine ⟨?_,?_,ih tail (fun r hr => seen r (List.mem_cons_of_mem _ hr))⟩
    · change (Channel.code E (P.step e).left).basis t = _
      rw [link]
      cases rest <;> rfl
    apply Encoding.keeps
    intro x i
    exact seen _ List.mem_cons_self x _ _ (by rw [Channel.reindex])

variable [Fintype A]

/-- No per-column limiting or correction-rank facts remain to verify
after checking the schedule, copied factors and scalar sizes. -/
theorem works (h : P.chain es) (seen : Untouched E es)
    (small : ∀ e ∈ es, ∀ a, ((P.step e).trial a).Sparse s) :
    (P.lift E).Works (P.goal E) s es := by
  refine ⟨fun t _ => P.compatible E h seen t,
    fun e he => (P.step e).size E (small _ he),?_⟩
  intro e _ i j ok
  exact (P.step e).limit E i j (fun bad => ok (mem_filter.mpr ⟨mem_univ _,bad⟩))

theorem smooth {a e J₀ p : ℕ}
    (h : P.chain es) (seen : Untouched E es)
    (chosen : ∀ i, Chosen (J₀^p) (J₀^radices a e) (R i))
    (hj : (3:ℝ) ≤ J₀) (hs : 1 ≤ s) (polynomial : s ≤ (J₀:ℝ)^e)
    (size : (Fintype.card J:ℝ) ≤ (J₀:ℝ)^a)
    (short : ∀ u ∈ es, ∀ y i, (((P.step u).trial y i).count.natAbs:ℝ) ≤ s^5+2) :
    (P.lift E).Works (P.goal E) s es :=
  P.works E h seen fun u hu y =>
    Trial.chosen _ chosen hj hs polynomial size (short u hu y)

end Pass
end AtgCheck.Route
