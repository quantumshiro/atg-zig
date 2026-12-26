import AtgCheck.AppTickets
import AtgCheck.AppProjection
import OAI.NumberTheory.Transcendence.TensorRate.RecessionProofs
import OAI.NumberTheory.Transcendence.TensorRate.JointConvexityProofs
import OAI.NumberTheory.Transcendence.TensorRate.ProfileSpanProofs
import OAI.NumberTheory.Transcendence.TensorRate.FlatLaw
import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth

/-! Products, shared words, multiple copies and transport of code tensors. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]

namespace Ket

variable (P : Ket E C) (Q : Ket E D)

def pair : Ket E (C × D) where
  X := P.X × Q.X
  lay := P.lay.prod Q.lay
  word t := (P.word t.1,Q.word t.2)
  inj := fun _ _ e => Prod.ext (P.inj (congrArg Prod.fst e)) (Q.inj (congrArg Prod.snd e))

lemma sees_pair (s : E) (u v : C × D) :
    (P.pair Q).sees s u v ↔ P.sees s u.1 v.1 ∧ Q.sees s u.2 v.2 := Iff.rfl

lemma pair_obj : (P.pair Q).obj K = P.obj K * Q.obj K := by
  have e : (P.pair Q).indicator K = tmul (P.indicator K) (Q.indicator K) := by
    funext z
    rcases z with ⟨x,y⟩
    have r : (x,y) ∈ Set.range (P.pair Q).word ↔ x ∈ Set.range P.word ∧ y ∈ Set.range Q.word := by
      constructor
      · rintro ⟨⟨a,b⟩,h⟩
        exact ⟨⟨a,congrArg Prod.fst h⟩,⟨b,congrArg Prod.snd h⟩⟩
      rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
      exact ⟨(a,b),rfl⟩
    change (if (x,y) ∈ Set.range (P.pair Q).word then (1:K) else 0) = _
    simp only [r,tmul,indicator,ite_mul,one_mul,zero_mul,ite_and]
  unfold obj
  rw [e]
  rfl

lemma pair_price [Nonempty C] [Nonempty D] (p : Price K E) :
    p ((P.pair Q).obj K) = p (P.obj K) + p (Q.obj K) := by
  rw [pair_obj,p.mul P.nonzero Q.nonzero]

def label (C : Type) [Finite C] [Finite J] [Nonempty J] (a : J → E) : Ket E C where
  X := J → C
  lay := Layout.shared a C
  word c _ := c
  inj := fun _ _ e => congrFun e Classical.ofNonempty

lemma sees_label [Finite C] [Finite J] [Nonempty J] (a : J → E) (s : E) (x y : C) :
    (label C a).sees s x y ↔ ∀ i, s = a i → x = y := Iff.rfl

lemma label_obj [Finite C] [Finite J] [Nonempty J] (a : J → E) :
    (label C a).obj K = (Raw.label K a C).obj := by
  have e : (label C a).indicator K = shared J C K := by
    funext v
    have r : v ∈ Set.range (label C a).word ↔ ∀ i j, v i = v j := by
      constructor
      · rintro ⟨c,rfl⟩ i j
        rfl
      exact fun h => ⟨v Classical.ofNonempty,funext fun i => h _ i⟩
    simp only [indicator,shared,r]
  unfold obj
  rw [e]
  rfl

def push {T : Type} (f : E → T) : Ket T C where
  X := P.X
  lay := P.lay.map f
  word := P.word
  inj := P.inj

lemma push_obj {T : Type} (f : E → T) : (P.push f).obj K = Obj.map f (P.obj K) := rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev move (a : E) := P.push (· + a)

omit [InnerProductSpace ℝ E] in
lemma sees_move (a s : E) (x y : C) :
    (P.move a).sees s x y ↔ ∀ t, t + a = s → P.sees t x y := Iff.rfl

lemma move_price (p : Price K E) (hp : p.d = dist) (a : E) :
    p ((P.move a).obj K) = p (P.obj K) := by
  let := Recession.holds
  exact Recession.translate p hp a (P.obj K)

def copies [Finite J] [Nonempty J] (a : J → E) : Ket E C where
  X := J → P.X
  lay := Layout.pi fun i => (P.move (a i)).lay
  word x _ := P.word x
  inj := fun _ _ e => P.inj (congrFun e Classical.ofNonempty)

omit [InnerProductSpace ℝ E] in
lemma sees_copies [Finite J] [Nonempty J] (a : J → E) (s : E) (x y : C) :
    (P.copies a).sees s x y ↔ ∀ j t, t + a j = s → P.sees t x y := Iff.rfl

end Ket

variable {I : Type} {A : I → Type} [Fintype I] [AddCommGroup C] [∀ i, AddCommGroup (A i)]
  [∀ i, Finite (A i)] (f : ∀ i, C →+ A i) (sep : Separates f) (x : I → E)

def symbols (sep : Separates f) (x : I → E) : Ket E C where
  X := ∀ i, A i
  lay := Layout.pi fun i => Layout.atom (x i) (A i)
  word c i := f i c
  inj := sep

lemma sees_symbols (s : E) (c d : C) :
    (symbols f sep x).sees s c d ↔ ∀ i, s = x i → f i c = f i d := Iff.rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (p : Price K E)

lemma width (hp : p.d = dist) [Fintype J] (a : J → E) :
    p.width a = W (univ.image a) := by
  let := PriceCorrespondence.holds
  let := Patch.of_prerequisites FlatLaw.holds
  exact Patch.width _ hp _

omit [AddCommGroup C] in
lemma label_price (hp : p.d = dist) [Fintype J] [Nonempty J] [Finite C] [Nonempty C] (a : J → E) :
    p ((Ket.label C a).obj K) = W (univ.image a) * bits C := by
  rw [Ket.label_obj,p.label,width p hp]

end AtgCheck.Abelian
