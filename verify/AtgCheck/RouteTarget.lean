import AtgCheck.RouteFamily
import AtgCheck.S16PlaneLaw

/-! The target of §17 is an OpenAI bundle with a two-port wire and
one three-port label per output. We construct its full endpoint
product, compute every entry and identify its whole-plane price. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open AtgCheck.Laurent
open scoped Matrix
variable {M N Y R : Type} {w t : ℝ}
open AtgCheck.Circuit
variable {V : Type}
open TensorRate.Copy

structure Labels (I : Type) where
  shared : Type
  alphabet : I → Type
  [finiteShared : Fintype shared]
  [nonemptyShared : Nonempty shared]
  [finite : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]
  pos : I → ℝ

attribute [instance] Labels.finiteShared Labels.nonemptyShared Labels.finite Labels.nonempty

namespace Labels
variable [Fintype I] (F : Labels I)

def side (b : Bool) := if b then goal else origin
def ports : Option I → Type
  | none => Bool
  | some _ => Option Bool

def symbols : Option I → Type
  | none => F.shared
  | some i => F.alphabet i

def site (η : ℝ) : ∀ i : Option I, ports i → Plane
  | none, b => side b
  | some i, none => line η (F.pos i)
  | some _, some b => side b

def bundle (η : ℝ) : Bundle Plane where
  J := Option I
  P := ports
  A := F.symbols
  loc := F.site η
  finP i := by cases i <;> simp only [ports] <;> infer_instance
  neP i := by cases i <;> simp only [ports] <;> infer_instance
  finA i := by cases i <;> simp only [symbols] <;> infer_instance
  neA i := by cases i <;> simp only [symbols] <;> infer_instance

abbrev String := (i : I) → F.alphabet i
abbrev Endpoint := F.shared × F.String
abbrev Entry := ∀ j : Option I, ports j → F.symbols j

def endpoint (b : Bool) (x : F.Entry) : F.Endpoint :=
  (x none b,fun i => x (some i) (some b))
def recorded (x : F.Entry) : F.String := fun i => x (some i) none

def atEntry (a b : F.Endpoint) (y : F.String) : F.Entry
  | none, false => a.1
  | none, true => b.1
  | some i, none => y i
  | some i, some false => a.2 i
  | some i, some true => b.2 i

def index : F.Endpoint × F.Endpoint × F.String ≃ F.Entry where
  toFun p := F.atEntry p.1 p.2.1 p.2.2
  invFun x := (F.endpoint false x,F.endpoint true x,F.recorded x)
  left_inv _ := rfl
  right_inv x := by
    funext i
    cases i with
    | none => exact funext fun b => by cases b <;> rfl
    | some i =>
      funext b
      change Option Bool at b
      rcases b with _|b
      · rfl
      cases b <;> rfl

lemma endpoint_local (b : Bool) (u v : F.Entry)
    (h : (F.bundle η).layout.rel (side b) u v) :
    F.endpoint b u = F.endpoint b v :=
  Prod.ext (h none b rfl) (funext fun i => h (some i) (some b) rfl)

lemma output_local (i : I) (u v : F.Entry)
    (h : (F.bundle η).layout.rel (line η (F.pos i)) u v) :
    F.recorded u i = F.recorded v i := h (some i) none rfl

lemma agrees (a b : F.Endpoint) (y : F.String) :
    (F.bundle η).Agree (F.atEntry a b y) ↔ a = b ∧ a.2 = y := by
  constructor
  · intro h
    exact ⟨Prod.ext (h none false true)
      (funext fun i => h (some i) (some false) (some true)),
      funext fun i => h (some i) (some false) none⟩
  rintro ⟨rfl,rfl⟩ i
  cases i with
  | none =>
    change ∀ j k : Bool, _
    intro j k
    cases j <;> cases k <;> rfl
  | some i =>
    change ∀ j k : Option Bool, _
    have h (j : Option Bool) : F.atEntry a a a.2 (some i) j = a.2 i := by
      cases j with
      | none => rfl
      | some j => cases j <;> rfl
    exact fun j k => (h j).trans (h k).symm

/-- Formula (17.1) in the original endpoint coordinates. -/
theorem slice (K : Type) [CommSemiring K] (a b : F.Endpoint) (y : F.String) :
    (F.bundle η).Y K (F.atEntry a b y) = if a=b ∧ a.2=y then 1 else 0 := by
  erw [Bundle.Y_apply,F.agrees]
  congr 1

lemma shared_sites : (F.bundle η).ends none = {origin,goal} := by
  apply Finset.coe_injective
  erw [Bundle.coe_ends]
  ext p
  simp only [Set.mem_range,coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨b,rfl⟩
    change Bool at b
    cases b
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨false,rfl⟩
  exact ⟨true,rfl⟩

lemma sites (i : I) : (F.bundle η).ends (some i) =
    {origin,line η (F.pos i),goal} := by
  apply Finset.coe_injective
  erw [Bundle.coe_ends]
  ext p
  simp only [Set.mem_range,coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨b,rfl⟩
    change Option Bool at b
    rcases b with _|b
    · exact .inr (.inl rfl)
    cases b
    · exact .inl rfl
    exact .inr (.inr rfl)
  rintro (rfl|rfl|rfl)
  · exact ⟨some false,rfl⟩
  · exact ⟨none,rfl⟩
  exact ⟨some true,rfl⟩

def cluster : Cluster I where
  pos := F.pos
  bits i := bits (F.alphabet i)
  nonneg _ := bits_nonneg _

theorem weight : bits F.Endpoint = bits F.shared + F.cluster.weight := by
  rw [bits_eq,Fintype.card_prod,Nat.cast_mul,Real.logb_mul (by positivity) (by positivity),
    bits_eq,Fintype.card_pi,Nat.cast_prod,Real.logb_prod _ _ (by intros; positivity)]
  simp [Cluster.weight,cluster,bits_eq]

theorem charge :
    (F.bundle η).charge W = bits F.shared + F.cluster.charge η := by
  unfold Bundle.charge
  change (∑ j : Option I, W ((F.bundle η).ends j) * bits (F.symbols j)) = _
  rw [Fintype.sum_option,F.shared_sites,W_pair,chord,one_mul]
  refine congrArg (bits F.shared + ·) (sum_congr rfl ?_)
  intro i _
  rw [F.sites,W_triangle,dist_comm goal origin,chord,mul_comm]
  rfl

theorem price : P (tensorObj (F.bundle η).layout ((F.bundle η).Y ℂ)) =
    bits F.shared + F.cluster.charge η := by
  have c := High.basics.all ℂ Plane
  obtain ⟨p,ep⟩ := c.attains (c.exists_spatial ⟨selectPrice Plane,selected_distance Plane⟩)
    (tensorObj (F.bundle η).layout ((F.bundle η).Y ℂ))
  rw [← ep,c.ideal p,F.charge]

end Labels
end AtgCheck.Route
