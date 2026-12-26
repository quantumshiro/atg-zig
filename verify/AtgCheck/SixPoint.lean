import OAI.NumberTheory.HeckeWeil.T.Exact.Laws
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

/-! Six points, §10. The two comparison points on CD have
parameters 6/11 and (6/11)(11/36). No flatness is used. -/
noncomputable section
namespace AtgCheck.Six
open OAI.NumberTheory.Transcendence Schanuel CAT TensorPrice
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [Space X]

def split : I := ⟨6/11,by constructor <;> norm_num⟩
def meet : I := ⟨11/36,by constructor <;> norm_num⟩
def point (C D : X) := chord C (chord C D split) meet

omit [Space X] in
private lemma link (A M P : X) :
    11/50 * dist A P^2 ≤ dist A M^2/4 + 11/6 * dist M P^2 := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle A M P) 2
  linear_combination 11/50 * h + 1/300 * sq_nonneg (3*dist A M - 22*dist M P)

lemma side (A C D M : X) :
    18/25*dist A (point C D)^2 + dist C D^2/2 ≤
    dist A C^2/2 + dist A M^2/4 + 5*dist C M^2/6 + dist D M^2 := by
  have a := cn C D split M
  rw [dist_comm M C,dist_comm M D] at a
  have b := cn C (chord C D split) meet A
  rw [dist_comm C (chord _ _ _),dist_chord_left] at b
  have h := link A M (chord C D split)
  unfold point
  dsimp only [split,meet] at a b h ⊢
  linear_combination 11/6 * a + 18/25 * b + h

theorem cat (A B C D M N : X) :
    9/25 * dist A B^2 + dist C D^2 ≤
    dist A C^2/2 + dist A M^2/4 + 5*dist C M^2/6 + dist D N^2 +
    dist B C^2/2 + dist B N^2/4 + 5*dist C N^2/6 + dist D M^2 := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle A (point C D) B) 2
  rw [dist_comm (point C D) B] at h
  linear_combination side A C D M + side B C D N + 9/25 * h +
    9/25 * sq_nonneg (dist A (point C D) - dist B (point C D))

theorem motif (A B C D M N : X) :
    dist A B^2/3 + dist C D^2 ≤ 31/16 * (
      8/31*dist A C^2 + 4/31*dist A M^2 + 40/93*dist C M^2 + 16/31*dist D N^2 +
      8/31*dist B C^2 + 4/31*dist B N^2 + 40/93*dist C N^2 + 16/31*dist D M^2) := by
  linear_combination cat A B C D M N + 2/75 * sq_nonneg (dist A B)

/-- Pulling back to six sites makes this valid even for infinite S.
Repeated labels and zero distances need no special cases. -/
theorem price {K S : Type} [Field K] (embed : K →+* ℂ)
    (p : Price K S) (A B C D M N : S) :
    p.d A B^2/3 + p.d C D^2 ≤ 31/16 * (
      8/31*p.d A C^2 + 4/31*p.d A M^2 + 40/93*p.d C M^2 + 16/31*p.d D N^2 +
      8/31*p.d B C^2 + 4/31*p.d B N^2 + 40/93*p.d C N^2 + 16/31*p.d D M^2) := by
  let := Laws.hwAssembled
  let := Cube.Geodesic.geometry embed
  let f : Fin 6 → S := ![A,B,C,D,M,N]
  obtain ⟨Y,ms,space,q,g,d,e⟩ := Cube.Geodesic.realize (p.pull f)
  have eq (i j) : dist (g i) (g j) = p.d (f i) (f j) := by
    rw [← d,← Price.d_pull,e,Price.d_pull]
  have h := motif (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
  simp only [eq] at h
  exact h

end AtgCheck.Six
