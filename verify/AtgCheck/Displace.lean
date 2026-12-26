import AtgCheck.BalancedLanes

/-! The shared affine change conjugates every translation to a translation.
No restriction on the number of graph components is needed. -/
noncomputable section
namespace AtgCheck.Repack
open Finset
open scoped BigOperators Classical
variable {V : Type}
open Walsh
variable {H I J : Type} [Field H] (M : J → H →+ Bits I) (p : Pick H J)

def slope {G L : Type} [AddCommGroup G] [AddCommGroup L] (e : G ≃+ G)
    (d : G →+ L) : (G × L) ≃+ (G × L) where
  toFun x := (e x.1,x.2+d x.1)
  invFun y := (e.symm y.1,y.2-d (e.symm y.1))
  left_inv := by
    rintro ⟨i,j⟩
    change (e.symm (e i),j+d i-d (e.symm (e i))) = (i,j)
    rw [AddEquiv.symm_apply_apply,add_sub_cancel_right]
  right_inv := by
    rintro ⟨i,j⟩
    change (e (e.symm i),j-d (e.symm i)+d (e.symm i)) = (i,j)
    rw [AddEquiv.apply_symm_apply,sub_add_cancel]
  map_add' x y := by
    apply Prod.ext
    · exact map_add e _ _
    · change x.2 + y.2 + d (x.1+y.1) = (x.2 + d x.1) + (y.2 + d y.1)
      rw [map_add,add_add_add_comm x.2 y.2]

def scale (a : Scale H) : H ≃+ H where
  toEquiv := Equiv.mulLeft₀ a.val a.property
  map_add' := mul_add a.val

def linear := slope (scale p.1) (M p.2.2)

def change : Equiv.Perm (H × Bits I) :=
  (linear M p).toEquiv.trans (Equiv.addRight (p.2.1,0))

lemma action (g : H) (l : Bits I) :
    change M p (g,l) = (send p.1 p.2.1 g,l+M p.2.2 g) := by
  change (p.1.val*g,l+M p.2.2 g)+(p.2.1,0) = _
  simp [send]

def delta (u : H × Bits I) := (change M p).symm u - (change M p).symm 0

lemma delta_eq (u) : delta M p u = (linear M p).symm u := by
  have h (x : H × Bits I) : linear M p ((change M p).symm x) + (p.2.1,0) = x :=
    (change M p).apply_symm_apply x
  apply (linear M p).injective
  rw [delta,map_sub,AddEquiv.apply_symm_apply,← add_sub_add_right_eq_sub _ _ (p.2.1,0),
    h,h,sub_zero]

theorem translate (u x) :
    change M p (x + delta M p u) = change M p x + u := by
  rw [delta_eq]
  change linear M p (x+(linear M p).symm u) + (p.2.1,0) =
    linear M p x + (p.2.1,0) + u
  rw [map_add,AddEquiv.apply_symm_apply,add_right_comm]

theorem shift (u x) :
    (change M p).symm (x+u) = (change M p).symm x + delta M p u := by
  apply (change M p).injective
  rw [translate,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end AtgCheck.Repack
