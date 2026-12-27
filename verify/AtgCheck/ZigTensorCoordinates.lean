import AtgCheck.ZigTensorModel

/-! A valid shape protects even *invalid* coordinate requests from
overflow. At each visited position the running index is below the
product of the dimensions scanned so far. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {ds cs es : List ℕ} {d e out : Tensor} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop}

def inRange : List ℕ → List ℕ → Bool
  | [], [] => true
  | d::ds, c::cs => c < d && inRange ds cs
  | _, _ => false

theorem inRange_iff : inRange ds cs = true ↔ Digits ds cs := by
  induction ds generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons => exact ⟨fun e => (nomatch e),fun e => (nomatch e)⟩
  | cons d ds ih =>
    cases cs with
    | nil => exact ⟨fun e => (nomatch e),fun e => (nomatch e)⟩
    | cons i cs =>
      rw [inRange,Bool.and_eq_true,decide_eq_true_eq,ih]
      exact ⟨fun e => .cons e.1 e.2, fun e => by cases e with | cons x y => exact ⟨x,y⟩⟩

theorem scan_invalid (positive : 0 < ds.prod) (size : Fits p ((n+1)*ds.prod))
    (same : ds.length = cs.length) (bad : ¬ Digits ds cs) :
    Encode.scan p n ds cs = .error (.err .invalidIndex) := by
  induction ds generalizing cs n with
  | nil =>
    cases cs with
    | nil => exact (bad .nil).elim
    | cons => simp at same
  | cons d ds ih =>
    cases cs with
    | nil => simp at same
    | cons i cs =>
      rw [Encode.scan,Encode.step]
      by_cases hi : i < d
      · have hp := Nat.pos_of_mul_pos_left (show 0 < d*ds.prod from positive)
        have le : n*d+i+1 ≤ (n+1)*d := by
          rw [Nat.succ_mul]
          omega
        have next : Fits p ((n*d+i+1)*ds.prod) := by
          rw [List.prod_cons,← mul_assoc] at size
          exact lt_of_le_of_lt (Nat.mul_le_mul_right _ le) size
        have bound : n*d+i < 2^p := by
          have ge := Nat.le_mul_of_pos_right (n*d+i+1) hp
          exact lt_trans (Nat.lt_of_succ_le ge) next
        rw [if_pos hi,if_pos bound,ok_bind]
        exact ih hp next (Nat.succ.inj same) (fun c => bad (.cons hi c))
      rw [if_neg hi,err_bind]

def address (ds cs : List ℕ) : Result ℕ :=
  if ds.length = cs.length then
    if inRange ds cs then .ok (position ds cs) else .error (.err .invalidIndex)
  else .error (.err .invalidShape)

theorem address_digits (a : Digits ds cs) : address ds cs = .ok (position ds cs) := by
  rw [address,if_pos a.lengths,if_pos (inRange_iff.mpr a)]

theorem Shape.address (a : Shape p ds) (cs : List ℕ) : Encode.index p ds cs = Dense.address ds cs := by
  by_cases eq : ds.length = cs.length
  · by_cases b : Digits ds cs
    · rw [address_digits b]
      exact Encode.success.mpr ⟨b,rfl,a.digit b⟩
    rw [Dense.address,if_pos eq,if_neg (mt inRange_iff.mp b),Encode.index,if_pos eq]
    exact scan_invalid a.positive (by simpa using a.size) eq b
  rw [Dense.address,if_neg eq,Encode.index,if_neg eq]

end AtgCheck.Zig.Dense
