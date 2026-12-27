import AtgCheck.ZigTensorCoordinates
import AtgCheck.ZigTensorClone

/-! Coordinate-based reads and writes. A length mismatch or a
bad coordinate leaves the input heap exactly unchanged. A write
through a valid coordinate is visible at precisely one offset. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}

theorem encoded (fuel : ℕ) (f : Links K) (hd : d.Valid p h ds) (hv : h.Words v cs) :
    Binary.encode.eval p h (layout p fuel f) d.dims v = address ds cs := by
  rw [Binary.eval,hd.dims.indices,ok_bind,hv.indices,ok_bind]
  exact (Encode.correct p fuel {} ds cs).2.1.trans (hd.shape.address cs)

def GetCorrect (proc : Method Coordinates .item) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) d ds v cs,
    Tensor.Valid p h d ds → h.Words v cs →
    proc.run p fuel (layout p fuel f) (d,v,()) h = (h,address ds cs >>= h.load d.data)

theorem get_correct : GetCorrect get := by
  intro K p fuel f h d ds v cs hd hv
  rw [get,Method.run,Code.run_ret,Term.eval]
  change (h, Binary.encode.eval p h (layout p fuel f) d.dims v >>= h.load d.data) = _
  rw [encoded fuel f hd hv]

def writeResult (h : Heap K) (d : Tensor) (ds cs : List ℕ) (x : K) : Outcome K Unit :=
  invoke h (address ds cs) (fun i g => (g.put d.data i x,.ok ()))

def SetCorrect (proc : Method SetArgs .unit) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) d ds v cs (x : K),
    Tensor.Valid p h d ds → h.Words v cs →
    proc.run p fuel (layout p fuel f) (d,v,x,()) h = writeResult h d ds cs x

theorem set_correct : SetCorrect set := by
  intro K p fuel f h d ds v cs x hd hv
  rw [set,Method.run,Code.run_write,Write.eval]
  change (invoke h ((Binary.encode.eval p h (layout p fuel f) d.dims v) >>=
    fun i => .ok (d.data,i,x)) (fun (w,i,y) g => g.store w i y)).seq _ = _
  rw [encoded fuel f hd hv,writeResult]
  cases he : address ds cs with
  | error => rfl
  | ok i =>
    have ho := (hd.shape.address cs).trans he
    obtain ⟨a,rfl,_⟩ := Encode.success.mp ho
    rw [ok_bind,invoke_ok]
    change (h.store d.data (position ds cs) x).seq _ = _
    rw [Heap.store_eq hd.live (hd.bound a)]
    rfl

theorem read (fuel : ℕ) (f : Links K) (hd : d.Valid p h ds) (hv : h.Words v cs)
    (hi : Digits ds cs) :
    get.run p fuel (layout p fuel f) (d,v,()) h = (h,h.load d.data (position ds cs)) := by
  rw [get_correct p fuel f h d ds v cs hd hv,address_digits hi,ok_bind]

theorem write (fuel : ℕ) (f : Links K) (hd : d.Valid p h ds) (hv : h.Words v cs)
    (hi : Digits ds cs) (x : K) :
    set.run p fuel (layout p fuel f) (d,v,x,()) h = (h.put d.data (position ds cs) x,.ok ()) := by
  rw [set_correct p fuel f h d ds v cs x hd hv,writeResult,address_digits hi,invoke_ok]

theorem observes_write (fuel : ℕ) (f : Links K) (hd : d.Valid p h ds) (hv : h.Words v cs)
    (hi : Digits ds cs) (x : K) (hw : h.valid .element w = true) (hj : j < w.len) :
    (set.run p fuel (layout p fuel f) (d,v,x,()) h).1.load w j =
      if w.id = d.data.id ∧ w.start+j = d.data.start+position ds cs then .ok x
      else h.load w j := by
  rw [write fuel f hd hv hi]
  exact Heap.read_after_write _ _ _ _ hw hj

end Ten
end AtgCheck.Zig.Dense
