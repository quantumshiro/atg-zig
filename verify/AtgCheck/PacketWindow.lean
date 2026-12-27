import AtgCheck.TaskContract
import AtgCheck.FeedbackTiled

/-! A marker, one bit per row and the answer slot fit in two
neighboring packets regardless of the marker's alignment. -/
namespace AtgCheck.Packets
open Tasks Finset
variable {R : Type} {t n start : ℕ}
def packet (r : ℕ → R) (t k : ℕ) (i : Fin t) := r (k*t+i.val)

def pair (x y : Fin t → R) (i : Fin (2*t)) : R :=
  if h : i.val < t then x ⟨i,h⟩ else y ⟨i.val-t,by omega⟩

lemma join (r : ℕ → R) (k : ℕ) (i : Fin (2*t)) :
    pair (packet r t k) (packet r t (k+1)) i = r (k*t+i.val) := by
  unfold pair packet
  split
  · rfl
  rw [Nat.succ_mul]
  change r (k*t+t+(i.val-t)) = _
  congr 1
  omega

def offset (start : ℕ) (ok : n ≤ t) (i : Fin n) : Fin (2*t) :=
  ⟨start%t+i.val, by have hi := i.isLt;have := Nat.mod_lt start (show 0<t by omega);omega⟩

theorem two (r : ℕ → R) (start : ℕ) (ok : n ≤ t) (i : Fin n) :
    pair (packet r t (start/t)) (packet r t (start/t+1)) (offset start ok i) =
      r (start+i.val) := by
  rw [join]
  change r (start/t*t + (start%t+i.val)) = _
  rw [← Nat.add_assoc,Nat.div_add_mod']

abbrev Query (t : ℕ) (k : Key) := (key.put k).length+2 ≤ t

def decode (r : ℕ → Bool) (start : ℕ) {k : Key} (ok : Query t k) :=
  List.ofFn fun i : Fin (key.put k).length =>
    pair (packet r t (start/t)) (packet r t (start/t+1))
      (offset start ok (⟨i.val+1,by omega⟩ : Fin ((key.put k).length+2)))

theorem read_key (r : ℕ → Bool) {k : Key} (ok : Query t k)
    (bits : ∀ i : Fin (key.put k).length, r (start+(i.val+1)) = (key.put k).get i) :
    decode r start ok = key.put k := by
  unfold decode
  conv => rhs;rw [←List.ofFn_get (key.put k)]
  congr 1
  funext i
  rw [two]
  exact bits i

variable {P X M T : Type} (s : Ports P X M T) (x : X → Bool) (b : M → Bool)
variable (streams : P → ℕ → Bool) (starts : P → ℕ) {keys : List Key}

def Shows (p : P) := ∀ i : Fin (key.put (s.packet x b p)).length,
    streams p (starts p+(i.val+1)) = (key.put (s.packet x b p)).get i

theorem answers (fits : ∀ p, Query t (s.packet x b p))
    (valid : ∀ p, Shows s x b streams starts p) (y : P → ℤ) :
    (∀ p, y p = (Trie.compile answer keys).scan (decode (streams p) (starts p) (fits p))) ↔
    s.checks keys x b y := by
  unfold Ports.checks Ports.trace
  exact forall_congr' fun p => by rw [read_key _ _ (valid p)]

end AtgCheck.Packets
