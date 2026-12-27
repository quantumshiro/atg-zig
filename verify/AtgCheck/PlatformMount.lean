import AtgCheck.PlatformSocketSize
import AtgCheck.PlatformSocket

/-! Produce actual report guards on the chosen board, including
padding and space for a one-table job. The output uses a direct
tape permutation. This does not require the digit to be readable. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Socket
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open OAI.NumberTheory.HeckeWeil.Flats
open StageDescent StageDescent.Series Budget Filter Finset
open scoped Classical

variable {b : Budget} {n : ℕ} {F : Type} {frame : Bundle F}
  {u : Board frame (b.controller n) ((h n)^2) (T n)} {v : ℕ}
  {a : Accelerator u.Input frame.Index v} {c : Controller frame.layout u.Input (b.controller n)}
  {j : ℤ} {B : Type} {m : ℕ}
  (r : Link.Report (fun p => Main.exponent c a p = j) m) (task : Task B frame.Index)

structure Mounted (u : Board frame (b.controller n) ((h n)^2) (T n))
    {a : Accelerator u.Input frame.Index v} {c : Controller frame.layout u.Input (b.controller n)}
    (r : Link.Report (fun p => Main.exponent c a p = j) m) (task : Task B frame.Index) where
  port : Output u
  space : task.graph.bits+(2*m+1) ≤ port.length
  owner : task.Job → Fin (T n)
  pins : ∀ q, Link.Report.Access r task space owner (port.visible q)
  charged : ∀ q (jobs : Fin (T n) → List (Link.Op u.pins)), (∑ i, (jobs i).length) ≤ 1 →
    ∀ i, let count := (((Link.Report.addresses (pins q)).fields.schedule jobs) i).length
         412*count+12 ≤ u.commands ∧ 412*count+11 ≤ u.steps

theorem mount {D : ℕ → ℕ} (bound : m ≤ rows D n) (bits : task.graph.bits = 0)
    (room : span b D n ≤ b.limit n) (bucket : span b D n ≤ u.bucket)
    (rom : cost b D n ≤ u.commands) (time : cost b D n ≤ u.steps) :
    Nonempty (Mounted u r task) := by
  let i : Fin (T n) := ⟨0,Tpos⟩
  have short : task.graph.bits+(2*m+1) ≤ span b D n := by
    have := enough b D n
    omega
  refine ⟨⟨output u i room (block b D n) bucket,short,fun _ => i,
    access u i room (block b D n) bucket r task short (fun _ => i),?_⟩⟩
  intro q jobs count worker
  have pad : Fintype.card (Link.Padding (r.channel task short (fun _ => i))) ≤ span b D n :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  have used := Nat.add_le_add (Nat.add_le_add pad (Nat.add_le_add_right bound 2)) count
  have tables := Nat.mul_le_mul_left 412 used
  apply Link.Report.fits
  · exact (Nat.add_le_add_right tables 12).trans rom
  · exact (Nat.add_le_add tables (by decide : 11 ≤ 12)).trans time

open Platform.Rig

theorem generated (b : Budget) {D : ℕ → ℕ} (slow : Slow J (fun n => D n)) :
    ∀ᶠ n in atTop, ∀ {k : ℕ} (v : Fin (b.E n) → Euc.Space k) (unit : ∀ j, ‖v j‖ = 1)
      (y : Display (board b n v unit).Input (base b n v unit).frame.Index (V n) (D n))
      (adm : b.Admits n) (r : Script (Dispatch.binary (D:=D) (u:=board b n v unit) y adm))
      q i, let p := Dispatch.binary (D:=D) (u:=board b n v unit) y adm
           Nonempty (Mounted (board b n v unit) (r.checker q (p.old i)) (p.jobs i)) := by
  filter_upwards [capacity b D slow] with n cap k v unit y adm r q i
  obtain ⟨room,bucket,_,rom,time⟩ := cap
  apply mount _ _ (D:=D) _ rfl room bucket
    (rom.trans (show Series.P b.A n ≤ Platform.Rig.rom b n from Nat.le_add_left ..)) time
  change (4*h n+2+(4*h n+2))+1+y.a.bits+1 ≤ rows D n
  have := y.short
  unfold rows
  omega

end AtgCheck.Feedback.Bridge.Socket
