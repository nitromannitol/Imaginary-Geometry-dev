import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N3_2PasteRun
import IGBlueprint.Lib.N3_2Thin
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N17_2Step

/-! The countable pasting defines a simple curve. Its first-time
parameter preserves the order of the component intervals. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open N4_3Rep N4_5B
local notation "I" => unitInterval

variable {c : Curve} (hc : Free c) {Y : Disks c → Curve} (hY : ∀ i, Piece c i (Y i))

include hY in
theorem paste_in {p : Pocket} (hp : p.ofChord c) (hs : p.side = .left) :
    MapsTo (pasteRun hc Y) (Icc p.first p.last) (closure (onSphere p.dom)) := by
  intro x hx
  rw [paste_closed hc hY hp hs hx]
  exact (hY (diskOf hp hs)).2.2.2 ⟨_,(time_bij hp).1 hx,rfl⟩

include hY in
theorem paste_cont : ContinuousOn (pasteRun hc Y) I := by
  refine continuous_pieces hc (paste_contact hc) ?_ (fun _ => paste_in hc hY)
  intro p hp hs
  apply ContinuousOn.congr _ (paste_closed hc hY hp hs)
  exact ((N17_2Window.continuous_run _).comp
    ((continuous_id.sub continuous_const).div_const _)).continuousOn

include hY in
theorem paste_inj : InjOn (pasteRun hc Y) I := by
  refine pieces_inj hc (paste_contact hc) ?_ (fun _ => paste_in hc hY)
  intro p hp hs x hx y hy e
  rw [paste_closed hc hY hp hs hx,paste_closed hc hY hp hs hy] at e
  have h := time_bij hp
  exact h.2.1 hx hy ((hY (diskOf hp hs)).1 (h.1 hx) (h.1 hy) e)

def pasteRaw : RawCurve :=
  ⟨fun t => pasteRun hc Y t,(paste_cont hc hY).restrict⟩

theorem raw_inj : Function.Injective (pasteRaw hc hY) := fun _ _ e =>
  Subtype.ext (paste_inj hc hY (Subtype.property _) (Subtype.property _) e)

def pastedPath := Curve.ofRaw (pasteRaw hc hY)

theorem pasted_simple : (pastedPath hc hY).Simple := simple_ofRaw (raw_inj hc hY)

theorem pasted_trace : (pastedPath hc hY).trace = pasteRun hc Y '' I := by
  rw [pastedPath,N15_3G1Cut.trace_ofRaw]
  exact Set.ext fun _ => ⟨fun ⟨t,ht⟩ => ⟨t,t.2,ht⟩,fun ⟨t,ht,he⟩ => ⟨⟨t,ht⟩,he⟩⟩

theorem pasted_first {t : ℝ} (ht : t ∈ I) :
    (pastedPath hc hY).firstTime {pasteRun hc Y t} = Phi (pasteRaw hc hY) ⟨t,ht⟩ := by
  have hm : pasteRun hc Y t ∈ (pastedPath hc hY).trace :=
    (pasted_trace hc hY).symm ▸ mem_image_of_mem _ ht
  obtain ⟨hu,he⟩ := N17_2Step.firstTime_spec hm
  exact pasted_simple hc hY hu (Phi (pasteRaw hc hY) ⟨t,ht⟩).2
    (he.trans (run_Phi (raw_inj hc hY) ⟨t,ht⟩).symm)

theorem pasted_precedes {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    (pastedPath hc hY).precedes (pasteRun hc Y s) (pasteRun hc Y t) := by
  rw [Curve.precedes,pasted_trace,pasted_first hc hY hs,pasted_first hc hY ht]
  exact ⟨mem_image_of_mem _ hs,mem_image_of_mem _ ht,Phi_mono _ (show (⟨s,hs⟩ : I) ≤ ⟨t,ht⟩ from hst)⟩

end IGBlueprint.Lib.N3_2
