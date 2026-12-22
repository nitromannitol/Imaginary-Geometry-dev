import IGBlueprint.Lib.ExtWangWuLevelDil
import IGBlueprint.Lib.ExtWangWuLevelRoom
import IGBlueprint.Lib.N14_1PocketFieldTransport
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N29_1PullScale

/-! # Pullbacks of the field without a turn

At `κ = 4` no argument of the derivative enters the coordinate change: every transported field is a
plain pullback `pull m h`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint
open QuantumZipper (Hbar chiC)
open InteractingSLE InteractingSLE.Sec7
open InteractingSLE.Sec7.Lemma71N InteractingSLE.Sec7.Lemma71O InteractingSLE.Sec7.Lemma71P
open InteractingSLE.Sec7.Lemma725RefFull (dilField)
open InteractingSLE.Sec7.Lemma71K (chartField)
open InteractingSLE.Sec7.Lemma71E (shiftLift)

/-- The plain pullback of a field along a map of the half-plane. -/
def pull (m : ℂ → ℂ) (h : HField) : HField := pullAdd hWin m (fun _ => 0) h

theorem pull_congr {m m' : ℂ → ℂ} (h : EqOn m m' H) (F : HField) : pull m F = pull m' F :=
  N29_1.pullAdd_eqOn h (fun _ _ => rfl) F

theorem pull_comp {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f H) (hfi : InjOn f H)
    (hfm : MapsTo f H H) (hg : DifferentiableOn ℂ g H) (hgi : InjOn g H) (hgm : MapsTo g H H)
    (h : HField) : pull g (pull f h) = pull (f ∘ g) h := by
  have := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) hf hfi hfm
    (a := fun _ => 0) continuousOn_const hg hgi hgm (b := fun _ => 0) continuousOn_const h
  simpa only [pull, add_zero] using this

theorem pull_shift {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f H) (hfi : InjOn f H)
    (hfm : MapsTo f H H) (h : HField) (d : ℝ) : pull f (shift h d) = shift (pull f h) d := by
  have he := PlaneTurn.pullAdd_shift (U := hWin) (V := hWin) hf hfi hfm
    (g := fun _ => 0) continuousOn_const d 0
    (g' := fun _ => 0) (fun _ _ => (sub_zero _).symm) h
  simpa only [pull, sub_zero] using he

theorem chartTransport_eq_pull {c : Chart} (hc : c.IsConformal) (h : HField) :
    Chart.chartTransport hc 1 0 0 h = pull c.2.1 h := by
  have hd0 : ∀ z ∈ points hWin, deriv c.1 (c.2.1 z) * deriv c.2.1 z = 1 := by
    intro z hz
    have hfz : c.2.1 z ∈ c.dom := hc.inv_mem_dom hz
    have hd1 : DifferentiableAt ℂ c.1 (c.2.1 z) :=
      hc.differentiableOn_fwd.differentiableAt (c.dom.isOpen.mem_nhds hfz)
    have hd2 : DifferentiableAt ℂ c.2.1 z :=
      hc.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
    have hcomp := hd1.hasDerivAt.comp z hd2.hasDerivAt
    have hid : HasDerivAt (c.1 ∘ c.2.1) 1 z := by
      refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
      exact hc.2.2 w hw
    exact hcomp.unique hid
  have hP : PullAdd c.2.1 (fun _ => 0) h (Chart.chartTransport hc 1 0 0 h : HField) := by
    intro φ
    refine ⟨Chart.pushTest hc φ, ?_, fun z hz => ?_, ?_⟩
    · have h1 := Chart.tsupport_pushTest_subset hc φ
      rw [hc.coe_dom] at h1
      exact h1
    · have hfz : c.2.1 z ∈ c.dom := hc.inv_mem_dom hz
      have e0 := Chart.pushTest_apply_of_mem hc φ hfz
      have e1 : c.1 (c.2.1 z) = z := hc.2.2 z hz
      rw [e0, e1, mul_comm _ (φ z), mul_assoc, ← mul_pow, ← norm_mul, hd0 z hz, norm_one, one_pow,
        mul_one]
    · rw [Chart.chartTransport_apply']
      simp
  refine N4_1.pullAdd_unique (fun z hz h0 => ?_) hP (Classical.epsilon_spec ⟨_, hP⟩)
  have := hd0 z hz
  rw [h0, mul_zero] at this
  exact zero_ne_one this

/-- The transported field of a pocket frame. -/
theorem chartField_eq_pull {β α : ℝ≥0 → ℂ} {C : Set ℂ} {c : Chart} {Ψ : ℂ → ℂ} {a b : ℝ}
    (hc : c.IsConformal) (hF : IsPocketFrame β α C c Ψ a b) (h : HField) :
    chartField (shiftLift c 0) 0 (chiC 4) h = pull (land c) h := by
  have hc' : (shiftLift c 0).IsConformal := hc
  rw [WangWu.chiC_four]
  unfold chartField
  rw [dif_pos hc', chartTransport_eq_pull hc' h]
  exact pull_congr (fun z hz => (land_eqOn hF hz).symm) h

theorem dilField_eq_pull {k : ℝ} (hk : 0 < k) (h : HField) :
    dilField hk h = pull (fun z => z / k) h := by
  have := chartTransport_eq_pull (Chart.isConformal_dilation hk) h
  rw [show (Chart.dilation k).2.1 = fun z : ℂ => z / (k : ℂ) from rfl] at this
  rw [← this]
  ext φ
  rw [Chart.chartTransport_apply', InteractingSLE.Sec7.Lemma725RefFull.dilField_apply]
  simp

theorem inPocket_eq_pull (p : Pocket) (h : HField) : p.inPocket 4 h = pull (localCoord p.chart) h := by
  have hc4 : chi 4 = 0 := WangWu.chiC_four
  unfold Pocket.inPocket coordField pull
  rw [hc4]
  simp

end IGBlueprint.Lib.ExtWangWuLevel
