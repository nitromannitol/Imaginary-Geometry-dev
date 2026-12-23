import IGBlueprint.Lib.N79_1RulLauRng
import IGBlueprint.Lib.N79_1RulRdgFin
import IGBlueprint.Lib.N79_1RulLevTrn
import IGBlueprint.Lib.N79_1RulPstSet
import IGBlueprint.Lib.N9_3_CapBank
import IGBlueprint.Lib.N9_3_StripInterior
import IGBlueprint.Lib.N34_4PairSector
import IGBlueprint.Lib.N79_1RingUnique

/-!
# `FreeWall`: the half disks at the wall of a disk of the held line

`wall_off`: the boundary points of a disk in the open strip are read off the window off the held line. `half_in`: the chart of the disk has at each real
point a small closed half disk in the strip, whose wall is a wall of each window off the held line which contains the places near this point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulPstFrw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1RulPst
open IGBlueprint.Lib.N79_1Rul.Rai (look)
open IGBlueprint.Lib.N79_1Rul.Lau (Neat)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

theorem disk_open (hD : D ∈ I.disks A second) : IsOpen (pt ⁻¹' D.U) :=
  (chart_strip hD.2.1).1.1.1.2.1.1.preimage OnePoint.continuous_coe

/-- **A boundary point of the disk in the open strip is a wall of the window off the line.** -/
theorem wall_off (hI : I.marked) (hD : D ∈ I.disks A second) (hN : Law.Neat I A second) {w : ℂ} (hw : w ∈ I.openStrip)
    (hcl : w ∈ closure (pt ⁻¹' D.U)) (hn : w ∉ pt ⁻¹' D.U) : look I w ∉ points (off I A) := by
  intro h
  obtain ⟨hi, y, -, hs⟩ := hN.1 D hD
  set S := pt ⁻¹' D.U with hS
  have hSo : IsOpen S := disk_open hD
  have hd : DifferentiableOn ℂ (look I) I.openStrip := (N79_1PosSta.map_facts hI).1
  have hSs : S ⊆ I.openStrip := Rdg.disk_strip hD
  have hsO : IsOpen I.openStrip := (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hc : ContinuousAt (look I) w := hd.continuousOn.continuousAt (hsO.mem_nhds hw)
  have hfr : ∃ᶠ v in 𝓝 w, v ∈ S := mem_closure_iff_frequently.1 hcl
  have hseat : seat I D = look I '' S := rfl
  have h1 : look I w ∈ seat I D := by
    by_contra h2
    have h3 : IsOpen (points (off I A) \ seat I D) := by rw [hs]; exact N24_2Fin.isOpen_diff_comp (off I A).isOpen y
    obtain ⟨v, hv, hv'⟩ := (hfr.and_eventually (hc.eventually (h3.mem_nhds ⟨h, h2⟩))).exists
    exact hv'.2 ⟨v, hv, rfl⟩
  obtain ⟨u, hu, e⟩ := h1
  have hne : u ≠ w := fun h2 => hn (h2 ▸ hu)
  obtain ⟨Ou, Ow, o1, o2, m1, m2, hdis⟩ := t2_separation hne
  have h4 : IsOpen (look I '' (S ∩ Ou)) :=
    IGBlueprint.Lib.N79_1Ring.isOpen_image_of_injOn hSo (hd.mono hSs) hi (hSo.inter o1) inter_subset_left
  have h5 : look I w ∈ look I '' (S ∩ Ou) := ⟨u, ⟨hu, m1⟩, e⟩
  obtain ⟨v, hv, ⟨v', hv', e'⟩, hv2⟩ := (hfr.and_eventually ((hc.eventually (h4.mem_nhds h5)).and (o2.mem_nhds m2))).exists
  have h6 : v' = v := hi hv'.1 hv e'
  exact disjoint_left.1 hdis (h6 ▸ hv'.2) hv2

theorem pt_half {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := IGBlueprint.Lib.N9_3.pt_mem_closure_half hz

section
variable (hD : D ∈ I.disks A second) (hp : pole ∉ closure D.U)
include hD

include hp

theorem chart_ne {z : ℂ} (hz : 0 ≤ z.im) : D.chart (pt z) ≠ pole := fun h =>
  hp (h ▸ chart_image hD.2.1 ⟨_, pt_half hz, rfl⟩)

theorem pt_chart {z : ℂ} (hz : 0 ≤ z.im) : pt (localCoord D.chart z) = D.chart (pt z) := N17_2Chart.pt_value (chart_ne hD hp hz)

theorem chart_contOn : ContinuousOn (localCoord D.chart) {z : ℂ | 0 ≤ z.im} :=
  IGBlueprint.Lib.N9_3.continuousOn_value.comp ((chart_cont hD.2.1).comp OnePoint.continuous_coe.continuousOn fun _ hz => pt_half hz)
    fun _ hz => chart_ne hD hp hz

theorem chart_injOn : InjOn (localCoord D.chart) {z : ℂ | 0 ≤ z.im} := fun _ hz _ hw e =>
  OnePoint.coe_injective (chart_inj hD.2.1 (pt_half hz) (pt_half hw)
    ((pt_chart hD hp hz).symm.trans ((congrArg pt e).trans (pt_chart hD hp hw))))

theorem real_out (x : ℝ) : localCoord D.chart x ∉ pt ⁻¹' D.U ∧ localCoord D.chart x ∈ closure (pt ⁻¹' D.U) := by
  have hx : (0 : ℝ) ≤ (x : ℂ).im := by simp
  constructor
  · intro h
    have h1 : pt (localCoord D.chart x) ∈ D.U := h
    rw [pt_chart hD hp hx] at h1
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := (chart_strip hD.2.1).1.1.1.2.2.1.surjOn h1
    have hz' : 0 < z.im := hz
    have h2 := OnePoint.coe_injective (chart_inj hD.2.1 (pt_half hz'.le) (pt_half hx) e)
    rw [h2] at hz'; simp at hz'
  · have h1 : (x : ℂ) ∈ closure H := by
      show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]; exact hx
    have h2 : ContinuousWithinAt (localCoord D.chart) H x := (chart_contOn hD hp _ hx).mono fun z hz => (show 0 < z.im from hz).le
    exact h2.mem_closure h1 (Rdg.chart_conf hD).2.mapsTo

/-- **The half disk at a real point.** -/
theorem half_in (hI : I.marked) (hN : Law.Neat I A second) {W : Window} (hW : W ≤ off I A) (x : ℝ)
    (h : ∀ᶠ z in 𝓝[H] (x : ℂ), place I D z ∈ points W) :
    ∃ r, Neat r (fun z => localCoord D.chart (x + z)) ∧ Lau.Wall I W r (fun z => localCoord D.chart (x + z)) := by
  have hx : (0 : ℝ) ≤ (x : ℂ).im := by simp
  have hc := chart_contOn hD hp
  obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhdsWithin_iff.1 h
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousWithinAt_iff.1 (hc _ hx) π Real.pi_pos
  set r := min (ρ / 2) (δ / 2) with hr
  have r0 : 0 < r := by positivity
  have r1 : r < ρ := (min_le_left _ _).trans_lt (by linarith)
  have r2 : r < δ := (min_le_right _ _).trans_lt (by linarith)
  have hm : ∀ z ∈ closure (halfDisk r), 0 ≤ ((x : ℂ) + z).im ∧ ‖z‖ ≤ r := fun z hz => by
    have := IGBlueprint.Lib.N34_4.clHalf_sub hz
    refine ⟨by simpa using this.1, this.2⟩
  have hin : ∀ z ∈ halfDisk r, (x : ℂ) + z ∈ H := fun z hz => by
    show 0 < ((x : ℂ) + z).im
    have : 0 < z.im := hz.1
    simpa using this
  refine ⟨r, ⟨r0, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hc.comp (continuousOn_const.add continuousOn_id) fun z hz => (hm z hz).1
  · exact fun z hz w hw e => add_left_cancel (chart_injOn hD hp (hm z hz).1 (hm w hw).1 e)
  · exact (Rdg.chart_conf hD).1.comp ((differentiableOn_const _).add differentiableOn_id) hin
  · intro z hz w hw
    have k : ∀ z ∈ closure (halfDisk r), |(localCoord D.chart (x + z)).im - (localCoord D.chart x).im| < π := fun z hz => by
      have h3 := h2 (hm z hz).1 (by rw [dist_eq_norm, add_sub_cancel_left]; exact (hm z hz).2.trans_lt r2)
      rw [dist_eq_norm] at h3
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans_lt h3
    have a := abs_lt.1 (k z hz)
    have b := abs_lt.1 (k w hw)
    exact abs_lt.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
  · intro z hz
    refine ⟨Rdg.disk_strip hD ((Rdg.chart_conf hD).2.mapsTo (hin z hz)), ?_⟩
    refine h1 ⟨?_, hin z hz⟩
    have := (hm z (subset_closure hz)).2
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  · intro y _ hs hw
    have e : (x : ℂ) + (y : ℝ) = ((x + y : ℝ) : ℂ) := by push_cast; ring
    simp only [e] at hs hw
    obtain ⟨n1, n2⟩ := real_out hD hp (x + y)
    exact wall_off hI hD hN hs n2 n1 (hW hw)

end

end IGBlueprint.Lib.N79_1RulPstFrw
