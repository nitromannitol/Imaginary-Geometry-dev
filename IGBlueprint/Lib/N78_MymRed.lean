import IGBlueprint.Lib.N78_MymImg
import IGBlueprint.Lib.N78_MxhCht

/-!
# Node 78.1, `FitStep`: the reading of the chart of a chamber

`fit_read`: after a dilation the chart of the chamber is read as the chart of the lens after the chart of the seat.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mym
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N78_Mok (full)
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N77_5Second (Triple Span gap)
open IGBlueprint.Lib.N78_Mxh (Rd)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open SupercriticalConformalCovariance (IsConformalBijection)

attribute [-instance] IGBlueprint.curveTopology

variable {P Q : Passage} {I : AnnularCut} {A B : Curve} {second : Bool} {D D₀ : Chamber} {Φ : ℂ → ℂ} {β : ℝ → ℂ} {θ : ℝ → ℝ} {dm : Set ℝ} {y : ℝ → ℝ} {τ ue ul u₀ : ℝ}

theorem exp_closure {l : Lens} (T : Triple P Q (P.translate 1)) (hl : l.incident P (P.translate 1)) : ContinuousOn expPacked (closure l.room) := by
  refine (N34_3.continuousOn_expPacked_gap (closure (gap P (P.translate 1)))).mono
    (Subset.trans (closure_mono (image_mono ?_)) (N34_3.closure_packed_gap (N77_5Second.pl T.ha) (N77_5Second.pl T.hc)))
  obtain ⟨x, -, e⟩ := hl.2.1
  rw [e]; exact connectedComponentIn_subset _ _

/-- The chart of a chamber at a mark. -/
theorem chart_lim (hD : D ∈ I.disks A second) {F : Filter ℂ} {q : Sph} (hq : q ∈ closure half)
    (hF : Tendsto pt F (𝓝[half] q)) {w : ℂ} (e : D.chart q = pt w) : Tendsto (localCoord D.chart) F (𝓝[cel D] w) := by
  have hc := (N79_1Rul.chart_strip hD.2.1).1.1
  have h1 : Tendsto (fun z => D.chart (pt z)) F (𝓝 (pt w)) := by
    rw [← e]
    exact (hc.2 q hq).tendsto.comp (hF.mono_right (nhdsWithin_mono _ subset_closure))
  have hF2 : ∀ᶠ z in F, pt z ∈ half := hF.eventually eventually_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hF2.mono fun z hz => ?_⟩
  · exact ((N78_FlfFin.value_at (OnePoint.coe_ne_infty w)).tendsto.comp h1)
  · obtain ⟨v, hv, ev⟩ := N79_1RulMov.disk_sub hD (hc.1.2.2.1.mapsTo hz)
    show pt (value (D.chart (pt z))) ∈ D.U
    have := hc.1.2.2.1.mapsTo hz
    rw [← ev] at this ⊢; exact this

theorem cel_fun (hD : D ∈ I.disks A second) : IsConformalBijection (localCoord D.chart) QuantumZipper.H (cel D) := by
  have hc := (N79_1Rul.chart_strip hD.2.1).1.1
  rw [cel_eq hD] at hc
  exact N43_5Fin.conf_of_ext hc

theorem cel_val (hD : D ∈ I.disks A second) {z : ℂ} (hz : z ∈ QuantumZipper.H) : D.chart (pt z) = pt (localCoord D.chart z) := by
  obtain ⟨v, hv, ev⟩ := N79_1RulMov.disk_sub hD ((N79_1Rul.chart_strip hD.2.1).1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
  show _ = pt (value (D.chart (pt z)))
  rw [← ev]; rfl

variable (R : Rd I A B second P.pos Q.pos Φ β θ dm y τ)
include R

variable {l : Lens} {s' t' : ℝ} {σ : SphereMap} {U : Set Sph} {e₀ : Sph} {Z : Set ℂ}

/-- **The reading of the chart.** -/
theorem fit_read (hD : D ∈ full I A second) (V : Vis β D D₀ ue ul u₀) (H : Hol P Q Φ D l s' t') (hL : LiftOK l)
    (S : Seat l σ U Z e₀) (hf : Φ '' cel D = l.liftMap '' (pt ⁻¹' U)) (dl : ul ∈ dm) (hl : packed (Φ (β ul)) = l.exit)
    (he : (ue ∈ dm ∧ packed (Φ (β ue)) = e₀) ∨ (I.logPoint (β ue) = pt 0 ∧ e₀ = pt (-1))) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ closure half, I.logPoint (value (D.chart (dilation c z))) = expPacked (l.chart (σ z)) := by
  have hv := H.inc.1
  have hUH : pt ⁻¹' U ⊆ QuantumZipper.H := fun z hz => by
    obtain ⟨w, hw, e⟩ := S.sub hz
    exact OnePoint.coe_injective e ▸ hw
  have h0 : ∀ z ∈ QuantumZipper.H, z ∈ closure QuantumZipper.H \ {0} := fun z hz => ⟨subset_closure hz, fun h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz⟩
  have hc : IsConformalBijection l.liftMap (pt ⁻¹' U) (Φ '' cel D) := by
    rw [hf]; exact ⟨hL.diff.mono hUH, (hL.inj.mono fun z hz => h0 z (hUH hz)).bijOn_image⟩
  have hFine : cel D ⊆ Fine I := fun w hw => N78_FlfFin.open_fine R.marked (cel_strip hD.1 hw)
  have hpk : Continuous packed := N77_5Second.packed_openEmbedding.continuous
  have z0 : pt 0 ∈ closure half := N10_7.mem_closure_half_pt (by simp)
  have l0 : Tendsto pt (𝓝[QuantumZipper.H] 0) (𝓝[half] (pt 0)) :=
    OnePoint.continuous_coe.continuousWithinAt.tendsto_nhdsWithin (s := QuantumZipper.H) (x := (0:ℂ)) fun z hz => ⟨z, hz, rfl⟩
  have l1 : Tendsto pt (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝[half] pole) := tendsto_nhdsWithin_iff.2
    ⟨N9_3Fin.tendsto_pt_pole.mono_left inf_le_left, mem_inf_of_right (fun z hz => ⟨z, hz, rfl⟩)⟩
  have c1 := (N79_1Rul.chart_strip hD.1.2.1).1
  have near : ∀ {F : Filter ℂ} {w : ℂ}, w ∈ Fine I → Tendsto (localCoord D.chart) F (𝓝[cel D] w) →
      Tendsto (fun z => packed (Φ (localCoord D.chart z))) F (𝓝 (packed (Φ w))) := fun {F w} hw h =>
    (hpk.tendsto _).comp ((R.cont w hw).tendsto.comp (h.mono_right (nhdsWithin_mono _ hFine)))
  have m1 : Tendsto (fun z => packed (Φ (localCoord D.chart z))) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 l.exit) := by
    rw [← hl]
    exact near (R.move ul dl).1 (chart_lim hD.1 N4_5.pole_mem_closure_half l1 (c1.2.2.trans V.leave.symm))
  have q0 : Tendsto (localCoord D.chart) (𝓝[QuantumZipper.H] 0) (𝓝[cel D] (β ue)) := chart_lim hD.1 z0 l0 (c1.2.1.trans V.enter.symm)
  have m0 : Tendsto (fun z => packed (Φ (localCoord D.chart z))) (𝓝[QuantumZipper.H] 0) (𝓝 e₀) := by
    rcases he with ⟨de, e⟩ | ⟨e, e'⟩
    · rw [← e]; exact near (R.move ue de).1 q0
    · have hre : (β ue).re ∈ Icc 0 I.modulus := cel_re hD.1 ((cel_closure hD.1).1 (V.stay ue ⟨le_rfl, V.lt.le⟩))
      have h1 : Tendsto (fun z => I.logPoint (localCoord D.chart z)) (𝓝[QuantumZipper.H] 0) (𝓝 (pt 0)) := by
        rw [← e]
        exact (N78_LshFin.logPoint_cont I R.marked _ hre).tendsto.comp (q0.mono_right (nhdsWithin_mono _ fun w hw => cel_re hD.1 (subset_closure hw)))
      have h2 : Tendsto (fun z => Complex.exp (Φ (localCoord D.chart z))) (𝓝[QuantumZipper.H] 0) (𝓝 0) := by
        refine ((N78_FlfFin.value_at (OnePoint.coe_ne_infty (0:ℂ))).tendsto.comp h1).congr' (eventually_mem_nhdsWithin.mono fun z hz => ?_)
        exact (R.exp _ (hFine ((cel_fun hD.1).2.mapsTo hz))).symm
      have h3 : Tendsto (fun z => (Φ (localCoord D.chart z)).re) (𝓝[QuantumZipper.H] 0) atBot := by
        have h4 := h2.norm
        simp only [Complex.norm_exp, norm_zero] at h4
        exact Real.tendsto_exp_comp_nhds_zero.1 h4
      rw [e']
      have h5 := (OnePoint.continuous_coe.tendsto (-1 : ℂ)).comp (N29_5Fin.tendsto_pk_left h3)
      exact h5
  have hG : ContinuousOn (l.chart ∘ σ) (closure half) := hv.2.2.1.comp S.cont S.maps
  obtain ⟨a, ha, h⟩ := N78_Mxh.match_charts (P := packed) (G := l.chart ∘ σ) (cel_fun hD.1) (cel_conf R hD)
    (InteractingSLE.isConformalBijection_comp hc S.conf) hG (fun z hz => by
      show l.chart (σ (pt z)) = packed (l.liftMap (localCoord σ z))
      rw [S.val z hz]; exact E3.Msc.valid_packed hv (hUH (S.conf.2.mapsTo hz))) S.start S.finish m0 m1
  have hd := N6_5.dilation_mapsTo_closure_half (inv_pos.2 ha)
  have hU2 : ∀ q ∈ closure half, D.chart q ∈ closure D.U := fun q hq => by
    have h5 := c1.1.2.image_closure (mem_image_of_mem _ hq)
    rwa [c1.1.1.2.2.1.image_eq] at h5
  have hfar := N78_Mhg.far_pole R.marked R.ord hD.1
  have cL : ContinuousOn (fun q => I.logPoint (value (D.chart (dilation a⁻¹ q)))) (closure half) := by
    have h1 : ContinuousOn (fun q => D.chart (dilation a⁻¹ q)) (closure half) := c1.1.2.comp (N17_2Rev.continuous_dilation (inv_pos.2 ha)).continuousOn hd
    have h2 : ContinuousOn (fun q => value (D.chart (dilation a⁻¹ q))) (closure half) := fun q hq =>
      (N78_FlfFin.value_at (fun e => hfar (by rw [← e]; exact hU2 _ (hd hq)))).comp_continuousWithinAt (h1 q hq)
    refine (N78_LshFin.logPoint_cont I R.marked).comp h2 fun q hq => cel_re hD.1 ((cel_closure hD.1).1 ?_)
    rw [N78_FlfFin.pt_value fun e => hfar (by rw [← e]; exact hU2 _ (hd hq))]
    exact hU2 _ (hd hq)
  have cR : ContinuousOn (fun q => expPacked (l.chart (σ q))) (closure half) :=
    (exp_closure H.trip H.inc).comp hG fun q hq => hv.2.2.2.1.mapsTo (S.maps hq)
  refine ⟨a⁻¹, inv_pos.2 ha, ?_⟩
  refine Set.EqOn.of_subset_closure ?_ cL cR subset_closure subset_rfl
  rintro _ ⟨z, hz, rfl⟩
  have hz' : ((a⁻¹ : ℝ) : ℂ) * z ∈ QuantumZipper.H := by
    show 0 < (((a⁻¹ : ℝ) : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos (inv_pos.2 ha) hz
  have h1 := h _ hz'
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul] at h1
  have hw := hFine ((cel_fun hD.1).2.mapsTo hz')
  show I.logPoint (localCoord D.chart (((a⁻¹ : ℝ) : ℂ) * z)) = expPacked (l.chart (σ (pt z)))
  rw [S.val z hz, E3.Msc.valid_packed hv (hUH (S.conf.2.mapsTo hz)), N34_3.expPacked_packed_gap, ← N78_FlfFin.pt_value hw.2.2, ← R.exp _ hw, h1]
  rfl

end IGBlueprint.Lib.N78_Mym
