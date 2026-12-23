import IGBlueprint.Lib.N51_1FinTreGeo
import IGBlueprint.Lib.N49_1FinTot

/-!
# Node 51.1, the step `MarkStep`

`Ck u W t`: the radial path with driver `W` is generated at the time `t`. `Gg W t` is the map of the half-plane onto the disk which sends the
pole to the tip, `kk` the chart onto the cell at `u`. `markStep`: the marked cell at the first full fusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N51_1Fin.Tre

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (norm_hd_lt roundIn_pt roundIn_pole continuousOn_roundIn)
open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem diskToHalf_pt sub_star_ne sub_star_ne' hd_dh dh_hd one_sub_ne hasDerivAt_dh)
open IGBlueprint.Lib.N49_1Fin (slit argOf_pos cis_half sq_eq sub_star_eq norm_mul_cis)
open IGBlueprint.Lib.N49_1Fin.Cu (isOpen_H)

/-- The radial path is generated at the time `t`, and the target is in the half-plane. -/
structure Ck (u : ℂ) (W : Angle) (t : ℝ≥0) : Prop where
  u : u ∈ H
  cW : Continuous W
  gen : diskGenerated W t

theorem I_mem : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp

def Gg (W : Angle) (t : ℝ≥0) (z : ℂ) : ℂ := cis (W t) * hd Complex.I z
def kk (u : ℂ) (W : Angle) (t : ℝ≥0) (z : ℂ) : ℂ := dh u (radialInv W t (Gg W t z))
/-- The map of the sphere behind `Fusion.F`. -/
def GG (W : Angle) (t : ℝ≥0) : SphereMap := atInfinity (fun z => cis (W t) * z) ∘ roundIn Complex.I
/-- The map of the sphere behind `Fusion.chart`. -/
def KK (u : ℂ) (W : Angle) (t : ℝ≥0) : SphereMap := diskToHalf u ∘ atInfinity (radialInv W t) ∘ GG W t

variable {u : ℂ} {W : Angle} {t : ℝ≥0}

theorem G_pt {z : ℂ} (hz : 0 ≤ z.im) : GG W t (pt z) = pt (Gg W t z) := by
  show atInfinity _ (roundIn Complex.I (pt z)) = _
  rw [roundIn_pt I_mem hz]; rfl

theorem G_pole : GG W t pole = cpt (W t) := by
  show atInfinity _ (roundIn Complex.I pole) = _
  rw [roundIn_pole I_mem]
  show pt (cis (W t) * 1) = _
  rw [mul_one]; rfl

theorem G_lt {z : ℂ} (hz : z ∈ H) : ‖Gg W t z‖ < 1 := by
  unfold Gg; rw [norm_mul, norm_cis, one_mul]; exact norm_hd_lt I_mem hz

theorem G_mem {z : ℂ} (hz : z ∈ H) : Gg W t z ∈ D := mem_ball_zero_iff.2 (G_lt hz)

theorem ne_starI {z : ℂ} (hz : z ∈ H) : z - star Complex.I ≠ 0 := sub_star_ne' I_mem (subset_closure hz)

theorem G_inj : InjOn (Gg W t) H := by
  intro z hz w hw e
  have := congrArg (dh Complex.I) (mul_left_cancel₀ (N49_1Fin.cis_ne _) e)
  rwa [dh_hd I_mem (ne_starI hz), dh_hd I_mem (ne_starI hw)] at this

theorem G_surj {p : ℂ} (hp : ‖p‖ < 1) : ∃ z ∈ H, Gg W t z = p := by
  have h1 : p * cis (-W t) ∈ D := mem_ball_zero_iff.2 (norm_mul_cis hp _)
  refine ⟨_, dh_mem I_mem h1, ?_⟩
  unfold Gg
  rw [hd_dh I_mem (one_sub_ne h1), mul_comm p, ← mul_assoc, N49_1Fin.cis_mul_neg, one_mul]

theorem G_deriv {z : ℂ} (hz : z ∈ H) :
    HasDerivAt (Gg W t) (cis (W t) * ((Complex.I - star Complex.I) / (z - star Complex.I) ^ 2)) z := by
  have h0 := ne_starI hz
  refine HasDerivAt.const_mul _ ?_
  refine (((hasDerivAt_id z).sub_const Complex.I).div ((hasDerivAt_id z).sub_const (star Complex.I)) h0).congr_deriv ?_
  simp only [id]; congr 1; ring

theorem G_diff : DifferentiableOn ℂ (Gg W t) H := fun _ hz => (G_deriv hz).differentiableAt.differentiableWithinAt

theorem G_coord {z : ℂ} (hz : z ∈ H) : localCoord (GG W t) z = Gg W t z := by
  show value (GG W t (pt z)) = _
  rw [G_pt (le_of_lt hz)]; rfl

theorem G_cont : ContinuousOn (GG W t) (closure half) := by
  have hm : Continuous (atInfinity fun z => cis (W t) * z) :=
    ((Homeomorph.mulLeft₀ (cis (W t)) (N49_1Fin.cis_ne _)).onePointCongr).continuous
  exact hm.comp_continuousOn (continuousOn_roundIn I_mem)

theorem G_maps : MapsTo (GG W t) (closure half) (pt '' closure D) := by
  intro x hx
  have h2 := N47_2Fin.dth_roundIn I_mem hx
  have h3 : closure disc = pt '' closure D := by
    rw [N47_2Fin.cdisc_eq, show closure D = Metric.closedBall (0:ℂ) 1 from closure_ball _ one_ne_zero]
  rw [h3] at h2
  obtain ⟨⟨q, hq, e⟩, -⟩ := h2
  refine ⟨cis (W t) * q, ?_, ?_⟩
  · rw [show closure D = Metric.closedBall (0:ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hq ⊢
    rw [norm_mul, norm_cis, one_mul]; exact hq
  · show _ = atInfinity _ (roundIn Complex.I x); rw [← e]; rfl

/-! ### The angle -/

/-- The angle behind `Fusion.arg`. -/
def ang (W : Angle) (t : ℝ≥0) (z : ℂ) : ℝ := W t - fullTurn - π/2 + 2 * (1 - localCoord (roundIn Complex.I) z).arg

theorem ang_eq {z : ℂ} (hz : z ∈ H) : ang W t z = W t - fullTurn - π/2 + 2 * (1 - hd Complex.I z).arg := by
  unfold ang
  have : localCoord (roundIn Complex.I) z = hd Complex.I z := by
    show value (roundIn Complex.I (pt z)) = _
    rw [roundIn_pt I_mem (le_of_lt hz)]; rfl
  rw [this]

theorem ang_arg {z : ℂ} (hz : z ∈ H) : ArgOf (ang W t z) (cis (W t) * ((Complex.I - star Complex.I) / (z - star Complex.I) ^ 2)) := by
  have h0 := ne_starI hz
  have h1 : (0:ℝ) < Complex.I.im := I_mem
  have h2 := sub_star_ne I_mem
  have hq := N49_1Fin.ne_one (norm_hd_lt I_mem hz)
  have e1 : 1 - hd Complex.I z = (Complex.I - star Complex.I) / (z - star Complex.I) := by unfold hd; field_simp; ring
  have e2 : (Complex.I - star Complex.I) / (z - star Complex.I) ^ 2 = (1 - hd Complex.I z) ^ 2 / (Complex.I - star Complex.I) := by
    rw [e1]; field_simp
  have e3 : cis (ang W t z) = cis (W t) * cis (2 * (1 - hd Complex.I z).arg) * (-Complex.I) := by
    rw [ang_eq hz, show W t - fullTurn - π/2 + 2 * (1 - hd Complex.I z).arg =
      (W t + 2 * (1 - hd Complex.I z).arg) + -(2*π + π/2) by unfold fullTurn; ring,
      N49_1Fin.cis_add, N49_1Fin.cis_add, N49_1Fin.cis_neg, N49_1Fin.cis_add, N49_1Fin.cis_two_pi, cis_half, one_mul, Complex.inv_I]
  have e : cis (W t) * ((Complex.I - star Complex.I) / (z - star Complex.I) ^ 2) =
      ((‖1 - hd Complex.I z‖ ^ 2 / (2 * Complex.I.im) : ℝ) : ℂ) * cis (ang W t z) := by
    rw [e2, sq_eq, sub_star_eq, e3, Complex.ofReal_div]
    have h4 : ((2 * Complex.I.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have hI := Complex.I_ne_zero
    rw [mul_div_assoc', div_eq_iff (mul_ne_zero h4 hI)]
    field_simp
    rw [Complex.I_sq]; ring
  rw [e]; exact argOf_pos (div_pos (pow_pos (norm_pos_iff.2 hq) 2) (by positivity))

theorem ang_lift : Lift H (localCoord (GG W t)) (ang W t) := by
  constructor
  · have hc : ContinuousOn (hd Complex.I) H :=
      (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) fun _ hz => ne_starI hz
    have h1 : ContinuousOn (fun z => (1 - hd Complex.I z).arg) H := fun z hz =>
      (Complex.continuousAt_arg (slit (norm_hd_lt I_mem hz))).comp_continuousWithinAt (f := fun z => 1 - hd Complex.I z)
        ((continuousOn_const.sub hc) z hz)
    exact (continuousOn_const.add (h1.const_smul (2:ℝ))).congr fun z hz => by rw [ang_eq hz]; rfl
  · intro z hz
    have h1 : localCoord (GG W t) =ᶠ[𝓝 z] Gg W t := eventually_of_mem (isOpen_H.mem_nhds hz) fun w hw => G_coord hw
    rw [h1.deriv_eq, (G_deriv hz).deriv]; exact ang_arg hz

/-! ### The chart -/

namespace Ck

variable (h : Ck u W t)
include h

theorem inv_diff : DifferentiableOn ℂ (radialInv W t) D := radialInv_differentiableOn (RadSew.contW h.cW t)

theorem inv_bij : BijOn (radialInv W t) D (radialDomain W t) := RadGen.bijOn_radialInv (RadSew.contW h.cW t)

theorem inv_lt {p : ℂ} (hp : ‖p‖ < 1) : radialInv W t p ∈ D :=
  RadSew.radialDomain_subset_D (h.inv_bij.mapsTo (mem_ball_zero_iff.2 hp))

theorem K_pt {z : ℂ} (hz : z ∈ H) : KK u W t (pt z) = pt (kk u W t z) := by
  show diskToHalf u (atInfinity _ (GG W t (pt z))) = _
  rw [G_pt (le_of_lt hz)]
  exact diskToHalf_pt fun e => one_sub_ne (h.inv_lt (G_lt hz)) (by rw [e, sub_self])

theorem k_mem {z : ℂ} (hz : z ∈ H) : kk u W t z ∈ H := dh_mem h.u (h.inv_lt (G_lt hz))

theorem k_inj : InjOn (kk u W t) H := by
  intro z hz w hw e
  have := N33_1Fin.injOn_dh h.u (h.inv_lt (G_lt hz)) (h.inv_lt (G_lt hw)) e
  exact G_inj hz hw (h.inv_bij.injOn (G_mem hz) (G_mem hw) this)

theorem k_diff : DifferentiableOn ℂ (kk u W t) H := by
  have h1 : DifferentiableOn ℂ (dh u) D := fun z hz => (hasDerivAt_dh (one_sub_ne hz)).differentiableAt.differentiableWithinAt
  exact h1.comp (h.inv_diff.comp G_diff fun z hz => G_mem hz) fun z hz => h.inv_lt (G_lt hz)

theorem K_centre : KK u W t (pt Complex.I) = pt u := by
  rw [h.K_pt I_mem]
  unfold kk Gg
  rw [show hd Complex.I Complex.I = 0 by unfold hd; rw [sub_self, zero_div], mul_zero, radialInv_zero (RadSew.contW h.cW t)]
  unfold dh; simp

theorem K_image : BijOn (KK u W t) half (diskToHalf u '' (pt '' radialDomain W t)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    show diskToHalf u (atInfinity _ (GG W t (pt z))) ∈ _
    rw [G_pt (le_of_lt hz)]
    exact ⟨_, ⟨_, h.inv_bij.mapsTo (G_mem hz), rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [h.K_pt hz, h.K_pt hw] at e
    exact congrArg pt (h.k_inj hz hw (OnePoint.coe_injective e))
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨q, hq, rfl⟩ := h.inv_bij.surjOn hp
    obtain ⟨z, hz, rfl⟩ := G_surj (W := W) (t := t) (mem_ball_zero_iff.1 hq)
    refine ⟨pt z, ⟨z, hz, rfl⟩, ?_⟩
    show diskToHalf u (atInfinity _ (GG W t (pt z))) = _
    rw [G_pt (le_of_lt hz)]; rfl

theorem K_coord {z : ℂ} (hz : z ∈ H) : localCoord (KK u W t) z = kk u W t z := by
  show value (KK u W t (pt z)) = _
  rw [h.K_pt hz]; rfl

theorem K_cont : ContinuousOn (KK u W t) (closure half) := by
  have h3 : ContinuousOn (atInfinity (radialInv W t)) (pt '' closure D) := by
    rintro _ ⟨q, hq, rfl⟩
    have := (OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (h.gen.1 q hq))
    have e : 𝓝[pt '' closure D] (pt q) = map pt (𝓝[closure D] q) := (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _).symm
    rw [ContinuousWithinAt, e, tendsto_map'_iff]
    exact this
  exact ((N59_2Fin.continuous_diskToHalf u h.u).comp_continuousOn h3).comp G_cont G_maps

theorem extended : Extended (KK u W t) half (diskToHalf u '' (pt '' radialDomain W t)) := by
  have hH := N1_2.isRegion_half
  have hc := h.K_cont.mono (subset_closure : half ⊆ closure half)
  refine ⟨⟨hH, ⟨?_, ?_⟩, h.K_image, hc, ?_⟩, h.K_cont⟩
  · have h1 : diskToHalf u '' (pt '' radialDomain W t) = pt '' (kk u W t '' H) := by
      rw [← h.K_image.image_eq, image_image]
      show KK u W t '' (pt '' H) = _
      rw [image_image]; exact image_congr fun z hz => h.K_pt hz
    rw [h1]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (SmallGammaGeodesics.CC.isOpen_image_conf isOpen_H h.k_diff h.k_inj)
  · rw [← h.K_image.image_eq]; exact hH.2.image _ hc
  · rintro z ⟨w, hw, e⟩ -
    obtain rfl : w = z := OnePoint.coe_injective e
    exact ((h.k_diff w hw).differentiableAt (isOpen_H.mem_nhds hw)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_H.mem_nhds hw) fun z hz => h.K_coord hz)

omit h in
/-- The pole is sent to the tip. -/
theorem K_pole : KK u W t pole = diskToHalf u (pt (radialTip W t)) := by
  show diskToHalf u (atInfinity _ (GG W t pole)) = _
  rw [G_pole]; rfl

end Ck

/-! ### The marked cell -/

/-- The cell and the chart of one fused target. -/
theorem fused_ck {d : Fusion} (hu : d.u ∈ H) (hR : N49_3Fin.Run d.a (Fusion.r d)) (t : ℝ≥0) : Ck d.u (Fusion.r d).W t :=
  ⟨hu, hR.gen.cont, hR.gen.gen0 t⟩

/-- **The marked cell**, for one field. -/
theorem marked_of {d : Fusion} (hu : d.u ∈ H) (hR : N49_3Fin.Run d.a (Fusion.r d)) : Fusion.marked d := by
  obtain ⟨hv, -, -⟩ := N49_3Fin.halfStep d hu hR
  have hc := fused_ck hu hR (Fusion.time d)
  have hcell : Fusion.cell d = diskToHalf d.u '' (pt '' radialDomain (Fusion.r d).W (Fusion.time d)) := by
    have h1 := (N49_1Fin.sv_cr hR.whole hu (Fusion.time d)).2.2
    refine Eq.trans ?_ h1.symm
    have h2 := N49_3Fin.cut_trace hR.whole hu (Fusion.time d)
    show connectedComponentIn (half \ (Fusion.past d).trace) (pt d.u) = _
    have h3 : (Fusion.past d).trace = N49_1Fin.Cr d.u (Fusion.r d) (Fusion.time d) := by
      refine Eq.trans h2 ?_
      exact (image_image (diskToHalf d.u) pt (radialTip (Fusion.r d).W '' Icc 0 (Fusion.time d))).symm
    rw [h3]
  refine ⟨hv, ?_, ?_, hc.K_centre, G_pole, ang_lift, fun i => ?_⟩
  · rw [hcell]; exact hc.extended
  · refine Ck.K_pole.trans ?_
    show _ = (((Fusion.r d).arc (Fusion.time d)).map (diskToHalf d.u)).finish
    rw [N6_3Fin.map_finish_of (N59_2Fin.continuous_diskToHalf d.u hu), hR.whole.arc_finish]; rfl
  · unfold Fusion.side Radial.fusionSide
    by_cases h1 : (Fusion.r d).fullFusion d.a ((Fusion.r d).firstFull d.a)
    · rw [ite_eq_left h1]
      exact h1 i
    · rw [ite_eq_right h1]
      exact (hv.2.1.1.resolve_left h1) i

/-- **The step `MarkStep`.** -/
theorem _root_.IGBlueprint.Lib.N51_1Fin.markStep : MarkStep := by
  intro h35 K w hK hw q hq
  filter_upwards [N49_3Fin.runStep (diskLaw h35) K w hK hw q hq] with g hg
  exact marked_of (d := fusedAt K w g q) hq hg

end IGBlueprint.Lib.N51_1Fin.Tre
