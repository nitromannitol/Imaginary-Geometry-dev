import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N20_0View
import IGBlueprint.Lib.N20_0Generated
import IGBlueprint.Lib.N20_0TraceRead
import IGBlueprint.Lib.N20_0WindowCover
import IGBlueprint.Lib.N21_2FinChart
import IGBlueprint.Lib.N74_1Scale
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.RadSewB
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.SphereTopology
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import IGBlueprint.Lib.N80_4GoodNull
import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N20_0
attribute [-instance] IGBlueprint.curveTopology


/-- The radial driver generates a continuous trace. -/
def DrvGen (W : Angle) : Prop := Continuous (radialTip W) ∧ ∀ t : ℝ≥0, diskGenerated W t

/-- The ray read from a driver of the plane, with no gap. -/
noncomputable def rayOf (U : ℝ → ℝ) : PlaneRay := ⟨U, fun _ => 0, exteriorTipM U⟩

/-- Part A: the generating radial drivers are a Borel condition on the driver and one more path. -/
def DriverBorel : Prop :=
  ∃ M : Set (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)), MeasurableSet M ∧
    (∀ (w : C(ℝ≥0, ℝ)) (γ : C(ℝ≥0, ℂ)), (w, γ) ∈ M → DrvGen w) ∧
    ∀ w : C(ℝ≥0, ℝ), DrvGen w → ∃ γ : C(ℝ≥0, ℂ), (w, γ) ∈ M

/-- Part B: a generating radial driver has a chordal trace in every small window. -/
def TracedFromGen : Prop :=
  ∀ (W : Angle) (T : ℝ), Continuous W → 0 < T → T ≤ π / 16 →
    (∀ r ∈ Icc (0 : ℝ) T, |W r.toNNReal - W 0| < π / 8) → DrvGen W → TracedShortWindow W T

/-- Part C: on a cut with its conformal maps, the two clauses with the ray are Borel. -/
def CutBorel : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
    (R : Set ((AnnularCut × C(ℝ, ℝ)) × Z)), MeasurableSet R ∧
    ∀ I : AnnularCut, I.outer.good → I.fill ⊆ I.outer.region → IsCompact I.fill → 0 < I.modulus →
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region → I.logPoint (I.driver*Complex.I) = I.stub.finish →
      I.force-I.driver ∈ Icc 0 fullTurn → I.fits →
      ∀ U : C(ℝ, ℝ), exteriorGenerated U →
        ((I.stub = (rayOf U).prefixTo I.time ∧ I.readsTip (rayOf U)) ↔ ∃ z, ((I, U), z) ∈ R)

/-- The radial driver of the exterior from a rational time. -/
def drvFrom (q : ℚ) (U : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
  -(U.comp ⟨fun u : ℝ≥0 => (q : ℝ) + u, continuous_const.add NNReal.continuous_coe⟩)

theorem drvFrom_coe (q : ℚ) (U : C(ℝ, ℝ)) : ⇑(drvFrom q U) = exteriorDriver U q := rfl

theorem continuous_drvFrom (q : ℚ) : Continuous (drvFrom q) :=
  (ContinuousMap.continuous_precomp _).neg

theorem readsTip_congr (I : AnnularCut) {e e' : PlaneRay} (hU : e.U = e'.U) (hη : e.η = e'.η) :
    I.readsTip e ↔ I.readsTip e' := by
  cases e
  cases e'
  subst hU hη
  rfl

theorem prefixTo_congr {e e' : PlaneRay} (hη : e.η = e'.η) (s : ℝ) : e.prefixTo s = e'.prefixTo s := by
  cases e
  cases e'
  subst hη
  rfl

theorem rayAnalytic_of_parts (hA : DriverBorel) (hB : TracedFromGen) (hC : CutBorel) : RayAnalytic := by
  obtain ⟨M, hM, hMgen, hMex⟩ := hA
  obtain ⟨Z, mZ, sZ, R, hR, hRiff⟩ := hC
  refine ⟨C(ℝ, ℝ) × (ℚ → C(ℝ≥0, ℂ)) × Z, inferInstance, inferInstance,
    {p | (∀ q : ℚ, (drvFrom q p.2.1, p.2.2.1 q) ∈ M) ∧ ((p.1, p.2.1), p.2.2.2) ∈ R}, ?_, ?_⟩
  · refine MeasurableSet.inter ?_ ?_
    · have hq : ∀ q : ℚ, Measurable fun p : AnnularCut × (C(ℝ, ℝ) × (ℚ → C(ℝ≥0, ℂ)) × Z) =>
          (drvFrom q p.2.1, p.2.2.1 q) := fun q =>
        ((continuous_drvFrom q).measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_apply q).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      change MeasurableSet {p : AnnularCut × (C(ℝ, ℝ) × (ℚ → C(ℝ≥0, ℂ)) × Z) |
        ∀ q : ℚ, (drvFrom q p.2.1, p.2.2.1 q) ∈ M}
      rw [setOf_forall]
      exact MeasurableSet.iInter fun q => hq q hM
    · exact (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))) hR)
  · intro I hg hfs hfc hm hext htip hforce hfits
    have key := hRiff I hg hfs hfc hm hext htip hforce hfits
    constructor
    · rintro ⟨e, hgen, hstub, hread⟩
      let U : C(ℝ, ℝ) := ⟨e.U, (N20_0.continuous_of_generated hgen).1⟩
      have hgU : exteriorGenerated U := exteriorGenerated_of_generated hgen
      have hη : e.η = (rayOf U).η := (exteriorTipM_eq_generated hgen).symm
      have hstub' : I.stub = (rayOf U).prefixTo I.time := hstub.trans (prefixTo_congr hη _)
      have hread' : I.readsTip (rayOf U) := (readsTip_congr I (e := e) (e' := rayOf U) rfl hη).1 hread
      obtain ⟨z, hz⟩ := (key U hgU).1 ⟨hstub', hread'⟩
      have hq : ∀ q : ℚ, ∃ γ : C(ℝ≥0, ℂ), (drvFrom q U, γ) ∈ M := fun q =>
        hMex _ (by rw [drvFrom_coe]; exact hgU q)
      choose γ hγ using hq
      exact ⟨(U, γ, z), hγ, hz⟩
    · rintro ⟨⟨U, γ, z⟩, hγ, hz⟩
      have hgU : exteriorGenerated U := by
        refine exteriorGenerated_of_rational_short_windows U.continuous fun q T hT0 hTπ hclose => ?_
        have hgen : DrvGen (exteriorDriver U q) := drvFrom_coe q U ▸ hMgen _ _ (hγ q)
        exact hB _ _ (drvFrom_coe q U ▸ (drvFrom q U).continuous) (by exact_mod_cast hT0) hTπ hclose hgen
      have hray : (rayOf U).generated :=
        generated_of_exteriorGenerated U.continuous hgU fun _ => ⟨le_rfl, by positivity⟩
      have h := (key U hgU).2 ⟨z, hz⟩
      exact ⟨rayOf U, hray, h⟩

end IGBlueprint.Piece
end Piece

section Piece

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.HydroTrack IGBlueprint.Lib.SphereRiemann
open Set Filter Topology Metric
open scoped NNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Piece

theorem contDrv (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    ContinuousOn (fun r : ℝ => w r.toNNReal) (Icc 0 (t : ℝ)) :=
  (w.continuous.comp continuous_real_toNNReal).continuousOn

/-- Projection along a σ-compact factor of the difference of two open sets is Borel. -/
theorem meas_fst_diff {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [SigmaCompactSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace (X × Y)] {A B : Set (X × Y)} (hA : IsOpen A)
    (hB : IsOpen B) : MeasurableSet (Prod.fst '' (A ∩ Bᶜ)) := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X × Y)
  obtain ⟨F, hFc, -, hFU, -⟩ := hA.exists_iUnion_isClosed
  have heq : Prod.fst '' (A ∩ Bᶜ) =
      ⋃ n : ℕ, ⋃ k : ℕ, Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) := by
    ext x
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, ⟨hpA, hpB⟩, rfl⟩
      rw [← hFU, mem_iUnion] at hpA
      obtain ⟨n, hn⟩ := hpA
      have : p.2 ∈ ⋃ k, compactCovering Y k := by rw [iUnion_compactCovering]; trivial
      obtain ⟨k, hk⟩ := mem_iUnion.1 this
      exact ⟨n, k, p, ⟨⟨hn, hpB⟩, trivial, hk⟩, rfl⟩
    · rintro ⟨n, k, p, ⟨⟨hn, hpB⟩, -⟩, rfl⟩
      exact ⟨p, ⟨hFU ▸ mem_iUnion.2 ⟨n, hn⟩, hpB⟩, rfl⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  haveI : CompactSpace (compactCovering Y k) :=
    isCompact_iff_compactSpace.1 (isCompact_compactCovering Y k)
  have hcl : IsClosed (Prod.map id Subtype.val ⁻¹' (F n ∩ Bᶜ) : Set (X × compactCovering Y k)) :=
    ((hFc n).inter hB.isClosed_compl).preimage (continuous_id.prodMap continuous_subtype_val)
  have himg : Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) =
      Prod.fst '' (Prod.map id Subtype.val ⁻¹' (F n ∩ Bᶜ) : Set (X × compactCovering Y k)) := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp, -, hk⟩, rfl⟩
      exact ⟨(p.1, ⟨p.2, hk⟩), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2.1), ⟨hp, trivial, p.2.2⟩, rfl⟩
  rw [himg]
  exact isClosedMap_fst_of_compactSpace _ hcl

theorem near_of_uniform (w : C(ℝ≥0, ℝ)) (q : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w' : C(ℝ≥0, ℝ) in 𝓝 w, ∀ s ∈ Icc (0 : ℝ) q, |w' s.toNNReal - w s.toNNReal| ≤ ε := by
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 w))) (Icc 0 q) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with w' hw' s hs
  have := hw' s.toNNReal ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this.le

/-- The growth constant of the flow on the disk of radius `ρ`. -/
noncomputable def flowK (ρ : ℝ) : ℝ := 2 / ((1 - ρ) * (1 - ρ))

theorem gron_mono {K ε x y : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hxy : x ≤ y) :
    gronwallBound 0 K ε x ≤ gronwallBound 0 K ε y := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  simp only [zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hK.le)) 1)
    (div_nonneg hε hK.le)

/-- The inverse radial map depends on the driver uniformly in the time and the point. -/
theorem inv_near (w : C(ℝ≥0, ℝ)) (T : ℝ≥0) {ρ : ℝ} (hρ : ρ < 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ w' : C(ℝ≥0, ℝ) in 𝓝 w, ∀ t ≤ T, ∀ x : ℂ, ‖x‖ ≤ ρ →
      ‖radialInv w' t x - radialInv w t x‖ < η := by
  set L : ℝ := flowK ρ with hL
  have hL0 : 0 ≤ L := div_nonneg zero_le_two (mul_self_nonneg _)
  set K : ℝ := ((Real.toNNReal (1 + L) : ℝ≥0) : ℝ) with hK
  have hK0 : 0 < K := by
    rw [hK, Real.coe_toNNReal _ (by linarith)]; linarith
  have hc : Continuous fun ε : ℝ => gronwallBound 0 K (L * ε) T := by
    have : (fun ε : ℝ => gronwallBound 0 K (L * ε) T) =
        fun ε : ℝ => L * ε / K * (Real.exp (K * T) - 1) := by
      funext ε
      rw [gronwallBound_of_K_ne_0 hK0.ne']
      simp
    rw [this]
    fun_prop
  have h0 : gronwallBound 0 K (L * 0) T = 0 := by
    rw [gronwallBound_of_K_ne_0 hK0.ne']; simp
  have : ∀ᶠ ε : ℝ in 𝓝[>] 0, gronwallBound 0 K (L * ε) T < η :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by rw [h0]; exact hη))
  obtain ⟨ε, hε, hε0⟩ := (this.and self_mem_nhdsWithin).exists
  filter_upwards [near_of_uniform w T (mem_Ioi.1 hε0)] with w' hw' t ht x hx
  have h := N20_1T.radialInv_stable (W₁ := w') (W₂ := w) (T := t) (contDrv w' t) (contDrv w t)
    hρ hx hx (ε := ε) (fun s hs => hw' s ⟨hs.1, hs.2.trans (by exact_mod_cast ht)⟩)
  rw [sub_self, norm_zero] at h
  exact lt_of_le_of_lt (h.trans (gron_mono hK0 (mul_nonneg hL0 (le_of_lt hε0))
    (by exact_mod_cast ht))) hε

theorem inv_step {W : Angle} (hW : Continuous W) (r : ℝ≥0) {ρ : ℝ} (hρ : ρ < 1) {x : ℂ}
    (hx : ‖x‖ ≤ ρ) :
    ‖radialInv W r x - x‖ ≤ ρ * ((1 + ρ) / (1 - ρ)) * r ∧ ‖radialInv W r x‖ ≤ ρ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans hx
  have hxD : x ∈ D := mem_ball_zero_iff.2 (lt_of_le_of_lt hx hρ)
  obtain ⟨⟨u, hu⟩, hmap⟩ := radialInv_spec (RadSew.contW hW r) hxD
  have hur : u r = x := by rw [← radialMap_eq hu, hmap]
  have hsol : SolOn W 0 r u := fun a ha => ⟨hu.2.1 ha, hu.2.2 a ha⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) r := ⟨le_rfl, r.coe_nonneg⟩
  have hr : (r : ℝ) ∈ Icc (0 : ℝ) r := ⟨r.coe_nonneg, le_rfl⟩
  have hn : ∀ a ∈ Icc (0 : ℝ) r, ‖u a‖ ≤ ρ := fun a ha => by
    have := hsol.norm_mono ha hr ha.2
    simp only [hur] at this
    exact this.trans hx
  refine ⟨?_, hu.1 ▸ hn 0 h0⟩
  have hb : ∀ a ∈ Icc (0 : ℝ) r, ‖radField W a (u a)‖ ≤ ρ * ((1 + ρ) / (1 - ρ)) := by
    intro a ha
    set ξ := u a * cis (-W a.toNNReal) with hξ
    have hξn : ‖ξ‖ ≤ ρ := by
      rw [hξ, norm_mul, cis, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hn a ha
    have hq : ‖radQ ξ‖ ≤ (1 + ρ) / (1 - ρ) := by
      rw [radQ, norm_div]
      have h1 : ‖1 + ξ‖ ≤ 1 + ρ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have h2 : 1 - ρ ≤ ‖1 - ξ‖ := by
        have := norm_sub_norm_le (1 : ℂ) ξ
        rw [norm_one] at this
        linarith
      exact div_le_div₀ (by linarith) h1 (by linarith) h2
    rw [radField, norm_mul]
    exact mul_le_mul (hn a ha) hq (norm_nonneg _) hρ0
  have h := (convex_Icc (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hsol a ha).2) hb h0 hr
  rw [hur, hu.1, sub_zero, Real.norm_of_nonneg r.coe_nonneg] at h
  rwa [norm_sub_rev]

theorem inv_time (w : C(ℝ≥0, ℝ)) (T : ℝ≥0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ x : ℂ, ‖x‖ ≤ ρ →
      ‖radialInv w t x - radialInv w s x‖ ≤ L * ((t : ℝ) - s) := by
  set K : ℝ := ((Real.toNNReal (1 + flowK ρ) : ℝ≥0) : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hQ : 0 ≤ ρ * ((1 + ρ) / (1 - ρ)) :=
    mul_nonneg hρ0 (div_nonneg (by linarith) (by linarith))
  refine ⟨ρ * ((1 + ρ) / (1 - ρ)) * Real.exp (K * T), mul_nonneg hQ (Real.exp_pos _).le, ?_⟩
  intro s t hst htT x hx
  obtain ⟨r, rfl⟩ : ∃ r, t = s + r := ⟨t - s, (add_tsub_cancel_of_le hst).symm⟩
  have hxD : x ∈ D := mem_ball_zero_iff.2 (lt_of_le_of_lt hx hρ)
  obtain ⟨h1, h2⟩ := inv_step (RadSew.continuous_shiftW w.continuous s) r hρ hx
  rw [RadSew.radialInv_add w.continuous hxD]
  set y := radialInv (RadSew.shiftW w s) r x
  have h := N20_1T.radialInv_stable (W₁ := w) (W₂ := w) (T := s) (contDrv w s) (contDrv w s)
    hρ h2 hx (ε := 0) (fun a _ => by simp)
  rw [mul_zero, gronwallBound_ε0] at h
  have hsT : (s : ℝ) ≤ T := by exact_mod_cast le_trans hst htT
  have he : Real.exp (K * s) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsT hK0)
  calc ‖radialInv w s y - radialInv w s x‖ ≤ ‖y - x‖ * Real.exp (K * s) := h
    _ ≤ (ρ * ((1 + ρ) / (1 - ρ)) * r) * Real.exp (K * T) :=
        mul_le_mul h1 he (Real.exp_pos _).le (mul_nonneg hQ r.coe_nonneg)
    _ = ρ * ((1 + ρ) / (1 - ρ)) * Real.exp (K * T) * (((s + r : ℝ≥0) : ℝ) - s) := by
        push_cast; ring

/-- The inverse radial map depends on driver and time jointly, uniformly in the point. -/
theorem inv_near2 (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ p : C(ℝ≥0, ℝ) × ℝ≥0 in 𝓝 (w, t), ∀ x : ℂ, ‖x‖ ≤ ρ →
      ‖radialInv p.1 p.2 x - radialInv w t x‖ < η := by
  obtain ⟨L, hL, hlip⟩ := inv_time w (t + 1) hρ0 hρ
  have h1 := inv_near w (t + 1) hρ (η := η / 2) (half_pos hη)
  have h2 : ∀ᶠ t' : ℝ≥0 in 𝓝 t, t' ≤ t + 1 ∧ ∀ x : ℂ, ‖x‖ ≤ ρ →
      ‖radialInv w t' x - radialInv w t x‖ < η / 2 := by
    have hL1 : 0 < L + 1 := by linarith
    refine Metric.eventually_nhds_iff.2 ⟨min 1 (η / 2 / (L + 1)),
      lt_min one_pos (div_pos (half_pos hη) hL1), fun t' ht' => ?_⟩
    rw [NNReal.dist_eq, lt_min_iff] at ht'
    have ht1 : t' ≤ t + 1 := by
      have := (abs_lt.1 ht'.1).2
      exact_mod_cast (show (t' : ℝ) ≤ t + 1 by linarith)
    refine ⟨ht1, fun x hx => ?_⟩
    have hsmall : L * |(t' : ℝ) - t| < η / 2 := by
      have := (lt_div_iff₀ hL1).1 ht'.2
      nlinarith [abs_nonneg ((t' : ℝ) - t)]
    refine lt_of_le_of_lt ?_ hsmall
    rcases le_total t t' with h | h
    · have := hlip t t' h ht1 x hx
      rwa [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
    · have := hlip t' t h le_self_add x hx
      rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
      exact this
  filter_upwards [prod_mem_nhds h1 h2] with ⟨w', t'⟩ ⟨a, b⟩ x hx
  have c := a t' b.1 x hx
  have d := b.2 x hx
  have := norm_sub_le_norm_sub_add_norm_sub (radialInv w' t' x) (radialInv w t' x)
    (radialInv w t x)
  change ‖radialInv w' t' x - radialInv w t x‖ < η
  linarith

theorem cont_inv {x : ℂ} (hx : x ∈ D) :
    Continuous fun p : C(ℝ≥0, ℝ) × ℝ≥0 => radialInv p.1 p.2 x := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w, t⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro η hη
  filter_upwards [inv_near2 w t (norm_nonneg x) (mem_ball_zero_iff.1 hx) hη] with p hp
  rw [dist_eq_norm]
  exact hp x le_rfl

theorem isOpen_dom :
    IsOpen {p : (C(ℝ≥0, ℝ) × ℝ≥0) × ℂ | p.2 ∈ radialDomain p.1.1 p.1.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨w, q⟩, z⟩ (hz : z ∈ radialDomain w q)
  have hbij := RadGen.bijOn_radialInv (contDrv w q)
  have hdom : ∀ (w' : C(ℝ≥0, ℝ)) (q' : ℝ≥0), radialInv w' q' '' D = radialDomain w' q' :=
    fun w' q' => (RadGen.bijOn_radialInv (contDrv w' q')).image_eq
  rw [← hdom w q] at hz
  obtain ⟨x₀, hx₀, rfl⟩ := hz
  have hx₀' : ‖x₀‖ < 1 := mem_ball_zero_iff.1 hx₀
  set r : ℝ := (1 - ‖x₀‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set ρ : ℝ := ‖x₀‖ + r with hρ
  have hρ1 : ρ < 1 := by rw [hρ, hr]; linarith
  have hsub : closedBall x₀ r ⊆ closedBall 0 ρ := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hx
    have := norm_le_norm_add_norm_sub' x x₀
    linarith
  have hsubD : closedBall x₀ r ⊆ D := hsub.trans (closedBall_subset_ball hρ1)
  set f := radialInv w q with hf
  have hfd : DifferentiableOn ℂ f D := radialInv_differentiableOn (contDrv w q)
  have hfinj : InjOn f D := hbij.injOn
  have hsph : sphere x₀ r ⊆ D := sphere_subset_closedBall.trans hsubD
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_sphere x₀ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr0.le)
    (((hfd.continuousOn.mono hsph).sub continuousOn_const).norm :
      ContinuousOn (fun x => ‖f x - f x₀‖) (sphere x₀ r))
  set ε := ‖f x₁ - f x₀‖ with hεdef
  have hε : 0 < ε := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have := hfinj (hsph hx₁) hx₀ h
    rw [this, mem_sphere, dist_self] at hx₁
    exact hr0.ne hx₁
  have hw' := inv_near2 w q (ρ := ρ) (by positivity) hρ1 (η := ε / 8) (by positivity)
  have hz' : ball (f x₀) (ε / 8) ∈ 𝓝 (f x₀) := ball_mem_nhds _ (by positivity)
  filter_upwards [prod_mem_nhds hw' hz'] with ⟨⟨w', q'⟩, z'⟩ ⟨h1, h2⟩
  change z' ∈ radialDomain w' q'
  rw [← hdom w' q']
  set g := radialInv w' q' with hg
  have hgd : DifferentiableOn ℂ g D := radialInv_differentiableOn (contDrv w' q')
  have hnear : ∀ x ∈ closedBall x₀ r, ‖g x - f x‖ < ε / 8 := fun x hx =>
    h1 x (mem_closedBall_zero_iff.1 (hsub hx))
  have hdc : DiffContOnCl ℂ g (ball x₀ r) := by
    refine DifferentiableOn.diffContOnCl (hgd.mono ?_)
    rw [closure_ball x₀ hr0.ne']
    exact hsubD
  have hbd : ∀ x ∈ sphere x₀ r, 3 * ε / 4 ≤ ‖g x - g x₀‖ := by
    intro x hx
    have a := hnear x (sphere_subset_closedBall hx)
    have b := hnear x₀ (mem_closedBall_self hr0.le)
    have c : ε ≤ ‖f x - f x₀‖ := hmin hx
    have : f x - f x₀ = (g x - g x₀) - (g x - f x) + (g x₀ - f x₀) := by ring
    have d : ‖f x - f x₀‖ ≤ ‖g x - g x₀‖ + ‖g x - f x‖ + ‖g x₀ - f x₀‖ := by
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  have hne : ∃ᶠ x in 𝓝 x₀, g x ≠ g x₀ := by
    have hinj := (RadGen.bijOn_radialInv (contDrv w' q')).injOn
    have : ∀ᶠ x in 𝓝[≠] x₀, g x ≠ g x₀ := by
      filter_upwards [nhdsWithin_le_nhds (RadGen.isOpen_D.mem_nhds hx₀), self_mem_nhdsWithin]
        with x hx hxne h
      exact hxne (hinj hx hx₀ h)
    exact this.frequently.filter_mono nhdsWithin_le_nhds
  have hcover := hdc.ball_subset_image_closedBall hr0 hbd hne
  refine image_mono hsubD (hcover ?_)
  rw [mem_ball, dist_eq_norm]
  have b := hnear x₀ (mem_closedBall_self hr0.le)
  have c : ‖z' - f x₀‖ < ε / 8 := by rwa [mem_ball, dist_eq_norm] at h2
  have : z' - g x₀ = (z' - f x₀) - (g x₀ - f x₀) := by ring
  have d : ‖z' - g x₀‖ ≤ ‖z' - f x₀‖ + ‖g x₀ - f x₀‖ := this ▸ norm_sub_le _ _
  linarith

theorem isOpen_comp :
    IsOpen {p : (C(ℝ≥0, ℂ) × ℝ≥0) × ℂ |
      p.2 ∈ connectedComponentIn (D \ p.1.1 '' Icc 0 p.1.2) 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨γ, q⟩, z⟩ (hz : z ∈ connectedComponentIn (D \ γ '' Icc 0 q) 0)
  have hTc : IsClosed (γ '' Icc 0 q) := (isCompact_Icc.image γ.continuous).isClosed
  set V := connectedComponentIn (D \ γ '' Icc 0 q) 0 with hV
  have hVo : IsOpen V := (RadGen.isOpen_D.sdiff hTc).connectedComponentIn
  have h0 : (0 : ℂ) ∈ D \ γ '' Icc 0 q := connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩
  have h0V : (0 : ℂ) ∈ V := mem_connectedComponentIn h0
  have hVc : IsConnected V := ⟨⟨0, h0V⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hVo z hz
  have hj := (hVo.isConnected_iff_isPathConnected.1 hVc).joinedIn 0 h0V z hz
  set K := range hj.somePath ∪ closedBall z (r / 2) with hK
  have hKc : IsCompact K :=
    (isCompact_range hj.somePath.continuous).union (isCompact_closedBall _ _)
  have hKV : K ⊆ V := by
    refine union_subset (range_subset_iff.2 hj.somePath_mem) ?_
    exact (closedBall_subset_ball (by linarith)).trans hrV
  have hKpre : IsPreconnected K := by
    refine IsPreconnected.union z ?_ (mem_closedBall_self (by positivity))
      (isPreconnected_range hj.somePath.continuous) (convex_closedBall _ _).isPreconnected
    exact ⟨1, hj.somePath.target⟩
  have h0K : (0 : ℂ) ∈ K := Or.inl ⟨0, hj.somePath.source⟩
  have hdisj : Disjoint K (γ '' Icc 0 q) :=
    disjoint_left.2 fun x hx hx' => (connectedComponentIn_subset _ _ (hKV hx)).2 hx'
  obtain ⟨δ, hδ, hsep⟩ := hdisj.exists_thickenings hKc hTc
  have hγ : ∀ᶠ γ' : C(ℝ≥0, ℂ) in 𝓝 γ, ∀ s ∈ Icc 0 (q + 1), dist (γ s) (γ' s) < δ / 2 := by
    have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
      (tendsto_id (x := 𝓝 γ))) (Icc 0 (q + 1)) isCompact_Icc
    exact Metric.tendstoUniformlyOn_iff.1 h (δ / 2) (half_pos hδ)
  obtain ⟨τ, hτ, hτγ⟩ := Metric.continuousAt_iff.1 (γ.continuous.continuousAt (x := q))
    (δ / 2) (half_pos hδ)
  have hq' : ball q (min τ 1) ∈ 𝓝 q := ball_mem_nhds _ (lt_min hτ one_pos)
  have hz' : ball z (r / 2) ∈ 𝓝 z := ball_mem_nhds _ (by positivity)
  filter_upwards [prod_mem_nhds (prod_mem_nhds hγ hq') hz'] with ⟨⟨γ', q'⟩, z'⟩ ⟨⟨h1, h3⟩, h2⟩
  change z' ∈ connectedComponentIn (D \ γ' '' Icc 0 q') 0
  rw [mem_ball, lt_min_iff] at h3
  have hq1 : q' ≤ q + 1 := by
    have := h3.2
    rw [NNReal.dist_eq] at this
    have := (abs_lt.1 this).2
    exact_mod_cast (show (q' : ℝ) ≤ q + 1 by linarith)
  have hKsub : K ⊆ D \ γ' '' Icc 0 q' := by
    intro x hx
    refine ⟨(connectedComponentIn_subset _ _ (hKV hx)).1, ?_⟩
    rintro ⟨s, hs, rfl⟩
    refine disjoint_left.1 hsep (self_subset_thickening hδ K hx) ?_
    have hs1 := h1 s ⟨hs.1, hs.2.trans hq1⟩
    rcases le_total s q with hsq | hsq
    · exact mem_thickening_iff.2 ⟨γ s, mem_image_of_mem _ ⟨hs.1, hsq⟩,
        by rw [dist_comm]; linarith⟩
    · have hsτ : dist s q < τ := by
        refine lt_of_le_of_lt ?_ h3.1
        rw [NNReal.dist_eq, NNReal.dist_eq,
          abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hsq))]
        exact le_trans (sub_le_sub_right (NNReal.coe_le_coe.2 hs.2) _) (le_abs_self _)
      have hs2 := hτγ hsτ
      refine mem_thickening_iff.2 ⟨γ q, mem_image_of_mem _ ⟨bot_le, le_rfl⟩, ?_⟩
      have := dist_triangle (γ' s) (γ s) (γ q)
      rw [dist_comm (γ' s) (γ s)] at this
      linarith
  exact hKpre.subset_connectedComponentIn h0K hKsub (Or.inr (ball_subset_closedBall h2))

theorem exists_later (t : ℝ≥0) {P : ℝ≥0 → Prop} (h : ∀ᶠ s in 𝓝 t, P s) :
    ∃ q : ℚ, t < Real.toNNReal q ∧ P (Real.toNNReal q) := by
  have hc : Tendsto Real.toNNReal (𝓝 (t : ℝ)) (𝓝 t) := by
    have := continuous_real_toNNReal.tendsto (t : ℝ)
    rwa [Real.toNNReal_coe] at this
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 (hc.eventually h)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (t : ℝ) < t + δ by linarith)
  refine ⟨q, Real.lt_toNNReal_iff_coe_lt.2 h1, hP ?_⟩
  rw [Real.dist_eq, abs_of_pos (by linarith)]
  linarith

theorem dom_eq (w : C(ℝ≥0, ℝ)) (γ : C(ℝ≥0, ℂ))
    (h : ∀ q : ℚ, ∀ z : ℂ, z ∈ radialDomain w (Real.toNNReal q) ↔
      z ∈ connectedComponentIn (D \ γ '' Icc 0 (Real.toNNReal q)) 0) (t : ℝ≥0) :
    radialDomain w t = connectedComponentIn (D \ γ '' Icc 0 t) 0 := by
  ext z
  constructor
  · intro hz
    have hc : Continuous fun s : ℝ≥0 => (((w, s), z) : (C(ℝ≥0, ℝ) × ℝ≥0) × ℂ) := by fun_prop
    obtain ⟨q, hq, hzq⟩ := exists_later t (P := fun s => z ∈ radialDomain w s)
      ((isOpen_dom.preimage hc).mem_nhds hz)
    exact connectedComponentIn_mono 0 (sdiff_subset_sdiff_right
      (image_mono (Icc_subset_Icc_right hq.le))) ((h q z).1 hzq)
  · intro hz
    have hc : Continuous fun s : ℝ≥0 => (((γ, s), z) : (C(ℝ≥0, ℂ) × ℝ≥0) × ℂ) := by fun_prop
    obtain ⟨q, hq, hzq⟩ := exists_later t
      (P := fun s => z ∈ connectedComponentIn (D \ γ '' Icc 0 s) 0)
      ((isOpen_comp.preimage hc).mem_nhds hz)
    have h2 := (h q z).2 hzq
    rw [← add_tsub_cancel_of_le hq.le] at h2
    exact (RadSew.mem_radialDomain_add_iff.1 h2).1

theorem drvGen_of (w : C(ℝ≥0, ℝ)) (γ : C(ℝ≥0, ℂ))
    (hU : ∀ t : ℝ≥0, radialDomain w t = connectedComponentIn (D \ γ '' Icc 0 t) 0)
    (hcl : ∀ t : ℝ≥0, ∀ n m : ℕ, ∃ x ∈ D, ‖x - cis (w t)‖ < 1 / (n + 1) ∧
      ‖radialInv w t x - γ t‖ < 1 / (m + 1)) : DrvGen w := by
  have hcis : ∀ a : ℝ, cis a ∈ sphere (0 : ℂ) 1 := fun a => by
    rw [mem_sphere_zero_iff_norm, cis, Complex.norm_exp_ofReal_mul_I]
  have h0 : γ 0 = cis (w 0) := by
    have hid : ∀ x ∈ D, radialInv w 0 x = x := fun x hx => by
      obtain ⟨⟨u, hu⟩, hmap⟩ := radialInv_spec (contDrv w 0) hx
      have h := radialMap_eq hu
      rw [hmap, NNReal.coe_zero, hu.1] at h
      exact h.symm
    refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨x, hx, h1, h2⟩ := hcl 0 n n
    rw [hid x hx] at h2
    rw [zero_add, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (γ 0) x (cis (w 0))
    rw [norm_sub_rev (γ 0) x] at this
    linarith
  have htip : ∀ t : ℝ≥0, ContinuousOn (radialInv w t) (closure D) ∧ radialTip w t = γ t := by
    intro t
    have h0mem : (0 : ℂ) ∈ D \ γ '' Icc 0 t := connectedComponentIn_nonempty_iff.1
      ⟨0, hU t ▸ RadGen.zero_mem_radialDomain (contDrv w t)⟩
    have hR : radialDomain w t = connectedComponentIn (γ '' Icc 0 t ∪ sphere 0 1)ᶜ 0 := by
      rw [hU t]; exact connectedComponentIn_ball h0mem
    have h0C : (0 : ℂ) ∉ γ '' Icc 0 t ∪ sphere 0 1 := by
      rintro (h | h)
      · exact h0mem.2 h
      · simp at h
    have hTc := isCompact_track γ.continuous t
    have hCc : IsCompact (γ '' Icc 0 t ∪ sphere 0 1) := hTc.union (isCompact_sphere _ _)
    have hCconn : IsConnected (γ '' Icc 0 t ∪ sphere 0 1) := by
      refine IsConnected.union ⟨γ 0, mem_image_of_mem _ ⟨le_rfl, bot_le⟩, h0 ▸ hcis _⟩
        (isConnected_track γ.continuous t) (isConnected_sphere ?_ 0 zero_le_one)
      rw [Complex.rank_real_complex]
      exact_mod_cast one_lt_two
    have hlc : LocConn (γ '' Icc 0 t ∪ sphere (0 : ℂ) 1) :=
      locConn_union hTc.isClosed isClosed_sphere (locConn_track γ.continuous t)
        (@locConn_of_locallyConnectedSpace _ _ _ InteractingSLE.locallyConnectedSpace_sphere_one)
    obtain ⟨-, -, hfr⟩ := isLocallyConnected_frontier_of_peano hCc hCconn
      (locallyConnectedSpace_of_locConn hlc) h0C
    have hfr' : LocallyConnectedSpace (frontier (radialDomain w t)) := by rw [hR]; exact hfr
    have hbd : Bornology.IsBounded (radialDomain w t) := by
      refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
      rw [hU t]
      exact fun y hy => (connectedComponentIn_subset _ _ hy).1
    have hconf : SupercriticalConformalCovariance.IsConformalBijection (radialInv w t)
        (ball 0 1) (radialDomain w t) :=
      ⟨radialInv_differentiableOn (contDrv w t), RadGen.bijOn_radialInv (contDrv w t)⟩
    obtain ⟨heq, hcont, -⟩ := InteractingSLE.Sec6.continuousOn_extendFrom_ball
      (RadGen.isOpen_radialDomain (contDrv w t)) hbd hfr' hconf
    set F := extendFrom (ball (0 : ℂ) 1) (radialInv w t) with hF
    have hEq : EqOn (radialInv w t) F (closedBall 0 1) := by
      intro v hv
      by_cases hvD : v ∈ D
      · exact (heq hvD).symm
      have : NeBot (𝓝[D] v) := by
        refine mem_closure_iff_nhdsWithin_neBot.1 ?_
        rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact hv
      have hlim : Tendsto F (𝓝[D] v) (𝓝 (F v)) :=
        (hcont v hv).tendsto.mono_left (nhdsWithin_mono v ball_subset_closedBall)
      set g := fun y => Classical.epsilon fun z => z ∈ radialDomain w t ∧ radialMap w t z = y
        with hg
      have hval : radialInv w t v = limUnder (𝓝[D] v) g := by
        unfold radialInv; dsimp only; rw [if_neg hvD]
      rw [hval]
      refine Tendsto.limUnder_eq (hlim.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [heq hy]
      unfold radialInv; dsimp only; rw [if_pos hy]
    have hc : ContinuousOn (radialInv w t) (closure D) := by
      rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact hcont.congr hEq
    refine ⟨hc, ?_⟩
    change radialInv w t (cis (w t)) = γ t
    refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
    rw [zero_add]
    have hv : cis (w t) ∈ closure D := RadSew.mem_closure_D_cis _
    obtain ⟨δ, hδ, hcd⟩ := Metric.continuousWithinAt_iff.1 (hc _ hv) (ε / 2) (half_pos hε)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨x, hx, h1, h2⟩ := hcl t n m
    have h3 := hcd (subset_closure hx) (by rw [dist_eq_norm]; exact h1.trans hn)
    rw [dist_comm] at h3
    have h4 : dist (radialInv w t x) (γ t) < ε / 2 := by rw [dist_eq_norm]; exact h2.trans hm
    have := dist_triangle (radialInv w t (cis (w t))) (radialInv w t x) (γ t)
    linarith
  have hT : radialTip w = γ := funext fun t => (htip t).2
  refine ⟨hT ▸ γ.continuous, fun t => ?_⟩
  refine ⟨(htip t).1, radialInv_differentiableOn (contDrv w t),
    RadGen.bijOn_radialInv (contDrv w t), RadGen.invOn_radial (contDrv w t),
    RadGen.deriv_radialMap_zero (contDrv w t), ?_⟩
  rw [hT]
  exact hU t

attribute [local irreducible] radialInv radialDomain in
theorem driverBorel : DriverBorel := by
  set A : ℚ → Set ((C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℂ) :=
    fun q => {p | p.2 ∈ radialDomain p.1.1 (Real.toNNReal q)} with hA
  set B : ℚ → Set ((C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℂ) :=
    fun q => {p | p.2 ∈ connectedComponentIn (D \ p.1.2 '' Icc 0 (Real.toNNReal q)) 0} with hB
  set E : ℕ → ℕ → Set ((C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0) := fun n m =>
    {r | ∃ x ∈ D, ‖x - cis (r.1.1 r.2)‖ < 1 / (n + 1) ∧
      ‖radialInv r.1.1 r.2 x - r.1.2 r.2‖ < 1 / (m + 1)} with hE
  have hAo : ∀ q, IsOpen (A q) := fun q => by
    have hc : Continuous fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℂ =>
        (((p.1.1, Real.toNNReal q), p.2) : (C(ℝ≥0, ℝ) × ℝ≥0) × ℂ) := by fun_prop
    exact isOpen_dom.preimage hc
  have hBo : ∀ q, IsOpen (B q) := fun q => by
    have hc : Continuous fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℂ =>
        (((p.1.2, Real.toNNReal q), p.2) : (C(ℝ≥0, ℂ) × ℝ≥0) × ℂ) := by fun_prop
    exact isOpen_comp.preimage hc
  have hEo : ∀ n m, IsOpen (E n m) := fun n m => by
    have heq : E n m = ⋃ x ∈ D, ({r | ‖x - cis (r.1.1 r.2)‖ < 1 / (n + 1)} ∩
        {r | ‖radialInv r.1.1 r.2 x - r.1.2 r.2‖ < 1 / (m + 1)}) := by
      ext r
      simp only [hE, mem_setOf_eq, mem_iUnion, mem_inter_iff, exists_prop]
    rw [heq]
    refine isOpen_biUnion fun x hx => IsOpen.inter ?_ ?_
    · have hw : Continuous fun r : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0 => r.1.1 r.2 :=
        (continuous_fst.comp continuous_fst).eval continuous_snd
      have hc : Continuous fun r : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0 => cis (r.1.1 r.2) := by
        unfold cis; fun_prop
      exact isOpen_lt (continuous_const.sub hc).norm continuous_const
    · have hw : Continuous fun r : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0 => r.1.2 r.2 :=
        (continuous_snd.comp continuous_fst).eval continuous_snd
      have hg : Continuous fun r : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0 =>
          ((r.1.1, r.2) : C(ℝ≥0, ℝ) × ℝ≥0) :=
        (continuous_fst.comp continuous_fst).prodMk continuous_snd
      have hc := (cont_inv hx).comp hg
      exact isOpen_lt (hc.sub hw).norm continuous_const
  refine ⟨{p | (∀ q : ℚ, ∀ z, (p, z) ∈ A q ↔ (p, z) ∈ B q) ∧ ∀ t n m, (p, t) ∈ E n m},
    ?_, ?_, ?_⟩
  · have heq : {p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ) |
          (∀ q : ℚ, ∀ z, (p, z) ∈ A q ↔ (p, z) ∈ B q) ∧ ∀ t n m, (p, t) ∈ E n m} =
        (⋂ q : ℚ, (Prod.fst '' (A q ∩ (B q)ᶜ))ᶜ ∩ (Prod.fst '' (B q ∩ (A q)ᶜ))ᶜ) ∩
          ⋂ n : ℕ, ⋂ m : ℕ, (Prod.fst '' (univ ∩ (E n m)ᶜ))ᶜ := by
      ext p
      simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_image,
        univ_inter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun q => ⟨?_, ?_⟩, fun n m => ?_⟩
        · rintro ⟨⟨p', z⟩, ⟨ha, hb⟩, rfl⟩
          exact hb ((h1 q z).1 ha)
        · rintro ⟨⟨p', z⟩, ⟨hb, ha⟩, rfl⟩
          exact ha ((h1 q z).2 hb)
        · rintro ⟨⟨p', t⟩, ht, rfl⟩
          exact ht (h2 t n m)
      · rintro ⟨h1, h2⟩
        refine ⟨fun q z => ⟨fun ha => ?_, fun hb => ?_⟩, fun t n m => ?_⟩
        · by_contra hb
          exact (h1 q).1 ⟨(p, z), ⟨ha, hb⟩, rfl⟩
        · by_contra ha
          exact (h1 q).2 ⟨(p, z), ⟨hb, ha⟩, rfl⟩
        · by_contra ht
          exact h2 n m ⟨(p, t), ht, rfl⟩
    rw [heq]
    refine MeasurableSet.inter (MeasurableSet.iInter fun q => MeasurableSet.inter ?_ ?_)
      (MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => ?_)
    · exact (meas_fst_diff (hAo q) (hBo q)).compl
    · exact (meas_fst_diff (hBo q) (hAo q)).compl
    · exact (meas_fst_diff isOpen_univ (hEo n m)).compl
  · intro w γ h
    exact drvGen_of w γ (dom_eq w γ fun q z => h.1 q z) h.2
  · intro w hw
    let γ : C(ℝ≥0, ℂ) := ⟨radialTip w, hw.1⟩
    have hdom : ∀ t : ℝ≥0, radialDomain w t = connectedComponentIn (D \ γ '' Icc 0 t) 0 :=
      fun t => (hw.2 t).2.2.2.2.2
    refine ⟨γ, fun q z => ?_, fun t n m => ?_⟩
    · change z ∈ radialDomain w (Real.toNNReal q) ↔
        z ∈ connectedComponentIn (D \ γ '' Icc 0 (Real.toNNReal q)) 0
      rw [hdom]
    · have hc : ContinuousOn (radialInv w t) (closure D) := (hw.2 t).1
      have hv : cis (w t) ∈ closure D := RadSew.mem_closure_D_cis _
      have hm : (0 : ℝ) < 1 / (m + 1) := by positivity
      have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
      obtain ⟨δ, hδ, hcd⟩ := Metric.continuousWithinAt_iff.1 (hc _ hv) _ hm
      obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 hv _ (lt_min hδ hn)
      rw [dist_comm, lt_min_iff] at hd
      refine ⟨x, hx, ?_, ?_⟩
      · rw [← dist_eq_norm]; exact hd.2
      · have := hcd (subset_closure hx) hd.1
        rwa [dist_eq_norm] at this

end IGBlueprint.Piece

end Piece

section Piece

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.RadSew IGBlueprint.Lib.N20_0
open Set Filter Topology Metric
open scoped NNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Piece

theorem norm_mobInv_sub_pole {A C : ℝ} (hA : 0 < A) {p z : ℂ} (hp : ‖p‖ = 1) (hz : 0 < z.im)
    {B : ℝ} (hB : ‖z‖ ≤ B) : 2 / ((B + |C|) / A + 1) ≤ ‖mobInv A C p z - p‖ := by
  set q : ℂ := (z - C) / A with hq
  have hne : q + Complex.I ≠ 0 := q_add_I_ne hA hz
  have he : mobInv A C p z - p = p * (-(2 * Complex.I) / (q + Complex.I)) := by
    have : (q - Complex.I) / (q + Complex.I) - 1 = -(2 * Complex.I) / (q + Complex.I) := by
      field_simp
      ring
    rw [mobInv, ← hq, ← this]
    ring
  have hn : ‖mobInv A C p z - p‖ = 2 / ‖q + Complex.I‖ := by
    rw [he, norm_mul, hp, one_mul, norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_two]
  rw [hn]
  refine div_le_div_of_nonneg_left zero_le_two (norm_pos_iff.2 hne) ?_
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_I]
  refine add_le_add ?_ le_rfl
  rw [hq, norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le]
  refine div_le_div_of_nonneg_right ?_ hA.le
  refine (norm_sub_le _ _).trans (add_le_add hB ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]

theorem tracedFromGen : TracedFromGen := by
  intro W T hW hT hTπ hcl hg
  have hT0 : 0 ≤ T := hT.le
  have hW' : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 T) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨θ, hθ0, hθd⟩ := pole_exists hT0 hW' hk (W 0 - π)
  have hθb : ∀ r ∈ Icc (0 : ℝ) T, |θ r - (W 0 - π)| ≤ π / 8 := by
    intro r hr
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact (clampF_abs_le _ hk y (θ y)).trans (by norm_num : (1 : ℝ) / (1 / 2) ≤ 2)) r hr
    rw [Real.norm_eq_abs, hθ0, sub_zero] at this
    linarith [hr.2]
  have hsepk : ∀ r ∈ Icc (0 : ℝ) T, 1 / 2 ≤ Real.sin ((W r.toNNReal - θ r) / 2) := by
    intro r hr
    apply sin_ge_half
    have h1 := abs_lt.1 (hcl r hr)
    have h2 := abs_le.1 (hθb r hr)
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
  have hpole := pole_of_clamp (W := W) hθd hsepk
  have hsep : ∀ r ∈ Icc (0 : ℝ) T, Real.sin ((θ r - W r.toNNReal) / 2) ≠ 0 := by
    intro r hr
    rw [show (θ r - W r.toNNReal) / 2 = -((W r.toNNReal - θ r) / 2) by ring, Real.sin_neg]
    have := hsepk r hr
    intro h; linarith
  obtain ⟨A, C, u, hw, hA0, hC0⟩ :=
    exists_window hT0 hW' hpole hsep (A₀ := 1) one_pos (-(zc θ W 0))
  have hc0 : chordDriver A C θ W u T 0 = 0 := by
    rw [hw.chordDriver_zero, wch, hA0, hC0]; ring
  have hz : shiftW W 0 = W := funext fun r => by simp [shiftW]
  unfold TracedShortWindow
  rw [hz]
  refine ⟨θ, A, C, u, hw, hc0, ?_⟩
  have hUc : Continuous (chordDriver A C θ W u T) := hw.continuous_chordDriver
  have hA : 0 < A 0 := hw.A_pos 0 ⟨le_rfl, hT0⟩
  have hm : StrictMonoOn u (Icc 0 T) := hw.strictMonoOn_u
  have huc := hw.continuousOn_u
  have hu0 := hw.u_zero
  set p : ℂ := cis (θ 0) with hp
  have hpn : ‖p‖ = 1 := by rw [hp, cis, Complex.norm_exp_ofReal_mul_I]
  have hp0 : p ≠ 0 := by
    intro h; rw [h, norm_zero] at hpn; exact zero_ne_one hpn
  set M0 : ℂ → ℂ := mob (A 0) (C 0) p with hM0
  set M : ℂ → ℂ := mobInv (A 0) (C 0) p with hM
  set τ : ℝ → ℝ := invClock u T with hτ
  have hcont : ∀ t : ℝ≥0, ContinuousOn (radialInv W t) (closure D) := fun t => (hg.2 t).1
  have htipD : ∀ t : ℝ≥0, radialTip W t ∈ closure D := by
    intro t
    have h := ((hcont t) _ (mem_closure_D_cis (W t))).mono subset_closure
    have hmaps : MapsTo (radialInv W t) D D := fun w hw' => radialInv_mem_D hW hw'
    exact h.mem_closure (mem_closure_D_cis (W t)) hmaps
  have hne : ∀ t : ℝ≥0, (t : ℝ) ≤ T → radialTip W t ≠ p := by
    intro t ht heq
    have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
    set v := cis (W t) with hv
    have hvD : v ∈ closure D := mem_closure_D_cis _
    have hval : Tendsto (radialInv W t) (𝓝[D] v) (𝓝 p) := by
      rw [← heq]; exact ((hcont t) v hvD).mono subset_closure
    set G : ℂ → ℂ := mob (A t) (C t - wch A C θ W t) (cis (θ t)) with hG
    have hsept : Real.sin ((θ t - W (t : ℝ).toNNReal) / 2) ≠ 0 := hw.sep t htm
    have hGv : G v = 0 := by
      have hc := cay_cis hsept
      simp only [Real.toNNReal_coe] at hc
      simp only [G, mob_eq, v, hc, wch, zc, Real.toNNReal_coe]
      push_cast; ring
    have hpv : cis (θ t) - v ≠ 0 := by
      have := cis_sub_ne hsept
      simpa only [Real.toNNReal_coe] using this
    have hGc : ContinuousAt G v := continuousAt_mob _ _ hpv
    have hsmall : ∀ᶠ w in 𝓝[D] v, ‖G w‖ ≤ 1 := by
      have h := hGc.norm.tendsto
      rw [hGv, norm_zero] at h
      exact nhdsWithin_le_nhds (h.eventually (eventually_le_nhds one_pos))
    obtain ⟨K, hK⟩ := exists_norm_fwdMapInv_sub_le hUc hc0 (t := u t) (hw.u_mem htm).1
    have : NeBot (𝓝[D] v) := mem_closure_iff_nhdsWithin_neBot.1 hvD
    have hev : ∀ᶠ w in 𝓝[D] v, 2 / ((1 + K + |C 0|) / A 0 + 1) ≤ dist (radialInv W t w) p := by
      filter_upwards [hsmall, self_mem_nhdsWithin] with w hsw hwD
      have hGH : G w ∈ QuantumZipper.H := im_mob_pos (hw.A_pos t htm) (norm_cis _)
        (by simpa [D, Metric.mem_ball, dist_zero_right] using hwD)
      have hFH := QuantumZipper.RS.fwdMapInv_mem_H hUc hc0 (hw.u_mem htm).1 hGH
      rw [hw.radialInv_eq hc0 ht hwD, dist_eq_norm]
      refine norm_mobInv_sub_pole hA hpn hFH ?_
      have h1 := hK (G w) hGH
      have h2 := norm_le_norm_add_norm_sub' (QuantumZipper.fwdMapInv (chordDriver A C θ W u T) (u t) (G w))
        (G w)
      linarith
    have hK0 : 0 ≤ K := by
      have h1 := hK Complex.I (show (0 : ℝ) < Complex.I.im by simp)
      exact (norm_nonneg _).trans h1
    have hδ : (0 : ℝ) < 2 / ((1 + K + |C 0|) / A 0 + 1) := by
      have : 0 ≤ (1 + K + |C 0|) / A 0 :=
        div_nonneg (by linarith [abs_nonneg (C 0)]) hA.le
      exact div_pos two_pos (by linarith)
    have hlim := hval.dist (tendsto_const_nhds (x := p))
    rw [dist_self] at hlim
    exact absurd (ge_of_tendsto hlim hev) (not_le.2 hδ)
  have hτ0 : τ 0 = 0 := by
    have h := invClock_clock hT0 huc hm hu0 (s := 0) ⟨le_rfl, hT0⟩
    rwa [hu0] at h
  have hτc : Continuous τ := continuous_invClock hT0 huc hm hu0
  have hτm : Monotone τ := (strictMono_invClock hT0 huc hm hu0).monotone
  have hτs : ∀ s ∈ Icc 0 (u T), τ s ∈ Icc 0 T ∧ u (τ s) = s := fun s hs =>
    invClock_spec hT0 huc hu0 hs
  have hτn : ∀ s ∈ Icc 0 (u T), ((τ s).toNNReal : ℝ) = τ s := fun s hs =>
    Real.coe_toNNReal _ (hτs s hs).1.1
  set η : ℝ → ℂ := fun s => M0 (radialTip W (τ s).toNNReal) with hη
  have hηc : ContinuousOn η (Icc 0 (u T)) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : Continuous fun s => radialTip W (τ s).toNNReal :=
      hg.1.comp (continuous_real_toNNReal.comp hτc)
    refine (continuousAt_mob _ _ ?_).comp h1.continuousAt
    refine sub_ne_zero.2 (Ne.symm (hne _ ?_))
    rw [hτn s hs]; exact (hτs s hs).1.2
  refine ⟨η, ?_, hηc.mono Ico_subset_Icc_self, fun s hs0 hsT => ?_⟩
  · have h0 : (τ 0).toNNReal = 0 := by rw [hτ0, Real.toNNReal_zero]
    have hs0 : Real.sin ((θ 0 - W (0 : ℝ).toNNReal) / 2) ≠ 0 := hsep 0 ⟨le_rfl, hT0⟩
    have hc := cay_cis hs0
    rw [Real.toNNReal_zero] at hc
    change M0 (radialTip W (τ 0).toNNReal) = 0
    rw [h0, N20_2.radialTip_time_zero (hg.2 0), hM0, mob_eq, hp, hc, hA0, hC0, zc,
      Real.toNNReal_zero]
    push_cast; ring
  have hsm : s ∈ Icc 0 (u T) := ⟨hs0, hsT.le⟩
  obtain ⟨hτsm, huτ⟩ := hτs s hsm
  set t : ℝ≥0 := (τ s).toNNReal with ht
  have htc : (t : ℝ) = τ s := hτn s hsm
  have htT : (t : ℝ) ≤ T := htc ▸ hτsm.2
  have hut : u t = s := by rw [htc, huτ]
  set K : Set ℂ := η '' Icc 0 s with hK
  have hsub : Icc 0 s ⊆ Icc 0 (u T) := Icc_subset_Icc_right hsT.le
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn (hηc.mono hsub)
  have htipK : ∀ a : ℝ≥0, a ≤ t → M0 (radialTip W a) ∈ K := by
    intro a ha
    have haT : (a : ℝ) ∈ Icc 0 T := ⟨a.coe_nonneg, (NNReal.coe_le_coe.2 ha).trans htT⟩
    refine ⟨u a, ⟨?_, ?_⟩, ?_⟩
    · have := hm.monotoneOn (left_mem_Icc.2 hT0) haT a.coe_nonneg
      rwa [hu0] at this
    · rw [← hut]
      exact hm.monotoneOn haT ⟨t.coe_nonneg, htT⟩ (NNReal.coe_le_coe.2 ha)
    · change M0 (radialTip W (τ (u a)).toNNReal) = _
      rw [hτ, invClock_clock hT0 huc hm hu0 haT, Real.toNNReal_coe]
  have hKtip : ∀ w ∈ K, ∃ a : ℝ≥0, a ≤ t ∧ M0 (radialTip W a) = w := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨(τ r).toNNReal, ?_, rfl⟩
    exact Real.toNNReal_le_toNNReal (hτm hr.2)
  have hMM0 : ∀ x : ℂ, p - x ≠ 0 → M (M0 x) = x := fun x hx =>
    mobInv_mob hA.ne' hp0 hx
  have hDp : ∀ x ∈ D, p - x ≠ 0 := fun x hx => hw.mem_D_ne hx _
  have hM0H : ∀ x ∈ D, M0 x ∈ QuantumZipper.H := fun x hx => hw.im_mob0_pos hx
  have hMD : ∀ w ∈ QuantumZipper.H, M w ∈ D := by
    intro w hw'
    have := norm_mobInv_lt (C := C 0) hA hpn hw'
    simpa [hM, D, Metric.mem_ball, dist_zero_right] using this
  have hM0M : ∀ w ∈ QuantumZipper.H, M0 (M w) = w := by
    intro w hw'
    exact mob_mobInv hA.ne' hp0 (q_add_I_ne hA hw')
  have htpne : ∀ a : ℝ≥0, a ≤ t → p - radialTip W a ≠ 0 := fun a ha =>
    sub_ne_zero.2 (Ne.symm (hne a ((NNReal.coe_le_coe.2 ha).trans htT)))
  set S : Set ℂ := D \ radialTip W '' Icc 0 t with hS
  have hfS : M0 '' S = QuantumZipper.H \ K := by
    ext w
    constructor
    · rintro ⟨x, ⟨hxD, hxt⟩, rfl⟩
      refine ⟨hM0H x hxD, fun hk => hxt ?_⟩
      obtain ⟨a, ha, he⟩ := hKtip _ hk
      refine ⟨a, ⟨bot_le, ha⟩, ?_⟩
      rw [← hMM0 _ (htpne a ha), he, hMM0 x (hDp x hxD)]
    · rintro ⟨hwH, hwK⟩
      refine ⟨M w, ⟨hMD w hwH, ?_⟩, hM0M w hwH⟩
      rintro ⟨a, ha, he⟩
      refine hwK ?_
      rw [← hM0M w hwH, ← he]
      exact htipK a ha.2
  have hdom : radialDomain W t = connectedComponentIn S 0 := (hg.2 t).2.2.2.2.2
  have h0S : (0 : ℂ) ∈ S := connectedComponentIn_nonempty_iff.1
    ⟨0, hdom ▸ RadGen.zero_mem_radialDomain (RadSew.contW hW t)⟩
  have hcomp : M0 '' radialDomain W t = connectedComponentIn (QuantumZipper.H \ K) (M0 0) := by
    have h := component_image (f := M0) (g := M) (S := S) (a := 0) h0S
      (fun x hx => (continuousAt_mob _ _ (hDp x hx.1)).continuousWithinAt)
      (by rw [hfS]; exact (continuousOn_mobInv hA p).mono fun w hw' =>
        QuantumZipper.H_subset_Hbar hw'.1)
      (fun x hx => hMM0 x (hDp x hx.1))
    rw [hdom, h, hfS, image_image]
    conv_rhs => rw [← image_id (connectedComponentIn (QuantumZipper.H \ K) (M0 0))]
    exact image_congr fun w hw' => hM0M w (connectedComponentIn_subset _ _ hw').1
  have hhull : QuantumZipper.H \ QuantumZipper.fwdHull (chordDriver A C θ W u T) s =
      M0 '' radialDomain W t := by
    ext w
    constructor
    · rintro ⟨hwH, hwn⟩
      refine ⟨M w, ?_, hM0M w hwH⟩
      refine (hw.mem_radialDomain_iff htT (hMD w hwH)).2 ?_
      rw [hut]
      change M0 (M w) ∉ _
      rwa [hM0M w hwH]
    · rintro ⟨x, hx, rfl⟩
      have hxD : x ∈ D := by
        rw [hdom] at hx
        exact (connectedComponentIn_subset _ _ hx).1
      refine ⟨hM0H x hxD, ?_⟩
      have := (hw.mem_radialDomain_iff htT hxD).1 hx
      rwa [hut] at this
  obtain ⟨R, hR, hKR⟩ := hKc.isBounded.subset_ball_lt 0 0
  obtain ⟨B, hB⟩ := (InteractingSLE.isBounded_fwdHull hUc s).subset_closedBall 0
  have hfill := H_diff_fillH (A := K) hR (by rwa [hKc.isClosed.closure_eq])
  rw [hKc.isClosed.closure_eq] at hfill
  set Y : ℝ := max R B + 1 with hY
  have hY0 : 0 < Y := by
    have := le_max_left R B
    linarith
  set z0 : ℂ := (Y : ℂ) * Complex.I with hz0
  have hz0H : z0 ∈ QuantumZipper.H := by
    change 0 < z0.im
    simpa [hz0] using hY0
  have hz0n : ‖z0‖ = Y := by
    rw [hz0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hY0.le]
  have h1 := mem_connectedComponentIn_of_le_norm hR hKR hz0H
    (by rw [hz0n]; linarith [le_max_left R B])
  have h2 : z0 ∈ connectedComponentIn (QuantumZipper.H \ K) (M0 0) := by
    rw [← hcomp, ← hhull]
    refine ⟨hz0H, fun h => ?_⟩
    have := hB h
    rw [mem_closedBall, dist_zero_right, hz0n] at this
    linarith [le_max_right R B]
  have hE : QuantumZipper.H \ QuantumZipper.fwdHull (chordDriver A C θ W u T) s =
      QuantumZipper.H \ fillH K := by
    rw [hhull, hcomp, hfill, connectedComponentIn_eq h2, connectedComponentIn_eq h1]
  have hsubH : QuantumZipper.fwdHull (chordDriver A C θ W u T) s ⊆ QuantumZipper.H :=
    fun z hz' => hz'.1
  calc QuantumZipper.fwdHull (chordDriver A C θ W u T) s
      = QuantumZipper.H \ (QuantumZipper.H \
          QuantumZipper.fwdHull (chordDriver A C θ W u T) s) := (sdiff_sdiff_cancel_left hsubH).symm
    _ = QuantumZipper.H \ (QuantumZipper.H \ fillH K) := by rw [hE]
    _ = fillH K := sdiff_sdiff_cancel_left (fillH_subset_H K)

end IGBlueprint.Piece

end Piece

section Piece

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N20_0
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped NNReal Real

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

namespace IGBlueprint.Piece

theorem meas_fst_diff' {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [SigmaCompactSpace Y]
    [PseudoMetrizableSpace (X × Y)] {A B : Set (X × Y)} (hA : IsOpen A)
    (hB : IsOpen B) : MeasurableSet (Prod.fst '' (A ∩ Bᶜ)) := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X × Y)
  obtain ⟨F, hFc, -, hFU, -⟩ := hA.exists_iUnion_isClosed
  have heq : Prod.fst '' (A ∩ Bᶜ) =
      ⋃ n : ℕ, ⋃ k : ℕ, Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) := by
    ext x
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, ⟨hpA, hpB⟩, rfl⟩
      rw [← hFU, mem_iUnion] at hpA
      obtain ⟨n, hn⟩ := hpA
      have : p.2 ∈ ⋃ k, compactCovering Y k := by rw [iUnion_compactCovering]; trivial
      obtain ⟨k, hk⟩ := mem_iUnion.1 this
      exact ⟨n, k, p, ⟨⟨hn, hpB⟩, trivial, hk⟩, rfl⟩
    · rintro ⟨n, k, p, ⟨⟨hn, hpB⟩, -⟩, rfl⟩
      exact ⟨p, ⟨hFU ▸ mem_iUnion.2 ⟨n, hn⟩, hpB⟩, rfl⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  haveI : CompactSpace (compactCovering Y k) :=
    isCompact_iff_compactSpace.1 (isCompact_compactCovering Y k)
  have : Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) =
      Prod.fst '' ((fun p : X × compactCovering Y k => (p.1, (p.2 : Y))) ⁻¹' (F n ∩ Bᶜ)) := by
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h1, -, h2⟩, rfl⟩
      exact ⟨(a, ⟨b, h2⟩), h1, rfl⟩
    · rintro ⟨⟨a, b⟩, h1, rfl⟩
      exact ⟨(a, b.1), ⟨h1, trivial, b.2⟩, rfl⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ (((hFc n).inter hB.isClosed_compl).preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ### The sphere -/

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem value_pole : value pole = 0 := rfl

theorem isOpenEmbedding_pt : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

theorem exists_pt {p : Sph} (hp : p ≠ pole) : ∃ z, pt z = p := OnePoint.ne_infty_iff_exists.1 hp

theorem pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  obtain ⟨z, rfl⟩ := exists_pt hp
  rfl

theorem continuousAt_value {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨z, rfl⟩ := exists_pt hp
  exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem far_nhds (R : ℝ) : (pt '' closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 pole :=
  (((isCompact_closedBall _ _).image isOpenEmbedding_pt.continuous).isClosed.isOpen_compl).mem_nhds
    (by rintro ⟨z, -, hz⟩; exact pt_ne_pole z hz)

theorem continuousAt_invValue {p : Sph} (hp : p ≠ pt 0) :
    ContinuousAt (fun y => (value y)⁻¹) p := by
  by_cases h : p = pole
  · subst h
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [far_nhds (2 / δ)] with y hy
    rw [value_pole, inv_zero, dist_zero_right, norm_inv]
    by_cases hy' : y = pole
    · rw [hy', value_pole, norm_zero, inv_zero]; exact hδ
    · obtain ⟨w, rfl⟩ := exists_pt hy'
      rw [value_pt]
      have h1 : 2 / δ < ‖w‖ := by
        by_contra h1
        exact hy ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩
      have h2 : δ⁻¹ < ‖w‖ :=
        lt_of_le_of_lt (by rw [inv_eq_one_div]; gcongr; norm_num) h1
      exact inv_lt_of_inv_lt₀ hδ h2
  · obtain ⟨w, rfl⟩ := exists_pt h
    have hw : w ≠ 0 := fun h0 => hp (by rw [h0])
    exact (continuousAt_value h).inv₀ (by rwa [value_pt])

/-! ### Holomorphic maps into the sphere -/

def Hol (g : ℂ → Sph) (V : Set ℂ) : Prop :=
  ∀ z ∈ V, g z ≠ pole → DifferentiableAt ℂ (fun x => value (g x)) z

def qc (c : ℚ × ℚ) : ℂ := ⟨c.1, c.2⟩

theorem exists_rat_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ c : ℚ × ℚ, ∃ r : ℚ, 0 < (r : ℝ) ∧ z ∈ ball (qc c) r ∧ closedBall (qc c) r ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re + ε / 8 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im + ε / 8 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hd : dist z (qc (a, b)) ≤ ε / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |(z - qc (a, b)).re| ≤ ε / 8 := by
      rw [abs_le]; simp only [qc, Complex.sub_re]; constructor <;> linarith
    have h2 : |(z - qc (a, b)).im| ≤ ε / 8 := by
      rw [abs_le]; simp only [qc, Complex.sub_im]; constructor <;> linarith
    linarith
  refine ⟨(a, b), r, by linarith, mem_ball.2 (lt_of_le_of_lt hd hr1), fun x hx => hsub ?_⟩
  rw [mem_ball]
  have := dist_triangle x (qc (a, b)) z
  rw [dist_comm (qc (a, b)) z] at this
  linarith [mem_closedBall.1 hx]

def CauchyAt (g : ℂ → Sph) (c : ℂ) (r : ℝ) (w : ℂ) : Prop :=
  (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(c, r), (z - w)⁻¹ • value (g z)) = value (g w)

def CauchyCond (g : ℂ → Sph) (V : Set ℂ) : Prop :=
  ∀ (c : ℚ × ℚ) (r : ℚ), 0 < (r : ℝ) → closedBall (qc c) r ⊆ V →
    (∀ z ∈ closedBall (qc c) (r : ℝ), g z ≠ pole) →
    ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) → CauchyAt g (qc c) r (denseSeq ℂ n)

theorem hol_iff {g : ℂ → Sph} {V : Set ℂ} (hV : IsOpen V) (hg : ContinuousOn g V) :
    Hol g V ↔ CauchyCond g V := by
  constructor
  · intro h c r hr hsub hne n hn
    have d : DifferentiableOn ℂ (fun x => value (g x)) (closedBall (qc c) r) := fun z hz =>
      (h z (hsub hz) (hne z hz)).differentiableWithinAt
    exact (d.diffContOnCl_ball subset_rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hn
  · intro h z hz hp
    have hW : IsOpen (V ∩ g ⁻¹' {pole}ᶜ) :=
      hg.isOpen_inter_preimage hV isClosed_singleton.isOpen_compl
    obtain ⟨c, r, hr, hzb, hsub⟩ := exists_rat_disc hW ⟨hz, hp⟩
    set f : ℂ → ℂ := fun x => value (g x) with hf
    have hfc : ContinuousOn f (closedBall (qc c) r) := fun x hx =>
      (continuousAt_value (hsub hx).2).comp_continuousWithinAt
        ((hg x (hsub hx).1).mono fun y hy => (hsub hy).1)
    set R : ℝ≥0 := ⟨r, hr.le⟩ with hR
    have hRr : (R : ℝ) = r := rfl
    have hci : CircleIntegrable f (qc c) R :=
      (hfc.mono sphere_subset_closedBall).circleIntegrable hr.le
    set F : ℂ → ℂ := fun w => (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(qc c, R), (z - w)⁻¹ • f z
      with hF
    have hps := hasFPowerSeriesOn_cauchy_integral hci (show 0 < R from hr)
    have hFd : ∀ w ∈ ball (qc c) (r : ℝ), DifferentiableAt ℂ F w := by
      intro w hw
      refine (hps.analyticAt_of_mem ?_).differentiableAt
      rw [Metric.eball_coe]
      exact hw
    have heq : EqOn F f (ball (qc c) r) := by
      refine EqOn.of_subset_closure (s := ball (qc c) r ∩ range (denseSeq ℂ)) ?_
        (fun w hw => (hFd w hw).continuousAt.continuousWithinAt)
        (hfc.mono ball_subset_closedBall) inter_subset_left
        ((denseRange_denseSeq ℂ).open_subset_closure_inter isOpen_ball)
      rintro w ⟨hw, n, rfl⟩
      exact h c r hr (fun x hx => (hsub hx).1) (fun x hx => (hsub hx).2) n hw
    exact (hFd z hzb).congr_of_eventuallyEq
      (heq.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzb))

/-- An injective holomorphic map into the sphere is open. -/
theorem image_nhds {g : ℂ → Sph} {V : Set ℂ} (hV : IsOpen V) (hg : ContinuousOn g V)
    (hi : InjOn g V) (hh : Hol g V) {a : ℂ} (ha : a ∈ V) {W : Set ℂ} (hW : W ∈ 𝓝 a) :
    g '' (V ∩ W) ∈ 𝓝 (g a) := by
  have hga : ContinuousAt g a := hg.continuousAt (hV.mem_nhds ha)
  by_cases hp : g a = pole
  · have h0 : g a ≠ pt 0 := by rw [hp]; exact (pt_ne_pole 0).symm
    have hN : V ∩ W ∩ g ⁻¹' {pt 0}ᶜ ∈ 𝓝 a :=
      inter_mem (inter_mem (hV.mem_nhds ha) hW)
        (hga.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds h0))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hN
    have haB : a ∈ ball a ε := mem_ball_self hε
    have hBV : ball a ε ⊆ V := fun x hx => (hsub hx).1.1
    set k : ℂ → ℂ := fun x => (value (g x))⁻¹ with hk
    have hka : k a = 0 := by simp only [hk, hp, value_pole, inv_zero]
    have hne : ∀ x ∈ ball a ε, x ≠ a → g x ≠ pole := fun x hx hxa h =>
      hxa (hi (hBV hx) ha (h.trans hp.symm))
    have hk0 : ∀ x ∈ ball a ε, x ≠ a → value (g x) ≠ 0 := by
      intro x hx hxa h
      have := pt_value (hne x hx hxa)
      rw [h] at this
      exact (hsub hx).2 this.symm
    have hkd : DifferentiableOn ℂ k (ball a ε) := by
      refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (isOpen_ball.mem_nhds haB)).1 ⟨fun x hx => ?_, ?_⟩
      · have hxa : x ≠ a := hx.2
        exact ((hh x (hBV hx.1) (hne x hx.1 hxa)).inv (hk0 x hx.1 hxa)).differentiableWithinAt
      · exact (continuousAt_invValue h0).comp hga
    have hki : InjOn k (ball a ε) := by
      intro x hx y hy h
      by_cases hxa : x = a
      · by_contra hxy
        have hya : y ≠ a := fun h' => hxy (hxa.trans h'.symm)
        rw [hxa, hka] at h
        exact inv_ne_zero (hk0 y hy hya) h.symm
      · have hya : y ≠ a := by
          intro h'
          rw [h', hka] at h
          exact inv_ne_zero (hk0 x hx hxa) h
        refine hi (hBV hx) (hBV hy) ?_
        rw [← pt_value (hne x hx hxa), ← pt_value (hne y hy hya), inv_injective h]
    have hopen := QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hkd hki isOpen_ball
      subset_rfl
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hopen 0 ⟨a, haB, hka⟩
    rw [hp]
    refine mem_of_superset (far_nhds (2 / δ)) fun y hy => ?_
    by_cases hy' : y = pole
    · exact ⟨a, ⟨ha, mem_of_mem_nhds hW⟩, hp.trans hy'.symm⟩
    · obtain ⟨w, rfl⟩ := exists_pt hy'
      have h1 : 2 / δ < ‖w‖ := by
        by_contra h1
        exact hy ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩
      have h2 : δ⁻¹ < ‖w‖ :=
        lt_of_le_of_lt (by rw [inv_eq_one_div]; gcongr; norm_num) h1
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hδ).trans h2)
      obtain ⟨x, hx, hxw⟩ := hδs (show w⁻¹ ∈ ball (0 : ℂ) δ by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ hδ h2)
      have hxa : x ≠ a := by
        intro h
        rw [h, hka] at hxw
        exact inv_ne_zero hw0 hxw.symm
      refine ⟨x, ⟨hBV hx, (hsub hx).1.2⟩, ?_⟩
      rw [← pt_value (hne x hx hxa), inv_injective hxw]
  · have hN : V ∩ W ∩ g ⁻¹' {pole}ᶜ ∈ 𝓝 a :=
      inter_mem (inter_mem (hV.mem_nhds ha) hW)
        (hga.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hp))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hN
    have hBV : ball a ε ⊆ V := fun x hx => (hsub hx).1.1
    set h : ℂ → ℂ := fun x => value (g x) with hh'
    have hd : DifferentiableOn ℂ h (ball a ε) := fun x hx =>
      (hh x (hBV hx) (hsub hx).2).differentiableWithinAt
    have hinj : InjOn h (ball a ε) := fun x hx y hy e => by
      refine hi (hBV hx) (hBV hy) ?_
      have e' : value (g x) = value (g y) := e
      rw [← pt_value (hsub hx).2, ← pt_value (hsub hy).2, e']
    have hopen := QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hd hinj isOpen_ball
      subset_rfl
    have h2 : pt '' (h '' ball a ε) ∈ 𝓝 (g a) :=
      (isOpenEmbedding_pt.isOpenMap _ hopen).mem_nhds
        ⟨h a, mem_image_of_mem h (mem_ball_self hε), pt_value hp⟩
    refine mem_of_superset h2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, ⟨hBV hx, (hsub hx).1.2⟩, (pt_value (hsub hx).2).symm⟩

theorem closure_image_pt {V : Set ℂ} (hb : closure V ⊆ closedBall 0 1) :
    closure (pt '' V) = pt '' closure V := by
  have hc : IsCompact (closure V) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hb
  exact Subset.antisymm
    (closure_minimal (image_mono subset_closure)
      (hc.image isOpenEmbedding_pt.continuous).isClosed)
    (image_closure_subset_closure_image isOpenEmbedding_pt.continuous)

/-- What an extended uniformization says about the map of the plane set. -/
theorem ext_facts {V : Set ℂ} {U : Set Sph} {f : SphereMap} (hV : IsOpen V)
    (hb : closure V ⊆ closedBall 0 1) (hf : Extended f (pt '' V) U) :
    ContinuousOn (fun z => f (pt z)) (closure V) ∧ BijOn (fun z => f (pt z)) V U ∧
      Hol (fun z => f (pt z)) V ∧ (∀ x ∈ closure V, x ∉ V → f (pt x) ∉ U) := by
  have hc : ContinuousOn (fun z => f (pt z)) (closure V) := by
    refine hf.2.comp isOpenEmbedding_pt.continuous.continuousOn fun z hz => ?_
    rw [closure_image_pt hb]
    exact mem_image_of_mem pt hz
  have hbij : BijOn (fun z => f (pt z)) V U :=
    hf.1.2.2.1.comp (InjOn.bijOn_image fun _ _ _ _ h => pt_inj h)
  have hh : Hol (fun z => f (pt z)) V := fun z hz hp =>
    hf.1.2.2.2.2 z (mem_image_of_mem pt hz) hp
  refine ⟨hc, hbij, hh, fun x hx hxV hU => ?_⟩
  obtain ⟨a, ha, hax⟩ := hbij.surjOn hU
  have hax' : a ≠ x := fun h => hxV (h ▸ ha)
  set δ : ℝ := dist a x / 2 with hδ
  have hδ0 : 0 < δ := half_pos (dist_pos.2 hax')
  have hW : (closedBall x δ)ᶜ ∈ 𝓝 a := by
    refine isClosed_closedBall.isOpen_compl.mem_nhds fun h => ?_
    rw [mem_closedBall] at h
    linarith
  have hN := image_nhds hV (hc.mono subset_closure) hbij.injOn hh ha hW
  change _ ∈ 𝓝 (f (pt a)) at hN
  rw [show f (pt a) = f (pt x) from hax] at hN
  have h1 : ∀ᶠ y in 𝓝[closure V] x, f (pt y) ∈ (fun z => f (pt z)) '' (V ∩ (closedBall x δ)ᶜ) :=
    (hc x hx).eventually_mem hN
  have h2 : ∀ᶠ y in 𝓝[closure V] x, y ∈ ball x δ :=
    nhdsWithin_le_nhds (ball_mem_nhds x hδ0)
  have : NeBot (𝓝[V] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨y, ⟨hy1, hy2⟩, hyV⟩ := (((h1.and h2).filter_mono
    (nhdsWithin_mono x subset_closure)).and self_mem_nhdsWithin).exists
  obtain ⟨y', ⟨hy'V, hy'W⟩, hy'⟩ := hy1
  have := hbij.injOn hy'V hyV hy'
  rw [this] at hy'W
  exact hy'W (ball_subset_closedBall hy2)

open Classical in
/-- The sphere map given by a plane map on a plane set, `pole` elsewhere. -/
noncomputable def extS (g : ℂ → Sph) (S : Set ℂ) : SphereMap := fun y =>
  y.elim pole (fun z => if z ∈ S then g z else pole)

theorem extS_pt {g : ℂ → Sph} {S : Set ℂ} {z : ℂ} (h : z ∈ S) : extS g S (pt z) = g z := if_pos h

theorem extS_off {g : ℂ → Sph} {S : Set ℂ} {y : Sph} (h : y ∉ pt '' S) : extS g S y = pole := by
  by_cases hy : y = pole
  · rw [hy]; rfl
  · obtain ⟨w, rfl⟩ := exists_pt hy
    exact if_neg fun hw => h (mem_image_of_mem pt hw)

theorem extS_extended {V : Set ℂ} {U : Set Sph} {g : ℂ → Sph} (hV : IsOpen V)
    (hVc : IsConnected V) (hb : closure V ⊆ closedBall 0 1) (hU : IsRegion U)
    (hc : ContinuousOn g (closure V)) (hm : MapsTo g V U) (hbd : ∀ x ∈ closure V, x ∉ V → g x ∉ U)
    (hi : InjOn g V) (hh : Hol g V) : Extended (extS g (closure V)) (pt '' V) U := by
  have hcV : ContinuousOn g V := hc.mono subset_closure
  have hsurj : SurjOn g V U := by
    have hopen : IsOpen (g '' V) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      have := image_nhds hV hcV hi hh ha (W := univ) univ_mem
      rwa [inter_univ] at this
    have hK : IsCompact (closure V) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hb
    obtain ⟨a, ha⟩ := hVc.nonempty
    refine IsPreconnected.subset_left_of_subset_union hopen
      (hK.image_of_continuousOn hc).isClosed.isOpen_compl ?_ ?_ ⟨g a, hm ha, a, ha, rfl⟩
      hU.2.isPreconnected
    · exact disjoint_compl_right.mono_left (image_mono subset_closure)
    · intro y hy
      by_cases h : y ∈ g '' closure V
      · obtain ⟨x, hx, rfl⟩ := h
        by_cases hxV : x ∈ V
        · exact Or.inl ⟨x, hxV, rfl⟩
        · exact absurd hy (hbd x hx hxV)
      · exact Or.inr h
  have he : ∀ z ∈ closure V, extS g (closure V) (pt z) = g z := fun z hz => extS_pt hz
  have hco : ContinuousOn (extS g (closure V)) (pt '' closure V) := by
    have h1 : ContinuousOn (fun y => g (value y)) (pt '' closure V) := by
      refine hc.comp (fun y hy => ?_) ?_
      · obtain ⟨z, -, rfl⟩ := hy
        exact (continuousAt_value (pt_ne_pole z)).continuousWithinAt
      · rintro _ ⟨z, hz, rfl⟩
        exact hz
    refine h1.congr ?_
    rintro _ ⟨z, hz, rfl⟩
    exact he z hz
  refine ⟨⟨⟨isOpenEmbedding_pt.isOpenMap _ hV,
    hVc.image _ isOpenEmbedding_pt.continuous.continuousOn⟩, hU, ⟨?_, ?_, ?_⟩,
    hco.mono (image_mono subset_closure), ?_⟩, by rwa [closure_image_pt hb]⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [he z (subset_closure hz)]
    exact hm hz
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [he z (subset_closure hz), he w (subset_closure hw)] at h
    rw [hi hz hw h]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hsurj hy
    exact ⟨pt z, mem_image_of_mem pt hz, he z (subset_closure hz)⟩
  · rintro z ⟨w, hw, hwz⟩ hp
    have hz : z ∈ V := pt_inj hwz ▸ hw
    rw [he z (subset_closure hz)] at hp
    refine (hh z hz hp).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hz] with x hx
    change value (extS g (closure V) (pt x)) = value (g x)
    rw [he x (subset_closure hx)]

/-! ### Borel sets of codes -/

section Codes

variable {Q K : Type} [TopologicalSpace K]

noncomputable def gq (π0 : Q × ℂ → K) (q : Q) (G : C(K, Sph)) (x : ℂ) : Sph := G (π0 (q, x))

def Code (π0 : Q × ℂ → K) (V Cl : Set (Q × ℂ)) (O : Set (Q × Sph)) : Set (Q × C(K, Sph)) :=
  {p | (∀ x, (p.1, x) ∈ V → (p.1, gq π0 p.1 p.2 x) ∈ O) ∧
    (∀ x, (p.1, x) ∈ Cl → (p.1, x) ∉ V → (p.1, gq π0 p.1 p.2 x) ∉ O) ∧
    InjOn (gq π0 p.1 p.2) {x | (p.1, x) ∈ V} ∧
    CauchyCond (gq π0 p.1 p.2) {x | (p.1, x) ∈ V}}

theorem meas_circ {α : Type*} [MeasurableSpace α] (c : ℂ) (r : ℝ) (f : α → ℂ → ℂ)
    (hf : Measurable (fun p : α × ℝ => f p.1 (circleMap c r p.2))) :
    Measurable (fun a => ∮ z in C(c, r), f a z) := by
  simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * π)))
    (f := fun p : α × ℝ => deriv (circleMap c r) p.2 • f p.1 (circleMap c r p.2)) ?_).measurable
  exact ((((measurable_deriv (circleMap c r)).comp measurable_snd).smul hf)).stronglyMeasurable

variable [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
  [MetrizableSpace Q] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem meas_code {π0 : Q × ℂ → K} {V Cl : Set (Q × ℂ)} {O : Set (Q × Sph)} {W : Set (Q × ℂ)}
    (hW : IsOpen W) (hπ : ContinuousOn π0 W) (hπm : Measurable π0) (hV : IsOpen V)
    (hCl : IsClosed Cl) (hVW : V ⊆ W) (hClW : Cl ⊆ W) (hO : IsOpen O) :
    MeasurableSet (Code π0 V Cl O) := by
  have hg : ContinuousOn (fun r : (Q × C(K, Sph)) × ℂ => gq π0 r.1.1 r.1.2 r.2)
      {r | (r.1.1, r.2) ∈ W} := by
    have h1 : ContinuousOn (fun r : (Q × C(K, Sph)) × ℂ => π0 (r.1.1, r.2))
        {r | (r.1.1, r.2) ∈ W} :=
      hπ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun r hr => hr
    exact continuous_eval.comp_continuousOn
      ((continuous_snd.comp continuous_fst).continuousOn.prodMk h1)
  have hWo : IsOpen {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ W} :=
    hW.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hAo : IsOpen {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ W ∧
      (r.1.1, gq π0 r.1.1 r.1.2 r.2) ∈ O} :=
    ((continuous_fst.comp continuous_fst).continuousOn.prodMk hg).isOpen_inter_preimage hWo hO
  have hVo : IsOpen {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ V} :=
    hV.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hClc : IsClosed {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ Cl} :=
    hCl.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h1 : MeasurableSet {p : Q × C(K, Sph) |
      ∀ x, (p.1, x) ∈ V → (p.1, gq π0 p.1 p.2 x) ∈ O} := by
    have := (meas_fst_diff' hVo hAo).compl
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, not_exists, not_and]
    constructor
    · rintro h ⟨p', x⟩ ⟨hx, hn⟩ rfl
      exact hn (hVW hx) (h x hx)
    · intro h x hx
      by_contra hn
      exact h (p, x) ⟨hx, fun _ ho => hn ho⟩ rfl
  have h2 : MeasurableSet {p : Q × C(K, Sph) |
      ∀ x, (p.1, x) ∈ Cl → (p.1, x) ∉ V → (p.1, gq π0 p.1 p.2 x) ∉ O} := by
    have := (meas_fst_diff' hAo (hVo.union hClc.isOpen_compl)).compl
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, mem_union, not_exists,
      not_and]
    constructor
    · rintro h ⟨p', x⟩ ⟨⟨-, hx⟩, hn⟩ rfl
      rw [not_or, not_not] at hn
      exact h x hn.2 hn.1 hx
    · intro h x hx hxV hxO
      refine h (p, x) ⟨⟨hClW hx, hxO⟩, ?_⟩ rfl
      rw [not_or, not_not]
      exact ⟨hxV, hx⟩
  have h3 : MeasurableSet {p : Q × C(K, Sph) |
      InjOn (gq π0 p.1 p.2) {x | (p.1, x) ∈ V}} := by
    set A : Set ((Q × C(K, Sph)) × (ℂ × ℂ)) :=
      {r | (r.1.1, r.2.1) ∈ V ∧ (r.1.1, r.2.2) ∈ V ∧ r.2.1 ≠ r.2.2} with hA
    have hc1 : Continuous fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => (r.1, r.2.1) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hc2 : Continuous fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => (r.1, r.2.2) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hAo' : IsOpen A :=
      (hVo.preimage hc1).and ((hVo.preimage hc2).and
        (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))
    set B : Set ((Q × C(K, Sph)) × (ℂ × ℂ)) :=
      A ∩ {r | gq π0 r.1.1 r.1.2 r.2.1 ≠ gq π0 r.1.1 r.1.2 r.2.2} with hB
    have hBo : IsOpen B := by
      have hf1 : ContinuousOn (fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => gq π0 r.1.1 r.1.2 r.2.1) A :=
        hg.comp hc1.continuousOn fun r hr => hVW hr.1
      have hf2 : ContinuousOn (fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => gq π0 r.1.1 r.1.2 r.2.2) A :=
        hg.comp hc2.continuousOn fun r hr => hVW hr.2.1
      exact (hf1.prodMk hf2).isOpen_inter_preimage hAo'
        (t := {w : Sph × Sph | w.1 ≠ w.2}) (isOpen_ne_fun continuous_fst continuous_snd)
    have := (meas_fst_diff' hAo' hBo).compl
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, not_exists, not_and]
    constructor
    · rintro h ⟨p', x, y⟩ ⟨hr, hn⟩ rfl
      exact hn ⟨hr, fun e => hr.2.2 (h hr.1 hr.2.1 e)⟩
    · intro h x hx y hy e
      by_contra hxy
      exact h (p, x, y) ⟨⟨hx, hy, hxy⟩, fun hh => hh.2 e⟩ rfl
  have hev : ∀ x : ℂ, Measurable fun p : Q × C(K, Sph) => gq π0 p.1 p.2 x := fun x =>
    continuous_eval.measurable.comp (measurable_snd.prodMk
      (hπm.comp (measurable_fst.prodMk measurable_const)))
  have h4 : MeasurableSet {p : Q × C(K, Sph) |
      CauchyCond (gq π0 p.1 p.2) {x | (p.1, x) ∈ V}} := by
    unfold CauchyCond
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun r =>
      MeasurableSet.iInter fun _ => ?_
    have hsub : MeasurableSet {p : Q × C(K, Sph) |
        closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} := by
      have hb : IsOpen {r' : (Q × C(K, Sph)) × ℂ | r'.2 ∉ closedBall (qc c) (r : ℝ)} :=
        isClosed_closedBall.isOpen_compl.preimage continuous_snd
      have := (meas_fst_diff' isOpen_univ (hVo.union hb)).compl
      convert this using 1
      ext p
      simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, mem_union, not_exists,
        not_and, mem_univ, true_and]
      constructor
      · rintro h ⟨p', x⟩ hn rfl
        rw [not_or, not_not] at hn
        exact hn.1 (h hn.2)
      · intro h x hx
        by_contra hxV
        refine h (p, x) ?_ rfl
        rw [not_or, not_not]
        exact ⟨hxV, hx⟩
    have hpole : MeasurableSet {p : Q × C(K, Sph) |
        closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
          ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} := by
      have hb : IsOpen {r' : (Q × C(K, Sph)) × ℂ | r'.2 ∉ closedBall (qc c) (r : ℝ)} :=
        isClosed_closedBall.isOpen_compl.preimage continuous_snd
      have hP : IsOpen ({r' : (Q × C(K, Sph)) × ℂ | (r'.1.1, r'.2) ∈ W} ∩
          (fun r' => gq π0 r'.1.1 r'.1.2 r'.2) ⁻¹' {pole}ᶜ) :=
        hg.isOpen_inter_preimage hWo isClosed_singleton.isOpen_compl
      have h5 := (meas_fst_diff' hVo (hP.union hb)).compl
      have e : {p : Q × C(K, Sph) | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
          ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} =
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} ∩
            {p | ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} ∪
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}}ᶜ := by
        ext p
        simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      have e2 : {p : Q × C(K, Sph) | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} ∩
            {p | ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} =
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} ∩
            (Prod.fst '' ({r' : (Q × C(K, Sph)) × ℂ | (r'.1.1, r'.2) ∈ V} ∩
              ({r' : (Q × C(K, Sph)) × ℂ | (r'.1.1, r'.2) ∈ W} ∩
                (fun r' => gq π0 r'.1.1 r'.1.2 r'.2) ⁻¹' {pole}ᶜ ∪
                {r' | r'.2 ∉ closedBall (qc c) (r : ℝ)})ᶜ))ᶜ := by
        ext p
        simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, and_congr_right_iff]
        intro hs
        constructor
        · rintro h ⟨⟨p', x⟩, ⟨hxV, hn⟩, rfl⟩
          refine hn ?_
          by_cases hx : x ∈ closedBall (qc c) (r : ℝ)
          · exact Or.inl ⟨hVW hxV, h x hx⟩
          · exact Or.inr hx
        · intro h z hz hzp
          refine h ⟨(p, z), ⟨hs hz, ?_⟩, rfl⟩
          rintro (hh | hh)
          · exact hh.2 hzp
          · exact hh hz
      rw [e, e2]
      exact (hsub.inter h5).union hsub.compl
    have hC : MeasurableSet {p : Q × C(K, Sph) | ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) →
        CauchyAt (gq π0 p.1 p.2) (qc c) r (denseSeq ℂ n)} := by
      simp only [setOf_forall]
      refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
      refine measurableSet_eq_fun ?_ (measurable_value.comp (hev _))
      refine (continuous_const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).measurable.comp
        (meas_circ _ _ (fun (p : Q × C(K, Sph)) z =>
          (z - denseSeq ℂ n)⁻¹ • value (gq π0 p.1 p.2 z)) ?_)
      have m1 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          (circleMap (qc c) (r : ℝ) p.2 - denseSeq ℂ n)⁻¹ :=
        (((continuous_circleMap _ _).measurable.comp measurable_snd).sub_const _).inv
      have m2 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          π0 (p.1.1, circleMap (qc c) (r : ℝ) p.2) :=
        hπm.comp ((measurable_fst.comp measurable_fst).prodMk
          ((continuous_circleMap _ _).measurable.comp measurable_snd))
      have m3 : Measurable fun p : C(K, Sph) × K => p.1 p.2 := continuous_eval.measurable
      have m4 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          gq π0 p.1.1 p.1.2 (circleMap (qc c) (r : ℝ) p.2) :=
        m3.comp ((measurable_snd.comp measurable_fst).prodMk m2)
      have m5 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          value (gq π0 p.1.1 p.1.2 (circleMap (qc c) (r : ℝ) p.2)) := measurable_value.comp m4
      exact m1.smul m5
    have : {p : Q × C(K, Sph) | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
          (∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole) →
          ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) →
            CauchyAt (gq π0 p.1 p.2) (qc c) r (denseSeq ℂ n)} =
        {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
            ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole}ᶜ ∪
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}}ᶜ ∪
          {p | ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) →
            CauchyAt (gq π0 p.1 p.2) (qc c) r (denseSeq ℂ n)} := by
      ext p
      simp only [mem_setOf_eq, mem_union, mem_compl_iff]
      tauto
    exact this ▸ (hpole.compl.union hsub.compl).union hC
  exact h1.inter (h2.inter (h3.inter h4))

end Codes

section Sound

variable {Q K : Type} [TopologicalSpace K]

theorem code_sound {π0 : Q × ℂ → K} {V Cl : Set (Q × ℂ)} {O : Set (Q × Sph)} {q : Q}
    {G : C(K, Sph)} {Vq : Set ℂ} {U : Set Sph} (hVq : ∀ x, (q, x) ∈ V ↔ x ∈ Vq)
    (hClq : ∀ x, (q, x) ∈ Cl ↔ x ∈ closure Vq) (hOq : ∀ y, (q, y) ∈ O ↔ y ∈ U)
    (hV : IsOpen Vq) (hVc : IsConnected Vq) (hb : closure Vq ⊆ closedBall 0 1) (hU : IsRegion U)
    (hπ : ContinuousOn (fun x => π0 (q, x)) (closure Vq)) (h : (q, G) ∈ Code π0 V Cl O) :
    Extended (extS (gq π0 q G) (closure Vq)) (pt '' Vq) U := by
  have hs : {x | (q, x) ∈ V} = Vq := Set.ext hVq
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [hs] at h3 h4
  have hc : ContinuousOn (gq π0 q G) (closure Vq) := G.continuous.comp_continuousOn hπ
  refine extS_extended hV hVc hb hU hc (fun x hx => (hOq _).1 (h1 x ((hVq x).2 hx)))
    (fun x hx hxV hU' => h2 x ((hClq x).2 hx) (fun hh => hxV ((hVq x).1 hh)) ((hOq _).2 hU'))
    h3 ((hol_iff hV (hc.mono subset_closure)).2 h4)

theorem code_complete {π0 : Q × ℂ → K} {V Cl : Set (Q × ℂ)} {O : Set (Q × Sph)} {q : Q}
    {G : C(K, Sph)} {Vq : Set ℂ} {U : Set Sph} {f : SphereMap} (hVq : ∀ x, (q, x) ∈ V ↔ x ∈ Vq)
    (hClq : ∀ x, (q, x) ∈ Cl ↔ x ∈ closure Vq) (hOq : ∀ y, (q, y) ∈ O ↔ y ∈ U)
    (hV : IsOpen Vq) (hb : closure Vq ⊆ closedBall 0 1) (hf : Extended f (pt '' Vq) U)
    (hG : ∀ x ∈ closure Vq, gq π0 q G x = f (pt x)) : (q, G) ∈ Code π0 V Cl O := by
  have hs : {x | (q, x) ∈ V} = Vq := Set.ext hVq
  obtain ⟨hc, hbij, hh, hbd⟩ := ext_facts hV hb hf
  have hGV : EqOn (gq π0 q G) (fun x => f (pt x)) Vq := fun x hx => hG x (subset_closure hx)
  have hcont : ContinuousOn (gq π0 q G) Vq := (hc.mono subset_closure).congr hGV
  refine ⟨fun x hx => ?_, fun x hx hxV hU => ?_, ?_, ?_⟩
  · have hx' := (hVq x).1 hx
    rw [hOq, hGV hx']
    exact hbij.mapsTo hx'
  · have hx' := (hClq x).1 hx
    rw [hOq, hG x hx'] at hU
    exact hbd x hx' (fun h => hxV ((hVq x).2 h)) hU
  · rw [hs]
    exact hbij.injOn.congr hGV.symm
  · rw [hs]
    refine (hol_iff hV hcont).1 fun z hz hp => ?_
    rw [hGV hz] at hp
    refine (hh z hz hp).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hz] with x hx
    rw [hGV hx]

end Sound

/-! ### Uniqueness of the disc map and of the ring map -/

theorem disk_unique {g1 g2 : ℂ → Sph} {U : Set Sph} (hU : pole ∉ U)
    (h1 : BijOn g1 (ball 0 1) U) (h2 : BijOn g2 (ball 0 1) U) (d1 : Hol g1 (ball 0 1))
    (d2 : Hol g2 (ball 0 1)) (z1 : g1 0 = pt 0) (z2 : g2 0 = pt 0)
    (p1 : 0 < (deriv (fun x => value (g1 x)) 0).re ∧ (deriv (fun x => value (g1 x)) 0).im = 0)
    (p2 : 0 < (deriv (fun x => value (g2 x)) 0).re ∧ (deriv (fun x => value (g2 x)) 0).im = 0) :
    EqOn g1 g2 (ball 0 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ {a b : ℂ → Sph}, BijOn a (ball 0 1) U → BijOn b (ball 0 1) U →
      Hol a (ball 0 1) → Hol b (ball 0 1) → a 0 = pt 0 → b 0 = pt 0 →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) (ball 0 1) ∧ h 0 = 0 ∧
        ∀ x ∈ ball (0 : ℂ) 1, b (h x) = a x := by
    intro a b ha hb da db a0 b0
    have hne : ∀ {c : ℂ → Sph}, BijOn c (ball 0 1) U → ∀ x ∈ ball (0 : ℂ) 1, c x ≠ pole :=
      fun hc x hx h => hU (h ▸ hc.mapsTo hx)
    have hdv : ∀ {c : ℂ → Sph}, BijOn c (ball 0 1) U → Hol c (ball 0 1) →
        DifferentiableOn ℂ (fun x => value (c x)) (ball 0 1) := fun hc dc x hx =>
      (dc x hx (hne hc x hx)).differentiableWithinAt
    have hbv : InjOn (fun x => value (b x)) (ball 0 1) := fun x hx y hy e => by
      refine hb.injOn hx hy ?_
      have e' : value (b x) = value (b y) := e
      rw [← pt_value (hne hb x hx), ← pt_value (hne hb y hy), e']
    set E := QuantumZipper.CA.univalentOPH isOpen_ball (hdv hb db) hbv with hE
    have himg : ∀ x ∈ ball (0 : ℂ) 1, value (a x) ∈ (fun x => value (b x)) '' ball 0 1 := by
      intro x hx
      obtain ⟨y, hy, e⟩ := hb.surjOn (ha.mapsTo hx)
      exact ⟨y, hy, by simp only [e]⟩
    refine ⟨fun x => E.symm (value (a x)), ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
    · exact (QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball (hdv hb db)
        hbv).comp (hdv ha da) himg
    · exact E.map_target (himg x hx)
    · have := QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball (hdv hb db) hbv h0
      simpa only [a0, b0, value_pt] using this
    · have h := QuantumZipper.CA.univalentOPH_apply_symm_apply isOpen_ball (hdv hb db) hbv
        (himg x hx)
      have hm : E.symm (value (a x)) ∈ ball (0 : ℂ) 1 := E.map_target (himg x hx)
      have e' : value (b (E.symm (value (a x)))) = value (a x) := h
      exact (pt_value (hne hb _ hm)).symm.trans
        ((congrArg pt e').trans (pt_value (hne ha x hx)))
  obtain ⟨h, hd, hm, h00, he⟩ := key h1 h2 d1 d2 z1 z2
  obtain ⟨k, kd, km, k0, ke⟩ := key h2 h1 d2 d1 z2 z1
  have hkh : ∀ x ∈ ball (0 : ℂ) 1, k (h x) = x := fun x hx =>
    h1.injOn (km (hm hx)) hx ((ke _ (hm hx)).trans (he x hx))
  have hnorm : ∀ x ∈ ball (0 : ℂ) 1, ‖h x‖ = ‖x‖ := by
    intro x hx
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    refine le_antisymm (Complex.norm_le_norm_of_mapsTo_ball hd
      (hm.mono_right ball_subset_closedBall) h00 hx') ?_
    have := Complex.norm_le_norm_of_mapsTo_ball kd (km.mono_right ball_subset_closedBall) k0
      (mem_ball_zero_iff.1 (hm hx))
    rwa [hkh x hx] at this
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hsl : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hd
  have hsn : ∀ x ∈ ball (0 : ℂ) 1, x ≠ 0 → ‖dslope h 0 x‖ = 1 := by
    intro x hx hx0
    rw [dslope_of_ne _ hx0, slope_def_field, h00, sub_zero, sub_zero, norm_div, hnorm x hx,
      div_self (norm_ne_zero_iff.2 hx0)]
  have hle : ∀ x ∈ ball (0 : ℂ) 1, ‖dslope h 0 x‖ ≤ 1 := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, dslope_same]
      exact Complex.norm_deriv_le_one_of_mapsTo_ball hd
        (by rw [h00]; exact hm.mono_right ball_subset_closedBall) one_pos
    · exact (hsn x hx hx0).le
  have hmax : IsMaxOn (norm ∘ dslope h 0) (ball 0 1) (1 / 2) := by
    intro x hx
    change ‖dslope h 0 x‖ ≤ ‖dslope h 0 (1 / 2)‖
    rw [hsn (1 / 2) hhalf (by norm_num)]
    exact hle x hx
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hsl hhalf hmax
  set lam : ℂ := dslope h 0 (1 / 2) with hlam
  have hlin : ∀ x ∈ ball (0 : ℂ) 1, h x = lam * x := by
    intro x hx
    have h5 := sub_smul_dslope h 0 x
    rw [hconst hx, sub_zero, h00, sub_zero] at h5
    rw [← h5, smul_eq_mul, mul_comm]
    rfl
  have hlam1 : ‖lam‖ = 1 := hsn _ hhalf (by norm_num)
  have hder : deriv (fun x => value (g1 x)) 0 = deriv (fun x => value (g2 x)) 0 * lam := by
    have hev : (fun x => value (g1 x)) =ᶠ[𝓝 0] (fun x => value (g2 x)) ∘ (fun x => lam * x) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with x hx
      simp only [Function.comp_apply, ← hlin x hx, he x hx]
    have hd2 : DifferentiableAt ℂ (fun x => value (g2 x)) (lam * 0) := by
      rw [mul_zero]
      exact d2 0 h0 (by rw [z2]; exact pt_ne_pole 0)
    have hl : HasDerivAt (fun x : ℂ => lam * x) lam 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul lam
    rw [hev.deriv_eq, deriv_comp 0 hd2 hl.differentiableAt, hl.deriv, mul_zero]
  have hlam2 : lam = 1 := by
    set a := deriv (fun x => value (g1 x)) 0 with ha
    set b := deriv (fun x => value (g2 x)) 0 with hb
    have hab : ‖a‖ = ‖b‖ := by rw [hder, norm_mul, hlam1, mul_one]
    have hpos : ∀ c : ℂ, 0 < c.re → c.im = 0 → (‖c‖ : ℂ) = c := by
      intro c hc hc'
      have hcc : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [hc'])
      rw [hcc, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have e : a = b := by rw [← hpos a p1.1 p1.2, ← hpos b p2.1 p2.2, hab]
    have hb0 : b ≠ 0 := by
      intro h
      have := p2.1
      rw [h] at this
      exact lt_irrefl _ this
    rw [e] at hder
    exact mul_left_cancel₀ hb0 (hder.symm.trans (mul_one b).symm)
  intro x hx
  rw [← he x hx, hlin x hx, hlam2, one_mul]

def closedRing (M : ℝ) : Set ℂ := {x | Real.exp (-M) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

theorem isOpen_ring (M : ℝ) : IsOpen (AnnularCut.ring M) :=
  (isOpen_lt continuous_const continuous_norm).and (isOpen_lt continuous_norm continuous_const)

theorem closure_ring {M : ℝ} (hM : 0 < M) : closure (AnnularCut.ring M) = closedRing M := by
  have hρ : Real.exp (-M) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hM)
  refine Subset.antisymm (closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).and
      (isClosed_le continuous_norm continuous_const))) fun x hx => ?_
  have hx0 : 0 < ‖x‖ := (Real.exp_pos _).trans_le hx.1
  set u : ℂ := (‖x‖⁻¹ : ℝ) • x with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  have hxu : x = (‖x‖ : ℝ) • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  have hc : Continuous fun r : ℝ => r • u := continuous_id.smul continuous_const
  have h := map_mem_closure (f := fun r : ℝ => r • u) (s := Ioo (Real.exp (-M)) 1)
    (t := AnnularCut.ring M) (x := ‖x‖) hc (by rw [closure_Ioo hρ.ne]; exact hx) fun r hr => by
      have hr0 : 0 ≤ r := (Real.exp_pos _).le.trans hr.1.le
      change Real.exp (-M) < ‖r • u‖ ∧ ‖r • u‖ < 1
      rw [norm_smul, hun, mul_one, Real.norm_of_nonneg hr0]
      exact hr
  exact (congrArg (· ∈ closure (AnnularCut.ring M)) hxu).mpr h

theorem exp_image_strip (M : ℝ) :
    Complex.exp '' {w : ℂ | w.re ∈ Ioo (-M) 0} = AnnularCut.ring M := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change Real.exp (-M) < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < 1
    rw [Complex.norm_exp]
    exact ⟨Real.exp_lt_exp.2 hw.1, Real.exp_lt_one_iff.2 hw.2⟩
  · intro hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
    change (Complex.log z).re ∈ Ioo (-M) 0
    rw [Complex.log_re]
    refine ⟨?_, Real.log_neg (norm_pos_iff.2 hz0) hz.2⟩
    have := Real.log_lt_log (Real.exp_pos _) hz.1
    rwa [Real.log_exp] at this

theorem isConnected_ring {M : ℝ} (hM : 0 < M) : IsConnected (AnnularCut.ring M) := by
  rw [← exp_image_strip]
  refine IsConnected.image ?_ _ Complex.continuous_exp.continuousOn
  have hc : Convex ℝ {w : ℂ | w.re ∈ Ioo (-M) 0} :=
    (convex_Ioo (-M) 0).linear_preimage Complex.reLm
  refine hc.isConnected ⟨((-M / 2 : ℝ) : ℂ), ?_⟩
  change ((-M / 2 : ℝ) : ℂ).re ∈ Ioo (-M) 0
  rw [Complex.ofReal_re]
  constructor <;> linarith

/-- The data of a conformal map of the ring onto `Ω`, up to the closed ring. -/
structure RingMap (M : ℝ) (Ω : Set Sph) (g : ℂ → Sph) : Prop where
  cont : ContinuousOn g (closedRing M)
  bij : BijOn g (AnnularCut.ring M) Ω
  hol : Hol g (AnnularCut.ring M)
  bd : ∀ x ∈ closedRing M, x ∉ AnnularCut.ring M → g x ∉ Ω

theorem ring_unique {M : ℝ} (hM : 0 < M) {Ω1 Ω2 : Set Sph} (h1 : IsOpen Ω1) (h2 : IsOpen Ω2)
    (h21 : Ω2ᶜ ⊆ Ω1) (hpole : pole ∉ Ω1 ∩ Ω2) (hne : (closure (Ω1 ∩ Ω2) ∩ Ω2ᶜ).Nonempty)
    {g1 g2 : ℂ → Sph} (r1 : RingMap M (Ω1 ∩ Ω2) g1) (r2 : RingMap M (Ω1 ∩ Ω2) g2)
    {y1 : Sph} (hy1 : y1 ∉ Ω1) (e1 : g1 1 = y1) (e2 : g2 1 = y1) {κ : Sph → ℂ}
    (n1 : Tendsto (fun x => κ (g1 x)) (𝓝[AnnularCut.ring M] 1) (𝓝 1))
    (n2 : Tendsto (fun x => κ (g2 x)) (𝓝[AnnularCut.ring M] 1) (𝓝 1))
    (fits : ∀ y ∈ Ioo 0 fullTurn, ∃ a ∈ Ioo 0 fullTurn,
      Tendsto (fun x => κ (g2 x)) (𝓝[AnnularCut.ring M] (cis y)) (𝓝 (cis a))) :
    EqOn g1 g2 (closedRing M) := by
  set V := AnnularCut.ring M with hVdef
  set ρ := Real.exp (-M) with hρdef
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hM)
  have hVo : IsOpen V := isOpen_ring M
  have hcl : closure V = closedRing M := closure_ring hM
  have hK : IsCompact (closedRing M) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (hcl ▸ isClosed_closure)
      fun x hx => mem_closedBall_zero_iff.2 hx.2
  have hsph : ∀ s : ℝ, s = 1 ∨ s = ρ → sphere (0 : ℂ) s ⊆ closedRing M ∧
      Disjoint (sphere (0 : ℂ) s) V := by
    intro s hs
    constructor
    · intro x hx
      rw [mem_sphere_zero_iff_norm] at hx
      change ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 1
      rcases hs with h | h <;> rw [hx, h]
      · exact ⟨hρ1.le, le_rfl⟩
      · exact ⟨le_rfl, hρ1.le⟩
    · refine disjoint_left.2 fun x hx hxV => ?_
      rw [mem_sphere_zero_iff_norm] at hx
      have h' : ρ < ‖x‖ ∧ ‖x‖ < 1 := hxV
      rcases hs with h | h <;> rw [hx, h] at h'
      · exact lt_irrefl _ h'.2
      · exact lt_irrefl _ h'.1
  have hbcl : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g → ∀ x ∈ closedRing M,
      g x ∈ closure (Ω1 ∩ Ω2) := by
    intro g r x hx
    have h := (r.cont x hx).mono (show V ⊆ closedRing M from hcl ▸ subset_closure)
    exact h.mem_closure (hcl ▸ hx) r.bij.mapsTo
  have hcirc : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g → g 1 = y1 →
      (∀ x, ‖x‖ = 1 → g x ∉ Ω1) ∧ (∀ x, ‖x‖ = ρ → g x ∉ Ω2) := by
    intro g r e
    have hpre : ∀ s : ℝ, s = 1 ∨ s = ρ → (∀ x ∈ sphere (0 : ℂ) s, g x ∉ Ω1) ∨
        ∀ x ∈ sphere (0 : ℂ) s, g x ∉ Ω2 := by
      intro s hs
      by_contra h
      rw [not_or] at h
      obtain ⟨ha, hb⟩ := h
      push Not at ha hb
      obtain ⟨a, ha, ha1⟩ := ha
      obtain ⟨b, hb, hb2⟩ := hb
      have hs0 : 0 ≤ s := by rcases hs with h | h <;> rw [h]; exacts [zero_le_one, hρ0.le]
      have hconn : IsPreconnected (g '' sphere (0 : ℂ) s) :=
        ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 hs0).isPreconnected).image
          _ (r.cont.mono (hsph s hs).1)
      obtain ⟨y, ⟨x, hx, rfl⟩, hy1', hy2'⟩ := hconn Ω1 Ω2 h1 h2
        (fun y _ => by
          by_cases h : y ∈ Ω2
          · exact Or.inr h
          · exact Or.inl (h21 h))
        ⟨g a, ⟨a, ha, rfl⟩, ha1⟩ ⟨g b, ⟨b, hb, rfl⟩, hb2⟩
      exact r.bd x ((hsph s hs).1 hx) (disjoint_left.1 (hsph s hs).2 hx) ⟨hy1', hy2'⟩
    have hy2 : y1 ∈ Ω2 := by
      by_contra h
      exact hy1 (h21 h)
    have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hout : ∀ x ∈ sphere (0 : ℂ) 1, g x ∉ Ω1 := by
      rcases hpre 1 (Or.inl rfl) with h | h
      · exact h
      · exact absurd (e ▸ hy2) (h 1 h1s)
    refine ⟨fun x hx => hout x (mem_sphere_zero_iff_norm.2 hx), fun x hx => ?_⟩
    rcases hpre ρ (Or.inr rfl) with h | h
    swap
    · exact h x (mem_sphere_zero_iff_norm.2 hx)
    exfalso
    obtain ⟨y, hy, hy2'⟩ := hne
    have hyK : y ∈ g '' closedRing M := by
      have hcpt := (hK.image_of_continuousOn r.cont).isClosed
      refine closure_minimal (fun w hw => ?_) hcpt hy
      obtain ⟨z, hz, rfl⟩ := r.bij.surjOn hw
      exact ⟨z, hcl ▸ subset_closure hz, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hyK
    have hzV : z ∉ V := fun h => hy2' (r.bij.mapsTo h).2
    have hz' : ‖z‖ = 1 ∨ ‖z‖ = ρ := by
      by_contra hc
      rw [not_or] at hc
      exact hzV ⟨lt_of_le_of_ne hz.1 (Ne.symm hc.2), lt_of_le_of_ne hz.2 hc.1⟩
    have : g z ∉ Ω1 := by
      rcases hz' with h' | h'
      · exact hout z (mem_sphere_zero_iff_norm.2 h')
      · exact h z (mem_sphere_zero_iff_norm.2 h')
    exact this (h21 hy2')
  have c1 := hcirc r1 e1
  have c2 := hcirc r2 e2
  have hnp : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g → ∀ x ∈ V, g x ≠ pole :=
    fun r x hx h => hpole (h ▸ r.bij.mapsTo hx)
  have hdv : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g →
      DifferentiableOn ℂ (fun x => value (g x)) V := fun r x hx =>
    (r.hol x hx (hnp r x hx)).differentiableWithinAt
  have hbv : InjOn (fun x => value (g2 x)) V := fun x hx y hy e => by
    refine r2.bij.injOn hx hy ?_
    have e' : value (g2 x) = value (g2 y) := e
    rw [← pt_value (hnp r2 x hx), ← pt_value (hnp r2 y hy), e']
  set E := QuantumZipper.CA.univalentOPH hVo (hdv r2) hbv with hE
  have himg : ∀ x ∈ V, value (g1 x) ∈ (fun x => value (g2 x)) '' V := by
    intro x hx
    obtain ⟨y, hy, e⟩ := r2.bij.surjOn (r1.bij.mapsTo hx)
    exact ⟨y, hy, by simp only [e]⟩
  set h : ℂ → ℂ := fun x => E.symm (value (g1 x)) with hh
  have hm : ∀ x ∈ V, h x ∈ V := fun x hx => E.map_target (himg x hx)
  have he : ∀ x ∈ V, g2 (h x) = g1 x := by
    intro x hx
    have h5 := QuantumZipper.CA.univalentOPH_apply_symm_apply hVo (hdv r2) hbv (himg x hx)
    have e' : value (g2 (h x)) = value (g1 x) := h5
    rw [← pt_value (hnp r2 _ (hm x hx)), ← pt_value (hnp r1 x hx), e']
  have hhd : DifferentiableOn ℂ h V :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm hVo (hdv r2) hbv).comp (hdv r1) himg
  have hbdry : ∀ x0 : ℂ, ∀ s : ℝ, (‖x0‖ = s ∧ (s = 1 ∨ s = ρ)) →
      Tendsto (fun x => ‖h x‖) (𝓝[V] x0) (𝓝 s) := by
    rintro x0 s ⟨hx0, hs⟩
    have hx0K : x0 ∈ closedRing M := (hsph s hs).1 (mem_sphere_zero_iff_norm.2 hx0)
    refine (tendsto_iff_ultrafilter _ _ _).2 fun F hF => ?_
    have hFV : ∀ᶠ x in (F : Filter ℂ), x ∈ V := hF self_mem_nhdsWithin
    have hmapK : ((F.map h : Ultrafilter ℂ) : Filter ℂ) ≤ 𝓟 (closedRing M) := by
      refine le_principal_iff.2 ?_
      change ∀ᶠ x in (F : Filter ℂ), h x ∈ closedRing M
      filter_upwards [hFV] with x hx
      exact hcl ▸ subset_closure (hm x hx)
    obtain ⟨x', hx'K, hx'⟩ := hK.ultrafilter_le_nhds (F.map h) hmapK
    have hFx : Tendsto h (F : Filter ℂ) (𝓝[closedRing M] x') :=
      tendsto_nhdsWithin_iff.2 ⟨hx', hFV.mono fun x hx => hcl ▸ subset_closure (hm x hx)⟩
    have hA : Tendsto (fun x => g2 (h x)) (F : Filter ℂ) (𝓝 (g2 x')) := Filter.Tendsto.comp
      (show Tendsto g2 (𝓝[closedRing M] x') (𝓝 (g2 x')) from r2.cont x' hx'K) hFx
    have hB : Tendsto g1 (F : Filter ℂ) (𝓝 (g1 x0)) :=
      (r1.cont x0 hx0K).mono_left (hF.trans (nhdsWithin_mono _
        (show V ⊆ closedRing M from hcl ▸ subset_closure)))
    have heq : g2 x' = g1 x0 :=
      tendsto_nhds_unique_of_eventuallyEq hA hB (hFV.mono fun x hx => he x hx)
    have hx0Ω : g1 x0 ∉ Ω1 ∩ Ω2 :=
      r1.bd x0 hx0K (disjoint_left.1 (hsph s hs).2 (mem_sphere_zero_iff_norm.2 hx0))
    have hx'V : x' ∉ V := fun h => hx0Ω (heq ▸ r2.bij.mapsTo h)
    have hx'n : ‖x'‖ = 1 ∨ ‖x'‖ = ρ := by
      by_contra hc
      rw [not_or] at hc
      exact hx'V ⟨lt_of_le_of_ne hx'K.1 (Ne.symm hc.2), lt_of_le_of_ne hx'K.2 hc.1⟩
    have hs' : ‖x'‖ = s := by
      rcases hs with rfl | rfl
      · rcases hx'n with h | h
        · exact h
        · have a1 : g1 x0 ∉ Ω1 := c1.1 x0 hx0
          have a2 : g2 x' ∉ Ω2 := c2.2 x' h
          rw [heq] at a2
          exact absurd (h21 a2) a1
      · rcases hx'n with h | h
        · have a1 : g1 x0 ∉ Ω2 := c1.2 x0 hx0
          have a2 : g2 x' ∉ Ω1 := c2.1 x' h
          rw [heq] at a2
          exact absurd (h21 a1) a2
        · exact h
    exact hs' ▸ Filter.Tendsto.norm (show Tendsto h (F : Filter ℂ) (𝓝 x') from hx')
  -- the quotient `h x / x` has modulus one
  have hV0 : ∀ x ∈ V, x ≠ 0 := fun x hx => norm_pos_iff.1 (hρ0.trans hx.1)
  have hVc : IsPreconnected V := (isConnected_ring hM).isPreconnected
  have hmaxm : ∀ q : ℂ → ℂ, DifferentiableOn ℂ q V →
      (∀ x0 ∈ closedRing M, x0 ∉ V → Tendsto (fun x => ‖q x‖) (𝓝[V] x0) (𝓝 1)) →
      ∀ x ∈ V, ‖q x‖ ≤ 1 := by
    intro q hq hlim x hx
    classical
    set N : ℂ → ℝ := fun x => if x ∈ V then ‖q x‖ else 1 with hN
    have hNc : ContinuousOn N (closedRing M) := by
      intro x0 hx0
      by_cases h : x0 ∈ V
      · have : N =ᶠ[𝓝 x0] fun x => ‖q x‖ := by
          filter_upwards [hVo.mem_nhds h] with y hy
          simp only [hN, if_pos hy]
        exact ((hq.differentiableAt (hVo.mem_nhds h)).continuousAt.norm.congr
          this.symm).continuousWithinAt
      · have hNx : N x0 = 1 := by simp only [hN, if_neg h]
        refine ContinuousWithinAt.mono (t := V ∪ Vᶜ) ?_ (by rw [union_compl_self]; exact subset_univ _)
        refine ContinuousWithinAt.union ?_ ?_
        · change Tendsto N (𝓝[V] x0) (𝓝 (N x0))
          rw [hNx]
          refine (hlim x0 hx0 h).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          simp only [hN, if_pos hy]
        · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun y hy => ?_) hNx
          exact if_neg hy
    obtain ⟨m, hmK, hmax⟩ := hK.exists_isMaxOn ⟨x, hcl ▸ subset_closure hx⟩ hNc
    have hNm : N m ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      have hmV : m ∈ V := by
        by_contra h
        simp only [hN, if_neg h] at hgt
        exact lt_irrefl _ hgt
      have hmq : IsMaxOn (norm ∘ q) V m := by
        intro y hy
        have h6 : N y ≤ N m := hmax (show y ∈ closedRing M from hcl ▸ subset_closure hy)
        simp only [hN, if_pos hy, if_pos hmV] at h6
        exact h6
      have hcst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hVc hVo hq hmV hmq
      have h1K : (1 : ℂ) ∈ closedRing M := by
        change ρ ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1
        rw [norm_one]; exact ⟨hρ1.le, le_rfl⟩
      have h1V : (1 : ℂ) ∉ V := fun h => by
        have h' : ‖(1 : ℂ)‖ < 1 := h.2
        rw [norm_one] at h'
        exact lt_irrefl _ h'
      have : NeBot (𝓝[V] (1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (hcl ▸ h1K)
      have hc' : Tendsto (fun y => ‖q y‖) (𝓝[V] (1 : ℂ)) (𝓝 ‖q m‖) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [hcst hy]; rfl
      have := tendsto_nhds_unique hc' (hlim 1 h1K h1V)
      simp only [hN, if_pos hmV, this] at hgt
      exact lt_irrefl _ hgt
    have := hmax (show x ∈ closedRing M from hcl ▸ subset_closure hx)
    have h5 : N x ≤ N m := this
    simp only [hN, if_pos hx] at h5
    exact h5.trans (by simpa only [hN] using hNm)
  have hbn : ∀ x0 ∈ closedRing M, x0 ∉ V → ‖x0‖ = 1 ∨ ‖x0‖ = ρ := by
    intro x0 hx0 h
    by_contra hc
    rw [not_or] at hc
    exact h ⟨lt_of_le_of_ne hx0.1 (Ne.symm hc.2), lt_of_le_of_ne hx0.2 hc.1⟩
  set q : ℂ → ℂ := fun x => h x / x with hq
  have hqd : DifferentiableOn ℂ q V := hhd.div differentiableOn_id hV0
  have hqd' : DifferentiableOn ℂ (fun x => x / h x) V :=
    differentiableOn_id.div hhd fun x hx => hV0 _ (hm x hx)
  have hlimq : ∀ x0 ∈ closedRing M, x0 ∉ V → Tendsto (fun x => ‖q x‖) (𝓝[V] x0) (𝓝 1) := by
    intro x0 hx0 hxV
    have hs0 : ‖x0‖ ≠ 0 := (hρ0.trans_le hx0.1).ne'
    have h5 := (hbdry x0 ‖x0‖ ⟨rfl, hbn x0 hx0 hxV⟩).div
      (continuous_norm.continuousAt.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℂ => ‖x‖)
        (𝓝[V] x0) (𝓝 ‖x0‖)) hs0
    rw [div_self hs0] at h5
    exact h5.congr fun x => (norm_div _ _).symm
  have hlimq' : ∀ x0 ∈ closedRing M, x0 ∉ V →
      Tendsto (fun x => ‖x / h x‖) (𝓝[V] x0) (𝓝 1) := by
    intro x0 hx0 hxV
    have h5 := (hlimq x0 hx0 hxV).inv₀ one_ne_zero
    rw [inv_one] at h5
    refine h5.congr fun x => ?_
    rw [hq, ← norm_inv, inv_div]
  have hq1 : ∀ x ∈ V, ‖q x‖ = 1 := by
    intro x hx
    have a := hmaxm q hqd hlimq x hx
    have b := hmaxm _ hqd' hlimq' x hx
    refine le_antisymm a ?_
    have hpos : 0 < ‖q x‖ :=
      norm_pos_iff.2 (div_ne_zero (hV0 _ (hm x hx)) (hV0 x hx))
    have : ‖x / h x‖ = ‖q x‖⁻¹ := by rw [hq, ← norm_inv, inv_div]
    rw [this] at b
    exact (inv_le_one₀ hpos).1 b
  obtain ⟨x1, hx1⟩ := (isConnected_ring hM).nonempty
  have hqc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hVc hVo hqd hx1
    (fun y hy => by
      change ‖q y‖ ≤ ‖q x1‖
      rw [hq1 y hy, hq1 x1 hx1])
  set lam : ℂ := q x1 with hlam
  have hlam1 : ‖lam‖ = 1 := hq1 x1 hx1
  have hlin : ∀ x ∈ V, g1 x = g2 (lam * x) := by
    intro x hx
    have h5 : q x = lam := hqc hx
    rw [← he x hx, ← h5, hq]
    simp only [div_mul_cancel₀ _ (hV0 x hx)]
  have h1K : (1 : ℂ) ∈ closedRing M := by
    change ρ ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1
    rw [norm_one]; exact ⟨hρ1.le, le_rfl⟩
  have hne1 : NeBot (𝓝[V] (1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (hcl ▸ h1K)
  have hlam2 : lam = 1 := by
    by_contra hl
    have hcis : cis (Complex.arg lam) = lam := by
      have := Complex.norm_mul_exp_arg_mul_I lam
      rwa [hlam1, Complex.ofReal_one, one_mul] at this
    have harg : Complex.arg lam ≠ 0 := fun h => hl (by
      rw [← hcis, h]; simp [cis])
    obtain ⟨y, hy, hyl⟩ : ∃ y ∈ Ioo 0 fullTurn, cis y = lam := by
      rcases lt_or_gt_of_ne harg with h | h
      · refine ⟨Complex.arg lam + 2 * π, ⟨?_, ?_⟩, ?_⟩
        · linarith [Complex.neg_pi_lt_arg lam, Real.pi_pos]
        · unfold fullTurn; linarith
        · refine Eq.trans ?_ hcis
          unfold cis
          rw [Complex.ofReal_add, add_mul, Complex.exp_add]
          push_cast
          rw [Complex.exp_two_pi_mul_I, mul_one]
      · exact ⟨Complex.arg lam, ⟨h, lt_of_le_of_lt (Complex.arg_le_pi lam)
          (by unfold fullTurn; linarith [Real.pi_pos])⟩, hcis⟩
    obtain ⟨a, ha, hlim⟩ := fits y hy
    rw [hyl] at hlim
    have hmul : Tendsto (fun x => lam * x) (𝓝[V] 1) (𝓝[V] lam) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun x => lam * x) (𝓝 1) (𝓝 (lam * 1)) :=
          (continuous_const.mul continuous_id).tendsto 1
        rw [mul_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : ρ < ‖x‖ ∧ ‖x‖ < 1 := hx
        change ρ < ‖lam * x‖ ∧ ‖lam * x‖ < 1
        rwa [norm_mul, hlam1, one_mul]
    have h5 : Tendsto (fun x => κ (g1 x)) (𝓝[V] 1) (𝓝 (cis a)) := by
      refine (hlim.comp hmul).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Function.comp_apply, hlin x hx]
    have h6 : cis a = 1 := tendsto_nhds_unique h5 n1
    unfold cis at h6
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h6
    have h7 : a = n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have ha1 : (0 : ℝ) < n * (2 * π) := h7 ▸ ha.1
    have ha2 : (n : ℝ) * (2 * π) < 2 * π := h7 ▸ ha.2
    have hπ : (0 : ℝ) < 2 * π := by positivity
    have n1' : (0 : ℝ) < n := pos_of_mul_pos_left ha1 hπ.le
    have n2' : (n : ℝ) < 1 := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) hπ.le
      rw [one_mul] at this
      linarith
    have m1 : (0 : ℤ) < n := by exact_mod_cast n1'
    have m2 : n < 1 := by exact_mod_cast n2'
    omega
  have heq : EqOn g1 g2 V := fun x hx => by rw [hlin x hx, hlam2, one_mul]
  exact heq.of_subset_closure r1.cont r2.cont (hcl ▸ subset_closure) (hcl ▸ Subset.rfl)

/-! ### Components that move with a compact set -/

theorem isOpen_comp_compl {P : Type*} [TopologicalSpace P] (S : P → Set Sph)
    (hSc : ∀ p, IsClosed (S p)) (hS : ∀ K : Set Sph, IsCompact K → IsOpen {p | Disjoint K (S p)})
    (z0 : Sph) : IsOpen {q : P × Sph | q.2 ∈ connectedComponentIn (S q.1)ᶜ z0} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨p, y⟩ (hy : y ∈ connectedComponentIn (S p)ᶜ z0)
  set C := connectedComponentIn (S p)ᶜ z0 with hC
  have hCo : IsOpen C := (hSc p).isOpen_compl.connectedComponentIn
  have hz0S : z0 ∈ (S p)ᶜ := by
    by_contra h
    rw [hC, connectedComponentIn_eq_empty h] at hy
    exact hy
  have hz0 : z0 ∈ C := mem_connectedComponentIn hz0S
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have hnb : ∀ y ∈ C, ∃ V : Set Sph, IsOpen V ∧ y ∈ V ∧ IsPreconnected (closure V) ∧
      closure V ⊆ C := by
    intro y hy
    obtain ⟨t, ht, htc, htC⟩ := exists_mem_nhds_isClosed_subset (hCo.mem_nhds hy)
    have hyt : y ∈ interior t := mem_interior_iff_mem_nhds.2 ht
    refine ⟨connectedComponentIn (interior t) y, isOpen_interior.connectedComponentIn,
      mem_connectedComponentIn hyt, isPreconnected_connectedComponentIn.closure, ?_⟩
    exact (closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) htc).trans htC
  set A := {y : Sph | ∃ K : Set Sph, IsCompact K ∧ IsPreconnected K ∧ K ⊆ C ∧ z0 ∈ K ∧ K ∈ 𝓝 y}
    with hA
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro a ⟨K, h1, h2, h3, h4, h5⟩
    filter_upwards [eventually_mem_nhds_iff.2 h5] with b hb
    exact ⟨K, h1, h2, h3, h4, hb⟩
  have h0A : z0 ∈ A := by
    obtain ⟨V, hVo, hyV, hVp, hVC⟩ := hnb z0 hz0
    exact ⟨closure V, isClosed_closure.isCompact, hVp, hVC, subset_closure hyV,
      mem_of_superset (hVo.mem_nhds hyV) subset_closure⟩
  have hCA : C ⊆ A := by
    refine hCp.subset_of_closure_inter_subset hAo ⟨z0, hz0, h0A⟩ ?_
    rintro a ⟨haA, haC⟩
    obtain ⟨V, hVo, haV, hVp, hVC⟩ := hnb a haC
    obtain ⟨b, hbV, K, h1, h2, h3, h4, h5⟩ := mem_closure_iff.1 haA V hVo haV
    refine ⟨K ∪ closure V, h1.union isClosed_closure.isCompact,
      h2.union b (mem_of_mem_nhds h5) (subset_closure hbV) hVp, union_subset h3 hVC, Or.inl h4,
      mem_of_superset (hVo.mem_nhds haV) (subset_closure.trans subset_union_right)⟩
  obtain ⟨K, h1, h2, h3, h4, h5⟩ := hCA hy
  have hd : Disjoint K (S p) :=
    disjoint_left.2 fun a ha => connectedComponentIn_subset _ _ (h3 ha)
  refine mem_of_superset (prod_mem_nhds ((hS K h1).mem_nhds hd) h5) ?_
  rintro ⟨p', y'⟩ ⟨hp', hy'⟩
  exact h2.subset_connectedComponentIn h4 (fun a ha => disjoint_left.1 hp' ha) hy'

theorem isOpen_range_disjoint {K : Set Sph} (hK : IsCompact K) :
    IsOpen {p : RawCurve | Disjoint K (range p)} := by
  have h : {p : RawCurve | Disjoint K (range p)} = {p : RawCurve | MapsTo p univ Kᶜ} := by
    ext p
    constructor
    · intro h u _ hu
      exact disjoint_left.1 h hu ⟨u, rfl⟩
    · intro h
      refine disjoint_left.2 fun a ha => ?_
      rintro ⟨u, rfl⟩
      exact h (mem_univ u) ha
  rw [h]
  exact ContinuousMap.isOpen_setOf_mapsTo isCompact_univ hK.isClosed.isOpen_compl

theorem isClosed_range_raw (p : RawCurve) : IsClosed (range p) :=
  (isCompact_range p.continuous).isClosed

/-! ### The trace of a curve given by a path -/

theorem range_subset_of_cost {f g : RawCurve} (h : matchCost f g = 0) : range f ⊆ range g := by
  letI := CurveBorel.sphMetric
  rintro _ ⟨u, rfl⟩
  rw [← (isClosed_range_raw g).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (f := f) (g := g) (r := ε) (by rw [h]; exact hε)
  exact ⟨g (e u), ⟨e u, rfl⟩, ((CurveBorel.dist_le_sdist _ _).trans
    (CurveBorel.le_mc f g e u)).trans_lt he⟩

theorem trace_ofRaw (p : RawCurve) : (Curve.ofRaw p).trace = range p := by
  set c := Curve.ofRaw p with hc
  have h1 : c.trace = range c.rep := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, (IGBlueprint.Lib.N17_2Chart.run_coe c ⟨u, hu⟩).symm⟩
    · rintro _ ⟨u, rfl⟩
      exact IGBlueprint.Lib.N17_2Chart.rep_mem_trace c u
  have h2 : Curve.ofRaw c.rep = Curve.ofRaw p := IGBlueprint.Lib.N17_2Chart.ofRaw_rep c
  rw [h1]
  exact Subset.antisymm
    (range_subset_of_cost (CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h2)))
    (range_subset_of_cost (CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h2.symm)))

/-! ### The path of a ray up to a time -/

theorem continuous_stubFun {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    Continuous fun u : ℝ => if u ≤ 0 then (0 : ℂ) else η (T + Real.log u) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases lt_trichotomy u 0 with hu | hu | hu
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [Iio_mem_nhds hu] with v (hv : v < 0)
    rw [if_pos hv.le]
  · subst hu
    rw [ContinuousAt, if_pos le_rfl, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h0 ε hε)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.exp_pos (N - T))] with v hv
    split_ifs with h
    · simpa using hε
    · have hv0 : 0 < v := not_le.1 h
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hv0.le] at hv
      have := (Real.log_lt_iff_lt_exp hv0).2 hv
      exact hN _ (by linarith)
  · have h : ContinuousAt (fun v : ℝ => η (T + Real.log v)) u :=
      hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hu.ne'))
    refine h.congr ?_
    filter_upwards [Ioi_mem_nhds hu] with v (hv : 0 < v)
    rw [if_neg (not_le.2 hv)]

noncomputable def stubPath (η : ℝ → ℂ) (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    RawCurve :=
  ⟨fun u => pt (if (u : ℝ) ≤ 0 then 0 else η (T + Real.log u)),
    isOpenEmbedding_pt.continuous.comp
      ((continuous_stubFun hη h0 T).comp continuous_subtype_val)⟩

theorem stubPath_apply {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ)
    (u : unitInterval) : stubPath η hη h0 T u =
      if (u : ℝ) ≤ 0 then pt 0 else pt (η (T + Real.log u)) := by
  change pt (if (u : ℝ) ≤ 0 then 0 else η (T + Real.log u)) = _
  split_ifs <;> rfl

theorem range_stubPath {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    range (stubPath η hη h0 T) = pt '' insert 0 (η '' Iic T) := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    rw [stubPath_apply]
    split_ifs with h
    · exact ⟨0, mem_insert _ _, rfl⟩
    · refine ⟨_, mem_insert_of_mem _ ⟨T + Real.log u, ?_, rfl⟩, rfl⟩
      have := Real.log_nonpos (not_le.1 h).le u.2.2
      exact mem_Iic.2 (by linarith)
  · rintro _ ⟨z, hz, rfl⟩
    rcases mem_insert_iff.1 hz with rfl | ⟨s, hs, rfl⟩
    · refine ⟨0, ?_⟩
      rw [stubPath_apply, if_pos (le_of_eq (by rfl))]
    · have hu : Real.exp (s - T) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by have := mem_Iic.1 hs; linarith)⟩
      refine ⟨⟨_, hu⟩, ?_⟩
      rw [stubPath_apply]
      change (if Real.exp (s - T) ≤ 0 then pt 0 else pt (η (T + Real.log (Real.exp (s - T))))) = _
      rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]

theorem prefixTo_eq_ofRaw {e : PlaneRay} (hη : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (T : ℝ) : e.prefixTo T = Curve.ofRaw (stubPath e.η hη h0 T) :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => stubPath_apply hη h0 T u

/-! ### Limits along an open set, through a dense sequence -/

theorem tendsto_inverse_iff {f : SphereMap} {U : Set Sph} (hf : Extended f disc U) {S : Set ℂ}
    (hS : IsOpen S) {F : ℂ → Sph} (hF : ContinuousOn F S) (hm : MapsTo F S U) (zs c : ℂ)
    {d : ℕ → ℂ} (hd : DenseRange d) :
    Tendsto (fun x => value (InverseOn f disc (F x))) (𝓝[S] zs) (𝓝 c) ↔
      ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ S → dist (d n) zs < 1 / (k + 1) →
        ∃ w ∈ closedBall (0 : ℂ) 1, dist w c ≤ 1 / (m + 1) ∧ f (pt w) = F (d n) := by
  have hb : closure (ball (0 : ℂ) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  obtain ⟨hc, hbij, -, hbd⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hb hf
  rw [hcl] at hc hbd
  have hinv : ∀ x ∈ S, ∃ w ∈ ball (0 : ℂ) 1, f (pt w) = F x ∧
      value (InverseOn f disc (F x)) = w := by
    intro x hx
    obtain ⟨w, hw, hfw⟩ := hbij.surjOn (hm hx)
    have hex : ∃ y, y ∈ disc ∧ f y = F x := ⟨pt w, mem_image_of_mem pt hw, hfw⟩
    obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
    obtain ⟨w', hw', he⟩ := h1
    refine ⟨w', hw', ?_, ?_⟩
    · rw [he]; exact h2
    · unfold InverseOn
      rw [← he]; rfl
  constructor
  · intro h m
    have hm' : (0 : ℝ) < 1 / (m + 1) := by positivity
    obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.1 h _ hm'
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun n hn hdist => ?_⟩
    obtain ⟨w, hw, hfw, hv⟩ := hinv _ hn
    have := hδ' hn (hdist.trans hk)
    rw [hv] at this
    exact ⟨w, ball_subset_closedBall hw, this.le, hfw⟩
  · intro h
    refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
    obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h m
    refine ⟨1 / (k + 1), by positivity, fun x hx hdist => ?_⟩
    obtain ⟨w, hw, hfw, hv⟩ := hinv x hx
    rw [hv]
    set C := (fun w => f (pt w)) '' (closedBall c (1 / (m + 1)) ∩ closedBall 0 1) with hC
    have hCc : IsClosed C :=
      (((isCompact_closedBall _ _).inter_left isClosed_closedBall).image_of_continuousOn
        (hc.mono inter_subset_right)).isClosed
    have hFx : F x ∈ C := by
      set T := S ∩ ball zs (1 / (k + 1)) with hT
      have hTo : IsOpen T := hS.inter isOpen_ball
      have hxT : x ∈ T := ⟨hx, hdist⟩
      have hxc : x ∈ closure (T ∩ range d) := hd.open_subset_closure_inter hTo hxT
      have : NeBot (𝓝[T ∩ range d] x) := mem_closure_iff_nhdsWithin_neBot.1 hxc
      have ht : Tendsto F (𝓝[T ∩ range d] x) (𝓝 (F x)) :=
        ((hF.continuousAt (hS.mem_nhds hx)).tendsto).mono_left nhdsWithin_le_nhds
      refine hCc.mem_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨⟨hyS, hyb⟩, n, rfl⟩ := hy
      obtain ⟨w', hw', hdw, hfw'⟩ := hk n hyS hyb
      exact ⟨w', ⟨hdw, hw'⟩, hfw'⟩
    obtain ⟨w', ⟨hw'1, hw'2⟩, hfw'⟩ := hFx
    have hw'b : w' ∈ ball (0 : ℂ) 1 := by
      by_contra hn
      refine hbd w' hw'2 hn ?_
      rw [show f (pt w') = F x from hfw']
      exact hm hx
    have : w' = w := hbij.injOn hw'b hw (hfw'.trans hfw.symm)
    rw [this] at hw'1
    exact (mem_closedBall.1 hw'1).trans_lt hm'

/-! ### Derivatives at the centre as circle integrals -/

theorem value_invert (p : Sph) : value (invert p) = (value p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty =>
    change (0 : ℂ) = (0 : ℂ)⁻¹
    rw [inv_zero]
  | coe z =>
    change value (if z = 0 then pole else pt z⁻¹) = z⁻¹
    split_ifs with h
    · rw [h, inv_zero]; rfl
    · rfl

noncomputable def circleD (h : ℂ → ℂ) : ℂ :=
  (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), 1 / 2), ((z - 0) ^ 2)⁻¹ • h z

theorem circleD_congr {h h' : ℂ → ℂ} (he : EqOn h h' (closedBall 0 1)) :
    circleD h = circleD h' := by
  unfold circleD
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun z hz => ?_
  have hz' : z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_sphere] at hz
    rw [mem_closedBall, hz]; norm_num
  simp only [he hz']

theorem circleD_eq_deriv {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1)) :
    circleD h = deriv h 0 :=
  Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable isOpen_ball
    (closedBall_subset_ball (by norm_num)) hd (mem_ball_self (by norm_num))

theorem circleD_value {f : SphereMap} {U : Set Sph} (hf : Extended f disc U) (hU : pole ∉ U) :
    circleD (fun z => value (f (pt z))) = deriv (localCoord f) 0 := by
  refine circleD_eq_deriv fun z hz => ?_
  have hz' : pt z ∈ disc := mem_image_of_mem pt hz
  refine (hf.1.2.2.2.2 z hz' fun h => hU ?_).differentiableWithinAt
  rw [← h]
  exact hf.1.2.2.1.mapsTo hz'

theorem circleD_invValue {f : SphereMap} {U : Set Sph} (hf : Extended f disc U)
    (h0 : f (pt 0) = pole) (hU : pt 0 ∉ U) :
    circleD (fun z => (value (f (pt z)))⁻¹) = deriv (localCoord (invert ∘ f)) 0 := by
  have he : localCoord (invert ∘ f) = fun z => (value (f (pt z)))⁻¹ := by
    funext z
    exact value_invert _
  rw [he]
  have hb : closure (ball (0 : ℂ) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  obtain ⟨hc, hbij, hh, -⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hb hf
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine circleD_eq_deriv ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (isOpen_ball.mem_nhds h0b)).1 ⟨?_, ?_⟩)
  · rintro z ⟨hz, hz0 : z ≠ 0⟩
    have hp : f (pt z) ≠ pole := fun h => hz0 (hbij.injOn hz h0b (h.trans h0.symm))
    have h0' : value (f (pt z)) ≠ 0 := fun h => hU (by
      have := hbij.mapsTo hz
      have e := pt_value hp
      rw [h] at e
      rwa [e])
    exact ((hh z hz hp).inv h0').differentiableWithinAt
  · have hco : ContinuousAt (fun z => f (pt z)) 0 :=
      (hc.mono subset_closure).continuousAt (isOpen_ball.mem_nhds h0b)
    have hne : f (pt 0) ≠ pt 0 := by
      rw [h0]; exact (pt_ne_pole 0).symm
    have := ContinuousAt.comp (f := fun z : ℂ => f (pt z)) (x := (0 : ℂ)) (continuousAt_invValue hne) hco
    exact this.congr (Eventually.of_forall fun z => rfl)

/-! ### The ring and its strip -/

theorem map_strip_nhds (M : ℝ) (w0 : ℂ) :
    map (fun w => Complex.exp (w - M)) (𝓝[{w : ℂ | w.re ∈ Ioo 0 M}] w0) =
      𝓝[AnnularCut.ring M] (Complex.exp (w0 - M)) := by
  have hpre : (fun w : ℂ => Complex.exp (w - M)) ⁻¹' AnnularCut.ring M =
      {w : ℂ | w.re ∈ Ioo 0 M} := by
    ext w
    change (Real.exp (-M) < ‖Complex.exp (w - M)‖ ∧ ‖Complex.exp (w - M)‖ < 1) ↔
      (0 < w.re ∧ w.re < M)
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_exp,
      Real.exp_lt_one_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hd : HasStrictDerivAt (fun w : ℂ => Complex.exp (w - M))
      (Complex.exp (w0 - M) * 1) w0 :=
    (Complex.hasStrictDerivAt_exp (w0 - M)).comp w0 ((hasStrictDerivAt_id w0).sub_const _)
  have hm := hd.map_nhds_eq (mul_ne_zero (Complex.exp_ne_zero _) one_ne_zero)
  rw [← hpre, nhdsWithin, nhdsWithin, ← comap_principal, Filter.push_pull, hm]

theorem tendsto_strip_iff (M : ℝ) (w0 : ℂ) {β : Type*} (g : ℂ → β) (l : Filter β) :
    Tendsto (fun w => g (Complex.exp (w - M))) (𝓝[{w : ℂ | w.re ∈ Ioo 0 M}] w0) l ↔
      Tendsto g (𝓝[AnnularCut.ring M] (Complex.exp (w0 - M))) l := by
  rw [← map_strip_nhds M w0, tendsto_map'_iff]
  rfl

theorem exp_strip_mem {M : ℝ} {w : ℂ} (hw : w.re ∈ Ioo 0 M) :
    Complex.exp (w - M) ∈ AnnularCut.ring M := by
  have h1 := hw.1
  have h2 := hw.2
  change Real.exp (-M) < ‖Complex.exp (w - M)‖ ∧ ‖Complex.exp (w - M)‖ < 1
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_exp, Real.exp_lt_one_iff]
  exact ⟨by linarith, by linarith⟩

theorem ringMap_of_extended {M : ℝ} (hM : 0 < M) {Ω : Set Sph} {f : SphereMap}
    (hf : Extended f (pt '' AnnularCut.ring M) Ω) : RingMap M Ω (fun z => f (pt z)) := by
  have hcl := closure_ring hM
  have hb : closure (AnnularCut.ring M) ⊆ closedBall 0 1 := by
    rw [hcl]; exact fun x hx => mem_closedBall_zero_iff.2 hx.2
  obtain ⟨hc, hbij, hh, hbd⟩ := ext_facts (isOpen_ring M) hb hf
  rw [hcl] at hc hbd
  exact ⟨hc, hbij, hh, hbd⟩

/-! ### Charts of the closed disc and of the closed ring -/

abbrev K1 : Type := closedBall (0 : ℂ) 1

abbrev K2 : Type := unitInterval × sphere (0 : ℂ) 1

noncomputable def proj (x : ℂ) : K1 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have h : (0 : ℝ) < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩

theorem continuous_proj : Continuous proj := by
  refine Continuous.subtype_mk ?_ _
  refine ((continuous_const.max continuous_norm).inv₀ fun x => ?_).smul continuous_id
  exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem proj_val {x : ℂ} (h : x ∈ closedBall (0 : ℂ) 1) : (proj x : ℂ) = x := by
  change (max 1 ‖x‖)⁻¹ • x = x
  rw [max_eq_left (mem_closedBall_zero_iff.1 h), inv_one, one_smul]

theorem proj_coe (w : K1) : proj (w : ℂ) = w := Subtype.ext (proj_val w.2)

noncomputable def dirS (z : ℂ) : sphere (0 : ℂ) 1 :=
  ⟨if z = 0 then 1 else ‖z‖⁻¹ • z, by
    rw [mem_sphere_zero_iff_norm]
    split_ifs with h
    · exact norm_one
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem measurable_dirS : Measurable dirS := by
  refine Measurable.subtype_mk ?_
  exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
    (measurable_norm.inv.smul measurable_id)

theorem continuousOn_dirS : ContinuousOn dirS {z | z ≠ 0} := by
  rw [continuousOn_iff_continuous_restrict]
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun z : {z : ℂ | z ≠ 0} => ‖(z : ℂ)‖⁻¹ • (z : ℂ) :=
    ((continuous_subtype_val.norm).inv₀ fun z => norm_ne_zero_iff.2 z.2).smul
      continuous_subtype_val
  refine h.congr fun z => ?_
  exact (if_neg z.2).symm

noncomputable def rc (L : ℝ) (z : ℂ) : K2 :=
  (projIcc 0 1 zero_le_one (-Real.log ‖z‖ / Real.exp L), dirS z)

theorem measurable_rc : Measurable fun p : ℝ × ℂ => rc p.1 p.2 := by
  refine Measurable.prodMk ?_ (measurable_dirS.comp measurable_snd)
  refine continuous_projIcc.measurable.comp (Measurable.div ?_ ?_)
  · exact ((Real.measurable_log.comp measurable_snd.norm)).neg
  · exact Real.measurable_exp.comp measurable_fst

theorem continuousOn_rc (L : ℝ) : ContinuousOn (rc L) {z | z ≠ 0} := by
  refine ContinuousOn.prodMk ?_ continuousOn_dirS
  refine continuous_projIcc.comp_continuousOn (ContinuousOn.div_const ?_ _)
  exact ((continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz)).neg

theorem continuousOn_rc2 {P : Type*} [TopologicalSpace P] {l : P → ℝ} (hl : Continuous l) :
    ContinuousOn (fun p : P × ℂ => rc (l p.1) p.2) {p | p.2 ≠ 0} := by
  refine ContinuousOn.prodMk ?_
    (continuousOn_dirS.comp continuous_snd.continuousOn fun p hp => hp)
  refine continuous_projIcc.comp_continuousOn (ContinuousOn.div ?_ ?_ fun p _ => ?_)
  · exact ((continuous_snd.norm.continuousOn.log fun p hp => norm_ne_zero_iff.2 hp)).neg
  · exact (Real.continuous_exp.comp (hl.comp continuous_fst)).continuousOn
  · exact (Real.exp_pos _).ne'

noncomputable def ringPt (M : ℝ) (p : K2) : ℂ := Real.exp (-M * (p.1 : ℝ)) • (p.2 : ℂ)

theorem continuous_ringPt (M : ℝ) : Continuous (ringPt M) := by
  unfold ringPt
  fun_prop

theorem ringPt_mem {M : ℝ} (hM : 0 < M) (p : K2) : ringPt M p ∈ closedRing M := by
  have h1 : ‖ringPt M p‖ = Real.exp (-M * (p.1 : ℝ)) := by
    unfold ringPt
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2.2, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (-M) ≤ ‖ringPt M p‖ ∧ ‖ringPt M p‖ ≤ 1
  rw [h1]
  refine ⟨Real.exp_le_exp.2 ?_, Real.exp_le_one_iff.2 ?_⟩
  · have := mul_le_mul_of_nonneg_left p.1.2.2 hM.le
    linarith
  · have := mul_nonneg hM.le p.1.2.1
    linarith

theorem ringPt_rc {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z ∈ closedRing M) :
    ringPt M (rc (Real.log M) z) = z := by
  have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz.1
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hlog1 : -M ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hz0).2 hz.1
  have hlog2 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz0.le hz.2
  have hr : -Real.log ‖z‖ / M ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hM.le, (div_le_one hM).2 (by linarith)⟩
  unfold ringPt rc
  dsimp only
  rw [Real.exp_log hM, projIcc_of_mem zero_le_one hr]
  change Real.exp (-M * (-Real.log ‖z‖ / M)) • (if z = 0 then (1 : ℂ) else ‖z‖⁻¹ • z) = z
  rw [if_neg hzne, show -M * (-Real.log ‖z‖ / M) = Real.log ‖z‖ by field_simp,
    Real.exp_log hz0, smul_smul, mul_inv_cancel₀ hz0.ne', one_smul]

theorem isClosed_hit (r : ℝ) :
    IsClosed {p : C(K1, Sph) × ℂ × Sph | ∃ w : K1, dist (w : ℂ) p.2.1 ≤ r ∧ p.1 w = p.2.2} := by
  have h : IsClosed {q : (C(K1, Sph) × ℂ × Sph) × K1 |
      dist (q.2 : ℂ) q.1.2.1 ≤ r ∧ q.1.1 q.2 = q.1.2.2} := by
    have h1 : Continuous fun q : (C(K1, Sph) × ℂ × Sph) × K1 => dist (q.2 : ℂ) q.1.2.1 :=
      (continuous_subtype_val.comp continuous_snd).dist
        (continuous_fst.comp (continuous_snd.comp continuous_fst))
    refine IsClosed.inter (isClosed_le h1 continuous_const) (isClosed_eq ?_ ?_)
    · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_fst)
  have e : {p : C(K1, Sph) × ℂ × Sph | ∃ w : K1, dist (w : ℂ) p.2.1 ≤ r ∧ p.1 w = p.2.2} =
      Prod.fst '' {q : (C(K1, Sph) × ℂ × Sph) × K1 |
        dist (q.2 : ℂ) q.1.2.1 ≤ r ∧ q.1.1 q.2 = q.1.2.2} := by
    ext p
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(p, w), hw, rfl⟩
    · rintro ⟨⟨p', w⟩, hw, rfl⟩
      exact ⟨w, hw⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ h

/-! ### The Borel code of the cut condition -/

set_option maxHeartbeats 1000000 in
attribute [local irreducible] rc proj exteriorTipM in
theorem cutBorel : CutBorel := by
  letI := CurveBorel.sphMetric
  haveI := CurveBorel.sph_secondCountable
  haveI : PolishSpace Sph := inferInstance
  haveI : PolishSpace RawCurve := inferInstance
  haveI : PolishSpace C(K1, Sph) := inferInstance
  haveI : PolishSpace C(K2, Sph) := inferInstance
  haveI : PolishSpace C(ℝ, ℂ) := inferInstance
  letI : MeasurableSpace RawCurve := borel _
  haveI : BorelSpace RawCurve := ⟨rfl⟩
  set d : ℕ → ℂ := denseSeq ℂ with hd
  set du : ℕ → unitInterval := denseSeq unitInterval with hdu
  set P1 : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → RawCurve := fun x => x.2.1.1 with hP1
  set P2 : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → RawCurve := fun x => x.2.1.2.1 with hP2
  set S : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → RawCurve := fun x => x.2.1.2.2 with hS
  set G : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph) := fun x => x.2.2.1.1 with hG
  set F : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K2, Sph) := fun x => x.2.2.1.2.1 with hF
  set E : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph) := fun x => x.2.2.1.2.2 with hE
  set η : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(ℝ, ℂ) := fun x => x.2.2.2 with hη
  have mP1 : Measurable P1 := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have mP2 : Measurable P2 :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have mS : Measurable S :=
    measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have mG : Measurable G :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have mF : Measurable F := measurable_fst.comp
    (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have mE : Measurable E := measurable_snd.comp
    (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have mη : Measurable η := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have mobs : Measurable fun I : AnnularCut =>
      (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) := comap_measurable _
  have mI : Measurable fun x : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) => x.1.1 :=
    measurable_fst.comp measurable_fst
  have mpaths : Measurable fun I : AnnularCut => I.outer.paths := by
    have h1 : Measurable fun M : OuterObservation =>
        (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots) := comap_measurable _
    exact (measurable_fst.comp h1).comp (measurable_fst.comp mobs)
  have mstub : Measurable fun I : AnnularCut => I.stub :=
    measurable_fst.comp (measurable_snd.comp mobs)
  have mtime : Measurable fun I : AnnularCut => I.time :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp mobs))
  have mmod : Measurable fun I : AnnularCut => I.modulus :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mobs)))
  have mdrv : Measurable fun I : AnnularCut => I.driver := measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mobs))))
  have mU : Measurable fun x : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) => x.1.2 :=
    measurable_snd.comp measurable_fst
  set T : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → ℝ := fun x => x.1.1.time with hT
  set M : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → ℝ := fun x => x.1.1.modulus with hMdef
  have mT : Measurable T := mtime.comp mI
  have mM : Measurable M := mmod.comp mI
  -- the open sets of the three codes
  set VG : Set ((RawCurve × RawCurve) × ℂ) := {p | p.2 ∈ ball (0 : ℂ) 1} with hVG
  set ClG : Set ((RawCurve × RawCurve) × ℂ) := {p | p.2 ∈ closedBall (0 : ℂ) 1} with hClG
  set OG : Set ((RawCurve × RawCurve) × Sph) :=
    {p | p.2 ∈ connectedComponentIn (range p.1.1 ∪ range p.1.2)ᶜ (pt 0)} with hOG
  set VF : Set (((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ) :=
    {p | p.2 ∈ AnnularCut.ring (Real.exp p.1.2)} with hVF
  set ClF : Set (((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ) :=
    {p | p.2 ∈ closedRing (Real.exp p.1.2)} with hClF
  set OF : Set (((RawCurve × RawCurve × RawCurve) × ℝ) × Sph) :=
    {p | p.2 ∈ connectedComponentIn (range p.1.1.1 ∪ range p.1.1.2.1)ᶜ (pt 0) ∧
      p.2 ∈ connectedComponentIn (range p.1.1.2.2)ᶜ pole} with hOF
  set VE : Set (RawCurve × ℂ) := {p | p.2 ∈ ball (0 : ℂ) 1} with hVE
  set ClE : Set (RawCurve × ℂ) := {p | p.2 ∈ closedBall (0 : ℂ) 1} with hClE
  set OE : Set (RawCurve × Sph) := {p | p.2 ∈ connectedComponentIn (range p.1)ᶜ pole} with hOE
  have hOGo : IsOpen OG := by
    refine isOpen_comp_compl (fun p : RawCurve × RawCurve => range p.1 ∪ range p.2)
      (fun p => (isClosed_range_raw _).union (isClosed_range_raw _)) (fun K hK => ?_) (pt 0)
    have e : {p : RawCurve × RawCurve | Disjoint K (range p.1 ∪ range p.2)} =
        (Prod.fst ⁻¹' {p : RawCurve | Disjoint K (range p)}) ∩
          (Prod.snd ⁻¹' {p : RawCurve | Disjoint K (range p)}) := by
      ext p
      exact disjoint_union_right
    rw [e]
    exact ((isOpen_range_disjoint hK).preimage continuous_fst).inter
      ((isOpen_range_disjoint hK).preimage continuous_snd)
  have hOEo : IsOpen OE := isOpen_comp_compl (fun p : RawCurve => range p)
    (fun p => isClosed_range_raw _) (fun K hK => isOpen_range_disjoint hK) pole
  have hOFo : IsOpen OF := by
    have h1 : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × Sph =>
        (((p.1.1.1, p.1.1.2.1), p.2) : (RawCurve × RawCurve) × Sph) := by fun_prop
    have h2 : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × Sph =>
        ((p.1.1.2.2, p.2) : RawCurve × Sph) := by fun_prop
    exact (hOGo.preimage h1).inter (hOEo.preimage h2)
  have cG : MeasurableSet (Code (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) VG ClG OG) :=
    meas_code (W := univ) isOpen_univ (continuous_proj.comp continuous_snd).continuousOn
      (continuous_proj.measurable.comp measurable_snd)
      (isOpen_ball.preimage continuous_snd) (isClosed_closedBall.preimage continuous_snd)
      (subset_univ _) (subset_univ _) hOGo
  have cE : MeasurableSet (Code (fun p : RawCurve × ℂ => proj p.2) VE ClE OE) :=
    meas_code (W := univ) isOpen_univ (continuous_proj.comp continuous_snd).continuousOn
      (continuous_proj.measurable.comp measurable_snd)
      (isOpen_ball.preimage continuous_snd) (isClosed_closedBall.preimage continuous_snd)
      (subset_univ _) (subset_univ _) hOEo
  have cF : MeasurableSet
      (Code (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ => rc p.1.2 p.2) VF ClF OF) := by
    have hexp : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
        Real.exp p.1.2 := by fun_prop
    have hlo : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
        Real.exp (-Real.exp p.1.2) := Real.continuous_exp.comp hexp.neg
    refine meas_code (W := {p | p.2 ≠ 0}) (isOpen_ne.preimage continuous_snd)
      (continuousOn_rc2 (P := (RawCurve × RawCurve × RawCurve) × ℝ) continuous_snd)
      (measurable_rc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      ?_ ?_ ?_ ?_ hOFo
    · exact (isOpen_lt hlo continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    · exact (isClosed_le hlo continuous_snd.norm).inter
        (isClosed_le continuous_snd.norm continuous_const)
    · exact fun p hp => norm_pos_iff.1 ((Real.exp_pos _).trans hp.1)
    · exact fun p hp => norm_pos_iff.1 ((Real.exp_pos _).trans_le hp.1)
  -- the conditions
  set c1 := {x | Curve.ofRaw (P1 x) = x.1.1.outer.paths.1} with hc1
  set c2 := {x | Curve.ofRaw (P2 x) = x.1.1.outer.paths.2} with hc2
  set c3 := {x | Curve.ofRaw (S x) = x.1.1.stub} with hc3
  set c4 := {x | ((P1 x, P2 x), G x) ∈
    Code (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) VG ClG OG} with hc4
  set c5 := {x | G x (proj 0) = pt 0} with hc5
  set c6 := {x | 0 < (circleD fun z => value (G x (proj z))).re ∧
    (circleD fun z => value (G x (proj z))).im = 0} with hc6
  set c7 := {x | (((P1 x, P2 x, S x), Real.log (M x)), F x) ∈
    Code (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ => rc p.1.2 p.2) VF ClF OF} with hc7
  set c8 := {x | (S x, E x) ∈ Code (fun p : RawCurve × ℂ => proj p.2) VE ClE OE} with hc8
  set c9 := {x | E x (proj 0) = pole} with hc9
  set c10 := {x | circleD (fun z => (value (E x (proj z)))⁻¹) = (Real.exp (-T x) : ℂ)} with hc10
  set c11 := {x | ∀ q : ℚ, η x q = exteriorTipM x.1.2 q} with hc11
  set c12 := {x | S x 0 = pt 0 ∧ ∀ n, 0 < (du n : ℝ) →
    S x (du n) = pt (η x (T x + Real.log (du n)))} with hc12
  set c13 := {x | ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ AnnularCut.ring (M x) →
    dist (d n) 1 < 1 / (k + 1) → ∃ w : K1, dist (w : ℂ) 1 ≤ 1 / (m + 1) ∧
      G x w = F x (rc (Real.log (M x)) (d n))} with hc13
  set c14 := {x | ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ {w : ℂ | w.re ∈ Ioo 0 (M x)} →
    dist (d n) (x.1.1.driver * Complex.I) < 1 / (k + 1) → ∃ w : K1,
      dist (w : ℂ) (cis (-fracTurn (x.1.2 (T x)))) ≤ 1 / (m + 1) ∧
      E x w = F x (rc (Real.log (M x)) (Complex.exp (d n - M x)))} with hc14
  have m1 : MeasurableSet c1 :=
    measurableSet_eq_fun (CurveBorel.continuous_ofRaw.measurable.comp mP1)
      (measurable_fst.comp (mpaths.comp mI))
  have m2 : MeasurableSet c2 :=
    measurableSet_eq_fun (CurveBorel.continuous_ofRaw.measurable.comp mP2)
      (measurable_snd.comp (mpaths.comp mI))
  have m3 : MeasurableSet c3 :=
    measurableSet_eq_fun (CurveBorel.continuous_ofRaw.measurable.comp mS) (mstub.comp mI)
  have m4 : MeasurableSet c4 := ((mP1.prodMk mP2).prodMk mG) cG
  have eG : ∀ z : ℂ, Measurable fun x => G x (proj z) := fun z =>
    (continuous_eval_const (proj z)).measurable.comp mG
  have eE : ∀ z : ℂ, Measurable fun x => E x (proj z) := fun z =>
    (continuous_eval_const (proj z)).measurable.comp mE
  have m5 : MeasurableSet c5 := measurableSet_eq_fun (eG 0) measurable_const
  have mD : ∀ {H : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph)}, Measurable H →
      ∀ {φ : Sph → ℂ}, Measurable φ → Measurable fun x => circleD (fun z => φ (H x (proj z))) := by
    intro H hH φ hφ
    unfold circleD
    refine (continuous_const_smul ((2 * π * Complex.I : ℂ)⁻¹)).measurable.comp
      (meas_circ _ _ (fun x z => ((z - 0) ^ 2)⁻¹ • φ (H x (proj z))) ?_)
    have hev : Measurable fun p : C(K1, Sph) × ℝ =>
        p.1 (proj (circleMap 0 (1 / 2) p.2)) :=
      (continuous_eval.comp (continuous_fst.prodMk
        ((continuous_proj.comp (continuous_circleMap _ _)).comp continuous_snd))).measurable
    have hg : Measurable fun p : _ × ℝ => φ ((H p.1) (proj (circleMap 0 (1 / 2) p.2))) := by
      exact hφ.comp (hev.comp ((hH.comp measurable_fst).prodMk measurable_snd))
    have hk : Measurable fun p : ((AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
        (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ))) × ℝ =>
        ((circleMap 0 (1 / 2) p.2 - 0) ^ 2)⁻¹ :=
      ((((continuous_circleMap _ _).measurable.comp measurable_snd).sub_const _).pow_const _).inv
    exact hk.smul hg
  have m6 : MeasurableSet c6 := by
    have h := mD mG measurable_value
    exact (measurableSet_lt measurable_const (Complex.measurable_re.comp h)).inter
      (measurableSet_eq_fun (Complex.measurable_im.comp h) measurable_const)
  have m7 : MeasurableSet c7 :=
    (((mP1.prodMk (mP2.prodMk mS)).prodMk (Real.measurable_log.comp mM)).prodMk mF) cF
  have m8 : MeasurableSet c8 := (mS.prodMk mE) cE
  have m9 : MeasurableSet c9 := measurableSet_eq_fun (eE 0) measurable_const
  have m10 : MeasurableSet c10 := by
    have h := mD mE (φ := fun y => (value y)⁻¹) measurable_value.inv
    exact measurableSet_eq_fun h
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp mT.neg))
  have mcoe : Measurable fun U : C(ℝ, ℝ) => (U : ℝ → ℝ) :=
    Measurable.of_eval fun t => (continuous_eval_const t).measurable
  have m11 : MeasurableSet c11 := by
    rw [hc11, setOf_forall]
    refine MeasurableSet.iInter fun q => measurableSet_eq_fun ?_ ?_
    · exact (continuous_eval_const (q : ℝ)).measurable.comp mη
    · exact (measurable_exteriorTipM _).comp (mcoe.comp mU)
  have m12 : MeasurableSet c12 := by
    have e : c12 = {x | S x 0 = pt 0} ∩ ⋂ n : ℕ, {x | 0 < (du n : ℝ) →
        S x (du n) = pt (η x (T x + Real.log (du n)))} := by
      ext x
      simp only [hc12, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [e]
    refine MeasurableSet.inter (measurableSet_eq_fun
      ((continuous_eval_const 0).measurable.comp mS) measurable_const)
      (MeasurableSet.iInter fun n => ?_)
    by_cases hn : 0 < (du n : ℝ)
    · simp only [hn, true_implies]
      refine measurableSet_eq_fun ((continuous_eval_const (du n)).measurable.comp mS)
        (isOpenEmbedding_pt.continuous.measurable.comp ?_)
      have hev : Measurable fun p : C(ℝ, ℂ) × ℝ => p.1 p.2 :=
        (continuous_eval.measurable)
      exact hev.comp (mη.prodMk (mT.add_const _))
    · simp only [hn, false_implies, setOf_true, MeasurableSet.univ]
  have mring : ∀ n, MeasurableSet {x | d n ∈ AnnularCut.ring (M x)} := fun n =>
    (measurableSet_lt (Real.measurable_exp.comp mM.neg) measurable_const).inter
      (MeasurableSet.const _)
  have mstrip : ∀ n, MeasurableSet {x | d n ∈ {w : ℂ | w.re ∈ Ioo 0 (M x)}} := fun n =>
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_const).inter
      (measurableSet_lt measurable_const mM)
  have mFev : ∀ {z : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → ℂ}, Measurable z →
      Measurable fun x => F x (rc (Real.log (M x)) (z x)) := by
    intro z hz
    have hev : Measurable fun p : C(K2, Sph) × K2 => p.1 p.2 := continuous_eval.measurable
    exact hev.comp (mF.prodMk (measurable_rc.comp ((Real.measurable_log.comp mM).prodMk hz)))
  have mhit : ∀ (r : ℝ) {H : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph)}, Measurable H →
      ∀ {c : _ → ℂ}, Measurable c → ∀ {y : _ → Sph}, Measurable y →
      MeasurableSet {x | ∃ w : K1, dist (w : ℂ) (c x) ≤ r ∧ H x w = y x} := by
    intro r H hH c hc y hy
    exact (hH.prodMk (hc.prodMk hy)) (isClosed_hit r).measurableSet
  have hlim : ∀ (A : ℕ → Set ((AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ))))
      (B : ℕ → ℕ → Set _) (C : ℕ → ℕ → Set _), (∀ n, MeasurableSet (A n)) →
      (∀ k n, MeasurableSet (B k n)) → (∀ m n, MeasurableSet (C m n)) →
      MeasurableSet {x | ∀ m, ∃ k, ∀ n, x ∈ A n → x ∈ B k n → x ∈ C m n} := by
    intro A B C hA hB hC
    have e : {x | ∀ m, ∃ k, ∀ n, x ∈ A n → x ∈ B k n → x ∈ C m n} =
        ⋂ m, ⋃ k, ⋂ n, (A n)ᶜ ∪ ((B k n)ᶜ ∪ C m n) := by
      ext x
      simp only [mem_setOf_eq, mem_iInter, mem_iUnion, mem_union, mem_compl_iff,
        ← imp_iff_not_or]
    rw [e]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
      (hA n).compl.union ((hB k n).compl.union (hC m n))
  have m13 : MeasurableSet c13 :=
    hlim _ (fun k n => {_x | dist (d n) 1 < 1 / (k + 1)})
      (fun m n => {x | ∃ w : K1, dist (w : ℂ) 1 ≤ 1 / (m + 1) ∧
        G x w = F x (rc (Real.log (M x)) (d n))}) mring (fun k n => MeasurableSet.const _)
      (fun m n => mhit _ mG measurable_const (mFev measurable_const))
  have m14 : MeasurableSet c14 := by
    have mc : Measurable fun x : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
        (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) =>
        cis (-fracTurn (x.1.2 (T x))) := by
      have hev : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 := continuous_eval.measurable
      have hcis : Measurable cis := by
        unfold cis
        fun_prop
      have hfr : Measurable fracTurn := by
        unfold fracTurn
        exact Complex.measurable_arg.comp hcis
      exact hcis.comp (hfr.comp (hev.comp (mU.prodMk mT))).neg
    refine hlim _ (fun k n => {x | dist (d n) (x.1.1.driver * Complex.I) < 1 / (k + 1)})
      (fun m n => {x | ∃ w : K1, dist (w : ℂ) (cis (-fracTurn (x.1.2 (T x)))) ≤ 1 / (m + 1) ∧
        E x w = F x (rc (Real.log (M x)) (Complex.exp (d n - M x)))}) mstrip (fun k n => ?_)
      (fun m n => mhit _ mE mc (mFev ?_))
    · refine measurableSet_lt (measurable_const.dist ?_) measurable_const
      exact (Complex.measurable_ofReal.comp (mdrv.comp mI)).mul_const _
    · exact Complex.measurable_exp.comp
        (measurable_const.sub (Complex.measurable_ofReal.comp mM))
  set R := c1 ∩ c2 ∩ c3 ∩ c4 ∩ c5 ∩ c6 ∩ c7 ∩ c8 ∩ c9 ∩ c10 ∩ c11 ∩ c12 ∩ c13 ∩ c14 with hRdef
  have mR : MeasurableSet R :=
    (((((((((((((m1.inter m2).inter m3).inter m4).inter m5).inter m6).inter m7).inter m8).inter
      m9).inter m10).inter m11).inter m12).inter m13).inter m14)
  refine ⟨(RawCurve × RawCurve × RawCurve) × (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ),
    inferInstance, inferInstance, R, mR, ?_⟩
  intro I hgood hfsub hfc hM hext htip hforce hfits U hU
  set e := rayOf U with he
  have hgen : e.generated :=
    generated_of_exteriorGenerated U.continuous hU fun _ => ⟨le_rfl, Real.two_pi_pos.le⟩
  have hηc : Continuous e.η := continuous_iff_continuousAt.2 fun s =>
    ((hgen (s + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith)))
  have h0 : Tendsto e.η atBot (𝓝 0) := (hgen 0).1
  have hwt : e.w I.time = -fracTurn (U I.time) := rfl
  -- facts on the cut
  have hdg := hgood.2.2.2.1
  have hreg : IsRegion I.outer.region := hdg.1.2.1
  have hpole : pole ∉ I.outer.region := fun h => by
    have h1 := connectedComponentIn_subset _ _ h
    exact h1 (Or.inl (hgood.1 ▸ finish_mem_trace _))
  have hIreg : IsRegion I.region := hext.1.2.1
  have hballcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hballb : closure (ball (0 : ℂ) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  have hballc : IsConnected (ball (0 : ℂ) 1) :=
    ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball _ _).isPreconnected⟩
  have hringcl := closure_ring hM
  have hringb : closure (AnnularCut.ring I.modulus) ⊆ closedBall 0 1 := by
    rw [hringcl]; exact fun x hx => mem_closedBall_zero_iff.2 hx.2
  have hexpM : Real.exp (Real.log I.modulus) = I.modulus := Real.exp_log hM
  obtain ⟨gc, gbij, ghol, gbd⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hballb hdg
  rw [hballcl] at gc gbd
  have iM := ringMap_of_extended hM hext
  have h1mem : (1 : ℂ) ∈ closedRing I.modulus := by
    refine ⟨?_, by simp⟩
    rw [norm_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have hringNB : ∀ y ∈ closedRing I.modulus, NeBot (𝓝[AnnularCut.ring I.modulus] y) :=
    fun y hy => mem_closure_iff_nhdsWithin_neBot.1 (hringcl ▸ hy)
  have hFregion : ∀ y ∈ AnnularCut.ring I.modulus, I.map (pt y) ∈ I.outer.region := fun y hy =>
    (iM.bij.mapsTo hy).1
  have hdl : ∀ w0 : ℂ, I.diskLog =ᶠ[𝓝[{w : ℂ | w.re ∈ Ioo 0 I.modulus}] w0] fun w =>
      value (InverseOn I.outer.diskChart disc (I.map (pt (Complex.exp (w - I.modulus))))) := by
    intro w0
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hp : I.map (pt (Complex.exp (w - I.modulus))) ≠ pole := fun h =>
      hpole (h ▸ hFregion _ (exp_strip_mem hw))
    change value (InverseOn I.outer.diskChart disc
      (pt (value (I.map (pt (Complex.exp (w - I.modulus))))))) = _
    rw [pt_value hp]
  -- the outer edge of the map of the ring
  have n2 : Tendsto (fun z => value (InverseOn I.outer.diskChart disc (I.map (pt z))))
      (𝓝[AnnularCut.ring I.modulus] 1) (𝓝 1) := by
    have h := hfits.1.congr' (hdl _)
    have h2 := (tendsto_strip_iff I.modulus (I.modulus : ℂ)
      (fun z => value (InverseOn I.outer.diskChart disc (I.map (pt z)))) (𝓝 1)).1 h
    rwa [sub_self, Complex.exp_zero] at h2
  -- a limit of the outer chart pins down the value at a point of the closed ring
  have hlimval : ∀ (g1 : ℂ → Sph), ContinuousOn g1 (closedRing I.modulus) →
      MapsTo g1 (AnnularCut.ring I.modulus) I.outer.region →
      ∀ y ∈ closedRing I.modulus, ∀ a ∈ closedBall (0 : ℂ) 1,
      Tendsto (fun z => value (InverseOn I.outer.diskChart disc (g1 z)))
        (𝓝[AnnularCut.ring I.modulus] y) (𝓝 a) → g1 y = I.outer.diskChart (pt a) := by
    intro g1 hg1 hm y hy a ha h
    have := hringNB y hy
    have hx : ∀ᶠ z in 𝓝[AnnularCut.ring I.modulus] y,
        value (InverseOn I.outer.diskChart disc (g1 z)) ∈ closedBall (0 : ℂ) 1 ∧
        I.outer.diskChart (pt (value (InverseOn I.outer.diskChart disc (g1 z)))) = g1 z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨w, hw, hfw⟩ := gbij.surjOn (hm hz)
      have hex : ∃ p, p ∈ disc ∧ I.outer.diskChart p = g1 z := ⟨pt w, mem_image_of_mem pt hw, hfw⟩
      obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
      obtain ⟨w', hw', he'⟩ := h1
      have hv : value (InverseOn I.outer.diskChart disc (g1 z)) = w' := by
        unfold InverseOn
        rw [← he']; rfl
      rw [hv, he']
      exact ⟨ball_subset_closedBall hw', h2⟩
    have t1 : Tendsto g1 (𝓝[AnnularCut.ring I.modulus] y) (𝓝 (g1 y)) :=
      (hg1 y hy).mono_left (nhdsWithin_mono _ fun z hz => ⟨hz.1.le, hz.2.le⟩)
    have t2 : Tendsto (fun z => I.outer.diskChart
        (pt (value (InverseOn I.outer.diskChart disc (g1 z)))))
        (𝓝[AnnularCut.ring I.modulus] y) (𝓝 (I.outer.diskChart (pt a))) :=
      (gc a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, hx.mono fun z hz => hz.1⟩)
    exact tendsto_nhds_unique t1 (t2.congr' (hx.mono fun z hz => hz.2))
  have h1ball : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have e2 : I.map (pt 1) = I.outer.diskChart (pt 1) :=
    hlimval _ iM.cont hFregion 1 h1mem 1 h1ball n2
  have htimereg : ∀ w ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus}, I.logPoint w ∈ I.region := fun w hw =>
    iM.bij.mapsTo (exp_strip_mem hw)
  have hlogc : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Ioo 0 I.modulus} := by
    refine iM.cont.comp (Complex.continuous_exp.comp
      (continuous_id.sub continuous_const)).continuousOn fun w hw => ?_
    have := exp_strip_mem hw
    exact ⟨this.1.le, this.2.le⟩
  -- the stub and the region seen from it
  set Sp := stubPath e.η hηc h0 I.time with hSp
  have hrange : range Sp = pt '' e.trace I.time := range_stubPath hηc h0 I.time
  have hstubmem : I.stub = e.prefixTo I.time → I.stub.trace = range Sp := fun h => by
    rw [h, prefixTo_eq_ofRaw hηc h0, trace_ofRaw]
  have hUreg : ∀ {Sc : RawCurve}, range Sc = pt '' e.trace I.time →
      connectedComponentIn (range Sc)ᶜ pole = unboundedComp (e.trace I.time) := fun h => by
    rw [h]; rfl
  have hsubU : I.stub = e.prefixTo I.time →
      I.region ⊆ unboundedComp (e.trace I.time) := by
    intro h y hy
    have h2 : y ∈ connectedComponentIn I.stub.traceᶜ pole := by
      by_contra hn
      exact hy.2 hn
    rwa [hstubmem h, hrange] at h2
  constructor
  · rintro ⟨hstub, hread⟩
    obtain ⟨p1, hp1⟩ := CurveBorel.ofRaw_surjective I.outer.paths.1
    obtain ⟨p2, hp2⟩ := CurveBorel.ofRaw_surjective I.outer.paths.2
    have hspec := IGBlueprint.Lib.N74_1Scale.inv_spec hgen I.time
    have hEext : Extended (e.inv I.time) disc (unboundedComp (e.trace I.time)) := hspec.1.1
    obtain ⟨ec, -, -, -⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hballb hEext
    rw [hballcl] at ec
    let gG : C(K1, Sph) := ⟨fun w => I.outer.diskChart (pt w), gc.restrict⟩
    let gF : C(K2, Sph) := ⟨fun p => I.map (pt (ringPt I.modulus p)),
      iM.cont.comp_continuous (continuous_ringPt _) (ringPt_mem hM)⟩
    let gE : C(K1, Sph) := ⟨fun w => e.inv I.time (pt w), ec.restrict⟩
    let ηc : C(ℝ, ℂ) := ⟨e.η, hηc⟩
    have hGw : ∀ w ∈ closedBall (0 : ℂ) 1, gG (proj w) = I.outer.diskChart (pt w) := fun w hw => by
      change I.outer.diskChart (pt (proj w : ℂ)) = _
      rw [proj_val hw]
    have hEw : ∀ w ∈ closedBall (0 : ℂ) 1, gE (proj w) = e.inv I.time (pt w) := fun w hw => by
      change e.inv I.time (pt (proj w : ℂ)) = _
      rw [proj_val hw]
    have hFz : ∀ z ∈ closedRing I.modulus,
        gF (rc (Real.log I.modulus) z) = I.map (pt z) := fun z hz => by
      change I.map (pt (ringPt I.modulus (rc (Real.log I.modulus) z))) = _
      rw [ringPt_rc hM hz]
    have hr1 : (Curve.ofRaw p1).trace = range p1 := trace_ofRaw p1
    have hr2 : (Curve.ofRaw p2).trace = range p2 := trace_ofRaw p2
    have hOut : I.outer.region = connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) := by
      rw [← hr1, ← hr2, hp1, hp2]; rfl
    have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    refine ⟨((p1, p2, Sp), (gG, gF, gE), ηc), ?_⟩
    have k1 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c1 := hp1
    have k2 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c2 := hp2
    have k3 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c3 := by
      change Curve.ofRaw Sp = I.stub
      rw [hstub, prefixTo_eq_ofRaw hηc h0]
    have k4 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c4 := by
      refine code_complete (Vq := ball 0 1) (U := I.outer.region) (f := I.outer.diskChart)
        (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl) (fun y => by rw [hOut]; rfl)
        isOpen_ball hballb hdg fun x hx => ?_
      rw [hballcl] at hx
      exact hGw x hx
    have k5 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c5 := by
      change gG (proj 0) = pt 0
      rw [hGw 0 h0b]; exact hgood.2.2.1
    have k6 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c6 := by
      have hD : (circleD fun z => value (gG (proj z))) =
          deriv (localCoord I.outer.diskChart) 0 := by
        rw [← circleD_value hdg hpole]
        exact circleD_congr fun z hz => by rw [hGw z hz]
      change 0 < (circleD fun z => value (gG (proj z))).re ∧
        (circleD fun z => value (gG (proj z))).im = 0
      rw [hD]
      exact ⟨hgood.2.2.2.2.1, hgood.2.2.2.2.2.1⟩
    have k7 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c7 := by
      refine code_complete (Vq := AnnularCut.ring I.modulus) (U := I.region) (f := I.map)
        (fun x => ?_) (fun x => ?_) (fun y => ?_) (isOpen_ring _) hringb hext fun x hx => ?_
      · change x ∈ AnnularCut.ring (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM]
      · change x ∈ closedRing (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM, hringcl]
      · change (y ∈ connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) ∧
          y ∈ connectedComponentIn (range Sp)ᶜ pole) ↔ _
        rw [← hOut, ← hstubmem hstub]
        change (y ∈ I.outer.region ∧ y ∈ connectedComponentIn I.stub.traceᶜ pole) ↔
          y ∈ I.outer.region ∧ y ∉ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
        rw [notMem_compl_iff]
      · rw [hringcl] at hx
        exact hFz x hx
    have k8 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c8 := by
      refine code_complete (Vq := ball 0 1) (U := unboundedComp (e.trace I.time))
        (f := e.inv I.time) (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl)
        (fun y => by rw [← hUreg hrange]; rfl) isOpen_ball hballb hEext fun x hx => ?_
      rw [hballcl] at hx
      exact hEw x hx
    have k9 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c9 := by
      change gE (proj 0) = pole
      rw [hEw 0 h0b]; exact hspec.1.2.1
    have k10 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c10 := by
      have h0U : pt 0 ∉ unboundedComp (e.trace I.time) := fun h =>
        connectedComponentIn_subset _ _ h (mem_image_of_mem pt (mem_insert _ _))
      change circleD (fun z => (value (gE (proj z)))⁻¹) = (Real.exp (-I.time) : ℂ)
      rw [← hspec.1.2.2, ← circleD_invValue hEext hspec.1.2.1 h0U]
      exact circleD_congr fun z hz => by rw [hEw z hz]
    have k11 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c11 := fun q => rfl
    have k12 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c12 := by
      refine ⟨?_, fun n hn => ?_⟩
      · change Sp 0 = pt 0
        rw [hSp, stubPath_apply, if_pos (le_of_eq (by rfl))]
      · change Sp (du n) = pt (e.η (I.time + Real.log (du n)))
        rw [hSp, stubPath_apply, if_neg (not_le.2 hn)]
    have k13 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c13 := by
      intro m
      obtain ⟨k, hk⟩ := (tendsto_inverse_iff hdg (isOpen_ring I.modulus)
        (iM.cont.mono fun z hz => ⟨hz.1.le, hz.2.le⟩) hFregion 1 1
        (denseRange_denseSeq ℂ)).1 n2 m
      refine ⟨k, fun n hn hdist => ?_⟩
      obtain ⟨w, hw, hdw, hfw⟩ := hk n hn hdist
      refine ⟨⟨w, hw⟩, hdw, ?_⟩
      change I.outer.diskChart (pt w) = gF (rc (Real.log I.modulus) (d n))
      rw [hfw, hFz _ ⟨hn.1.le, hn.2.le⟩]
    have k14 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c14 := by
      intro m
      have hread' : Tendsto (fun w => value (InverseOn (e.inv I.time) disc (I.logPoint w)))
          (𝓝[{w : ℂ | w.re ∈ Ioo 0 I.modulus}] (I.driver * Complex.I))
          (𝓝 (cis (-fracTurn (U I.time)))) := hread
      obtain ⟨k, hk⟩ := (tendsto_inverse_iff hEext (isOpen_strip I.modulus) hlogc
        (fun w hw => hsubU hstub (htimereg w hw)) _ _ (denseRange_denseSeq ℂ)).1 hread' m
      refine ⟨k, fun n hn hdist => ?_⟩
      obtain ⟨w, hw, hdw, hfw⟩ := hk n hn hdist
      refine ⟨⟨w, hw⟩, hdw, ?_⟩
      change e.inv I.time (pt w) =
        gF (rc (Real.log I.modulus) (Complex.exp (d n - I.modulus)))
      have hex := exp_strip_mem hn
      rw [hfw, hFz _ ⟨hex.1.le, hex.2.le⟩]
      rfl
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩, k14⟩
  · rintro ⟨⟨⟨p1, p2, Sc⟩, ⟨gG, gF, gE⟩, ηc⟩, hz⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩,
      k14⟩ := hz
    change Curve.ofRaw p1 = I.outer.paths.1 at k1
    change Curve.ofRaw p2 = I.outer.paths.2 at k2
    change Curve.ofRaw Sc = I.stub at k3
    change ((p1, p2), gG) ∈ Code (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) VG ClG OG at k4
    change gG (proj 0) = pt 0 at k5
    change 0 < (circleD fun z => value (gG (proj z))).re ∧
      (circleD fun z => value (gG (proj z))).im = 0 at k6
    change (((p1, p2, Sc), Real.log I.modulus), gF) ∈
      Code (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ => rc p.1.2 p.2) VF ClF OF at k7
    change (Sc, gE) ∈ Code (fun p : RawCurve × ℂ => proj p.2) VE ClE OE at k8
    change gE (proj 0) = pole at k9
    change circleD (fun z => (value (gE (proj z)))⁻¹) = (Real.exp (-I.time) : ℂ) at k10
    change ∀ q : ℚ, ηc q = exteriorTipM U q at k11
    have k12a : Sc 0 = pt 0 := k12.1
    have k12b : ∀ n, 0 < (du n : ℝ) → Sc (du n) = pt (ηc (I.time + Real.log (du n))) := k12.2
    change ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ AnnularCut.ring I.modulus → dist (d n) 1 < 1 / (k + 1) →
      ∃ w : K1, dist (w : ℂ) 1 ≤ 1 / (m + 1) ∧ gG w = gF (rc (Real.log I.modulus) (d n)) at k13
    change ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus} →
      dist (d n) (I.driver * Complex.I) < 1 / (k + 1) → ∃ w : K1,
        dist (w : ℂ) (cis (-fracTurn (U I.time))) ≤ 1 / (m + 1) ∧
        gE w = gF (rc (Real.log I.modulus) (Complex.exp (d n - I.modulus))) at k14
    have hηeq : (ηc : ℝ → ℂ) = e.η := by
      refine Rat.denseRange_cast.equalizer ηc.continuous hηc (funext fun q => ?_)
      exact k11 q
    have hSc : Sc = Sp := by
      have : (Sc : unitInterval → Sph) = Sp := by
        refine (denseRange_denseSeq unitInterval).equalizer Sc.continuous Sp.continuous
          (funext fun n => ?_)
        change Sc (du n) = Sp (du n)
        rcases (du n).2.1.lt_or_eq with hn | hn
        · rw [k12b n hn, hSp, stubPath_apply, if_neg (not_le.2 hn), hηeq]
        · have h00 : du n = 0 := Subtype.ext hn.symm
          rw [h00, k12a, hSp, stubPath_apply, if_pos (le_of_eq (by rfl))]
      exact DFunLike.coe_injective this
    have hstub : I.stub = e.prefixTo I.time := by
      rw [← k3, hSc, prefixTo_eq_ofRaw hηc h0]
    have hOut : I.outer.region = connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) := by
      rw [← trace_ofRaw p1, ← trace_ofRaw p2, k1, k2]; rfl
    have hrS : range Sc = pt '' e.trace I.time := by rw [hSc, hrange]
    have htr : I.stub.trace = range Sc := by rw [← k3, trace_ofRaw]
    have hOm : ∀ y, (y ∈ connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) ∧
        y ∈ connectedComponentIn (range Sc)ᶜ pole) ↔ y ∈ I.region := fun y => by
      rw [← hOut, ← htr]
      change (y ∈ I.outer.region ∧ y ∈ connectedComponentIn I.stub.traceᶜ pole) ↔
        y ∈ I.outer.region ∧ y ∉ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
      rw [notMem_compl_iff]
    have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    -- the outer chart
    have hGext : Extended (extS (gq (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) (p1, p2) gG)
        (closure (ball (0 : ℂ) 1))) disc I.outer.region :=
      code_sound (Vq := ball 0 1) (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl)
        (fun y => by rw [hOut]; rfl) isOpen_ball hballc hballb hreg
        continuous_proj.continuousOn k4
    set fG := extS (gq (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) (p1, p2) gG)
      (closure (ball (0 : ℂ) 1)) with hfG
    have hfGw : ∀ w ∈ closedBall (0 : ℂ) 1, fG (pt w) = gG (proj w) := fun w hw => by
      rw [hfG, extS_pt (by rw [hballcl]; exact hw)]; rfl
    have hGg : ∀ w ∈ closedBall (0 : ℂ) 1, gG (proj w) = I.outer.diskChart (pt w) := by
      obtain ⟨fc, fbij, fhol, -⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hballb hGext
      rw [hballcl] at fc
      have hE : EqOn (fun z => fG (pt z)) (fun z => I.outer.diskChart (pt z)) (ball 0 1) := by
        refine disk_unique hpole fbij gbij fhol ghol ?_ hgood.2.2.1 ?_
          ⟨hgood.2.2.2.2.1, hgood.2.2.2.2.2.1⟩
        · rw [hfGw 0 h0b]; exact k5
        · have hD : (circleD fun z => value (gG (proj z))) = deriv (localCoord fG) 0 := by
            rw [← circleD_value hGext hpole]
            exact circleD_congr fun z hz => by rw [hfGw z hz]
          change 0 < (deriv (localCoord fG) 0).re ∧ (deriv (localCoord fG) 0).im = 0
          rw [← hD]
          exact k6
      have hE' := hE.of_subset_closure fc gc ball_subset_closedBall (by rw [hballcl])
      intro w hw
      rw [← hfGw w hw]
      exact hE' hw
    -- the map of the ring
    have hFext : Extended (extS (gq (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
          rc p.1.2 p.2) ((p1, p2, Sc), Real.log I.modulus) gF)
        (closure (AnnularCut.ring I.modulus))) (pt '' AnnularCut.ring I.modulus) I.region := by
      refine code_sound (Vq := AnnularCut.ring I.modulus) (fun x => ?_) (fun x => ?_)
        (fun y => hOm y) (isOpen_ring _) (isConnected_ring hM) hringb hIreg ?_ k7
      · change x ∈ AnnularCut.ring (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM]
      · change x ∈ closedRing (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM, hringcl]
      · refine (continuousOn_rc _).mono fun x hx => ?_
        rw [hringcl] at hx
        exact norm_pos_iff.1 ((Real.exp_pos _).trans_le hx.1)
    set fF := extS (gq (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
          rc p.1.2 p.2) ((p1, p2, Sc), Real.log I.modulus) gF)
        (closure (AnnularCut.ring I.modulus)) with hfF
    have hfFz : ∀ z ∈ closedRing I.modulus,
        fF (pt z) = gF (rc (Real.log I.modulus) z) := fun z hz => by
      rw [hfF, extS_pt (by rw [hringcl]; exact hz)]; rfl
    have fM := ringMap_of_extended hM hFext
    have hregion : I.region = I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole := by
      change I.outer.region \ (connectedComponentIn I.stub.traceᶜ pole)ᶜ = _
      rw [diff_compl]
    have n1 : Tendsto (fun z => value (InverseOn I.outer.diskChart disc (fF (pt z))))
        (𝓝[AnnularCut.ring I.modulus] 1) (𝓝 1) := by
      refine (tendsto_inverse_iff hdg (isOpen_ring I.modulus)
        (fM.cont.mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
        (fun z hz => (fM.bij.mapsTo hz).1) 1 1 (denseRange_denseSeq ℂ)).2 fun m => ?_
      obtain ⟨k, hk⟩ := k13 m
      refine ⟨k, fun n hn hdist => ?_⟩
      obtain ⟨w, hdw, hfw⟩ := hk n hn hdist
      refine ⟨w, w.2, hdw, ?_⟩
      change I.outer.diskChart (pt (w : ℂ)) = fF (pt (d n))
      rw [hfFz _ ⟨hn.1.le, hn.2.le⟩, ← hGg w w.2, proj_coe]
      exact hfw
    have e1 : fF (pt 1) = I.outer.diskChart (pt 1) :=
      hlimval _ fM.cont (fun z hz => (fM.bij.mapsTo hz).1) 1 h1mem 1 h1ball n1
    have hEq : EqOn (fun z => fF (pt z)) (fun z => I.map (pt z)) (closedRing I.modulus) := by
      have hΩ2 : IsOpen (connectedComponentIn I.stub.traceᶜ pole) := by
        rw [htr]
        exact (isClosed_range_raw Sc).isOpen_compl.connectedComponentIn
      have h0tr : pt 0 ∈ I.stub.trace := htr ▸ ⟨0, k12a⟩
      have h0fill : pt 0 ∈ (connectedComponentIn I.stub.traceᶜ pole)ᶜ := fun h =>
        connectedComponentIn_subset _ _ h h0tr
      have hpolec : pole ∈ connectedComponentIn I.stub.traceᶜ pole := by
        refine mem_connectedComponentIn fun h => ?_
        rw [htr, hrS] at h
        obtain ⟨z, -, hz⟩ := h
        exact pt_ne_pole z hz
      have hne : (closure (I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole) ∩
          (connectedComponentIn I.stub.traceᶜ pole)ᶜ).Nonempty := by
        by_contra hn
        set W := connectedComponentIn I.stub.traceᶜ pole with hW
        have hfill : Wᶜ = I.outer.region \ closure (I.outer.region ∩ W) := by
          apply Subset.antisymm
          · exact fun y hy => ⟨hfsub hy, fun h => hn ⟨y, h, hy⟩⟩
          · exact fun y hy h => hy.2 (subset_closure ⟨hy.1, h⟩)
        have hclopen : IsClopen Wᶜ := ⟨hΩ2.isClosed_compl, by
          rw [hfill]; exact hreg.1.sdiff isClosed_closure⟩
        rcases isClopen_iff.1 hclopen with h | h
        · rw [h] at h0fill; exact h0fill
        · have : pole ∈ Wᶜ := h ▸ mem_univ _
          exact this hpolec
      have hr1' : RingMap I.modulus (I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole)
          (fun z => fF (pt z)) := hregion ▸ fM
      have hr2' : RingMap I.modulus (I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole)
          (fun z => I.map (pt z)) := hregion ▸ iM
      refine ring_unique hM (y1 := I.outer.diskChart (pt 1))
        (κ := fun p => value (InverseOn I.outer.diskChart disc p)) hreg.1 hΩ2 ?_
        (fun h => hpole h.1) hne hr1' hr2' ?_ e1 e2 n1 n2 ?_
      · exact fun y hy => hfsub hy
      · exact gbd 1 h1ball (by simp)
      · intro y hy
        obtain ⟨a, ha, h0⟩ := hfits.2.2 y hy
        have h := h0.congr' (hdl _)
        refine ⟨a, ha, ?_⟩
        have h2 := (tendsto_strip_iff I.modulus ((I.modulus : ℂ) + y * Complex.I)
          (fun z => value (InverseOn I.outer.diskChart disc (I.map (pt z)))) (𝓝 (cis a))).1 h
        rwa [add_sub_cancel_left] at h2
    -- the exterior chart
    have hUr : IsRegion (unboundedComp (e.trace I.time)) := by
      have hpm : pole ∈ (range Sc)ᶜ := by
        rw [hrS]
        rintro ⟨z, -, hz⟩
        exact pt_ne_pole z hz
      rw [← hUreg hrS]
      exact ⟨(isClosed_range_raw Sc).isOpen_compl.connectedComponentIn,
        isConnected_connectedComponentIn_iff.2 hpm⟩
    have hEext : Extended (extS (gq (fun p : RawCurve × ℂ => proj p.2) Sc gE)
        (closure (ball (0 : ℂ) 1))) disc (unboundedComp (e.trace I.time)) :=
      code_sound (Vq := ball 0 1) (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl)
        (fun y => by rw [← hUreg hrS]; rfl) isOpen_ball hballc hballb hUr
        continuous_proj.continuousOn k8
    set fE := extS (gq (fun p : RawCurve × ℂ => proj p.2) Sc gE) (closure (ball (0 : ℂ) 1)) with hfE
    have hfEw : ∀ w ∈ closedBall (0 : ℂ) 1, fE (pt w) = gE (proj w) := fun w hw => by
      rw [hfE, extS_pt (by rw [hballcl]; exact hw)]; rfl
    have hinv : e.inv I.time = fE := by
      have h0U : pt 0 ∉ unboundedComp (e.trace I.time) := fun h =>
        connectedComponentIn_subset _ _ h (mem_image_of_mem pt (mem_insert _ _))
      have h0E : fE (pt 0) = pole := by rw [hfEw 0 h0b]; exact k9
      refine IGBlueprint.Lib.N74_1Scale.inv_eq hgen I.time ⟨hEext, h0E, ?_⟩ fun x hx => ?_
      · rw [← circleD_invValue hEext h0E h0U, ← k10]
        exact circleD_congr fun z hz => by rw [hfEw z hz]
      · rw [hfE]
        refine extS_off fun h => hx ?_
        change x ∈ closure (pt '' ball (0 : ℂ) 1)
        rw [closure_image_pt hballb]
        exact h
    refine ⟨hstub, ?_⟩
    change Tendsto (fun w => value (InverseOn (e.inv I.time) disc (I.logPoint w)))
      (𝓝[{w : ℂ | w.re ∈ Ioo 0 I.modulus}] (I.driver * Complex.I))
      (𝓝 (cis (-fracTurn (U I.time))))
    rw [hinv]
    refine (tendsto_inverse_iff hEext (isOpen_strip I.modulus) hlogc
      (fun w hw => hsubU hstub (htimereg w hw)) _ _ (denseRange_denseSeq ℂ)).2 fun m => ?_
    obtain ⟨k, hk⟩ := k14 m
    refine ⟨k, fun n hn hdist => ?_⟩
    obtain ⟨w, hdw, hfw⟩ := hk n hn hdist
    refine ⟨w, w.2, hdw, ?_⟩
    have hex := exp_strip_mem hn
    have hex' : Complex.exp (d n - I.modulus) ∈ closedRing I.modulus := ⟨hex.1.le, hex.2.le⟩
    change fE (pt (w : ℂ)) = I.map (pt (Complex.exp (d n - I.modulus)))
    rw [hfEw w w.2, proj_coe, hfw, ← hfFz _ hex']
    exact hEq hex'

end IGBlueprint.Piece

end Piece

section Piece
namespace IGBlueprint.Piece

theorem rayAnalytic : RayAnalytic := rayAnalytic_of_parts driverBorel tracedFromGen cutBorel

end IGBlueprint.Piece
end Piece



/-! # `MarkedNull`: the marked cuts are universally measurable

Above: a copy of man-w6's `P31_rayAnalytic` (its `def RayAnalytic` is the one of `N80_4GoodNull`, same words; its
inlined block-Q texts are replaced by imports of the data modules).
Below: the assembly of `goodNull` (s3) without the clause `matched`. -/

namespace IGBlueprint.Root80_5

open MeasureTheory Set IGBlueprint IGBlueprint.QGood

/-- The words of x4 (`Root80_5Growth`). -/
def MarkedNull : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → NullMeasurableSet {J : AnnularCut | J.marked} μ

theorem markedNull : MarkedNull := by
  intro μ _
  obtain ⟨Y, mY, sY, Q, hQ, hiff⟩ := IGBlueprint.Piece.rayAnalytic
  have hP : Proj (Prod.fst '' Q) := ⟨Y, mY, sY, Q, hQ, rfl⟩
  have h : {J : AnnularCut | J.marked} = {J | mapPart J} ∩ Prod.fst '' Q := by
    ext J
    have key : J.marked ↔ mapPart J ∧
        ∃ e : PlaneRay, e.generated ∧ J.stub = e.prefixTo J.time ∧ J.readsTip e := by
      unfold AnnularCut.marked mapPart
      tauto
    have ray : mapPart J → ((∃ e : PlaneRay, e.generated ∧ J.stub = e.prefixTo J.time ∧ J.readsTip e) ↔
        J ∈ Prod.fst '' Q) := by
      rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      rw [hiff J h1 h2 h3 h4 h5 h6 h7 h8]
      simp
    simp only [mem_setOf_eq, mem_inter_iff, key]
    constructor
    · rintro ⟨hm, he⟩
      exact ⟨hm, (ray hm).1 he⟩
    · rintro ⟨hm, he⟩
      exact ⟨hm, (ray hm).2 he⟩
  rw [h]
  exact ((proj_mapPart IGBlueprint.Piece.mapAnalytic).inter hP).nullMeasurableSet μ

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.markedNull
