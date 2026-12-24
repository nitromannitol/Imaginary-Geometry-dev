import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.N79_1DkfNstA
import IGBlueprint.Lib.N81_2FinGmkA

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 20096 to 20757. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_P31_rayAnalytic

section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PieceRay
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N20_0
attribute [-instance] IGBlueprint.curveTopology

def RayAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Set (AnnularCut × Y)), MeasurableSet Q ∧
    ∀ I : AnnularCut, I.outer.good → I.fill ⊆ I.outer.region → IsCompact I.fill → 0 < I.modulus →
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region → I.logPoint (I.driver*Complex.I) = I.stub.finish →
      I.force-I.driver ∈ Icc 0 fullTurn → I.fits →
      ((∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ I.readsTip e) ↔ ∃ y, (I, y) ∈ Q)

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

end IGBlueprint.PieceRay

end Piece

section Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.HydroTrack IGBlueprint.Lib.SphereRiemann
open Set Filter Topology Metric
open scoped NNReal Real
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.PieceRay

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

end IGBlueprint.PieceRay

end Piece

end Part_P31_rayAnalytic

end
