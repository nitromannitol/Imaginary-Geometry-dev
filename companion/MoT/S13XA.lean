import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.S76WeldingData
import MoT.S04C1B
import MoT.Anc13Def
import MoT.S03A1AH

/-!
# 13.X, part A: fields, areas and lengths in the mirror `z ↦ -z̄`

`Mir k k'`: the field `k` on `U` is the mirror image of the field `k'` on the mirrored window `U'` (tested on all pairs of mirrored tests, so that no
operator on distributions of general windows is needed). Then area and length are mirror images, and charts are carried to conjugated charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13X

open QuantumZipper (IsVagueLimitOn IsVagueLimitOnR)

/-! ## The mirror of the plane -/

/-- The mirror `z ↦ -z̄`, a linear isometry. -/
def mE : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)

/-- The mirror `z ↦ -z̄`. -/
def sg (z : ℂ) : ℂ := -star z

theorem mE_apply (z : ℂ) : mE z = sg z := rfl
theorem sg_sg (z : ℂ) : sg (sg z) = z := by simp [sg]
theorem sg_inj : Function.Injective sg := Function.LeftInverse.injective sg_sg
theorem sg_cont : Continuous sg := mE.continuous
theorem sg_meas : Measurable sg := sg_cont.measurable
theorem sg_real (x : ℝ) : sg x = ((-x : ℝ) : ℂ) := by simp [sg]
theorem norm_sg (z : ℂ) : ‖sg z‖ = ‖z‖ := by simp [sg]
theorem sg_sub (z w : ℂ) : sg (z - w) = sg z - sg w := by simp [sg]; ring
theorem sg_smul (a : ℝ) (z : ℂ) : sg (a * z) = a * sg z := by simp [sg]
theorem dist_sg (z w : ℂ) : dist (sg z) (sg w) = dist z w := mE.dist_map z w
theorem sg_im (z : ℂ) : (sg z).im = z.im := by simp [sg]

/-- The mirror as a homeomorphism. -/
def sgH : ℂ ≃ₜ ℂ := mE.toHomeomorph

theorem integral_sg (u : ℂ → ℝ) : ∫ z, u (sg z) = ∫ z, u z := S03F3.integral_flip u

theorem lintegral_sg (u : ℂ → ℝ≥0∞) : ∫⁻ z, u (sg z) = ∫⁻ z, u z :=
  mE.measurePreserving.lintegral_comp_emb mE.toHomeomorph.measurableEmbedding u

theorem sg_map_apply (μ : Measure ℂ) (B : Set ℂ) : μ.map sg B = μ (sg ⁻¹' B) := sgH.toMeasurableEquiv.map_apply B

theorem sg_preimage_image (B : Set ℂ) : sg '' B = sg ⁻¹' B := by
  ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; rwa [mem_preimage, sg_sg], fun h => ⟨sg z, h, sg_sg z⟩⟩

/-! ## Windows, tests, fields -/

variable {U U' V V' : Window} {γ : ℝ}

/-- `U'` is the mirror image of `U`. -/
def Mi (U U' : Window) : Prop := ∀ z, z ∈ points U' ↔ sg z ∈ points U

theorem Mi.symm (h : Mi U U') : Mi U' U := fun z => by rw [h, sg_sg]

theorem mi_half : Mi hWin hWin := fun z => by show 0 < z.im ↔ 0 < (sg z).im; rw [sg_im]

/-- The mirrored window. -/
def mW (U : Window) : Window := ⟨sg ⁻¹' points U, U.isOpen.preimage sg_cont⟩

theorem mi_mW (U : Window) : Mi U (mW U) := fun _ => Iff.rfl

/-- The mirrored test. -/
theorem exists_mT (h : Mi U U') (φ : Test U) : ∃ φ' : Test U', ∀ z, φ' z = φ (sg z) := by
  refine ⟨⟨fun z => φ (sg z), φ.contDiff.comp mE.contDiff, φ.hasCompactSupport.comp_homeomorph sgH, ?_⟩, fun _ => rfl⟩
  refine (tsupport_comp_subset_preimage (φ : ℂ → ℝ) sg_cont).trans fun z hz => (h z).2 (φ.tsupport_subset hz)

/-- `k` is the mirror image of `k'`. -/
def Mir (k : Fld U) (k' : Fld U') : Prop := ∀ (φ : Test U) (φ' : Test U'), (∀ z, φ' z = φ (sg z)) → k φ = k' φ'

theorem Mir.symm {k : Fld U} {k' : Fld U'} (h : Mir k k') : Mir k' k :=
  fun φ φ' e => (h φ' φ fun z => by rw [e, sg_sg]).symm

theorem Mir.ext (hU : Mi U U') {k l : Fld U} {k' : Fld U'} (h : Mir k k') (h' : Mir l k') : k = l :=
  S03S2.fext fun φ => by
    obtain ⟨φ', e⟩ := exists_mT hU φ
    rw [h φ φ' e, h' φ φ' e]

theorem mir_flip (h : HField) : Mir (Anc.flip h) h := fun φ φ' e => by
  obtain ⟨ψ, hψ, he⟩ := S03F3.flip_eval h φ
  refine Eq.trans he ?_
  congr 1; ext z; rw [hψ, e]; rfl

theorem flip_flip (h : HField) : Anc.flip (Anc.flip h) = h :=
  Mir.ext mi_half (mir_flip _) (mir_flip h).symm

theorem measurable_flip : Measurable Anc.flip := S04C1.measurable_flip

/-- A function added on both sides. -/
theorem Mir.add {k : Fld U} {k' : Fld U'} (h : Mir k k') {u : ℂ → ℝ} (hu : LocallyIntegrableOn u (points U))
    (hu' : LocallyIntegrableOn (fun z => u (sg z)) (points U')) : Mir (k + regular U u) (k' + regular U' fun z => u (sg z)) := by
  intro φ φ' e
  have e1 : (k + regular U u) φ = k φ + ∫ z, u z * φ z := congrArg (k φ + ·) (Lib.N25_2.regular_apply hu φ)
  have e2 : (k' + regular U' fun z => u (sg z)) φ' = k' φ' + ∫ z, u (sg z) * φ' z :=
    congrArg (k' φ' + ·) (Lib.N25_2.regular_apply hu' φ')
  rw [e1, e2, h φ φ' e, ← integral_sg fun z => u z * φ z]
  simp only [e]

/-! ## Charts -/

/-- The conjugated chart. -/
def mC (f : ℂ → ℂ) : ℂ → ℂ := fun z => sg (f (sg z))

theorem mC_hasDeriv {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f (sg z)) : HasDerivAt (mC f) (star (deriv f (sg z))) z := by
  have h1 : HasDerivAt (f ∘ Neg.neg) (-deriv f (sg z)) (star z) :=
    (HasDerivAt.comp (h₂ := f) (star z) h.hasDerivAt (hasDerivAt_neg (star z))).congr_deriv (by ring)
  have h2 := h1.conj_conj.neg
  have e : (starRingEnd ℂ) (star z) = z := star_star z
  rw [e, map_neg, neg_neg] at h2
  exact h2

theorem mC_deriv {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f (sg z)) : ‖deriv (mC f) z‖ = ‖deriv f (sg z)‖ := by
  rw [(mC_hasDeriv h).deriv, norm_star]

theorem mC_conf (hV : Mi V V') (hU : Mi U U') {f : ℂ → ℂ} (hf : Conf f V U) : Conf (mC f) V' U' := by
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_⟩
  · exact (mC_hasDeriv (hf.diff.differentiableAt (V.isOpen.mem_nhds ((hV z).1 hz)))).differentiableAt.differentiableWithinAt
  · exact sg_inj (hf.inj ((hV z).1 hz) ((hV w).1 hw) (sg_inj e))
  · rw [hU]; show sg (sg _) ∈ _; rw [sg_sg]; exact hf.maps ((hV z).1 hz)

theorem Mir.chg (hV : Mi V V') (hU : Mi U U') {k : Fld U} {k' : Fld U'} (h : Mir k k') {f : ℂ → ℂ} (hf : Conf f V U) :
    Mir (chg γ V f k) (chg γ V' (mC f) k') := by
  intro φ φ' e
  have hf' := mC_conf hV hU hf
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  obtain ⟨ψ', hψ'⟩ := exists_mT hU ψ
  have hp : Lib.N21_2Fin.IsPush (mC f) V' φ' ψ' := by
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · rw [hψ']
      refine hψ.off _ fun ⟨w, hw, e⟩ => hy ⟨sg w, (hV _).2 (by rwa [sg_sg]), ?_⟩
      show sg (f (sg (sg w))) = y
      rw [sg_sg, e, sg_sg]
    · have hz' := (hV z).1 hz
      rw [hψ', mC_deriv (hf.diff.differentiableAt (V.isOpen.mem_nhds hz')), e, ← hψ.val _ hz']
      show ψ (sg (sg (f (sg z)))) * _ = _
      rw [sg_sg]
  unfold MoT.chg
  rw [hψ.apply hf.diff hf.inj hf.maps (hf.corr_cont γ), hp.apply hf'.diff hf'.inj hf'.maps (hf'.corr_cont γ), h ψ ψ' hψ',
    ← integral_sg fun z => corr γ f z * φ z]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ points V'
  · simp only [e, corr, mC_deriv (hf.diff.differentiableAt (V.isOpen.mem_nhds ((hV z).1 hz)))]
  · simp only [e, S03F1.test_off φ fun h => hz ((hV z).2 h), mul_zero]

/-! ## Area -/

theorem bulk_sg (z : ℂ) : bulkBump (sg z) = bulkBump z := by
  unfold bulkBump
  congr 1
  unfold radialMollifier
  simp only [norm_mul, norm_sg]

theorem atScale_sg {ρ : ℂ → ℝ} (hρ : ∀ z, ρ (sg z) = ρ z) (x : ℂ) (s : ℝ) (w : ℂ) : atScale ρ (sg x) s w = atScale ρ x s (sg w) := by
  unfold atScale
  rw [← hρ, sg_smul, sg_sub, sg_sg]

theorem ball_sg (hU : Mi U U') (z : ℂ) (r : ℝ) : Metric.closedBall z r ⊆ points U ↔ Metric.closedBall (sg z) r ⊆ points U' := by
  constructor <;> intro h w hw
  · refine (hU w).2 (h ?_)
    rw [Metric.mem_closedBall, ← dist_sg, sg_sg]; exact hw
  · rw [← sg_sg w]
    refine (hU _).1 (h ?_)
    rw [Metric.mem_closedBall, dist_sg]; exact hw

theorem areaDens_mir (hU : Mi U U') {k : Fld U} {k' : Fld U'} (h : Mir k k') (s : ℝ) (z : ℂ) :
    areaDens γ k s z = areaDens γ k' s (sg z) := by
  unfold areaDens
  by_cases hz : Metric.closedBall z (Real.exp (-s)) ⊆ points U
  · have hz' := (ball_sg hU z _).1 hz
    rw [ite_eq_left hz, ite_eq_left hz']
    congr 3
    refine h _ _ fun w => ?_
    refine (S03A1A.mt_coe S03A1A.isMoll_bulkBump (s := s) hz' w).trans (Eq.trans ?_ (S03A1A.mt_coe S03A1A.isMoll_bulkBump (s := s) hz (sg w)).symm)
    exact atScale_sg bulk_sg z s w
  · rw [ite_eq_right hz, ite_eq_right fun h' => hz ((ball_sg hU z _).2 h')]

theorem areaApp_mir (hU : Mi U U') {k : Fld U} {k' : Fld U'} (h : Mir k k') (n : ℕ) : areaApp γ k n = (areaApp γ k' n).map sg := by
  refine Measure.ext fun B hB => ?_
  have hm : MeasurableSet (points U) := U.isOpen.measurableSet
  have hm' : MeasurableSet (points U') := U'.isOpen.measurableSet
  rw [Measure.map_apply sg_meas hB]
  unfold areaApp
  rw [withDensity_apply _ hB, withDensity_apply _ (sg_meas hB), Measure.restrict_restrict hB, Measure.restrict_restrict (sg_meas hB),
    ← lintegral_indicator (hB.inter hm), ← lintegral_indicator ((sg_meas hB).inter hm'), ← lintegral_sg]
  refine lintegral_congr fun z => ?_
  have e : sg z ∈ B ∩ points U ↔ z ∈ sg ⁻¹' B ∩ points U' := and_congr Iff.rfl (hU z).symm
  simp only [indicator_apply, e, areaDens_mir hU h, sg_sg]

theorem vague_mir (hU : Mi U U') {k : Fld U} {k' : Fld U'} (h : Mir k k') {μ : Measure ℂ} (H : IsVagueLimitOn (points U') (areaSeq γ k') μ) :
    IsVagueLimitOn (points U) (areaSeq γ k) (μ.map sg) := by
  refine ⟨?_, fun K hK hKU => ?_, fun f hf hfc hfs => ?_⟩
  · rw [sg_map_apply]
    exact measure_mono_null (fun z hz h' => hz ((hU z).1 h')) H.1
  · rw [sg_map_apply]
    exact H.2.1 _ (sgH.isCompact_preimage.2 hK) fun z hz => (hU z).2 (hKU hz)
  · have h1 : ∀ ν : Measure ℂ, ∫ z, f z ∂(ν.map sg) = ∫ z, f (sg z) ∂ν := fun ν => integral_map sg_meas.aemeasurable hf.aestronglyMeasurable
    simp only [areaSeq, areaApp_mir hU h, h1]
    exact H.2.2 (fun z => f (sg z)) (hf.comp sg_cont) (hfc.comp_homeomorph sgH) fun z hz =>
      (hU z).2 (hfs (tsupport_comp_subset_preimage f sg_cont hz))

/-- **The area of the mirrored field.** -/
theorem qArea_mir (hU : Mi U U') {k : Fld U} {k' : Fld U'} (h : Mir k k') : qArea γ k = (qArea γ k').map sg := by
  by_cases H : ∃ μ, IsVagueLimitOn (points U') (areaSeq γ k') μ
  · obtain ⟨μ, hμ⟩ := H
    have h1 := vague_mir hU h (qArea_eq hμ)
    exact QuantumZipper.isVagueLimitOn_unique U.isOpen (qArea_eq h1) h1
  · have H' : ¬∃ μ, IsVagueLimitOn (points U) (areaSeq γ k) μ := fun ⟨μ, hμ⟩ => H ⟨_, vague_mir hU.symm h.symm hμ⟩
    unfold qArea
    rw [dite_eq_right H, dite_eq_right H', Measure.map_zero]

/-! ## Length -/

theorem edge_sg (z : ℂ) : edgeBump (sg z) = edgeBump z := by
  unfold edgeBump
  congr 1
  have e : sg z - Complex.I / 2 = sg (z - Complex.I / 2) := by rw [sg_sub]; simp [sg]; ring
  unfold radialMollifier
  simp only [norm_mul, e, norm_sg]

theorem lenDens_mir {k k' : HField} (h : Mir k k') (s x : ℝ) : lenDens γ k s x = lenDens γ k' s (-x) := by
  unfold lenDens
  congr 3
  refine h _ _ fun w => ?_
  refine (S10.edT_coe s (-x) w).trans (Eq.trans ?_ (S10.edT_coe s x (sg w)).symm)
  rw [← sg_real]
  exact atScale_sg edge_sg x s w

theorem lenApp_mir {k k' : HField} (h : Mir k k') (n : ℕ) : lenApp γ k n = (lenApp γ k' n).map Neg.neg := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply measurable_neg hB]
  unfold lenApp
  rw [withDensity_apply _ hB, withDensity_apply _ (measurable_neg hB), ← lintegral_indicator hB, ← lintegral_indicator (measurable_neg hB),
    ← lintegral_neg_eq_self]
  refine lintegral_congr fun z => ?_
  simp only [indicator_apply, mem_preimage, lenDens_mir h, neg_neg]

theorem vagueR_mir {I : Set ℝ} {k k' : HField} (h : Mir k k') {ν : Measure ℝ} (H : IsVagueLimitOnR (-I) (lenSeq γ k') ν) :
    IsVagueLimitOnR I (lenSeq γ k) (ν.map Neg.neg) := by
  have hn : ∀ B : Set ℝ, ν.map Neg.neg B = ν (Neg.neg ⁻¹' B) := (MeasurableEquiv.neg ℝ).map_apply
  refine ⟨?_, fun K hK hKU => ?_, fun f hf hfc hfs => ?_⟩
  · rw [hn]; exact H.1
  · rw [hn]; exact H.2.1 _ ((Homeomorph.neg ℝ).isCompact_preimage.2 hK) fun z hz => hKU hz
  · have h1 : ∀ ν : Measure ℝ, ∫ z, f z ∂(ν.map Neg.neg) = ∫ z, f (-z) ∂ν := fun ν =>
      integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable
    simp only [lenSeq, lenApp_mir h, h1]
    exact H.2.2 (fun z => f (-z)) (hf.comp continuous_neg) (hfc.comp_homeomorph (Homeomorph.neg ℝ)) fun z hz =>
      hfs (tsupport_comp_subset_preimage f continuous_neg hz)

/-- **The length of the mirrored field**, on an open part of the line. -/
theorem qLenOn_mir {I : Set ℝ} (hI : IsOpen I) {k k' : HField} (h : Mir k k') : qLenOn γ I k = (qLenOn γ (-I) k').map Neg.neg := by
  by_cases H : ∃ μ, IsVagueLimitOnR (-I) (lenSeq γ k') μ
  · have h2 : IsVagueLimitOnR (-I) (lenSeq γ k') (qLenOn γ (-I) k') := by
      unfold qLenOn; rw [dite_eq_left H]; exact H.choose_spec
    have h1 := vagueR_mir h h2
    have H' : ∃ μ, IsVagueLimitOnR I (lenSeq γ k) μ := ⟨_, h1⟩
    refine QuantumZipper.LocalRule.isVagueLimitOnR_unique hI ?_ h1
    unfold qLenOn; rw [dite_eq_left H']; exact H'.choose_spec
  · have H' : ¬∃ μ, IsVagueLimitOnR I (lenSeq γ k) μ := fun ⟨μ, hμ⟩ => H ⟨_, vagueR_mir h.symm (by rwa [neg_neg])⟩
    unfold qLenOn
    rw [dite_eq_right H, dite_eq_right H', Measure.map_zero]

theorem neg_zero_compl : -({0}ᶜ : Set ℝ) = {0}ᶜ := by ext x; simp

theorem qLen_mir {k k' : HField} (h : Mir k k') : qLen γ k = (qLen γ k').map Neg.neg := by
  unfold qLen
  rw [qLenOn_mir isOpen_compl_singleton h, neg_zero_compl]

end MoT.S13X
