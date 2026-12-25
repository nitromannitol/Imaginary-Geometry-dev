import IGBlueprint.Lib.PrintedP4GeneralOuter
import IGBlueprint.Lib.PrintedP4GeneralUnique
import IGBlueprint.Lib.N27_3FinSamp
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N2_9Base
import InteractingSLE.Spec.Supplement.G7Measurable
import InteractingSLE.Spec.Restart.R1Flow

/-!
# The line stopped at the exit from a bounded open set is read from the field on the set
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric TopologicalSpace
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.PrintedIV.General

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.RLC
open InteractingSLE.Restart.FlowLocalityGen InteractingSLE.Restart.FlowStopIdentCMI
open IGBlueprint.Lib.N22_1Fin (dirFld dirFld_apply)
open IGBlueprint.Lib.N37_4Fin (ixIn sm supp_sm supp_fam)
attribute [-instance] curveTopology

/-! ### A set which is symmetric about the real line -/

/-- Reflection into the closed upper half plane. -/
def fold (z : ℂ) : ℂ := (z.re : ℂ) + (|z.im| : ℝ) * Complex.I

theorem continuous_fold : Continuous fold := by unfold fold; fun_prop

theorem fold_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : fold z = z := by
  refine Complex.ext (by simp [fold]) ?_
  simp [fold, abs_of_nonneg hz]

theorem fold_conj (z : ℂ) : fold (conj z) = fold z := by simp [fold]

theorem norm_fold (z : ℂ) : ‖fold z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp [fold, Complex.normSq_apply]

theorem exitTime_le {A B : Set ℂ} {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → η t ∉ B → η t ∉ A) : exitTime A η ζ ≤ exitTime B η ζ := by
  refine le_min (min_le_left _ _) (le_iInf₂ fun t ht => ?_)
  by_cases h' : (t : ℝ≥0∞) ≤ ζ
  · exact (min_le_right _ _).trans (iInf₂_le t (h t h' ht))
  · exact (min_le_left _ _).trans (le_of_not_ge h')

theorem upTo_fold (V : Set ℂ) {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (him : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → 0 ≤ (η t).im) : upTo V η ζ = upTo (fold ⁻¹' V) η ζ := by
  have e : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → (η t ∈ fold ⁻¹' V ↔ η t ∈ V) := fun t ht => by
    rw [mem_preimage, fold_of_im_nonneg (him t ht)]
  have h : exitTime V η ζ = exitTime (fold ⁻¹' V) η ζ :=
    le_antisymm (exitTime_le fun t ht h1 h2 => h1 ((e t ht).2 h2))
      (exitTime_le fun t ht h1 h2 => h1 ((e t ht).1 h2))
  show completedTrace η (exitTime V η ζ) = completedTrace η (exitTime (fold ⁻¹' V) η ζ)
  rw [h]

/-! ### Stopping a curve at a decreasing family of closed sets -/

theorem tendsto_through (c : Curve) {U : ℕ → Set Sph} (hU : ∀ n, IsClosed (U n)) (ha : Antitone U) :
    Tendsto (fun n => c.through (U n)) atTop (𝓝 (c.through (⋂ n, U n))) := by
  set L := c.firstTime (⋂ n, U n) with hL
  have hne : ∀ A : Set Sph, (insert 1 {t ∈ unitInterval | c.run t ∈ A}).Nonempty := fun A =>
    insert_nonempty _ _
  have hbd : ∀ A : Set Sph, BddBelow (insert 1 {t ∈ unitInterval | c.run t ∈ A}) := fun A => by
    refine ⟨0, ?_⟩
    rintro t (rfl | ht)
    exacts [zero_le_one, ht.1.1]
  have hrun : ∀ t : unitInterval, c.run t = c.rep t := fun t => by
    unfold Curve.run
    rw [dif_pos t.2]
  have hle : ∀ n, c.firstTime (U n) ≤ L := fun n =>
    csInf_le_csInf (hbd _) (hne _)
      (insert_subset_insert fun t ht => ⟨ht.1, mem_iInter.1 ht.2 n⟩)
  have ht : Tendsto (fun n => c.firstTime (U n)) atTop (𝓝 L) := by
    refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr =>
      Eventually.of_forall fun n => (hle n).trans_lt hr⟩
    rcases lt_or_ge r 0 with h0 | h0
    · exact Eventually.of_forall fun n => h0.trans_le (N2_9.firstTime_nonneg c (U n))
    obtain ⟨r', hr1, hr2⟩ := exists_between hr
    have hr'1 : r' < 1 := hr2.trans_le (N2_9.firstTime_le_one c _)
    set K : ℕ → Set unitInterval := fun n => {t | (t : ℝ) ≤ r' ∧ c.rep t ∈ U n} with hK
    have hKc : ∀ n, IsClosed (K n) := fun n =>
      (isClosed_le continuous_subtype_val continuous_const).inter
        ((hU n).preimage (map_continuous c.rep))
    have hKe : ∃ n, K n = ∅ := by
      by_contra h0
      have h : ∀ n, (K n).Nonempty := fun n => nonempty_iff_ne_empty.2 fun h' => h0 ⟨n, h'⟩
      obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
        (fun n t ht => ⟨ht.1, ha n.le_succ ht.2⟩) h (hKc 0).isCompact hKc
      rw [mem_iInter] at ht
      have h1 : L ≤ (t : ℝ) := csInf_le (hbd _) (mem_insert_of_mem _
        ⟨t.2, by rw [hrun]; exact mem_iInter.2 fun n => (ht n).2⟩)
      exact absurd (h1.trans (ht 0).1) (not_le.2 hr2)
    obtain ⟨n, hn⟩ := hKe
    filter_upwards [eventually_ge_atTop n] with m hm
    refine hr1.trans_le (le_csInf (hne _) ?_)
    rintro t (rfl | ⟨htI, htU⟩)
    · exact hr'1.le
    by_contra h
    have : (⟨t, htI⟩ : unitInterval) ∈ K n :=
      ⟨(not_le.1 h).le, ha hm (by rw [← hrun]; exact htU)⟩
    rw [hn] at this
    exact this
  have htau : Tendsto (fun n => N2_9.tau c (U n)) atTop (𝓝 (N2_9.tau c (⋂ n, U n))) :=
    tendsto_subtype_rng.2 ht
  simp only [N2_9.through_eq]
  exact ((CurveBorel.continuous_ofRaw.comp (N2_9.cut.curry.continuous.comp
    (continuous_const.prodMk continuous_id : Continuous fun τ : unitInterval => (c.rep, τ)))).tendsto
      _).comp htau

/-! ### The shifts off a compact set do not change the stopped line -/

theorem shift_inv {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ) {V : Set ℂ}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hconj : ∀ z ∈ closure V, conj z ∈ closure V)
    {c : N37_4Fin.Ix →₀ ℤ} (hc : c ∈ ixIn (QuantumZipper.H \ closure V))
    {η : HField → ℝ≥0 → ℂ} {ζ : HField → ℝ≥0∞}
    (hfl : IsFlowLine k b.value b.changes x θ b.law id η ζ) :
    ∀ᵐ y ∂b.law, (b.line k x θ (y + dirFld hWin (sm c) 1)).through (pt '' V)ᶜ
      = (b.line k x θ y).through (pt '' V)ᶜ := by
  have : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have hG := N27_4Fin.gff_law hb
  have h13 : Exist.Theorem13Statement.{0} := AuditFix.ContactInputs.theorem13
  have h12 : Exist.Theorem12Statement.{0} := AuditFix.ContactInputs.theorem12
  have h12p := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12 h13
  have hCM := flowLineStopIdentGStatement_of_pocketMeanIdent.{0} pocketMeanIdentStatement
  have hext : ∀ κ : ℝ, 0 < κ → κ < 4 → Restart.StoppedExtendWF.StoppedHullExtendGKStatement.{0} κ :=
    fun κ hκ _ => WFS.stoppedHullExtendGKStatement_of_through hκ (WFS.throughKernelStatement h12 h13 hκ)
  obtain ⟨u, hu, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  have hq : IsBoundedHarmonicExtension (fun y => b.value y - b.value y)
      ((b.changes ∪ b.changes : Finset ℝ) : Set ℝ) fun z => u z - u z :=
    isBoundedHarmonicExtension_mono' (isBoundedHarmonicExtension_sub hu hu)
      (by simp only [Finset.coe_union]; exact (union_comm _ _).subset)
  set g : ℂ → ℝ := (sm c).1 with hg
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := (sm c).2.1
  have hgc : HasCompactSupport g := (sm c).2.2.1
  have hgsupp : tsupport g ⊆ QuantumZipper.H \ closure V :=
    (supp_sm c).trans (iUnion₂_subset fun j hj => (supp_fam j).trans (hc j hj))
  have hg0 : ∀ z : ℂ, z.im ≤ 0 → g z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => absurd (show 0 < z.im from (hgsupp h).1) (not_lt.2 hz)
  let F : CMCut :=
    { f := fun z => g (conj z) - g z
      smooth := (hgs.comp Complex.conjCLE.contDiff).sub hgs
      compact := (hgc.comp_homeomorph Complex.conjCLE.toHomeomorph).sub hgc
      odd := fun z => by
        show g (conj (conj z)) - g (conj z) = -(g (conj z) - g z)
        rw [Complex.conj_conj, neg_sub] }
  have hFf : ∀ z, F.f z = g (conj z) - g z := fun _ => rfl
  set N : Set ℂ := (tsupport F.f)ᶜ with hN
  have hNo : IsOpen N := (isClosed_tsupport _).isOpen_compl
  have hKN : closure V ⊆ N := by
    intro z hz h
    have hcl : tsupport F.f ⊆ (fun w => conj w) ⁻¹' tsupport g ∪ tsupport g := by
      refine closure_minimal (fun w hw => ?_)
        (((isClosed_tsupport g).preimage Complex.continuous_conj).union (isClosed_tsupport g))
      by_contra h'
      rw [mem_union, not_or] at h'
      have h1 : g (conj w) = 0 := image_eq_zero_of_notMem_tsupport h'.1
      have h2 : g w = 0 := image_eq_zero_of_notMem_tsupport h'.2
      exact hw (by rw [hFf, h1, h2, sub_zero])
    rcases hcl h with h' | h'
    · exact (hgsupp h').2 (hconj z hz)
    · exact (hgsupp h').2 hz
  have hF0 : ∀ z ∈ N, F.f =ᶠ[𝓝 z] 0 := fun z hz => notMem_tsupport_iff_eventuallyEq.1 hz
  have hFq : ∀ z ∈ N, z ∈ QuantumZipper.H → F.f z = u z - u z := fun z hz _ => by
    rw [sub_self]; exact (hF0 z hz).eq_of_nhds
  have hFΔ : ∀ z ∈ N, QuantumZipper.K3.greenDensity F.f z = 0 := fun z hz => by
    have h0 : Laplacian.laplacian F.f z = 0 := by
      rw [(InnerProductSpace.laplacian_congr_nhds (hF0 z hz)).eq_of_nhds]
      simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
        iteratedFDeriv_zero_fun]
    unfold QuantumZipper.K3.greenDensity
    rw [h0, mul_zero]
  have huc : ContinuousOn u QuantumZipper.H := fun z hz => ((hu.1 z hz).1.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hu.2.1
  have hΛ := F.ae_tendsto_pair huc hC (hG.2 u hu)
  have hΛm : Measurable fun y : HField => F.pair (id y) := F.measurable_pair.comp hG.1
  have hint := integrable_exp_neg_of_isGFF hb hG F F.abs_testSeq_le hΛm hΛ
  set E : ℝ := ∫ y : HField, Real.exp (-F.pair (id y)) ∂b.law with hE
  have hE0 : 0 < E := integral_exp_pos hint
  set k' : ℝ := E⁻¹ with hk'
  have hk0 : 0 < k' := inv_pos.2 hE0
  have hZint : Integrable (fun y : HField => k' * Real.exp (-F.pair (id y))) b.law := hint.const_mul k'
  have hprob : IsProbabilityMeasure
      (b.law.withDensity fun y => ENNReal.ofReal (k' * Real.exp (-F.pair (id y)))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZint (ae_of_all _ fun y => (mul_pos hk0 (Real.exp_pos _)).le),
      integral_const_mul, ← hE, hk', inv_mul_cancel₀ hE0.ne', ENNReal.ofReal_one]
  have hĤ := isGFFWithBoundaryData_shift hb F hq hG F.abs_testSeq_le F.tendsto_testSeq hΛm hΛ hint
    hk0 hprob
  obtain ⟨α, ξ, hα⟩ := exists_isFlowLine_of_param h12p h13 hk.1 hb x θ hĤ
  have hstop := ae_stoppedAgree_of_G hCM hext h12p h13 hk.1 hk.2 hb hb isOpen_univ (fun _ _ => rfl)
    hNo (fun _ _ _ => mem_univ _) hV hVb hKN hq hFq hFΔ x θ hG F.abs_testSeq_le F.tendsto_testSeq
    hΛm hΛ hk0 hprob hfl hα
  -- the shifted field is the field plus the direction
  have hshift : ∀ y : HField, y + SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens
      (fun z => (u z - u z) - F.f z) = y + dirFld hWin (sm c) 1 := by
    intro y
    congr 1
    refine DFunLike.ext _ _ fun φ => ?_
    have hTc : ContinuousOn (fun z => (u z - u z) - F.f z) (upperHalfPlaneOpens : Set ℂ) :=
      (huc.sub huc).sub F.smooth.continuous.continuousOn
    rw [SupercriticalConformalCovariance.GM24.smoothDist_apply hTc, dirFld_apply, one_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · have hzH : 0 < z.im := φ.tsupport_subset hz
      have h1 : g (conj z) = 0 := hg0 _ (by rw [Complex.conj_im]; linarith)
      show φ z * ((u z - u z) - F.f z) = φ z * g z
      rw [hFf, h1]; ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have := hprob
  have h0Q : b.law ≪ b.law.withDensity fun y => ENNReal.ofReal (k' * Real.exp (-F.pair (id y))) :=
    absolutelyContinuous_withDensity_exp hΛm hk0
  filter_upwards [hstop, N62_6Fin.line_eq_of hk.1 hfl, N5_2.ae_continuousOn hfl,
    N5_2.ae_transient hk.1 (N5_2.word_ordered b k x θ) hfl,
    h0Q.ae_le (N62_6Fin.line_eq_of hk.1 hα), h0Q.ae_le (N5_2.ae_continuousOn hα),
    h0Q.ae_le (N5_2.ae_transient hk.1 (N5_2.word_ordered b k x θ) hα)] with y h1 h2 h3 h4 h5 h6 h7
  have e2 : b.line k x θ y = completedTrace (η y) (ζ y) := h2
  have e5 : b.line k x θ (y + dirFld hWin (sm c) 1) = completedTrace (α y) (ξ y) := by
    rw [← hshift y]
    exact h5
  rw [e5, e2, through_exit hV ⟨h6, h7⟩, through_exit hV ⟨h3, h4⟩, upTo_of_stoppedAgree h1]

/-! ### Existence -/

/-- The line stopped at the exit from a symmetric bounded open set whose closure is inside `W` is
read from the field on `V`. -/
theorem stopped_reader {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ) {V : Set ℂ}
    (hV : IsOpen V) {Vn W : Set ℂ} (hVn : IsOpen Vn) (hVnb : Bornology.IsBounded Vn)
    (hW : IsOpen W) (hKW : closure Vn ⊆ W) (hWV : ∀ z : ℂ, 0 < z.im → z ∈ W → z ∈ V)
    (hconj : ∀ z ∈ closure Vn, conj z ∈ closure Vn)
    {η : HField → ℝ≥0 → ℂ} {ζ : HField → ℝ≥0∞}
    (hfl : IsFlowLine k b.value b.changes x θ b.law id η ζ) :
    ∃ F : Fld (win V hV) → Curve, Measurable F ∧
      ∀ᵐ y ∂b.law, (b.line k x θ y).through (pt '' Vn)ᶜ = F (restrictField (win V hV) y) := by
  have : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have : StandardBorelSpace (Fld (win V hV)) := LQGMetric.standardBorelSpace_distOn _
  have hG := N27_4Fin.gff_law hb
  have hmean := N25_6Fin.mean_spec hb
  set c0 : HField → HField := WholeField.centredField id b.mean with hc0def
  have hc0 := Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hG hmean
  set S : HField := -c0 0 with hS
  have hcS : ∀ y, c0 y + S = y := fun y => by
    simp only [hS, hc0def, WholeField.centredField, id_eq]
    abel
  set π : HField → Fld (win V hV) := restrictField (win V hV) with hπdef
  have hWh : win V hV ≤ hWin := inf_le_right
  have hπm : Measurable π := N2_3R.measurable_restrictField hWh
  have hσ : LocalSets.fieldSigmaOn c0 W ≤ MeasurableSpace.comap π inferInstance := by
    refine iSup₂_le fun ψ hψ => ?_
    have hsub : tsupport ψ ⊆ points (win V hV) := fun z hz =>
      ⟨hWV z (ψ.tsupport_subset hz) (hψ hz), ψ.tsupport_subset hz⟩
    have e1 : ⇑(asTest (win V hV) ψ) = ⇑ψ := N2_3.coe_asTest ψ hsub
    have e2 : asTest hWin (asTest (win V hV) ψ) = ψ := by
      refine DFunLike.ext' ?_
      rw [N2_3.coe_asTest _ (by rw [e1]; exact ψ.tsupport_subset), e1]
    set D : HField := SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens b.mean
      with hD
    have e3 : (fun y => c0 y ψ)
        = (fun z : Fld (win V hV) => z (asTest (win V hV) ψ) - D ψ) ∘ π := by
      funext y
      show y ψ - D ψ = π y (asTest (win V hV) ψ) - D ψ
      rw [hπdef, N2_3R.restrictField_apply hWh, e2]
    rw [e3, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.comap_le ((LQGMetric.measurable_distOn_apply _).sub_const _))
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real Curve
  set ρ : Curve → ℝ≥0∞ := fun a => ENNReal.ofReal (Real.arctan (e a) / Real.pi + 1 / 2) with hρ
  have hρm : Measurable ρ :=
    ((Real.continuous_arctan.measurable.comp he.measurable).div_const _ |>.add_const _).ennreal_ofReal
  have hrange : ∀ t : ℝ, 0 ≤ Real.arctan t / Real.pi + 1 / 2 ∧ Real.arctan t / Real.pi + 1 / 2 ≤ 1 := by
    intro t
    have h1 : -(1 / 2 : ℝ) ≤ Real.arctan t / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; linarith [Real.neg_pi_div_two_lt_arctan t]
    have h2 : Real.arctan t / Real.pi ≤ 1 / 2 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.arctan_lt_pi_div_two t]
    constructor <;> linarith
  have hρinj : Function.Injective ρ := by
    intro a a' h
    have h1 := (ENNReal.ofReal_eq_ofReal_iff (hrange _).1 (hrange _).1).1 h
    have h2 : Real.arctan (e a) / Real.pi = Real.arctan (e a') / Real.pi := by linarith
    exact he.injective (Real.arctan_injective ((div_left_inj' Real.pi_ne_zero).1 h2))
  obtain ⟨ρi, hρi, hρe⟩ := (hρm.measurableEmbedding hρinj).exists_measurable_extend
    (g := id) measurable_id fun _ => ⟨default⟩
  have hA : IsClosed ((pt '' Vn : Set Sph)ᶜ) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap Vn hVn).isClosed_compl
  set r : HField → ℝ≥0∞ := fun T => ρ ((b.line k x θ (T + S)).through (pt '' Vn)ᶜ) with hr
  have hrm : Measurable r := hρm.comp ((Lib.N37_3.measurable_through hA).comp
    ((N27_3Fin.measurable_line hk b x θ).comp (N25_2.measurable_add_fld S)))
  have hr1 : ∀ T, r T ≤ 1 := fun T => ENNReal.ofReal_le_one.2 (hrange _).2
  have hinv : ∀ c ∈ ixIn (QuantumZipper.H \ closure Vn), ∀ᵐ y ∂b.law,
      r (c0 y + dirFld hWin (sm c) 1) = r (c0 y) := by
    intro c hc
    filter_upwards [shift_inv hk hb x θ hVn hVnb hconj hc hfl] with y h
    show ρ ((b.line k x θ (c0 y + dirFld hWin (sm c) 1 + S)).through (pt '' Vn)ᶜ)
      = ρ ((b.line k x θ (c0 y + S)).through (pt '' Vn)ᶜ)
    rw [add_right_comm, hcS, h]
  obtain ⟨F, hF, h⟩ := GeneralOuter.reader_of_inv hc0 hVnb.isCompact_closure hW hKW hπm hσ hrm
    hr1 hinv
  refine ⟨ρi ∘ F, hρi.comp hF, h.mono fun y h => ?_⟩
  have h' : ρ ((b.line k x θ y).through (pt '' Vn)ᶜ) = F (π y) := by
    rw [← h]
    show _ = ρ ((b.line k x θ (c0 y + S)).through (pt '' Vn)ᶜ)
    rw [hcS]
  show _ = ρi (F (π y))
  rw [← h']
  exact (congrFun hρe _).symm

/-- **The line stopped at the exit from a bounded open set is read from the field on the set.** -/
theorem upTo_reader {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ) {V : Set ℂ}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {η : HField → ℝ≥0 → ℂ} {ζ : HField → ℝ≥0∞}
    (hfl : IsFlowLine k b.value b.changes x θ b.law id η ζ) :
    ∃ F : Fld (win V hV) → Curve, Measurable F ∧
      ∀ᵐ y ∂b.law, upTo V (η y) (ζ y) = F (restrictField (win V hV) y) := by
  have : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  set W : Set ℂ := fold ⁻¹' V with hWdef
  have hW : IsOpen W := hV.preimage continuous_fold
  have hWb : Bornology.IsBounded W := by
    obtain ⟨R, hR⟩ := hVb.exists_norm_le
    exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun z hz =>
      mem_closedBall_zero_iff.2 (by rw [← norm_fold]; exact hR _ hz)
  have hWc : Wᶜ.Nonempty := by
    rw [nonempty_compl]
    intro h
    rw [h] at hWb
    exact NormedSpace.unbounded_univ ℝ ℂ hWb
  have hWconj : ∀ z, conj z ∈ W ↔ z ∈ W := fun z => by
    rw [hWdef, mem_preimage, mem_preimage, fold_conj]
  set Vn : ℕ → Set ℂ := fun n => {z | z ∈ W ∧ 1 / ((n : ℝ) + 1) < infDist z Wᶜ} with hVn
  have hVno : ∀ n, IsOpen (Vn n) := fun n =>
    hW.inter (isOpen_lt continuous_const (continuous_infDist_pt _))
  have hVnb : ∀ n, Bornology.IsBounded (Vn n) := fun n => hWb.subset fun _ h => h.1
  have hKW : ∀ n, closure (Vn n) ⊆ W := fun n z hz => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ infDist z Wᶜ :=
      closure_minimal (fun w (hw : w ∈ Vn n) => hw.2.le)
        (isClosed_le continuous_const (continuous_infDist_pt _)) hz
    by_contra h
    rw [infDist_zero_of_mem (show z ∈ Wᶜ from h)] at h1
    exact absurd h1 (not_le.2 (by positivity))
  have hVnconj : ∀ n, ∀ z ∈ closure (Vn n), conj z ∈ closure (Vn n) := fun n z hz => by
    refine map_mem_closure Complex.continuous_conj hz fun w hw => ⟨(hWconj w).2 hw.1, ?_⟩
    have himg : (fun w => conj w) '' Wᶜ = Wᶜ := by
      ext a
      constructor
      · rintro ⟨a', ha', rfl⟩
        exact fun h => ha' ((hWconj a').1 h)
      · intro ha
        exact ⟨conj a, fun h => ha ((hWconj a).1 h), Complex.conj_conj a⟩
    rw [← himg, infDist_image Complex.isometry_conj]
    exact hw.2
  have hWV : ∀ z : ℂ, 0 < z.im → z ∈ W → z ∈ V := fun z hz h => by
    rwa [hWdef, mem_preimage, fold_of_im_nonneg hz.le] at h
  have hstep := fun n => stopped_reader hk hb x θ hV (hVno n) (hVnb n) hW (hKW n) hWV (hVnconj n) hfl
  choose F hF hFe using hstep
  have : Nonempty Curve := ⟨default⟩
  refine ⟨fun z => limUnder atTop fun n => F n z,
    (StronglyMeasurable.limUnder fun n => (hF n).stronglyMeasurable).measurable, ?_⟩
  set U : ℕ → Set Sph := fun n => (pt '' Vn n)ᶜ with hU
  have hUc : ∀ n, IsClosed (U n) := fun n =>
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ (hVno n)).isClosed_compl
  have hUa : Antitone U := fun n m hnm => by
    refine compl_subset_compl.2 (image_mono fun z hz => ⟨hz.1, lt_of_le_of_lt ?_ hz.2⟩)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  have hUW : ⋂ n, U n = (pt '' W)ᶜ := by
    show ⋂ n, (pt '' Vn n)ᶜ = (pt '' W)ᶜ
    rw [← compl_iUnion, ← image_iUnion]
    congr 2
    ext z
    rw [mem_iUnion]
    refine ⟨fun ⟨n, h⟩ => h.1, fun h => ?_⟩
    have hpos : 0 < infDist z Wᶜ :=
      (hW.isClosed_compl.notMem_iff_infDist_pos hWc).1 (fun h' => h' h)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact ⟨n, h, hn⟩
  filter_upwards [ae_all_iff.2 hFe, N62_6Fin.line_eq_of hk.1 hfl, N5_2.ae_continuousOn hfl,
    N5_2.ae_transient hk.1 (N5_2.word_ordered b k x θ) hfl, Supp7.ae_im_nonneg_of_isFlowLine hfl]
    with y h1 h2 h3 h4 h5
  have e2 : b.line k x θ y = completedTrace (η y) (ζ y) := h2
  have ht := tendsto_through (b.line k x θ y) hUc hUa
  rw [hUW] at ht
  have ht' : Tendsto (fun n => F n (restrictField (win V hV) y)) atTop
      (𝓝 ((b.line k x θ y).through (pt '' W)ᶜ)) := ht.congr h1
  show upTo V (η y) (ζ y) = limUnder atTop fun n => F n (restrictField (win V hV) y)
  rw [ht'.limUnder_eq, e2, through_exit hW ⟨h3, h4⟩]
  exact upTo_fold V h5

/-- **The line stopped at the exit from a bounded open set exists and does not depend on the choice
of nearby data.** -/
theorem lineUpTo_exists_unique {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b : Steps) (V : Set ℂ)
    (hd : NearData g S u b V) (h : Ω → HField) (_hh : InteractingSLE.IsGFFWithBoundaryData P h g S)
    (hlaw : HasLawOn P h (gffLaw hWin u)) (x θ : ℝ) (hx : (x : ℂ) ∈ V) (hr : (b.word k x θ).ready) :
    (∃ X, LineUpTo k b x θ V hd.open_ P h X) ∧
    ∀ b' : Steps, NearData g S u b' V → ∀ X X', LineUpTo k b x θ V hd.open_ P h X →
      LineUpTo k b' x θ V hd.open_ P h X' → X =ᵐ[P] X' := by
  refine ⟨?_, fun b' hd' X X' hX hX' =>
    lineUpTo_unique P k hk g S u b V hd h hlaw x θ hx hr b' hd' X X' hX hX'⟩
  have hb : b.valid := hd.valid
  have : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have h13 : Exist.Theorem13Statement.{0} := AuditFix.ContactInputs.theorem13
  have h12 : Exist.Theorem12Statement.{0} := AuditFix.ContactInputs.theorem12
  have h12p := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12 h13
  obtain ⟨η, ζ, hfl⟩ := exists_isFlowLine_of_param h12p h13 hk.1 hb x θ (N27_4Fin.gff_law hb)
  obtain ⟨F, hF, hFe⟩ := upTo_reader hk hb x θ hd.open_ hd.isBounded hfl
  have hrm : Measurable (restrictField (U := hWin) (win V hd.open_)) :=
    N2_3R.measurable_restrictField inf_le_right
  exact ⟨fun ω => F (restrictField (win V hd.open_) (h ω)),
    (hF.comp hrm).comp_aemeasurable hlaw.1, F, η, ζ, hF, hfl, hFe, ae_of_all _ fun _ => rfl⟩

end IGBlueprint.PrintedIV.General
