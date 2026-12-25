import IGBlueprint.Lib.N76_5Side
import IGBlueprint.Lib.N76_5TailPremises
import IGBlueprint.Lib.SobolevPush
import IGBlueprint.Lib.N9_5FinSob
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N22_1MarkovCore

/-! The field clause of `TailAgreement`: the two fields agree across the removable seam. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal Real ContDiff

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint IGBlueprint.N765 LQGMetric InteractingSLE.GFF
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib.N4_1

/-- A distribution which vanishes on every member of a family of disjoint open sets vanishes on
the tests carried by their union. -/
theorem zero_of_disjoint_cover {W : Window} (d : Fld W) (S : Set (Set ℂ))
    (hO : ∀ s ∈ S, IsOpen s) (hdis : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint s t)
    (hz : ∀ s ∈ S, ∀ φ : Test W, tsupport φ ⊆ s → d φ = 0) (φ : Test W)
    (h : tsupport φ ⊆ ⋃₀ S) : d φ = 0 := by
  classical
  have hcpt : IsCompact (tsupport φ) := φ.hasCompactSupport
  rw [sUnion_eq_biUnion] at h
  obtain ⟨T, hTS, hTf, hTc⟩ := hcpt.elim_finite_subcover_image (b := S) (c := fun s => s) hO h
  set F := hTf.toFinset with hF
  have hmem : ∀ s ∈ F, s ∈ S := fun s hs => hTS (hTf.mem_toFinset.1 hs)
  have hcov : tsupport φ ⊆ ⋃ s ∈ F, s := fun z hz' => by
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (hTc hz')
    exact mem_iUnion₂.2 ⟨s, hTf.mem_toFinset.2 hs, hzs⟩
  have piece : ∀ s ∈ F, ∃ χ : Test W, (∀ z, χ z = s.indicator φ z) ∧ tsupport χ ⊆ s := by
    intro s hs
    have hsupp : tsupport (s.indicator φ) ⊆ s ∩ tsupport φ := by
      have hcl : IsClosed (tsupport φ \ ⋃ t ∈ {t ∈ S | t ≠ s}, t) :=
        (isClosed_tsupport _).sdiff (isOpen_biUnion fun t ht => hO t ht.1)
      have hsub : Function.support (s.indicator φ) ⊆ tsupport φ \ ⋃ t ∈ {t ∈ S | t ≠ s}, t := by
        intro z hz'
        rw [support_indicator] at hz'
        refine ⟨subset_tsupport _ hz'.2, fun hc => ?_⟩
        obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hc
        exact (hdis t ht.1 s (hmem s hs) ht.2).le_bot ⟨hzt, hz'.1⟩
      intro z hz'
      have h1 := closure_minimal hsub hcl hz'
      refine ⟨?_, h1.1⟩
      obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 (hcov h1.1)
      by_cases hts : t = s
      · exact hts ▸ hzt
      · exact absurd (mem_iUnion₂.2 ⟨t, ⟨hmem t ht, hts⟩, hzt⟩) h1.2
    have hcd : ContDiff ℝ ∞ (s.indicator φ) := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz' : z ∈ tsupport (s.indicator φ)
      · have hzs := (hsupp hz').1
        refine φ.contDiff.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [(hO s (hmem s hs)).mem_nhds hzs] with y hy
        exact indicator_of_mem hy _
      · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hz')
    have hcs : HasCompactSupport (s.indicator φ) :=
      hcpt.of_isClosed_subset (isClosed_tsupport _) fun z hz' => (hsupp hz').2
    exact ⟨⟨s.indicator φ, hcd, hcs, fun z hz' => φ.tsupport_subset (hsupp hz').2⟩,
      fun _ => rfl, fun z hz' => (hsupp hz').1⟩
  choose! χ hχ hχs using piece
  have hsum : ∀ (G : Finset (Set ℂ)) (z : ℂ), (∑ s ∈ G, χ s : Test W) z = ∑ s ∈ G, χ s z := by
    intro G z
    induction G using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  have e : φ = ∑ s ∈ F, χ s := by
    ext z
    rw [hsum]
    by_cases hz' : z ∈ tsupport φ
    · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (hcov hz')
      rw [Finset.sum_eq_single_of_mem s hs, hχ s hs, indicator_of_mem hzs]
      intro t ht hts
      rw [hχ t ht, indicator_of_notMem]
      exact fun hzt => (hdis t (hmem t ht) s (hmem s hs) hts).le_bot ⟨hzt, hzs⟩
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz'
      rw [h0, Finset.sum_eq_zero]
      intro s hs
      rw [hχ s hs]
      by_cases hzs : z ∈ s
      · rw [indicator_of_mem hzs, h0]
      · exact indicator_of_notMem hzs _
  rw [e, map_sum]
  exact Finset.sum_eq_zero fun s hs => hz s (hmem s hs) (χ s) (hχs s hs)

theorem int_mul {O : Set ℂ} (hO : IsOpen O) {F χ : ℂ → ℝ} (hF : ContinuousOn F O)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O) :
    Integrable (fun z => F z * χ z) := by
  have h : Continuous (fun z => F z * χ z) :=
    (hF.mul hχ.continuousOn).continuous_of_tsupport_subset hO
      ((tsupport_mul_subset_right (f := F) (g := χ)).trans hs)
  exact h.integrable_of_hasCompactSupport hc.mul_left

theorem cont_log_deriv {O : Set ℂ} (hO : IsOpen O) {s : ℂ → ℂ} (hs : DifferentiableOn ℂ s O)
    (hi : InjOn s O) : ContinuousOn (fun z => Real.log ‖deriv s z‖) O :=
  (hs.deriv hO).continuousOn.norm.log fun _ hz =>
    norm_ne_zero_iff.2 (N79_1Ring.deriv_ne_zero_of_injOn hO hs hi hz)

/-- The identity of the two fields on the tests carried by one bead. -/
theorem sheet_eq {γ c : ℝ} {g s s' : ℂ → ℂ} {O : Window} (hgd : DifferentiableOn ℂ g (points O))
    (hgi : InjOn g (points O)) (hg0 : ∀ z ∈ points O, deriv g z ≠ 0)
    (hs : DifferentiableOn ℂ s stripArea) (hsi : InjOn s stripArea)
    (hs' : DifferentiableOn ℂ s' stripArea) (hsi' : InjOn s' stripArea)
    (agree : ∀ z ∈ stripArea, s z ∈ points O → g (s z) = s' z)
    {h h' : PlaneField} {k : Fld quantumStrip}
    (P1 : PullAdd s (fun z => quantumQ γ*Real.log ‖deriv s z‖) h k)
    (P2 : PullAdd s' (fun z => quantumQ γ*Real.log ‖deriv s' z‖) h'
      (k + regular quantumStrip (fun _ => c)))
    (φ : Test O) (hφ : tsupport φ ⊆ s '' stripArea) :
    h (testIncl O ⊤ φ) =
      h' (testIncl (imgWin O g hgd hgi) ⊤ (confPushTest (bij_imgWin hgd hgi) φ)) +
        ∫ z, (quantumQ γ*Real.log ‖deriv g z‖ - c) * φ z := by
  have hS : IsOpen stripArea :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hQ : points quantumStrip = stripArea := hS.interior_eq
  have hsQ : DifferentiableOn ℂ s (points quantumStrip) := hQ.symm ▸ hs
  have hsiQ : InjOn s (points quantumStrip) := hQ.symm ▸ hsi
  set R : Window := imgWin quantumStrip s hsQ hsiQ with hR
  have hRp : points R = s '' stripArea := by
    show s '' points quantumStrip = _
    rw [hQ]
  have hRo : IsOpen (s '' stripArea) := hRp ▸ R.isOpen
  set t : ℂ → ℂ := invFunOn s stripArea with ht
  have hts : ∀ z ∈ stripArea, t (s z) = z := fun _ hz => hsi.leftInvOn_invFunOn hz
  have hst : ∀ w ∈ s '' stripArea, s (t w) = w ∧ t w ∈ stripArea := by
    rintro w ⟨z, hz, rfl⟩
    rw [hts z hz]
    exact ⟨rfl, hz⟩
  have htd : DifferentiableOn ℂ t (points R) := by
    rw [hRp]
    exact SmallGammaGeodesics.CC.differentiableOn_leftInv hS hs hsi hts
  have hti : InjOn t (points R) := by
    rw [hRp]
    exact fun a ha b hb e => by rw [← (hst a ha).1, ← (hst b hb).1, e]
  have htd0 : ∀ z ∈ points R, deriv t z ≠ 0 := fun z hz =>
    N79_1Ring.deriv_ne_zero_of_injOn R.isOpen htd hti hz
  have hTR : imgWin R t htd hti ≤ quantumStrip := by
    rintro w ⟨y, hy, rfl⟩
    show t y ∈ points quantumStrip
    rw [hQ]
    rw [hRp] at hy
    exact (hst y hy).2
  have hOR : tsupport φ ⊆ points R := hRp.symm ▸ hφ
  set φR : Test R := ⟨φ, φ.contDiff, φ.hasCompactSupport, hOR⟩ with hφR
  set χ : Test quantumStrip := testIncl _ quantumStrip (confPushTest (bij_imgWin htd hti) φR) with hχ
  have hχv : ∀ z, χ z = confPushTest (bij_imgWin htd hti) φR z := fun z => by
    rw [hχ, coe_testIncl hTR]
  have hd0s : ∀ z ∈ stripArea, deriv s z ≠ 0 := fun z hz =>
    N79_1Ring.deriv_ne_zero_of_injOn hS hs hsi hz
  have hd0s' : ∀ z ∈ stripArea, deriv s' z ≠ 0 := fun z hz =>
    N79_1Ring.deriv_ne_zero_of_injOn hS hs' hsi' hz
  have hχs : ∀ z ∈ stripArea, χ z = ‖deriv s z‖^2 * φ (s z) := by
    intro z hz
    have hsz : s z ∈ points R := hRp.symm ▸ mem_image_of_mem s hz
    have h1 := confPush_apply_image htd hti htd0 φR hsz
    rw [hts z hz] at h1
    have h2 : deriv t (s z) * deriv s z = 1 := by
      have hc : HasDerivAt (t ∘ s) (deriv t (s z) * deriv s z) z :=
        ((htd.differentiableAt (R.isOpen.mem_nhds hsz)).hasDerivAt).comp z
          (hs.differentiableAt (hS.mem_nhds hz)).hasDerivAt
      have hid : HasDerivAt (t ∘ s) 1 z :=
        (hasDerivAt_id z).congr_of_eventuallyEq
          (by filter_upwards [hS.mem_nhds hz] with y hy using hts y hy)
      exact hc.unique hid
    have h3 : ‖deriv t (s z)‖^2 * ‖deriv s z‖^2 = 1 := by
      rw [← mul_pow, ← norm_mul, h2, norm_one, one_pow]
    rw [hχv]
    change confPushTest (bij_imgWin htd hti) φR z * ‖deriv t (s z)‖^2 = φ (s z) at h1
    rw [← h1]
    linear_combination -(confPushTest (bij_imgWin htd hti) φR z) * h3
  have hχsupp : tsupport χ ⊆ stripArea := hQ ▸ χ.tsupport_subset
  have hint : ∀ F : ℂ → ℝ, ∫ y, F (s y) * χ y = ∫ x, F x * φ x := by
    intro F
    have h1 := integral_mul_confPushTest (bij_imgWin htd hti) φR (fun y => F (s y))
    have h2 : (fun y => F (s y) * χ y) =
        fun y => F (s y) * confPushTest (bij_imgWin htd hti) φR y := by
      funext y; rw [hχv]
    rw [h2, h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show F (s (t x)) * φ x = F x * φ x
    by_cases hx : x ∈ s '' stripArea
    · rw [(hst x hx).1]
    · rw [image_eq_zero_of_notMem_tsupport fun c => hx (hφ c), mul_zero, mul_zero]
  -- the first field
  obtain ⟨ψ1, hψ1s, hψ1v, hψ1e⟩ := P1 χ
  have hψ1 : ψ1 = testIncl O ⊤ φ := by
    ext y
    rw [coe_testIncl le_top]
    by_cases hy : y ∈ s '' stripArea
    · obtain ⟨z, hz, rfl⟩ := hy
      have h1 := hψ1v z (hQ.symm ▸ hz)
      rw [hχs z hz, mul_comm] at h1
      exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hd0s z hz))) h1
    · rw [image_eq_zero_of_notMem_tsupport fun c => hy (hφ c),
        image_eq_zero_of_notMem_tsupport fun c => hy (hQ ▸ hψ1s c)]
  -- the second field
  set ψ : Test ⊤ := testIncl (imgWin O g hgd hgi) ⊤ (confPushTest (bij_imgWin hgd hgi) φ) with hψ
  have hψv : ∀ y, ψ y = confPushTest (bij_imgWin hgd hgi) φ y := fun y => by
    rw [hψ, coe_testIncl le_top]
  have hψg : ∀ w ∈ points O, ψ (g w) * ‖deriv g w‖^2 = φ w := fun w hw => by
    rw [hψv]; exact confPush_apply_image hgd hgi hg0 φ hw
  have hψne : ∀ y, ψ y ≠ 0 → ∃ w ∈ points O, g w = y ∧ φ w ≠ 0 := by
    intro y hy
    have hyW : y ∈ g '' points O := by
      by_contra c
      refine hy ?_
      rw [hψv]
      exact image_eq_zero_of_notMem_tsupport fun c' =>
        c ((confPushTest (bij_imgWin hgd hgi) φ).tsupport_subset c')
    obtain ⟨w, hw, rfl⟩ := hyW
    refine ⟨w, hw, rfl, fun c => hy ?_⟩
    have := hψg w hw
    rw [c] at this
    exact (mul_eq_zero.1 this).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (hg0 w hw)))
  have hopen : IsOpen (stripArea ∩ s ⁻¹' points O) :=
    hs.continuousOn.isOpen_inter_preimage hS O.isOpen
  have hderiv : ∀ z ∈ stripArea, s z ∈ points O → deriv s' z = deriv g (s z) * deriv s z := by
    intro z hz hzO
    have hc : HasDerivAt (g ∘ s) (deriv g (s z) * deriv s z) z :=
      ((hgd.differentiableAt (O.isOpen.mem_nhds hzO)).hasDerivAt).comp z
        (hs.differentiableAt (hS.mem_nhds hz)).hasDerivAt
    refine (hc.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hopen.mem_nhds ⟨hz, hzO⟩] with y hy
    exact (agree y hy.1 hy.2).symm
  obtain ⟨ψ2, hψ2s, hψ2v, hψ2e⟩ := P2 χ
  have hψ2 : ψ2 = ψ := by
    ext y
    by_cases hy : y ∈ s' '' stripArea
    · obtain ⟨z, hz, rfl⟩ := hy
      have h1 := hψ2v z (hQ.symm ▸ hz)
      have hn' : ‖deriv s' z‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hd0s' z hz))
      by_cases hzO : s z ∈ points O
      · have h2 := hψg (s z) hzO
        rw [agree z hz hzO] at h2
        rw [hderiv z hz hzO] at h1
        rw [hχs z hz, norm_mul, mul_pow] at h1
        have hn : ‖deriv s z‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hd0s z hz))
        have hm : ‖deriv g (s z)‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hg0 _ hzO))
        refine mul_right_cancel₀ (mul_ne_zero hm hn) ?_
        linear_combination h1 - ‖deriv s z‖^2 * h2
      · have h0 : φ (s z) = 0 := image_eq_zero_of_notMem_tsupport fun c => hzO (φ.tsupport_subset c)
        rw [hχs z hz, h0, mul_zero] at h1
        rw [(mul_eq_zero.1 h1).resolve_right hn']
        by_contra c
        obtain ⟨w, hw, e, hφw⟩ := hψne (s' z) (Ne.symm c)
        obtain ⟨z₁, hz₁, rfl⟩ := hφ (subset_tsupport _ hφw)
        rw [agree z₁ hz₁ hw] at e
        exact hzO (hsi' hz₁ hz e ▸ hw)
    · rw [image_eq_zero_of_notMem_tsupport fun c => hy (hQ ▸ hψ2s c)]
      by_contra c
      obtain ⟨w, hw, e, hφw⟩ := hψne y (Ne.symm c)
      obtain ⟨z₁, hz₁, rfl⟩ := hφ (subset_tsupport _ hφw)
      rw [agree z₁ hz₁ hw] at e
      exact hy ⟨z₁, hz₁, e⟩
  rw [hψ2] at hψ2e
  rw [hψ1] at hψ1e
  -- the constants
  have hreg : (k + regular quantumStrip (fun _ => c)) χ = k χ + ∫ z, c * χ z := by
    have h1 : (k + regular quantumStrip (fun _ => c)) χ =
        k χ + regular quantumStrip (fun _ => c) χ := rfl
    rw [h1, IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrableOn_const c)]
  have hχc : Continuous χ := χ.continuous
  have hcs : HasCompactSupport χ := χ.hasCompactSupport
  have hφc : Continuous φ := φ.continuous
  have i1 : Integrable (fun z => quantumQ γ*Real.log ‖deriv s z‖ * χ z) :=
    int_mul hS ((cont_log_deriv hS hs hsi).const_smul (quantumQ γ)) hχc hcs hχsupp
  have i2 : Integrable (fun z => quantumQ γ*Real.log ‖deriv g (s z)‖ * χ z) := by
    refine int_mul hopen (((cont_log_deriv O.isOpen hgd hgi).comp
      (hs.continuousOn.mono inter_subset_left) fun z hz => hz.2).const_smul (quantumQ γ))
      hχc hcs fun z hz => ⟨hχsupp hz, ?_⟩
    have hsub : Function.support χ ⊆ t '' tsupport φ := by
      intro y hy
      have hyS : y ∈ stripArea := hχsupp (subset_tsupport _ hy)
      refine ⟨s y, subset_tsupport _ fun c => hy ?_, hts y hyS⟩
      rw [hχs y hyS, c, mul_zero]
    have hK : IsCompact (t '' tsupport φ) :=
      φ.hasCompactSupport.isCompact.image_of_continuousOn (htd.continuousOn.mono hOR)
    obtain ⟨x, hx, rfl⟩ := closure_minimal hsub hK.isClosed hz
    change s (t x) ∈ points O
    rw [(hst x (hφ hx)).1]
    exact φ.tsupport_subset hx
  have split : ∫ z, quantumQ γ*Real.log ‖deriv s' z‖ * χ z =
      (∫ z, quantumQ γ*Real.log ‖deriv s z‖ * χ z) +
        ∫ z, quantumQ γ*Real.log ‖deriv g (s z)‖ * χ z := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show quantumQ γ*Real.log ‖deriv s' z‖ * χ z = quantumQ γ*Real.log ‖deriv s z‖ * χ z +
      quantumQ γ*Real.log ‖deriv g (s z)‖ * χ z
    by_cases h0 : χ z = 0
    · rw [h0]; ring
    have hz : z ∈ stripArea := hχsupp (subset_tsupport _ h0)
    have hzO : s z ∈ points O := by
      refine φ.tsupport_subset (subset_tsupport _ fun c => h0 ?_)
      rw [hχs z hz, c, mul_zero]
    rw [hderiv z hz hzO, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hg0 _ hzO))
      (norm_ne_zero_iff.2 (hd0s z hz))]
    ring
  have c1 : ∫ z, c * χ z = ∫ z, c * φ z := hint (fun _ => c)
  have c2 : ∫ z, quantumQ γ*Real.log ‖deriv g (s z)‖ * χ z =
      ∫ z, quantumQ γ*Real.log ‖deriv g z‖ * φ z :=
    hint (fun w => quantumQ γ*Real.log ‖deriv g w‖)
  have i3 : Integrable (fun z => quantumQ γ*Real.log ‖deriv g z‖ * φ z) :=
    int_mul O.isOpen ((cont_log_deriv O.isOpen hgd hgi).const_smul (quantumQ γ)) hφc
      φ.hasCompactSupport φ.tsupport_subset
  have i4 : Integrable (fun z => c * φ z) :=
    (hφc.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
  have c3 : ∫ z, (quantumQ γ*Real.log ‖deriv g z‖ - c) * φ z =
      (∫ z, quantumQ γ*Real.log ‖deriv g z‖ * φ z) - ∫ z, c * φ z := by
    rw [← integral_sub i3 i4]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [c3, ← c2, ← c1]
  linear_combination hψ2e - hψ1e - hreg + split

/-- **The field clause.** -/
theorem field_agrees {γ lam : ℝ} {f : SphereMap} {V V' : Region} (hf : IsUniformization f V V')
    (hpole : f pole = pole) (hpV : pole ∈ V) (h0 : pt 0 ∉ V') {E : Set ℂ} (null : SeamFieldNull E)
    {h h' : PlaneField}
    (sob : NegSobolev (1/8) (restrictField (win {z : ℂ | z ≠ 0}) h))
    (sob' : NegSobolev (1/8) (restrictField (win {z : ℂ | z ≠ 0}) h'))
    {ι : Type*} (s s' : ι → ℂ → ℂ) (k : ι → Fld quantumStrip)
    (hs : ∀ i, DifferentiableOn ℂ (s i) stripArea ∧ InjOn (s i) stripArea)
    (hs' : ∀ i, DifferentiableOn ℂ (s' i) stripArea ∧ InjOn (s' i) stripArea)
    (P1 : ∀ i, PullAdd (s i) (fun z => quantumQ γ*Real.log ‖deriv (s i) z‖) h (k i))
    (P2 : ∀ i, PullAdd (s' i) (fun z => quantumQ γ*Real.log ‖deriv (s' i) z‖) h'
      (k i + regular quantumStrip (fun _ => 2/γ*Real.log lam)))
    (agree : ∀ i, ∀ z ∈ stripArea, pt (s i z) ∈ V → localCoord f (s i z) = s' i z)
    (dis : ∀ i j, s i '' stripArea = s j '' stripArea ∨ Disjoint (s i '' stripArea) (s j '' stripArea))
    (cover : ∀ w, pt w ∈ V → w ∉ E → ∃ i, w ∈ s i '' stripArea) :
    FieldAgrees γ lam f V h h' := by
  set c : ℝ := 2/γ*Real.log lam with hc
  set g : ℂ → ℂ := localCoord f with hg
  have hVo : IsOpen V := hf.1.1
  have hZ : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  have hset : IsOpen {z : ℂ | pt z ∈ V ∧ z ≠ 0} :=
    (hVo.preimage OnePoint.continuous_coe).inter hZ
  set O : Window := win {z : ℂ | pt z ∈ V ∧ z ≠ 0} with hOdef
  have hOp : points O = {z : ℂ | pt z ∈ V ∧ z ≠ 0} := hset.interior_eq
  set Z : Window := win {z : ℂ | z ≠ 0} with hZdef
  have hZp : points Z = {z : ℂ | z ≠ 0} := hZ.interior_eq
  have hOZ : O ≤ Z := fun z hz => by
    have hz' : z ∈ points O := hz
    rw [hOp] at hz'
    show z ∈ points Z
    rw [hZp]
    exact hz'.2
  have hfin : ∀ z, pt z ∈ V → f (pt z) ≠ pole := fun z hz c' => by
    have := hf.2.2.1.injOn hz hpV (c'.trans hpole.symm)
    exact OnePoint.coe_ne_infty _ this
  have hfg : ∀ z, pt z ∈ V → f (pt z) = pt (g z) := fun z hz => by
    have h1 := hfin z hz
    show f (pt z) = pt (value (f (pt z)))
    revert h1
    induction f (pt z) using OnePoint.rec with
    | infty => exact fun h1 => absurd rfl h1
    | coe w => exact fun _ => rfl
  have hgd : DifferentiableOn ℂ g (points O) := by
    rw [hOp]
    exact fun z hz => (hf.2.2.2.2 z hz.1 (hfin z hz.1)).differentiableWithinAt
  have hgi : InjOn g (points O) := by
    rw [hOp]
    intro a ha b hb e
    have : f (pt a) = f (pt b) := by rw [hfg a ha.1, hfg b hb.1, e]
    exact OnePoint.coe_injective (hf.2.2.1.injOn ha.1 hb.1 this)
  have hg0 : ∀ z ∈ points O, deriv g z ≠ 0 := fun z hz =>
    N79_1Ring.deriv_ne_zero_of_injOn O.isOpen hgd hgi hz
  set W : Window := imgWin O g hgd hgi with hW
  have hWp : points W = g '' points O := rfl
  have hWZ : W ≤ Z := by
    intro y hy
    have hy' : y ∈ g '' points O := hy
    obtain ⟨z, hz, rfl⟩ := hy'
    rw [hOp] at hz
    show g z ∈ points Z
    rw [hZp]
    intro c'
    refine h0 ?_
    rw [← c', ← hfg z hz.1]
    exact hf.2.2.1.mapsTo hz.1
  set hb := bij_imgWin hgd hgi with hhb
  set G : ℂ → ℝ := fun z => quantumQ γ*Real.log ‖deriv g z‖ - c with hG
  have hGc : ContinuousOn G (points O) :=
    ((cont_log_deriv O.isOpen hgd hgi).const_smul (quantumQ γ)).sub continuousOn_const
  have hGl : LocallyIntegrableOn G (points O) :=
    hGc.locallyIntegrableOn O.isOpen.measurableSet
  set a : Fld O := restrictField O h with ha
  set b : Fld O := distPullback hb (restrictDist W h') + regular O G with hbb
  have av : ∀ φ : Test O, a φ = h (testIncl O ⊤ φ) := fun φ => by
    rw [ha, IGBlueprint.Lib.N25_2.restrictField_eq le_top, restrictDist_apply]
  have bv : ∀ φ : Test O, b φ = h' (testIncl W ⊤ (confPushTest hb φ)) + ∫ z, G z * φ z := by
    intro φ
    have h1 : b φ = distPullback hb (restrictDist W h') φ + regular O G φ := rfl
    rw [h1, distPullback_apply, restrictDist_apply, IGBlueprint.Lib.N25_2.regular_apply hGl]
  -- the difference lies in the negative Sobolev space
  have hsob : NegSobolev (1/8) (a - b) := by
    intro K hK hKc
    have hKZ : K ⊆ points Z := hK.trans hOZ
    obtain ⟨C1, hC1, b1⟩ := sob K hKZ hKc
    have hgK : IsCompact (g '' K) := hKc.image_of_continuousOn (hgd.continuousOn.mono hK)
    have hgKW : g '' K ⊆ points W := image_mono hK
    obtain ⟨C2, hC2, b2⟩ := sob' (g '' K) (hgKW.trans hWZ) hgK
    set r : ℂ → ℂ := invFunOn g (points O) with hr
    have hrg : ∀ z ∈ points O, r (g z) = z := fun _ hz => hgi.leftInvOn_invFunOn hz
    have hrd : DifferentiableOn ℂ r (points W) :=
      SmallGammaGeodesics.CC.differentiableOn_leftInv O.isOpen hgd hgi hrg
    have hri : InjOn r (points W) := by
      intro p hp q hq e
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨y, hy, rfl⟩ := hq
      rw [hrg x hx, hrg y hy] at e
      rw [e]
    obtain ⟨C3, hC3, b3⟩ := SobolevPush.sobolevSq_push (s := 1/8) (by norm_num) (by norm_num)
      W.isOpen hrd hri (fun z hz => N79_1Ring.deriv_ne_zero_of_injOn W.isOpen hrd hri hz) hgK hgKW
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hGc.mono hK)
    set u : ℂ → ℝ := K.indicator G with hu
    have hum : Measurable u := by
      refine Measurable.indicator ?_ hKc.measurableSet
      exact ((measurable_deriv g).norm.log.const_mul _).sub_const _
    have hub : ∀ z, |u z| ≤ max M 0 := by
      intro z
      by_cases hz : z ∈ K
      · rw [hu, indicator_of_mem hz]
        exact (Real.norm_eq_abs _ ▸ hM z hz).trans (le_max_left _ _)
      · rw [hu, indicator_of_notMem hz, abs_zero]
        exact le_max_right _ _
    obtain ⟨C4, hC4, b4⟩ := N9_5Fin.neg_bdd (U := O) hum hub (s := 1/8) (by norm_num) K hK hKc
    refine ⟨3 * (C1 + C2 * C3 + C4) + 1, by positivity, fun φ hφ => ?_⟩
    have S0 : 0 ≤ sobolevSq (1/8) φ := integral_nonneg fun ξ => by positivity
    have x1 : (a φ)^2 ≤ C1 * sobolevSq (1/8) φ := by
      have h1 := b1 (testIncl O Z φ) (by rwa [coe_testIncl hOZ])
      rw [coe_testIncl hOZ, IGBlueprint.Lib.N25_2.restrictField_eq le_top, restrictDist_apply] at h1
      have e : testIncl Z ⊤ (testIncl O Z φ) = testIncl O ⊤ φ := by
        ext y
        rw [coe_testIncl le_top, coe_testIncl hOZ, coe_testIncl le_top]
      rw [e] at h1
      rwa [av]
    set ψ : Test W := confPushTest hb φ with hψ
    have hψK : tsupport ψ ⊆ g '' K := by
      refine closure_minimal (fun y hy => ?_) hgK.isClosed
      have hyW : y ∈ points W := ψ.tsupport_subset (subset_tsupport _ hy)
      obtain ⟨z, hz, rfl⟩ := hyW
      refine ⟨z, hφ (subset_tsupport _ fun c' => hy ?_), rfl⟩
      have h1 := confPush_apply_image hgd hgi hg0 φ hz
      rw [c'] at h1
      exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 (hg0 z hz)))
    have x2 : (h' (testIncl W ⊤ ψ))^2 ≤ C2 * (C3 * sobolevSq (1/8) φ) := by
      have h1 := b2 (testIncl W Z ψ) (by rwa [coe_testIncl hWZ])
      rw [coe_testIncl hWZ, IGBlueprint.Lib.N25_2.restrictField_eq le_top, restrictDist_apply] at h1
      have e : testIncl Z ⊤ (testIncl W Z ψ) = testIncl W ⊤ ψ := by
        ext y
        rw [coe_testIncl le_top, coe_testIncl hWZ, coe_testIncl le_top]
      rw [e] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC2.le)
      refine b3 φ ψ φ.contDiff φ.hasCompactSupport ψ.contDiff hψK
        fun y hy => ?_
      change ((W : Set ℂ)).indicator (fun y => ‖deriv r y‖ ^ 2 * φ (r y)) y = _
      exact indicator_of_mem hy _
    have x3 : (∫ z, G z * φ z)^2 ≤ C4 * sobolevSq (1/8) φ := by
      have h1 := b4 φ hφ
      rw [IGBlueprint.Lib.N25_2.regular_apply] at h1
      · have e : ∫ z, u z * φ z = ∫ z, G z * φ z := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          show u z * φ z = G z * φ z
          by_cases hz : z ∈ K
          · rw [hu, indicator_of_mem hz]
          · rw [image_eq_zero_of_notMem_tsupport fun c' => hz (hφ c'), mul_zero, mul_zero]
        rwa [e] at h1
      · exact ((locallyIntegrable_const (max M 0)).mono hum.aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_max_right M 0)]
            exact hub z)).locallyIntegrableOn _
    have e : (a - b) φ = a φ - (h' (testIncl W ⊤ ψ) + ∫ z, G z * φ z) := by
      have h1 : (a - b) φ = a φ - b φ := rfl
      rw [h1, bv]
    rw [e]
    set X := a φ
    set Y := h' (testIncl W ⊤ ψ)
    set T := ∫ z, G z * φ z
    have h3 : (X - (Y + T))^2 ≤ 3 * (X^2 + Y^2 + T^2) := by
      nlinarith [sq_nonneg (X + Y), sq_nonneg (X + T), sq_nonneg (Y - T)]
    nlinarith [mul_nonneg hC2.le (mul_nonneg hC3 S0)]
  -- it vanishes off the seam
  have hzero : a - b = 0 := by
    refine null O (a - b) hsob fun φ hφ => ?_
    refine zero_of_disjoint_cover (a - b) (range fun i => s i '' stripArea ∩ points O)
      ?_ ?_ ?_ φ ?_
    · rintro _ ⟨i, rfl⟩
      have hS : IsOpen stripArea :=
        (isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)
      have hQ : points quantumStrip = stripArea := hS.interior_eq
      have hsQ : DifferentiableOn ℂ (s i) (points quantumStrip) := hQ.symm ▸ (hs i).1
      have hsiQ : InjOn (s i) (points quantumStrip) := hQ.symm ▸ (hs i).2
      have h1 : IsOpen (s i '' stripArea) := hQ ▸ (imgWin quantumStrip (s i) hsQ hsiQ).isOpen
      exact h1.inter O.isOpen
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      rcases dis i j with e | d
      · exact absurd (by simp only [e]) hne
      · exact d.mono inter_subset_left inter_subset_left
    · rintro _ ⟨i, rfl⟩ χ hχ
      have key := sheet_eq (γ := γ) (c := c) (O := O) hgd hgi hg0 (hs i).1 (hs i).2 (hs' i).1
        (hs' i).2 (fun z hz hzO => by
          rw [hOp] at hzO
          exact agree i z hz hzO.1) (P1 i) (P2 i) χ (hχ.trans inter_subset_left)
      have h1 : (a - b) χ = a χ - b χ := rfl
      rw [h1, av, bv, sub_eq_zero]
      exact key
    · intro w hw
      have hwO : w ∈ points O := φ.tsupport_subset hw
      have hwV := hwO
      rw [hOp] at hwV
      obtain ⟨i, hi⟩ := cover w hwV.1 (fun c' => hφ.le_bot ⟨hw, c'⟩)
      exact mem_sUnion.2 ⟨_, ⟨i, rfl⟩, hi, hwO⟩
  -- conclusion
  intro φ
  refine ⟨testIncl W ⊤ (confPushTest hb φ), ?_, fun z hz => ?_, ?_⟩
  · have h1 : ∀ y, testIncl W ⊤ (confPushTest hb φ) y = confPushTest hb φ y := fun y => by
      rw [coe_testIncl le_top]
    have h2 : ⇑(testIncl W ⊤ (confPushTest hb φ)) = ⇑(confPushTest hb φ) := funext h1
    rw [h2]
    exact (confPushTest hb φ).tsupport_subset
  · rw [coe_testIncl le_top]
    exact confPush_apply_image hgd hgi hg0 φ hz
  · have h1 : (a - b) φ = a φ - b φ := rfl
    have h2 : (a - b) φ = 0 := by rw [hzero]; rfl
    rw [h1, sub_eq_zero, bv] at h2
    exact h2

end IGBlueprint.Lib.N76_5Tail
