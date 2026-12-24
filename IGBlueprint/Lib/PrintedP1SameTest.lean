import IGBlueprint.Lib.N27_5BankResidual
import IGBlueprint.Lib.N27_1_CutHelpers
import IGBlueprint.Lib.N27_5GroundedBank
import IGBlueprint.Lib.N27_1CapRepresent
import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N26_6Base
import IGBlueprint.Lib.N25_5BankTests
import IGBlueprint.Lib.N79_1RingUnique

/-!
# The thin tests on a flat side and the field seen at a stop

Tests of total mass one which approach the flat side of a half disc. The field minus its recorded
mean has no trace on them, the recorded mean pairs with them as a harmonic function which agrees
with the mean of the path on the flat side, and a function with a limit along the flat side pairs
with them to that limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex

namespace IGBlueprint.PrintedIV.Same

open IGBlueprint IGBlueprint.Lib
open scoped Classical N25Bank

/-- The fixed thin tests. -/
abbrev thin (n : ℕ) : Test (hCap 1) := bankTest (hCap 1) IGBlueprint.Lib.N26_6.bb n

theorem bump_facts : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    tsupport IGBlueprint.Lib.N26_6.bb ⊆ Ioo (-ρ) ρ ∧
    tsupport IGBlueprint.Lib.N26_6.bb ⊆ Ioo (1 / 2) 1 ∧
    smoothReal IGBlueprint.Lib.N26_6.bb ∧ HasCompactSupport IGBlueprint.Lib.N26_6.bb := by
  obtain ⟨h1, h2, h3, -, -⟩ := IGBlueprint.Lib.N26_6.bumpIn_spec
  have h3' : tsupport IGBlueprint.Lib.N26_6.bb ⊆ Ioo (1 / 2) 1 := h3
  have h2' : HasCompactSupport IGBlueprint.Lib.N26_6.bb := h2
  refine (?_ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ tsupport IGBlueprint.Lib.N26_6.bb ⊆ Ioo (-ρ) ρ).imp
    fun ρ h => ⟨h.1, h.2.1, h.2.2, h3', h1, h2'⟩
  rcases (tsupport IGBlueprint.Lib.N26_6.bb).eq_empty_or_nonempty with he | hne
  · exact ⟨0, le_rfl, one_pos, he ▸ empty_subset _⟩
  obtain ⟨a, ha, hmax⟩ := h2'.isCompact.exists_isMaxOn hne continuousOn_id
  have ha1 := (h3' ha).2
  have ha0 := (h3' ha).1
  refine ⟨(a + 1) / 2, by linarith, by linarith, fun x hx => ?_⟩
  have h4 : x ≤ a := hmax hx
  have h5 := (h3' hx).1
  exact ⟨by linarith, by linarith⟩

/-- **The thin tests pair with a function with a limit on the flat side to that limit.** -/
theorem tendsto_integral_thin {h : ℂ → ℝ} (hh : ContinuousOn h (halfDisk 1)) {κ : ℝ}
    (hlim : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, Tendsto h (𝓝[halfDisk 1] (x : ℂ)) (𝓝 κ)) :
    Tendsto (fun n => ∫ z, h z * thin n z) atTop (𝓝 κ) := by
  obtain ⟨ρ, hρ0, hρ1, hsρ, hs, hsm, hcs⟩ := bump_facts
  obtain ⟨-, -, -, hbb0, hbb1⟩ := IGBlueprint.Lib.N26_6.bumpIn_spec
  set β := IGBlueprint.Lib.N26_6.bb with hβ
  have hpow : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hsmall : ∀ᶠ n : ℕ in atTop, ρ + ((2 : ℝ) ^ n)⁻¹ < 1 := by
    have := hpow.const_add ρ
    rw [add_zero] at this
    exact this.eventually_lt_const hρ1
  have heq : ∀ᶠ n : ℕ in atTop, (thin n : ℂ → ℝ) =
      IGBlueprint.Lib.N26_6.gb β β (2 ^ n) := by
    filter_upwards [hsmall] with n hn
    exact IGBlueprint.Lib.N25_5BankTests.bankTest_exact hρ0 hsm hsρ hn
  have hone : ∀ n : ℕ, ∫ z, IGBlueprint.Lib.N26_6.gb β β (2 ^ n) z = 1 := by
    intro n
    have hd : (0 : ℝ) < 2 ^ n := by positivity
    have h1 : ∫ z, IGBlueprint.Lib.N26_6.gb β β (2 ^ n) z =
        ∫ p : ℝ × ℝ, β p.1 * (2 ^ n * β (2 ^ n * p.2)) := by
      have := Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding
        (IGBlueprint.Lib.N26_6.gb β β (2 ^ n))
      rw [← this]
      congr 1
      funext p
      show β p.1 * 2 ^ n * β (2 ^ n * p.2) = _
      ring
    have h2 : ∫ y : ℝ, (2 : ℝ) ^ n * β (2 ^ n * y) = 1 := by
      rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hd),
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
      exact hbb1
    rw [h1]
    change ∫ p : ℝ × ℝ, β p.1 * (2 ^ n * β (2 ^ n * p.2))
      ∂(Measure.prod volume volume) = 1
    rw [integral_prod_mul (f := β) (g := fun y => (2 : ℝ) ^ n * β (2 ^ n * y)), h2, mul_one]
    exact hbb1
  have h0 : ∀ n z, 0 ≤ IGBlueprint.Lib.N26_6.gb β β (2 ^ n) z := fun n z =>
    mul_nonneg (mul_nonneg (hbb0 _) (by positivity)) (hbb0 _)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  -- a uniform neighbourhood of the flat side over the support of the bump
  set S : Set ℂ := ofReal '' tsupport β with hS
  have hSc : IsCompact S := hcs.isCompact.image continuous_ofReal
  have hnb : ∀ x ∈ S, ∃ O : Set ℂ, IsOpen O ∧ x ∈ O ∧
      ∀ w ∈ O ∩ halfDisk 1, dist (h w) κ < ε / 2 := by
    rintro _ ⟨x, hx, rfl⟩
    have := Metric.tendsto_nhds.1 (hlim x (hs hx)) (ε / 2) (half_pos hε)
    obtain ⟨O, hO, hxO, hsub⟩ := mem_nhdsWithin.1 this
    exact ⟨O, hO, hxO, fun w hw => hsub hw⟩
  choose! O hOo hxO hO using hnb
  have hSO : S ⊆ ⋃ x ∈ S, O x := fun x hx => mem_iUnion₂.2 ⟨x, hx, hxO x hx⟩
  obtain ⟨δ, hδ, hδsub⟩ := hSc.exists_thickening_subset_open
    (isOpen_biUnion fun x hx => hOo x hx) hSO
  have hsm2 : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ n)⁻¹ < δ := hpow.eventually_lt_const hδ
  filter_upwards [heq, hsmall, hsm2] with n hn1 hn2 hn3
  have hd : (0 : ℝ) < 2 ^ n := by positivity
  rw [hn1]
  set φ := IGBlueprint.Lib.N26_6.gb β β (2 ^ n) with hφ
  have hsupp : ∀ z ∈ tsupport φ, z ∈ halfDisk 1 ∧ dist (h z) κ ≤ ε / 2 := by
    intro z hz
    have h1 := IGBlueprint.Lib.N25_5BankTests.transverse_support hd hsρ hz
    have hre : z.re ∈ tsupport β := h1.1
    have him : z.im ∈ Icc (1 / (2 * 2 ^ n)) ((2 : ℝ) ^ n)⁻¹ := h1.2
    have him0 : 0 < z.im := lt_of_lt_of_le (by positivity) him.1
    have hzd : z ∈ halfDisk 1 := by
      refine ⟨him0, mem_ball_zero_iff.2 ?_⟩
      have h3 := Complex.norm_le_abs_re_add_abs_im z
      have h4 : |z.re| < ρ := abs_lt.2 (hsρ hre)
      rw [abs_of_pos him0] at h3
      linarith [him.2]
    have hzt : z ∈ thickening δ S := by
      refine mem_thickening_iff.2 ⟨(z.re : ℂ), mem_image_of_mem _ hre, ?_⟩
      have : z - (z.re : ℂ) = (z.im : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos him0]
      linarith [him.2]
    obtain ⟨x, hx, hzO⟩ := mem_iUnion₂.1 (hδsub hzt)
    exact ⟨hzd, (hO x hx z ⟨hzO, hzd⟩).le⟩
  have hφc : Continuous φ := (IGBlueprint.Lib.N25_5BankTests.transverse_smooth hsm _).continuous
  have hφk : HasCompactSupport φ :=
    IGBlueprint.Lib.N25_5BankTests.transverse_compact hρ0 hd hsρ
  have hint : Integrable φ := hφc.integrable_of_hasCompactSupport hφk
  have hint2 : Integrable (fun z => h z * φ z) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport φ)
      (ContinuousOn.integrableOn_compact hφk.isCompact
        ((hh.mono fun z hz => (hsupp z hz).1).mul hφc.continuousOn)) ?_
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have h5 : (∫ z, h z * φ z) - κ = ∫ z, (h z - κ) * φ z := by
    have h6 : ∫ z, κ * φ z = κ := by rw [integral_const_mul, hone n, mul_one]
    conv_lhs => rw [← h6]
    rw [← integral_sub hint2 (hint.const_mul κ)]
    congr 1
    funext z
    ring
  have h7 : ‖∫ z, (h z - κ) * φ z‖ ≤ ∫ z, ε / 2 * φ z := by
    refine norm_integral_le_of_norm_le (hint.const_mul _) (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · rw [norm_mul, Real.norm_of_nonneg (h0 n z)]
      exact mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact (hsupp z hz).2) (h0 n z)
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero, norm_zero]
  rw [integral_const_mul, hone n, mul_one] at h7
  rw [dist_eq_norm, h5]
  exact lt_of_le_of_lt h7 (half_lt_self hε)

/-- **The field minus its recorded mean has no trace on the thin tests.** -/
theorem residual_thin {U : Window} {J : Measure (ExitPair U)} [IsProbabilityMeasure J]
    {G : MeasurableSpace (ExitPair U)} (hG : G ≤ Prod.instMeasurableSpace)
    (hsnd : AEMeasurable (Prod.snd : ExitPair U → Fld U) J)
    {M : ExitPair U → Fld U} {K : ExitPair U → Set ℂ}
    (hGG : letI : MeasurableSpace (ExitPair U) := Prod.instMeasurableSpace
      GreenGiven J G Prod.snd M (fun x => points U \ K x))
    (hK : ∀ᵐ x ∂J, IsClosed (K x)) {f : ExitPair U → ℂ → ℂ} (hf : Measurable[G] f)
    {E : Set (ExitPair U)} (hE : MeasurableSet[G] E)
    (hb : ∀ᵐ x ∂J, x ∈ E → BankChartHyp[points U \ K x, (1 : ℝ), f x]) :
    ∀ᵐ x ∂J, x ∈ E → Tendsto
      (fun n => pullAdd (hCap 1) (f x) 0 (x.2 - M x) (thin n)) atTop (𝓝 0) := by
  obtain ⟨ρ, -, -, -, hs, hsm, hcs⟩ := bump_facts
  let A : ExitPair U → Window := fun x => win (points U \ K x)
  have hA : ∀ᵐ x ∂J, points (A x) = points U \ K x := by
    filter_upwards [hK] with x hx
    exact (U.isOpen.sdiff hx).interior_eq
  have hres := IGBlueprint.Lib.N27_1.Q025.Items.greenGiven_residual
    (mΩ := Prod.instMeasurableSpace) G (P := J) hG hsnd hGG
  have hres' : letI : MeasurableSpace (ExitPair U) := Prod.instMeasurableSpace
      GreenGiven J G (fun x => x.2 - M x) (fun _ => 0) (points ∘ A) :=
    ⟨hres.1, hres.2.1, fun φ => (hres.2.2 φ).trans (by
      filter_upwards [hA] with x hx
      simp only [Function.comp_apply, hx])⟩
  have hAU : ∀ x, A x ≤ U := fun x => by
    refine (show interior (points U \ K x) ⊆ points U from ?_)
    exact interior_subset.trans sdiff_subset
  have h := IGBlueprint.Lib.N27_5.ae_bankTest_pull (mΩ := Prod.instMeasurableSpace) (P := J) hG hres' hAU hf hE
    (by
      filter_upwards [hb, hA] with x hx hxA hxE
      rw [hxA]
      exact hx hxE)
    hsm hcs (hs.trans (Ioo_subset_Ioo (by norm_num) le_rfl))
  exact h

/-- **The recorded mean on the thin tests.** -/
theorem grounded_thin {p : Seed} {U : Window} {m : ℂ → ℝ} (hU : properData U m) {e : PlaneRay}
    {τ : ℝ} {M : Fld U} (hM : e.grounded p m τ M) (hK : IsCompact (e.trace τ))
    (hKU : e.trace τ ⊆ points U) {f : ℂ → ℂ}
    (hf : BankChartHyp[points U \ e.trace τ, (1 : ℝ), f]) {C : Set ℂ} (hC : IsCompact C)
    (hCU : C ⊆ points U) (hfC : MapsTo f (halfDisk 1) C) :
    ∃ g : ℂ → ℝ, ContinuousOn (g ∘ f) (halfDisk 1) ∧
      ContinuousOn (fun w => e.mean p τ (f w)) (halfDisk 1) ∧
      (∀ n, pullAdd (hCap 1) f (fun _ => 0) M (thin n) = ∫ z, g (f z) * thin n z) ∧
      ∀ x0 ∈ Ioo (-1 : ℝ) 1,
        Tendsto (fun w => g (f w) - e.mean p τ (f w)) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0) := by
  have hAo : IsOpen (points U \ e.trace τ) := U.isOpen.sdiff hK.isClosed
  let A : Window := ⟨points U \ e.trace τ, hAo⟩
  have hAU : A ≤ U := fun z hz => hz.1
  have hhd : IsOpen (halfDisk 1) := IGBlueprint.Lib.N26_2.isOpen_halfDisk 1
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N26_1Fin.exists_plateau (hK.union hC) (union_subset hKU hCU)
  obtain ⟨h1, h2, h3, W, hW, hKW, hEq⟩ := hψ
  have hψK : plateau (e.trace τ) U ψ 1 :=
    ⟨h1, h2, h3, W, hW, subset_union_left.trans hKW, hEq⟩
  have hOne : ∀ z ∈ f '' halfDisk 1, ψ z = 1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact hEq (hKW (Or.inr (hfC hw)))
  obtain ⟨g, hg, hRep, hodd⟩ := IGBlueprint.Lib.N27_5GroundedBank.grounded_bank_oddAcross
    (e := e) (U := U) (A := A) p τ hU.1.1 hU.1.2 hAU rfl hU.2.2.2.2 hK hKU hψK hM
    (r := 1) (f := f) hf hOne
  have hmaps : MapsTo f (halfDisk 1) (points A) := hf.2.2.2.1
  have hfc : ContinuousOn f (halfDisk 1) := hf.2.1.continuousOn
  have hgf : ContinuousOn (g ∘ f) (halfDisk 1) := by
    have : ContinuousOn g (points A) := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
    exact this.comp hfc hmaps
  have hmean : ContinuousOn (fun w => e.mean p τ (f w)) (halfDisk 1) := by
    have h0 : ContinuousOn (e.mean p τ) (points A) := fun z hz =>
      (hM.1.1 z (show z ∈ e.outside τ from hz.2)).1.continuousAt.continuousWithinAt
    exact h0.comp hfc hmaps
  have hpts : points (hCap 1) = halfDisk 1 := hhd.interior_eq
  have hrep : Represents (pullAdd (hCap 1) f (fun _ => 0) M) (halfDisk 1)
      (fun z => g (f z) + 0) := by
    refine IGBlueprint.Lib.N27_1.CapRepresent.represents_pullAdd (V := hCap 1) (U := U)
      (f := f) (g := fun _ => 0) (hpts ▸ hf.2.1) (hpts ▸ hf.2.2.1)
      (hpts ▸ hmaps.mono_right (fun z hz => hz.1))
      (fun z hz => ?_) continuousOn_const (A := halfDisk 1) (u := g) ?_ hgf
    · exact IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn hhd hf.2.1 hf.2.2.1 (hpts ▸ hz)
    · intro φ hφ
      exact hRep φ (hφ.trans (image_subset_iff.2 hmaps))
  refine ⟨g, hgf, hmean, fun n => ?_, fun x0 hx0 => ?_⟩
  · have hsup : tsupport (thin n : ℂ → ℝ) ⊆ halfDisk 1 := by
      have := (thin n).tsupport_subset
      rwa [show ((hCap 1 : Window) : Set ℂ) = halfDisk 1 from hhd.interior_eq] at this
    rw [hrep (thin n) hsup]
    simp only [add_zero]
  · refine (IGBlueprint.Lib.N27_5GroundedBank.oddAcross_base_limit hodd hx0).mono_left ?_
    exact nhdsWithin_mono _ fun z hz => hz.1

end IGBlueprint.PrintedIV.Same
