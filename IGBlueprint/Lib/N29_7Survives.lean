import IGBlueprint.Lib.N29_7TerminalLaw
import IGBlueprint.Lib.N29_7MeanField
import IGBlueprint.Lib.N29_7BankRead
import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_5BankStage
import IGBlueprint.Lib.N27_1_CutHelpers
import IGBlueprint.Lib.N27_1_CutPlane
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N22_1GreenOfGiven
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.N25_1Locality

/-! Node 29.7, terminal field: the mean of the field given the whole ground ray keeps its
boundary values on every surviving arc. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Real Classical NNReal

namespace IGBlueprint.Lib.N29_7.Survival
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 LQGMetric InteractingSLE.GFF
open N29_7.Setup

/-! ### The hull of a ray up to a clock time, as a measurable window -/

def hullSet (I : Set ℝ) (a : PlaneRay) : Set ℂ :=
  insert 0 (closure (a.η '' (range (fun q : ℚ => (q : ℝ)) ∩ I)))

theorem measurable_hullWin (I : Set ℝ) : Measurable fun a : PlaneRay => win (hullSet I a)ᶜ := by
  refine N29_7.Bank.measurable_window_compl fun U hU => ?_
  have e : {a : PlaneRay | (U ∩ hullSet I a).Nonempty}
      = {_a | (0 : ℂ) ∈ U} ∪ ⋃ q ∈ {q : ℚ | (q : ℝ) ∈ I},
          (fun a : PlaneRay => a.η (q : ℝ)) ⁻¹' U := by
    ext a
    simp only [mem_setOf_eq, mem_union, mem_iUnion, mem_preimage, exists_prop]
    constructor
    · rintro ⟨z, hzU, hz⟩
      rcases mem_insert_iff.1 hz with h0 | hz
      · exact Or.inl (h0 ▸ hzU)
      · obtain ⟨_, hwU, s, ⟨⟨q, rfl⟩, hs⟩, rfl⟩ := mem_closure_iff.1 hz U hU hzU
        exact Or.inr ⟨q, hs, hwU⟩
    · rintro (h0 | ⟨q, hq, hqU⟩)
      · exact ⟨0, h0, mem_insert _ _⟩
      · exact ⟨_, hqU, mem_insert_of_mem _
          (subset_closure (mem_image_of_mem _ ⟨mem_range_self q, hq⟩))⟩
  rw [e]
  exact (MeasurableSet.const _).union (MeasurableSet.biUnion (to_countable _)
    fun q _ => (measurable_pi_apply (q : ℝ)).comp N20_0.measurable_planeη hU.measurableSet)

theorem hullSet_eq {a : PlaneRay} (hc : Continuous a.η) {I : Set ℝ}
    (hI : I ⊆ closure (range (fun q : ℚ => (q : ℝ)) ∩ I))
    (hcl : IsClosed (insert 0 (a.η '' I))) : hullSet I a = insert 0 (a.η '' I) := by
  refine Subset.antisymm (insert_subset (mem_insert _ _) ?_) (insert_subset_insert ?_)
  · exact closure_minimal ((image_mono inter_subset_right).trans (subset_insert _ _)) hcl
  · exact (image_mono hI).trans (image_closure_subset_closure_image hc)

theorem dense_Iic (t : ℝ) : Iic t ⊆ closure (range (fun q : ℚ => (q : ℝ)) ∩ Iic t) := by
  have h : closure (Iio t) ⊆ closure (range (fun q : ℚ => (q : ℝ)) ∩ Iic t) := by
    refine closure_minimal ?_ isClosed_closure
    refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio).trans (closure_mono ?_)
    exact fun x hx => ⟨hx.2, show x ≤ t from hx.1.le⟩
  rwa [closure_Iio] at h

theorem dense_univ : (univ : Set ℝ) ⊆ closure (range (fun q : ℚ => (q : ℝ)) ∩ univ) := by
  rw [inter_univ]
  exact fun x _ => Rat.denseRange_cast x

/-! ### Representations -/

theorem represents_shift_sub {M N : PlaneField} {A : Set ℂ} {f g : ℂ → ℝ} (c : ℝ)
    (hA : IsOpen A) (hf : ContinuousOn f A) (hg : ContinuousOn g A)
    (hM : Represents M A f) (hN : Represents N A g) :
    Represents (shift M c - N) A (fun z => f z + c - g z) := by
  intro φ hφ
  have hint (u : ℂ → ℝ) (hu : ContinuousOn u A) : Integrable (fun z => u z * φ z) := by
    have h1 : Continuous (fun z => u z * φ z) :=
      (hu.mul φ.continuous.continuousOn).continuous_of_tsupport_subset hA
        ((tsupport_mul_subset_right).trans hφ)
    exact h1.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hc : Integrable (fun z => c * φ z) :=
    (continuous_const.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  have e : (fun z => (f z + c - g z) * φ z)
      = fun z => (f z * φ z + c * φ z) - g z * φ z := by
    funext z; ring
  change shift M c φ - N φ = _
  have hsum : Integrable (fun z => f z * φ z + c * φ z) := (hint f hf).add hc
  rw [N21_2.shift_apply, hM φ hφ, hN φ hφ, e, integral_sub hsum (hint g hg),
    integral_add (hint f hf) hc, integral_const_mul]
  rfl

theorem represents_shift {M : PlaneField} {A : Set ℂ} {f : ℂ → ℝ} (c : ℝ)
    (hA : IsOpen A) (hf : ContinuousOn f A) (hM : Represents M A f) :
    Represents (shift M c) A (fun z => f z + c) := by
  intro φ hφ
  have hint : Integrable (fun z => f z * φ z) := by
    have h1 : Continuous (fun z => f z * φ z) :=
      (hf.mul φ.continuous.continuousOn).continuous_of_tsupport_subset hA
        ((tsupport_mul_subset_right).trans hφ)
    exact h1.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hc : Integrable (fun z => c * φ z) :=
    (continuous_const.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  have e : (fun z => (f z + c) * φ z) = fun z => f z * φ z + c * φ z := by
    funext z; ring
  rw [N21_2.shift_apply, hM φ hφ, e, integral_add hint hc, integral_const_mul]
  rfl

theorem harmonic_continuousOn {A : Set ℂ} {u : ℂ → ℝ} (h : Harmonic A u) : ContinuousOn u A :=
  fun z hz => (h z hz).1.continuousAt.continuousWithinAt

/-! ### The slit law with its boundary values -/

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {h : Ω → PlaneField}

theorem slit_law {t₀ : ℝ} {g : Ω → Ray} (hp : p.good) (hk : p.q < 4) (hg : OneRay p P t₀ h g) :
    ∃ G : Ω → Cont, Measurable G ∧ ∃ H : Ω → PlaneField, Measurable H ∧
    ∃ K : Kernel Cont PlaneField, IsMarkovKernel K ∧ Given P G H K ∧
    ∀ᵐ x ∂P,
      (g x).ground = (G x).1.sequence ∧ recover (g x).ground = (G x).1 ∧
      H x = shift (h x) (t₀ * p.σ + ((g x).groundIndex : ℝ) * p.r) ∧
      Slit p t₀ (G x).1.sequence = slitSet (G x).1 ∧ N29_1.TipProps (G x).1 ∧
      (G x).1.generated ∧
      ∃ m : ℂ → ℝ, Harmonic (slitSet (G x).1) m ∧
        GFF (K (G x)) (restrictField (win (slitSet (G x).1))) (fun z => m z + t₀ * p.σ) ∧
        (∀ ψ : PlaneTest, tsupport ψ ⊆ slitSet (G x).1 → (K (G x)).map (fun y => y ψ)
          = gaussianReal (∫ z, (m z + t₀ * p.σ) * ψ z)
            (greenCov (slitSet (G x).1) ψ ψ).toNNReal) ∧
        Survives p t₀ (G x).1.sequence m := by
  have : IsProbabilityMeasure P := hg.prob
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨G, hG, H, hH, K, hK, hgiven, htests, hae⟩ := cut_law hp hk hg
  obtain ⟨G₂, -, hae₂⟩ := cut_data hp hk hg
  have hanch := N29_7.finiteCuts_one hp hk hg
  have : IsMarkovKernel K := hK
  obtain ⟨M, hM, hMint⟩ := N29_7.Mean.exists_mean_kernel K
  have hbasic : ∀ᵐ x ∂P, N29_7.Mean.Basic (K (G x)) := by
    have h1 : ∀ᵐ x ∂P, ∀ q : Finset (ℚ × ℚ × ℚ) × CoordJ, ∃ μ : ℝ,
        (K (G x)).map (fun y => y (N29_7.Marginals.basic q.1 q.2)) = gaussianReal μ
          (greenCov (slitSet (G x).1) (N29_7.Marginals.basic q.1 q.2)
            (N29_7.Marginals.basic q.1 q.2)).toNNReal :=
      ae_all_iff.2 fun q => htests _
    refine h1.mono fun x hx k c => ?_
    obtain ⟨μ, hμ⟩ := hx (k, c)
    exact ⟨μ, _, hμ⟩
  -- the covariance of the slit plane is nonnegative
  have hnonneg (φ : PlaneTest) : ∀ᵐ x ∂P, 0 ≤ greenCov (slitSet (G x).1) φ φ := by
    refine hae.mono fun x hx => ?_
    obtain ⟨-, -, -, -, htip, hgen, -⟩ := hx
    exact ge_of_tendsto' (N29_7.Green.greenCov_tendsto htip.cont htip.zero
      (tendsto_norm_atTop_iff_cobounded.2 htip.infty) (fun n => hgen n) φ)
      (fun n => N27_1.Q025.Items.covSelf_nonneg_to (hgen n) φ)
  -- the split given the whole ray
  have hmean : ∀ φ : PlaneTest, ∀ᵐ x ∂P, (K (G x)).map (fun y => y φ)
      = gaussianReal (M (G x) φ) (greenCov (slitSet (G x).1) φ φ).toNNReal := by
    intro φ
    filter_upwards [htests φ, hbasic] with x hx hb
    obtain ⟨μ, hμ⟩ := hx
    have e : M (G x) φ = μ := by
      rw [hMint (G x) hb φ]
      have h1 := integral_map (μ := K (G x)) (φ := fun y : PlaneField => y φ)
        (measurable_distOn_apply φ).aemeasurable
        (f := fun r : ℝ => r) measurable_id.aestronglyMeasurable
      rw [← h1, hμ, integral_id_gaussianReal]
    rw [e]; exact hμ
  have hrepK : ∀ᵐ x ∂P, ∀ m : ℂ → ℝ, (∀ ψ : PlaneTest, tsupport ψ ⊆ slitSet (G x).1 →
      (K (G x)).map (fun y => y ψ) = gaussianReal (∫ z, (m z + t₀ * p.σ) * ψ z)
        (greenCov (slitSet (G x).1) ψ ψ).toNNReal) →
      Represents (M (G x)) (slitSet (G x).1) (fun z => m z + t₀ * p.σ) := by
    refine hbasic.mono fun x hb m hl ψ hψ => ?_
    rw [hMint (G x) hb ψ]
    have h1 := integral_map (μ := K (G x)) (φ := fun y : PlaneField => y ψ)
      (measurable_distOn_apply ψ).aemeasurable
      (f := fun r : ℝ => r) measurable_id.aestronglyMeasurable
    rw [← h1, hl ψ hψ, integral_id_gaussianReal]
  have hGreen : GreenGiven P (readSigma P G) H (M ∘ G) (fun x => slitSet (G x).1) :=
    N22_1.greenGiven_of_gaussian_given hgiven hM hmean hnonneg
  have key (t : ℚ) : ∀ᵐ x ∂P, ∀ m : ℂ → ℝ, Harmonic (slitSet (G x).1) m →
      Represents (M (G x)) (slitSet (G x).1) (fun z => m z + t₀ * p.σ) →
      ∀ ξ ∈ circle,
        (∀ᶠ z in 𝓝[D] ξ, localCoord (((G x).1.absolute t).inv t) z ∈ slitSet (G x).1) →
        Tendsto (fun z => m (localCoord (((G x).1.absolute t).inv t) z) + t₀ * p.σ
          - ((G x).1.absolute t).extMean p t (localCoord (((G x).1.absolute t).inv t) z))
          (𝓝[D] ξ) (𝓝 0) := by
    set i : Ω → ℤ := fun x => -((Ray.atClock ⊤ (g x) (t : ℝ)).index (t : ℝ)) with hidef
    set Y : Ω → PlaneRay := fun x => (Ray.atClock ⊤ (g x) (t : ℝ)).addIndex (i x) with hYdef
    set F : Ω → PlaneField := fun x => shift (h x) (t₀ * p.σ + (i x : ℝ) * p.r) with hFdef
    obtain ⟨M₁, hGG₁, hrep₁⟩ := hanch t t le_rfl
    set Φ : Cont → PlaneRay := fun a =>
      (a.1.absolute t).addIndex (-(a.1.index t)) with hΦdef
    set c : Cont → ℝ := fun a => -((a.1.index t : ℤ) : ℝ) * p.r with hcdef
    have hΦ : Measurable Φ :=
      N26_1.measurable_addIndex.comp ((N22_1.measurable_absolute_cont measurable_subtype_coe
        (fun a : Cont => a.2) measurable_const).prodMk
        ((N27_5.measurable_planeIndex (t : ℝ)).comp measurable_subtype_coe).neg)
    have hc : Measurable c :=
      (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
        ((N27_5.measurable_planeIndex (t : ℝ)).comp measurable_subtype_coe)).neg).mul_const _
    have hfacts : ∀ᵐ x ∂P, Y x = Φ (G x) ∧ F x = shift (H x) (c (G x)) ∧
        (∀ z ∈ (G x).1.outside t,
          (Y x).mean p t z = (G x).1.mean p t z + c (G x)) ∧
        Harmonic ((G x).1.outside t) ((Y x).mean p t) ∧
        Harmonic ((G x).1.outside t) ((G x).1.mean p t) ∧
        EqOn (((G x).1.absolute t).mean p t) ((G x).1.mean p t) ((G x).1.outside t) := by
      filter_upwards [hae, hae₂] with x hx hx₂
      obtain ⟨hground, hrec, hHx, -, htip, hgen, -⟩ := hx
      obtain ⟨-, hbanks, -, hrec₂, -, -⟩ := hx₂
      have hZ : G₂ x = G x := Subtype.ext (hrec₂.symm.trans hrec)
      rw [hZ] at hbanks
      set Z := (G x).1 with hZdef
      set j := (g x).groundIndex with hj
      have hgx : g x = Ray.addIndex Z.sequence (-j) := by
        have h1 : Ray.addIndex (g x) j = Z.sequence := hground
        rw [← h1, N34_3.ray_addIndex_addIndex, add_neg_cancel,
          N25_1.addIndex_zero]
      have hclock : Ray.atClock ⊤ (g x) (t : ℝ) = (Z.absolute t).addIndex (-j) := by
        have h1 : Ray.atClock ⊤ (Ray.addIndex Z.sequence (-j)) (t : ℝ)
            = (Ray.atClock ⊤ Z.sequence (t : ℝ)).addIndex (-j) := rfl
        have h2 := N29_7.Cuts.atClock_sequence htip 0 (t : ℝ)
        rw [N27_1.planeRay_addIndex_zero] at h2
        rw [hgx, h1, h2]
      have hidx : (Z.absolute t).index (t : ℝ) = Z.index t := by
        unfold PlaneRay.index
        rw [show (Z.absolute t).U (t : ℝ) = Z.U t by
          change Z.U (min (t : ℝ) t) = _
          rw [min_self]]
      have hix : i x = j - Z.index t := by
        change -((Ray.atClock ⊤ (g x) (t : ℝ)).index (t : ℝ)) = _
        rw [hclock, N26_1.index_addIndex, hidx]; ring
      have hY : Y x = (Z.absolute t).addIndex (-(Z.index t)) := by
        change (Ray.atClock ⊤ (g x) (t : ℝ)).addIndex (i x) = _
        rw [hclock, PlaneTurn.addIndex_addIndex, hix]
        congr 1
        ring
      have hF : F x = shift (H x) (c (G x)) := by
        change shift (h x) (t₀ * p.σ + (i x : ℝ) * p.r) = _
        rw [hHx, N21_2.shift_shift, hix]
        congr 1
        change _ = _ + -((Z.index t : ℤ) : ℝ) * p.r
        push_cast; ring
      have habs := N22_1.banks_absolute (e := Z) (le_refl (t : ℝ)) p htip.zero
        htip.cont.continuousOn (hbanks t)
      have hcl : IsClosed ((Z.absolute t).trace t) :=
        N21_3.isClosed_trace _ _ (by
          change Tendsto (Z.η ∘ min (t : ℝ)) atBot (𝓝 0)
          refine htip.zero.congr' ?_
          filter_upwards [eventually_le_atBot (t : ℝ)] with u hu
          simp only [Function.comp_apply, min_eq_right hu])
          (htip.cont.comp (continuous_const.min continuous_id)).continuousOn
      have hshift := N26_1.addIndex_hasBanks_and_mean hp (-(Z.index t)) hcl habs.2
      have hout : (Z.absolute t).outside t = Z.outside t := by
        unfold PlaneRay.outside
        rw [N22_1.trace_absolute, min_self]
      have hmeanY : ∀ z ∈ Z.outside t, (Y x).mean p t z = Z.mean p t z + c (G x) := by
        intro z hz
        rw [hY, hshift.2 z (hout ▸ hz), habs.1 hz]
        change _ = _ + -((Z.index t : ℤ) : ℝ) * p.r
        push_cast; ring
      refine ⟨hY, hF, hmeanY, ?_, (hbanks t).1, habs.1⟩
      have h1 := hshift.1.1
      rw [← hY] at h1
      have h2 : (Y x).outside t = Z.outside t := by rw [hY]; exact hout
      rwa [h2] at h1
    have hYm : AEMeasurable Y P :=
      (hΦ.comp hG).aemeasurable.congr (hfacts.mono fun x hx => hx.1.symm)
    have hFm : AEMeasurable F P := by
      have h1 : Measurable fun x => shift (H x) (c (G x)) := by
        refine measurable_distOn_iff.2 fun φ => ?_
        have e : (fun x => shift (H x) (c (G x)) φ) = fun x => H x φ + c (G x) * mass φ :=
          funext fun x => N21_2.shift_apply _ _ _
        rw [e]
        exact ((measurable_distOn_apply φ).comp hH).add ((hc.comp hG).mul_const _)
      exact h1.aemeasurable.congr (hfacts.mono fun x hx => hx.2.1.symm)
    have hG₁ : readSigma P Y ≤ ‹MeasurableSpace Ω› := N21_3.readSigma_le _ _
    have hGσ : readSigma P G ≤ ‹MeasurableSpace Ω› := N21_3.readSigma_le _ _
    have hle : readSigma P Y ≤ readSigma P G :=
      N27_1.Q025.Items.readSigma_mono_of_ae_comp hΦ (hfacts.mono fun x hx => hx.1)
    set A : Ω → Window := fun x => win (hullSet (Iic (t : ℝ)) (Y x))ᶜ with hAdef
    set B : Ω → Window := fun x => win (hullSet univ (G x).1)ᶜ with hBdef
    have hsets : ∀ᵐ x ∂P, points (A x) = (G x).1.outside t ∧ points (B x) = slitSet (G x).1 := by
      filter_upwards [hae, hfacts] with x hx hf
      obtain ⟨-, -, -, -, htip, hgen, -⟩ := hx
      set Z := (G x).1 with hZdef
      have hcl : IsClosed (Z.trace t) :=
        N21_3.isClosed_trace _ _ htip.zero htip.cont.continuousOn
      have hη : (Y x).η = Z.η ∘ min (t : ℝ) := by rw [hf.1]; rfl
      have himg : (Y x).η '' Iic (t : ℝ) = Z.η '' Iic (t : ℝ) := by
        rw [hη]
        exact image_congr fun u hu => by
          simp only [Function.comp_apply, min_eq_right (mem_Iic.1 hu)]
      have h1 : hullSet (Iic (t : ℝ)) (Y x) = Z.trace t := by
        have hcY : Continuous (Y x).η := by
          rw [hη]; exact htip.cont.comp (continuous_const.min continuous_id)
        rw [hullSet_eq hcY (dense_Iic _) (by rw [himg]; exact hcl), himg]
        rfl
      have h2 : hullSet univ Z = (slitSet Z)ᶜ := by
        have h3 : IsClosed (insert 0 (range Z.η)) := by
          rw [← isOpen_compl_iff]; exact isOpen_slitSet htip
        rw [hullSet_eq htip.cont dense_univ (by rwa [image_univ]), image_univ, slitSet,
          compl_compl]
      constructor
      · change interior (hullSet (Iic (t : ℝ)) (Y x))ᶜ = _
        rw [h1]
        exact hcl.isOpen_compl.interior_eq
      · change interior (hullSet univ Z)ᶜ = _
        rw [h2, compl_compl]
        exact (isOpen_slitSet htip).interior_eq
    have hV : (points (⊤ : Window)).Nonempty := by
      refine ⟨0, ?_⟩
      change (0 : ℂ) ∈ ((⊤ : Window) : Set ℂ)
      trivial
    have hpin : Measurable ((Background.plane p.r).gauge.pin :
        PlaneField → PlaneField) :=
      N25_2Pin.measurable_pin hV (g := .turns p.r) hr
    have hm₁ : SplitMean (.plane p.r) P (readSigma P Y) F A M₁ := by
      refine ⟨N29_7.Bank.recorded_of_ae_comp hYm (measurable_hullWin _)
        (ae_of_all _ fun _ => rfl), hGG₁.1,
        ⟨hpin.comp_aemeasurable hGG₁.1, fun S hS => hGG₁.2.1 _ (hpin hS)⟩, ?_, ?_⟩
      · filter_upwards [hrep₁, hfacts, hsets] with x hx hf hs
        rw [hs.1]
        refine ⟨(Y x).mean p t, hf.2.2.2.1, ?_⟩
        have e : (Ray.atClock ⊤ (g x) (t : ℝ)).outside t = (G x).1.outside t := by
          change (Y x).outside t = _
          rw [hf.1]
          change (((G x).1.absolute t)).outside t = _
          unfold PlaneRay.outside
          rw [N22_1.trace_absolute, min_self]
        rwa [e] at hx
      · have h1 := N27_1.Q025.Items.greenGiven_residual (readSigma P Y) hG₁ hFm hGG₁
        refine ⟨h1.1, h1.2.1, fun φ => ?_⟩
        refine (h1.2.2 φ).trans ?_
        filter_upwards [hfacts, hsets] with x hf hs
        have e : (Ray.atClock ⊤ (g x) (t : ℝ)).outside t = points (A x) := by
          rw [hs.1]
          change (Y x).outside t = _
          rw [hf.1]
          change (((G x).1.absolute t)).outside t = _
          unfold PlaneRay.outside
          rw [N22_1.trace_absolute, min_self]
        rw [e]
        rfl
    set Ms : Cont → PlaneField := fun a => shift (M a) (c a) with hMsdef
    have hMs : Measurable Ms := by
      refine measurable_distOn_iff.2 fun φ => ?_
      have e : (fun a => Ms a φ) = fun a => M a φ + c a * mass φ :=
        funext fun a => N21_2.shift_apply _ _ _
      rw [e]
      exact ((measurable_distOn_apply φ).comp hM).add (hc.mul_const _)
    have hm : SplitMean (.plane p.r) P (readSigma P G) F B (fun x => Ms (G x)) := by
      refine ⟨N29_7.Bank.recorded_of_ae_comp hG.aemeasurable
        ((measurable_hullWin _).comp measurable_subtype_coe) (ae_of_all _ fun _ => rfl),
        (hMs.comp hG).aemeasurable,
        N29_7.Bank.recorded_of_ae_comp hG.aemeasurable (hpin.comp hMs)
          (ae_of_all _ fun _ => rfl), ?_, ?_⟩
      · filter_upwards [hsets, hae, hrepK] with x hs hx hrm
        obtain ⟨-, -, -, -, htip, -, m, hm, -, hlaws⟩ := hx
        rw [hs.2]
        refine ⟨fun z => m z + t₀ * p.σ + c (G x), ?_, ?_⟩
        · exact (hm.add (InnerProductSpace.harmonicOnNhd_const _)).add
            (InnerProductSpace.harmonicOnNhd_const _)
        · exact represents_shift (c (G x)) (isOpen_slitSet htip)
            ((harmonic_continuousOn hm).add continuousOn_const) (hrm m hlaws)
      · have h1 := N27_1.Q025.Items.greenGiven_residual (readSigma P G) hGσ hH.aemeasurable hGreen
        have e : ∀ᵐ x ∂P, H x - (M ∘ G) x = F x - Ms (G x) := by
          filter_upwards [hfacts] with x hf
          rw [hf.2.1]
          refine DFunLike.ext _ _ fun φ => ?_
          change H x φ - M (G x) φ = shift (H x) (c (G x)) φ - shift (M (G x)) (c (G x)) φ
          rw [N21_2.shift_apply, N21_2.shift_apply]; ring
        refine ⟨h1.1, h1.2.1, fun φ => ?_⟩
        have e1 : (fun x => cis ((F x - Ms (G x)) φ)) =ᵐ[P]
            fun x => cis ((H x - (M ∘ G) x) φ) :=
          e.mono fun x hx => by
            change cis ((F x - Ms (G x)) φ) = cis ((H x - (M ∘ G) x) φ)
            rw [hx]
        refine (condExp_congr_ae e1).trans ((h1.2.2 φ).trans ?_)
        filter_upwards [hsets] with x hs
        change charGaussian _ _ = charGaussian _ (greenCov (points (B x)) φ φ)
        rw [hs.2]
        rfl
    have hodd : ∀ᵐ x ∂P, ∀ q : ℚ × ℕ,
        MapsTo (N29_7.Bank.bankMap t q.1 (N29_7.Bank.rad q.2) (Y x))
          (halfDisk (N29_7.Bank.rad q.2)) (points (B x)) →
        ∀ u ∈ Ioo 0 (N29_7.Bank.rad q.2),
          oddAcross u (hvalue (Ms (G x) - M₁ x)
            ∘ N29_7.Bank.bankMap t q.1 (N29_7.Bank.rad q.2) (Y x)) := by
      refine ae_all_iff.2 fun q => ?_
      refine n25_5 (readSigma P Y) (readSigma P G) P (.plane p.r) F M₁ (fun x => Ms (G x)) A B
        (fun x => N29_7.Bank.bankMap t q.1 (N29_7.Bank.rad q.2) (Y x))
        (N29_7.Bank.rad q.2) hg.prob hle hGσ ?_ hm₁ hm
        (N29_7.Bank.recorded_of_ae_comp hYm (N29_7.Bank.measurable_bankMap _ _ _)
          (ae_of_all _ fun _ => rfl)) ?_
      · filter_upwards [hsets] with x hs
        refine ⟨?_, le_top⟩
        refine SetLike.coe_subset_coe.1 ?_
        change points (B x) ⊆ points (A x)
        rw [hs.1, hs.2]
        exact slitSet_subset_outside _ _
      · filter_upwards [hae, hfacts, hsets] with x hx hf hs
        obtain ⟨-, -, -, -, htip, hgen, -⟩ := hx
        have e : N29_7.Bank.bankMap t q.1 (N29_7.Bank.rad q.2) (Y x)
            = N29_7.Bank.bankMap t q.1 (N29_7.Bank.rad q.2) (G x).1 := by
          rw [hf.1]; exact N29_7.Bank.bankMap_absolute _ _ _ _
        rw [e, hs.1]
        exact N29_7.Bank.bankChart_bankMap hgen _ _ (N29_7.Bank.rad_lt_one _)
          (N29_7.Bank.rad_pos _)
    filter_upwards [hodd, hae, hfacts, hsets, hrep₁] with x ho hx hf hs hr1
    obtain ⟨-, -, -, -, htip, hgen, -⟩ := hx
    intro m hm hrepM ξ hξ hS
    set Z := (G x).1 with hZdef
    have hinv : (Z.absolute t).inv t = Z.inv t := by
      unfold PlaneRay.inv
      rw [N22_1.trace_absolute, min_self]
    have hsub : slitSet Z ⊆ Z.outside t := slitSet_subset_outside _ _
    have hopen : IsOpen (slitSet Z) := isOpen_slitSet htip
    have hout : (Ray.atClock ⊤ (g x) (t : ℝ)).outside t = Z.outside t := by
      change (Y x).outside t = _
      rw [hf.1]
      change (Z.absolute t).outside t = _
      unfold PlaneRay.outside
      rw [N22_1.trace_absolute, min_self]
    have hrepY : Represents (M₁ x) (slitSet Z) ((Y x).mean p t) :=
      fun φ hφ => hr1 φ (by rw [hout]; exact hφ.trans hsub)
    have hmt : ContinuousOn (fun z => m z + t₀ * p.σ) (slitSet Z) :=
      (harmonic_continuousOn hm).add continuousOn_const
    have hYharm : Harmonic (slitSet Z) ((Y x).mean p t) := fun z hz => hf.2.2.2.1 z (hsub hz)
    have hrepd := represents_shift_sub (c (G x)) hopen hmt (harmonic_continuousOn hYharm)
      hrepM hrepY
    have hdharm : Harmonic (slitSet Z)
        (fun z => m z + t₀ * p.σ + c (G x) - (Y x).mean p t z) :=
      ((hm.add (InnerProductSpace.harmonicOnNhd_const _)).add
        (InnerProductSpace.harmonicOnNhd_const _)).sub hYharm
    have hval (z : ℂ) (hz : z ∈ slitSet Z) :
        hvalue (Ms (G x) - M₁ x) z = m z + t₀ * p.σ - Z.mean p t z := by
      have h1 := N26_2.hvalue_eq (U := ⊤) (A := slitSet Z) hopen (fun _ _ => trivial)
        hdharm hrepd hz
      change hvalue (shift (M (G x)) (c (G x)) - M₁ x) z = _
      rw [h1, hf.2.2.1 z (hsub hz)]
      ring
    have h0 := N29_7.Bank.tendsto_of_odd hgen t (S := slitSet Z)
      (g := hvalue (Ms (G x) - M₁ x)) (fun θ n hmap => by
        have e : N29_7.Bank.bankMap t θ (N29_7.Bank.rad n) (Y x)
            = N29_7.Bank.bankMap t θ (N29_7.Bank.rad n) Z := by
          rw [hf.1]; exact N29_7.Bank.bankMap_absolute _ _ _ _
        have h2 := ho (θ, n) (by rw [e, hs.2]; exact hmap)
        rwa [e] at h2) hξ (by rw [← hinv]; exact hS)
    refine h0.congr' ?_
    have hne : ∀ᶠ z in 𝓝[D] ξ, z ≠ (0 : ℂ) := by
      refine mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds ?_)
      intro h
      rw [h] at hξ
      simp [circle] at hξ
    filter_upwards [self_mem_nhdsWithin, hne, hS] with z hzD hz0 hzS
    simp only [hinv] at hzS ⊢
    have hext : localCoord (Z.inv t) z ∈ (Z.absolute t).exterior t := by
      rw [N22_1.exterior_absolute, min_self]
      exact N27_1.chart_mem_exterior (N29_7.Bank.reciprocal_of_generated hgen t) ⟨hzD, hz0⟩
    have h1 : Z.mean p t (localCoord (Z.inv t) z)
        = (Z.absolute t).extMean p t (localCoord (Z.inv t) z) := by
      rw [← hf.2.2.2.2.2 (hsub hzS)]
      unfold PlaneRay.mean
      exact if_pos hext
    rw [hval _ hzS, h1]
  refine ⟨G, hG, H, hH, K, hK, hgiven, ?_⟩
  filter_upwards [hae, hrepK, ae_all_iff.2 key] with x hx hrm hk'
  obtain ⟨hground, hrec, hHx, hslit, htip, hgen, m, hm, hgff, hlaws⟩ := hx
  refine ⟨hground, hrec, hHx, hslit, htip, hgen, m, hm, hgff, hlaws, fun t => ?_⟩
  intro e f ξ hξ hS
  have he : e = (G x).1.absolute t := by
    change Ray.atClock ⊤ (G x).1.sequence (t : ℝ) = _
    have h2 := N29_7.Cuts.atClock_sequence htip 0 (t : ℝ)
    simp only [N27_1.planeRay_addIndex_zero] at h2
    exact h2
  have h1 := hk' t m hm (hrm m hlaws) ξ hξ
  change ∀ᶠ z in 𝓝[D] ξ, localCoord (e.inv (t : ℝ)) z ∈ Slit p t₀ (G x).1.sequence at hS
  rw [hslit, he] at hS
  change Tendsto (fun z => m (localCoord (e.inv (t : ℝ)) z) + t₀ * p.σ
    - e.extMean p (t : ℝ) (localCoord (e.inv (t : ℝ)) z)) (𝓝[D] ξ) (𝓝 0)
  rw [he]
  exact h1 hS

end IGBlueprint.Lib.N29_7.Survival
