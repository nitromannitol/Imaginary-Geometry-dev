import IGBlueprint.Lib.N34_2_Winner
import IGBlueprint.Lib.N34_2_Compose
import IGBlueprint.Lib.N34_2_Rechart
import IGBlueprint.Lib.N34_2_RandomTest
import IGBlueprint.Lib.N34_2_ChartTools
import IGBlueprint.Lib.N34_2_Transport
import IGBlueprint.Lib.N34_2_SurveyProbability
import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N29_2ChartInverse
import IGBlueprint.Lib.N21_2

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical Distributions

namespace IGBlueprint.Lib.N34_2

open LQGMetric SupercriticalConformalCovariance

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

local instance (K : TopologicalSpace.Compacts ℂ) : MeasurableSpace 𝓓^{⊤}_{K}(ℂ,ℝ) := borel _
local instance (K : TopologicalSpace.Compacts ℂ) : BorelSpace 𝓓^{⊤}_{K}(ℂ,ℝ) := ⟨rfl⟩

theorem measurable_integral_family {α : Type*} (m : MeasurableSpace α) {f : α → ℂ → ℝ}
    (hc : ∀ x, Continuous (f x)) (hm : ∀ z, Measurable[m] fun x => f x z) :
    Measurable[m] fun x => ∫ z, f x z := by
  letI := m
  have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun z x => f x z) hc (fun z => (hm z).stronglyMeasurable)
  have h' : StronglyMeasurable (Function.uncurry f) := h.comp_measurable measurable_swap
  exact h'.integral_prod_right'.measurable

theorem measurable_apply_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {F : α → ℝ → β} (hF : Measurable F) {N : α → ℕ} (hN : Measurable N) :
    Measurable fun x => F x (N x) := by
  have h : Measurable fun q : ℕ × α => F q.2 q.1 :=
    measurable_from_prod_countable_right fun n => (measurable_pi_apply (n : ℝ)).comp hF
  exact h.comp (hN.prodMk measurable_id)

theorem measurableSet_window_subset {L : Set ℂ} (hL : IsCompact L) :
    MeasurableSet {W : Window | L ⊆ points W} := by
  have h := (N27_4.measurableSet_window_compact_diff hL).compl
  convert h using 1
  ext W
  simp [Set.not_nonempty_iff_eq_empty, diff_eq_empty]

/-- Joining an observation with a σ-algebra that contains the null sets only depends on the
observation up to null sets. -/
theorem join_le_of_ae {Ω β : Type*} [MeasurableSpace β]
    (R : MeasurableSpace Ω) [m0 : MeasurableSpace Ω] (ν : Measure Ω)
    (hR : ∀ s, MeasurableSet s → ν s = 0 → MeasurableSet[R] s) {f g : Ω → β}
    (hfg : f =ᵐ[ν] g)
    (hf : MeasurableSpace.comap f inferInstance ≤ m0)
    (hg : MeasurableSpace.comap g inferInstance ≤ m0) :
    R ⊔ MeasurableSpace.comap g inferInstance ≤ R ⊔ MeasurableSpace.comap f inferInstance := by
  refine sup_le le_sup_left ?_
  rintro s ⟨T, hT, rfl⟩
  set N := toMeasurable ν {x | f x ≠ g x} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ν N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hfg
  have hNR : MeasurableSet[R] N := hR N hNm hN0
  have hfT : MeasurableSet (f ⁻¹' T) := hf _ ⟨T, hT, rfl⟩
  have hgT : MeasurableSet (g ⁻¹' T) := hg _ ⟨T, hT, rfl⟩
  have e : g ⁻¹' T = (f ⁻¹' T ∩ Nᶜ) ∪ (g ⁻¹' T ∩ N) := by
    ext x
    by_cases hx : x ∈ N
    · simp [hx]
    · have : f x = g x := by
        by_contra h
        exact hx (subset_toMeasurable _ _ h)
      simp [hx, this]
  rw [e]
  refine MeasurableSet.union (MeasurableSet.inter ?_ ?_) ?_
  · exact (le_sup_right : MeasurableSpace.comap f inferInstance ≤ _) _ ⟨T, hT, rfl⟩
  · exact (le_sup_left : R ≤ _) _ hNR.compl
  · exact (le_sup_left : R ≤ _) _
      (hR _ (hgT.inter hNm) (measure_mono_null inter_subset_right hN0))

theorem measurableSet_readSigma_of_null {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    (ν : Measure Ω) (F : Ω → H) (s : Set Ω) (hs : MeasurableSet s) (h0 : ν s = 0) :
    MeasurableSet[readSigma ν F] s := by
  refine MeasurableSpace.measurableSet_generateFrom ⟨hs, ∅, ?_, ?_⟩
  · exact @MeasurableSet.empty _ (observed F)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
    simp [hx]

theorem readSigma_le {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    (ν : Measure Ω) (F : Ω → H) : readSigma ν F ≤ ‹MeasurableSpace Ω› :=
  MeasurableSpace.generateFrom_le fun _ h => h.1

theorem measurable_readSigma_version {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    (ν : Measure Ω) {F G : Ω → H} (hG : Measurable G) (h : F =ᵐ[ν] G) :
    Measurable[readSigma ν F] G := by
  intro T hT
  refine MeasurableSpace.measurableSet_generateFrom ⟨hG hT, F ⁻¹' T, ⟨T, hT, rfl⟩, ?_⟩
  filter_upwards [h] with x hx
  show G x ∈ T ↔ F x ∈ T
  rw [hx]

/-- The sets whose trace on `C` is `M`-measurable. -/
def traceSpace {Ω : Type*} (M : MeasurableSpace Ω) (C : Set Ω) (hC : MeasurableSet[M] C) :
    MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[M] (s ∩ C)
  measurableSet_empty := by
    rw [empty_inter]
    exact @MeasurableSet.empty _ M
  measurableSet_compl s hs := by
    have e : sᶜ ∩ C = C \ (s ∩ C) := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_diff]
      tauto
    rw [e]
    exact MeasurableSet.diff hC hs
  measurableSet_iUnion f hf := by
    rw [iUnion_inter]
    exact MeasurableSet.iUnion hf

theorem measurable_family {α ι β : Type*} (m : MeasurableSpace α) [MeasurableSpace β]
    {f : α → ι → β} (h : ∀ i, Measurable[m] fun x => f x i) : Measurable[m] f := by
  letI := m
  exact Measurable.of_eval h

/-- Characteristic function of the coefficients after restricting to a known set. -/
theorem cond_restrict {Ω H β : Type} [m0 : MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace β] (ν : Measure Ω) [IsFiniteMeasure ν] (Z : Ω → H) (C : Set Ω)
    (hC : MeasurableSet[readSigma ν Z] C) (R : Ω → β) (hR : Measurable R) {Y : Ω → ℂ}
    (hY : Integrable Y ν) :
    (ν.restrict C)[Y|readSigma (ν.restrict C) Z ⊔ MeasurableSpace.comap R inferInstance]
      =ᵐ[ν.restrict C] ν[Y|readSigma ν Z ⊔ MeasurableSpace.comap R inferInstance] := by
  have hMm : MeasurableSpace.comap R inferInstance ≤ m0 := hR.comap_le
  have h1 : readSigma ν Z ≤ m0 := readSigma_le ν Z
  have h2 : readSigma (ν.restrict C) Z ≤ m0 := readSigma_le _ Z
  have h12 : readSigma ν Z ≤ readSigma (ν.restrict C) Z := by
    refine MeasurableSpace.generateFrom_le fun A hA => ?_
    obtain ⟨hAm, B, hB, hAB⟩ := hA
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨hAm, B, hB, Measure.absolutelyContinuous_of_le Measure.restrict_le_self |>.ae_le hAB⟩
  obtain ⟨hCm, B', hB', hCB⟩ : MeasurableSet C ∧ Known ν (observed Z) C := by
    have : ∀ s, MeasurableSet[readSigma ν Z] s → MeasurableSet s ∧ Known ν (observed Z) s := by
      intro s hs
      induction hs with
      | basic u hu => exact hu
      | empty => exact ⟨MeasurableSet.empty, ∅, @MeasurableSet.empty _ (observed Z),
          Eventually.of_forall fun _ => Iff.rfl⟩
      | compl t _ ih =>
          obtain ⟨hm, B, hB, hb⟩ := ih
          refine ⟨hm.compl, Bᶜ, @MeasurableSet.compl _ _ (observed Z) hB, ?_⟩
          filter_upwards [hb] with x hx
          exact not_congr hx
      | iUnion f _ ih =>
          choose hm B hB hb using ih
          refine ⟨MeasurableSet.iUnion hm, ⋃ n, B n,
            @MeasurableSet.iUnion _ _ (observed Z) _ _ hB, ?_⟩
          filter_upwards [ae_all_iff.2 hb] with x hx
          simp only [mem_iUnion]
          exact exists_congr hx
    exact this C hC
  have hC1 : MeasurableSet[readSigma ν Z ⊔ MeasurableSpace.comap R inferInstance] C :=
    (le_sup_left : readSigma ν Z ≤ readSigma ν Z ⊔ MeasurableSpace.comap R inferInstance) _ hC
  have key : ∀ s, MeasurableSet[readSigma (ν.restrict C) Z
        ⊔ MeasurableSpace.comap R inferInstance] s →
      MeasurableSet[readSigma ν Z ⊔ MeasurableSpace.comap R inferInstance] (s ∩ C) := by
    have hT : readSigma (ν.restrict C) Z ⊔ MeasurableSpace.comap R inferInstance
        ≤ traceSpace (readSigma ν Z ⊔ MeasurableSpace.comap R inferInstance) C hC1 := by
      refine sup_le (MeasurableSpace.generateFrom_le fun A hA => ?_) fun A hA => ?_
      · obtain ⟨hAm, B, hB, hAB⟩ := hA
        change MeasurableSet[readSigma ν Z ⊔ MeasurableSpace.comap R inferInstance] (A ∩ C)
        refine (le_sup_left : readSigma ν Z
          ≤ readSigma ν Z ⊔ MeasurableSpace.comap R inferInstance) _ ?_
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨hAm.inter hCm, B ∩ B', @MeasurableSet.inter _ (observed Z) _ _ hB hB', ?_⟩
        have h3 : ∀ᵐ x ∂ν, x ∈ C → (x ∈ A ↔ x ∈ B) := (ae_restrict_iff' hCm).1 hAB
        filter_upwards [h3, hCB] with x hx hx'
        constructor
        · rintro ⟨ha, hc⟩
          exact ⟨(hx hc).1 ha, hx'.1 hc⟩
        · rintro ⟨hb, hc'⟩
          have hc := hx'.2 hc'
          exact ⟨(hx hc).2 hb, hc⟩
      · change MeasurableSet[readSigma ν Z ⊔ MeasurableSpace.comap R inferInstance] (A ∩ C)
        exact MeasurableSet.inter ((le_sup_right : MeasurableSpace.comap R inferInstance
          ≤ readSigma ν Z ⊔ MeasurableSpace.comap R inferInstance) _ hA) hC1
    exact fun s hs => hT s hs
  exact condExp_of_trace (sup_le h1 hMm) (sup_le h2 hMm) (sup_le_sup_right h12 _) ν
    hC1 key hY

/-- A compact subset of an open set lies in a finite union of closed rational balls inside it. -/
def ballUnion (c : Finset (ℚ × ℚ × ℚ)) : Set ℂ :=
  ⋃ b ∈ c, closedBall (((b.1 : ℝ) : ℂ) + ((b.2.1 : ℝ) : ℂ) * Complex.I) (b.2.2 : ℝ)

theorem isCompact_ballUnion (c : Finset (ℚ × ℚ × ℚ)) : IsCompact (ballUnion c) :=
  c.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

theorem exists_ballUnion {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ c, K ⊆ ballUnion c ∧ ballUnion c ⊆ V := by
  have h : ∀ z ∈ K, ∃ b : ℚ × ℚ × ℚ,
      z ∈ ball (((b.1 : ℝ) : ℂ) + ((b.2.1 : ℝ) : ℂ) * Complex.I) (b.2.2 : ℝ) ∧
      closedBall (((b.1 : ℝ) : ℂ) + ((b.2.1 : ℝ) : ℂ) * Complex.I) (b.2.2 : ℝ) ⊆ V := by
    intro z hz
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV z (hKV hz)
    obtain ⟨a, ha⟩ := exists_rat_near z.re (show (0:ℝ) < ε / 8 by positivity)
    obtain ⟨b, hb⟩ := exists_rat_near z.im (show (0:ℝ) < ε / 8 by positivity)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    set q : ℂ := ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I with hq
    have hzq : dist z q ≤ ε / 4 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h1 : (z - q).re = z.re - a := by simp [hq]
      have h2 : (z - q).im = z.im - b := by simp [hq]
      rw [h1, h2]
      linarith
    refine ⟨(a, b, r), ?_, ?_⟩
    · exact mem_ball.2 (lt_of_le_of_lt hzq hr1)
    · intro w hw
      refine hεV (mem_ball.2 ?_)
      have h3 := dist_triangle w q z
      rw [dist_comm q z] at h3
      have h4 : dist w q ≤ (r : ℝ) := mem_closedBall.1 hw
      linarith
  choose b hb1 hb2 using h
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun z : K => ball ((((b z.1 z.2).1 : ℝ) : ℂ) + (((b z.1 z.2).2.1 : ℝ) : ℂ) * Complex.I)
      ((b z.1 z.2).2.2 : ℝ))
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hb1 z hz⟩)
  refine ⟨s.image fun z => b z.1 z.2, fun z hz => ?_, ?_⟩
  · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hs hz)
    exact mem_biUnion (Finset.mem_image_of_mem _ hy) (ball_subset_closedBall hzy)
  · refine iUnion₂_subset fun q hq => ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hq
    exact hb2 y.1 y.2

/-- Measurability of an image of a compact set under a random continuous map lying in a closed
set. -/
theorem measurableSet_image_subset {Ω : Type*} {G : MeasurableSpace Ω} {F : Ω → ℂ → ℂ}
    {K L : Set ℂ} (hKD : K ⊆ D) (hL : IsClosed L) (hF : ∀ x, ContinuousOn (F x) D)
    (hm : ∀ z ∈ D, Measurable[G] fun x => F x z) :
    MeasurableSet[G] {x | F x '' K ⊆ L} := by
  obtain ⟨t, htK, htc, hKt⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
  have e : {x | F x '' K ⊆ L} = ⋂ z ∈ t, {x | F x z ∈ L} := by
    ext x
    simp only [mem_ite_univ_right, mem_iInter, mem_ite_univ_left, Set.mem_setOf_eq,
      image_subset_iff]
    constructor
    · intro h z hz
      exact h (htK hz)
    · intro h z hz
      have hc : ContinuousWithinAt (F x) t z := (hF x z (hKD hz)).mono (htK.trans hKD)
      have := hc.mem_closure_image (hKt hz)
      exact hL.closure_subset_iff.2 (image_subset_iff.2 h) this
  rw [e]
  refine MeasurableSet.biInter htc fun z hz => ?_
  exact hm z (hKD (htK hz)) hL.measurableSet

theorem harmonic_log_combination {l d : ℂ → ℂ} (hl : DifferentiableOn ℂ l D)
    (hd : DifferentiableOn ℂ d D) (a b σ : ℝ) :
    Harmonic (points dWin) fun u => a * (l u).im + b * (l u).re - σ * (d u).im := by
  intro z hz
  rw [points_dWin] at hz
  have hal := (hl.analyticOnNhd isOpen_ball) z hz
  have had := (hd.analyticOnNhd isOpen_ball) z hz
  have h1 := (hal.harmonicAt_im.const_smul (c := a)).add (hal.harmonicAt_re.const_smul (c := b))
  have h2 := h1.sub (had.harmonicAt_im.const_smul (c := σ))
  exact h2

theorem eqOn_of_exp_eq {l1 l2 : ℂ → ℂ} (h1 : DifferentiableOn ℂ l1 D)
    (h2 : DifferentiableOn ℂ l2 D) (he : ∀ z ∈ D, Complex.exp (l1 z) = Complex.exp (l2 z))
    (h0 : l1 0 = l2 0) : EqOn l1 l2 D := by
  intro z hz
  have hDo : IsOpen D := isOpen_ball
  have hDc : IsPreconnected D := (convex_ball _ _).isPreconnected
  have hd : ∀ w ∈ D, deriv (l1 - l2) w = 0 := by
    intro w hw
    have hexp : (fun y => Complex.exp ((l1 - l2) y)) =ᶠ[𝓝 w] fun _ => (1:ℂ) := by
      filter_upwards [hDo.mem_nhds hw] with y hy
      rw [Pi.sub_apply, Complex.exp_sub, he y hy, div_self (Complex.exp_ne_zero _)]
    have hdf : DifferentiableAt ℂ (l1 - l2) w :=
      (h1.differentiableAt (hDo.mem_nhds hw)).sub (h2.differentiableAt (hDo.mem_nhds hw))
    have h3 := hdf.hasDerivAt.cexp
    have h4 : HasDerivAt (fun y => Complex.exp ((l1 - l2) y)) 0 w :=
      (hasDerivAt_const w (1:ℂ)).congr_of_eventuallyEq hexp
    exact (mul_eq_zero.1 (h3.unique h4)).resolve_left (Complex.exp_ne_zero _)
  have h := hDo.is_const_of_deriv_eq_zero hDc (h1.sub h2) hd (mem_ball_self one_pos) hz
  simp only [Pi.sub_apply, h0, sub_self] at h
  exact sub_eq_zero.1 h.symm

theorem diskLogs_congr {f1 f2 : ℂ → ℂ} {v1 v2 : ℝ} (h1 : DiskLogs f1 v1) (h2 : DiskLogs f2 v2)
    (he : EqOn f1 f2 D) (hv : v1 = v2) : ∀ z ∈ D,
      logRatio D f1 v1 z = logRatio D f2 v2 z ∧ logDeriv D f1 v1 z = logDeriv D f2 v2 z := by
  have hd := he.deriv (show IsOpen D from isOpen_ball)
  have h0 : (0:ℂ) ∈ D := mem_ball_self one_pos
  intro z hz
  refine ⟨eqOn_of_exp_eq h1.ratio_diff h2.ratio_diff (fun w hw => ?_)
      (by rw [h1.ratio_zero, h2.ratio_zero, hv]) hz,
    eqOn_of_exp_eq h1.deriv_diff h2.deriv_diff (fun w hw => ?_)
      (by rw [h1.deriv_zero, h2.deriv_zero, hv]) hz⟩
  · rw [h1.ratio_exp w hw, h2.ratio_exp w hw, hd h0, he hw]
  · rw [h1.deriv_exp w hw, h2.deriv_exp w hw, hd hw]

/-- A conditional expectation of `1` that equals `1` on a nonzero measure has
a sub-σ-algebra as its condition. -/
theorem le_of_condExp_one {α : Type*} {J : MeasurableSpace α} [mα : MeasurableSpace α]
    {ν : Measure α} (hν : ν ≠ 0) (h : ∀ᵐ x ∂ν, ν[fun _ => (1:ℂ) | J] x = 1) : J ≤ mα := by
  by_contra hle
  apply hν
  rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
  refine h.mono fun x hx => ?_
  rw [condExp_of_not_le hle] at hx
  simp at hx

/-- The only use of the field test of `d.tests`: a measurable version of the
field carries the projection test. -/
theorem field_test_version (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P)
    (ht : d.tests P) (i : ℕ) :
    ∃ X : Ω → PlaneField, Measurable X ∧ X =ᵐ[d.law P i] d.field i ∧
      ProjectionTest (d.law P i) (readSigma (d.law P i) (d.Z i)) X 0
        (fun x => (d.e x).survivor (d.time i x)) := by
  have hf : AEMeasurable (d.field i) (d.law P i) := (hd.2.2 i).2.2.1
  by_cases h0 : d.law P i = 0
  · refine ⟨hf.mk _, hf.measurable_mk, hf.ae_eq_mk.symm, ?_⟩
    intro n v _ u
    exact ae_iff.2 (measure_mono_null (subset_univ _) (by rw [h0]; rfl))
  have htest := (ht i).1
  have hm : Measurable (d.field i) := by
    have h := htest 0 Fin.elim0 (fun k => k.elim0) Fin.elim0
    have hle := le_of_condExp_one h0 (h.mono fun x hx => by
      simpa [charGaussian, cis] using hx (fun k => k.elim0))
    have h2 : Measurable (remainder (U := ⊤) (Fin.elim0 : Fin 0 → PlaneTest) 0 ∘ d.field i) :=
      Measurable.of_comap_le (le_trans le_sup_right hle)
    have e : remainder (U := ⊤) (Fin.elim0 : Fin 0 → PlaneTest) 0 ∘ d.field i = d.field i := by
      funext x
      ext ψ
      have hreg : (regular ⊤ 0 : PlaneField) = 0 := by
        ext φ
        rw [N25_2.regular_apply (W := (⊤ : Window)) (f := (0 : ℂ → ℝ))
          (locallyIntegrableOn_const (0 : ℝ))]
        simp
      simp [remainder, hreg]
    rwa [e] at h2
  exact ⟨d.field i, hm, Filter.EventuallyEq.rfl, htest⟩

/-- 34.2/15. -/
theorem SelectedProjection (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω)
    (d : InwardSurvey p Ω Y) (hd : d.valid P) (ht : d.tests P) (j : ℕ) (t : ℝ≥0) (n i : ℕ)
    (hi : i ≤ n) (X : Ω → Fld dWin) (hXm : Measurable X) (hXe : X =ᵐ[d.law P j] d.chart j) :
    let E := {x | x ∈ d.active j ∧ x ∈ d.active i ∧ d.s j x + t < d.s i x ∧
        ∀ l ≤ n, x ∈ d.active l → d.s j x + t < d.s l x →
          d.time i x < d.time l x ∨ (d.time i x = d.time l x ∧ i ≤ l)}
    let Q := P.restrict E
    let u := fun x => (d.s i x - d.s j x).toNNReal
    let A := fun x => (d.tail j x).dom (u x)
    ProjectionTest Q (readSigma Q (d.Z i)) X 0 A := by
  intro E Q u A nn v hv a
  let mΩ : MeasurableSpace Ω := by assumption
  obtain ⟨hPprob, hlawfin⟩ := SurveyProbability hp P d hd
  have : IsProbabilityMeasure P := hPprob
  have : IsFiniteMeasure Q := by
    change IsFiniteMeasure (P.restrict E)
    infer_instance
  have : ∀ k, IsFiniteMeasure (d.law P k) := hlawfin
  have hEi : E ⊆ d.active i := fun x hx => hx.2.1
  have hEj : E ⊆ d.active j := fun x hx => hx.1
  have hQi : Q ≪ d.law P i :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono hEi le_rfl)
  have hQj : Q ≪ d.law P j :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono hEj le_rfl)
  obtain ⟨hKn, hZQ, g, hg, hge⟩ := Winner P d hd j t n i hi
  change Known (d.law P i) (observed (d.Z i)) E at hKn
  change AEMeasurable (d.Z i) Q at hZQ
  change ∀ᵐ x ∂Q, g (d.Z i x) = _ at hge
  have hvj := hd.2.2 j
  have hvi := hd.2.2 i
  obtain ⟨-, -, -, -, ⟨-, fi, hfi, hfie⟩, -, -, hpin⟩ := hvi
  obtain ⟨-, -, -, -, ⟨-, fj, hfj, hfje⟩, -, -, -⟩ := hvj
  -- measurable versions
  obtain ⟨H, hHm, hHi, htestH⟩ := field_test_version P d hd ht i
  have hHe : d.field i =ᵐ[d.law P i] H := hHi.symm
  set Z' := hZQ.mk (d.Z i) with hZ'def
  have hZ'm : Measurable Z' := hZQ.measurable_mk
  have hZ'e : d.Z i =ᵐ[Q] Z' := hZQ.ae_eq_mk
  set G := readSigma Q (d.Z i) with hGdef
  letI : MeasurableSpace Ω := mΩ
  have hGle : G ≤ mΩ := readSigma_le Q (d.Z i)
  have hZ'G : Measurable[G] Z' := measurable_readSigma_version Q hZ'm hZ'e
  have hgG : Measurable[G] fun x => g (Z' x) := hg.comp hZ'G
  set sj : Ω → ℝ := fun x => (g (Z' x)).2.2.2.1 with hsj
  set si : Ω → ℝ := fun x => (g (Z' x)).2.2.2.2 with hsi
  set Δ : Ω → ℤ := fun x => (g (Z' x)).2.2.1 with hΔ
  have hsjG : Measurable[G] sj := hgG.snd.snd.snd.fst
  have hsiG : Measurable[G] si := hgG.snd.snd.snd.snd
  have hΔG : Measurable[G] Δ := hgG.snd.snd.fst
  set Vj : Ω → Window := fun x => (fj (g (Z' x)).1).2.2.1 (⌈sj x⌉₊ : ℝ) with hVj
  set Vi : Ω → Window := fun x => (fi (Z' x)).2.2.1 (⌈si x⌉₊ : ℝ) with hVi
  have hVjG : Measurable[G] Vj :=
    @measurable_apply_nat Ω Window G _ _ ((hfj.comp hgG.fst).snd.snd.fst) _
      (Nat.measurable_ceil.comp hsjG)
  have hViG : Measurable[G] Vi :=
    @measurable_apply_nat Ω Window G _ _ ((hfi.comp hZ'G).snd.snd.fst) _
      (Nat.measurable_ceil.comp hsiG)
  -- the good set
  have hEae : ∀ᵐ x ∂Q, x ∈ E := by
    refine ae_restrict_mem₀ ?_
    obtain ⟨B, hB, hBE⟩ := hKn
    have hZi : AEMeasurable (d.Z i) (d.law P i) := (hd.2.2 i).2.1
    obtain ⟨T, hT, rfl⟩ := hB
    have h1 : NullMeasurableSet (d.Z i ⁻¹' T) (d.law P i) := hZi.nullMeasurableSet_preimage hT
    have h2 : NullMeasurableSet E (d.law P i) := h1.congr (Filter.EventuallyEq.symm
      (by filter_upwards [hBE] with x hx using propext hx))
    obtain ⟨B', hBm, hBe⟩ := h2
    have hact : NullMeasurableSet (d.active i) P := (hd.2.2 i).1
    have h3 : E =ᵐ[P] (B' ∩ d.active i : Set Ω) := by
      have h4 := (ae_restrict_iff'₀ hact).1 (show ∀ᵐ x ∂P.restrict (d.active i), (x ∈ E) = (x ∈ B')
        from hBe)
      filter_upwards [h4] with x hx
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · exact ⟨(hx (hEi h)) ▸ h, hEi h⟩
      · exact (hx h.2).symm ▸ h.1
    exact (hBm.nullMeasurableSet.inter hact).congr h3.symm
  have hchain : ∀ᵐ x ∂Q, (d.e x).chain := by
    refine (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le ?_
    exact hd.2.1.mono fun x hx => hx.1
  set good : Ω → Prop := fun x => x ∈ E ∧ (d.e x).chain ∧ sj x = d.s j x ∧ si x = d.s i x ∧
    Δ x = d.turn i x - d.turn j x ∧ Vj x = (d.e x).U (d.s j x) ∧
    Vi x = (d.e x).U (d.s i x) ∧ X x = d.chart j x ∧ H x = d.field i x ∧
    d.pin i x - d.pin j x = d.turn i x - d.turn j x with hgooddef
  have hgoodae : ∀ᵐ x ∂Q, good x := by
    have hrj := hQj.ae_le hfje
    have hri := hQi.ae_le hfie
    have hpin' : ∀ᵐ x ∂Q, x ∈ d.active j → d.pin j x - d.pin i x = d.turn j x - d.turn i x :=
      hQi.ae_le (hpin.mono fun x hx h => hx j h)
    filter_upwards [hEae, hchain, hge, hZ'e, hrj, hri, hQj.ae_le hXe, hQi.ae_le hHe, hpin']
      with x hE hc hgx hZx hrjx hrix hXx hHx hpx
    have hgx' : g (Z' x) = (d.Z j x, (d.tail j x).past t, d.turn i x - d.turn j x, d.s j x,
        d.s i x) := by rw [← hZx]; exact hgx
    have h1 : sj x = d.s j x := by rw [hsj]; simp only [hgx']
    have h2 : si x = d.s i x := by rw [hsi]; simp only [hgx']
    have h3 : Δ x = d.turn i x - d.turn j x := by rw [hΔ]; simp only [hgx']
    have hU : ∀ (k : ℕ),
        ((d.e x).record (d.time k x)).2.2.1 (⌈d.s k x⌉₊ : ℝ) = (d.e x).U (d.s k x) := by
      intro k
      show (d.e x).U (min ((d.e x).A (d.time k x)) (⌈d.s k x⌉₊ : ℝ)) = _
      rw [show (d.e x).A (d.time k x) = d.s k x from rfl, min_eq_left (Nat.le_ceil _)]
    have h4 : Vj x = (d.e x).U (d.s j x) := by
      rw [hVj]
      simp only [h1]
      rw [hgx']
      simp only
      rw [hrjx]
      exact hU j
    have h5 : Vi x = (d.e x).U (d.s i x) := by
      rw [hVi]
      simp only [h2]
      rw [← hZx, hrix]
      exact hU i
    refine ⟨hE, hc, h1, h2, h3, h4, h5, hXx, hHx.symm, ?_⟩
    have := hpx hE.1
    omega
  set N' := toMeasurable Q {x | ¬ good x} with hN'
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : Q N' = 0 := by
    rw [hN', measure_toMeasurable]
    exact ae_iff.1 hgoodae
  set S0 := N'ᶜ with hS0def
  have hS0G : MeasurableSet[G] S0 :=
    (measurableSet_readSigma_of_null Q (d.Z i) N' hN'm hN'0).compl
  have hS0good : ∀ x ∈ S0, good x := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  have hS0ae : ∀ᵐ x ∂Q, x ∈ S0 := measure_eq_zero_iff_ae_notMem.1 hN'0
  -- disk charts
  set Vj' : Ω → Window := fun x => if x ∈ S0 then Vj x else dWin with hVj'
  set Vi' : Ω → Window := fun x => if x ∈ S0 then Vi x else dWin with hVi'
  have hVj'G : Measurable[G] Vj' := Measurable.ite hS0G hVjG measurable_const
  have hVi'G : Measurable[G] Vi' := Measurable.ite hS0G hViG measurable_const
  have hchart : ∀ (e : Inward), e.chain → ∀ s : ℝ,
      IsConformalBijection (localCoord (e.f s)) D (points (e.U s)) := by
    intro e he s
    exact N24_3.disk_uniformization_local (he.2.2.2.1 s).1
  have hgw : ∀ x, GoodWindow (Vj' x) := by
    intro x
    by_cases hx : x ∈ S0
    · have h := hS0good x hx
      have e : Vj' x = (d.e x).U (d.s j x) := by
        rw [hVj']
        simp only [if_pos hx]
        exact h.2.2.2.2.2.1
      rw [e]
      exact goodWindow_of_chart (hchart _ h.2.1 _) (chain_chart _ h.2.1 _).2.2.1
    · have e : Vj' x = dWin := by
        rw [hVj']
        simp only [if_neg hx]
      rw [e]
      refine goodWindow_of_chart (f := id) ?_ rfl
      rw [points_dWin]
      exact ⟨differentiableOn_id, bijOn_id _⟩
  obtain ⟨F, w, hwG, hF, hF0, hFd0, hFm, hlr, hld, huniq⟩ :=
    @measurable_disk_chart Ω G Vj' hVj'G hgw
  have hFeq : ∀ x ∈ S0, w x = -d.s j x ∧ EqOn (localCoord ((d.e x).f (d.s j x))) (F x) D := by
    intro x hx
    have h := hS0good x hx
    have e : Vj' x = (d.e x).U (d.s j x) := by
      rw [hVj']
      simp only [if_pos hx]
      exact h.2.2.2.2.2.1
    have hc := chain_chart _ h.2.1 (d.s j x)
    obtain ⟨h1, h2⟩ := huniq x (localCoord ((d.e x).f (d.s j x))) (-d.s j x)
      (by rw [e]; exact hchart _ h.2.1 _) hc.2.2.1 hc.2.2.2
    exact ⟨h1.symm, h2⟩
  set gd : Ω → ℂ → ℝ := fun x z => p.a * (logRatio D (F x) (w x) z).im
    + p.b * (logRatio D (F x) (w x) z).re - p.σ * (logDeriv D (F x) (w x) z).im with hgd
  have hdl : ∀ x, DiskLogs (F x) (w x) := fun x =>
    diskLogs (hF x).1 (hF x).2.injOn (hF0 x) (hFd0 x)
  have hgdc : ∀ x, ContinuousOn (gd x) D := by
    intro x
    have h1 := (hdl x).ratio_diff.continuousOn
    have h2 := (hdl x).deriv_diff.continuousOn
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))
  have hgdh : ∀ x, Harmonic (points dWin) (gd x) := fun x =>
    harmonic_log_combination (hdl x).ratio_diff (hdl x).deriv_diff _ _ _
  have hgdm : ∀ z ∈ D, Measurable[G] fun x => gd x z := by
    intro z hz
    have h1 := hlr z hz
    have h2 := hld z hz
    exact ((measurable_const.mul (Complex.measurable_im.comp h1)).add
      (measurable_const.mul (Complex.measurable_re.comp h1))).sub
      (measurable_const.mul (Complex.measurable_im.comp h2))
  -- transported tests
  have htr : ∀ (x : Ω) (r : ℕ) (φ : Fin r → Test dWin), _ := fun x r φ =>
    transport_tests (F := F x) (U := Vj' x) (hF x) v φ
  have hFc : ∀ x, ContinuousOn (F x) D := fun x => (hF x).1.continuousOn
  have hFi : ∀ x, InjOn (F x) D := fun x => (hF x).2.injOn
  have hFimg : ∀ x, F x '' D = points (Vj' x) := fun x => (hF x).2.image_eq
  -- measurability of the transported functions
  have hmem : ∀ z : ℂ, MeasurableSet[G] {x | z ∈ points (Vj' x)} := by
    intro z
    have h := hVj'G (measurableSet_window_subset (isCompact_singleton (x := z)))
    simpa only [preimage_setOf_eq, singleton_subset_iff] using h
  have hinv : ∀ z : ℂ, Measurable[G] fun x => Function.invFunOn (F x) D z := by
    intro z
    have h := @N29_2.measurable_invFunOn_chart Ω G dWin F
      (fun x => by rw [points_dWin]; exact hFc x) (fun x => by rw [points_dWin]; exact hFi x)
      (fun y hy => hFm y (by rwa [points_dWin] at hy)) z
    rwa [points_dWin] at h
  have hcarry : ∀ (χ : ℂ → ℝ), Continuous χ → ∀ z,
      Measurable[G] fun x => carryTest (F x) χ z := by
    intro χ hχ z
    have e : (fun x => carryTest (F x) χ z) = fun x =>
        if z ∈ points (Vj' x) then χ (Function.invFunOn (F x) D z) else 0 := by
      funext x
      unfold carryTest
      rw [hFimg x, indicator_apply]
    rw [e]
    exact Measurable.ite (hmem z) (hχ.measurable.comp (hinv z)) measurable_const
  have hpushm : ∀ (χ : ℂ → ℝ), Continuous χ → ∀ z,
      Measurable[G] fun x => pushDensity (F x) χ z := by
    intro χ hχ z
    have hder : Measurable[G] fun x =>
        if z ∈ points (Vj' x) then deriv (Function.invFunOn (F x) D) z else 0 := by
      refine @measurable_deriv_at Ω G (fun x => Function.invFunOn (F x) D)
        (fun x => points (Vj' x)) (fun x => (Vj' x).isOpen) (fun x => ?_) z (hmem z)
        (fun m => hinv _) (hinv z)
      have h := SmallGammaGeodesics.CC.differentiableOn_leftInv
        (show IsOpen D from isOpen_ball) (hF x).1 (hFi x)
        (fun y hy => (hFi x).leftInvOn_invFunOn hy)
      rwa [hFimg x] at h
    have e : (fun x => pushDensity (F x) χ z) = fun x =>
        ‖if z ∈ points (Vj' x) then deriv (Function.invFunOn (F x) D) z else 0‖ ^ 2 *
          (if z ∈ points (Vj' x) then χ (Function.invFunOn (F x) D z) else 0) := by
      funext x
      unfold pushDensity
      rw [hFimg x, indicator_apply]
      split_ifs with h
      · rfl
      · simp
    rw [e]
    exact ((measurable_norm.comp hder).pow_const 2).mul
      (Measurable.ite (hmem z) (hχ.measurable.comp (hinv z)) measurable_const)
  -- the cells
  set cell : Finset (ℚ × ℚ × ℚ) → Set Ω := fun c =>
    S0 ∩ {x | ballUnion c ⊆ points (Vi' x)} ∩ {x | ∀ k, F x '' tsupport (v k) ⊆ ballUnion c}
    with hcell
  have hvD : ∀ k, tsupport (v k : ℂ → ℝ) ⊆ D := fun k => points_dWin ▸ (v k).tsupport_subset
  have hcellG : ∀ c, MeasurableSet[G] (cell c) := by
    intro c
    refine MeasurableSet.inter (MeasurableSet.inter hS0G ?_) ?_
    · exact hVi'G (measurableSet_window_subset (isCompact_ballUnion c))
    · rw [show {x | ∀ k, F x '' tsupport (v k) ⊆ ballUnion c}
          = ⋂ k, {x | F x '' tsupport (v k) ⊆ ballUnion c} by
        ext x; simp only [mem_setOf_eq, mem_iInter]]
      exact MeasurableSet.iInter fun k =>
        measurableSet_image_subset (hvD k) (isCompact_ballUnion c).isClosed hFc hFm
  set c0 : ℂ := charGaussian 0 (∑ k, (a k)^2) with hc0
  -- the observation
  set R : Ω → Test dWin → ℝ := fun x φ => remainder v 0 (X x) φ with hRdef
  have happ : ∀ φ : Test dWin, Measurable fun h : Fld dWin => h φ := fun φ =>
    (measurable_pi_apply φ).comp (comap_measurable (fun (h : Fld dWin) ψ => h ψ))
  have hreg0 : (regular dWin 0 : Fld dWin) = 0 := by
    ext φ
    rw [N25_2.regular_apply (W := dWin) (f := (0 : ℂ → ℝ))
      (locallyIntegrableOn_const (0 : ℝ))]
    simp
  have hcoef : ∀ (h : Fld dWin) (k : Fin nn), coefficients v 0 h k = h (dirTest (v k)) := by
    intro h k
    unfold coefficients
    rw [hreg0, sub_zero]
  have hrem : ∀ (h : Fld dWin) (φ : Test dWin), remainder v 0 h φ
      = h φ - ∑ k, h (dirTest (v k)) * ∫ z, v k z * φ z := by
    intro h φ
    unfold remainder
    have e : ∀ k, regular dWin (v k) φ = ∫ z, v k z * φ z := fun k =>
      N25_2.regular_apply ((v k).contDiff.continuous.locallyIntegrable.locallyIntegrableOn _) φ
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, hcoef, e]
  have hRm : Measurable R := by
    refine measurable_family mΩ fun φ => ?_
    simp only [hRdef, hrem]
    exact ((happ φ).comp hXm).sub (Finset.univ.measurable_sum fun k _ =>
      ((happ (dirTest (v k))).comp hXm).mul_const _)
  obtain ⟨Yf, hYf⟩ : ∃ Yf : Ω → ℂ,
      Yf = fun x => cis (∑ k, a k * coefficients v 0 (X x) k) := ⟨_, rfl⟩
  have hYm : Measurable Yf := by
    have e : Yf = fun x => cis (∑ k, a k * X x (dirTest (v k))) := by
      funext x
      simp only [hYf, hcoef]
    rw [e]
    exact continuous_cis.measurable.comp (Finset.univ.measurable_sum fun k _ =>
      measurable_const.mul ((happ (dirTest (v k))).comp hXm))
  have hYi : Integrable Yf Q :=
    Integrable.of_bound hYm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      simp [hYf, cis, Complex.norm_exp])
  have hcells : ∀ c, ∀ᵐ x ∂Q, x ∈ cell c →
      condExp (G ⊔ MeasurableSpace.comap R inferInstance) Q Yf x = c0 := by
    intro c
    refine condExp_of_cylinders hGle hRm hYi (hcellG c) c0 fun B hB s T hT => ?_
    set r := s.card with hrdef
    set φ : Fin r → Test dWin := fun l => (s.equivFin.symm l : Test dWin) with hφ
    set T' : Set (Fin r → ℝ) := (fun (b : Fin r → ℝ) (ψ : s) => b (s.equivFin ψ)) ⁻¹' T
      with hT'
    have hT'm : MeasurableSet T' := by
      have h : Measurable fun (b : Fin r → ℝ) (ψ : s) => b (s.equivFin ψ) :=
        Measurable.of_eval fun ψ => measurable_pi_apply _
      exact h hT
    have hRT : (fun y (ψ : s) => R y ψ) ⁻¹' T = (fun y l => R y (φ l)) ⁻¹' T' := by
      ext y
      simp only [hT', mem_preimage, hφ, Equiv.symm_apply_apply]
    rw [hRT]
    have hφD : ∀ l, tsupport (φ l : ℂ → ℝ) ⊆ D := fun l => points_dWin ▸ (φ l).tsupport_subset
    set EN : ℕ → Set Ω := fun N => {x | ∀ l, F x '' tsupport (φ l) ⊆ closedBall 0 N} with hEN
    have hENG : ∀ N, MeasurableSet[G] (EN N) := by
      intro N
      rw [show EN N = ⋂ l, {x | F x '' tsupport (φ l) ⊆ closedBall 0 N} by
        ext x; simp only [hEN, mem_setOf_eq, mem_iInter]]
      exact MeasurableSet.iInter fun l =>
        measurableSet_image_subset (hφD l) isClosed_closedBall hFc hFm
    have hENmono : Monotone EN := fun M N hMN x hx l =>
      (hx l).trans (closedBall_subset_closedBall (by exact_mod_cast hMN))
    have hENu : ⋃ N, EN N = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      have h1 : ∀ l, ∃ C : ℝ, F x '' tsupport (φ l) ⊆ closedBall 0 C := fun l =>
        ((φ l).hasCompactSupport.isCompact.image_of_continuousOn
          ((hFc x).mono (hφD l))).isBounded.subset_closedBall 0
      choose C hC using h1
      obtain ⟨N, hN⟩ := exists_nat_ge (∑ l, |C l|)
      refine ⟨N, fun l => (hC l).trans (closedBall_subset_closedBall ?_)⟩
      exact (le_abs_self _).trans ((Finset.single_le_sum (fun m _ => abs_nonneg (C m))
        (Finset.mem_univ l)).trans hN)
    set base := (B ∩ cell c) ∩ (fun y l => R y (φ l)) ⁻¹' T' with hbase
    have hbm : MeasurableSet base :=
      ((hGle _ hB).inter (hGle _ (hcellG c))).inter
        ((measurable_family mΩ fun l => (measurable_pi_apply (φ l)).comp hRm) hT'm)
    have hfinal : ∀ N, ∫ x in base ∩ EN N, Yf x ∂Q = c0 * (Q.real (base ∩ EN N) : ℂ) := by
      intro N
      set K : TopologicalSpace.Compacts ℂ :=
        ⟨closedBall 0 N ∪ ballUnion c, (isCompact_closedBall _ _).union (isCompact_ballUnion c)⟩
        with hKdef
      have hKU : (K : Set ℂ) ⊆ (⊤ : Window) := fun _ _ => mem_univ _
      -- codes
      have hwc : ∀ k, ∃ T : Ω → 𝓓^{⊤}_{K}(ℂ, ℝ), Measurable[G] T ∧
          ∀ x (f : 𝓓^{⊤}_{K}(ℂ, ℝ)), (∀ z, carryTest (F x) (v k) z = f z) → T x = f :=
        fun k => @N4_6TestCode.exists_supported_test_code Ω G K (fun x => carryTest (F x) (v k))
          (hcarry _ (v k).contDiff.continuous)
      have hxc : ∀ k, ∃ T : Ω → 𝓓^{⊤}_{K}(ℂ, ℝ), Measurable[G] T ∧
          ∀ x (f : 𝓓^{⊤}_{K}(ℂ, ℝ)), (∀ z, pushDensity (F x) (negLap (v k)) z = f z) → T x = f :=
        fun k => by
          have hc : Continuous (negLap (v k)) := by
            have h : negLap (v k) = ⇑(dirTest (v k)) :=
              funext fun z => (N24_1.dirTest_apply (v k) z).symm
            rw [h]
            exact (dirTest (v k)).contDiff.continuous
          exact @N4_6TestCode.exists_supported_test_code Ω G K
            (fun x => pushDensity (F x) (negLap (v k))) (hpushm _ hc)
      have hpc : ∀ l, ∃ T : Ω → 𝓓^{⊤}_{K}(ℂ, ℝ), Measurable[G] T ∧
          ∀ x (f : 𝓓^{⊤}_{K}(ℂ, ℝ)), (∀ z, pushDensity (F x) (φ l) z = f z) → T x = f :=
        fun l => @N4_6TestCode.exists_supported_test_code Ω G K (fun x => pushDensity (F x) (φ l))
          (hpushm _ (φ l).contDiff.continuous)
      choose vc hvcm hvc using hwc
      choose xc hxcm hxc using hxc
      choose pc hpcm hpc using hpc
      set bv : Ω → Fin r → ℝ := fun x l => (Δ x : ℝ) * p.r * mass (φ l) + ∫ z, gd x z * φ l z
        with hbv
      have hbvm : Measurable[G] bv := by
        refine measurable_family G fun l => ?_
        refine ((((measurable_from_top (f := fun m : ℤ => (m : ℝ))).comp hΔG).mul_const
          p.r).mul_const _).add ?_
        have hprod : ∀ x, Continuous fun z => gd x z * φ l z := by
          intro x
          refine continuous_of_tsupport fun z hz => ?_
          have hzD : z ∈ D := hφD l (tsupport_mul_subset_right hz)
          exact ((hgdc x).continuousAt (isOpen_ball.mem_nhds hzD)).mul
            (φ l).contDiff.continuous.continuousAt
        refine measurable_integral_family G hprod fun z => ?_
        by_cases hz : z ∈ D
        · exact (hgdm z hz).mul_const _
        · have e : φ l z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hφD l h)
          simp only [e, mul_zero]
          exact measurable_const
      set S := B ∩ cell c ∩ EN N with hSdef
      have hSG : MeasurableSet[G] S := (MeasurableSet.inter hB (hcellG c)).inter (hENG N)
      set Rr : Ω → PlaneField → PlaneField := fun x h =>
        h - ∑ k, h (TestFunction.ofSupportedIn hKU (xc k x)) • regular ⊤ (vc k x : ℂ → ℝ) with hRr
      -- codes on the cell
      have hcode : ∀ x ∈ S, ∃ (wt ξt : Fin nn → PlaneTest) (ψt : Fin r → PlaneTest),
          OrthonormalTests wt ∧
          (∀ k, ξt k = dirTest (wt k)) ∧
          (∀ k, tsupport (wt k : ℂ → ℝ) ⊆ (d.e x).survivor (d.time i x)) ∧
          (∀ k, (vc k x : ℂ → ℝ) = wt k) ∧
          (∀ k, TestFunction.ofSupportedIn hKU (xc k x) = ξt k) ∧
          (∀ l, TestFunction.ofSupportedIn hKU (pc l x) = ψt l) ∧
          (∀ k l, (∫ z, wt k z * ψt l z) = ∫ z, v k z * φ l z) ∧
          (∀ k, mass (ξt k) = 0) ∧ (∀ l, mass (ψt l) = mass (φ l)) ∧
          (∀ (h : PlaneField) l, pullAdd dWin (F x) (gd x) h (φ l)
            = h (ψt l) + ∫ z, gd x z * φ l z) ∧
          (∀ (h : PlaneField) k, pullAdd dWin (F x) (gd x) h (dirTest (v k))
            = h (ξt k) + ∫ z, gd x z * dirTest (v k) z) := by
        intro x hx
        obtain ⟨⟨-, ⟨⟨hxS0, hLV⟩, hsupp⟩⟩, hxN⟩ := hx
        obtain ⟨wt, ξt, ψt, hwv, hξv, hψv, hξw, hws, hξs, hψs, hdp, hξm, hψm, hpφ, hpv, hwψ⟩ :=
          htr x r φ
        have hsub : ∀ k, F x '' tsupport (v k) ⊆ (K : Set ℂ) := fun k =>
          (hsupp k).trans subset_union_right
        have hsubφ : ∀ l, F x '' tsupport (φ l) ⊆ (K : Set ℂ) := fun l =>
          (hxN l).trans subset_union_left
        have mk : ∀ (f : PlaneTest), tsupport (f : ℂ → ℝ) ⊆ K →
            ∃ f' : 𝓓^{⊤}_{K}(ℂ, ℝ), (∀ z, f' z = f z) ∧
              TestFunction.ofSupportedIn hKU f' = f := by
          intro f hf
          refine ⟨ContDiffMapSupportedIn.of_support_subset f.contDiff
            ((subset_tsupport _).trans hf), fun z => rfl, ?_⟩
          ext z
          rfl
        refine ⟨wt, ξt, ψt, ?_, hξw, ?_, ?_, ?_, ?_, hwψ, hξm, hψm,
          fun h l => hpφ _ (hgdc x) h l, fun h k => hpv _ (hgdc x) h k⟩
        · intro k l
          change dirPair univ (wt k) (wt l) = _
          rw [hdp]
          exact hv k l
        · intro k
          have h := hS0good x hxS0
          have e : Vi' x = (d.e x).U (d.s i x) := by
            rw [hVi']
            simp only [if_pos hxS0]
            exact h.2.2.2.2.2.2.1
          have h1 : (d.e x).survivor (d.time i x) = points (Vi' x) := by
            rw [e]; rfl
          rw [h1]
          exact (hws k).trans ((hsupp k).trans hLV)
        · intro k
          obtain ⟨f', hf', -⟩ := mk (wt k) ((hws k).trans (hsub k))
          have := hvc k x f' fun z => by rw [hf', hwv k]
          rw [this]
          exact funext hf'
        · intro k
          obtain ⟨f', hf', hf2⟩ := mk (ξt k) ((hξs k).trans (hsub k))
          have := hxc k x f' fun z => by rw [hf', hξv k]
          rw [this, hf2]
        · intro l
          obtain ⟨f', hf', hf2⟩ := mk (ψt l) ((hψs l).trans (hsubφ l))
          have := hpc l x f' fun z => by rw [hf', hψv l]
          rw [this, hf2]
      have hRrS : ∀ x ∈ S, ∀ (h : PlaneField) (ψ : PlaneTest), Rr x h ψ
          = h ψ - ∑ k, h (TestFunction.ofSupportedIn hKU (xc k x)) * ∫ z, vc k x z * ψ z := by
        intro x _ h ψ
        have e : ∀ k, regular ⊤ (vc k x : ℂ → ℝ) ψ = ∫ z, vc k x z * ψ z := fun k =>
          N25_2.regular_apply
            ((vc k x).contDiff.continuous.locallyIntegrable.locallyIntegrableOn _) ψ
        simp only [hRr, sub_apply, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, smul_eq_mul, e]
      have hfix : ∀ x ∈ S, ∀ᵐ y ∂Q, y ∈ S →
          condExp (G ⊔ MeasurableSpace.comap (fun z => Rr x (H z)) inferInstance) Q
            (fun z => cis (∑ k, (-a k) * H z (TestFunction.ofSupportedIn hKU (xc k x)))) y
          = c0 := by
        intro x hx
        by_cases hQS : Q S = 0
        · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hQS] with y hy h
          exact absurd h hy
        obtain ⟨wt, ξt, ψt, hw, hξw, hsurv, hvw, hxw, -, -, -, -, -, -⟩ := hcode x hx
        set ν := d.law P i with hν
        have htest := htestH nn wt hw (fun k => -a k)
        set Rw : Ω → PlaneTest → ℝ := fun z ψ => remainder wt 0 (H z) ψ with hRw
        set YH : Ω → ℂ := fun z => cis (∑ k, (-a k) * H z (ξt k)) with hYH
        have hreg0' : (regular ⊤ 0 : PlaneField) = 0 := by
          ext ψ
          rw [N25_2.regular_apply (W := (⊤ : Window)) (f := (0 : ℂ → ℝ))
            (locallyIntegrableOn_const (0 : ℝ))]
          simp
        have hcoef' : ∀ (h : PlaneField) k, coefficients wt 0 h k = h (ξt k) := by
          intro h k
          unfold coefficients
          rw [hreg0', sub_zero, hξw]
        have happ' : ∀ ψ : PlaneTest, Measurable fun h : PlaneField => h ψ := fun ψ =>
          (measurable_pi_apply ψ).comp (comap_measurable (fun (h : PlaneField) χ => h χ))
        have hRwv : Rw = fun z => (Rr x (H z) : PlaneTest → ℝ) := by
          funext z ψ
          have e : ∀ k, regular ⊤ (wt k : ℂ → ℝ) ψ = regular ⊤ (vc k x : ℂ → ℝ) ψ :=
            fun k => by rw [hvw]
          simp only [hRw, hRr, remainder, sub_apply, FunLike.coe_sum, Finset.sum_apply,
            smul_apply, smul_eq_mul, hcoef', hxw, e]
        have hRwm : Measurable Rw := by
          refine measurable_family mΩ fun ψ => ?_
          have e : (fun z => Rw z ψ) = fun z => H z ψ -
              ∑ k, H z (ξt k) * regular ⊤ (wt k : ℂ → ℝ) ψ := by
            funext z
            simp only [hRw, remainder, sub_apply, FunLike.coe_sum, Finset.sum_apply,
              smul_apply, smul_eq_mul, hcoef']
          rw [e]
          exact ((happ' ψ).comp hHm).sub (Finset.univ.measurable_sum fun k _ =>
            ((happ' (ξt k)).comp hHm).mul_const _)
        have hYHm : Measurable YH := continuous_cis.measurable.comp
          (Finset.univ.measurable_sum fun k _ => measurable_const.mul ((happ' (ξt k)).comp hHm))
        have hYHi : Integrable YH ν :=
          Integrable.of_bound hYHm.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
            simp [hYH, cis, Complex.norm_exp])
        -- the known set
        obtain ⟨Bk, hBk, hBE⟩ := hKn
        obtain ⟨Tk, hTk, rfl⟩ := hBk
        have hZi : AEMeasurable (d.Z i) ν := (hd.2.2 i).2.1
        set C := hZi.mk (d.Z i) ⁻¹' Tk with hCdef
        have hCE : C =ᵐ[ν] E := by
          filter_upwards [hBE, hZi.ae_eq_mk] with z h1 h2
          refine propext ?_
          change hZi.mk (d.Z i) z ∈ Tk ↔ z ∈ E
          rw [← h2]
          exact h1.symm
        have hCG : MeasurableSet[readSigma ν (d.Z i)] C :=
          measurable_readSigma_version ν hZi.measurable_mk hZi.ae_eq_mk hTk
        have hνC : ν.restrict C = Q := by
          rw [Measure.restrict_congr_set hCE]
          have hact : NullMeasurableSet (d.active i) P := (hd.2.2 i).1
          have hEn : NullMeasurableSet E ν := ⟨C, hZi.measurable_mk hTk, hCE.symm⟩
          change (P.restrict (d.active i)).restrict E = P.restrict E
          rw [Measure.restrict_restrict₀ hEn, inter_eq_left.2 hEi]
        have hcr := cond_restrict ν (d.Z i) C hCG Rw hRwm hYHi
        rw [hνC] at hcr
        -- the test on law i
        have hfae : H =ᵐ[ν] H := Filter.EventuallyEq.rfl
        have hRae : Rw =ᵐ[ν] Rw := Filter.EventuallyEq.rfl
        have hYae : (fun z => cis (∑ k, (-a k) * coefficients wt 0 (H z) k))
            =ᵐ[ν] YH := by
          filter_upwards [hfae] with z hz
          simp only [hYH, hz, hcoef']
        have htest' : ∀ᵐ z ∂ν, (∀ k, tsupport (wt k) ⊆ (d.e z).survivor (d.time i z)) →
            condExp (readSigma ν (d.Z i) ⊔ MeasurableSpace.comap Rw inferInstance) ν
              (fun z => cis (∑ k, (-a k) * coefficients wt 0 (H z) k)) z
              = charGaussian 0 (∑ k, (-a k)^2) := by
          have e : observed (remainder wt 0 ∘ H)
              = MeasurableSpace.comap Rw inferInstance := by
            unfold observed
            change MeasurableSpace.comap (remainder wt 0 ∘ H)
              (MeasurableSpace.comap (fun (h : PlaneField) χ => h χ) MeasurableSpace.pi) = _
            rw [MeasurableSpace.comap_comp]
            rfl
          rw [← e]
          exact htest
        have hc' : charGaussian 0 (∑ k, (-a k)^2) = c0 := by
          rw [hc0]
          simp only [neg_sq]
        have hsurvS : ∀ᵐ y ∂Q, y ∈ S → ∀ k, tsupport (wt k : ℂ → ℝ)
            ⊆ (d.e y).survivor (d.time i y) := by
          refine Eventually.of_forall fun y hy k => ?_
          obtain ⟨⟨-, ⟨⟨hyS0, hLV⟩, -⟩⟩, -⟩ := hy
          have h := hS0good y hyS0
          have e : Vi' y = (d.e y).U (d.s i y) := by
            rw [hVi']
            simp only [if_pos hyS0]
            exact h.2.2.2.2.2.2.1
          have h1 : (d.e y).survivor (d.time i y) = points (Vi' y) := by
            rw [e]; rfl
          rw [h1]
          obtain ⟨⟨-, ⟨⟨hxS0, -⟩, hsuppx⟩⟩, -⟩ := hx
          obtain ⟨wt', -, -, -, -, -, hws', -⟩ := htr x r φ
          have hwt : (wt k : ℂ → ℝ) = carryTest (F x) (v k) := by
            have h1 := hvw k
            obtain ⟨wt2, ξt2, ψt2, hwv2, -⟩ := htr x r φ
            have hsub2 : tsupport (wt2 k : ℂ → ℝ) ⊆ (K : Set ℂ) := by
              obtain ⟨wt3, ξt3, ψt3, hwv3, -, -, -, hws3, -⟩ := htr x r φ
              have e3 : (wt2 k : ℂ → ℝ) = wt3 k := by rw [hwv2, hwv3]
              rw [e3]
              exact (hws3 k).trans ((hsuppx k).trans subset_union_right)
            have h2 := hvc k x (ContDiffMapSupportedIn.of_support_subset (wt2 k).contDiff
              ((subset_tsupport _).trans hsub2)) fun z => by
                change _ = wt2 k z
                rw [hwv2]
            rw [← h1, h2]
            exact hwv2 k
          have hsupp_wt : tsupport (wt k : ℂ → ℝ) ⊆ ballUnion c := by
            obtain ⟨wt4, ξt4, ψt4, hwv4, -, -, -, hws4, -⟩ := htr x r φ
            have e4 : (wt k : ℂ → ℝ) = wt4 k := by rw [hwt, hwv4]
            rw [e4]
            exact (hws4 k).trans (hsuppx k)
          exact hsupp_wt.trans hLV
        -- transfer
        have hRiQ : ∀ᵐ y ∂Q, y ∈ S → condExp (readSigma ν (d.Z i) ⊔
            MeasurableSpace.comap Rw inferInstance) ν YH y = c0 := by
          have hνS : ∀ᵐ y ∂ν, y ∈ E → y ∈ S →
              ∀ k, tsupport (wt k : ℂ → ℝ) ⊆ (d.e y).survivor (d.time i y) := by
            have h := hsurvS
            rw [← hνC] at h
            have h' := (ae_restrict_iff'₀ (hZi.measurable_mk hTk).nullMeasurableSet).1 h
            filter_upwards [h', hCE] with y hy hyC hyE hyS
            have : y ∈ C := by
              have := hyC
              exact this.symm ▸ hyE
            exact hy this hyS
          have hRwM : MeasurableSpace.comap Rw inferInstance ≤ ‹MeasurableSpace Ω› :=
            hRwm.comap_le
          have hQS' : ¬ ∀ᵐ y ∂Q, y ∉ S := fun h => hQS (measure_eq_zero_iff_ae_notMem.2 h)
          have hcne : c0 ≠ 0 := Complex.exp_ne_zero _
          have hJle : readSigma ν (d.Z i) ⊔ MeasurableSpace.comap Rw inferInstance
              ≤ ‹MeasurableSpace Ω› := by
            by_contra hle
            refine hQS' ?_
            have h1 := hQi.ae_le htest'
            have h2 := hQi.ae_le hνS
            filter_upwards [h1, h2, hEae] with y hy1 hy2 hyE hyS
            have h3 := hy1 (hy2 hyE hyS)
            rw [condExp_of_not_le hle, hc'] at h3
            exact hcne h3.symm
          have hRiM : MeasurableSpace.comap Rw inferInstance ≤ ‹MeasurableSpace Ω› :=
            le_sup_right.trans hJle
          have hJ : readSigma ν (d.Z i) ⊔ MeasurableSpace.comap Rw inferInstance
              = readSigma ν (d.Z i) ⊔ MeasurableSpace.comap Rw inferInstance :=
            le_antisymm
              (join_le_of_ae _ ν (measurableSet_readSigma_of_null ν (d.Z i)) hRae.symm hRwM hRiM)
              (join_le_of_ae _ ν (measurableSet_readSigma_of_null ν (d.Z i)) hRae hRiM hRwM)
          rw [hJ] at htest'
          have h1 := hQi.ae_le htest'
          have h2 := hQi.ae_le hνS
          have h3 := hQi.ae_le (condExp_congr_ae (m := readSigma ν (d.Z i) ⊔
            MeasurableSpace.comap Rw inferInstance) hYae)
          filter_upwards [h1, h2, h3, hEae] with y hy1 hy2 hy3 hyE hyS
          rw [← hy3, hy1 (hy2 hyE hyS), hc']
        have e1 : (fun z => Rr x (H z) : Ω → PlaneField) = fun z => Rr x (H z) := rfl
        have e2 : MeasurableSpace.comap (fun z => Rr x (H z)) inferInstance
            = MeasurableSpace.comap Rw inferInstance := by
          change MeasurableSpace.comap (fun z => Rr x (H z))
              (MeasurableSpace.comap (fun (h : PlaneField) χ => h χ) MeasurableSpace.pi) = _
          rw [MeasurableSpace.comap_comp, hRwv]
          rfl
        have e3 : (fun z => cis (∑ k, (-a k) * H z (TestFunction.ofSupportedIn hKU (xc k x))))
            = YH := by
          funext z
          simp only [hYH, hxw]
        rw [e2, e3]
        filter_upwards [hcr, hRiQ] with y hy1 hy2 hyS
        exact hy1.trans (hy2 hyS)
      have hrt := random_test hGle Q (U := (⊤ : Window)) (K := K) hKU (h := H) hHm
        (fun x k => vc k x) (fun x k => xc k x) (fun x l => pc l x)
        (measurable_family G hvcm)
        (measurable_family G hxcm)
        (measurable_family G hpcm)
        bv hbvm hSG (fun k => -a k) c0 Rr hRrS hfix hT'm
      have hpt : ∀ x ∈ S, (∀ l, testW hKU H bv
            ((fun k => vc k x), (fun k => xc k x), (fun l => pc l x)) x l = R x (φ l)) ∧
          testY hKU H (fun k => -a k)
            ((fun k => vc k x), (fun k => xc k x), (fun l => pc l x)) x = Yf x := by
        intro x hx
        obtain ⟨wt, ξt, ψt, -, -, -, hvw, hxw, hpw, hwψ, hξm, hψm, hpφ, hpv⟩ := hcode x hx
        obtain ⟨⟨-, ⟨⟨hxS0, -⟩, -⟩⟩, -⟩ := hx
        have h := hS0good x hxS0
        obtain ⟨-, hc, -, -, hΔx, -, -, hXx, hHx, hpx⟩ := h
        obtain ⟨hwx, hEq⟩ := hFeq x hxS0
        -- the chart on the good set
        have hXF : X x = pullAdd dWin (F x) (gd x) (-(d.field j x)) := by
          rw [hXx]
          unfold InwardSurvey.chart Inward.diskField
          refine N4_6FieldRead.pullAdd_congr_on _ (by rwa [points_dWin]) ?_
          intro z hz
          rw [points_dWin] at hz
          have hc2 := chain_chart _ hc (d.s j x)
          have hdl2 := diskLogs hc2.1 hc2.2.1 hc2.2.2.1
            (v := -d.s j x) hc2.2.2.2
          obtain ⟨hl, hdd⟩ := diskLogs_congr hdl2 (hdl x) hEq hwx.symm z hz
          simp only [hgd, hl, hdd]
        have hfj' : ∀ χ : PlaneTest,
            (-(d.field j x)) χ = -(H x χ) + (Δ x : ℝ) * p.r * mass χ := by
          intro χ
          have h1 : (d.pin j x : ℝ) = d.pin i x - Δ x := by
            exact_mod_cast (show d.pin j x = d.pin i x - Δ x by omega)
          rw [neg_apply, hHx]
          unfold InwardSurvey.field
          rw [N21_2.shift_apply, N21_2.shift_apply, h1]
          ring
        have hgv : ∀ k, (∫ z, gd x z * dirTest (v k) z) = 0 := by
          intro k
          rw [← N25_2.regular_apply (W := dWin) (f := gd x)
            ((points_dWin ▸ hgdc x : ContinuousOn (gd x) (points dWin)).locallyIntegrableOn
              dWin.isOpen.measurableSet)]
          exact N33_2.integral_harmonic_dirTest (hgdh x) (v k)
        have hXv : ∀ k, X x (dirTest (v k)) = -(H x (ξt k)) := by
          intro k
          rw [hXF, hpv, hgv, add_zero, hfj', hξm, mul_zero, add_zero]
        have hXφ : ∀ l, X x (φ l) = -(H x (ψt l)) + bv x l := by
          intro l
          rw [hXF, hpφ, hfj', hψm, hbv]
          ring
        constructor
        · intro l
          have e1 : R x (φ l) = X x (φ l) - ∑ k, X x (dirTest (v k)) * ∫ z, v k z * φ l z :=
            hrem _ _
          have hpz : ∀ (l : Fin r) (z : ℂ), pc l x z = ψt l z := fun l z => by
            rw [← hpw l]
            rfl
          rw [e1, hXφ]
          unfold testW testEval
          simp only [hxw, hpw, hvw, hpz, hwψ, hXv, neg_mul, Finset.sum_neg_distrib]
          ring
        · unfold testY testEval
          simp only [hYf, hcoef, hXv, hxw, neg_mul, mul_neg]
      have hset : S ∩ (fun y => testW hKU H bv
            ((fun k => vc k y), (fun k => xc k y), (fun l => pc l y)) y) ⁻¹' T'
          = base ∩ EN N := by
        ext y
        simp only [hbase, hSdef, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨hy, hyT⟩
          have e := funext (hpt y hy).1
          rw [e] at hyT
          exact ⟨⟨hy.1, hyT⟩, hy.2⟩
        · rintro ⟨⟨hy, hyT⟩, hyN⟩
          refine ⟨⟨hy, hyN⟩, ?_⟩
          rw [funext (hpt y ⟨hy, hyN⟩).1]
          exact hyT
      rw [hset] at hrt
      rw [← hrt]
      refine setIntegral_congr_fun (hbm.inter (hGle _ (hENG N))) fun y hy => ?_
      have hyS : y ∈ S := ⟨hy.1.1, hy.2⟩
      exact (hpt y hyS).2.symm
    -- pass to the limit in N
    have hmono : Monotone fun N => base ∩ EN N := fun M N hMN =>
      inter_subset_inter_right _ (hENmono hMN)
    have hUn : ⋃ N, base ∩ EN N = base := by
      rw [← inter_iUnion, hENu, inter_univ]
    have h1 : Tendsto (fun N => ∫ x in base ∩ EN N, Yf x ∂Q) atTop (𝓝 (∫ x in base, Yf x ∂Q)) := by
      have h := tendsto_setIntegral_of_monotone (μ := Q) (f := Yf)
        (fun N => hbm.inter (hGle _ (hENG N))) hmono hYi.integrableOn
      rwa [hUn] at h
    have h2 : Tendsto (fun N => c0 * (Q.real (base ∩ EN N) : ℂ)) atTop
        (𝓝 (c0 * (Q.real base : ℂ))) := by
      have h := tendsto_measure_iUnion_atTop (μ := Q) hmono
      rw [hUn] at h
      have h' := (ENNReal.tendsto_toReal (measure_ne_top Q base)).comp h
      exact ((Complex.continuous_ofReal.tendsto _).comp h').const_mul c0
    exact tendsto_nhds_unique h1 (h2.congr fun N => (hfinal N).symm)
  -- cover
  have hJ : G ⊔ observed (remainder v 0 ∘ X) = G ⊔ MeasurableSpace.comap R inferInstance := by
    unfold observed
    change G ⊔ MeasurableSpace.comap (remainder v 0 ∘ X)
      (MeasurableSpace.comap (fun (h : Fld dWin) χ => h χ) MeasurableSpace.pi) = _
    rw [MeasurableSpace.comap_comp]
    rfl
  change ∀ᵐ x ∂Q, (∀ i, tsupport (v i) ⊆ A x) →
    condExp (G ⊔ observed (remainder v 0 ∘ X)) Q
      (fun x => cis (∑ k, a k * coefficients v 0 (X x) k)) x = c0
  filter_upwards [ae_all_iff.2 hcells, hS0ae] with x hx hxS0
  intro hsupp
  have h := hS0good x hxS0
  obtain ⟨hE, hc, -, -, -, hVjx, hVix, -, -, -⟩ := h
  have hu : d.s j x + (u x : ℝ) = d.s i x := by
    have h1 : 0 ≤ d.s i x - d.s j x := by
      have := hE.2.2.1
      have := t.coe_nonneg
      linarith
    change d.s j x + ((d.s i x - d.s j x).toNNReal : ℝ) = d.s i x
    rw [Real.coe_toNNReal _ h1]
    ring
  have hcomp := (Compose (d.e x) hc (d.s j x) (u x) (d.turn j x)).2
  rw [hu] at hcomp
  have hAD : A x ⊆ D := by
    rintro z ⟨y, hy0, hym, -⟩
    rw [← hy0]
    exact hym ⟨le_rfl, NNReal.coe_nonneg _⟩
  have hEq := (hFeq x hxS0).2
  have hFsub : ∀ k, F x '' tsupport (v k) ⊆ points (Vi x) := by
    intro k
    rw [hVix, ← hcomp]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hsupp k hz, hEq (hvD k hz)⟩
  have hKc : IsCompact (⋃ k, F x '' tsupport (v k)) := isCompact_iUnion fun k =>
    (v k).hasCompactSupport.isCompact.image_of_continuousOn ((hFc x).mono (hvD k))
  obtain ⟨c, hc1, hc2⟩ := exists_ballUnion hKc (Vi x).isOpen (iUnion_subset hFsub)
  have hxc : x ∈ cell c := by
    refine ⟨⟨hxS0, ?_⟩, fun k => (subset_iUnion (fun k => F x '' tsupport (v k)) k).trans hc1⟩
    change ballUnion c ⊆ points (Vi' x)
    have e : Vi' x = Vi x := by
      rw [hVi']
      simp only [if_pos hxS0]
    rw [e]
    exact hc2
  rw [hJ, ← hYf]
  exact hx c hxc

end IGBlueprint.Lib.N34_2
