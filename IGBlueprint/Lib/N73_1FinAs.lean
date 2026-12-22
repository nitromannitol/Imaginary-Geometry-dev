import IGBlueprint.Lib.N73_1FinMix
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Asymptotic domination of a sequence of laws on a metric space by one fixed
law, tested on continuous functions. It gives tightness on a given carrier and
absolute continuity of weak limits. It follows from domination of nearby random
points. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N73_1Fin

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem mul_small {c x δ : ℝ≥0∞} (h : x ≤ δ / (c + 1)) : c * x ≤ δ :=
  calc c * x ≤ (c + 1) * (δ / (c + 1)) := mul_le_mul' le_self_add h
    _ ≤ δ := ENNReal.mul_div_le

/-- Up to small mass, continuous tests of the sequence are eventually bounded by
a multiple of the test under the fixed law. -/
def AsDom (H : ℕ → Measure X) (Γ : Measure X) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ g : X → ℝ≥0∞, Continuous g → (∀ x, g x ≤ 1) →
    ∀ᶠ n in atTop, ∫⁻ x, g x ∂H n ≤ c * ∫⁻ x, g x ∂Γ + ε

/-- One law is carried by compact subsets of `A`. -/
def TightIn (μ : Measure X) (A : Set X) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ L ⊆ A, IsCompact L ∧ μ Lᶜ ≤ ε

/-- A bump which vanishes on `K` and is one at distance at least `δ`. -/
def bump (K : Set X) (δ : ℝ≥0∞) (x : X) : ℝ≥0∞ := min 1 (infEDist x K / δ)

omit [MeasurableSpace X] [BorelSpace X] in
theorem continuous_bump (K : Set X) {δ : ℝ≥0∞} (hδ : δ ≠ 0) : Continuous (bump K δ) :=
  continuous_const.min ((ENNReal.continuous_div_const _ hδ).comp continuous_infEDist)

omit [MeasurableSpace X] [BorelSpace X] in
theorem bump_le_one (K : Set X) (δ : ℝ≥0∞) (x : X) : bump K δ x ≤ 1 := min_le_left _ _

omit [MeasurableSpace X] [BorelSpace X] in
theorem bump_eq_zero {K : Set X} {δ : ℝ≥0∞} {x : X} (hx : x ∈ K) : bump K δ x = 0 := by
  simp [bump, infEDist_zero_of_mem hx]

omit [MeasurableSpace X] [BorelSpace X] in
theorem bump_eq_one {K : Set X} {δ : ℝ≥0∞} (h0 : δ ≠ 0) (h1 : δ ≠ ⊤) {x : X} (hx : δ ≤ infEDist x K) :
    bump K δ x = 1 :=
  min_eq_left ((ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl h1)).2 (by simpa using hx))

theorem lintegral_bump_le (μ : Measure X) {K : Set X} (hK : MeasurableSet K) (δ : ℝ≥0∞) :
    ∫⁻ x, bump K δ x ∂μ ≤ μ Kᶜ := by
  refine (lintegral_mono (g := Kᶜ.indicator 1) fun x => ?_).trans (lintegral_indicator_one hK.compl).le
  by_cases hx : x ∈ K
  · rw [bump_eq_zero hx]; exact zero_le
  · rw [indicator_of_mem (show x ∈ Kᶜ from hx)]; exact bump_le_one _ _ _

theorem measure_far_le (μ : Measure X) (K : Set X) {δ : ℝ≥0∞} (h0 : δ ≠ 0) (h1 : δ ≠ ⊤) :
    μ {x | δ ≤ infEDist x K} ≤ ∫⁻ x, bump K δ x ∂μ := by
  have hm : MeasurableSet {x | δ ≤ infEDist x K} := measurableSet_le measurable_const continuous_infEDist.measurable
  refine (lintegral_indicator_one hm).symm.le.trans (lintegral_mono fun x => ?_)
  by_cases hx : δ ≤ infEDist x K
  · rw [indicator_of_mem (show x ∈ {x | δ ≤ infEDist x K} from hx), bump_eq_one h0 h1 hx]; rfl
  · rw [indicator_of_notMem (show x ∉ {x | δ ≤ infEDist x K} from hx)]; exact zero_le

omit [MeasurableSpace X] [BorelSpace X] in
/-- Compact sets accumulating at a compact set have compact union with it. -/
theorem isCompact_accumulating {K : Set X} (hK : IsCompact K) {C : ℕ → Set X} (hC : ∀ n, IsCompact (C n))
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, C n ⊆ cthickening δ K) : IsCompact (K ∪ ⋃ n, C n) := by
  refine isCompact_of_finite_subcover fun {ι} U hU hcov => ?_
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU (subset_union_left.trans hcov)
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open (isOpen_biUnion fun i (_ : i ∈ t) => hU i) ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h δ hδ)
  have hfin : IsCompact (⋃ n ∈ Finset.range N, C n) := (Finset.range N).isCompact_biUnion fun n _ => hC n
  obtain ⟨t', ht'⟩ := hfin.elim_finite_subcover U hU ((iUnion₂_subset fun n _ =>
    (subset_iUnion C n)).trans (subset_union_right.trans hcov))
  classical
  refine ⟨t ∪ t', ?_⟩
  have h1 : (⋃ i ∈ t, U i) ⊆ ⋃ i ∈ t ∪ t', U i :=
    biUnion_subset_biUnion_left fun i hi => Finset.mem_union_left _ hi
  have h2 : (⋃ i ∈ t', U i) ⊆ ⋃ i ∈ t ∪ t', U i :=
    biUnion_subset_biUnion_left fun i hi => Finset.mem_union_right _ hi
  refine union_subset (ht.trans h1) (iUnion_subset fun n => ?_)
  rcases lt_or_ge n N with hn | hn
  · exact (subset_biUnion_of_mem (u := C) (Finset.mem_coe.2 (Finset.mem_range.2 hn))).trans (ht'.trans h2)
  · exact (hN n hn).trans (hsub.trans h1)

/-- Tightness of all laws on the carrier from asymptotic domination. -/
theorem AsDom.tight {H : ℕ → Measure X} {Γ : Measure X} {A : Set X} (h : AsDom H Γ) (hΓ : TightIn Γ A)
    (hH : ∀ n, TightIn (H n) A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B ⊆ A, IsCompact B ∧ MeasurableSet B ∧ ∀ n, H n Bᶜ ≤ ε := by
  have h4 : 0 < ε / 2 / 2 := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  obtain ⟨c, hc, hd⟩ := h _ h4
  have hc' : 0 < ε / 2 / 2 / (c + 1) := ENNReal.div_pos h4.ne' (ENNReal.add_ne_top.2 ⟨hc, ENNReal.one_ne_top⟩)
  obtain ⟨K, hKA, hK, hΓK⟩ := hΓ _ hc'
  have hcK : c * Γ Kᶜ ≤ ε / 2 / 2 := mul_small hΓK
  have hfar : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, H n {x | ((m : ℝ≥0∞) + 1)⁻¹ ≤ infEDist x K} ≤ ε / 2 := by
    intro m
    have h0 : ((m : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
    have h1 : ((m : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hd _ (continuous_bump K h0) (bump_le_one K _))
    refine ⟨N, fun n hn => (measure_far_le _ K h0 h1).trans ((hN n hn).trans ?_)⟩
    calc _ ≤ c * Γ Kᶜ + ε / 2 / 2 := by gcongr; exact lintegral_bump_le _ hK.measurableSet _
      _ ≤ ε / 2 / 2 + ε / 2 / 2 := by gcongr
      _ = ε / 2 := ENNReal.add_halves _
  choose N hN using hfar
  choose L hLA hL hHL using fun n => hH n (ε / 2) (ENNReal.half_pos hε.ne')
  let S (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter fun m => N m ≤ n
  let F (n : ℕ) : Set X := ⋂ m ∈ S n, {x | infEDist x K ≤ ((m : ℝ≥0∞) + 1)⁻¹}
  have hF (n : ℕ) : IsClosed (F n) :=
    isClosed_biInter fun m _ => isClosed_le continuous_infEDist continuous_const
  have hFc (n : ℕ) : H n (F n)ᶜ ≤ ε / 2 := by
    rcases (S n).eq_empty_or_nonempty with he | hne
    · have : F n = univ := by simp only [F, he, Finset.notMem_empty, iInter_of_empty, iInter_univ]
      rw [this]; simp
    · refine (measure_mono fun x hx => ?_).trans (hN ((S n).max' hne) n
        (Finset.mem_filter.1 ((S n).max'_mem hne)).2)
      simp only [F, compl_iInter, mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_le] at hx
      obtain ⟨m, hm, hx⟩ := hx
      refine le_trans (ENNReal.inv_le_inv.2 ?_) hx.le
      gcongr
      exact (S n).le_max' m hm
  refine ⟨K ∪ ⋃ n, L n ∩ F n, union_subset hKA (iUnion_subset fun n => inter_subset_left.trans (hLA n)), ?_⟩
  have hcomp : IsCompact (K ∪ ⋃ n, L n ∩ F n) := by
    refine isCompact_accumulating hK (fun n => (hL n).inter_right (hF n)) fun δ hδ => ?_
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (ENNReal.ofReal_pos.2 hδ).ne'
    filter_upwards [eventually_ge_atTop (max m (N m))] with n hn
    refine inter_subset_right.trans fun x hx => ?_
    have hmS : m ∈ S n := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ((le_max_left _ _).trans hn)),
      (le_max_right _ _).trans hn⟩
    have hxm : infEDist x K ≤ ((m : ℝ≥0∞) + 1)⁻¹ := mem_iInter₂.1 hx m hmS
    exact hxm.trans ((ENNReal.inv_le_inv.2 le_self_add).trans hm.le)
  refine ⟨hcomp, hcomp.measurableSet, fun n => ?_⟩
  calc H n (K ∪ ⋃ n, L n ∩ F n)ᶜ ≤ H n ((L n)ᶜ ∪ (F n)ᶜ) := by
        refine measure_mono ?_
        rw [← compl_inter]
        exact compl_subset_compl.2 ((subset_iUnion (fun n => L n ∩ F n) n).trans subset_union_right)
    _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans (add_le_add (hHL n) (hFc n))
    _ = ε := ENNReal.add_halves ε

/-- Weak limits along subsequences are absolutely continuous. -/
theorem AsDom.ac {H : ℕ → Measure X} {Γ R : Measure X} [IsFiniteMeasure Γ] (h : AsDom H Γ) {f : ℕ → ℕ}
    (hf : StrictMono f) (hR : ∀ g : X → ℝ≥0∞, Continuous g → (∀ x, g x ≤ 1) →
      Tendsto (fun n => ∫⁻ x, g x ∂H (f n)) atTop (𝓝 (∫⁻ x, g x ∂R))) : R ≪ Γ := by
  refine Measure.AbsolutelyContinuous.mk fun S _ hS => ?_
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
  have h2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨c, hc, hd⟩ := h _ h2
  have hc' : 0 < ε / 2 / (c + 1) := ENNReal.div_pos h2.ne' (ENNReal.add_ne_top.2 ⟨hc, ENNReal.one_ne_top⟩)
  obtain ⟨O, hSO, hO, hΓO⟩ := S.exists_isOpen_lt_of_lt (ε / 2 / (c + 1)) (hS ▸ hc')
  have hcO : c * Γ O ≤ ε / 2 := mul_small hΓO.le
  have hk (k : ℕ) : R {x | ((k : ℝ≥0∞) + 1)⁻¹ ≤ infEDist x Oᶜ} ≤ ε := by
    have h0 : ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
    have h1 : ((k : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp)
    refine (measure_far_le _ _ h0 h1).trans (le_of_tendsto (hR _ (continuous_bump _ h0) (bump_le_one _ _)) ?_)
    filter_upwards [hf.tendsto_atTop.eventually (hd _ (continuous_bump Oᶜ h0) (bump_le_one _ _))] with n hn
    refine hn.trans ?_
    calc _ ≤ c * Γ Oᶜᶜ + ε / 2 := by gcongr; exact lintegral_bump_le _ hO.isClosed_compl.measurableSet _
      _ ≤ ε / 2 + ε / 2 := by rw [compl_compl]; gcongr
      _ = ε := ENNReal.add_halves _
  have hcov : S ⊆ ⋃ k : ℕ, {x | ((k : ℝ≥0∞) + 1)⁻¹ ≤ infEDist x Oᶜ} := by
    intro x hx
    have hpos : 0 < infEDist x Oᶜ := by
      rw [infEDist_pos_iff_notMem_closure, hO.isClosed_compl.closure_eq]
      exact fun h => h (hSO hx)
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    exact mem_iUnion.2 ⟨k, (ENNReal.inv_le_inv.2 le_self_add).trans hk.le⟩
  have hmono : Monotone fun k : ℕ => {x | ((k : ℝ≥0∞) + 1)⁻¹ ≤ infEDist x Oᶜ} := by
    intro j k hjk x hx
    refine le_trans (ENNReal.inv_le_inv.2 ?_) hx
    gcongr
  rw [zero_add]
  exact (measure_mono hcov).trans (hmono.measure_iUnion.le.trans (iSup_le hk))

/-- Uniform domination of random points: measurable tests are bounded by a multiple
of the test under a fixed law, up to a small mass, uniformly along the sequence. -/
def UDom {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] (T : ℕ → Measure Ω) (Z : ℕ → Ω → Y)
    (Γ : Measure Y) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ n, ∀ g : Y → ℝ≥0∞, Measurable g → (∀ y, g y ≤ 1) →
    ∫⁻ ω, g (Z n ω) ∂T n ≤ c * ∫⁻ y, g y ∂Γ + ε

/-- Domination of the mass of a measurable set. -/
theorem UDom.set {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {T : ℕ → Measure Ω}
    {Z : ℕ → Ω → Y} {Γ : Measure Y} (h : UDom T Z Γ) (hZ : ∀ n, AEMeasurable (Z n) (T n))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ n, ∀ S : Set Y, MeasurableSet S → T n {ω | Z n ω ∈ S} ≤ c * Γ S + ε := by
  obtain ⟨c, hc, hd⟩ := h ε hε
  refine ⟨c, hc, fun n S hS => ?_⟩
  have h1 := hd n (S.indicator 1) (measurable_one.indicator hS) fun y => indicator_le_self _ _ y
  rw [lintegral_indicator_one hS] at h1
  refine le_trans (le_of_eq ?_) h1
  exact (lintegral_indicator_one₀ ((hZ n).nullMeasurableSet_preimage hS)).symm

/-- Points near dominated points give asymptotic domination. -/
theorem asDom_of_near {Ω : Type} [MeasurableSpace Ω] {T : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (T n)]
    {Y Z : ℕ → Ω → X} (hY : ∀ n, AEMeasurable (Y n) (T n)) {Γ : Measure X} (hΓ : TightIn Γ univ)
    (hdom : UDom T Z Γ)
    (hnear : ∀ δ : ℝ≥0∞, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, T n {ω | δ ≤ edist (Z n ω) (Y n ω)} ≤ ε) :
    AsDom (fun n => (T n).map (Y n)) Γ := by
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨0, by simp, fun g _ _ => Eventually.of_forall fun n => by simp [htop]⟩
  have h5 : 0 < ε / 2 / 2 := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  obtain ⟨c, hc, hd⟩ := hdom _ h5
  have hc' : 0 < ε / 2 / 2 / (c + 1) := ENNReal.div_pos h5.ne' (ENNReal.add_ne_top.2 ⟨hc, ENNReal.one_ne_top⟩)
  obtain ⟨K, -, hK, hΓK⟩ := hΓ _ hc'
  have hcK : c * Γ Kᶜ ≤ ε / 2 / 2 := mul_small hΓK
  refine ⟨c, hc, fun g hg hg1 => ?_⟩
  have hgt (x : X) : g x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 x)
  have hη : 0 < (ε / 2 / 2).toReal := ENNReal.toReal_pos h5.ne' (by finiteness)
  have hgr : Continuous fun x => (g x).toReal :=
    continuous_iff_continuousAt.2 fun x => (ENNReal.tendsto_toReal (hgt x)).comp hg.continuousAt
  have hu := hK.uniformContinuousAt_of_continuousAt _ (fun x _ => hgr.continuousAt) (Metric.dist_mem_uniformity hη)
  obtain ⟨δ, hδ, hδu⟩ := mem_uniformity_edist.1 hu
  have hgg {x y : X} (hx : x ∈ K) (hxy : edist x y < δ) : g y ≤ g x + ε / 2 / 2 := by
    have h1 : dist (g x).toReal (g y).toReal < (ε / 2 / 2).toReal := hδu hxy hx
    rw [Real.dist_eq, abs_sub_comm] at h1
    have h2 := (abs_lt.1 h1).2
    rw [← ENNReal.ofReal_toReal (hgt y), ← ENNReal.ofReal_toReal (hgt x),
      ← ENNReal.ofReal_toReal (show ε / 2 / 2 ≠ ⊤ by finiteness),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  filter_upwards [hnear δ hδ _ h5] with n hn
  have hKm : MeasurableSet K := hK.measurableSet
  have hgm := hg.measurable
  let h (z : X) : ℝ≥0∞ := K.indicator g z + Kᶜ.indicator 1 z
  have hhm : Measurable h := (hgm.indicator hKm).add (measurable_one.indicator hKm.compl)
  have hh1 (z : X) : h z ≤ 1 := by
    by_cases hz : z ∈ K
    · simp only [h, indicator_of_mem hz, indicator_of_notMem (show z ∉ Kᶜ from fun hh => hh hz), add_zero]
      exact hg1 z
    · simp only [h, indicator_of_notMem hz, indicator_of_mem (show z ∈ Kᶜ from hz), zero_add, Pi.one_apply, le_refl]
  have hhΓ : ∫⁻ z, h z ∂Γ ≤ ∫⁻ z, g z ∂Γ + Γ Kᶜ := by
    simp only [h]
    rw [lintegral_add_left (hgm.indicator hKm), lintegral_indicator_one hKm.compl]
    gcongr
    exact indicator_le_self _ _ _
  let W := toMeasurable (T n) {ω | δ ≤ edist (Z n ω) (Y n ω)}
  have hW : MeasurableSet W := measurableSet_toMeasurable _ _
  have hW' : T n W ≤ ε / 2 / 2 := (measure_toMeasurable _).le.trans hn
  change ∫⁻ x, g x ∂(T n).map (Y n) ≤ _
  rw [lintegral_map' hgm.aemeasurable (hY n)]
  calc ∫⁻ ω, g (Y n ω) ∂T n ≤ ∫⁻ ω, (h (Z n ω) + (ε / 2 / 2 + W.indicator 1 ω)) ∂T n := by
        refine lintegral_mono fun ω => ?_
        by_cases h1 : Z n ω ∈ K
        · by_cases h2 : edist (Z n ω) (Y n ω) < δ
          · have : h (Z n ω) = g (Z n ω) := by
              simp only [h, indicator_of_mem h1, indicator_of_notMem (show Z n ω ∉ Kᶜ from fun hh => hh h1), add_zero]
            rw [this]
            refine (hgg h1 h2).trans ?_
            gcongr
            exact le_self_add
          · have : ω ∈ W := subset_toMeasurable _ _ (not_lt.1 h2)
            rw [indicator_of_mem this]
            refine (hg1 _).trans (le_trans ?_ (le_add_of_nonneg_left zero_le))
            exact le_add_of_nonneg_left zero_le
        · have : h (Z n ω) = 1 := by
            simp only [h, indicator_of_notMem h1, indicator_of_mem (show Z n ω ∈ Kᶜ from h1), zero_add, Pi.one_apply]
          rw [this]
          exact (hg1 _).trans le_self_add
    _ = ∫⁻ ω, h (Z n ω) ∂T n + (ε / 2 / 2 + T n W) := by
        rw [lintegral_add_right (fun ω => h (Z n ω)) (g := fun ω => ε / 2 / 2 + W.indicator 1 ω)
            (measurable_const.add (measurable_one.indicator hW)),
          lintegral_add_left measurable_const, lintegral_indicator_one hW, lintegral_const, measure_univ, mul_one]
    _ ≤ (c * (∫⁻ x, g x ∂Γ + Γ Kᶜ) + ε / 2 / 2) + (ε / 2 / 2 + ε / 2 / 2) := by
        gcongr
        exact (hd n h hhm hh1).trans (by gcongr)
    _ ≤ (c * ∫⁻ x, g x ∂Γ + ε / 2 / 2 + ε / 2 / 2) + (ε / 2 / 2 + ε / 2 / 2) := by
        rw [mul_add]; gcongr
    _ = c * ∫⁻ x, g x ∂Γ + ε := by
        rw [add_assoc (c * _), ENNReal.add_halves, add_assoc, ENNReal.add_halves]

end IGBlueprint.Lib.N73_1Fin
