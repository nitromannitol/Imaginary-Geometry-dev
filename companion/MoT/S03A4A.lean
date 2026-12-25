import MoT.S03A2A
import MoT.S03A1BDef

/-!
# A4, part A: the limit of the averaged approximants under a chart, abstractly

`E s t` is the density at the scale `e^{-s}`, `avg E j` its mean over `2^j < s < 2^{j+1}`. If the density `E'` in the new chart is
`J(t) E (s - L t) (τ t)` up to a factor `1 + o(1)`, then the shift by `L` costs only the end bands, and the new limit is the image of the
old one under `τ⁻¹`. "The change of `s` by the variable `-log|f'|` costs only the two end bands above, by positivity."
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped NNReal ENNReal

namespace MoT.S03A4

open MoT.S03A2 MoT.S03A1B

variable {T : Type} [MetricSpace T] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] {ρ : Measure T} [SFinite ρ]

/-- The mean over the scales `2^j ≤ s ≤ 2^{j+1}`. -/
def avg (E : ℝ → T → ℝ≥0∞) (j : ℕ) (t : T) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in Icc ((2 : ℝ) ^ j) (2 * 2 ^ j), E s t

/-- The mass of the end bands. -/
def band (ρ : Measure T) (E : ℝ → T → ℝ≥0∞) (M : ℝ) (K : Set T) (j : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ t in K, E s t ∂ρ

/-- A change of variable `τ : V → U` with Jacobian `J` and shift `L` of the scale. -/
structure Chart (ρ : Measure T) (V U : Set T) (τ : T → T) (J : T → ℝ≥0∞) (L : T → ℝ) : Prop where
  openV : IsOpen V
  maps : MapsTo τ V U
  cont : ContinuousOn τ V
  inj : InjOn τ V
  opn : ∀ B ⊆ V, IsOpen B → IsOpen (τ '' B)
  contL : ContinuousOn L V
  jac : ∀ B ⊆ V, MeasurableSet B → ∀ F : T → ℝ≥0∞, Measurable F → ∫⁻ w in τ '' B, F w ∂ρ = ∫⁻ z in B, J z * F (τ z) ∂ρ

/-- `m j` has the density `avg E j` on compact sets, for large `j`. -/
def HasAvg (ρ : Measure T) (U : Set T) (m : ℕ → Measure T) (E : ℝ → T → ℝ≥0∞) : Prop :=
  ∀ K, IsCompact K → K ⊆ U → ∀ᶠ j in atTop, ∀ F : T → ℝ≥0∞, Measurable F → ∫⁻ t in K, F t ∂(m j) = ∫⁻ t in K, F t * avg E j t ∂ρ

/-- The densities agree up to a factor `1 + o(1)`, locally uniformly. -/
def Cmp (V : Set T) (τ : T → T) (J : T → ℝ≥0∞) (L : T → ℝ) (E E' : ℝ → T → ℝ≥0∞) : Prop :=
  ∀ K, IsCompact K → K ⊆ V → ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ s : ℝ in atTop, ∀ t ∈ K,
    E' s t ≤ (1 + δ) * (J t * E (s - L t) (τ t)) ∧ J t * E (s - L t) (τ t) ≤ (1 + δ) * E' s t

theorem measurableSet_ends (M n : ℝ) : MeasurableSet (ends M n) := measurableSet_Icc.union measurableSet_Icc

theorem lint_shift (S : Set ℝ) (hS : MeasurableSet S) (e : ℝ → ℝ≥0∞) (L : ℝ) :
    ∫⁻ s in S, e (s - L) = ∫⁻ s in {s | s + L ∈ S}, e s := by
  have hS' : MeasurableSet {s : ℝ | s + L ∈ S} := (measurable_add_const L) hS
  rw [← lintegral_indicator hS, ← lintegral_indicator hS',
    ← lintegral_sub_right_eq_self ({s : ℝ | s + L ∈ S}.indicator fun s => e s) L]
  refine lintegral_congr fun s => ?_
  by_cases h : s ∈ S
  · rw [indicator_of_mem h, indicator_of_mem (by simpa using h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (by simpa using h)]

theorem ends_shift {M M' n L s : ℝ} (hL : |L| ≤ M') (h : s + L ∈ ends M n) : s ∈ ends (M + M') n := by
  have := abs_le.1 hL
  rcases h with h | h
  · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩

theorem Icc_shift {M' n L s : ℝ} (hL : |L| ≤ M') (h : s + L ∈ Icc n (2 * n)) : s ∈ Icc n (2 * n) ∪ ends M' n := by
  have := abs_le.1 hL
  by_cases h1 : n ≤ s
  · by_cases h2 : s ≤ 2 * n
    · exact Or.inl ⟨h1, h2⟩
    · push Not at h2
      exact Or.inr (Or.inr ⟨by linarith, by linarith [h.2]⟩)
  · push Not at h1
    exact Or.inr (Or.inl ⟨by linarith [h.1], by linarith⟩)

variable {V U : Set T} {τ : T → T} {J : T → ℝ≥0∞} {L : T → ℝ} {E E' : ℝ → T → ℝ≥0∞} {m m' : ℕ → Measure T} {μ : Measure T}

theorem ev_scale {p : ℝ → Prop} (h : ∀ᶠ s in atTop, p s) (M : ℝ) : ∀ᶠ j : ℕ in atTop, ∀ s, (2 : ℝ) ^ j - M ≤ s → p s := by
  obtain ⟨s₀, hs⟩ := eventually_atTop.1 h
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_ge_atTop (s₀ + M)] with j hj s hs'
  exact hs s (by linarith)

theorem ends_ge {M : ℝ} {j : ℕ} {s : ℝ} (h : s ∈ ends M (2 ^ j)) : (2 : ℝ) ^ j - M ≤ s := by
  have : (0 : ℝ) < 2 ^ j := by positivity
  rcases h with h | h
  · exact h.1
  · linarith [h.1]

theorem Chart.bound (hc : Chart ρ V U τ J L) {K : Set T} (hK : IsCompact K) (hKV : K ⊆ V) : ∃ M, ∀ t ∈ K, |L t| ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.contL.mono hKV)
  exact ⟨M, fun t ht => by simpa using hM t ht⟩

theorem band_swap (hE : Measurable fun p : ℝ × T => E p.1 p.2) (M : ℝ) (K : Set T) (j : ℕ) :
    band ρ E M K j = ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ t in K, (∫⁻ s in ends M (2 ^ j), E s t) ∂ρ := by
  unfold band
  rw [lintegral_lintegral_swap hE.aemeasurable]

/-- The end bands of the new chart. -/
theorem band_le (hc : Chart ρ V U τ J L) (hE : Measurable fun p : ℝ × T => E p.1 p.2) (hE' : Measurable fun p : ℝ × T => E' p.1 p.2)
    (H : Cmp V τ J L E E') {K : Set T} (hK : IsCompact K) (hKV : K ⊆ V) (M : ℝ) {M' : ℝ} (hM' : ∀ t ∈ K, |L t| ≤ M') :
    ∀ᶠ j in atTop, band ρ E' M K j ≤ 2 * band ρ E (M + M') (τ '' K) j := by
  filter_upwards [ev_scale (H K hK hKV 1 one_pos) M] with j hj
  have hEs : ∀ t, Measurable fun s => E s t := fun t => hE.comp (measurable_id.prodMk measurable_const)
  have hEm : ∀ t, Measurable fun s => E (s - L t) (τ t) := fun t => (hEs (τ t)).comp (measurable_sub_const _)
  rw [band_swap hE', band_swap hE, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [hc.jac K hKV hK.measurableSet (fun w => ∫⁻ s in ends (M + M') (2 ^ j), E s w)
    (Measurable.lintegral_prod_right (ν := volume.restrict (ends (M + M') (2 ^ j))) (hE.comp measurable_swap)),
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' hK.measurableSet fun t ht => ?_
  calc ∫⁻ s in ends M (2 ^ j), E' s t ≤ ∫⁻ s in ends M (2 ^ j), 2 * (J t * E (s - L t) (τ t)) :=
        setLIntegral_mono' (measurableSet_ends _ _) fun s hs => by
          have := (hj s (ends_ge hs) t ht).1
          rwa [ENNReal.coe_one, one_add_one_eq_two] at this
    _ = 2 * (J t * ∫⁻ s in ends M (2 ^ j), E (s - L t) (τ t)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul _ (hEm t)]
    _ ≤ _ := by
        rw [lint_shift _ (measurableSet_ends _ _) (fun s => E s (τ t))]
        gcongr
        exact fun s hs => ends_shift (hM' t ht) hs

theorem bands_chart (hc : Chart ρ V U τ J L) (hE : Measurable fun p : ℝ × T => E p.1 p.2) (hE' : Measurable fun p : ℝ × T => E' p.1 p.2)
    (H : Cmp V τ J L E E') (hb : ∀ M K, IsCompact K → K ⊆ U → Tendsto (band ρ E M K) atTop (𝓝 0)) (M : ℝ) (K : Set T) (hK : IsCompact K)
    (hKV : K ⊆ V) : Tendsto (band ρ E' M K) atTop (𝓝 0) := by
  obtain ⟨M', hM'⟩ := hc.bound hK hKV
  have h1 := hb (M + M') (τ '' K) (hK.image_of_continuousOn (hc.cont.mono hKV)) ((image_mono hKV).trans hc.maps.image_subset)
  have h2 := ENNReal.Tendsto.const_mul (a := 2) h1 (Or.inr (by norm_num))
  rw [mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun _ => zero_le)
    (band_le hc hE hE' H hK hKV M hM')

/-- The two one-sided bounds for the averages. -/
theorem avg_le (hE : Measurable fun p : ℝ × T => E p.1 p.2) (hE' : Measurable fun p : ℝ × T => E' p.1 p.2)
    {δ : ℝ≥0} {j : ℕ} {t : T} {M' : ℝ} (hM : |L t| ≤ M')
    (h : ∀ s, (2 : ℝ) ^ j - 0 ≤ s → E' s t ≤ (1 + δ) * (J t * E (s - L t) (τ t)) ∧ J t * E (s - L t) (τ t) ≤ (1 + δ) * E' s t) :
    avg E' j t ≤ (1 + δ) * (J t * (avg E j (τ t) + ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends (M' + M') (2 ^ j), E s (τ t))) ∧
    J t * avg E j (τ t) ≤ (1 + δ) * avg E' j t + J t * (((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends (M' + M') (2 ^ j), E s (τ t)) := by
  have hEs : ∀ t, Measurable fun s => E s t := fun t => hE.comp (measurable_id.prodMk measurable_const)
  have hEm : ∀ t, Measurable fun s => E (s - L t) (τ t) := fun t => (hEs (τ t)).comp (measurable_sub_const _)
  have hEs' : ∀ t, Measurable fun s => E' s t := fun t => hE'.comp (measurable_id.prodMk measurable_const)
  have hd : (1 + δ : ℝ≥0∞) ≠ ⊤ := by simp
  have hM0 : 0 ≤ M' := (abs_nonneg _).trans hM
  have hmono : ends M' ((2 : ℝ) ^ j) ⊆ ends (M' + M') (2 ^ j) := fun s hs => by
    have := ends_shift (L := 0) (M' := M') (by simpa using hM0) (by simpa using hs); exact this
  set n : ℝ := 2 ^ j with hn
  constructor
  · unfold avg
    rw [← mul_add, mul_left_comm (J t), mul_left_comm (1 + δ : ℝ≥0∞)]
    refine mul_le_mul_right ?_ _
    calc ∫⁻ s in Icc n (2 * n), E' s t ≤ ∫⁻ s in Icc n (2 * n), (1 + δ) * (J t * E (s - L t) (τ t)) :=
          setLIntegral_mono' measurableSet_Icc fun s hs => (h s (by linarith [hs.1])).1
      _ = (1 + δ) * (J t * ∫⁻ s in Icc n (2 * n), E (s - L t) (τ t)) := by
          rw [lintegral_const_mul' _ _ hd, lintegral_const_mul _ (hEm t)]
      _ ≤ _ := by
          rw [lint_shift _ measurableSet_Icc (fun s => E s (τ t))]
          gcongr
          refine (lintegral_mono_set (t := Icc n (2 * n) ∪ ends (M' + M') n) fun s hs => ?_).trans (lintegral_union_le _ _ _)
          exact (Icc_shift hM hs).imp id fun h => hmono h
  · unfold avg
    rw [mul_left_comm (J t), mul_left_comm (J t), mul_left_comm (1 + δ : ℝ≥0∞), ← mul_add]
    refine mul_le_mul_right ?_ _
    have hs1 : {s : ℝ | s + L t ∈ {s | s - L t ∈ Icc n (2 * n)}} = Icc n (2 * n) := by ext s; simp
    have hms : MeasurableSet {s : ℝ | s - L t ∈ Icc n (2 * n)} := (measurable_sub_const _) measurableSet_Icc
    calc J t * ∫⁻ s in Icc n (2 * n), E s (τ t)
        = J t * ∫⁻ s in {s | s - L t ∈ Icc n (2 * n)}, E (s - L t) (τ t) := by
          rw [lint_shift _ hms (fun s => E s (τ t)), hs1]
      _ ≤ J t * ((∫⁻ s in Icc n (2 * n), E (s - L t) (τ t)) + ∫⁻ s in ends M' n, E (s - L t) (τ t)) := by
          refine mul_le_mul_right ?_ _
          refine (lintegral_mono_set (t := Icc n (2 * n) ∪ ends M' n) fun s hs => ?_).trans (lintegral_union_le _ _ _)
          exact Icc_shift (L := -L t) (by simpa using hM) hs
      _ ≤ _ := by
          rw [mul_add]
          refine add_le_add ?_ ?_
          · rw [← lintegral_const_mul _ (hEm t), ← lintegral_const_mul' _ _ hd]
            exact setLIntegral_mono' measurableSet_Icc fun s hs => (h s (by linarith [hs.1])).2
          · rw [lint_shift _ (measurableSet_ends _ _) (fun s => E s (τ t))]
            gcongr
            exact fun s hs => ends_shift hM hs

/-! ## The limit -/

theorem lint_of_vg (h : Vg U m μ) (hm : LocFin U m) {f : T → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
    Tendsto (fun j => ∫⁻ t, ENNReal.ofReal (f t) ∂(m j)) atTop (𝓝 (∫⁻ t, ENNReal.ofReal (f t) ∂μ)) := by
  set g : T → ℝ := fun t => max (f t) 0
  have hg : Continuous g := hf.max continuous_const
  have hgs : tsupport g ⊆ tsupport f := closure_mono fun x hx => fun h0 => hx (by simp [g, h0])
  have hgc : HasCompactSupport g := hfc.isCompact.of_isClosed_subset (isClosed_tsupport _) hgs
  have key : ∀ ν : Measure T, ν (tsupport f) < ⊤ → ENNReal.ofReal (∫ t, g t ∂ν) = ∫⁻ t, ENNReal.ofReal (f t) ∂ν := fun ν hν => by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_cc hg hgc hgs hν) (ae_of_all _ fun t => le_max_right _ _)]
    exact lintegral_congr fun t => by simp [g, ENNReal.ofReal_max]
  rw [← key μ (h.2.1 _ hfc.isCompact hfU)]
  refine ((ENNReal.continuous_ofReal.tendsto _).comp (h.2.2 g hg hgc (hgs.trans hfU))).congr' ?_
  filter_upwards [hm _ hfc.isCompact hfU] with j hj using key _ hj

theorem vg_of_lint (hU : IsOpen U) (h0 : μ Uᶜ = 0) (hfin : ∀ K, IsCompact K → K ⊆ U → μ K < ⊤)
    (h : ∀ f : T → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      Tendsto (fun j => ∫⁻ t, ENNReal.ofReal (f t) ∂(m j)) atTop (𝓝 (∫⁻ t, ENNReal.ofReal (f t) ∂μ))) : Vg U m μ := by
  have hlt : ∀ (ν : Measure T) (f : T → ℝ), Continuous f → HasCompactSupport f → ν (tsupport f) < ⊤ →
      ∫⁻ t, ENNReal.ofReal (f t) ∂ν < ⊤ := fun ν f hf hfc hν =>
    (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt (by
      simpa [hasFiniteIntegral_iff_norm] using (integrable_cc hf hfc subset_rfl hν).2)
  refine ⟨h0, hfin, fun f hf hfc hfU => ?_⟩
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hfc.isCompact hU hfU
  obtain ⟨χ, hχ1, hχ0, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hfc.isCompact isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKK')
  have hχs : tsupport χ ⊆ U := by
    refine Subset.trans (closure_minimal (fun x hx => ?_) hK'.isClosed) hK'U
    by_contra hx'
    exact hx (hχ0 fun h => hx' (interior_subset h))
  have hev : ∀ᶠ j in atTop, m j (tsupport f) < ⊤ := by
    have h1 := h χ χ.continuous hχc hχs
    filter_upwards [h1.eventually (gt_mem_nhds (hlt μ χ χ.continuous hχc (hfin _ hχc.isCompact hχs)))] with j hj
    refine lt_of_le_of_lt ?_ hj
    rw [← lintegral_indicator_one (isClosed_tsupport f).measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ tsupport f
    · rw [indicator_of_mem hx, hχ1 hx]; simp
    · rw [indicator_of_notMem hx]; exact zero_le
  have hn : ∀ ν : Measure T, ν (tsupport f) < ⊤ → ∫⁻ t, ENNReal.ofReal (-f t) ∂ν < ⊤ := fun ν hν =>
    hlt ν (fun t => -f t) hf.neg hfc.neg (by rwa [show (fun t => -f t) = -f from rfl, tsupport_neg])
  have hμ := hfin _ hfc.isCompact hfU
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_cc hf hfc subset_rfl hμ)]
  have h1 := (ENNReal.tendsto_toReal (hlt μ f hf hfc hμ).ne).comp (h f hf hfc hfU)
  have h2 := (ENNReal.tendsto_toReal (hn μ hμ).ne).comp
    (h (fun t => -f t) hf.neg hfc.neg (by rwa [show (fun t => -f t) = -f from rfl, tsupport_neg]))
  refine (h1.sub h2).congr' ?_
  filter_upwards [hev] with j hj
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_cc hf hfc subset_rfl hj)).symm

theorem squeeze {x y b : ℕ → ℝ≥0∞} {l : ℝ≥0∞} (hy : Tendsto y atTop (𝓝 l)) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ j in atTop, x j ≤ (1 + δ) * (y j + b j) ∧ y j ≤ (1 + δ) * x j + b j) : Tendsto x atTop (𝓝 l) := by
  have hδ : Tendsto (fun δ : ℝ≥0 => (1 + δ : ℝ≥0∞)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Continuous fun δ : ℝ≥0 => (1 + δ : ℝ≥0∞) := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have h1 : ∀ δ : ℝ≥0, 0 < δ → l / (1 + δ) ≤ liminf x atTop := fun δ hd => by
      have h2 : Tendsto (fun j => (y j - b j) / (1 + δ)) atTop (𝓝 ((l - 0) / (1 + δ))) :=
        ENNReal.Tendsto.div_const (ENNReal.Tendsto.sub hy hb (Or.inr (by simp))) (Or.inr (by simp))
      rw [tsub_zero] at h2
      rw [← h2.liminf_eq]
      refine liminf_le_liminf ((h δ hd).mono fun j hj => ?_)
      exact ENNReal.div_le_of_le_mul' (tsub_le_iff_right.2 hj.2)
    have h3 : Tendsto (fun δ : ℝ≥0 => l / (1 + δ)) (𝓝[>] 0) (𝓝 (l / 1)) := ENNReal.Tendsto.const_div hδ (Or.inl (by simp))
    rw [div_one] at h3
    exact le_of_tendsto h3 (eventually_nhdsWithin_of_forall h1)
  · have h1 : ∀ δ : ℝ≥0, 0 < δ → limsup x atTop ≤ (1 + δ) * l := fun δ hd => by
      have h2 : Tendsto (fun j => (1 + δ) * (y j + b j)) atTop (𝓝 ((1 + δ) * (l + 0))) :=
        ENNReal.Tendsto.const_mul (hy.add hb) (Or.inr (by simp))
      rw [add_zero] at h2
      rw [← h2.limsup_eq]
      exact limsup_le_limsup ((h δ hd).mono fun j hj => hj.1)
    have h3 : Tendsto (fun δ : ℝ≥0 => (1 + δ) * l) (𝓝[>] 0) (𝓝 (1 * l)) := ENNReal.Tendsto.mul_const hδ (Or.inl (by simp))
    rw [one_mul] at h3
    exact ge_of_tendsto h3 (eventually_nhdsWithin_of_forall h1)

theorem meas_avg (hE : Measurable fun p : ℝ × T => E p.1 p.2) (S : Set ℝ) (j : ℕ) :
    Measurable fun t => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in S, E s t :=
  (Measurable.lintegral_prod_right (ν := volume.restrict S) (f := fun t s => E s t) (hE.comp measurable_swap)).const_mul _

/-- The two bounds for the integral of a test. -/
theorem test_le (hc : Chart ρ V U τ J L) (hE : Measurable fun p : ℝ × T => E p.1 p.2) (hE' : Measurable fun p : ℝ × T => E' p.1 p.2)
    (H : Cmp V τ J L E E') {K : Set T} (hK : IsCompact K) (hKV : K ⊆ V) {M' : ℝ} (hM' : ∀ t ∈ K, |L t| ≤ M') {f F : T → ℝ≥0∞}
    (hf : Measurable f) (hF : Measurable F) (hfF : ∀ t ∈ K, F (τ t) = f t) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hFC : ∀ w, F w ≤ C) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∫⁻ t in K, f t * avg E' j t ∂ρ ≤ (1 + δ) * ((∫⁻ w in τ '' K, F w * avg E j w ∂ρ) + C * band ρ E (M' + M') (τ '' K) j) ∧
      ∫⁻ w in τ '' K, F w * avg E j w ∂ρ ≤ (1 + δ) * (∫⁻ t in K, f t * avg E' j t ∂ρ) + C * band ρ E (M' + M') (τ '' K) j := by
  filter_upwards [ev_scale (H K hK hKV δ hδ) 0] with j hj
  have hd : (1 + δ : ℝ≥0∞) ≠ ⊤ := by simp
  set e : T → ℝ≥0∞ := fun w => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends (M' + M') (2 ^ j), E s w with he
  have hem : Measurable e := meas_avg hE _ j
  have ham : Measurable (avg E j) := meas_avg hE _ j
  have ham' : Measurable (avg E' j) := meas_avg hE' _ j
  have hband : ∫⁻ w in τ '' K, F w * e w ∂ρ ≤ C * band ρ E (M' + M') (τ '' K) j := by
    rw [band_swap hE, ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ hC]
    exact lintegral_mono fun w => mul_le_mul_left (hFC w) _
  have hb := fun t (ht : t ∈ K) => avg_le (δ := δ) hE hE' (hM' t ht) fun s hs => hj s hs t ht
  constructor
  · calc ∫⁻ t in K, f t * avg E' j t ∂ρ ≤ ∫⁻ t in K, (1 + δ) * (J t * (F (τ t) * (avg E j (τ t) + e (τ t)))) ∂ρ :=
          setLIntegral_mono' hK.measurableSet fun t ht => by
            rw [hfF t ht, mul_left_comm (J t), mul_left_comm (1 + δ : ℝ≥0∞)]
            exact mul_le_mul_right (hb t ht).1 _
      _ = (1 + δ) * ∫⁻ w in τ '' K, F w * (avg E j w + e w) ∂ρ := by
          rw [lintegral_const_mul' _ _ hd, hc.jac K hKV hK.measurableSet (fun w => F w * (avg E j w + e w)) (hF.mul (ham.add hem))]
      _ ≤ _ := by
          simp only [mul_add (F _)]
          rw [lintegral_add_left (f := fun w => F w * avg E j w) (hF.mul ham)]
          gcongr
  · calc ∫⁻ w in τ '' K, F w * avg E j w ∂ρ = ∫⁻ t in K, J t * (F (τ t) * avg E j (τ t)) ∂ρ :=
          hc.jac K hKV hK.measurableSet (fun w => F w * avg E j w) (hF.mul ham)
      _ ≤ ∫⁻ t in K, ((1 + δ) * (f t * avg E' j t) + J t * (F (τ t) * e (τ t))) ∂ρ :=
          setLIntegral_mono' hK.measurableSet fun t ht => by
            rw [hfF t ht, mul_left_comm (J t), mul_left_comm (1 + δ : ℝ≥0∞), mul_left_comm (J t), ← mul_add]
            exact mul_le_mul_right (hb t ht).2 _
      _ = (1 + δ) * (∫⁻ t in K, f t * avg E' j t ∂ρ) + ∫⁻ w in τ '' K, F w * e w ∂ρ := by
          rw [lintegral_add_left (f := fun t => (1 + δ) * (f t * avg E' j t)) ((hf.mul ham').const_mul _), lintegral_const_mul' _ _ hd,
            hc.jac K hKV hK.measurableSet (fun w => F w * e w) (hF.mul hem)]
      _ ≤ _ := by gcongr

/-- A test in the new chart, carried to the old one. -/
theorem push_test (hc : Chart ρ V U τ J L) {f : T → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfV : tsupport f ⊆ V) :
    ∃ F : T → ℝ, Continuous F ∧ (∀ t ∈ V, F (τ t) = f t) ∧ tsupport F ⊆ τ '' tsupport f := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨f, hf, fun t => (hT.false t).elim, fun t => (hT.false t).elim⟩
  have hK' : IsCompact (τ '' tsupport f) := hfc.isCompact.image_of_continuousOn (hc.cont.mono hfV)
  set F : T → ℝ := fun w => if w ∈ τ '' V then f (invFunOn τ V w) else 0 with hF
  have hFτ : ∀ t ∈ V, F (τ t) = f t := fun t ht => by
    rw [hF]; simp only [ite_eq_left (mem_image_of_mem τ ht)]; rw [hc.inj.leftInvOn_invFunOn ht]
  have hF0 : ∀ w, w ∉ τ '' tsupport f → F w = 0 := fun w hw => by
    by_cases h : w ∈ τ '' V
    · obtain ⟨t, ht, rfl⟩ := h
      rw [hFτ t ht]
      exact image_eq_zero_of_notMem_tsupport fun h => hw (mem_image_of_mem τ h)
    · exact ite_eq_right h
  have hinv : ContinuousOn (invFunOn τ V) (τ '' V) := by
    refine (continuousOn_open_iff (hc.opn V subset_rfl hc.openV)).2 fun O hO => ?_
    have : τ '' V ∩ invFunOn τ V ⁻¹' O = τ '' (V ∩ O) := by
      ext w; constructor
      · rintro ⟨⟨t, ht, rfl⟩, h⟩
        rw [mem_preimage, hc.inj.leftInvOn_invFunOn ht] at h
        exact ⟨t, ⟨ht, h⟩, rfl⟩
      · rintro ⟨t, ⟨ht, h⟩, rfl⟩
        exact ⟨mem_image_of_mem τ ht, by rw [mem_preimage, hc.inj.leftInvOn_invFunOn ht]; exact h⟩
    rw [this]; exact hc.opn _ inter_subset_left (hc.openV.inter hO)
  refine ⟨F, continuous_iff_continuousAt.2 fun w => ?_, hFτ, closure_minimal (fun w hw => ?_) hK'.isClosed⟩
  · by_cases hw : w ∈ τ '' V
    · have h1 := (hf.comp_continuousOn hinv).continuousAt ((hc.opn V subset_rfl hc.openV).mem_nhds hw)
      refine h1.congr ?_
      filter_upwards [(hc.opn V subset_rfl hc.openV).mem_nhds hw] with v hv using (ite_eq_left hv).symm
    · have h1 : (τ '' tsupport f)ᶜ ∈ 𝓝 w := hK'.isClosed.isOpen_compl.mem_nhds fun h => hw (image_mono hfV h)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [h1] with v hv using (hF0 v hv).symm
  · by_contra h; exact hw (hF0 w h)

/-- **The limit in the new chart** exists and is the image of the old one. -/
theorem limit_chart (hc : Chart ρ V U τ J L) (hE : Measurable fun p : ℝ × T => E p.1 p.2) (hE' : Measurable fun p : ℝ × T => E' p.1 p.2)
    (H : Cmp V τ J L E E') (hb : ∀ M K, IsCompact K → K ⊆ U → Tendsto (band ρ E M K) atTop (𝓝 0)) (hm : LocFin U m)
    (ha : HasAvg ρ U m E) (ha' : HasAvg ρ V m' E') (h : Vg U m μ) :
    ∃ μ' : Measure T, Vg V m' μ' ∧ ∀ B ⊆ V, MeasurableSet B → μ' B = μ (τ '' B) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · refine ⟨0, ⟨rfl, fun K _ _ => by simp, fun f _ _ _ => ?_⟩, fun B _ _ => ?_⟩
    · have : ∀ ν : Measure T, ∫ z, f z ∂ν = 0 := fun ν => by rw [Measure.eq_zero_of_isEmpty ν]; simp
      simp only [this]; exact tendsto_const_nhds
    · rw [Measure.eq_zero_of_isEmpty μ]; simp
  have hoV : IsOpen (τ '' V) := hc.opn V subset_rfl hc.openV
  have hinv : AEMeasurable (invFunOn τ V) (μ.restrict (τ '' V)) := by
    refine ContinuousOn.aemeasurable ?_ hoV.measurableSet
    refine (continuousOn_open_iff hoV).2 fun O hO => ?_
    have : τ '' V ∩ invFunOn τ V ⁻¹' O = τ '' (V ∩ O) := by
      ext w; constructor
      · rintro ⟨⟨t, ht, rfl⟩, h⟩
        rw [mem_preimage, hc.inj.leftInvOn_invFunOn ht] at h
        exact ⟨t, ⟨ht, h⟩, rfl⟩
      · rintro ⟨t, ⟨ht, h⟩, rfl⟩
        exact ⟨mem_image_of_mem τ ht, by rw [mem_preimage, hc.inj.leftInvOn_invFunOn ht]; exact h⟩
    rw [this]; exact hc.opn _ inter_subset_left (hc.openV.inter hO)
  set μ' : Measure T := (μ.restrict (τ '' V)).map (invFunOn τ V) with hμ'
  have hval : ∀ B ⊆ V, MeasurableSet B → μ' B = μ (τ '' B) := fun B hB hBm => by
    rw [hμ', Measure.map_apply_of_aemeasurable hinv hBm, Measure.restrict_apply' hoV.measurableSet]
    congr 1
    ext w; constructor
    · rintro ⟨h, ⟨t, ht, rfl⟩⟩
      rw [mem_preimage, hc.inj.leftInvOn_invFunOn ht] at h
      exact ⟨t, h, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by rw [mem_preimage, hc.inj.leftInvOn_invFunOn (hB ht)]; exact ht, mem_image_of_mem τ (hB ht)⟩
  have h0 : μ' Vᶜ = 0 := by
    rw [hμ', Measure.map_apply_of_aemeasurable hinv hc.openV.measurableSet.compl, Measure.restrict_apply' hoV.measurableSet]
    convert measure_empty (μ := μ)
    refine eq_empty_of_forall_notMem ?_
    rintro w ⟨h, ⟨t, ht, rfl⟩⟩
    rw [mem_preimage, hc.inj.leftInvOn_invFunOn ht] at h
    exact h ht
  have himg : ∀ K, IsCompact K → K ⊆ V → IsCompact (τ '' K) ∧ τ '' K ⊆ U := fun K hK hKV =>
    ⟨hK.image_of_continuousOn (hc.cont.mono hKV), (image_mono hKV).trans hc.maps.image_subset⟩
  refine ⟨μ', vg_of_lint hc.openV h0 (fun K hK hKV => ?_) fun f hf hfc hfV => ?_, hval⟩
  · rw [hval K hKV hK.measurableSet]
    exact h.2.1 _ (himg K hK hKV).1 (himg K hK hKV).2
  obtain ⟨F, hFc, hFτ, hFs⟩ := push_test hc hf hfc hfV
  set K := tsupport f with hKdef
  obtain ⟨hK', hKU'⟩ := himg K hfc.isCompact hfV
  have hFcc : HasCompactSupport F := hK'.of_isClosed_subset (isClosed_tsupport _) hFs
  have hlim := lint_of_vg h hm hFc hFcc (hFs.trans hKU')
  have hsupp : ∀ (g : T → ℝ) (A : Set T), tsupport g ⊆ A → ∀ ν : Measure T, MeasurableSet A →
      ∫⁻ t, ENNReal.ofReal (g t) ∂ν = ∫⁻ t in A, ENNReal.ofReal (g t) ∂ν := fun g A hA ν hAm => by
    rw [← lintegral_indicator hAm]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport fun h => ht (hA h), ENNReal.ofReal_zero]
  have he : ∫⁻ w, ENNReal.ofReal (F w) ∂μ = ∫⁻ t, ENNReal.ofReal (f t) ∂μ' := by
    rw [hμ', lintegral_map' hf.measurable.ennreal_ofReal.aemeasurable hinv,
      hsupp F (τ '' V) (hFs.trans (image_mono hfV)) μ hoV.measurableSet]
    refine setLIntegral_congr_fun hoV.measurableSet ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [hFτ t ht, hc.inj.leftInvOn_invFunOn ht]
  rw [← he]
  obtain ⟨M', hM'⟩ := hc.bound hfc.isCompact hfV
  obtain ⟨C, hC⟩ := hFcc.exists_bound_of_continuous hFc
  have hbd : Tendsto (fun j => ENNReal.ofReal C * band ρ E (M' + M') (τ '' K) j) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (hb (M' + M') _ hK' hKU') (Or.inr ENNReal.ofReal_ne_top)
  refine squeeze hlim hbd fun δ hδ => ?_
  filter_upwards [test_le hc hE hE' H hfc.isCompact hfV hM' hf.measurable.ennreal_ofReal hFc.measurable.ennreal_ofReal
    (fun t ht => by rw [hFτ t (hfV ht)]) ENNReal.ofReal_ne_top
    (fun w => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC w))) hδ, ha _ hK' hKU', ha' _ hfc.isCompact hfV] with j h1 h2 h3
  rw [hsupp f K subset_rfl (m' j) hfc.isCompact.measurableSet, hsupp F _ hFs (m j) hK'.measurableSet,
    h2 _ hFc.measurable.ennreal_ofReal, h3 _ hf.measurable.ennreal_ofReal]
  exact h1

end MoT.S03A4
