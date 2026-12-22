import IGBlueprint.Lib.N22_1WeightShift
import IGBlueprint.Lib.N22_1WeightMom
import IGBlueprint.Lib.N22_1FinEqv

/-!
# Node 22.1, finite weights: two harmonic parts at the same noise

`nmean W O b k`: the mean of `b((z + k)|_O)` over zero-boundary noise `z` on `W`. `pair_le` compares
it at two distributions `k`, `k'` harmonic on `W`, with an error which is a sum of squares of tested
values (`sz`); `mixed_le` integrates this over two independent random harmonic parts; `proper_fin`
and `plane_fin` say that the error has finite mean for the proper and the whole-plane field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Weight

open IGBlueprint LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF QuantumZipper
  IGBlueprint.Lib.N25_2 IGBlueprint.Lib.N22_1Fin

variable {U W O : Window} {m : ℂ → ℝ}

/-- the entropy bound for functions with values in `[0,1]`, as lower integrals -/
theorem shift_bound_lint (hW : ZBAdmissible W) (f : zsSub (W : Set ℂ)) {b : Fld W → ℝ≥0∞}
    (hb : Measurable b) (h1 : ∀ z, b z ≤ 1) {l : ℝ} (hl : 0 ≤ l) :
    ENNReal.ofReal l * ∫⁻ z, b (z + regular W f.1) ∂gffLaw W (fun _ => 0) ≤
      ENNReal.ofReal (energy (points W) f.1) +
        ENNReal.ofReal (Real.exp l - 1) * ∫⁻ z, b z ∂gffLaw W (fun _ => 0) := by
  have hP := isProbabilityMeasure_gffLaw hW (m := fun _ => 0) locallyIntegrableOn_zero
  have hne : ∀ z, b z ≠ ⊤ := fun z => ((h1 z).trans_lt ENNReal.one_lt_top).ne
  have hr1 : ∀ z, (b z).toReal ≤ 1 := fun z => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (h1 z)
  have key := shift_bound hW f hb.ennreal_toReal (fun z => ENNReal.toReal_nonneg) hr1 l
  have hsm : Measurable fun z : Fld W => z + regular W f.1 := measurable_add_fld _
  have e : ∀ {g : Fld W → Fld W}, Measurable g → ∫⁻ z, b (g z) ∂gffLaw W (fun _ => 0) =
      ENNReal.ofReal (∫ z, (b (g z)).toReal ∂gffLaw W (fun _ => 0)) := fun {g} hg => by
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact lintegral_congr fun z => (ENNReal.ofReal_toReal (hne _)).symm
    · exact Integrable.of_bound (hb.comp hg).ennreal_toReal.aestronglyMeasurable 1
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hr1 _)
    · exact Eventually.of_forall fun z => ENNReal.toReal_nonneg
  have hen : 0 ≤ energy (points W) f.1 := QuantumZipper.K3.energy_nonneg _ _
  have hex : 0 ≤ Real.exp l - 1 := by linarith [Real.one_le_exp hl]
  rw [e hsm, show ∫⁻ z, b z ∂gffLaw W (fun _ => 0) = _ from e measurable_id,
    ← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul hex, ← ENNReal.ofReal_add hen (mul_nonneg hex
      (integral_nonneg fun z => ENNReal.toReal_nonneg))]
  refine ENNReal.ofReal_le_ofReal (key.trans ?_)
  linarith

/-- the mean of `b` over the noise, at a fixed harmonic part -/
def nmean (W O : Window) (b : Fld O → ℝ≥0∞) (k : Fld W) : ℝ≥0∞ :=
  ∫⁻ z, b (restrictDist O (z + k)) ∂gffLaw W (fun _ => 0)

theorem measurable_nmean_aux {b : Fld O → ℝ≥0∞} (hb : Measurable b) :
    Measurable fun p : Fld W × Fld W => b (restrictDist O (p.2 + p.1)) := by
  have := measurableAdd₂_fld (U := W)
  exact hb.comp ((measurable_restrictDist O).comp (measurable_snd.add measurable_fst))

theorem measurable_nmean (hW : ZBAdmissible W) {b : Fld O → ℝ≥0∞} (hb : Measurable b) :
    Measurable (nmean W O b) := by
  have := isProbabilityMeasure_gffLaw hW (m := fun _ => 0) locallyIntegrableOn_zero
  exact (measurable_nmean_aux hb).lintegral_prod_right'

/-- the mean over a split field -/
theorem lintegral_split (hW : ZBAdmissible W) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z K : Ω → Fld W} (hZm : Measurable Z) (hKm : Measurable K)
    (hZ : IsZeroBoundaryGFF W Z P) (hind : IndepFun Z K P) {b : Fld O → ℝ≥0∞}
    (hb : Measurable b) :
    ∫⁻ ω, b (restrictDist O (Z ω + K ω)) ∂P = ∫⁻ ω, nmean W O b (K ω) ∂P := by
  have := isProbabilityMeasure_gffLaw hW (m := fun _ => 0) locallyIntegrableOn_zero
  have : IsProbabilityMeasure (P.map K) :=
    (Measure.isProbabilityMeasure_map_iff hKm.aemeasurable).2 inferInstance
  have h1 : P.map (fun ω => (K ω, Z ω)) = (P.map K).prod (gffLaw W fun _ => 0) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hKm.aemeasurable hZm.aemeasurable).1 hind.symm,
      map_eq_gffLaw_zero hW hZ]
  have hF := measurable_nmean_aux (W := W) hb
  calc ∫⁻ ω, b (restrictDist O (Z ω + K ω)) ∂P
      = ∫⁻ p, b (restrictDist O (p.2 + p.1)) ∂P.map fun ω => (K ω, Z ω) :=
        (lintegral_map hF (hKm.prodMk hZm)).symm
    _ = ∫⁻ k, nmean W O b k ∂P.map K := by
        rw [h1, lintegral_prod _ hF.aemeasurable]
        rfl
    _ = _ := lintegral_map (measurable_nmean hW hb) hKm

theorem sq_sub_le (a b : ℝ) :
    ENNReal.ofReal ((a - b) ^ 2) ≤ ENNReal.ofReal (2 * a ^ 2) + ENNReal.ofReal (2 * b ^ 2) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a + b)])

/-! ### Harmonic distributions -/

theorem harm_integrable {q : ℂ → ℝ} (hq : Harmonic (points W) q) {φ : Test W}
    (hφ : tsupport φ ⊆ points W) : Integrable fun z => q z * φ z := by
  have h2 : IntegrableOn (fun z => q z * φ z) (tsupport φ) :=
    (((continuousOn_of_harmonic hq).mono hφ).mul
      φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport
  exact (integrableOn_iff_integrable_of_support_subset fun z hz =>
    subset_tsupport φ fun h => hz (by simp [h])).1 h2

theorem harm_shift {k : Fld W} (hk : HarmonicDist k (points W)) (c : ℝ) :
    HarmonicDist (shift k c) (points W) := by
  obtain ⟨g, hg, hgr⟩ := hk
  refine ⟨fun z => g z + c, hg.add (InnerProductSpace.harmonicOnNhd_const _), fun φ hφ => ?_⟩
  rw [N25_2Pin.shift_apply, hgr φ hφ]
  have hφi : Integrable fun z => c * φ z :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
  have e : ∫ z, (g z + c) * φ z = ∫ z, (g z * φ z + c * φ z) :=
    integral_congr_ae (Eventually.of_forall fun z => add_mul _ _ _)
  rw [e, integral_add (harm_integrable hg hφ) hφi, integral_const_mul]
  rfl

theorem harm_sub {k k' : Fld W} (hk : HarmonicDist k (points W))
    (hk' : HarmonicDist k' (points W)) : HarmonicDist (k - k') (points W) := by
  obtain ⟨g, hg, hgr⟩ := hk
  obtain ⟨g', hg', hgr'⟩ := hk'
  refine ⟨fun z => g z - g' z, hg.sub hg', fun φ hφ => ?_⟩
  show k φ - k' φ = _
  rw [hgr φ hφ, hgr' φ hφ, ← integral_sub (harm_integrable hg hφ) (harm_integrable hg' hφ)]
  exact integral_congr_ae (Eventually.of_forall fun z => (sub_mul _ _ _).symm)

/-! ### The size of a harmonic part -/

section Size

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {ψ : X → Test W}

/-- twice the sum of the squares of the tested values -/
def sz (ν : Measure X) (ψ : X → Test W) (k : Fld W) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (2 * k (ψ x) ^ 2) ∂ν

theorem measurable_sz [SFinite ν] (hψ : Measurable fun p : Fld W × X => p.1 (ψ p.2)) :
    Measurable (sz ν ψ) :=
  (ENNReal.measurable_ofReal.comp ((hψ.pow_const 2).const_mul 2) :
    Measurable fun q : Fld W × X => ENNReal.ofReal (2 * q.1 (ψ q.2) ^ 2)).lintegral_prod_right'

theorem measurable_sz_aux (hψ : Measurable fun p : Fld W × X => p.1 (ψ p.2)) (k : Fld W) :
    Measurable fun x => k (ψ x) :=
  hψ.comp (measurable_const.prodMk measurable_id)

theorem sz_eq (hψ : Measurable fun p : Fld W × X => p.1 (ψ p.2)) (k : Fld W) :
    sz ν ψ k = 2 * ∫⁻ x, ENNReal.ofReal (k (ψ x) ^ 2) ∂ν := by
  have hq : Measurable fun x => ENNReal.ofReal (k (ψ x) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_sz_aux hψ k).pow_const 2)
  rw [← lintegral_const_mul _ hq]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

theorem sz_sub_le (hψ : Measurable fun p : Fld W × X => p.1 (ψ p.2)) (k k' : Fld W) :
    ∫⁻ x, ENNReal.ofReal ((k - k') (ψ x) ^ 2) ∂ν ≤ sz ν ψ k + sz ν ψ k' := by
  have hq : Measurable fun x => ENNReal.ofReal (2 * k (ψ x) ^ 2) :=
    ENNReal.measurable_ofReal.comp (((measurable_sz_aux hψ k).pow_const 2).const_mul 2)
  calc ∫⁻ x, ENNReal.ofReal ((k - k') (ψ x) ^ 2) ∂ν
      ≤ ∫⁻ x, (ENNReal.ofReal (2 * k (ψ x) ^ 2) + ENNReal.ofReal (2 * k' (ψ x) ^ 2)) ∂ν :=
        lintegral_mono fun x => sq_sub_le (k (ψ x)) (k' (ψ x))
    _ = _ := lintegral_add_left hq _

/-- one pair of harmonic parts -/
theorem pair_le (hW : ZBAdmissible W) (hOW : O ≤ W)
    (hψ : Measurable fun p : Fld W × X => p.1 (ψ p.2))
    (hcut : ∀ k : Fld W, HarmonicDist k (points W) → ∃ u : zsSub (W : Set ℂ),
        (∀ φ : Test W, tsupport φ ⊆ closure (points O) → k φ = regular W u.1 φ) ∧
        ENNReal.ofReal (energy (points W) u.1) ≤ ∫⁻ x, ENNReal.ofReal (k (ψ x) ^ 2) ∂ν)
    {b : Fld O → ℝ≥0∞} (hb : Measurable b) (hb1 : ∀ f, b f ≤ 1) {l : ℝ} (hl : 0 ≤ l)
    {k k' : Fld W} (hk : HarmonicDist k (points W)) (hk' : HarmonicDist k' (points W)) :
    ENNReal.ofReal l * nmean W O b k ≤
      sz ν ψ k + sz ν ψ k' + ENNReal.ofReal (Real.exp l - 1) * nmean W O b k' := by
  obtain ⟨u, hu, hue⟩ := hcut _ (harm_sub hk hk')
  have e1 : ∀ z : Fld W, restrictDist O (z + k) = restrictDist O (z + regular W u.1 + k') :=
    fun z => fld_ext fun φ => by
      have hφ : tsupport (testIncl O W φ) ⊆ closure (points O) := by
        rw [coe_testIncl hOW]
        exact φ.tsupport_subset.trans subset_closure
      have h1 := hu (testIncl O W φ) hφ
      rw [restrictDist_apply, restrictDist_apply]
      show z _ + k _ = z _ + regular W u.1 _ + k' _
      rw [← h1]
      show z _ + k _ = z _ + (k _ - k' _) + k' _
      ring
  have hbm : Measurable fun z : Fld W => b (restrictDist O (z + k')) :=
    hb.comp ((measurable_restrictDist O).comp (measurable_add_fld k'))
  have h2 := shift_bound_lint hW u hbm (fun z => hb1 _) hl
  unfold nmean
  simp only [e1]
  exact h2.trans (add_le_add_left (hue.trans (sz_sub_le hψ k k')) _)

/-- integration over two independent harmonic parts -/
theorem mixed_le {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {K : Ω → Fld W}
    {K' : Ω' → Fld W} (hK : Measurable K) (hK' : Measurable K') {A s : Fld W → ℝ≥0∞}
    (hA : Measurable A) (hs : Measurable s) {H : Fld W → Prop} (h1 : ∀ᵐ ω ∂P, H (K ω))
    (h2 : ∀ᵐ ω ∂P', H (K' ω)) {a e : ℝ≥0∞}
    (h : ∀ k k', H k → H k' → a * A k ≤ s k + s k' + e * A k') :
    a * ∫⁻ ω, A (K ω) ∂P ≤
      (∫⁻ ω, s (K ω) ∂P + ∫⁻ ω, s (K' ω) ∂P') + e * ∫⁻ ω, A (K' ω) ∂P' := by
  have m1 : Measurable fun T => s (K' T) := hs.comp hK'
  have m2 : Measurable fun T => A (K' T) := hA.comp hK'
  have m3 : Measurable fun ω => s (K ω) := hs.comp hK
  have step : ∀ᵐ ω ∂P, a * A (K ω) ≤
      s (K ω) + (∫⁻ T, s (K' T) ∂P' + e * ∫⁻ T, A (K' T) ∂P') := by
    filter_upwards [h1] with ω hω
    have h3 : ∫⁻ _T, a * A (K ω) ∂P' ≤ ∫⁻ T, (s (K ω) + (s (K' T) + e * A (K' T))) ∂P' := by
      refine lintegral_mono_ae ?_
      filter_upwards [h2] with T hT
      rw [← add_assoc]
      exact h _ _ hω hT
    rw [lintegral_const, measure_univ, mul_one, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one, lintegral_add_left m1,
      lintegral_const_mul _ m2] at h3
    exact h3
  calc a * ∫⁻ ω, A (K ω) ∂P = ∫⁻ ω, a * A (K ω) ∂P := (lintegral_const_mul _ (hA.comp hK)).symm
    _ ≤ _ := lintegral_mono_ae step
    _ = _ := by
        rw [lintegral_add_left m3, lintegral_const, measure_univ, mul_one, add_assoc]

variable [IsFiniteMeasure ν] {M : ℝ} {K₃ : Set ℂ}

/-- the proper side is finite -/
theorem proper_fin (hU : properData U m) (hWU : W ≤ U) (hK₃ : IsCompact K₃)
    (hK₃W : K₃ ⊆ points W) (hψM : ∀ x z, |ψ x z| ≤ M) (hψ0 : ∀ x, ∀ z ∉ K₃, ψ x z = 0)
    (hψ : Measurable fun p : Fld W × X => p.1 (ψ p.2)) {Z K : Fld U → Fld W}
    (hK : Measurable K) (hZ : IsZeroBoundaryGFF W Z (gffLaw U m))
    (hind : IndepFun Z K (gffLaw U m)) (hdec : ∀ T, restrictField W T = Z T + K T) :
    ∫⁻ T, sz ν ψ (K T) ∂gffLaw U m < ⊤ := by
  have := isProbabilityMeasure_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  obtain ⟨C, hC⟩ := proper_unif hU.1.2 hU.2.2.2.2 hWU hK₃ hK₃W M
  have h1 := probe_fin (P := gffLaw U m) (ν := ν) (F := fun q => K q.1 (ψ q.2))
    (hψ.comp ((hK.comp measurable_fst).prodMk measurable_snd))
    (C := C) fun x => hC hZ hind hdec (ψ x) (hψM x) (hψ0 x)
  simp only [sz_eq hψ]
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top h1

/-- the plane side is finite after the constant is removed -/
theorem plane_fin (hK₃ : IsCompact K₃) (hψM : ∀ x z, |ψ x z| ≤ M)
    (hψ0 : ∀ x, ∀ z ∉ K₃, ψ x z = 0) (hψ : Measurable fun p : Fld W × X => p.1 (ψ p.2))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld ⊤}
    {Z K : Ω → Fld W} (hh : IsWholePlaneGFF h P) (hZ : IsZeroBoundaryGFF W Z P)
    (hind : IndepFun Z K P) (hdec : ∀ ω, restrictDist W (h ω) = Z ω + K ω) {χ₀ : Test W}
    (hχ₀ : mass χ₀ = 1) (hK₁ : Measurable fun ω => shift (K ω) (-K ω χ₀)) :
    ∫⁻ ω, sz ν ψ (shift (K ω) (-K ω χ₀)) ∂P < ⊤ := by
  obtain ⟨N, hN⟩ := χ₀.continuous.bounded_above_of_compact_support χ₀.hasCompactSupport
  obtain ⟨R, hR⟩ := (hK₃.union χ₀.hasCompactSupport.isCompact).isBounded.subset_closedBall 0
  have hψmass : ∀ x, |mass (ψ x)| ≤ M * (volume K₃).toReal := fun x => by
    have e : mass (ψ x) = ∫ z in K₃, ψ x z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hψ0 x z hz).symm
    rw [e]
    show ‖∫ z in K₃, ψ x z‖ ≤ M * volume.real K₃
    exact norm_setIntegral_le_of_norm_le_const hK₃.measure_lt_top fun z _ => hψM x z
  have h1 := probe_fin (P := P) (ν := ν) (F := fun q => shift (K q.1) (-K q.1 χ₀) (ψ q.2))
    (hψ.comp ((hK₁.comp measurable_fst).prodMk measurable_snd))
    (C := planeB (M + M * (volume K₃).toReal * N) (max R 0)) fun x => by
      have e : ∀ ω, shift (K ω) (-K ω χ₀) (ψ x) = K ω (ψ x - mass (ψ x) • χ₀) := fun ω => by
        rw [N25_2Pin.shift_apply, map_sub, map_smul, smul_eq_mul]
        ring
      simp only [e]
      refine plane_sq hh hZ hind hdec ?_ (le_max_right _ _) (fun z => ?_) fun z hz => ?_
      · rw [N21_2Fin.mass_sub_smul, hχ₀, mul_one, sub_self]
      · show |ψ x z - mass (ψ x) * χ₀ z| ≤ _
        refine (abs_sub _ _).trans (add_le_add (hψM x z) ?_)
        rw [abs_mul]
        exact mul_le_mul (hψmass x) (hN z) (abs_nonneg _) ((abs_nonneg _).trans (hψmass x))
      · show ψ x z - mass (ψ x) * χ₀ z = 0
        have hz' : z ∉ K₃ ∪ tsupport χ₀ := fun h => by
          have := hR h
          rw [mem_closedBall, dist_zero_right] at this
          exact absurd (le_max_left R 0) (by linarith)
        rw [hψ0 x z fun h => hz' (Or.inl h),
          image_eq_zero_of_notMem_tsupport fun h => hz' (Or.inr h), mul_zero, sub_zero]
  simp only [sz_eq hψ]
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top h1

end Size

end IGBlueprint.Lib.N22_1Weight
