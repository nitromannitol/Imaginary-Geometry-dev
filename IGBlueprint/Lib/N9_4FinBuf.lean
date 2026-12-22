import IGBlueprint.Lib.N9_4FinPkt
import IGBlueprint.Lib.N8_1FinFit

/-!
# Node 9.4: the walks in the pocket of a middle path depend continuously on the path

`pair_tendsto`: the laws of the pair of arcs of the double pass are weakly continuous in the wall.
`buf_lim`: the laws `bufferedWalks k s u M` are weakly continuous in the middle path `M`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N8_1Fin (CC Base Dbl dbl_of Mov AeFit fold fold_mem fold_eq continuous_fold mvU
  mvU_valid inSide_eq_mv down_facts bk bk_eq)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local instance : CompactSpace N3_2.BankDomain :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- Weak convergence from lower semicontinuity of the means of nonnegative tests. -/
theorem weak_of_low {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    (h : ∀ g : X → ℝ≥0∞, Continuous g → ∀ M : ℝ≥0∞, M ≠ ⊤ → (∀ c, g c ≤ M) → ∀ a < ∫⁻ c, g c ∂μ,
      ∀ᶠ n in atTop, a < ∫⁻ c, g c ∂ν n) {f : X → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ c, |f c| ≤ C) : Tendsto (fun n => ∫ c, f c ∂ν n) atTop (𝓝 (∫ c, f c ∂μ)) := by
  have low : ∀ f : X → ℝ, Continuous f → (∀ c, |f c| ≤ C) → ∀ a < ∫ c, f c ∂μ,
      ∀ᶠ n in atTop, a < ∫ c, f c ∂ν n := by
    intro f hf hC a ha
    have hpos : ∀ c, 0 ≤ f c + C := fun c => by linarith [(abs_le.1 (hC c)).1]
    have hint : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], Integrable f ρ := fun ρ _ =>
      Integrable.of_bound hf.measurable.aestronglyMeasurable C (.of_forall hC)
    have hl : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ],
        ∫⁻ c, ENNReal.ofReal (f c + C) ∂ρ = ENNReal.ofReal (∫ c, f c ∂ρ + C) := fun ρ _ => by
      have h1 := ofReal_integral_eq_lintegral_ofReal (f := fun c => f c + C)
        ((hint ρ).add (integrable_const C)) (.of_forall hpos)
      rw [← h1, integral_add (hint ρ) (integrable_const C)]
      simp
    have h0 : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], 0 ≤ ∫ c, f c ∂ρ + C := fun ρ _ => by
      have : ∫ c, (f c + C) ∂ρ = ∫ c, f c ∂ρ + C := by
        rw [integral_add (hint ρ) (integrable_const C)]; simp
      rw [← this]
      exact integral_nonneg hpos
    rcases lt_or_ge (a + C) 0 with h1 | h1
    · exact .of_forall fun n => by linarith [h0 (ν n)]
    · have h2 := h (fun c => ENNReal.ofReal (f c + C))
        (ENNReal.continuous_ofReal.comp (hf.add continuous_const)) (ENNReal.ofReal (C + C))
        ENNReal.ofReal_ne_top
        (fun c => ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hC c)).2]))
        (ENNReal.ofReal (a + C)) (by
          rw [hl μ]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
      filter_upwards [h2] with n hn
      rw [hl (ν n)] at hn
      by_contra hcon
      exact absurd hn (not_lt.2 (ENNReal.ofReal_le_ofReal (by linarith [not_lt.1 hcon])))
  refine tendsto_order.2 ⟨low f hf hC, fun a ha => ?_⟩
  filter_upwards [low (fun c => -f c) hf.neg (fun c => by rw [abs_neg]; exact hC c) (-a)
    (by rw [integral_neg]; linarith)] with n hn
  rw [integral_neg] at hn
  linarith

variable {k : ℝ} {s : Side}

theorem dwl_prob {u : Wall} (hD : Dbl k s u) : IsProbabilityMeasure (directWalkLaw k s u) := by
  have := hD.prob
  exact (Measure.isProbabilityMeasure_map_iff hD.meas).2 hD.prob

/-- **The laws of the two arcs converge.** -/
theorem pair_tendsto (H : ∀ u : Wall, u.valid → Base k s u) (hk : ordinary k) (hF : ∀ s, AeFit k s)
    {u : Wall} {v : ℕ → Wall} (hv : Mov u v) (hvv : ∀ n, (v n).valid) {f : WalkPair → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ c, |f c| ≤ C) :
    Tendsto (fun n => ∫ c, f c ∂directWalkLaw k s (v n)) atTop (𝓝 (∫ c, f c ∂directWalkLaw k s u)) := by
  have hD : Dbl k s u := dbl_of (H u hv.1)
  have hDv : ∀ n, Dbl k s (v n) := fun n => dbl_of (H _ (hvv n))
  have := dwl_prob hD
  have := fun n => dwl_prob (hDv n)
  have e : ∀ {u : Wall}, Dbl k s u → ∀ g : WalkPair → ℝ≥0∞, Continuous g →
      ∫⁻ c, g c ∂directWalkLaw k s u = E2 k s g u := fun hD g hg =>
    lintegral_map' hg.measurable.aemeasurable hD.meas
  refine weak_of_low (fun g hg M hM hgM a ha => ?_) hf hC
  rw [e hD g hg] at ha
  filter_upwards [lower2 hk hF hg hM hgM hv hD hDv ha] with n hn
  rwa [e (hDv n) g hg]

/-- Converging charts move all curves of the closed half-plane by little. -/
theorem map_unif {f : ℕ → SphereMap} {g : SphereMap} (h : CC f g)
    (hf : ∀ n, ContinuousOn (f n) (closure half)) (hg : ContinuousOn g (closure half)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ c : Curve, c.trace ⊆ closure half →
      dist (c.map (f n)) (c.map g) ≤ ε := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  filter_upwards [Metric.tendsto_nhds.1 (h.bk hf hg) (ε / 4) (by positivity)] with n h4 c hc
  rw [N17_2Chart.map_eq hK hc (hf n), N17_2Chart.map_eq hK hc hg, CurveBorel.dist_ofRaw]
  refine (CurveBorel.matchCost_le_dist _ _).trans ?_
  have h5 : dist (N17_2Chart.comp (f n) c.rep (hf n) fun u => hc (N17_2Chart.rep_mem_trace c u))
      (N17_2Chart.comp g c.rep hg fun u => hc (N17_2Chart.rep_mem_trace c u)) ≤ ε / 4 := by
    refine (ContinuousMap.dist_le (by positivity)).2 fun u => ?_
    have h6 := (ContinuousMap.dist_apply_le_dist (f := bk (f n)) (g := bk g)
      ⟨c.rep u, hc (N17_2Chart.rep_mem_trace _ u)⟩).trans h4.le
    rwa [bk_eq (hf n), bk_eq hg] at h6
  have h6 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h5 h6, Real.pi_le_four]

/-- Both arcs under a chart. -/
def wmap (χ : SphereMap) (ab : WalkPair) : WalkPair := (ab.1.map (χ ∘ fold), ab.2.map (χ ∘ fold))

theorem wmap_cont {χ : SphereMap} (h : ContinuousOn χ (closure half)) : Continuous (wmap χ) := by
  have hm : Continuous fun d : Curve => d.map (χ ∘ fold) :=
    N17_2Chart.continuous_mapCurve (h.comp_continuous continuous_fold fold_mem)
  exact (hm.comp continuous_fst).prodMk (hm.comp continuous_snd)

theorem map_fold {χ : SphereMap} {d : Curve} (hd : d.trace ⊆ closure half) : d.map (χ ∘ fold) = d.map χ :=
  N17_2Chart.map_congr hd fun p hp => by
    show χ (fold p) = χ p
    rw [fold_eq hp]

theorem dwl_sub {u : Wall} (hB : Base k s u) : ∀ᵐ ab ∂directWalkLaw k s u,
    ab.1.trace ⊆ closure half ∧ ab.2.trace ⊆ closure half := by
  have hcl := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  refine (ae_map_iff (dbl_of hB).meas ((measurable_fst hcl).inter (measurable_snd hcl))).2 ?_
  filter_upwards [down_facts hB] with h hh using ⟨hh.1, hh.2.1⟩

theorem buf_eq {u : Wall} {M : Curve} (hB : Base k s (u.inSide (incident M s.sign)))  :
    bufferedWalks k s u M = (directWalkLaw k s (u.inSide (incident M s.sign))).map
      (wmap (incident M s.sign).chart) := by
  refine Measure.map_congr ?_
  filter_upwards [dwl_sub hB] with ab hab
  exact Prod.ext (map_fold hab.1).symm (map_fold hab.2).symm

theorem inSide_valid {M : Curve} (hM : Middle M) {u : Wall} (hu : u.valid) :
    (u.inSide (incident M s.sign)).valid := by
  obtain ⟨T, h0, hT⟩ := inSide_eq_mv hM s
  rw [hT u hu]
  exact mvU_valid h0 hu

/-- The walls seen from converging pockets converge. -/
theorem inSide_mov {M : ℕ → Curve} {M' : Curve} (tM : Tendsto M atTop (𝓝 M')) (hM : ∀ n, Middle (M n))
    (hM' : Middle M') {u : Wall} (hu : u.valid) :
    Mov (u.inSide (incident M' s.sign)) fun n => u.inSide (incident (M n) s.sign) := by
  refine ⟨inSide_valid hM' hu, .of_forall fun n => ⟨inSide_valid (hM n) hu, rfl, ?_⟩, fun i => ?_⟩
  · simp [Wall.inSide, List.map_map, Function.comp_def]
  have key : ∀ N : Curve, ((u.inSide (incident N s.sign)).steps.getD i (0, 0)).1 =
      if h : i < u.steps.length then
        |(incident N s.sign).realInv ((incident N s.sign).side.sign * (u.steps[i]).1)| else 0 := by
    intro N
    unfold Wall.inSide
    split_ifs with h
    · simp [List.getD_eq_getElem?_getD, h]
    · simp [List.getD_eq_getElem?_getD, h]
  simp only [key]
  split_ifs with h
  · set x := (u.steps[i]).1 with hx
    have hx0 : 0 < x := ((N7_3Fin.valid_iff u).1 hu).2 _ (List.getElem_mem h)
    refine Tendsto.abs ?_
    have hsd : ∀ {N : Curve}, Middle N → (incident N s.sign).side = s := fun hN => by
      rw [(middle_opp hN s).side, opp_opp']
    have hinv : ∀ {N : Curve}, Middle N → ∃ y : ℝ, (incident N s.sign).chart (realPt y) = realPt (s.sign * x) ∧
        (incident N s.sign).realInv (s.sign * x) = y := fun {N} hN => by
      have h1 := middle_opp hN s
      have h2 : realPt (s.sign * x) ∈ (incident N s.sign).base := by
        rw [h1.base, opp_opp']
        exact ⟨_, by show 0 < s.sign * (s.sign * x); rw [← mul_assoc, sign_sq, one_mul]; exact hx0, rfl⟩
      obtain ⟨_, ⟨y, -, rfl⟩, h3⟩ := h2
      refine ⟨y, h3, ?_⟩
      unfold Pocket.realInv
      rw [← h3, N6_4Fin.inverseOn_eq h1.emb.inj (realPt_mem _)]
      rfl
    simp only [hsd hM', fun n => hsd (hM n)]
    obtain ⟨y', h1, h2⟩ := hinv hM'
    choose y h3 h4 using fun n => hinv (hM n)
    rw [h2, funext h4]
    refine N8_1Fin.tendsto_realPt ((pocket_lim tM hM hM' s).inv (middle_opp hM' s).emb.inj
      (fun n => realPt_mem _) (realPt_mem _) ?_)
    rw [h1, funext h3]
    exact tendsto_const_nhds
  · exact tendsto_const_nhds

/-- **The walks in the pocket are weakly continuous in the middle path.** -/
theorem buf_lim (H : ∀ u : Wall, u.valid → Base k s u) (hk : ordinary k) {u : Wall} (hu : u.valid)
    {M : ℕ → Curve} {M' : Curve} (tM : Tendsto M atTop (𝓝 M')) (hM : ∀ n, Middle (M n))
    (hM' : Middle M') {g : WalkPair → ℝ} (hg : LipT g) :
    Tendsto (fun n => ∫ c, g c ∂bufferedWalks k s u (M n)) atTop
      (𝓝 (∫ c, g c ∂bufferedWalks k s u M')) := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := hg
  have hB : ∀ {N : Curve}, Middle N → Base k s (u.inSide (incident N s.sign)) := fun hN =>
    H _ (inSide_valid hN hu)
  have hc : ∀ {N : Curve}, Middle N → ContinuousOn (incident N s.sign).chart (closure half) := fun hN =>
    (middle_opp hN s).emb.cont
  have e : ∀ {N : Curve}, Middle N → ∫ c, g c ∂bufferedWalks k s u N =
      ∫ c, g (wmap (incident N s.sign).chart c) ∂directWalkLaw k s (u.inSide (incident N s.sign)) :=
    fun hN => by
      rw [buf_eq (hB hN), integral_map (wmap_cont (hc hN)).measurable.aemeasurable
        hK.continuous.measurable.aestronglyMeasurable]
  simp only [e hM', fun n => e (hM n)]
  have h1 := pair_tendsto H hk (N8_1Fin.aeFit hk) (inSide_mov (s := s) tM hM hM' hu)
    (fun n => inSide_valid (hM n) hu) (hK.continuous.comp (wmap_cont (hc hM'))) (fun c => hC _)
  have h2 : Tendsto (fun n =>
      ∫ c, g (wmap (incident (M n) s.sign).chart c) ∂directWalkLaw k s (u.inSide (incident (M n) s.sign)) -
      ∫ c, g (wmap (incident M' s.sign).chart c) ∂directWalkLaw k s (u.inSide (incident (M n) s.sign)))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hK0 : (0 : ℝ) ≤ K := K.2
    filter_upwards [map_unif (pocket_lim tM hM hM' s) (fun n => hc (hM n)) (hc hM')
      (show 0 < ε / (2 * (K + 1)) by positivity)] with n hn
    have hD := dbl_of (hB (hM n))
    have := dwl_prob hD
    have hi : ∀ {N : Curve}, Middle N → Integrable (fun c => g (wmap (incident N s.sign).chart c))
        (directWalkLaw k s (u.inSide (incident (M n) s.sign))) := fun hN =>
      Integrable.of_bound (hK.continuous.comp (wmap_cont (hc hN))).measurable.aestronglyMeasurable C
        (.of_forall fun c => hC _)
    rw [dist_zero_right, ← integral_sub (hi (hM n)) (hi hM')]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ε / 2) ?_) ?_
    · filter_upwards [dwl_sub (hB (hM n))] with ab hab
      have h3 : dist (wmap (incident (M n) s.sign).chart ab) (wmap (incident M' s.sign).chart ab) ≤
          ε / (2 * (K + 1)) := by
        refine max_le ?_ ?_
        · show dist (ab.1.map _) (ab.1.map _) ≤ _
          rw [map_fold hab.1, map_fold hab.1]; exact hn _ hab.1
        · show dist (ab.2.map _) (ab.2.map _) ≤ _
          rw [map_fold hab.2, map_fold hab.2]; exact hn _ hab.2
      rw [← dist_eq_norm]
      refine (hK.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left h3 hK0).trans ?_)
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    · simp; linarith
  simpa using h2.add h1

end IGBlueprint.Lib.N9_4Fin
