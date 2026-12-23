import IGBlueprint.Lib.N62_6FinQKEvt

/-!
# Node 62.6, the corner of a pocket: the estimate for one pocket

`near_kernel`: under a law of the field for which the fields in the pockets of `c` are the Gaussian fields of node 4.5, for a pocket `p` with `p.last < 1`, a neighbourhood
`F` of its entry and `δ < 1`, some rational `v'` on the base has the property that the line from `v'` meets `c`, staying in `F` until then, with probability above `δ`.

The pocket is read in a coordinate scaled by `a`, from the base point `side.sign * 1`. For constant data the word of this reading does not depend on `a`, hence the path
escapes before leaving the ball of radius `n` with probability above `δ`, for one `n` and all `a`. For small `a` the chart maps this ball into `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin.Qk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin

variable {p : Pocket} {c : Curve} {k c₀ φ v : ℝ}

theorem leg_two (hk : 0 < k) (hC : |c₀ + φ * chi k| < lam k) (v' : ℝ) {S : Set Sph} {u : ℝ} :
    ∀ s : Side, ∀ x ∈ s.ray, realPt (x + v' - u) ∈ S → -2 < ((two c₀ c₀).word k v' φ).cum s |x| :=
  fun s x _ _ => (legal_two hk hC v').2 s |x| (abs_nonneg x)

/-- The word of the reading, from the base point `side.sign * 1`. -/
def wor (s : Side) (k C : ℝ) : Word := (fla s C (lam k)).word k (s.sign * 1) 0

theorem wor_flank (hp : p.ofChord c) (hk : 0 < k) (hC : |c₀ + φ * chi k| < lam k) : FlankWord p.side.opp 1 (wor p.side k (c₀ + φ * chi k)) := by
  have h := pword_flank hp hk (two_valid c₀ c₀) (u := 0) (θ := φ) one_pos (v := p.atReal (p.side.sign * 1) + 0) (by ring) (leg_two hk hC _)
  rwa [pword_two hp hk] at h

/-- **The path escapes before it leaves a large ball.** -/
theorem exists_ball (hk : flowing k) {s : Side} {w : Word} (hw : FlankWord s 1 w) (hP : IsProbabilityMeasure (w.field k)) {δ : ℝ≥0∞} (hδ : δ < 1) :
    ∃ n : ℕ, δ < w.field k {g | Bnd (flk s 1) (bal n) (graphPath k w g)} := by
  have hesc : ∀ᵐ g ∂w.field k, Esc s 1 (graphPath k w g) := by
    have h1 := ae_esc hk hw
    have h2 := N15_6.hasLawOn_graphPath hk.1 hw.ready.1
    rw [← h2.2] at h1
    exact ae_of_ae_map h2.1 h1
  have h1 := tendsto_measure_iUnion_atTop (μ := w.field k) (s := fun n : ℕ => {g | Bnd (flk s 1) (bal n) (graphPath k w g)})
    fun i j hij g hg => bnd_mono (by exact_mod_cast hij) hg
  have h3 : (⋃ n : ℕ, {g | Bnd (flk s 1) (bal n) (graphPath k w g)}) ∈ ae (w.field k) := hesc.mono fun g hg => mem_iUnion.2 (exists_bnd hg)
  have h2 : w.field k (⋃ n : ℕ, {g | Bnd (flk s 1) (bal n) (graphPath k w g)}) = 1 := by
    rw [measure_congr (eventuallyEqSet_univ.2 h3), measure_univ]
  rw [h2] at h1
  exact (h1.eventually (lt_mem_nhds hδ)).exists

/-- **The estimate for one pocket.** -/
theorem near_kernel (hk : flowing k) (h41 : Local41 k) (hC : |c₀ + φ * chi k| < lam k) (hp : p.ofChord c) (hl : p.last < 1)
    {μ : Measure HField} [IsProbabilityMeasure μ] (hP : PocketFields k ((two c₀ c₀).word k v φ) c μ)
    (Φ : ∀ v' : ℚ, Fam k ((two c₀ c₀).word k v' φ)) (hgood : ∀ v' : ℚ, ∀ᵐ h ∂μ, (Φ v').good (shiftField (v' - v) h))
    {F : Set Sph} (hF : F ∈ 𝓝 (c.run p.first)) {δ : ℝ≥0∞} (hδ : δ < 1) :
    ∃ v' : ℚ, realPt (v' - v) ∈ p.base ∧ δ < μ {h | Nea (v' - v) F c (graphPath k ((two c₀ c₀).word k v' φ) (shiftField (v' - v) h))} := by
  have hk0 := hk.1
  have hfl := wor_flank (φ := φ) hp hk0 hC
  set w₁ := wor p.side k (c₀ + φ * chi k) with hw₁
  have hlaw : ∀ q : Pocket, q.ofChord c → q.side = p.side → q.last < 1 → Measurable (q.inPocket k) ∧
      μ.map (fun h => shiftField (q.side.sign * 1) (q.inPocket k h)) = w₁.field k := by
    intro q hq hs hl
    obtain ⟨h1, h2⟩ := pocket_law hq hk0 _ 1 (hP.1 q ⟨hq, Or.inl hl⟩)
    refine ⟨h1, ?_⟩
    rw [h2, pword_two hq hk0, hs]; rfl
  have hprob : IsProbabilityMeasure (w₁.field k) := by
    obtain ⟨h1, h2⟩ := hlaw p hp rfl hl
    rw [← h2]
    exact (Measure.isProbabilityMeasure_map_iff ((measurable_shiftField _).comp h1).aemeasurable).2 inferInstance
  obtain ⟨n, hn⟩ := exists_ball hk hfl hprob hδ
  -- the chart maps small half discs into `F`
  obtain ⟨hcont, -, -, -, -⟩ := N5_2L.pocket_chart hp
  have h0 : p.chart (pt 0) = c.run p.first := hp.2.2.2.2.1.1.2.1
  obtain ⟨r, hr, hrF⟩ : ∃ r > 0, ∀ z : ℂ, ‖z‖ < r → pt z ∈ closure half → p.chart (pt z) ∈ F := by
    have h1 : p.chart ⁻¹' F ∈ 𝓝[closure half] (pt 0) := hcont (pt 0) N17_2Chart.pt_zero_mem (by rw [h0]; exact hF)
    obtain ⟨O, hO, hOF⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (x := (0:ℂ)) hO)
    exact ⟨r, hr, fun z hz hz' => hOF ⟨hrO (mem_ball_zero_iff.2 hz), hz'⟩⟩
  obtain ⟨a, ha, har, v', hv'⟩ := exists_scale hp v (δ := r / (n + 2)) (by positivity)
  have ha' : a * (n + 1) < r := by
    rw [lt_div_iff₀ (by positivity)] at har
    nlinarith
  obtain ⟨q, hq, hs, hlq, hch⟩ := exists_sca hp ha
  have hql : q.last < 1 := hlq ▸ hl
  have hy : q.atReal (q.side.sign * 1) = v' - v := by
    rw [← hv', hs]
    show (value (q.chart (realPt (p.side.sign * 1)))).re = (value (p.chart (realPt (p.side.sign * a)))).re
    rw [hch _ (N9_8.realPt_mem_closure_half _)]
    congr 3
    show dilation a (pt ((p.side.sign * 1 : ℝ) : ℂ)) = pt ((p.side.sign * a : ℝ) : ℂ)
    rw [PocketExist.dilation_pt]
    congr 1; push_cast; ring
  have hqF : ∀ z : ℂ, pt z ∈ closure half → ‖z‖ ≤ n + 1 → q.chart (pt z) ∈ F := by
    intro z hz hzn
    have h1 := PocketExist.mapsTo_dil_closure ha hz
    rw [PocketExist.dilation_pt] at h1
    rw [hch _ hz, PocketExist.dilation_pt]
    refine hrF _ ?_ h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left hzn ha.le).trans_lt ha'
  have hb : realPt (v' - v) ∈ p.base := by
    rw [← hv']; exact base_atReal hp (sign_mem p.side ha)
  refine ⟨v', hb, hn.trans_le ?_⟩
  have hww : pword hq ((two c₀ c₀).word k v φ) k 1 = w₁ := by rw [pword_two hq hk0, hs]; rfl
  obtain ⟨hm, hlq'⟩ := hlaw q hq hs hql
  have hfol := N6_3Fin.follow_kernel (b := two c₀ c₀) (u := v) (v := v') (θ := φ) hq hk0 h41 (two_valid c₀ c₀) one_pos hy
    (N5_2.ready_of_legal (legal_two hk0 hC v')) (by rw [hww]; exact hfl.ready) (Φ v') (hP.1 q ⟨hq, Or.inl hql⟩) (hgood v')
  rw [hww] at hfol
  have hHm : Measurable fun h => shiftField (q.side.sign * 1) (q.inPocket k h) := (measurable_shiftField _).comp hm
  have hA : MeasurableSet {g | Bnd (flk p.side.opp 1) (bal n) (graphPath k w₁ g)} :=
    (N15_6.fieldGraph_graphPath hk0 hfl.ready.1).1 (measurableSet_bnd (isClosed_flk _ _) (isClosed_bal _))
  have hesc : ∀ᵐ g ∂w₁.field k, Esc p.side.opp 1 (graphPath k w₁ g) := by
    have h1 := ae_esc hk hfl
    have h2 := N15_6.hasLawOn_graphPath hk0 hfl.ready.1
    rw [← h2.2] at h1
    exact ae_of_ae_map h2.1 h1
  rw [← hlq', Measure.map_apply hHm hA]
  rw [← hlq'] at hesc
  refine measure_mono_ae ?_
  filter_upwards [hfol, ae_of_ae_map hHm.aemeasurable hesc] with h h1 h2 h3
  obtain ⟨he0, he, hf⟩ := h1
  exact near_det hq he0 he (by rw [congrArg Side.opp hs]; exact h2) (by rw [congrArg Side.opp hs]; exact h3) hf hqF

end IGBlueprint.Lib.N62_6Fin.Qk
