import IGBlueprint.Lib.N62_6FinQKEnd
import IGBlueprint.Lib.N79_1CovLaw

/-!
# Node 79.1, the pocket theorem: the two corners of a pocket, for constant data

The base points are taken from a dense family `e`. `near_entry` and `near_exit`: under the law of the field given `c`, a line from some base point `e i` of a bounded pocket of
`c` meets `c`, and stays until then in a given neighbourhood of the entry (of the exit) of the pocket. These are `N62_6Fin.Qk.near_kernel` and `N79_1Cov.exit_kernel`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N62_6Fin
open IGBlueprint.Lib.N62_6Fin.Qk
open IGBlueprint.Lib.N79_1Cov (Evt exit_radius evt_of_rch exit_kernel)

variable {p : Pocket} {c : Curve} {k c₀ φ v : ℝ} {ι : Type} {e : ι → ℝ}

/-- **Base points from the family**, with the parameter in a given interval. -/
theorem exists_par (he : DenseRange e) (hp : p.ofChord c) (v : ℝ) {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) :
    ∃ a, 0 < a ∧ A < a ∧ a < B ∧ ∃ i, p.atReal (p.side.sign * a) = e i - v := by
  have hc : ContinuousOn (fun a : ℝ => p.atReal (p.side.sign * a) + v) (Ioo A B) := by
    intro a ha
    obtain ⟨d, -, hd⟩ := atReal_deriv hp (sign_mem p.side (hA.trans_lt ha.1))
    have h1 : ContinuousAt (fun a : ℝ => p.side.sign * a) a := by fun_prop
    exact ((ContinuousAt.comp (g := p.atReal) hd.continuousAt h1).add continuousAt_const).continuousWithinAt
  have ho := (isPreconnected_Ioo.image _ hc).ordConnected
  obtain ⟨u, hu1, hu2⟩ := exists_between hAB
  obtain ⟨w, hw1, hw2⟩ := exists_between hu2
  have hne : p.atReal (p.side.sign * u) + v ≠ p.atReal (p.side.sign * w) + v := by
    intro h
    have h1 := (atReal_mono hp).injOn (sign_mem p.side (hA.trans_lt hu1)) (sign_mem p.side ((hA.trans_lt hu1).trans hw1)) (add_right_cancel h)
    have h2 : p.side.sign * (p.side.sign * u) = p.side.sign * (p.side.sign * w) := by rw [h1]
    rw [← mul_assoc, ← mul_assoc, N5_2Fin.sign_sq', one_mul, one_mul] at h2
    linarith
  obtain ⟨i, hi⟩ := he.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (min_lt_max.2 hne))
  obtain ⟨a, ha, ha'⟩ := ho.uIcc_subset (mem_image_of_mem _ ⟨hu1, hu2⟩) (mem_image_of_mem _ ⟨hu1.trans hw1, hw2⟩) ⟨hi.1.le, hi.2.le⟩
  exact ⟨a, hA.trans_lt ha.1, ha.1, ha.2, i, by linarith [show p.atReal (p.side.sign * a) + v = e i from ha']⟩

/-- **The estimate for one pocket.** -/
theorem near_entry (hk : flowing k) (h41 : Local41 k) (hC : |c₀ + φ * chi k| < lam k) (hp : p.ofChord c) (hl : p.last < 1)
    {μ : Measure HField} [IsProbabilityMeasure μ] (hP : PocketFields k ((two c₀ c₀).word k v φ) c μ)
    (he : DenseRange e) (Φ : ∀ i : ι, Fam k ((two c₀ c₀).word k (e i) φ)) (hgood : ∀ i : ι, ∀ᵐ h ∂μ, (Φ i).good (shiftField (e i - v) h))
    {F : Set Sph} (hF : F ∈ 𝓝 (c.run p.first)) {δ : ℝ≥0∞} (hδ : δ < 1) :
    ∃ i : ι, realPt (e i - v) ∈ p.base ∧ δ < μ {h | Nea (e i - v) F c (graphPath k ((two c₀ c₀).word k (e i) φ) (shiftField (e i - v) h))} := by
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
  obtain ⟨hcont, _, _, _, _⟩ := N5_2L.pocket_chart hp
  have h0 : p.chart (pt 0) = c.run p.first := hp.2.2.2.2.1.1.2.1
  obtain ⟨r, hr, hrF⟩ : ∃ r > 0, ∀ z : ℂ, ‖z‖ < r → pt z ∈ closure half → p.chart (pt z) ∈ F := by
    have h1 : p.chart ⁻¹' F ∈ 𝓝[closure half] (pt 0) := hcont (pt 0) N17_2Chart.pt_zero_mem (by rw [h0]; exact hF)
    obtain ⟨O, hO, hOF⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (x := (0:ℂ)) hO)
    exact ⟨r, hr, fun z hz hz' => hOF ⟨hrO (mem_ball_zero_iff.2 hz), hz'⟩⟩
  obtain ⟨a, ha, _, har, i, hv'⟩ := exists_par he hp v le_rfl (B := r / (n + 2)) (by positivity)
  have ha' : a * (n + 1) < r := by
    rw [lt_div_iff₀ (by positivity)] at har
    nlinarith
  obtain ⟨q, hq, hs, hlq, hch⟩ := exists_sca hp ha
  have hql : q.last < 1 := hlq ▸ hl
  have hy : q.atReal (q.side.sign * 1) = e i - v := by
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
  have hb : realPt (e i - v) ∈ p.base := by
    rw [← hv']; exact base_atReal hp (sign_mem p.side ha)
  refine ⟨i, hb, hn.trans_le ?_⟩
  have hww : pword hq ((two c₀ c₀).word k v φ) k 1 = w₁ := by rw [pword_two hq hk0, hs]; rfl
  obtain ⟨hm, hlq'⟩ := hlaw q hq hs hql
  have hfol := N6_3Fin.follow_kernel (b := two c₀ c₀) (u := v) (v := e i) (θ := φ) hq hk0 h41 (two_valid c₀ c₀) one_pos hy
    (N5_2.ready_of_legal (legal_two hk0 hC (e i))) (by rw [hww]; exact hfl.ready) (Φ i) (hP.1 q ⟨hq, Or.inl hql⟩) (hgood i)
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
  obtain ⟨he0, het, hf⟩ := h1
  exact near_det hq he0 het (by rw [congrArg Side.opp hs]; exact h2) (by rw [congrArg Side.opp hs]; exact h3) hf hqF

/-- **The estimate at the exit.** -/
theorem near_exit (hk : flowing k) (h41 : Local41 k) (hC : |c₀ + φ * chi k| < lam k) (hp : p.ofChord c) (hl : p.last < 1)
    {μ : Measure HField} [IsProbabilityMeasure μ] (hP : PocketFields k ((two c₀ c₀).word k v φ) c μ)
    (he : DenseRange e) (Φ : ∀ i : ι, Fam k ((two c₀ c₀).word k (e i) φ)) (hgood : ∀ i : ι, ∀ᵐ h ∂μ, (Φ i).good (shiftField (e i - v) h))
    {F : Set Sph} (hF : F ∈ 𝓝 (c.run p.last)) :
    ∀ᵐ h ∂μ, ∃ i : ι, realPt (e i - v) ∈ p.base ∧ Nea (e i - v) F c (graphPath k ((two c₀ c₀).word k (e i) φ) (shiftField (e i - v) h)) := by
  have hk0 := hk.1
  have hne : c₀ + φ * chi k ≠ p.side.sign * lam k := by
    intro h; rw [h] at hC
    have hl0 : 0 < lam k := (abs_nonneg _).trans_lt hC
    have e : |p.side.sign * lam k| = lam k := by rw [abs_mul, abs_of_pos hl0]; cases p.side <;> simp [Side.sign]
    exact absurd hC (by rw [e]; exact lt_irrefl _)
  have hFl := wor_flank (φ := φ) hp hk0 hC
  choose a ha0 han _ i hi using fun n : ℕ => exists_par he hp v (A := n) (B := n + 1) (Nat.cast_nonneg n) (by linarith)
  obtain ⟨R, hR⟩ := exit_radius hp hF
  have hconst : ∀ w ∈ p.side.ray, 1 < |w| → (pst hp ((two c₀ c₀).word k v φ) k).value w = c₀ + φ * chi k := by
    intro w hw _
    rw [pst_fla hp (two_marks c₀ v φ) fun y hy => two_heights hk0 c₀ v φ hy]
    exact ite_eq_left hw
  filter_upwards [exit_kernel hp hk h41 (two_valid c₀ c₀) one_pos hne hFl hconst ha0 (tendsto_atTop_mono (fun n => (han n).le) tendsto_natCast_atTop_atTop)
    hi (fun n => N5_2.ready_of_legal (legal_two hk0 hC _)) (fun n => Φ (i n)) (hP.1 p ⟨hp, Or.inl hl⟩) (fun n => hgood (i n))] with h hh
  obtain ⟨n, hn⟩ := hh R
  refine ⟨i n, by rw [← hi n]; exact base_atReal hp (sign_mem p.side (ha0 n)), ?_⟩
  obtain ⟨q, _, t, r, _, h2, h3⟩ := evt_of_rch (K := ∅) hp (fun _ _ h => h) hR hn
  exact ⟨t, h2 ▸ mem_range_self r, h3⟩

end IGBlueprint.Lib.N79_1Fed
