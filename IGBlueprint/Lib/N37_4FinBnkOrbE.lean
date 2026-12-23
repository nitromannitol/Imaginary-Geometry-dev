import IGBlueprint.Lib.N37_4FinBnkStp
import IGBlueprint.Lib.N20_1R
import IGBlueprint.Lib.N40_2RepStep
import IGBlueprint.Lib.N21_2FinBase

/-!
# Node 37.4, `OrbitStep`: the disc field makes the path miss a set with positive probability

`avW K`: a Borel set of drivers; for a generated path with continuous tip it says that the tip misses the compact set `K`. `orb_pos`: by
`RadialMiss` the path read from the disc field with a reciprocal word has its driver in `avW K` with positive probability.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N20_1T (tipM tipM_eq measurable_tipM)
open IGBlueprint.Lib.N40_2Rep (Choice dlaw rlaw fieldLaw dlaw_coupling)

/-- The drivers whose tip misses `K`, read at rational times. -/
def avW (K : Set ℂ) : Set Angle :=
  {g | ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) n → tipM (q : ℝ).toNNReal g ∉ Metric.thickening (1 / ((m : ℝ) + 1)) K}

theorem measurableSet_avW (K : Set ℂ) : MeasurableSet (avW K) := by
  have : avW K = ⋂ n : ℕ, ⋃ m : ℕ, ⋂ q : ℚ, ⋂ _ : (q : ℝ) ∈ Icc (0 : ℝ) n,
      ((fun g => tipM (q : ℝ).toNNReal g) ⁻¹' Metric.thickening (1 / ((m : ℝ) + 1)) K)ᶜ := by
    ext g; simp [avW]
  rw [this]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    ((measurable_tipM _) Metric.isOpen_thickening.measurableSet).compl

theorem avW_iff {K : Set ℂ} (hK : IsCompact K) {g : Angle} (hg : Continuous g) (hgen : ∀ t, diskGenerated g t)
    (hc : Continuous (radialTip g)) : g ∈ avW K ↔ ∀ t, radialTip g t ∉ K := by
  constructor
  · intro h t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
    obtain ⟨m, hm⟩ := h n
    have hO : IsOpen {u : ℝ | u < n ∧ radialTip g u.toNNReal ∈ Metric.thickening (1 / ((m : ℝ) + 1)) K} :=
      isOpen_Iio.inter (Metric.isOpen_thickening.preimage (hc.comp continuous_real_toNNReal))
    have htO : (t : ℝ) ∈ {u : ℝ | u < n ∧ radialTip g u.toNNReal ∈ Metric.thickening (1 / ((m : ℝ) + 1)) K} :=
      ⟨hn, by rw [Real.toNNReal_coe]; exact Metric.self_subset_thickening (by positivity) _ ht⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ htO
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (t : ℝ) < t + ε by linarith)
    have h3 := hb (show (q : ℝ) ∈ Metric.ball (t : ℝ) ε by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact hm q ⟨t.2.trans h1.le, h3.1.le⟩ (by rw [tipM_eq hg (hgen _)]; exact h3.2)
  · intro h n
    have hcomp : IsCompact (radialTip g '' Icc 0 (n : ℝ≥0)) := isCompact_Icc.image hc
    have hd : Disjoint (radialTip g '' Icc 0 (n : ℝ≥0)) K := disjoint_left.2 (by rintro _ ⟨t, -, rfl⟩ ht; exact h t ht)
    obtain ⟨δ, hδ, hdd⟩ := hd.symm.exists_thickenings hK hcomp.isClosed
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun q hq hmem => ?_⟩
    rw [tipM_eq hg (hgen _)] at hmem
    refine disjoint_left.1 hdd (Metric.thickening_mono hm.le K hmem) (Metric.self_subset_thickening hδ _ ⟨_, ⟨zero_le, ?_⟩, rfl⟩)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq.1]; exact hq.2

/-- **The path read from the disc field misses the set with positive probability.** -/
theorem orb_pos (hR : RadialMiss) {p : Seed} (hp : p.good) (hq : flowing p.q) {U X : ℝ} (hX : X ∈ Ioo 0 (2 * π)) {K : Set ℂ} (hK : IsCompact K)
    (hs : K ⊆ closure D) (ho : Opn K (-U)) {G : CircleWord → DiskField → Radial} (hG : Choice p G)
    (hl : (CircleWord.reciprocal (-U) (-(U + X)) p.ρ).legal) :
    fieldLaw p (CircleWord.reciprocal (-U) (-(U + X)) p.ρ) {b | (G (CircleWord.reciprocal (-U) (-(U + X)) p.ρ) b).W ∈ avW K} ≠ 0 := by
  set a := CircleWord.reciprocal (-U) (-(U + X)) p.ρ with ha
  have hx : -(U + X) + 2 * π - -U ∈ Ioo 0 (2 * π) := ⟨by linarith [hX.2], by linarith [hX.1]⟩
  have h1 := hR p.q p.ρ (-p.μ) (-U) _ hq hp.2 hx K hK hs ho
  have hm := measurableSet_avW K
  have h2 : (OneRadial p.q p.ρ (-p.μ) (-U) (-(U + X) + 2 * π - -U)).map Radial.W (avW K) ≠ 0 := by
    rw [Measure.map_apply N20_1R.measurable_W hm]
    refine fun h0 => h1.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, N20_1G.good (μ := -p.μ) (w := -U) hq.1 hp.2 (Ioo_subset_Icc_self hx)]
      with r h3 ⟨h4, h5, h6, _⟩ h7
    have hgen : ∀ t, diskGenerated r.W t := fun t => h5.2 t (by rw [h4]; exact ENNReal.coe_lt_top)
    exact h3 ((avW_iff hK h6 hgen (by
      have := h5.1
      rw [h4] at this
      rwa [show {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤} = univ from eq_univ_of_forall fun t => ENNReal.coe_lt_top, continuousOn_univ] at this)).2 h7)
  rw [← N20_1R.REC p.q p.ρ (-p.μ) (-U) (-(U + X)) hp.2 (Ioo_subset_Icc_self hx), N21_2Fin.neg_mu] at h2
  obtain ⟨c1, c2⟩ := dlaw_coupling (p := p) hq.1 hl.1
  have c1' : (dlaw p a).map Prod.fst = radial p.q (p.b / Real.sqrt p.q) a := c1
  rw [← c1', Measure.map_apply N20_1R.measurable_W hm, Measure.map_apply measurable_fst (N20_1R.measurable_W hm)] at h2
  intro h0
  have hmG : MeasurableSet {b | (G a b).W ∈ avW K} := (N20_1R.measurable_W.comp (hG.ver a hl).1) hm
  rw [← c2, Measure.map_apply measurable_snd hmG] at h0
  refine h2 (measure_eq_zero_iff_ae_notMem.2 ?_)
  have h3 : ∀ᵐ x ∂dlaw p a, G a x.2 = x.1 := (hG.ver a hl).2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, h3] with x h4 h5 h6
  exact h4 (show (G a x.2).W ∈ avW K by rw [h5]; exact h6)

end IGBlueprint.Lib.N37_4Fin
