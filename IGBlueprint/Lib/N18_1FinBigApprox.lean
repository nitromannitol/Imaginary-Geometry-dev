import IGBlueprint.Lib.N18_1FinBigSplice
import IGBlueprint.Lib.N29_3
import InteractingSLE.Foundations.Loewner.YuanSimpleApprox

/-!
# Node 18.1: big chords approximate the path of every good stage

On `[0, S]` the trace is close to a simple arc `γ` in the half-plane (Yuan). Here `S` is a late time
at which the trace is farther out than ever before it was near. The arc is cut at a time `q` of its
greatest modulus, and at an early time `p` of its least modulus up to `q`, and gets radial ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open IGBlueprint.Lib.StrongMarkov (GoodSt)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem dist_pt_le (z w : ℂ) : dist (pt z) (pt w) ≤ π * ‖z - w‖ := by
  refine (CurveBorel.dist_le_sdist _ _).trans ((CurveBorel.sdist_le_pi_mul _ _).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  show ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) ≤ ‖z - w‖
  refine div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le ?_ ?_) <;>
  · rw [Real.one_le_sqrt]; nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖]

/-- **The two cuts.** A simple arc whose end is far out can be cut to a piece with radial ends:
early at `p`, where the modulus is least, and late at `q`, where it is greatest. -/
theorem exists_cuts {γ : ℝ → ℂ} {S T r : ℝ} (hc : ContinuousOn γ (Icc 0 S)) (h0 : γ 0 = 0)
    (hne : ∀ u ∈ Ioc 0 S, γ u ≠ 0) (hT : 0 ≤ T) (hTS : T < S) (hr : 0 < r)
    (hout : ∀ u ∈ Icc 0 T, ‖γ u‖ < ‖γ S‖) :
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ p ≤ r ∧ T < q ∧ q ≤ S ∧ ‖γ S‖ ≤ ‖γ q‖ ∧
      (∀ u ∈ Icc p q, ‖γ p‖ ≤ ‖γ u‖) ∧ ∀ u ∈ Icc p q, ‖γ u‖ ≤ ‖γ q‖ := by
  have hS : 0 < S := hT.trans_lt hTS
  have hcn : ContinuousOn (fun u => ‖γ u‖) (Icc 0 S) := hc.norm
  obtain ⟨q, hq, hqm⟩ := isCompact_Icc.exists_isMaxOn ⟨S, hS.le, le_rfl⟩ hcn
  have hqS : ‖γ S‖ ≤ ‖γ q‖ := hqm (show S ∈ Icc 0 S from ⟨hS.le, le_rfl⟩)
  have hTq : T < q := by
    by_contra h
    exact absurd (hout q ⟨hq.1, not_lt.1 h⟩) (not_lt.2 hqS)
  have hq0 : 0 < q := hT.trans_lt hTq
  set e := min r (q / 2) with he
  have he0 : 0 < e := lt_min hr (by linarith)
  have heq : e < q := (min_le_right _ _).trans_lt (by linarith)
  have hsub : Icc e q ⊆ Icc 0 S := Icc_subset_Icc he0.le hq.2
  obtain ⟨m, hm, hmm⟩ := isCompact_Icc.exists_isMinOn ⟨e, le_rfl, heq.le⟩ (hcn.mono hsub)
  have hm0 : 0 < ‖γ m‖ := norm_pos_iff.2 (hne m ⟨he0.trans_le hm.1, hm.2.trans hq.2⟩)
  -- an earlier point closer to zero
  obtain ⟨s, hs0, hse, hsm⟩ : ∃ s, 0 < s ∧ s < e ∧ ‖γ s‖ < ‖γ m‖ := by
    have h1 : Tendsto (fun u => ‖γ u‖) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun u => ‖γ u‖) (𝓝[Icc 0 S] 0) (𝓝 ‖γ 0‖) := hcn 0 ⟨le_rfl, hS.le⟩
      rw [h0, norm_zero] at h2
      refine h2.mono_left ?_
      rw [← nhdsWithin_Ioc_eq_nhdsGT hS]
      exact nhdsWithin_mono _ Ioc_subset_Icc_self
    obtain ⟨s, h3, h4⟩ := ((h1.eventually (gt_mem_nhds hm0)).and (Ioo_mem_nhdsGT he0)).exists
    exact ⟨s, h4.1, h4.2, h3⟩
  have hsub' : Icc s q ⊆ Icc 0 S := Icc_subset_Icc hs0.le hq.2
  obtain ⟨p, hp, hpm⟩ := isCompact_Icc.exists_isMinOn ⟨s, le_rfl, (hse.trans heq).le⟩ (hcn.mono hsub')
  have hps : ‖γ p‖ ≤ ‖γ s‖ := hpm (show s ∈ Icc s q from ⟨le_rfl, (hse.trans heq).le⟩)
  have hpe : p < e := by
    by_contra h
    have : ‖γ m‖ ≤ ‖γ p‖ := hmm (show p ∈ Icc e q from ⟨not_lt.1 h, hp.2⟩)
    linarith
  have hp0 : 0 < p := hs0.trans_le hp.1
  exact ⟨p, q, hp0, hpe.trans heq, hpe.le.trans (min_le_left _ _), hTq, hq.2, hqS,
    fun u hu => hpm (show u ∈ Icc s q from ⟨hp.1.trans hu.1, hu.2⟩),
    fun u hu => hqm (show u ∈ Icc 0 S from ⟨hp0.le.trans hu.1, hu.2.trans hq.2⟩)⟩

/-- **Uniform approximation in the clock of the trace**, from simple approximations on compact
time intervals. -/
theorem exists_big_close {η : ℝ≥0 → ℂ} (hη : Continuous η) (h0 : η 0 = 0)
    (hl : Tendsto (fun t => ‖η t‖) atTop atTop)
    (hap : ∀ S δ : ℝ, 0 < S → 0 < δ → ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 S) ∧ InjOn γ (Icc 0 S) ∧
      γ 0 = 0 ∧ MapsTo γ (Ioc 0 S) QuantumZipper.H ∧ ∀ u ∈ Icc 0 S, ‖γ u - η u.toNNReal‖ ≤ 2 * δ)
    {ε : ℝ} (hε : 0 < ε) : ∃ g, Big g ∧ ∀ t, dist (pt (g t)) (pt (η t)) ≤ ε := by
  obtain ⟨R, hR⟩ := N8_4Fin.far_near (half_pos hε)
  have hπ := Real.pi_pos
  set δ := min 1 (ε / (3 * π)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : π * (3 * δ) ≤ ε := by
    have : δ ≤ ε / (3 * π) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- a time `T` after which the trace is far out, and a later time `S` with a new record
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.eventually_ge_atTop (R + 1))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hη.continuousOn
  obtain ⟨S, hSM, hTS⟩ := ((hl.eventually_ge_atTop (M + 3)).and (eventually_gt_atTop T)).exists
  -- a time up to which the trace is near zero
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ≥0, (t : ℝ) ≤ r → ‖η t‖ ≤ δ := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ≥0), ‖η t‖ < δ := by
      have := (hη.norm.tendsto 0).eventually (gt_mem_nhds (show ‖η 0‖ < δ by rw [h0, norm_zero]; exact hδ0))
      exact this
    obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨r / 2, by linarith, fun t ht => (hr ?_).le⟩
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
    linarith
  have hS0 : (0 : ℝ) < S := lt_of_le_of_lt T.2 (NNReal.coe_lt_coe.2 hTS)
  obtain ⟨γ, hγc, hγi, hγ0, hγH, hγη⟩ := hap S (δ / 2) hS0 (by linarith)
  have hγη' : ∀ t : ℝ≥0, t ≤ S → ‖γ t - η t‖ ≤ δ := fun t ht => by
    have := hγη t ⟨t.2, NNReal.coe_le_coe.2 ht⟩
    rw [Real.toNNReal_coe] at this
    linarith
  have hS1 : M + 2 ≤ ‖γ S‖ := by
    have h1 := hγη' S le_rfl
    have h2 := norm_sub_norm_le (η S) (γ S)
    rw [norm_sub_rev] at h2
    linarith
  obtain ⟨p, q, hp0, hpq, hpr, hTq, hqS, hqm, hlo, hhi⟩ := exists_cuts hγc hγ0
    (fun u hu h => by have := hγH hu; rw [h] at this; exact lt_irrefl (0 : ℝ) this) T.2
    (NNReal.coe_lt_coe.2 hTS) hr0 (fun u hu => by
      have h1 := hγη' ⟨u, hu.1⟩ ((show (⟨u, hu.1⟩ : ℝ≥0) ≤ T from hu.2).trans hTS.le)
      have h2 := hM ⟨u, hu.1⟩ ⟨zero_le, hu.2⟩
      have h3 := norm_sub_norm_le (γ u) (η ⟨u, hu.1⟩)
      have h4 : ‖γ u - η ⟨u, hu.1⟩‖ ≤ δ := h1
      linarith)
  have hq0 := hp0.trans hpq
  have hsub : Icc p q ⊆ Icc 0 (S : ℝ) := Icc_subset_Icc hp0.le hqS
  refine ⟨splice γ p q, big_splice hp0 hpq (hγc.mono hsub) (hγi.mono hsub)
    (fun u hu => hγH ⟨hp0.trans_le hu.1, hu.2.trans hqS⟩) hlo hhi, fun t => ?_⟩
  rcases le_total (t : ℝ) p with h1 | h1
  · -- both are near zero
    refine (dist_pt_le _ _).trans ((mul_le_mul_of_nonneg_left ?_ hπ.le).trans hδε)
    have h2 := hr t (h1.trans hpr)
    have hpn : ‖γ p‖ ≤ 2 * δ := by
      have h3 := hγη p ⟨hp0.le, hpq.le.trans hqS⟩
      have h4 := hr p.toNNReal (by rw [Real.coe_toNNReal _ hp0.le]; exact hpr)
      have h5 := norm_sub_norm_le (γ p) (η p.toNNReal)
      linarith
    have h3 : ‖splice γ p q t‖ ≤ ‖γ p‖ := by
      rw [norm_low hp0 hpq h1]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hp0).2 h1)
    have := norm_sub_le (splice γ p q t) (η t)
    linarith
  rcases le_total (t : ℝ) q with h2 | h2
  · rw [splice_mid hp0 hpq h1 h2]
    refine (dist_pt_le _ _).trans ((mul_le_mul_of_nonneg_left ?_ hπ.le).trans hδε)
    have := hγη' t (h2.trans hqS)
    linarith
  · -- both are near infinity
    have hR0 : R ≤ ‖splice γ p q t‖ := by
      have h3 := hγη q ⟨hq0.le, hqS⟩
      have h4 := hT q.toNNReal ((Real.le_toNNReal_iff_coe_le hq0.le).2 hTq.le)
      have h5 := norm_sub_norm_le (η q.toNNReal) (γ q)
      rw [norm_sub_rev] at h5
      have h6 : ‖γ q‖ ≤ ‖splice γ p q t‖ := by
        rw [norm_high hp0 hpq h2]
        exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hq0).2 h2)
      linarith
    have hR1 : R ≤ ‖η t‖ := by
      have := hT t (NNReal.coe_le_coe.1 (hTq.le.trans h2))
      linarith
    have := dist_triangle_right (pt (splice γ p q t)) (pt (η t)) pole
    linarith [hR _ hR0, hR _ hR1]

/-- **Big chords approximate the path of every good stage.** -/
theorem bigApprox : BigApprox := by
  intro a ha ε hε
  obtain ⟨hgen, hlife, ⟨hW, -⟩, hW0⟩ := ha
  have hη := N4_3Start.eta_continuous hgen
  have hl : Tendsto (fun t => ‖a.η t‖) atTop atTop := N29_3.tendsto_norm_of_pole (hgen.2.2.2 hlife)
  have htr : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := hlife ▸ hgen.1
  have hL := InteractingSLE.isLoewnerTrace_of_isGeneratingTrace htr
  have hW' : Continuous fun s : ℝ => a.W s.toNNReal := hW.comp continuous_real_toNNReal
  obtain ⟨g, hg, hd⟩ := exists_big_close hη htr.1 hl (fun S δ hS hδ =>
    InteractingSLE.YuanSimpleApprox.exists_simple_approx hL hW' (by simpa using hW0) hS hδ)
    (show 0 < ε / π by positivity)
  refine ⟨g, hg, ?_⟩
  have hF := gF_cont hη hl
  have hpath : a.path = Curve.ofFun (gF a.η) := by
    show Curve.ofFun a.fromTime = _
    congr 1
    funext u
    simp [gF, gSt, Stage.fromTime, Stage.endPoint, hlife]
  have h1 : dist (gPath g) a.path ≤ π / 2 * (ε / π) := by
    rw [hpath, gPath_eq]
    refine N8_4Fin.dist_ofFun hg.fcont hF (by positivity) fun u hu => ?_
    rcases hu.2.lt_or_eq with h | h
    · rw [gF_lt h, gF_lt h]; exact hd _
    · rw [h, gF_one, gF_one, dist_self]; positivity
  have h2 : π / 2 * (ε / π) = ε / 2 := by field_simp
  show dist (gPath g) a.path < ε
  linarith

end IGBlueprint.Lib.N18_1Fin
