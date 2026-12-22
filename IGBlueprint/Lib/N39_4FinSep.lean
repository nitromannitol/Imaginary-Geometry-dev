import IGBlueprint.Lib.N39_4FinDefs
import IGBlueprint.Lib.N39_4FinTot
import IGBlueprint.Lib.N39_4FinSpl

/-!
# Node 39.4: independent trials in disjoint rings

`sepStep`: the field in the rings is the sum of independent zero boundary fields and a harmonic part. In at least half of the rings the harmonic
part has, up to a multiple of the period, a bounded dual norm. There the trial succeeds with chance at least `p`, by Cameron and Martin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_3Fin

/-- A trial with a harmonic part. -/
theorem trial_shift {D V' : Window} (hD : ZBAdmissible D) (hV : V' ≤ D) {F : Fld D → ℝ≥0∞} (hF : Measurable F) {p τ : ℝ}
    (hinv : ∀ h h' (n : ℤ), restrictField V' h' = shift (restrictField V' h) (n * τ) → F h' = F h) {f g : ℂ → ℝ}
    (hf : LocallyIntegrableOn f (points D)) (hg : LocallyIntegrableOn g (points D)) {n : ℤ} (hfg : ∀ᵐ y, y ∈ points V' → g y = f y + n * τ)
    (hp : ENNReal.ofReal p ≤ ∫⁻ h, F h ∂gffLaw D f) : ENNReal.ofReal p ≤ ∫⁻ z, F (z + regular D g) ∂gffLaw D 0 := by
  have h1 : ∀ z : Fld D, F (z + regular D g) = F (z + regular D f) := fun z => by
    refine hinv _ _ n ?_
    rw [restrict_shift hV hf, restrict_shift hV hg]
    refine N25_2.fld_ext fun φ => ?_
    change restrictField V' z φ + regular V' g φ = restrictField V' z φ + regular V' f φ + regular V' (fun _ => n * τ) φ
    have hφ : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have i1 : Integrable fun z => f z * φ z :=
    (φ.integrable_smul (hf.mono_set hV)).congr (.of_forall fun z => mul_comm _ _)
    rw [N25_2.regular_apply (hg.mono_set hV), N25_2.regular_apply (hf.mono_set hV), N25_2.regular_apply (continuousOn_const.locallyIntegrableOn V'.isOpen.measurableSet),
      add_assoc, ← integral_add i1 (hφ.const_mul _)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hfg] with y hy
    by_cases hyV : y ∈ points V'
    · rw [hy hyV]; ring
    · have : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hyV (φ.tsupport_subset h)
      rw [this]; ring
  simp only [h1]
  rw [← law_shift hD hf, lintegral_map hF (N25_2.measurable_add_fld _)] at hp
  exact hp

theorem meas_add_restrict {D W : Window} (hD : D ≤ W) : Measurable fun q : Fld D × Fld W => q.1 + restrictField D q.2 :=
  N2_3R.measurable_fld_iff.2 fun φ =>
    ((N2_3R.measurable_fld_iff.1 measurable_id φ).comp measurable_fst).add
      ((N2_3R.measurable_fld_iff.1 (N2_3R.measurable_restrictField hD) φ).comp measurable_snd)

theorem restrict_regular {D W : Window} (hD : D ≤ W) {g : ℂ → ℝ} (hg : ContinuousOn g (points W)) {k : Fld W} (hk : ∀ φ : Test W, k φ = ∫ z, g z * φ z) :
    restrictField D k = regular D g := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply hD, hk, N25_2.regular_apply ((hg.mono hD).locallyIntegrableOn D.isOpen.measurableSet)]
  exact integral_congr_ae (.of_forall fun z => by change g z * asTest W φ z = _; rw [as_val hD])

theorem sepStep : SepStep := by
  intro V A hVA τ hτ
  obtain ⟨C⟩ := exists_cut hVA
  have hl := C.l₀_pos
  refine ⟨√(2 * C.l₀ + 2 * τ ^ 2 * C.c₅), Real.sqrt_nonneg _, fun p hp hp1 => ?_⟩
  set q := max √(1 - p) (Real.exp (-1)) with hq
  have hq0 : 0 < q := (Real.exp_pos _).trans_le (le_max_right _ _)
  have hq1 : q < 1 := max_lt ((Real.sqrt_lt' one_pos).2 (by linarith)) (by rw [Real.exp_lt_one_iff]; norm_num)
  have hpq : 1 - p ≤ q ^ 2 := by
    calc 1 - p = √(1 - p) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ q ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  refine ⟨2, q, two_pos, hq0, hq1, fun U hU hne x N r hr hd hD F hF hF1 hinv hlow => ?_⟩
  have hA := adm_bdd hU
  have := prob_zero hA
  set P := gffLaw U 0 with hP
  let D : Fin N → Window := fun j => A.atScale x (r j) ⊓ U
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, mul_one]
    rw [lintegral_one, measure_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  let W : Window := ⟨⋃ j, points (D j), isOpen_iUnion fun j => (D j).isOpen⟩
  have hWe : points W = ⋃ j, points (D j) := rfl
  have hDW : ∀ j, D j ≤ W := fun j => subset_iUnion (fun j => points (D j)) j
  have hWU : W ≤ U := iUnion_subset fun j => (inf_le_right : D j ≤ U)
  have hnW : (points W).Nonempty := (hD ⟨0, hN⟩).mono (hDW _)
  have hAW : ZBAdmissible W := InteractingSLE.GFF.zbAdmissible_mono hWU hA
  have hDO : ∀ j, D j ≤ A.atScale x (r j) := fun j => inf_le_left
  have hOb : ∀ j, Bornology.IsBounded (points (A.atScale x (r j))) := fun j =>
    (isBounded_closedBall (x := x) (r := r j * A.hi)).subset fun z hz => by
      have h3 : z ∈ {z : ℂ | ‖z - x‖ ∈ Ioo (r j * A.lo) (r j * A.hi)} := interior_subset hz
      rw [mem_closedBall, dist_eq_norm]; exact h3.2.le
  have hOne : ∀ j, (points (A.atScale x (r j))).Nonempty := fun j => (hD j).mono (hDO j)
  obtain ⟨Z, K, hZ, hK, hZB, hind, hKh, hs⟩ := N25_2.proper_markov hA (m := fun _ => 0) (InnerProductSpace.harmonicOnNhd_const _) hWU
  have hdis : ∀ i j, i ≠ j → Disjoint (points (D i)) (points (D j)) := fun i j hij => (hd hij).mono (hDO i) (hDO j)
  obtain ⟨hlaw, hZi⟩ := spl hAW hWe hdis hZB
  have har := har_iso hU hne hWU hnW hZB hKh hs
  -- the operators
  choose T hT using fun j => C.exists_dev U x (hr j)
  choose v hv using fun j => C.exists_mean hU x (hr j)
  choose ι b hb using fun j => exists_hilbertBasis ℝ (EH (A.atScale x (r j)))
  have hι : ∀ j, Countable (ι j) := fun j => QuantumZipper.GFFExist.gs_countable_of_orthonormal (b j).orthonormal
  have hO : ∀ j, points (A.atScale x (r j)) ∩ points U ⊆ points W := fun j => hDW j
  have htail := C.tail_rings hU hne hWU hr hd hO hT b
  have hone := ae_all_iff.2 fun j => C.one_ring hU hne hWU (hr j) (hOb j) (hOne j) (hDO j) (hDW j) (hT j) (hv j) har (b j)
  set B : Set (Fld U) := {h | ENNReal.ofReal (N * (C.l₀ / 2)) < ∑ j, ∑' i, ENNReal.ofReal (Iso hA hne (Cut.Sop hWU (T j) (b j i)) h ^ 2)} with hB
  -- integration over the independent parts
  let G : ∀ j, Fld (D j) → Fld W → ℝ≥0∞ := fun j z k => 1 - F j (z + restrictField (D j) k)
  have hFm : ∀ j, Measurable fun q : Fld (D j) × Fld W => F j (q.1 + restrictField (D j) q.2) := fun j => (hF j).comp (meas_add_restrict (hDW j))
  have hG : ∀ j, Measurable (Function.uncurry (G j)) := fun j => (hFm j).const_sub 1
  have hZm : ∀ j, Measurable fun h => restrictField (D j) (Z h) := fun j => (N2_3R.measurable_restrictField (hDW j)).comp hZ
  have hR : Measurable fun (T : Fld W) j => restrictField (D j) T := measurable_pi_iff.2 fun j => N2_3R.measurable_restrictField (hDW j)
  have e1 : ∀ h, ∏ j, (1 - F j (restrictField (D j) h)) = ∏ j, G j (restrictField (D j) (Z h)) (K h) := fun h => by
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : restrictField (D j) h = restrictField (D j) (Z h) + restrictField (D j) (K h) := by
      refine N25_2.fld_ext fun φ => ?_
      have h2 := congrArg (fun S : Fld W => S (asTest W φ)) (hs h)
      change restrictField W h (asTest W φ) = Z h (asTest W φ) + K h (asTest W φ) at h2
      rw [N2_3R.restrictField_apply hWU] at h2
      change _ = restrictField (D j) (Z h) φ + restrictField (D j) (K h) φ
      rw [N2_3R.restrictField_apply (hDW j), N2_3R.restrictField_apply (hDW j), ← h2, N2_3R.restrictField_apply ((hDW j).trans hWU)]
      congr 1
      exact TestFunction.ext fun z => by rw [as_val ((hDW j).trans hWU), as_val hWU, as_val (hDW j)]
    rw [h1]
  change ∫⁻ h, ∏ j, (1 - F j (restrictField (D j) h)) ∂P ≤ _
  simp only [e1]
  refine (le_of_eq (mix_dep hZm hK hZi (hind.comp hR measurable_id) hG)).trans ?_
  simp only [hlaw]
  have hle1 : ∀ j k, ∫⁻ z, G j z k ∂gffLaw (D j) 0 ≤ 1 := fun j k => by
    have := prob_zero (InteractingSLE.GFF.zbAdmissible_mono ((hDW j).trans hWU) hA)
    exact (lintegral_mono fun z => tsub_le_self).trans (by simp)
  have key : ∀ᵐ h ∂P, ∏ j, ∫⁻ z, G j z (K h) ∂gffLaw (D j) 0 ≤ ENNReal.ofReal (q ^ N) + B.indicator 1 h := by
    filter_upwards [hone, hKh] with h h1 ⟨g, hg, hgT⟩
    by_cases hhB : h ∈ B
    · rw [indicator_of_mem hhB]
      exact (Finset.prod_le_one fun j _ => hle1 j _).trans le_add_self
    refine le_trans ?_ le_self_add
    obtain ⟨S, hS, hSl⟩ := count_good hl (not_lt.1 hhB)
    refine prod_good (fun j => hle1 j _) hS hp1 hq0.le hq1.le hpq fun j hj => ?_
    have hgc : ContinuousOn g (points W) := N25_2.continuousOn_of_harmonic hg
    have hgK : ∀ φ : Test W, K h φ = ∫ z, g z * φ z := fun φ => hgT φ φ.tsupport_subset
    obtain ⟨w, m₀, hw, hwd, hwg⟩ := h1 j C.l₀ hl.le (hSl j hj) g hgc hgK
    obtain ⟨f, n, hfd, hfg⟩ := C.one_dual (hr j) (hOb j) (hOne j) hτ hw hwd hwg
    have hAD : ZBAdmissible (D j) := InteractingSLE.GFF.zbAdmissible_mono ((hDW j).trans hWU) hA
    have := prob_zero hAD
    have hVD : V.atScale x (r j) ⊓ U ≤ D j := by
      refine inf_le_inf_right U ?_
      refine interior_mono fun z (hz : ‖z - x‖ ∈ Ioo (r j * V.lo) (r j * V.hi)) => ?_
      have h3 := mul_lt_mul_of_pos_left hVA.2.2.1 (hr j)
      have h4 := mul_lt_mul_of_pos_left hVA.2.2.2 (hr j)
      exact ⟨h3.trans hz.1, hz.2.trans h4⟩
    have h5 := trial_shift hAD hVD (hF j) (hinv j) (hfd.1.mono_set (hDO j)) ((hgc.mono (hDW j)).locallyIntegrableOn (D j).isOpen.measurableSet)
      (n := n) (by filter_upwards [hfg] with y hy hyV using hy hyV (hVD hyV)) (hlow j f hfd)
    rw [← restrict_regular (hDW j) hgc hgK] at h5
    have h6 : ∫⁻ z, F j (z + restrictField (D j) (K h)) ∂gffLaw (D j) 0 ≠ ⊤ := ((lintegral_mono fun z => hF1 j _).trans_lt (by simp)).ne
    change ∫⁻ z, (1 - F j (z + restrictField (D j) (K h))) ∂gffLaw (D j) 0 ≤ _
    have h8 : Measurable fun z => F j (z + restrictField (D j) (K h)) := (hFm j).comp measurable_prodMk_right
    rw [lintegral_sub h8 h6 (.of_forall fun z => hF1 j _), lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_sub _ hp.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left h5 _
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have h7 : ∫⁻ h, B.indicator 1 h ∂P ≤ ENNReal.ofReal (q ^ N) := by
    refine (lintegral_indicator_one_le _).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
    have h8 : Real.exp (-(N : ℝ)) = Real.exp (-1) ^ N := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h8]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) N
  refine (add_le_add le_rfl h7).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

end IGBlueprint.Lib.N39_4Fin
