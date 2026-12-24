import IGBlueprint.Lib.N80_3FinCfdTail
import IGBlueprint.Lib.N80_3FinCfdCut

/-!
# Two disk fields compared near the circle, with ONE constant for all windows

`disk_compare`: the field of the disk with mean `M` and the field of a window `W` of the disk with mean `m`, both read in the ring
`r₁ < |z| < 1`. If `W` contains the ring `r₀ < |z| < 1` with `r₀ < r₁` and `m - M` is harmonic, vanishes on the circle and is at most `N₀`
in that ring, then the two laws compare in both directions; `ε` depends on `r₀, r₁, N₀, θ` only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open IGBlueprint LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N25_2 IGBlueprint.Lib.N4_1

/-- The field of an admissible window with mean `m`, read in the ring. -/
theorem seen_eq {W : Window} (hW : ZBAdmissible W) {r : ℝ} (hle : ringW r ≤ W) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points W)) :
    (gffLaw W m).map (restrictField (ringW r)) = seen W r m := by
  have h0 := isZeroBoundaryGFF_gffLaw hW hm
  have hrm : Measurable (restrictField (U := W) (ringW r)) := measurable_restrictField hle
  have hΨ : Measurable fun T : Fld W => restrictField (ringW r) T + regular (ringW r) m := (measurable_add_fld _).comp hrm
  rw [seen, ← map_eq_gffLaw_zero hW h0, Measure.map_map hΨ h0.measurable]
  refine congrArg (fun f => (gffLaw W m).map f) (funext fun T => ?_)
  simp only [Function.comp]
  rw [← restrictField_regular hle hm, ← restrictField_add hle, sub_add_cancel]

/-- The Markov step: the disk field is a mixture of window fields, with random harmonic means which are bounded up to probability `p`. -/
theorem disk_mix {r₀ s r₁ : ℝ} (h01 : r₀ < s) (hs1 : s < r₁) (hr : r₁ < 1) (N : ℝ) (hN : 0 < N) {p : ℝ≥0∞} {W : Window}
    (hWD : points W ⊆ ball 0 1) (hW : ring r₀ ⊆ points W)
    (htail : ∀ (P : Measure (Fld dWin)) [IsProbabilityMeasure P] (hU : Fld dWin → Fld dWin), IsZeroBoundaryGFF dWin id P →
      IsMarkovDecomposition W dWin id hU P → ∃ E : Set (Fld dWin), MeasurableSet E ∧ P Eᶜ ≤ p ∧
        ∀ ω ∈ E, ∀ g, IsHarmRep W (restrictDist W (id ω - hU ω)) g → ∀ z : ℂ, ‖z‖ = s → |g z| ≤ N)
    {M : ℂ → ℝ} (hM : ContinuousOn M (points W)) {S : Set (Fld (ringW r₁))} (hS : MeasurableSet S) :
    ∃ (P : Measure (Fld dWin)) (φ : Fld dWin → ℝ≥0∞) (E : Set (Fld dWin)), IsProbabilityMeasure P ∧ Measurable φ ∧ MeasurableSet E ∧
      P Eᶜ ≤ p ∧ seen dWin r₁ M S = ∫⁻ ω, φ ω ∂P ∧ (∀ ω, φ ω ≤ 1) ∧ ∀ᵐ ω ∂P, ω ∈ E → ∃ g : ℂ → ℝ,
        InnerProductSpace.HarmonicOnNhd g (points W) ∧ Zero g ∧ (∀ z ∈ ring s, |g z| ≤ N) ∧
          φ ω = seen W r₁ (fun z => M z + g z) S := by
  have hdZ : ZBAdmissible dWin := N21_1Pair.diskWin_admissible
  have hWZ : ZBAdmissible W := zbAdmissible_of_subset_disk hWD
  have hWle : W ≤ dWin := le_dWin hWD
  have hrW : ring r₁ ⊆ points W := (ring_mono (by linarith)).trans hW
  have hle : ringW r₁ ≤ W := fun z hz => hrW (by rwa [← points_ringW r₁])
  have hrm : Measurable (restrictField (U := W) (ringW r₁)) := measurable_restrictField hle
  have hP := isProbabilityMeasure_gffLaw hdZ (m := fun _ => 0) locallyIntegrableOn_zero
  set P := gffLaw dWin fun _ => 0 with hPd
  have hA : IsZeroBoundaryGFF dWin id P := isZeroBoundaryGFF_gffLaw_zero hdZ
  obtain ⟨G, hGm, hG⟩ := exists_markovMap hWle hdZ
  have hd : IsMarkovDecomposition W dWin id G P := hG hA
  obtain ⟨E, hE, hEp, hEb⟩ := htail P G hA hd
  set Z : Fld dWin → Fld W := fun T => restrictDist W (G T) with hZd
  set K : Fld dWin → Fld W := fun T => restrictDist W (id T - G T) with hKd
  have hZm : Measurable Z := (measurable_restrictDist W).comp hGm
  have hsub : Measurable fun T : Fld dWin => id T - G T :=
    measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hGm)
  have hKm : Measurable K := (measurable_restrictDist W).comp hsub
  have hZ : IsZeroBoundaryGFF W Z P := hd.isZeroBoundaryGFF
  have hind : IndepFun Z K P := hd.indepFun.comp (measurable_restrictDist W) (measurable_restrictDist W)
  have : MeasurableAdd₂ (Fld (ringW r₁)) := measurableAdd₂_fld
  have := isProbabilityMeasure_gffLaw hWZ (m := fun _ => 0) locallyIntegrableOn_zero
  set Φ : Fld W × Fld W → Fld (ringW r₁) := fun q =>
    restrictField (ringW r₁) q.1 + restrictField (ringW r₁) q.2 + regular (ringW r₁) M with hΦd
  have hΦ : Measurable Φ := (measurable_add_fld _).comp ((hrm.comp measurable_fst).add (hrm.comp measurable_snd))
  have hsplit : ∀ T : Fld dWin, restrictField (ringW r₁) T + regular (ringW r₁) M = Φ (Z T, K T) := fun T => by
    simp only [hΦd]
    rw [← restrictField_add hle]
    have hZK : Z T + K T = restrictDist W T := by
      simp only [hZd, hKd]; rw [← N25_2.restrictDist_add]; simp
    rw [hZK, restrictField_eq hle, restrictField_eq (hle.trans hWle), N25_2.restrictDist_restrictDist hle hWle]
  have hΦS : MeasurableSet (Φ ⁻¹' S) := hΦ hS
  have hmeas : Measurable fun k : Fld W => gffLaw W (fun _ => 0) ((fun z => (z, k)) ⁻¹' (Φ ⁻¹' S)) :=
    measurable_measure_prodMk_right hΦS
  have hPi : (P.map fun T => (Z T, K T)) = (P.map Z).prod (P.map K) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hKm.aemeasurable).1 hind
  rw [map_eq_gffLaw_zero hWZ hZ] at hPi
  have hprobK : IsProbabilityMeasure (P.map K) := ⟨by rw [Measure.map_apply hKm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ⟨P, fun ω => gffLaw W (fun _ => 0) ((fun z => (z, K ω)) ⁻¹' (Φ ⁻¹' S)), E, hP, hmeas.comp hKm, hE, hEp, ?_, fun ω => prob_le_one, ?_⟩
  · have e : seen dWin r₁ M = (P.map fun T => (Z T, K T)).map Φ := by
      rw [seen, Measure.map_map hΦ (hZm.prodMk hKm)]
      exact congrArg (fun f => P.map f) (funext hsplit)
    rw [e, Measure.map_apply hΦ hS, hPi, Measure.prod_apply_symm hΦS, lintegral_map hmeas hKm]
  · have hbv := ae_tendsto_markov_sub_frontier hWle
      (by rw [dWin_coe]; exact (convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
      (by
        rw [dWin_coe]
        have : ContractibleSpace (ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
        exact SimplyConnectedSpace.ofContractible _)
      (by
        rw [dWin_coe]; intro h
        have h2 : (2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [h]; trivial
        rw [mem_ball_zero_iff] at h2; norm_num at h2) hA hd
    filter_upwards [hd.ae_harmonic, hbv] with ω ⟨g, hg, hgT⟩ hT hωE
    have hg0 : Zero g := by
      intro ζ hζ
      have hfr : ζ ∈ frontier (dWin : Set ℂ) \ closure ((dWin : Set ℂ) \ W) := by
        rw [dWin_coe, frontier_ball (0 : ℂ) one_ne_zero]
        refine ⟨mem_sphere_zero_iff_norm.2 hζ, fun h => ?_⟩
        have hs : ball (0 : ℂ) 1 \ (W : Set ℂ) ⊆ closedBall 0 r₀ := fun z hz =>
          mem_closedBall_zero_iff.2 (not_lt.1 fun h => hz.2 (hW ⟨h, mem_ball_zero_iff.1 hz.1⟩))
        have h2 := mem_closedBall_zero_iff.1 (closure_minimal hs isClosed_closedBall h)
        linarith
      refine (hT g hg hgT ζ hfr).mono_left (nhdsWithin_le_of_mem ?_)
      rw [mem_nhdsWithin]
      exact ⟨{z : ℂ | r₀ < ‖z‖}, isOpen_lt continuous_const continuous_norm, show r₀ < ‖ζ‖ by rw [hζ]; linarith,
        fun z hz => hW ⟨hz.1, mem_ball_zero_iff.1 hz.2⟩⟩
    have hgs := hEb ω hωE g ⟨hg, hgT⟩
    refine ⟨g, hg, hg0, ring_max h01 hN.le (hg.mono hW) hg0 hgs, ?_⟩
    have hgc : ContinuousOn g (points W) := (contDiffOn_of_harmonic W.isOpen hg).continuousOn
    have hsubW : points (ringW r₁) ⊆ points W := by rw [points_ringW]; exact hrW
    have hl : ∀ {k : ℂ → ℝ}, ContinuousOn k (points W) → LocallyIntegrableOn k (points (ringW r₁)) := fun hk =>
      (hk.mono hsubW).locallyIntegrableOn (ringW r₁).isOpen.measurableSet
    have hKg : restrictField (ringW r₁) (K ω) = regular (ringW r₁) g := restrictField_of_rep hle (hl hgc) hgT
    have hreg : regular (ringW r₁) g + regular (ringW r₁) M = regular (ringW r₁) fun z => M z + g z := by
      have h1 := regular_add_sub (V := ringW r₁) (s₁ := fun z => M z + g z) (s₂ := M) ((hM.add hgc).mono hsubW) (hM.mono hsubW)
      simpa using h1
    have hΨ : Measurable fun T : Fld W => restrictField (ringW r₁) T + regular (ringW r₁) fun z => M z + g z := (measurable_add_fld _).comp hrm
    rw [seen, Measure.map_apply hΨ hS]
    refine congrArg _ (Set.ext fun z => ?_)
    simp only [mem_preimage, hΦd, hKg, add_assoc, hreg]

theorem seen_prob {W : Window} (hW : ZBAdmissible W) {r : ℝ} (hle : ringW r ≤ W) (m : ℂ → ℝ) : IsProbabilityMeasure (seen W r m) := by
  have := isProbabilityMeasure_gffLaw hW (m := fun _ => 0) locallyIntegrableOn_zero
  have hΨ : Measurable fun T : Fld W => restrictField (ringW r) T + regular (ringW r) m :=
    (measurable_add_fld _).comp (measurable_restrictField hle)
  exact ⟨by rw [seen, Measure.map_apply hΨ MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- From the root bound to a lower bound. -/
theorem sq_of_sqrt {a c x : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hx : 0 ≤ x) (h : a ≤ c * √x) : (a / c) ^ 2 ≤ x := by
  have h1 : a / c ≤ √x := by rw [div_le_iff₀ hc, mul_comm]; exact h
  calc (a / c) ^ 2 ≤ √x ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = x := Real.sq_sqrt hx

/-- **Two disk fields compared near the circle**, with one constant for all windows. -/
theorem disk_compare {r₀ r₁ : ℝ} (h0 : 0 < r₀) (h01 : r₀ < r₁) (h1 : r₁ < 1) (N₀ : ℝ) (hN₀ : 0 < N₀) {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ∃ ε > (0 : ℝ≥0∞), ∀ W : Window, points W ⊆ ball 0 1 → ring r₀ ⊆ points W → ∀ M m : ℂ → ℝ,
      LocallyIntegrableOn M (points dWin) → ContinuousOn M (points W) → ContinuousOn m (points W) →
      InnerProductSpace.HarmonicOnNhd (fun z => m z - M z) (ring r₀) → Zero (fun z => m z - M z) →
      (∀ z ∈ ring r₀, |m z - M z| ≤ N₀) → ∀ S : Set (Fld (ringW r₁)), MeasurableSet S →
        (θ ≤ (gffLaw W m).map (restrictField (ringW r₁)) S → ε ≤ (gffLaw dWin M).map (restrictField (ringW r₁)) S) ∧
        (θ ≤ (gffLaw dWin M).map (restrictField (ringW r₁)) S → ε ≤ (gffLaw W m).map (restrictField (ringW r₁)) S) := by
  set s := (r₀ + r₁) / 2 with hs
  have h0s : r₀ < s := by rw [hs]; linarith
  have hs1 : s < r₁ := by rw [hs]; linarith
  have hmt : min θ 1 ≠ ⊤ := (min_le_right θ 1).trans_lt ENNReal.one_lt_top |>.ne
  set a := (min θ 1).toReal with ha
  have ha0 : 0 < a := ENNReal.toReal_pos (lt_min hθ one_pos).ne' hmt
  have ha1 : a ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right θ 1); rwa [ENNReal.toReal_one] at this
  have haθ : ENNReal.ofReal a ≤ θ := by rw [ha, ENNReal.ofReal_toReal hmt]; exact min_le_left _ _
  obtain ⟨N, hN, htail⟩ := harm_tail h0s (hs1.trans h1) (p := ENNReal.ofReal (a / 2)) (ENNReal.ofReal_pos.2 (by linarith))
  obtain ⟨c, hc, hcmp⟩ := mean_compare (h0.trans h0s) hs1 h1 (N + N₀) (by linarith)
  set e := (a / 2 / c) ^ 2 with he
  have he0 : 0 < e := by positivity
  refine ⟨ENNReal.ofReal (e / 2), ENNReal.ofReal_pos.2 (by linarith), fun W hWD hW M m hMl hM hm hh hz hb S hS => ?_⟩
  have hWZ : ZBAdmissible W := zbAdmissible_of_subset_disk hWD
  have hle : ringW r₁ ≤ W := fun z hz => hW (ring_mono h01.le (by rwa [← points_ringW r₁]))
  have hled : ringW r₁ ≤ dWin := hle.trans (le_dWin hWD)
  rw [seen_eq hWZ hle (hm.locallyIntegrableOn W.isOpen.measurableSet), seen_eq N21_1Pair.diskWin_admissible hled hMl]
  have hpW := fun k => seen_prob hWZ hle k
  obtain ⟨P, φ, E, hP, hφ, hE, hEp, hD, hφ1, hEg⟩ := disk_mix h0s hs1 h1 N hN hWD hW (fun P _ hU => htail W hWD hW P hU) hM hS
  set Y := (seen W r₁ m).real S with hY
  have hYe : seen W r₁ m S = ENNReal.ofReal Y := (ofReal_measureReal (measure_ne_top _ _)).symm
  -- the two bounds on the good event
  have hgood : ∀ᵐ ω ∂P, ω ∈ E → φ ω ≤ ENNReal.ofReal (c * √Y) ∧ (a / 2 ≤ Y → ENNReal.ofReal e ≤ φ ω) := by
    filter_upwards [hEg] with ω hω hωE
    obtain ⟨g, hg, hg0, hgN, hge⟩ := hω hωE
    have hgc : ContinuousOn g (points W) := (contDiffOn_of_harmonic W.isOpen hg).continuousOn
    have hrs : ring s ⊆ points W := (ring_mono h0s.le).trans hW
    have e1 : (fun z => M z + g z - m z) = fun z => g z - (m z - M z) := funext fun z => by ring
    obtain ⟨h2, h3⟩ := hcmp W hWD hrs m (fun z => M z + g z) hm (hM.add hgc)
      (by rw [e1]; exact fun z hz => (hg z (hrs hz)).sub (hh z (ring_mono h0s.le hz)))
      (by rw [e1]; exact hg0.sub hz)
      (fun z hz => by
        have e2 : M z + g z - m z = g z - (m z - M z) := by ring
        rw [e2]; exact (abs_sub _ _).trans (add_le_add (hgN z hz) (hb z (ring_mono h0s.le hz)))) S hS
    have := hpW fun z => M z + g z
    have hXe : φ ω = ENNReal.ofReal ((seen W r₁ fun z => M z + g z).real S) := by
      rw [hge]; exact (ofReal_measureReal (measure_ne_top _ _)).symm
    rw [hXe]
    exact ⟨ENNReal.ofReal_le_ofReal h2, fun h => ENNReal.ofReal_le_ofReal
      (sq_of_sqrt (by linarith) hc measureReal_nonneg (h.trans h3))⟩
  rw [hD, hYe]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 : a ≤ Y := (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).1 (haθ.trans h)
    have h3 : ENNReal.ofReal (1 / 2) ≤ P E := by
      have h4 : (1 : ℝ≥0∞) ≤ P E + ENNReal.ofReal (a / 2) := by
        rw [← prob_add_prob_compl (μ := P) hE]; gcongr
      have h5 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      have h6 : P E + ENNReal.ofReal (a / 2) ≤ P E + ENNReal.ofReal (1 / 2) := by gcongr
      rw [h5] at h4
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (h4.trans h6)
    calc ENNReal.ofReal (e / 2) = ENNReal.ofReal e * ENNReal.ofReal (1 / 2) := by rw [← ENNReal.ofReal_mul he0.le]; ring_nf
      _ ≤ ENNReal.ofReal e * P E := by gcongr
      _ = ∫⁻ _ in E, ENNReal.ofReal e ∂P := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in E, φ ω ∂P := by
          refine setLIntegral_mono_ae hφ.aemeasurable ?_
          filter_upwards [hgood] with ω hω hωE using (hω hωE).2 (by linarith)
      _ ≤ ∫⁻ ω, φ ω ∂P := setLIntegral_le_lintegral _ _
  · have h2 : ∫⁻ ω, φ ω ∂P ≤ ENNReal.ofReal (c * √Y) + ENNReal.ofReal (a / 2) := by
      rw [← lintegral_add_compl _ hE]
      refine add_le_add ?_ ?_
      · calc ∫⁻ ω in E, φ ω ∂P ≤ ∫⁻ _ in E, ENNReal.ofReal (c * √Y) ∂P := by
              refine setLIntegral_mono_ae aemeasurable_const ?_
              filter_upwards [hgood] with ω hω hωE using (hω hωE).1
          _ = ENNReal.ofReal (c * √Y) * P E := setLIntegral_const _ _
          _ ≤ _ := mul_le_of_le_one_right' prob_le_one
      · calc ∫⁻ ω in Eᶜ, φ ω ∂P ≤ ∫⁻ _ in Eᶜ, 1 ∂P := lintegral_mono fun ω => hφ1 ω
          _ = P Eᶜ := by rw [setLIntegral_const, one_mul]
          _ ≤ _ := hEp
    have h3 := (haθ.trans h).trans h2
    rw [← ENNReal.ofReal_add (by positivity) (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    refine ENNReal.ofReal_le_ofReal ((by linarith : e / 2 ≤ e).trans (sq_of_sqrt (by linarith) hc measureReal_nonneg (by linarith)))

end IGBlueprint.Lib.N80_3Fin.Cfd
