import MoT.S03A1BV
import MoT.S03F1D

/-!
# A1b, part ZE: all windows together (deterministic)

The averaged rule on a compact part of a smaller window uses, for large scales, the same tests; so the limits agree.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open IGBlueprint.Lib.N76_1VagueLocal
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

theorem nest_test {U V : Window} (hVU : V ≤ U) {f : ℂ → ℝ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ points V) (h : Fld U) : restrictField V h (asTest V f) = h (asTest U f) := by
  rw [restrict_eval hVU]
  congr 1
  ext z
  rw [asTest_apply hVU, asTest_co hd hc hs, asTest_co hd hc (hs.trans hVU)]

theorem atScale_facts {φ : ℂ → ℝ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (h1 : ∀ z, φ z ≠ 0 → ‖z‖ ≤ 1) (x : ℂ) (s : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (atScale φ x s) ∧ HasCompactSupport (atScale φ x s) ∧
      tsupport (atScale φ x s) ⊆ Metric.closedBall x (Real.exp (-s)) := by
  have hs : tsupport (atScale φ x s) ⊆ Metric.closedBall x (Real.exp (-s)) := fun w hw => by
    have h2 := tsupport_le h1 (tsupport_atScale φ x s hw)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le] at h2
    rw [mem_closedBall_iff_norm, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos s)]; linarith
  refine ⟨?_, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs, hs⟩
  rw [atScale_eq]
  exact contDiff_const.mul (hd.comp ((contDiff_id.sub contDiff_const).const_smul (Real.exp s)))

theorem fit_all {K A : Set ℂ} (hK : IsCompact K) (hA : IsOpen A) (hKA : K ⊆ A) : ∃ s₀, ∀ s ≥ s₀, ∀ z ∈ K, Metric.closedBall z (Real.exp (-s)) ⊆ A := by
  obtain ⟨δ, hδ, h1⟩ := hK.exists_cthickening_subset_open hA hKA
  refine ⟨-Real.log δ, fun s hs z hz w hw => h1 (Metric.mem_cthickening_of_dist_le w z δ K hz ((Metric.mem_closedBall.1 hw).trans ?_))⟩
  have := Real.exp_le_exp.2 (by linarith : -s ≤ Real.log δ)
  rwa [Real.exp_log hδ] at this

theorem areaDens_window {γ : ℝ} {U V : Window} (hVU : V ≤ U) (h : Fld U) {s : ℝ} {z : ℂ} (hz : Metric.closedBall z (Real.exp (-s)) ⊆ points V) :
    areaDens γ (restrictField V h) s z = areaDens γ h s z := by
  have b := S03A1A.isMoll_bulkBump
  obtain ⟨h1, h2, h3⟩ := atScale_facts b.smooth (fun z hz => moll_ne b hz) z s
  have e1 : areaDens γ (restrictField V h) s z = _ := ite_eq_left hz
  have e2 : areaDens γ h s z = _ := ite_eq_left (hz.trans hVU)
  rw [e1, e2, nest_test hVU h1 h2 (h3.trans hz)]

/-- The densities with one profile, on two windows. -/
theorem nd_window {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {U V : Window} (hVU : V ≤ U) (h : Fld U) {ι : X → ℂ} {K : Set X}
    {s₀ s lam σ : ℝ} {φ : ℂ → ℝ} (a : Adm V ι K s₀ φ) {t : X} (ht : t ∈ K) (hs : s₀ ≤ s) :
    nd lam σ ι K φ (restrictField V h) s t = nd lam σ ι K φ h s t := by
  obtain ⟨h1, h2, h3⟩ := a.good ht hs
  unfold nd tst
  rw [ite_eq_left ht, ite_eq_left ht, nest_test hVU h1 h2 h3]

theorem edgeBump_adm {V : Window} {I K : Set ℝ} (hI : FlatEdge V I) (hK : IsCompact K) (hKI : K ⊆ I) : ∃ s₀, Adm V rl K s₀ edgeBump := by
  obtain ⟨Λ, s₀, B, -, -, adm⟩ := edge_geo (g := fun _ _ => 0) hI (fun _ _ _ => ⟨0, by simp⟩) hK hKI
  exact ⟨s₀, adm edgeBump S10.edgeBump_smooth ⟨1 / 4, by norm_num, fun z hz => ⟨(edgeBump_ne hz).1, (edgeBump_ne hz).2.le.trans (by norm_num)⟩⟩⟩

/-- The densities of the length on two windows. -/
theorem edgeDens_window {γ : ℝ} {U V : Window} {I K : Set ℝ} (hVU : V ≤ U) (hI : FlatEdge V I) (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ s₀, ∀ (h : Fld U), ∀ s ≥ s₀, ∀ x ∈ K, edgeDens γ (restrictField V h) s x = nd (γ / 2) 1 rl K edgeBump h s x := by
  obtain ⟨s₁, h1⟩ := edgeDens_nd (γ := γ) hI hK hKI
  obtain ⟨s₂, a⟩ := edgeBump_adm hI hK hKI
  refine ⟨max s₁ s₂, fun h s hs x hx => ?_⟩
  rw [h1 _ s x hx ((le_max_left _ _).trans hs), nd_window hVU h a hx ((le_max_right _ _).trans hs)]

/-- Two averaged rules with the same density on `K` for large scales. -/
theorem avg_eq {X : Type} [MeasurableSpace X] {ν : Measure X} {O O' : Set X} {d d' : ℝ → X → ℝ} {μ μ' : ℕ → Measure X}
    (hA : Avg ν O (fun _ : Unit => d) fun _ => μ) (hA' : Avg ν O' (fun _ : Unit => d') fun _ => μ') {K : Set X} (hK : MeasurableSet K)
    (h1 : K ⊆ O) (h2 : K ⊆ O') {s₀ : ℝ} (h : ∀ s ≥ s₀, ∀ t ∈ K, d s t = d' s t) : ∀ᶠ j in atTop, (μ j).restrict K = (μ' j).restrict K := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge s₀
  filter_upwards [eventually_ge_atTop N₀] with j hj
  have hj1 : s₀ ≤ ((2 ^ j : ℕ) : ℝ) := hN₀.trans (Nat.cast_le.2 (hj.trans (Nat.lt_two_pow_self).le))
  have hle : ((2 ^ j : ℕ) : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by linarith [(Nat.cast_nonneg (2 ^ j) : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ))]
  rw [hA () j K h1 hK, hA' () j K h2 hK]
  refine withDensity_congr_ae ((ae_restrict_iff' hK).2 (ae_of_all _ fun t ht => ?_))
  have : ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), d s t = ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), d' s t :=
    intervalIntegral.integral_congr fun s hs => h s (hj1.trans (by rw [uIcc_of_le hle] at hs; exact hs.1)) t ht
  simp only [this]

/-- The limit on a smaller open set. -/
theorem vague_window {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {O O' : Set X} (hO : IsOpen O') (hOO : O' ⊆ O)
    {μs μs' : ℕ → Measure X} {μ : Measure X} (h : ∀ K ⊆ O', IsCompact K → ∀ᶠ j in atTop, (μs' j).restrict K = (μs j).restrict K)
    (h2 : ∀ K, IsCompact K → K ⊆ O → μ K < ⊤)
    (h3 : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ O → Tendsto (fun j => ∫ z, f z ∂μs j) atTop (𝓝 (∫ z, f z ∂μ))) :
    (μ.restrict O') O'ᶜ = 0 ∧ (∀ K, IsCompact K → K ⊆ O' → (μ.restrict O') K < ⊤) ∧
      ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ O' →
        Tendsto (fun j => ∫ z, f z ∂μs' j) atTop (𝓝 (∫ z, f z ∂μ.restrict O')) := by
  refine ⟨?_, fun K hK hKO => (Measure.restrict_apply_le _ _).trans_lt (h2 K hK (hKO.trans hOO)), fun f hf hfc hfO => ?_⟩
  · rw [Measure.restrict_apply hO.measurableSet.compl, compl_inter_self, measure_empty]
  have e : ∀ m : Measure X, ∫ z, f z ∂m = ∫ z, f z ∂m.restrict (tsupport f) := fun m =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => image_eq_zero_of_notMem_tsupport ht).symm
  have e' : ∫ z, f z ∂μ.restrict O' = ∫ z, f z ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => image_eq_zero_of_notMem_tsupport fun q => ht (hfO q)
  rw [e']
  refine (h3 f hf hfc (hfO.trans hOO)).congr' ?_
  filter_upwards [h _ hfO hfc] with j hj
  rw [e (μs j), e (μs' j), hj]

/-- **All windows together, area**: `area_window`. -/
theorem area_window_aux {γ : ℝ} {U V : Window} (hVU : V ≤ U) {h : Fld U}
    (H : QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)) :
    QuantumZipper.IsVagueLimitOn (points V) (areaSeq γ (restrictField V h)) (qArea γ (restrictField V h)) ∧
      qArea γ (restrictField V h) = (qArea γ h).restrict (points V) := by
  have key : QuantumZipper.IsVagueLimitOn (points V) (areaSeq γ (restrictField V h)) ((qArea γ h).restrict (points V)) := by
    refine vague_window (isOpen_points V) hVU (fun K hK hKc => ?_) H.2.1 H.2.2
    obtain ⟨s₀, hs₀⟩ := fit_all hKc (isOpen_points V) hK
    exact avg_eq (area_avg γ fun _ : Unit => restrictField V h) (area_avg γ fun _ : Unit => h) hKc.measurableSet hK (hK.trans hVU)
      fun s hs z hz => areaDens_window hVU h (hs₀ s hs z hz)
  have h1 := qArea_eq key
  refine ⟨h1, Lib.N76_1.vague_unique (isOpen_points V) (m := fun _ => (qArea γ h).restrict (points V)) ?_ ?_⟩
  · refine ⟨h1.1, fun K hK hKc => h1.2.1 K hKc hK, fun f hf hfc hfO => ?_⟩
    rw [tendsto_nhds_unique (h1.2.2 f hf hfc hfO) (key.2.2 f hf hfc hfO)]; exact tendsto_const_nhds
  · exact ⟨key.1, fun K hK hKc => key.2.1 K hKc hK, fun f _ _ _ => tendsto_const_nhds⟩

/-- **All windows together, length**: `edge_window`. -/
theorem edge_window_aux {γ : ℝ} {U V : Window} {I J : Set ℝ} (hVU : V ≤ U) (hI : FlatEdge V I) (hJ : FlatEdge U J) (hIJ : I ⊆ J) {h : Fld U}
    (H : QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h)) :
    QuantumZipper.IsVagueLimitOnR I (edgeSeq γ (restrictField V h)) (edgeLen γ I (restrictField V h)) ∧
      edgeLen γ I (restrictField V h) = (edgeLen γ J h).restrict I := by
  have key : QuantumZipper.IsVagueLimitOnR I (edgeSeq γ (restrictField V h)) ((edgeLen γ J h).restrict I) := by
    refine vague_window hI.1 hIJ (fun K hK hKc => ?_) H.2.1 H.2.2
    obtain ⟨s₁, h1⟩ := edgeDens_window (γ := γ) hVU hI hKc hK
    obtain ⟨s₂, h2⟩ := edgeDens_nd (γ := γ) hJ hKc (hK.trans hIJ)
    exact avg_eq (edge_avg γ I fun _ : Unit => restrictField V h) (edge_avg γ J fun _ : Unit => h) hKc.measurableSet hK (hK.trans hIJ)
      (s₀ := max s₁ s₂) fun s hs x hx => by
        rw [h1 h s ((le_max_left _ _).trans hs) x hx, h2 h s x hx ((le_max_right _ _).trans hs)]
  have h1 := edgeLen_eq key
  refine ⟨h1, Lib.N76_1.vague_unique hI.1 (m := fun _ => (edgeLen γ J h).restrict I) ?_ ?_⟩
  · refine ⟨h1.1, fun K hK hKc => h1.2.1 K hKc hK, fun f hf hfc hfO => ?_⟩
    rw [tendsto_nhds_unique (h1.2.2 f hf hfc hfO) (key.2.2 f hf hfc hfO)]; exact tendsto_const_nhds
  · exact ⟨key.1, fun K hK hKc => key.2.1 K hKc hK, fun f _ _ _ => tendsto_const_nhds⟩

end MoT.S03A1B
