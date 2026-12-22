import InteractingSLE.Foundations.Loewner.YuanSimpleApprox
import InteractingSLE.Foundations.Loewner.YuanCharacterisationSimple
import InteractingSLE.Foundations.Loewner.ConformalImageFullClearance
import InteractingSLE.Spec.ZhanGT4.D9Upper

/-!
# Convergence of traces implies convergence of drivers (Yuan, Theorem 1.8)

* `step`: the increment estimate for a continuous Loewner trace `η` of `W`, with a universal constant: if
  `η([s, t])` stays within `d` of `η(s)`, then `g_s(K_t \ K_s)` is within `12 C √(d R)` of `W(s)`, and `W` moves
  by at most `48 C √(d R)` on `[s, t]`. (The estimate for simple curves passes to traces, which are uniform limits
  of simple curves.)
* `driver_tendsto_of_trace_tendsto`: the theorem. At a fixed time `s`, `W_n(s)` and `W₀(s)` are close to the images
  of one trace point under the mapping-out functions, and these images converge by kernel convergence. Uniformity
  follows from `step` on a finite grid.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology
open QuantumZipper (H Hbar fwdHull fwdMap)
open InteractingSLE InteractingSLE.YuanCharacterisation

namespace IGBlueprint.Lib.ExtYuan

/-- **The increment estimate for traces**, with a universal constant. -/
theorem step : ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ → ℝ) (η : ℝ → ℂ), Continuous W → W 0 = 0 → IsLoewnerTrace W η →
    ∀ S R s t d : ℝ, 0 ≤ s → s < t → t ≤ S → 0 < d → d ≤ R → (∀ u ∈ Icc 0 S, ‖η u‖ ≤ R) →
    (∀ u ∈ Icc s t, ‖η u - η s‖ < d) →
    (∀ z ∈ fwdHull W t \ fwdHull W s,
      ‖ConformalImage.mapOut (fwdHull W s) z - W s‖ ≤ 12 * (C * √(d * (R + 1)))) ∧
    ∀ r ∈ Icc s t, |W r - W s| ≤ 48 * (C * √(d * (R + 1))) := by
  obtain ⟨C, hC0, hSC⟩ := simpleCurveLocalGrowth
  refine ⟨C + 1, by positivity, fun W η hW hW0 hη S R s t d hs hst htS hd hdR hηR hosc => ?_⟩
  have hR : 0 < R := hd.trans_le hdR
  have hη' : ContinuousOn η (Icc 0 S) := hη.2.1.mono fun u hu => hu.1
  obtain ⟨γ, hγ, hconv⟩ := hη.hasSimpleApproxOn hW hW0 S
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hconv 1 one_pos)
  have hconv' : TendstoUniformlyOn (fun n => γ (n + N)) η atTop (Icc 0 S) :=
    Metric.tendstoUniformlyOn_iff.2 fun e he =>
      (tendsto_add_atTop_nat N).eventually (Metric.tendstoUniformlyOn_iff.1 hconv e he)
  have hγR : ∀ n, ∀ u ∈ Icc 0 S, ‖γ (n + N) u‖ < R + 1 := fun n u hu => by
    have h1 := hN (n + N) (Nat.le_add_left _ _) u hu
    rw [dist_comm, dist_eq_norm] at h1
    linarith [hηR u hu, norm_sub_norm_le (γ (n + N) u) (η u)]
  have hηR' : ∀ u ∈ Icc 0 S, ‖η u‖ < R + 1 := fun u hu => by linarith [hηR u hu]
  obtain ⟨x, hx⟩ := exists_forall_norm_mapOut_trace_sub_le hSC (by linarith) hη' hη.1 hηR'
    (fun n => (hγ (n + N)).1) (fun n => (hγ (n + N)).2.1) (fun n => (hγ (n + N)).2.2.1)
    (fun n => (hγ (n + N)).2.2.2) hγR hconv' hs hst.le htS hd (by linarith) hosc
  have hpos : 0 < √(d * (R + 1)) := Real.sqrt_pos.2 (by positivity)
  set ρ := (C + 1) * √(d * (R + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hle : C * √(d * (R + 1)) ≤ ρ := by rw [hρ]; nlinarith
  have hinc : ∀ z ∈ fwdHull W t \ fwdHull W s, ‖ConformalImage.mapOut (fwdHull W s) z - x‖ ≤ 6 * ρ := by
    intro z hz
    rw [hη.2.2 t (hs.trans hst.le), hη.2.2 s hs] at hz
    rw [hη.2.2 s hs]
    have := norm_mapOut_sub_le_of_trace (by linarith) hη' hη.1 hηR' hs hst.le htS hx hz
    linarith
  -- the shifted driver
  set V : ℝ → ℝ := fun r => W (s + r) - W s with hV
  have hVc : Continuous V := by fun_prop
  have hV0 : V 0 = 0 := by simp [hV]
  have hKh := isHPHull_fwdHull hW hs
  have heq := (ConformalImage.isMapOut_mapOut hKh).eqOn hKh (isMapOut_fwdMap hW hW0 hs)
  have hsub : fwdHull V (t - s) ⊆ closedBall ((x - W s : ℝ) : ℂ) (6 * ρ) := by
    intro w hw
    have hwH : w ∈ H := hw.1
    have hzK := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hs hwH
    have hfz := QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hs hwH
    set z := QuantumZipper.fwdMapInv W s w with hz
    have hmem : z ∈ fwdHull W (s + (t - s)) \ fwdHull W s := by
      rw [QuantumZipper.fwdHull_add_diff hW hs (by linarith)]
      exact ⟨hzK, by rw [hfz]; exact hw⟩
    rw [add_sub_cancel] at hmem
    have h1 := hinc z hmem
    rw [heq hzK] at h1
    simp only [hfz] at h1
    rw [mem_closedBall, dist_eq_norm]
    have e : w - ((x - W s : ℝ) : ℂ) = w + W s - x := by push_cast; ring
    rwa [e]
  have h0 : |V 0 - (x - W s)| ≤ 6 * ρ := by
    have h1 := closure_minimal hsub isClosed_closedBall
      (ConformalImageFull.zero_mem_closure_fwdHull hVc hV0 (by linarith))
    rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h1
    rwa [hV0, zero_sub, abs_neg]
  refine ⟨fun z hz => ?_, fun r hr => ?_⟩
  · have h1 := hinc z hz
    have h2 : ‖((x - W s : ℝ) : ℂ)‖ ≤ 6 * ρ := by
      rw [Complex.norm_real, Real.norm_eq_abs, ← abs_neg]
      rwa [hV0, zero_sub] at h0
    have e : ConformalImage.mapOut (fwdHull W s) z - W s =
        (ConformalImage.mapOut (fwdHull W s) z - x) + ((x - W s : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    linarith [norm_add_le (ConformalImage.mapOut (fwdHull W s) z - x) ((x - W s : ℝ) : ℂ)]
  · have h1 := ZhanGT4.abs_driver_sub_le hVc (by linarith) (by positivity) hsub h0
      (s := r - s) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h2 : V (r - s) = W r - W s := by simp [hV]
    rw [h2] at h1
    rw [hV0] at h0
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h0
    exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩

/-- The error in `step` is small for small `d`. -/
theorem exists_small (C R : ℝ) {ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ d, 0 < d ∧ d ≤ R ∧ 48 * (C * √(d * (R + 1))) < ε := by
  have h1 : Tendsto (fun d : ℝ => 48 * (C * √(d * (R + 1)))) (𝓝 0) (𝓝 (48 * (C * √(0 * (R + 1))))) :=
    Continuous.tendsto (by fun_prop) 0
  rw [zero_mul, Real.sqrt_zero, mul_zero, mul_zero] at h1
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨min R (δ / 2), lt_min hR (by positivity), min_le_left _ _, h2 ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min hR (by positivity))]
  linarith [min_le_right R (δ / 2)]

/-- **Yuan, Theorem 1.8**: locally uniform convergence of capacity-parametrised traces implies locally uniform
convergence of the drivers. -/
theorem driver_tendsto_of_trace_tendsto {W : ℕ → ℝ → ℝ} {η : ℕ → ℝ → ℂ} {W₀ : ℝ → ℝ}
    {η₀ : ℝ → ℂ} (hW : ∀ n, Continuous (W n)) (hW0 : ∀ n, W n 0 = 0)
    (hη : ∀ n, InteractingSLE.IsLoewnerTrace (W n) (η n)) (hηH : ∀ n, MapsTo (η n) (Ici 0) Hbar)
    (hW₀ : Continuous W₀) (hW₀0 : W₀ 0 = 0) (hη₀ : InteractingSLE.IsLoewnerTrace W₀ η₀)
    (hη₀H : MapsTo η₀ (Ici 0) Hbar)
    (hconv : ∀ S : ℝ, TendstoUniformlyOn η η₀ atTop (Icc 0 S)) :
    ∀ S : ℝ, TendstoUniformlyOn W W₀ atTop (Icc 0 S) := by
  intro S
  obtain ⟨C, hC, hstep⟩ := step
  set T := |S| + 1 with hT
  have hST : S + 1 ≤ T := by linarith [le_abs_self S]
  have hc₀ : ContinuousOn η₀ (Icc 0 T) := hη₀.2.1.mono fun u hu => hu.1
  have hc : ∀ n, ContinuousOn (η n) (Icc 0 T) := fun n => (hη n).2.1.mono fun u hu => hu.1
  obtain ⟨R, hR, hR₀, hRn⟩ := exists_forall_norm_lt_of_tendstoUniformlyOn hc₀ hc (hconv T)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨d, hd, hdR, hsmall⟩ := exists_small C R hR (show 0 < ε / 4 by positivity)
  set ρ := C * √(d * (R + 1)) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  obtain ⟨δ', hδ', huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc₀) (d / 3) (by positivity)
  set δ := min 1 (δ' / 2) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ δ' / 2 := min_le_right _ _
  -- oscillations over steps of length `δ`
  have hosc₀ : ∀ s, 0 ≤ s → s ≤ S → ∀ u ∈ Icc s (s + δ), ‖η₀ u - η₀ s‖ < d / 3 := fun s hs hsS u hu => by
    rw [← dist_eq_norm]
    refine huc u ⟨hs.trans hu.1, by linarith [hu.2]⟩ s ⟨hs, by linarith⟩ ?_
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
    linarith [hu.2]
  have hoscn : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → s ≤ S → ∀ u ∈ Icc s (s + δ), ‖η n u - η n s‖ < d := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconv T) (d / 3) (by positivity)] with n hn s hs hsS u hu
    have h1 := hn u ⟨hs.trans hu.1, by linarith [hu.2]⟩
    have h2 := hn s ⟨hs, by linarith⟩
    have h3 := hosc₀ s hs hsS u hu
    rw [← dist_eq_norm] at h3 ⊢
    have h4 := dist_triangle4 (η n u) (η₀ u) (η₀ s) (η n s)
    rw [dist_comm (η n u) (η₀ u)] at h4
    linarith
  have hS₀ : ∀ s, 0 ≤ s → s ≤ S → _ := fun s hs hsS =>
    hstep W₀ η₀ hW₀ hW₀0 hη₀ T R s (s + δ) d hs (by linarith) (by linarith) hd hdR
      (fun u hu => (hR₀ u hu).le) fun u hu => (hosc₀ s hs hsS u hu).trans (by linarith)
  have hSn : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → s ≤ S → _ := hoscn.mono fun n hn s hs hsS =>
    hstep (W n) (η n) (hW n) (hW0 n) (hη n) T R s (s + δ) d hs (by linarith) (by linarith) hd hdR
      (fun u hu => (hRn n u hu).le) (hn s hs hsS)
  -- closeness at a fixed time
  have hpt : ∀ s, 0 ≤ s → s ≤ S → ∀ᶠ n in atTop, |W n s - W₀ s| < ε / 2 := by
    intro s hs hsS
    have hsT : s ≤ T := by linarith
    obtain ⟨u, hu, hmem⟩ := hη₀.exists_mem_diff hW₀ hW₀0 hs (show s < s + δ by linarith)
    have huT : u ∈ Icc 0 T := ⟨hs.trans hu.1.le, by linarith [hu.2]⟩
    have hK₀ := hη₀.2.2 s hs
    have hηu : η₀ u ∈ H \ fillH (η₀ '' Icc 0 s) := ⟨hmem.1.1, by rw [← hK₀]; exact hmem.2⟩
    have hlim := tendsto_mapOut_apply hR hc₀ hη₀.1 hR₀ hc (fun n => (hη n).1) hRn (hconv T) hs hsT huT hηu
    have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hsT
    obtain ⟨U, hU, hUn⟩ := exists_nhds_eventually_subset hR (hc₀.mono hsub) (fun v hv => hR₀ v (hsub hv))
      (fun n => (hc n).mono hsub) (fun n v hv => hRn n v (hsub hv)) ((hconv T).mono hsub) hηu
    have hun := ((hconv T).tendsto_at huT).eventually hU
    have hclose := (Metric.tendsto_nhds.1 hlim) (ε / 8) (by positivity)
    filter_upwards [hSn, hUn, hun, hclose] with n h1 h2 h3 h4
    have h5 := h2 h3
    have hKn := (hη n).2.2 s hs
    have h6 : η n u ∈ fwdHull (W n) (s + δ) \ fwdHull (W n) s :=
      ⟨by rw [(hη n).2.2 _ (by linarith)]
          exact mem_fillH_image ⟨huT.1, hu.2⟩ h5.1, by rw [hKn]; exact h5.2⟩
    have h7 := (h1 s hs hsS).1 _ h6
    have h8 := (hS₀ s hs hsS).1 _ hmem
    rw [hKn] at h7
    rw [hK₀] at h8
    rw [← dist_eq_norm] at h7 h8
    have h9 := dist_triangle4 (W n s : ℂ) (ConformalImage.mapOut (fillH (η n '' Icc 0 s)) (η n u))
      (ConformalImage.mapOut (fillH (η₀ '' Icc 0 s)) (η₀ u)) (W₀ s : ℂ)
    rw [dist_comm (W n s : ℂ) (ConformalImage.mapOut _ _)] at h9
    have h10 : dist (W n s : ℂ) (W₀ s : ℂ) = |W n s - W₀ s| := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [h10] at h9
    linarith
  -- a finite grid
  have hgrid : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (⌈|S| / δ⌉₊ + 1), (k : ℝ) * δ ≤ S →
      |W n (k * δ) - W₀ (k * δ)| < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro k _
    by_cases hk : (k : ℝ) * δ ≤ S
    · exact (hpt _ (by positivity) hk).mono fun n hn _ => hn
    · exact Eventually.of_forall fun n h => absurd h hk
  filter_upwards [hSn, hgrid] with n h1 h2 s hs
  have hq : 0 ≤ s / δ := div_nonneg hs.1 hδ.le
  set k := ⌊s / δ⌋₊ with hk
  have hk1 : (k : ℝ) * δ ≤ s := (le_div_iff₀ hδ).1 (Nat.floor_le hq)
  have hk2 : s < (k : ℝ) * δ + δ := by
    have := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (s / δ))
    linarith
  have hkS : (k : ℝ) * δ ≤ S := hk1.trans hs.2
  have hkr : k ∈ Finset.range (⌈|S| / δ⌉₊ + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine (Nat.floor_le_ceil _).trans (Nat.ceil_mono ?_)
    exact div_le_div_of_nonneg_right (hs.2.trans (le_abs_self S)) hδ.le
  have a1 := (h1 _ (by positivity) hkS).2 s ⟨hk1, hk2.le⟩
  have a2 := (hS₀ _ (by positivity) hkS).2 s ⟨hk1, hk2.le⟩
  have a3 := h2 k hkr hkS
  rw [Real.dist_eq]
  have b1 := abs_le.1 a1
  have b2 := abs_le.1 a2
  have b3 := abs_lt.1 a3
  exact abs_lt.2 ⟨by linarith [b1.2, b2.1, b3.2], by linarith [b1.1, b2.2, b3.1]⟩

end IGBlueprint.Lib.ExtYuan
