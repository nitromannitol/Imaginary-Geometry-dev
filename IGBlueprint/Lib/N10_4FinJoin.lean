import IGBlueprint.Lib.N10_4FinTest

/-!
# Node 10.4: joining a point to the near bank

`join`: a point of the physical strip close to the image of the bank `s` and far from the image of the
other bank is joined, in the strip of the chart, to the bank `s` by a connected set that the chart sends
close to the point. `diam_small`: such sets are small in the strip of the chart, uniformly over the charts
(a form of Beurling's estimate, from the logarithmic cutoff and the cover by disks).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_4Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (closed_cases realPt_not_half realPt_mem realPt_zero sign_opp)
open IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N10_7Fin (Zp)

/-- The chart sends the point of the strip to a finite point within `ρ` of `z₀`. -/
def Near (Φ : SphereMap) (z₀ : ℂ) (ρ : ℝ) (ζ : ℂ) : Prop :=
  Φ (logPoint ζ) ≠ pt 0 ∧ Φ (logPoint ζ) ≠ pole ∧ ‖lg (Φ (logPoint ζ)) - z₀‖ < ρ

theorem logPoint_ne_zero (z : ℂ) : logPoint z ≠ pt 0 := fun h =>
  Complex.exp_ne_zero z (OnePoint.coe_injective h)

theorem logPoint_ne_pole (z : ℂ) : logPoint z ≠ pole := OnePoint.coe_ne_infty _

theorem near_of {Φ : SphereMap} {z₀ : ℂ} {ρ : ℝ} {ζ w : ℂ} (hw : w ∈ Sclosed)
    (h : Φ (logPoint ζ) = logPoint w) (hd : ‖w - z₀‖ < ρ) : Near Φ z₀ ρ ζ := by
  unfold Near
  rw [h, lg_logPoint hw]
  exact ⟨logPoint_ne_zero w, logPoint_ne_pole w, hd⟩

/-- **Joining a point to the near bank.** -/
theorem join {Φ : SphereMap} (hΦ : Zp Φ) {s : Side} {p₀ : Sph} (hp : p₀ ∈ closure half) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Sclosed) (hpz : Φ p₀ = logPoint z₀) {d δ : ℝ} (hd : 0 < d) (hδ : δ ≤ d)
    (hopp : ∀ y ∈ bankLog Φ s.opp, d ≤ ‖z₀ - y‖) {x : ℂ} (hx : x ∈ bankLog Φ s) (hxz : ‖z₀ - x‖ < δ) :
    (lg p₀ ∈ Sclosed ∧ logPoint (lg p₀) = p₀) ∧
    ∃ K ⊆ Sclosed, IsPreconnected K ∧ lg p₀ ∈ K ∧ (∃ y ∈ K, y.im = bankCoord s) ∧
      ∀ ζ ∈ K, Near Φ z₀ δ ζ := by
  have hδ0 : 0 < δ := (norm_nonneg _).trans_lt hxz
  have hA : ∀ q ∈ closure s.opp.physicalRay, ∀ w ∈ Sclosed, Φ q = logPoint w → ¬ ‖w - z₀‖ < d := by
    intro q hq w hw e hlt
    have h1 := hopp w ⟨hw, by show logPoint w ∈ _; rw [← e]; exact ⟨q, hq, rfl⟩⟩
    rw [norm_sub_rev] at h1
    linarith
  have hz0 : ‖z₀ - z₀‖ < d := by simpa using hd
  have h0 : p₀ ≠ pt 0 := fun e =>
    hA _ (N5_2Fin.pt_zero_closure _) z₀ hz₀ (by rw [← e]; exact hpz) hz0
  have h1 : p₀ ≠ pole := fun e =>
    hA _ (N5_2Fin.pole_closure _) z₀ hz₀ (by rw [← e]; exact hpz) hz0
  obtain ⟨hl, hle⟩ := lg_spec hp h0 h1
  refine ⟨⟨hl, hle⟩, ?_⟩
  -- a real point goes to the bank `s`
  have real : ∀ p ∈ closure half, p ∉ half → p ≠ pt 0 → p ≠ pole → ∀ w ∈ Sclosed, Φ p = logPoint w →
      ‖w - z₀‖ < d → (lg p).im = bankCoord s := by
    intro p hp hph hp0 hp1 w hw e hlt
    rcases closed_cases hp with h | h | ⟨t, rfl⟩
    · exact absurd h hph
    · exact absurd h hp1
    · refine lg_bank ?_
      have h3 : t ≠ 0 := fun e => hp0 (by rw [e, realPt_zero])
      refine lt_of_le_of_ne (not_lt.1 fun h4 => ?_)
        (mul_ne_zero (by cases s <;> norm_num [Side.sign]) h3).symm
      exact hA (realPt t) (subset_closure ⟨t, by show 0 < s.opp.sign * t; rw [sign_opp]; linarith, rfl⟩)
        w hw e hlt
  by_cases hph : p₀ ∈ half
  swap
  · refine ⟨{lg p₀}, singleton_subset_iff.2 hl, isPreconnected_singleton, rfl,
      ⟨_, rfl, real p₀ hp hph h0 h1 z₀ hz₀ hpz hz0⟩, ?_⟩
    rintro _ rfl
    exact near_of hz₀ (by rw [hle, hpz]) (by simpa using hδ0)
  obtain ⟨hxS, q, hq, hqx⟩ := hx
  set γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * z₀ + (t : ℂ) * x with hγ
  have hγc : Continuous γ := by fun_prop
  have hγS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Sclosed := fun t ht => by
    have e : (γ t).im = (1 - t) * z₀.im + t * x.im := by
      simp only [hγ, Complex.add_im, Complex.im_ofReal_mul]
    obtain ⟨a1, a2⟩ := hz₀
    obtain ⟨b1, b2⟩ := hxS
    have t1 : 0 ≤ 1 - t := by linarith [ht.2]
    constructor
    · rw [e]; exact add_nonneg (mul_nonneg t1 a1) (mul_nonneg ht.1 b1)
    · rw [e]
      calc _ ≤ (1 - t) * π + t * π :=
            add_le_add (mul_le_mul_of_nonneg_left a2 t1) (mul_le_mul_of_nonneg_left b2 ht.1)
        _ = π := by ring
  have hγd : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - z₀‖ < δ := fun t ht => by
    have e : γ t - z₀ = ((-t : ℝ) : ℂ) * (z₀ - x) := by simp only [hγ]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1]
    nlinarith [ht.1, ht.2, norm_nonneg (z₀ - x)]
  have hPc : Continuous fun t => logPoint (γ t) := continuous_logPoint.comp hγc
  set V := Φ '' half with hV
  set A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | logPoint (γ t) ∉ V} with hAd
  have hAc : IsClosed A := isClosed_Icc.inter (hΦ.isOpen_image.isClosed_compl.preimage hPc)
  have hA1 : (1 : ℝ) ∈ A := by
    refine ⟨⟨zero_le_one, le_rfl⟩, fun hm => ?_⟩
    have e : γ 1 = x := by simp [hγ]
    rw [e, ← hqx] at hm
    obtain ⟨q', hq', hqe⟩ := hm
    have h2 := hΦ.uni q (N5_2Fin.ray_closure_half s hq) q' hq' hqe.symm
    rw [← h2] at hq'
    exact disjoint_left.1 (ChartChoice.disjoint_half_ray s) hq' hq
  have hAb : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set T := sInf A with hT
  have hTA : T ∈ A := hAc.csInf_mem ⟨1, hA1⟩ hAb
  have hlt : ∀ t ∈ Ico 0 T, logPoint (γ t) ∈ V := fun t ht => by
    by_contra hn
    exact absurd (csInf_le hAb (show t ∈ A from ⟨⟨ht.1, ht.2.le.trans hTA.1.2⟩, hn⟩))
      (not_le.2 ht.2)
  have e0 : γ 0 = z₀ := by simp [hγ]
  have h0V : logPoint (γ 0) ∈ V := by
    rw [e0, ← hpz]
    exact ⟨_, hph, rfl⟩
  have hT0 : 0 < T := lt_of_le_of_ne hTA.1.1 fun e => hTA.2 (e ▸ h0V)
  obtain ⟨β, hβc, hβs, hβh⟩ := hΦ.lift hT0 (γ := fun t => logPoint (γ t))
    hPc.continuousOn fun t ht => hlt t ⟨ht.1.le, ht.2⟩
  have hsub : ∀ t ∈ Icc 0 T, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hTA.1.2⟩
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hT0.le, le_rfl⟩
  have hβ0 : β 0 = p₀ := by
    refine hΦ.uni _ (hβs 0 h0T).1 _ hph ?_
    rw [(hβs 0 h0T).2, hpz, e0]
  have hdd : ∀ t ∈ Icc 0 T, ‖γ t - z₀‖ < d := fun t ht => (hγd t (hsub t ht)).trans_le hδ
  have hne : ∀ t ∈ Icc 0 T, β t ≠ pt 0 ∧ β t ≠ pole := fun t ht =>
    ⟨fun e => hA _ (N5_2Fin.pt_zero_closure _) _ (hγS t (hsub t ht))
        (by rw [← e]; exact (hβs t ht).2) (hdd t ht),
      fun e => hA _ (N5_2Fin.pole_closure _) _ (hγS t (hsub t ht))
        (by rw [← e]; exact (hβs t ht).2) (hdd t ht)⟩
  have hlgs : ∀ t ∈ Icc 0 T, lg (β t) ∈ Sclosed ∧ logPoint (lg (β t)) = β t := fun t ht =>
    lg_spec (hβs t ht).1 (hne t ht).1 (hne t ht).2
  have hZc : ContinuousOn (fun t => lg (β t)) (Icc 0 T) :=
    continuousOn_lg.comp hβc fun t ht => ⟨(hβs t ht).1, by
      rintro (e | e)
      · exact (hne t ht).1 e
      · exact (hne t ht).2 e⟩
  refine ⟨(fun t => lg (β t)) '' Icc 0 T, ?_, isPreconnected_Icc.image _ hZc,
    ⟨0, h0T, by show lg (β 0) = _; rw [hβ0]⟩, ⟨_, ⟨T, hTT, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (hlgs t ht).1
  · exact real (β T) (hβs T hTT).1 (fun hm => hTA.2 (by rw [← (hβs T hTT).2]; exact ⟨_, hm, rfl⟩))
      (hne T hTT).1 (hne T hTT).2 _ (hγS T (hsub T hTT)) (hβs T hTT).2 (hdd T hTT)
  · rintro _ ⟨t, ht, rfl⟩
    refine near_of (hγS t (hsub t ht)) ?_ (hγd t (hsub t ht))
    show Φ (logPoint (lg (β t))) = _
    rw [(hlgs t ht).2]
    exact (hβs t ht).2

/-- **Sets sent close to a point far from the other bank are small.** -/
theorem diam_small {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ {Φ : SphereMap} {s : Side} {z₀ : ℂ} {d : ℝ} {K : Set ℂ}, Zp Φ → 0 < d →
      (∀ y ∈ bankLog Φ s.opp, d ≤ ‖z₀ - y‖) → K ⊆ Sclosed → IsPreconnected K →
      (∀ ζ ∈ K, Near Φ z₀ (ρ * d) ζ) → ∀ p ∈ K, ∀ q ∈ K, ‖q - p‖ ≤ η := by
  obtain ⟨C, hC, hcov⟩ := test_cover one_pos
  obtain ⟨ρ, hρ0, hρ1, hcut⟩ := exists_cut (E := η / (2 * C)) (by positivity)
  refine ⟨ρ / 2, by positivity, by linarith, fun {Φ s z₀ d K} hΦ hd hopp hK hKc hnear p hp q hq => ?_⟩
  obtain ⟨u, us, uc, u1, u0, uE⟩ := hcut z₀ (d / 2) (by positivity)
  obtain ⟨S, r, hS, hr, hsub, hsum, hbd⟩ := hcov (s := s) hΦ us uc (fun y hy => by
    filter_upwards [ball_mem_nhds y (half_pos hd)] with z hz
    refine u0 z fun h => ?_
    have h1 := hopp y hy
    rw [mem_ball, dist_eq_norm] at hz h
    have h2 : ‖z₀ - y‖ ≤ ‖z - y‖ + ‖z - z₀‖ := by
      calc ‖z₀ - y‖ = ‖(z - y) - (z - z₀)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith) uE
  have := hS.to_subtype
  have h1 : K ⊆ ⋃ i : S, ball (i : ℂ) (r i) := by
    intro ζ hζ
    obtain ⟨h2, h3, h4⟩ := hnear ζ hζ
    have h5 := hsub (show ζ ∈ {z ∈ Sclosed | rd u (Φ (logPoint z)) = 1} from ⟨hK hζ, by
      rw [rd_eq h2 h3]
      refine u1 _ ?_
      rw [mem_closedBall, dist_eq_norm]
      linarith⟩)
    simpa only [iUnion_coe_set] using h5
  have h2 := N10_2.dist_le_of_cover hKc (fun i : S => (i : ℂ)) (fun i : S => r i) h1 hp hq
  simp only [Real.rpow_one] at hsum hbd
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i : S => (hr i i.2).le) hsum,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two
    (tsum_nonneg fun i : S => (hr i i.2).le))).1 h2
  have h4 : 2 * (C * (η / (2 * C))) = η := by field_simp
  linarith

end IGBlueprint.Lib.N10_4Fin
