import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N28_2P7Orient
import IGBlueprint.Lib.N27_6FinDia
import IGBlueprint.Lib.N27_4FinFlat
import IGBlueprint.Lib.N28_2FinTrack
import IGBlueprint.Lib.N29_7FinScale
import IGBlueprint.Lib.N27_2Sector

/-!
# Node 62.8: lifts of secants at a real point

`half_turn`: a map of the closed half disc with a pair lift, real and increasing on the reals, keeps the upper half-plane, and its
lift is the difference of the principal arguments up to one number of turns.
`exists_lift`: a pair lift whose diagonal is a given lift of the derivative.
`arrive`: the normalized argument of the last secants of a path which arrives at a real point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N27_3Fin (pairLift_mono pairLift_comp argOf_neg argOf_star)

variable {G : ℂ → ℂ} {M : ℂ → ℂ → ℝ} {r : ℝ}

theorem real_mem_base {x : ℝ} (hx : x ∈ Ioo (-r) r) : (x : ℂ) ∈ base r :=
  ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hx.1, hx.2⟩⟩

theorem base_mono {r' : ℝ} (h : r' ≤ r) : base r' ⊆ base r := fun _ hz => ⟨hz.1, hz.2.trans_le h⟩

theorem half_sub_base : halfDisk r ⊆ base r := fun _ hz => ⟨le_of_lt hz.1, mem_ball_zero_iff.1 hz.2⟩

theorem base_sub_closure : base r ⊆ closure (halfDisk r) := fun _ hz => N27_6Fin.mem_clHalf hz.1 hz.2

theorem base_punctured (r : ℝ) : IsPreconnected {z : ℂ | z ∈ base r ∧ z ≠ 0} := by
  convert N27_3Fin.closedHalf_preconnected r using 1
  ext z
  simp only [base, mem_ofPred_eq, mem_ball_zero_iff]
  tauto

theorem base_upper (r : ℝ) : IsPreconnected {z : ℂ | z ∈ base r ∧ 0 < z.im} := by
  have h : {z : ℂ | z ∈ base r ∧ 0 < z.im} = ball 0 r ∩ {z : ℂ | 0 < z.im} := by
    ext z
    simp only [base, mem_ofPred_eq, mem_inter_iff, mem_ball_zero_iff]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.le, h.1⟩, h.2⟩⟩
  rw [h]
  exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected

/-- For two complex numbers opposite over the real axis. -/
theorem arg_star_neg {w : ℂ} (h0 : w ≠ 0) (hi : 0 ≤ w.im) : (star (-w)).arg = π - w.arg := by
  have h1 : ArgOf (π - w.arg) (star (-w)) := by
    have h2 := argOf_star (argOf_neg (N27_1Fin.argOf_arg h0))
    have h3 := (N29_1.argOf_add_int_mul (x := -(w.arg + π)) (z := star (-w)) 1).2 h2
    convert h3 using 1
    unfold fullTurn; push_cast; ring
  have h2 : (star (-w)).im = w.im := by simp
  refine N27_3Fin.eq_of_window (c := 0) (N27_1Fin.argOf_arg h1.1) h1 ?_ ?_
  · rw [zero_add]; exact ⟨Complex.arg_nonneg_iff.2 (by rw [h2]; exact hi), Complex.arg_le_pi _⟩
  · rw [zero_add]
    exact ⟨by linarith [Complex.arg_le_pi w], by linarith [Complex.arg_nonneg_iff.2 hi]⟩

/-- On the reals the lift of an increasing map is one number of turns. -/
theorem real_pairs (hr : 0 < r) (hL : PairLift (base r) G M) (hre : ∀ x ∈ Ioo (-r) r, (G (x : ℝ)).im = 0)
    (hm : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-r) r)) :
    ∃ m : ℤ, ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, x ≠ y → M (x : ℝ) (y : ℝ) = m * fullTurn := by
  have hc : IsPreconnected (secantDomain (Ioo (-r) r)) :=
    (N28_2Fin.convex_secant (convex_Ioo _ _)).isPreconnected
  have hcont : ContinuousOn (fun p : ℝ × ℝ => M (p.1 : ℝ) (p.2 : ℝ)) (secantDomain (Ioo (-r) r)) :=
    hL.1.comp (f := fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) (by fun_prop) fun p hp =>
      ⟨real_mem_base hp.1, real_mem_base hp.2.1, fun h => hp.2.2.ne (Complex.ofReal_injective h)⟩
  have hint : ∀ p ∈ secantDomain (Ioo (-r) r), ∃ j : ℤ, M (p.1 : ℝ) (p.2 : ℝ) = j * fullTurn := by
    intro p hp
    have h1 := (hL.2 _ (real_mem_base hp.1) _ (real_mem_base hp.2.1)
      fun h => hp.2.2.ne (Complex.ofReal_injective h)).1
    have h2 : (G (p.2 : ℝ) - G (p.1 : ℝ)) / ((p.2 : ℂ) - (p.1 : ℂ)) =
        (((G (p.2 : ℝ)).re - (G (p.1 : ℝ)).re) / (p.2 - p.1) : ℝ) := by
      have e1 : G (p.2 : ℝ) = ((G (p.2 : ℝ)).re : ℂ) := Complex.ext rfl (hre _ hp.2.1)
      have e2 : G (p.1 : ℝ) = ((G (p.1 : ℝ)).re : ℂ) := Complex.ext rfl (hre _ hp.1)
      rw [e1, e2]; push_cast; simp
    rw [h2] at h1
    have h3 : 0 < ((G (p.2 : ℝ)).re - (G (p.1 : ℝ)).re) / (p.2 - p.1) :=
      div_pos (sub_pos.2 (hm hp.1 hp.2.1 hp.2.2)) (sub_pos.2 hp.2.2)
    obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff h1 (N27_3Fin.argOf_of_pos h3)
    exact ⟨j, by linarith⟩
  have h0 : ((-(r / 2), r / 2) : ℝ × ℝ) ∈ secantDomain (Ioo (-r) r) :=
    ⟨⟨by show -r < -(r / 2); linarith, by show -(r / 2) < r; linarith⟩,
      ⟨by show -r < r / 2; linarith, by show r / 2 < r; linarith⟩, by show -(r / 2) < r / 2; linarith⟩
  obtain ⟨m, hm'⟩ := hint _ h0
  refine ⟨m, fun x hx y hy hxy => ?_⟩
  rcases lt_or_gt_of_ne hxy with h | h
  · exact (N29_1.connected_turn_constant hc hcont hint (x := (x, y)) ⟨hx, hy, h⟩ h0).trans hm'
  · rw [(hL.2 _ (real_mem_base hx) _ (real_mem_base hy) fun he => hxy (Complex.ofReal_injective he)).2]
    exact (N29_1.connected_turn_constant hc hcont hint (x := (y, x)) ⟨hy, hx, h⟩ h0).trans hm'

/-- **The lift at a real point.** -/
theorem half_turn (hr : 0 < r) (hL : PairLift (base r) G M) (hG : ContinuousOn G (base r)) (h0 : G 0 = 0)
    (hre : ∀ x ∈ Ioo (-r) r, (G (x : ℝ)).im = 0)
    (hm : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-r) r)) :
    ∃ m : ℤ, (∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, x ≠ y → M (x : ℝ) (y : ℝ) = m * fullTurn) ∧
      ∃ r' ∈ Ioc 0 r, ∀ z ∈ base r', (0 < z.im → 0 < (G z).im) ∧
        (z ≠ 0 → M 0 z + z.arg = (G z).arg + m * fullTurn) := by
  obtain ⟨m, hM⟩ := real_pairs hr hL hre hm
  refine ⟨m, hM, ?_⟩
  have hB0 : (0 : ℂ) ∈ base r := ⟨by simp, by simpa using hr⟩
  have h0I : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have haI : r / 2 ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have hbI : -(r / 2) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have hinj : ∀ z ∈ base r, ∀ w ∈ base r, G z = G w → z = w := fun z hz w hw he => by
    by_contra hn; exact N28_2P7.lift_ne hL hz hw hn he
  have ha : 0 < (G ((r / 2 : ℝ) : ℂ)).re := by
    have := hm h0I haI (by linarith); simpa [h0] using this
  have hb : (G ((-(r / 2) : ℝ) : ℂ)).re < 0 := by
    have := hm hbI h0I (by linarith); simpa [h0] using this
  -- real values are taken only at real points
  obtain ⟨r', hr', hr'r, hreal⟩ : ∃ r' > 0, r' ≤ r ∧ ∀ z ∈ base r', (G z).im = 0 → z.im = 0 := by
    have h1 : ∀ᶠ z in 𝓝[base r] (0 : ℂ), (G z).re ∈ Ioo (G ((-(r / 2) : ℝ) : ℂ)).re (G ((r / 2 : ℝ) : ℂ)).re := by
      have h2 := (Complex.continuous_re.comp_continuousOn hG) 0 hB0
      refine h2 (Ioo_mem_nhds ?_ ?_) <;> simp only [Function.comp, h0, Complex.zero_re] <;> assumption
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min δ r, lt_min hδ hr, min_le_right _ _, fun z hz hi => ?_⟩
    have hzr := base_mono (min_le_right δ r) hz
    have h4 := h3 ⟨mem_ball_zero_iff.2 (hz.2.trans_le (min_le_left _ _)), hzr⟩
    have hsub : Icc (-(r / 2)) (r / 2) ⊆ Ioo (-r) r := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hc : ContinuousOn (fun x : ℝ => (G x).re) (Icc (-(r / 2)) (r / 2)) :=
      Complex.continuous_re.comp_continuousOn (hG.comp (by fun_prop) fun x hx => real_mem_base (hsub hx))
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc (by linarith) hc ⟨h4.1.le, h4.2.le⟩
    have : (x : ℂ) = z := hinj _ (real_mem_base (hsub hx)) _ hzr (Complex.ext hxe ((hre x (hsub hx)).trans hi.symm))
    rw [← this]; simp
  -- the lift from the origin
  set θ : ℂ → ℝ := fun z => M 0 z + z.arg with hθ
  set W : Set ℂ := {z | z ∈ base r' ∧ z ≠ 0} with hW
  have hWr : ∀ z ∈ W, z ∈ base r ∧ z ≠ 0 := fun z hz => ⟨base_mono hr'r hz.1, hz.2⟩
  have hθc : ContinuousOn θ W := by
    refine ContinuousOn.add ?_ (N28_2P7.continuousOn_arg_up.mono fun z hz => ⟨hz.1.1, hz.2⟩)
    exact hL.1.comp (f := fun z : ℂ => ((0 : ℂ), z)) (by fun_prop) fun z hz =>
      ⟨hB0, (hWr z hz).1, fun h => hz.2 h.symm⟩
  have hθa : ∀ z ∈ W, ArgOf (θ z) (G z) := fun z hz => by
    have := N28_2P7.lift_arg hL hB0 (hWr z hz).1 hz.2.symm
    simpa only [h0, sub_zero] using this
  have hxI : r' / 2 ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have hyI : -(r' / 2) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have hxW : ((r' / 2 : ℝ) : ℂ) ∈ W := ⟨real_mem_base ⟨by linarith, by linarith⟩,
    by exact_mod_cast (half_pos hr').ne'⟩
  have hyW : ((-(r' / 2) : ℝ) : ℂ) ∈ W := ⟨real_mem_base ⟨by linarith, by linarith⟩,
    by exact_mod_cast (neg_lt_zero.2 (half_pos hr')).ne⟩
  have hθx : θ ((r' / 2 : ℝ) : ℂ) = m * fullTurn := by
    have := hM 0 h0I _ hxI (half_pos hr').ne
    simp only [hθ]
    rw [Complex.arg_ofReal_of_nonneg (half_pos hr').le, add_zero]
    simpa using this
  have hθy : θ ((-(r' / 2) : ℝ) : ℂ) = m * fullTurn + π := by
    have := hM 0 h0I _ hyI (by linarith)
    simp only [hθ]
    rw [Complex.arg_ofReal_of_neg (by linarith)]
    rw [← this]; simp
  have hGx : G ((r' / 2 : ℝ) : ℂ) = ((G ((r' / 2 : ℝ) : ℂ)).re : ℂ) := Complex.ext rfl (hre _ hxI)
  have hGy : G ((-(r' / 2) : ℝ) : ℂ) = ((G ((-(r' / 2) : ℝ) : ℂ)).re : ℂ) := Complex.ext rfl (hre _ hyI)
  have hGxp : 0 < (G ((r' / 2 : ℝ) : ℂ)).re := by
    have := hm h0I hxI (half_pos hr'); simpa [h0] using this
  have hGyn : (G ((-(r' / 2) : ℝ) : ℂ)).re < 0 := by
    have := hm hyI h0I (by linarith); simpa [h0] using this
  have hreal' : ∀ z ∈ base r', z.im = 0 → (G z).im = 0 := fun z hz hi => by
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl hi
    have h1 := hz.2
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
    rw [e]; exact hre _ ⟨by linarith, by linarith⟩
  -- the sign
  have hpos : ∀ z ∈ base r', 0 < z.im → 0 < (G z).im := by
    by_contra! hn
    obtain ⟨z₀, hz₀, hi₀, hn₀⟩ := hn
    have hord := ((base_upper r').image (fun z => (G z).im) (Complex.continuous_im.comp_continuousOn
      (hG.mono fun z hz => base_mono hr'r hz.1))).ordConnected
    have hall : ∀ z ∈ base r', 0 < z.im → (G z).im ≤ 0 := fun z hz hi => by
      by_contra! hp
      obtain ⟨w, hw, he⟩ := hord.out ⟨z₀, ⟨hz₀, hi₀⟩, rfl⟩ ⟨z, ⟨hz, hi⟩, rfl⟩ ⟨hn₀, hp.le⟩
      exact hw.2.ne' (hreal w hw.1 he)
    have h5 := N27_4Fin.lower_arg (base_punctured r') hθc hθa (fun z hz => by
      rcases hz.1.1.eq_or_lt with h | h
      · exact (hreal' z hz.1 h.symm).le
      · exact hall z hz.1 h) hxW hyW
    rw [hθx, hθy, hGx, hGy] at h5
    simp only [Complex.star_def, Complex.conj_ofReal] at h5
    rw [Complex.arg_ofReal_of_nonneg hGxp.le, Complex.arg_ofReal_of_neg hGyn] at h5
    linarith [Real.pi_pos]
  refine ⟨r', ⟨hr', hr'r⟩, fun z hz => ⟨hpos z hz, fun hz0 => ?_⟩⟩
  have h5 := N27_4Fin.upper_arg (base_punctured r') hθc hθa (fun w hw => by
    rcases hw.1.1.eq_or_lt with h | h
    · exact (hreal' w hw.1 h.symm).ge
    · exact (hpos w hw.1 h).le) (show z ∈ W from ⟨hz, hz0⟩) hxW
  rw [hθx, hGx, Complex.arg_ofReal_of_nonneg hGxp.le] at h5
  show θ z = _
  linarith

/-- **A pair lift with a given diagonal.** -/
theorem exists_lift {f : ℂ → ℂ} {a : ℂ → ℝ} (hr : 0 < r) (hc : ContinuousOn f (closure (halfDisk r)))
    (hi : InjOn f (closure (halfDisk r))) (hd : DifferentiableOn ℂ f (halfDisk r)) (ha : Lift (halfDisk r) f a) :
    ∃ L, PairLift (closure (halfDisk r)) f L ∧ ∀ z ∈ halfDisk r, Tendsto (L z) (𝓝[≠] z) (𝓝 (a z)) := by
  have ho : IsOpen (halfDisk r) := N26_2.isOpen_halfDisk r
  have hv : Convex ℝ (halfDisk r) :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball _ _)
  have hz₀ : (r / 2 : ℝ) * Complex.I ∈ halfDisk r := by
    refine ⟨?_, ?_⟩
    · show 0 < (((r / 2 : ℝ) : ℂ) * Complex.I).im
      simpa using half_pos hr
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr),
        Complex.norm_I, mul_one]
      linarith
  obtain ⟨L, hL⟩ := N27_2.lift_convex ho hv hz₀ hc hi hd
  obtain ⟨α, hα, hαL⟩ := N27_6Fin.diag_lift ho hd (hi.mono subset_closure) (pairLift_mono hL subset_closure)
  have hint : ∀ z ∈ halfDisk r, ∃ j : ℤ, α z - a z = j * fullTurn := fun z hz =>
    N27_3Fin.argOf_diff (hα.2 z hz) (ha.2 z hz)
  obtain ⟨j, hj⟩ := hint _ hz₀
  refine ⟨fun z w => L z w - j * (2 * π), N29_7Fin.pairLift_sub hL j, fun z hz => ?_⟩
  have h1 := N29_1.connected_turn_constant hv.isPreconnected (hα.1.sub ha.1) hint hz hz₀
  have h2 : a z = α z - j * (2 * π) := by
    have h3 : α z - a z = j * fullTurn := h1.trans hj
    unfold fullTurn at h3; linarith
  rw [h2]; exact (hαL z hz).sub_const _

/-- **A chart on the left side of a passage**, as small as one wants. -/
theorem exists_left {c : Passage} {τ : ℝ} (h : c.localArc τ) {U : Set ℂ} (hU : U ∈ 𝓝 (c.pos τ)) {N : Set ℝ}
    (hN : N ∈ 𝓝 τ) : ∃ (r : ℝ) (Φ : ℂ → ℂ) (L : ℂ → ℂ → ℝ) (α : ℂ → ℝ) (ρ : ℝ → ℝ),
      SideChart c .left τ r Φ L α ρ ∧ Lift (halfDisk r) Φ α ∧ MapsTo Φ (base r) U ∧ MapsTo ρ (Ioo (-r) r) N := by
  obtain ⟨d, hd, hI, hc, hi, -⟩ := h
  have hs : ∀ u ∈ Icc (-d) d, τ + u ∈ Icc (τ - d) (τ + d) := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨r, φ, g, hr, h1, h2, h3, h4, h5, h6, h7⟩ := N27_2.chart (p := fun u => c.pos (τ + u)) hd
    (hc.comp (by fun_prop) hs) (fun u hu v hv he => add_left_cancel (hi (hs u hu) (hs v hv) he))
  have hφ0 : φ 0 = c.pos τ := by have := h7 0; simpa [h5] using this
  have hcl0 : (0 : ℂ) ∈ closure (halfDisk r) := N27_6Fin.mem_clHalf (by simp) (by simpa using hr)
  obtain ⟨r₁, hr₁, k1⟩ : ∃ r₁ > 0, ∀ z ∈ closure (halfDisk r), ‖z‖ < r₁ → φ z ∈ U := by
    have := (h1 0 hcl0).tendsto
    rw [hφ0] at this
    obtain ⟨r₁, h8, h9⟩ := Metric.mem_nhdsWithin_iff.1 (this hU)
    exact ⟨r₁, h8, fun z hz hzr => h9 ⟨mem_ball_zero_iff.2 hzr, hz⟩⟩
  obtain ⟨r₂, hr₂, k2⟩ : ∃ r₂ > 0, ∀ x ∈ Ioo (-r₂) r₂, g x ∈ Icc (-d) d ∧ τ + g x ∈ N := by
    have h8 : ∀ᶠ x in 𝓝 (0 : ℝ), g x ∈ Icc (-d) d ∧ τ + g x ∈ N := by
      refine Filter.Eventually.and ?_ ?_
      · exact h4.continuousAt (by rw [h5]; exact Icc_mem_nhds (by linarith) hd)
      · have h9 : ContinuousAt (fun x => τ + g x) 0 := (h4.const_add τ).continuousAt
        exact h9 (by simpa [h5] using hN)
    obtain ⟨r₂, h9, h10⟩ := Metric.eventually_nhds_iff.1 h8
    exact ⟨r₂, h9, fun x hx => h10 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hx)⟩
  set q := min r (min r₁ r₂) with hq
  have hq0 : 0 < q := lt_min hr (lt_min hr₁ hr₂)
  have hqr : q ≤ r := min_le_left _ _
  have hq1 : q ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hq2 : q ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : halfDisk q ⊆ halfDisk r := fun z hz => ⟨hz.1, ball_subset_ball hqr hz.2⟩
  have hB : base q ⊆ closure (halfDisk r) := (base_mono hqr).trans base_sub_closure
  obtain ⟨a, ha⟩ : ∃ a, Lift (halfDisk q) φ a := by
    have hv : Convex ℝ (halfDisk q) :=
      (convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball _ _)
    have hz₀ : (q / 2 : ℝ) * Complex.I ∈ halfDisk q := by
      refine ⟨?_, ?_⟩
      · show 0 < (((q / 2 : ℝ) : ℂ) * Complex.I).im
        simpa using half_pos hq0
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hq0),
          Complex.norm_I, mul_one]
        linarith
    obtain ⟨L, hL⟩ := N27_2.lift_convex (N26_2.isOpen_halfDisk q) hv hz₀ (h1.mono (closure_mono hsub))
      (h2.mono (closure_mono hsub)) (h3.mono hsub)
    obtain ⟨a, ha, -⟩ := N27_6Fin.diag_lift (N26_2.isOpen_halfDisk q) (h3.mono hsub)
      (h2.mono (hsub.trans subset_closure)) (pairLift_mono hL subset_closure)
    exact ⟨a, ha⟩
  obtain ⟨L, hL, hLa⟩ := exists_lift hq0 (h1.mono (closure_mono hsub)) (h2.mono (closure_mono hsub)) (h3.mono hsub) ha
  refine ⟨q, φ, L, a, fun x => τ + g x, ⟨hq0, h1.mono hB, h2.mono hB, h3.mono hsub, pairLift_mono hL base_sub_closure,
    hLa, by simp [h5], (h4.const_add τ).continuousOn, fun x hx y hy hxy => ?_, fun x hx => ⟨?_, h7 x⟩⟩, ha,
    fun z hz => k1 z (hB hz) (hz.2.trans_le hq1), fun x hx => (k2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2⟩
  · have := h6 ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy
    show (1 : ℝ) * (τ + g x) < 1 * (τ + g y)
    linarith
  · exact hI (hs _ (k2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1)

/-- **The last secants of a path which arrives at a real point.** -/
theorem arrive {v : ℝ → ℂ} {a : ℝ → ℝ → ℝ} (ha : liftedSecants (Ico 0 1) v a)
    (hn : ∀ t ∈ Ioo (0 : ℝ) 1, a 0 t = (v t - v 0).arg) (h0 : v 0 = 0)
    (hi : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ (v t).im) {s : Side} {t x₀ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hx : v t = (x₀ : ℝ))
    (hs : x₀ ∈ s.ray) {u : ℝ} (hu : u ∈ Ico 0 t) : a u t = (v u - x₀).arg + s.select π (-π) := by
  have hp : ∀ w ∈ Ico 0 t, (w, t) ∈ secantDomain (Ico (0 : ℝ) 1) := fun w hw =>
    ⟨⟨hw.1, hw.2.trans ht.2⟩, ⟨ht.1.le, ht.2⟩, hw.2⟩
  have hA : ∀ w ∈ Ico 0 t, ArgOf (a w t) ((x₀ : ℂ) - v w) := fun w hw => by
    have := ha.2 _ (hp w hw); simpa only [hx] using this
  have h1 := N27_4Fin.lower_arg (U := Ico 0 t) (A := fun w => a w t) (G := fun w => (x₀ : ℂ) - v w) isPreconnected_Ico
    (ha.1.comp (f := fun w : ℝ => (w, t)) (by fun_prop) hp) hA (fun w hw => by
      have := hi w ⟨hw.1, hw.2.trans ht.2⟩; simpa using this) hu ⟨le_rfl, ht.1⟩
  have h2 : (star ((x₀ : ℂ) - v u)).arg = π - (v u - x₀).arg := by
    rw [← arg_star_neg (w := v u - x₀) ?_ ?_, neg_sub]
    · intro h; exact (hA u hu).1 (by rw [← neg_sub, h, neg_zero])
    · have := hi u ⟨hu.1, hu.2.trans ht.2⟩; simpa using this
  simp only [h2] at h1
  simp only [h0, sub_zero, hn t ht, hx, Complex.star_def, Complex.conj_ofReal] at h1
  cases s with
  | left =>
    have hx0 : x₀ < 0 := by have : 0 < (-1 : ℝ) * x₀ := hs; linarith
    rw [Complex.arg_ofReal_of_neg hx0] at h1
    show a u t = (v u - x₀).arg + π
    linarith
  | right =>
    have hx0 : 0 < x₀ := by have : 0 < (1 : ℝ) * x₀ := hs; linarith
    rw [Complex.arg_ofReal_of_nonneg hx0.le] at h1
    show a u t = (v u - x₀).arg + -π
    linarith

end IGBlueprint.Lib.N62_8Fin
