import IGBlueprint.Lib.N28_2FinPerDef

/-!
# Node 28.2, piece P7: the cyclic order at a landing

`orient`: a map with a pair lift on a closed half-disc carries a path from the origin into the half-plane to the
positive reals and does not take values on the negative reals inside. Then it cannot carry the negative reals into the
closed lower half-plane off the nonpositive reals. In words: if the own past is on the right of the origin in the chart
and the path enters the half-plane, then the wall on the left of the origin is not on the right of the path.
`orient_side`: the same for both sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N28_2P7

open IGBlueprint IGBlueprint.Lib.N27_3Fin

/-- The closed half-disc. -/
def Kd (r : ℝ) : Set ℂ := {z | ‖z‖ ≤ r ∧ 0 ≤ z.im}

variable {G : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {r : ℝ}

theorem zero_mem_Kd (hr : 0 < r) : (0 : ℂ) ∈ Kd r := ⟨by simpa using hr.le, by simp⟩

theorem neg_mem_Kd {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ r) : (-(s : ℂ)) ∈ Kd r :=
  ⟨by rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg h0], by simp⟩

/-- The closed half-disc is the closure of its inside. -/
theorem Kd_subset_closure (hr : 0 < r) : Kd r ⊆ closure (ball 0 r ∩ {z : ℂ | 0 < z.im}) := by
  intro z hz
  have h1 : Tendsto (fun u : ℝ => ((1 - u : ℝ) : ℂ) * z + (u : ℂ) * (((r / 2 : ℝ) : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 z) := by
    have : Continuous fun u : ℝ => ((1 - u : ℝ) : ℂ) * z + (u : ℂ) * (((r / 2 : ℝ) : ℂ) * Complex.I) := by fun_prop
    have h2 := this.tendsto 0
    simp only [Complex.ofReal_zero, sub_zero, Complex.ofReal_one, one_mul, zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
  have him : (((1 - u : ℝ) : ℂ) * z + (u : ℂ) * (((r / 2 : ℝ) : ℂ) * Complex.I)).im = (1 - u) * z.im + u * (r / 2) := by
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hp : 0 < u * (r / 2) := by have := hu.1; positivity
  have hq : 0 ≤ (1 - u) * z.im := mul_nonneg (by linarith [hu.2]) hz.2
  refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), ?_⟩
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hu.1.le, Real.norm_of_nonneg (by linarith [hu.2]),
      Real.norm_of_nonneg (by linarith)]
    nlinarith [hu.1, hu.2, hz.1, mul_le_mul_of_nonneg_left hz.1 (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
  · show 0 < (((1 - u : ℝ) : ℂ) * z + (u : ℂ) * (((r / 2 : ℝ) : ℂ) * Complex.I)).im
    rw [him]; linarith

theorem lift_ne {U : Set ℂ} (hL : PairLift U G L) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) (h : z ≠ w) : G z ≠ G w := by
  intro he
  have := (hL.2 z hz w hw h).1.1
  rw [he, sub_self, zero_div] at this
  exact this rfl

/-- The total argument of a difference of values. -/
theorem lift_arg {U : Set ℂ} (hL : PairLift U G L) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) (h : z ≠ w) :
    ArgOf (L z w + (w - z).arg) (G w - G z) := by
  have h1 : w - z ≠ 0 := sub_ne_zero.2 h.symm
  have h2 := N27_2.arg_mul (hL.2 z hz w hw h).1 (N27_1Fin.argOf_arg h1)
  rwa [div_mul_cancel₀ _ h1] at h2

theorem continuousOn_arg_up : ContinuousOn Complex.arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  rintro z ⟨hz, h0⟩
  by_cases hs : z ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg hs).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    have hre : z.re < 0 := lt_of_le_of_ne hs.1 fun h => h0 (Complex.ext h hs.2)
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre hs.2).mono fun w hw => hw.1

/-- A continuous angle of numbers off the real line stays in one open half-turn. -/
theorem stay {a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hc : ContinuousOn a (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, 0 < Real.sin (a t)) (h1 : a T ∈ Ioo (-π) π) : a 0 ∈ Ioo 0 π := by
  have hT1 : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hp : 0 < a T := by
    by_contra! hn
    exact absurd (h T hT1) (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le hn h1.1.le))
  have hconn : (a '' Icc 0 T).OrdConnected := (isPreconnected_Icc.image a hc).ordConnected
  constructor
  · by_contra! hn
    have : (0 : ℝ) ∈ a '' Icc 0 T := hconn.out ⟨0, h01, rfl⟩ ⟨T, hT1, rfl⟩ ⟨hn, hp.le⟩
    obtain ⟨t, ht, he⟩ := this
    have := h t ht
    rw [he, Real.sin_zero] at this; exact lt_irrefl _ this
  · by_contra! hn
    have : π ∈ a '' Icc 0 T := hconn.out ⟨T, hT1, rfl⟩ ⟨0, h01, rfl⟩ ⟨h1.2.le, hn⟩
    obtain ⟨t, ht, he⟩ := this
    have := h t ht
    rw [he, Real.sin_pi] at this; exact lt_irrefl _ this

/-- **The cyclic order at the origin.** -/
theorem orient (hr : 0 < r) (hL : PairLift (Kd r) G L) (hG : ContinuousOn G (Kd r)) (h0 : G 0 = 0)
    (H1 : ∀ z ∈ Kd r, 0 < z.im → (G z).im = 0 → 0 < (G z).re)
    (H2 : ∀ s ∈ Ioc 0 r, (G (-(s : ℂ))).im ≤ 0 ∧ ((G (-(s : ℂ))).im = 0 → 0 < (G (-(s : ℂ))).re))
    {y : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 1)) (y0 : y 0 = 0) (hyK : MapsTo y (Icc 0 1) (Kd r))
    (hyr : ∀ t ∈ Ioc (0 : ℝ) 1, (G (y t)).im = 0 ∧ 0 < (G (y t)).re) (hyH : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 < (y t).im) :
    False := by
  have hK0 := zero_mem_Kd hr
  have hinj : ∀ z ∈ Kd r, ∀ w ∈ Kd r, G z = G w → z = w := fun z hz w hw he => by
    by_contra hn; exact lift_ne hL hz hw hn he
  have cneg : ContinuousOn (fun s : ℝ => G (-(s : ℂ))) (Icc 0 r) :=
    hG.comp (by fun_prop) fun s hs => neg_mem_Kd hs.1 hs.2
  -- points of the wall strictly below the real line
  have hA : ∀ ε > 0, ∃ s ∈ Ioo 0 ε, s ≤ r ∧ (G (-(s : ℂ))).im < 0 := by
    intro ε hε
    by_contra! hn
    set δ := min (ε / 2) r with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) hr
    have hδr : δ ≤ r := min_le_right _ _
    have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    have hre : ∀ s ∈ Ioc 0 δ, (G (-(s : ℂ))).im = 0 := fun s hs =>
      le_antisymm (H2 s ⟨hs.1, hs.2.trans hδr⟩).1 (hn s ⟨hs.1, hs.2.trans_lt hδε⟩ (hs.2.trans hδr))
    have hpos : 0 < (G (-(δ : ℂ))).re := (H2 δ ⟨hδ0, hδr⟩).2 (hre δ ⟨hδ0, le_rfl⟩)
    have hlim : Tendsto (fun t => (G (y t)).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : ContinuousWithinAt (fun t => (G (y t)).re) (Icc 0 1) 0 :=
        (Complex.continuous_re.comp_continuousOn (hG.comp hy hyK)) 0 ⟨le_rfl, zero_le_one⟩
      have h2 := h1.tendsto
      simp only [y0, h0, Complex.zero_re] at h2
      exact h2.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
    obtain ⟨t, ht, h3, h4⟩ := (hyH.and_eventually ((hlim.eventually (gt_mem_nhds hpos)).and
      (Ioc_mem_nhdsGT zero_lt_one))).exists
    obtain ⟨h5, h6⟩ := hyr t h4
    have h7 := intermediate_value_Icc hδ0.le (Complex.continuous_re.comp_continuousOn
      (cneg.mono (Icc_subset_Icc le_rfl hδr)))
    obtain ⟨s, hs, hse⟩ := h7 (show (G (y t)).re ∈ _ from ⟨by simpa [h0] using h6.le, h3.le⟩)
    have hs0 : 0 < s := by
      rcases hs.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hse
        simp only [Function.comp, Complex.ofReal_zero, neg_zero, h0, Complex.zero_re] at hse
        exact absurd hse h6.ne
    have he : G (-(s : ℂ)) = G (y t) := Complex.ext hse ((hre s ⟨hs0, hs.2⟩).trans h5.symm)
    have := hinj _ (neg_mem_Kd hs.1 (hs.2.trans hδr)) _ (hyK ⟨h4.1.le, h4.2⟩) he
    rw [← this] at ht
    simp at ht
  -- the end of the path in the half-plane
  obtain ⟨T, hTi, hT⟩ := (hyH.and_eventually (Ioc_mem_nhdsGT zero_lt_one)).exists
  have hTK : y T ∈ Kd r := hyK ⟨hT.1.le, hT.2⟩
  have hT0 : y T ≠ 0 := fun h => by rw [h] at hTi; simp at hTi
  set c := L 0 (y T) + (y T - 0).arg with hc
  have hcA : ArgOf c (G (y T)) := by
    have := lift_arg hL hK0 hTK hT0.symm; rwa [h0, sub_zero (G (y T))] at this
  have hnT : 0 < ‖G (y T)‖ := norm_pos_iff.2 hcA.1
  have hs0 : Real.sin c = 0 := by
    have := argOf_im hcA
    rw [(hyr T hT).1] at this
    exact ((mul_eq_zero.1 this.symm).resolve_left hnT.ne')
  have hc0 : 0 < Real.cos c := by
    have := argOf_re hcA
    have h1 := (hyr T hT).2
    rw [this] at h1
    exact (mul_pos_iff_of_pos_left hnT).1 h1
  have hc1 : Real.cos c = 1 := by nlinarith [Real.sin_sq_add_cos_sq c]
  have hsin : ∀ x, Real.sin (x - c) = Real.sin x := fun x => by rw [Real.sin_sub, hs0, hc1]; ring
  have hcos : ∀ x, Real.cos (x - c) = Real.cos x := fun x => by rw [Real.cos_sub, hs0, hc1]; ring
  -- the angle from the origin
  set M : ℂ → ℝ := fun z => L 0 z + (z - 0).arg - c with hM
  have hMc : ContinuousOn M (Kd r \ {0}) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
    · exact hL.1.comp (f := fun z : ℂ => ((0 : ℂ), z)) (by fun_prop) fun z hz => ⟨hK0, hz.1, fun h => hz.2 h.symm⟩
    · exact continuousOn_arg_up.comp (by fun_prop) fun z hz => ⟨by simpa using hz.1.2, by simpa using hz.2⟩
  have hMs : ∀ z ∈ Kd r, z ≠ 0 → (G z).im = ‖G z‖ * Real.sin (M z) ∧ (G z).re = ‖G z‖ * Real.cos (M z) := by
    intro z hz hz0
    have h1 := lift_arg hL hK0 hz hz0.symm
    rw [h0, sub_zero (G z)] at h1
    exact ⟨by rw [hM]; simp only []; rw [hsin]; exact argOf_im h1,
      by rw [hM]; simp only []; rw [hcos]; exact argOf_re h1⟩
  set V := Kd r ∩ {z : ℂ | 0 < z.im} with hV
  have hVc : IsPreconnected V := by
    have h1 : V = closedBall 0 r ∩ {z : ℂ | 0 < z.im} := by
      ext z
      simp only [hV, Kd, mem_inter_iff, mem_closedBall_zero_iff, mem_setOf_eq]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
    rw [h1]
    exact ((convex_closedBall _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hV0 : ∀ z ∈ V, z ≠ 0 := fun z hz h => by
    have : 0 < z.im := hz.2
    rw [h] at this; simp at this
  have hMV : ∀ z ∈ V, M z ∈ Ioo (-π) π := by
    have hcon : (M '' V).OrdConnected :=
      (hVc.image M (hMc.mono fun z hz => ⟨hz.1, hV0 z hz⟩)).ordConnected
    have hb : (0 : ℝ) ∈ M '' V := ⟨y T, ⟨hTK, hTi⟩, by simp only [hM, hc]; ring⟩
    have hno : ∀ z ∈ V, M z ≠ π ∧ M z ≠ -π := by
      intro z hz
      obtain ⟨h1, h2⟩ := hMs z hz.1 (hV0 z hz)
      have hn : 0 ≤ ‖G z‖ := norm_nonneg _
      constructor
      · intro he
        rw [he, Real.sin_pi, mul_zero] at h1
        rw [he, Real.cos_pi] at h2
        have := H1 z hz.1 hz.2 h1; linarith
      · intro he
        rw [he, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero] at h1
        rw [he, Real.cos_neg, Real.cos_pi] at h2
        have := H1 z hz.1 hz.2 h1; linarith
    intro z hz
    constructor
    · by_contra! hn
      obtain ⟨w, hw, he⟩ := hcon.out ⟨z, hz, rfl⟩ hb ⟨hn, by linarith [Real.pi_pos]⟩
      exact (hno w hw).2 he
    · by_contra! hn
      obtain ⟨w, hw, he⟩ := hcon.out hb ⟨z, hz, rfl⟩ ⟨Real.pi_pos.le, hn⟩
      exact (hno w hw).1 he
  -- near the wall the angle is at most `π`
  have hMw : ∀ s ∈ Ioc 0 r, M (-(s : ℂ)) ≤ π := by
    intro s hs
    have hsK := neg_mem_Kd hs.1.le hs.2
    have hs0 : (-(s : ℂ)) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hs.1.ne')
    have hBV : ball 0 r ∩ {z : ℂ | 0 < z.im} ⊆ V := fun z hz =>
      ⟨⟨(mem_ball_zero_iff.1 hz.1).le, le_of_lt hz.2⟩, hz.2⟩
    have hcl : (-(s : ℂ)) ∈ closure V := closure_mono hBV (Kd_subset_closure hr hsK)
    have h2 : ContinuousWithinAt M V (-(s : ℂ)) :=
      (hMc _ ⟨hsK, hs0⟩).mono fun z hz => ⟨hz.1, hV0 z hz⟩
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact le_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun z hz => (hMV z hz).2.le)
  -- the angles from a point of the wall
  have hlim : ∀ᶠ s : ℝ in 𝓝[Icc 0 r] (0 : ℝ), L (-(s : ℂ)) (y T) + (y T - -(s : ℂ)).arg - c ∈ Ioo (-π) π := by
    have h1 : ContinuousWithinAt (fun s : ℝ => L (-(s : ℂ)) (y T) + (y T - -(s : ℂ)).arg - c) (Icc 0 r) 0 := by
      refine ContinuousWithinAt.sub (ContinuousWithinAt.add ?_ ?_) continuousWithinAt_const
      · have : ContinuousOn (fun s : ℝ => L (-(s : ℂ)) (y T)) (Icc 0 r) :=
          hL.1.comp (f := fun s : ℝ => (-(s : ℂ), y T)) (by fun_prop) fun s hs =>
            ⟨neg_mem_Kd hs.1 hs.2, hTK, fun h => by
              have h : -(s : ℂ) = y T := h
              rw [← h] at hTi; simp at hTi⟩
        exact this 0 ⟨le_rfl, hr.le⟩
      · have h3 : ContinuousAt Complex.arg (y T - -((0 : ℝ) : ℂ)) :=
          Complex.continuousAt_arg (Or.inr (by simpa using hTi.ne'))
        have h4 : Continuous fun s : ℝ => y T - -(s : ℂ) := by fun_prop
        exact (ContinuousAt.comp (f := fun s : ℝ => y T - -(s : ℂ)) h3 h4.continuousAt).continuousWithinAt
    have h2 := h1.tendsto
    refine h2 (Ioo_mem_nhds ?_ ?_) <;> simp only [Complex.ofReal_zero, neg_zero, hc, sub_self] <;>
      linarith [Real.pi_pos]
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hlim
  obtain ⟨s, hs, hsr, hsi⟩ := hA ε hε
  have hsK := neg_mem_Kd hs.1.le hsr
  have hne : ∀ t ∈ Icc 0 T, -(s : ℂ) ≠ y t := by
    intro t ht he
    rw [he] at hsi
    rcases ht.1.lt_or_eq with h | h
    · rw [(hyr t ⟨h, ht.2.trans hT.2⟩).1] at hsi; exact lt_irrefl _ hsi
    · rw [← h, y0, h0] at hsi; simp at hsi
  have hsubT : Icc 0 T ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hT.2
  have hfin : L (-(s : ℂ)) (y 0) + (y 0 - -(s : ℂ)).arg - c ∈ Ioo 0 π := by
    refine stay (a := fun t => L (-(s : ℂ)) (y t) + (y t - -(s : ℂ)).arg - c) hT.1.le ?_ (fun t ht => ?_) ?_
    · refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
      · exact hL.1.comp (f := fun t : ℝ => (-(s : ℂ), y t)) (continuousOn_const.prodMk (hy.mono hsubT))
          fun t ht => ⟨hsK, hyK (hsubT ht), hne t ht⟩
      · refine continuousOn_arg_up.comp ((hy.mono hsubT).sub continuousOn_const) fun t ht => ⟨?_, ?_⟩
        · simpa using (hyK (hsubT ht)).2
        · exact sub_ne_zero.2 (hne t ht).symm
    · show 0 < Real.sin (_ - c)
      rw [hsin]
      have h1 := lift_arg hL hsK (hyK (hsubT ht)) (hne t ht)
      have h2 := argOf_im h1
      have h3 : (G (y t)).im = 0 := by
        rcases ht.1.lt_or_eq with h | h
        · exact (hyr t ⟨h, ht.2.trans hT.2⟩).1
        · rw [← h, y0, h0]; rfl
      rw [Complex.sub_im, h3] at h2
      exact (mul_pos_iff_of_pos_left (norm_pos_iff.2 h1.1)).1 (by rw [← h2]; linarith)
    · refine hsub ⟨?_, hs.1.le, hsr⟩
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2
  have hs0 : (-(s : ℂ)) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hs.1.ne')
  have e1 : (0 - -(s : ℂ)).arg = 0 := by
    rw [zero_sub, neg_neg]; exact Complex.arg_ofReal_of_nonneg hs.1.le
  have e2 : (-(s : ℂ) - 0).arg = π := by
    rw [sub_zero, ← Complex.ofReal_neg]; exact Complex.arg_ofReal_of_neg (by linarith [hs.1])
  rw [y0, e1, (hL.2 _ hsK _ hK0 hs0).2] at hfin
  have h9 := hMw s ⟨hs.1, hsr⟩
  simp only [hM] at h9
  rw [e2] at h9
  linarith [hfin.1]

/-! ### Both sides -/

theorem mirror_mem {z : ℂ} (hz : z ∈ Kd r) : -star z ∈ Kd r :=
  ⟨by rw [norm_neg, norm_star]; exact hz.1, by simpa using hz.2⟩

theorem mirror_ne {z w : ℂ} (h : z ≠ w) : -star z ≠ -star w := fun he => h (star_injective (neg_injective he))

/-- The pair lift of a map reflected in the imaginary axis on both sides. -/
theorem pairLift_mirror (h : PairLift (Kd r) G L) :
    PairLift (Kd r) (fun z => star (G (-star z))) fun z w => -L (-star z) (-star w) + π := by
  refine ⟨((h.1.comp (f := fun p : ℂ × ℂ => (-star p.1, -star p.2)) (by fun_prop) fun p hp =>
    ⟨mirror_mem hp.1, mirror_mem hp.2.1, mirror_ne hp.2.2⟩).neg).add continuousOn_const,
    fun z hz w hw hzw => ⟨?_, ?_⟩⟩
  · have h1 := argOf_neg (argOf_star (h.2 _ (mirror_mem hz) _ (mirror_mem hw) (mirror_ne hzw)).1)
    have e : -star ((G (-star w) - G (-star z)) / (-star w - -star z)) =
        (star (G (-star w)) - star (G (-star z))) / (w - z) := by
      rw [star_div₀, star_sub, star_sub, star_neg, star_neg, star_star, star_star,
        show -w - -z = -(w - z) by ring, div_neg, neg_neg]
    rwa [e] at h1
  · show -L (-star z) (-star w) + π = -L (-star w) (-star z) + π
    rw [(h.2 _ (mirror_mem hz) _ (mirror_mem hw) (mirror_ne hzw)).2]

/-- **The cyclic order at the origin, for the wall on the side `E`.** -/
theorem orient_side (E : Side) (hr : 0 < r) (hL : PairLift (Kd r) G L) (hG : ContinuousOn G (Kd r)) (h0 : G 0 = 0)
    (H1 : ∀ z ∈ Kd r, 0 < z.im → (G z).im = 0 → 0 < (G z).re)
    (H2 : ∀ s ∈ Ioc 0 r, 0 ≤ E.sign * (G ((E.sign * s : ℝ) : ℂ)).im ∧
      ((G ((E.sign * s : ℝ) : ℂ)).im = 0 → 0 < (G ((E.sign * s : ℝ) : ℂ)).re))
    {y : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 1)) (y0 : y 0 = 0) (hyK : MapsTo y (Icc 0 1) (Kd r))
    (hyr : ∀ t ∈ Ioc (0 : ℝ) 1, (G (y t)).im = 0 ∧ 0 < (G (y t)).re) (hyH : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 < (y t).im) :
    False := by
  cases E with
  | left =>
    refine orient hr hL hG h0 H1 (fun s hs => ?_) hy y0 hyK hyr hyH
    have h := H2 s hs
    rw [show ((Side.left.sign * s : ℝ) : ℂ) = -(s : ℂ) by simp [Side.sign], show Side.left.sign = -1 from rfl] at h
    exact ⟨by linarith [h.1], h.2⟩
  | right =>
    refine orient (G := fun z => star (G (-star z))) (y := fun t => -star (y t)) hr (pairLift_mirror hL)
      (continuous_star.comp_continuousOn (hG.comp (by fun_prop) fun z hz => mirror_mem hz)) (by simp [h0])
      (fun z hz hzi hi => ?_) (fun s hs => ?_) (hy.star.neg) (by simp [y0]) (fun t ht => mirror_mem (hyK ht))
      (fun t ht => ?_) (hyH.mono fun t ht => by simpa using ht)
    · have := H1 _ (mirror_mem hz) (by simpa using hzi) (by simpa using hi)
      simpa using this
    · have h := H2 s hs
      rw [show ((Side.right.sign * s : ℝ) : ℂ) = (s : ℂ) by simp [Side.sign], show Side.right.sign = 1 from rfl] at h
      have e : -star (-(s : ℂ)) = (s : ℂ) := by simp
      simp only [e]
      exact ⟨by simpa using h.1, fun hi => by simpa using h.2 (by simpa using hi)⟩
    · have h := hyr t ht
      have e : -star (-star (y t)) = y t := by simp
      simp only [e]
      exact ⟨by simpa using h.1, by simpa using h.2⟩

end IGBlueprint.Lib.N28_2P7
