import IGBlueprint.Lib.N72_7FinFnrPer
import IGBlueprint.Lib.N23_1CoverDomain
import IGBlueprint.Lib.RadGen

/-!
# Node 72.7, `GlueStep`: the picture is small, uniformly up to the visit of the foot

`cover_range`: a short step reaches all points away from the driver. `small_at`: if `S` is the first time at which the lifted tip is the real point `q < W 0`, then for the times `t < S`
close to `S`, at which the left side of the tip is the free line, the map of the cover brings a fixed neighbourhood of the driver near `q`. Right of the tip: `run_order`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib RadSew IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open QuantumZipper (H Hbar)

theorem tsub_lt_iff_right' {S a s : ℝ≥0} (h : S - a < s) : S < s + a := by
  rcases le_total a S with h1 | h1
  · exact (tsub_lt_iff_right h1).1 h
  · exact h1.trans_lt (lt_add_of_pos_left _ (bot_le.trans_lt h))

variable {W : Angle} (g : AllGen W)
include g

theorem cs_cont (u v : ℝ≥0) : ContinuousOn (coverStep W u v) {z | 0 ≤ z.im} :=
  (radialCoverInv_spec (continuous_shiftW g.cont u) (g.gen u (v - u))).1

theorem cs_open (u v : ℝ≥0) : IsOpen (coverStep W u v '' H) := by
  have g' := N28_1Fin.allGen_shift g u
  unfold coverStep
  rw [(radialCoverInv_bijOn g'.cont (g'.gen0 (v - u))).image_eq]
  exact (RadGen.isOpen_radialDomain (RadSew.contW g'.cont _)).preimage (by fun_prop)

omit g in
/-- The half-plane without small discs about the copies of a real point. -/
theorem holes_conn (w ε : ℝ) : IsPreconnected {x : ℂ | 0 < x.im ∧ ∀ n : ℤ, 4 * ε < ‖x - w - 2 * π * n‖} := by
  set X := {x : ℂ | 0 < x.im ∧ ∀ n : ℤ, 4 * ε < ‖x - w - 2 * π * n‖} with hX
  have hi : ∀ (x : ℂ) (n : ℤ), (x - w - 2 * π * n).im = x.im := fun x n => by
    rw [show (2 * π * n : ℂ) = ((2 * π * n : ℝ) : ℂ) by push_cast; ring]; simp
  have hr : ∀ (x : ℂ) (n : ℤ), (x - w - 2 * π * n).re = x.re - w - 2 * π * n := fun x n => by
    rw [show (2 * π * n : ℂ) = ((2 * π * n : ℝ) : ℂ) by push_cast; ring]; simp
  set h0 : ℝ := max (4 * ε) 0 with hh0
  have hhigh : {x : ℂ | h0 < x.im} ⊆ X := fun x hx => ⟨(le_max_right _ _).trans_lt hx, fun n => by
    have h1 := (le_abs_self _).trans (Complex.abs_im_le_norm (x - w - 2 * π * n)); rw [hi] at h1
    exact ((le_max_left _ _).trans_lt hx).trans_le h1⟩
  refine isPreconnected_of_forall (((h0 + 1 : ℝ) : ℂ) * Complex.I) fun y hy => ?_
  set L : Set ℂ := (fun r : ℝ => y + r * Complex.I) '' Ici 0 with hL
  have hLX : L ⊆ X := by
    rintro _ ⟨r, hr0, rfl⟩
    have hr0' : (0 : ℝ) ≤ r := hr0
    have e : (y + r * Complex.I).im = y.im + r := by simp
    have e' : (y + r * Complex.I).re = y.re := by simp
    refine ⟨by rw [e]; linarith [hy.1], fun n => (hy.2 n).trans_le ?_⟩
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [Complex.normSq_apply, Complex.normSq_apply, hi, hr, hi, hr, e, e']
    nlinarith [hy.1]
  refine ⟨L ∪ {x : ℂ | h0 < x.im}, union_subset hLX hhigh, Or.inr (by show h0 < (((h0 + 1 : ℝ) : ℂ) * Complex.I).im; simp), Or.inl ⟨0, self_mem_Ici, by simp⟩, ?_⟩
  refine IsPreconnected.union (y + ((h0 + 1 : ℝ) : ℂ) * Complex.I) ⟨h0 + 1, by show (0 : ℝ) ≤ h0 + 1; positivity, rfl⟩ ?_ ?_ (convex_halfSpace_im_gt h0).isPreconnected
  · show h0 < (y + ((h0 + 1 : ℝ) : ℂ) * Complex.I).im
    have : (y + ((h0 + 1 : ℝ) : ℂ) * Complex.I).im = y.im + (h0 + 1) := by simp
    rw [this]; linarith [hy.1]
  · exact isPreconnected_Ici.image _ (by fun_prop)

/-- **A short step reaches all points away from the driver.** -/
theorem cover_range {u t : ℝ≥0} (hut : u ≤ t) {ε : ℝ} (hε : 0 < ε) (h1 : ∀ v ∈ Icc u t, ∀ z : ℂ, 0 ≤ z.im → ‖coverStep W u v z - z‖ ≤ ε)
    (h2 : ∀ v ∈ Icc u t, |W v - W t| ≤ ε) {x : ℂ} (hx : 0 ≤ x.im) (hx' : ∀ n : ℤ, 4 * ε < ‖x - W t - 2 * π * n‖) : ∃ z : ℂ, 0 ≤ z.im ∧ coverStep W u t z = x := by
  set f := coverStep W u t with hf
  have hn : ∀ z : ℂ, 0 ≤ z.im → ‖f z - z‖ ≤ ε := h1 t ⟨hut, le_rfl⟩
  have hHc : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hR : IsClosed (f '' {z | 0 ≤ z.im}) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have hK : IsCompact (closedBall y (1 + ε) ∩ {z : ℂ | 0 ≤ z.im}) := (isCompact_closedBall _ _).inter_right hHc
    have hKc := (hK.image_of_continuousOn ((cs_cont g u t).mono inter_subset_right)).isClosed
    refine image_mono inter_subset_right (hKc.closure_subset_iff.2 subset_rfl ?_)
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨a, ha, z, hz, e⟩ := mem_closure_iff_nhds.1 hy _ (inter_mem hN (closedBall_mem_nhds y one_pos))
    refine ⟨a, ha.1, z, ⟨?_, hz⟩, e⟩
    have h3 := ha.2
    rw [mem_closedBall, dist_eq_norm] at h3 ⊢
    have h4 := hn z hz
    rw [e] at h4
    calc ‖z - y‖ = ‖(a - y) - (a - z)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h3 h4)
  set X := {x : ℂ | 0 < x.im ∧ ∀ n : ℤ, 4 * ε < ‖x - W t - 2 * π * n‖} with hX
  have hXR : X ⊆ f '' {z | 0 ≤ z.im} := by
    have h3 : X ⊆ f '' H ∪ (f '' {z | 0 ≤ z.im})ᶜ := fun y hy => by
      by_cases h : y ∈ f '' {z | 0 ≤ z.im}
      swap
      · exact Or.inr h
      obtain ⟨z, hz, e⟩ := h
      have hz' : (0 : ℝ) ≤ z.im := hz
      rcases hz'.eq_or_lt with h4 | h4
      swap
      · exact Or.inl ⟨z, h4, e⟩
      exfalso
      have ez : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h4])
      have h5 : ∀ n : ℤ, 3 * ε < |z.re - W t - 2 * π * n| := fun n => by
        have h6 := hy.2 n
        have h7 := hn z hz
        have h8 : ‖y - W t - 2 * π * n‖ ≤ ‖f z - z‖ + ‖z - W t - 2 * π * n‖ := by
          rw [← e]; refine (le_of_eq ?_).trans (norm_add_le _ _); congr 1; ring
        have h9 : ‖z - W t - 2 * π * n‖ = |z.re - W t - 2 * π * n| := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real]; congr 1; rw [ez]; push_cast; simp
        rw [← h9]; linarith
      have h6 := step_real g hut h1 h2 h5
      rw [← ez] at h6
      have h7 := hy.1
      rw [← e] at h7
      exact h7.ne' h6
    have h4 : (X ∩ f '' H).Nonempty := by
      set z : ℂ := ((6 * ε : ℝ) : ℂ) * Complex.I with hz
      have ez : z.im = 6 * ε := by simp [hz]
      have hz0 : (0 : ℝ) < z.im := by rw [ez]; positivity
      have h5 := hn z hz0.le
      have h6 : 5 * ε ≤ (f z).im := by
        have := (abs_le.1 ((Complex.abs_im_le_norm _).trans h5)).1
        rw [Complex.sub_im, ez] at this; linarith
      refine ⟨f z, ⟨by linarith, fun n => ?_⟩, z, hz0, rfl⟩
      have h7 := (le_abs_self _).trans (Complex.abs_im_le_norm (f z - W t - 2 * π * n))
      rw [show (2 * π * n : ℂ) = ((2 * π * n : ℝ) : ℂ) by push_cast; ring] at h7 ⊢
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h7
      linarith
    have h5 : Disjoint (f '' H) (f '' {z | 0 ≤ z.im})ᶜ := disjoint_compl_right.mono_left (image_mono fun z (hz : 0 < z.im) => hz.le)
    exact ((holes_conn (W t) ε).subset_left_of_subset_union (cs_open g u t) hR.isOpen_compl h5 h3 h4).trans (image_mono fun z (hz : 0 < z.im) => hz.le)
  rcases hx.eq_or_lt with h0 | h0
  swap
  · obtain ⟨z, hz, e⟩ := hXR ⟨h0, hx'⟩; exact ⟨z, hz, e⟩
  have ex : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
  have hcl : x ∈ closure X := by
    have hl : Tendsto (fun r : ℝ => x + r * Complex.I) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun r : ℝ => x + r * Complex.I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    refine ⟨by simp only [Complex.add_im, ← h0]; simpa using hr', fun n => (hx' n).trans_le ?_⟩
    have e2 : x - W t - 2 * π * n = ((x.re - W t - 2 * π * n : ℝ) : ℂ) := by
      push_cast; rw [← ex]
    have e1 : (x + r * Complex.I - W t - 2 * π * n).re = x.re - W t - 2 * π * n := by
      rw [show x + r * Complex.I - W t - 2 * π * n = (x - W t - 2 * π * n) + r * Complex.I by ring, e2]; simp
    rw [e2, Complex.norm_real, Real.norm_eq_abs, ← e1]
    exact Complex.abs_re_le_norm _
  obtain ⟨z, hz, e⟩ := hR.closure_subset_iff.2 hXR hcl
  exact ⟨z, hz, e⟩

theorem inv_zero' {z : ℂ} (hz : 0 ≤ z.im) : radialCoverInv W 0 z = z := by
  have := cs_self g 0 hz
  unfold coverStep at this
  rwa [N23_1Fin.shiftW_zero, tsub_self] at this

/-- At an earlier time the point `q` is neither the driver, nor its copy, nor between them. -/
theorem foot_left {s S : ℝ≥0} (hsS : s < S) {q : ℝ} (hS : radialCoverTip W S = q) (hq : q < W 0) (h1 : ∀ t < S, radialCoverTip W t ≠ q)
    (h2 : ∀ t < S, radialCoverTip W t ≠ ((q - 2 * π : ℝ) : ℂ)) :
    ¬((coverStep W s S (W S)).im = 0 ∧ W s ≤ (coverStep W s S (W S)).re ∧ (coverStep W s S (W S)).re ≤ W s + 2 * π) := by
  rintro ⟨h3, h4, h5⟩
  set y := (coverStep W s S (W S)).re with hy
  have ey : coverStep W s S (W S) = (y : ℂ) := Complex.ext (by simp [hy]) (by simp [h3])
  have hE : ∀ u ≤ s, radialCoverInv W u (coverStep W u s y) = q := fun u hu => by
    rw [← ey, ← coverStep_comp g hu hsS.le (by simp), ← coverInv_step g (hu.trans hsS.le) (by simp)]; exact hS
  have n1 : ∀ u ≤ s, coverStep W u s y ≠ W u := fun u hu h => h1 u (hu.trans_lt hsS) (by have := hE u hu; rw [h] at this; exact this)
  have n2 : ∀ u ≤ s, coverStep W u s y ≠ W u + 2 * π := fun u hu h => h2 u (hu.trans_lt hsS) (by
    have := hE u hu
    have h6 := (radialCoverInv_spec g.cont (g.gen0 u)).2.2.2.2.2.2 (W u) 1
    simp only [Int.cast_one, mul_one] at h6
    rw [h, h6] at this
    show radialCoverInv W u (W u) = _
    push_cast; rw [← this]; ring)
  have m1 : W s ≠ y := fun h => n1 s le_rfl (by rw [cs_self g s (by simp), h])
  have m2 : y ≠ W s + 2 * π := fun h => n2 s le_rfl (by rw [cs_self g s (by simp), h]; push_cast; ring)
  obtain ⟨a, ha, a1, a2⟩ := run_back g (s := 0) (t := s) bot_le (θ := y) ⟨lt_of_le_of_ne h4 m1, lt_of_le_of_ne h5 m2⟩
  have a0 : a = 0 := a1.resolve_right fun h => h.elim (n1 a ha.2) (n2 a ha.2)
  have h6 := (a2 0 (by rw [a0]; exact ⟨le_rfl, bot_le⟩)).2.1
  have h7 := hE 0 bot_le
  have h8 := inv_zero' g (z := coverStep W 0 s y) (coverStep_im g (by simp))
  rw [h8] at h7
  rw [h7] at h6
  simp at h6; linarith

/-- **The picture is small, uniformly up to the visit of the foot.** -/
theorem small_at {S : ℝ≥0} {q : ℝ} (hS : radialCoverTip W S = q) (hq : q < W 0) (h1 : ∀ t < S, radialCoverTip W t ≠ q)
    (h2 : ∀ t < S, radialCoverTip W t ≠ ((q - 2 * π : ℝ) : ℂ)) {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ t₀ < S, ∀ t ∈ Ioo t₀ S, (∃ ν : ℝ → ℝ, MonotoneOn ν (Icc (W t - c) (W t)) ∧ ∀ θ ∈ Icc (W t - c) (W t), radialCoverInv W t θ = ν θ) →
      ∀ z : ℂ, 0 ≤ z.im → ‖z - W t‖ ≤ δ → ‖radialCoverInv W t z - q‖ ≤ η := by
  have hp := Real.pi_gt_three
  set η' := min η 1 with hη'
  have hη0 : 0 < η' := lt_min hη one_pos
  have hη1 : η' ≤ 1 := min_le_right _ _
  have hS0 : 0 < S := pos_iff_ne_zero.2 fun h => by
    rw [h, radialCoverTip_zero g.cont (g.gen0 0)] at hS
    exact hq.ne' (by exact_mod_cast hS)
  -- the time `s`
  have hct := (continuous_coverTip g).continuousAt (x := S)
  obtain ⟨δ₁, hδ₁, k1⟩ := Metric.continuousAt_iff.1 hct η' hη0
  obtain ⟨s, hs1, hsS⟩ : ∃ s, S - ⟨δ₁, hδ₁.le⟩ < s ∧ s < S := exists_between (tsub_lt_self hS0 (by exact_mod_cast hδ₁))
  have hs2 : (S : ℝ) - s < δ₁ := by
    have : (S : ℝ) < (s : ℝ) + δ₁ := NNReal.coe_lt_coe.2 (tsub_lt_iff_right' hs1)
    linarith
  have k1' : ∀ v ∈ Icc s S, ‖radialCoverTip W v - q‖ ≤ η' := fun v hv => by
    have := k1 (x := v) (by
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hv.2))]
      have := NNReal.coe_le_coe.2 hv.1; linarith)
    rw [hS, dist_eq_norm] at this; exact this.le
  set Z := coverStep W s S (W S) with hZ
  have hZn := foot_left g hsS hS hq h1 h2
  obtain ⟨κ, hκ, k2⟩ : ∃ κ > 0, ∀ z : ℂ, ‖z - Z‖ < κ → ¬(z.im = 0 ∧ W s ≤ z.re ∧ z.re ≤ W s + 2 * π) := by
    have hcl : IsClosed {z : ℂ | z.im = 0 ∧ W s ≤ z.re ∧ z.re ≤ W s + 2 * π} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter ((isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_re continuous_const))
    obtain ⟨κ, hκ, k⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl Z hZn
    exact ⟨κ, hκ, fun z hz => k (by rw [mem_ball, dist_eq_norm]; exact hz)⟩
  -- continuity at the time `S`
  have hWS : (W S : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
  obtain ⟨ρ₁, hρ₁, k3⟩ := Metric.continuousWithinAt_iff.1 ((cs_cont g s S) _ hWS) κ hκ
  obtain ⟨ρ₂, hρ₂, k4⟩ := Metric.continuousWithinAt_iff.1 ((radialCoverInv_spec g.cont (g.gen0 S)).1 _ hWS) η' hη0
  set ρ := min (min ρ₁ ρ₂) 1 with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) one_pos
  have r1 : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : ρ ≤ 1 := min_le_right _ _
  set δ := min (ρ / 2) c with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) hc
  have d1 : δ ≤ ρ / 2 := min_le_left _ _
  have d2 : δ ≤ c := min_le_right _ _
  set ε := δ / 100 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ₂, hδ₂, k5⟩ := coverStep_near g S hε0
  obtain ⟨δ₃, hδ₃, k6⟩ := Metric.continuousAt_iff.1 (g.cont.continuousAt (x := S)) ε hε0
  set δ₄ := min δ₂ δ₃ with hδ₄
  have hδ₄0 : 0 < δ₄ := lt_min hδ₂ hδ₃
  refine ⟨δ, hδ0, max s (S - ⟨δ₄, hδ₄0.le⟩), max_lt hsS (tsub_lt_self hS0 (by exact_mod_cast hδ₄0)), fun t ht ⟨ν, ν1, ν2⟩ => ?_⟩
  have hst : s ≤ t := (le_max_left _ _).trans ht.1.le
  have htS : t ≤ S := ht.2.le
  have ht2 : (S : ℝ) - t < δ₄ := by
    have : (S : ℝ) < (t : ℝ) + δ₄ := NNReal.coe_lt_coe.2 (tsub_lt_iff_right' ((le_max_right _ _).trans_lt ht.1))
    linarith
  have w1 : ∀ v ∈ Icc t S, ∀ z : ℂ, 0 ≤ z.im → ‖coverStep W t v z - z‖ ≤ ε := fun v hv z hz =>
    k5 t v hv.1 hv.2 (by have := NNReal.coe_le_coe.2 hv.2; linarith [min_le_left δ₂ δ₃]) z hz
  have w2 : ∀ v ∈ Icc t S, |W v - W S| ≤ ε := fun v hv => by
    have := k6 (x := v) (by
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hv.2))]
      have := NNReal.coe_le_coe.2 hv.1; linarith [min_le_right δ₂ δ₃])
    exact this.le
  have hWt := w2 t ⟨le_rfl, htS⟩
  have hWt' := abs_le.1 hWt
  -- away from the driver
  have far : ∀ z : ℂ, 0 ≤ z.im → 8 * ε ≤ ‖z - W t‖ → ‖z - W t‖ ≤ δ → ‖radialCoverInv W t z - q‖ ≤ η' := fun z hz b1 b2 => by
    have e0 : ‖z - W S‖ ≤ ‖z - W t‖ + ε ∧ ‖z - W t‖ ≤ ‖z - W S‖ + ε := by
      have e1 : ‖((W t - W S : ℝ) : ℂ)‖ ≤ ε := by rw [Complex.norm_real]; exact hWt
      have e2 := norm_add_le (z - W t) ((W t - W S : ℝ) : ℂ)
      have e3 := norm_sub_le (z - W S) ((W t - W S : ℝ) : ℂ)
      rw [show z - W t + ((W t - W S : ℝ) : ℂ) = z - W S by push_cast; ring] at e2
      rw [show z - W S - ((W t - W S : ℝ) : ℂ) = z - W t by push_cast; ring] at e3
      constructor <;> linarith
    obtain ⟨ζ, hζ, e⟩ := cover_range g htS hε0 w1 w2 (x := z) hz fun n => by
      rcases eq_or_ne n 0 with h | h
      · rw [h]; simp only [Int.cast_zero, mul_zero, sub_zero]; linarith [e0.2]
      · have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
        have h4 : ‖(2 * π * n : ℂ)‖ = 2 * π * |(n : ℝ)| := by
          rw [show (2 * π * n : ℂ) = ((2 * π * n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        have h5 := norm_sub_norm_le (2 * π * n : ℂ) (z - W S)
        rw [h4, norm_sub_rev (2 * π * n : ℂ)] at h5
        have h6 : 2 * π * 1 ≤ 2 * π * |(n : ℝ)| := by gcongr
        linarith [e0.1]
    have h3 := w1 S ⟨htS, le_rfl⟩ ζ hζ
    rw [e] at h3
    have h4 : ‖ζ - W S‖ < ρ := by
      have := norm_sub_le (z - W S) (z - ζ)
      rw [show z - W S - (z - ζ) = ζ - W S by ring] at this
      linarith [e0.1]
    have h5 := k4 (show ζ ∈ {z : ℂ | 0 ≤ z.im} from hζ) (by rw [dist_eq_norm]; exact h4.trans_le r2)
    rw [← e, ← coverInv_step g htS hζ]
    rw [show radialCoverInv W S (W S) = q from hS, dist_eq_norm] at h5
    exact h5.le
  -- the right side
  set x₁ : ℝ := W S + 10 * ε with hx₁
  have hx₁' : (0 : ℝ) ≤ (x₁ : ℂ).im := by simp
  have im1 := step_real g htS w1 w2 (θ := x₁) fun n => by
    rw [hx₁, show W S + 10 * ε - W S = 10 * ε by ring]
    exact far_lat (by linarith) (by linarith) (by positivity) n
  set p := (coverStep W t S x₁).re with hpdef
  have ep : coverStep W t S x₁ = (p : ℂ) := Complex.ext (by simp [hpdef]) (by simp [im1])
  have hp1 : |p - x₁| ≤ ε := by
    have := w1 S ⟨htS, le_rfl⟩ x₁ hx₁'
    rwa [ep, ← Complex.ofReal_sub, Complex.norm_real] at this
  have hp2 := abs_le.1 hp1
  have hx₁d : ‖(x₁ : ℂ) - W S‖ < ρ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hx₁, show W S + 10 * ε - W S = 10 * ε by ring, abs_of_pos (by positivity)]; linarith
  have hpE : ‖radialCoverInv W t p - q‖ < η' := by
    have h5 := k4 (show (x₁ : ℂ) ∈ {z : ℂ | 0 ≤ z.im} from hx₁') (by rw [dist_eq_norm]; exact hx₁d.trans_le r2)
    rw [← ep, ← coverInv_step g htS hx₁']
    rwa [show radialCoverInv W S (W S) = q from hS, dist_eq_norm] at h5
  have hpZ : ¬((coverStep W s t p).im = 0 ∧ W s ≤ (coverStep W s t p).re ∧ (coverStep W s t p).re ≤ W s + 2 * π) := by
    refine k2 _ ?_
    rw [← ep, ← coverStep_comp g hst htS hx₁']
    have := k3 (show (x₁ : ℂ) ∈ {z : ℂ | 0 ≤ z.im} from hx₁') (by rw [dist_eq_norm]; exact hx₁d.trans_le r1)
    rwa [dist_eq_norm] at this
  have right : ∀ θ : ℝ, W t < θ → θ < p → ‖radialCoverInv W t θ - q‖ ≤ η' := fun θ b1 b2 => by
    have hno : ∀ u ∈ Icc s t, coverStep W u t p ≠ W u + 2 * π := fun u hu h => by
      have h3 : radialCoverInv W t p = radialCoverTip W u + 2 * π := by
        have h6 := (radialCoverInv_spec g.cont (g.gen0 u)).2.2.2.2.2.2 (W u) 1
        simp only [Int.cast_one, mul_one] at h6
        rw [coverInv_step g hu.2 (by simp), h, h6]; rfl
      have h4 := k1' u ⟨hu.1, hu.2.trans htS⟩
      rw [h3] at hpE
      have h5 := norm_sub_le (radialCoverTip W u + 2 * π - q) (radialCoverTip W u - q)
      rw [show radialCoverTip W u + 2 * π - q - (radialCoverTip W u - q) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h5
      linarith
    obtain ⟨v, hv, e⟩ := run_order g hst b1 b2 (by linarith) hno hpZ
    rw [coverInv_step g hv.2 (by simp), e]; exact k1' v ⟨hv.1, hv.2.trans htS⟩
  -- the line
  have tipt : ‖radialCoverInv W t (W t) - q‖ ≤ η' := k1' t ⟨hst, htS⟩
  have left : ∀ θ : ℝ, W t - δ ≤ θ → θ ≤ W t → ‖radialCoverInv W t θ - q‖ ≤ η' := fun θ b1 b2 => by
    have m0 : W t - δ ∈ Icc (W t - c) (W t) := ⟨by linarith, by linarith⟩
    have m1 : θ ∈ Icc (W t - c) (W t) := ⟨by linarith, b2⟩
    have m2 : W t ∈ Icc (W t - c) (W t) := ⟨by linarith, le_rfl⟩
    have h3 := far ((W t - δ : ℝ) : ℂ) (by simp) (by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, show W t - δ - W t = -δ by ring, abs_neg, abs_of_pos hδ0]; linarith)
      (by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, show W t - δ - W t = -δ by ring, abs_neg, abs_of_pos hδ0])
    have h4 := tipt
    rw [ν2 _ m0, ← Complex.ofReal_sub, Complex.norm_real] at h3
    rw [ν2 _ m2, ← Complex.ofReal_sub, Complex.norm_real] at h4
    rw [ν2 _ m1, ← Complex.ofReal_sub, Complex.norm_real]
    have h5 := ν1 m0 m1 b1
    have h6 := ν1 m1 m2 b2
    have h7 := abs_le.1 h3
    have h8 := abs_le.1 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have line : ∀ θ : ℝ, |θ - W t| ≤ δ → ‖radialCoverInv W t θ - q‖ ≤ η' := fun θ hθ => by
    have b := abs_le.1 hθ
    rcases le_or_gt θ (W t) with h | h
    · exact left θ (by linarith) h
    rcases lt_or_ge θ p with h3 | h3
    · exact right θ h h3
    · have e : ‖(θ : ℂ) - W t‖ = θ - W t := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact far θ (by simp) (by rw [e]; linarith) (by rw [e]; linarith)
  -- the inside
  intro z hz hzd
  refine le_trans ?_ (min_le_left η 1)
  set P : Set ℂ := H ∩ ball (W t : ℂ) δ with hP
  have hPc : closure P ⊆ {z | 0 ≤ z.im} ∩ closedBall (W t : ℂ) δ := by
    refine closure_minimal (fun x hx => ⟨show (0 : ℝ) ≤ x.im from le_of_lt (show (0 : ℝ) < x.im from hx.1), ball_subset_closedBall hx.2⟩) ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall)
  have hPo : IsOpen P := QuantumZipper.isOpen_H.inter isOpen_ball
  have sp := radialCoverInv_spec g.cont (g.gen0 t)
  by_cases hin : z ∈ closure P
  · have hd : DiffContOnCl ℂ (fun z => radialCoverInv W t z - q) P :=
      ⟨(sp.2.1.mono inter_subset_left).sub_const _, (sp.1.mono fun x hx => (hPc hx).1).sub continuousOn_const⟩
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_right) hd (fun x hx => ?_) hin
    have hx1 := hPc hx.1
    have hx2 : x ∉ P := fun h => hx.2 (hPo.interior_eq.symm ▸ h)
    have hx3 : ‖x - W t‖ ≤ δ := by have := hx1.2; rwa [mem_closedBall, dist_eq_norm] at this
    have hx4 : (0 : ℝ) ≤ x.im := hx1.1
    rcases hx4.eq_or_lt with h | h
    · have ex : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      rw [ex, ← Complex.ofReal_sub, Complex.norm_real] at hx3
      show ‖radialCoverInv W t x - q‖ ≤ η'
      rw [ex]; exact line _ hx3
    · have h3 : ¬‖x - W t‖ < δ := fun h4 => hx2 ⟨h, by rw [mem_ball, dist_eq_norm]; exact h4⟩
      exact far x hx4 (by linarith [not_lt.1 h3]) hx3
  · -- a point of the edge
    have h3 : 8 * ε ≤ ‖z - W t‖ := by
      by_contra h4
      push Not at h4
      refine hin (mem_closure_of_tendsto (f := fun r : ℝ => z + r * Complex.I) (b := 𝓝[>] 0) ?_ ?_)
      · have : Continuous fun r : ℝ => z + r * Complex.I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hε0] with r hr
        refine ⟨show (0 : ℝ) < (z + r * Complex.I).im by simp; linarith [hr.1], ?_⟩
        rw [mem_ball, dist_eq_norm, show z + r * Complex.I - W t = (z - W t) + r * Complex.I by ring]
        refine (norm_add_le _ _).trans_lt ?_
        have : ‖(r * Complex.I : ℂ)‖ = r := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
        rw [this]; linarith [hr.2]
    exact far z hz h3 hzd

end IGBlueprint.Lib.N72_7Fin.Fnr
