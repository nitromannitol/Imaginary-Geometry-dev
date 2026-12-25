import IGBlueprint.Lib.PrintedRayNamed
/-!
# IG IV, two rays with a common arc: the logarithm of `(z - b) / z` outside a hull
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (puncDisc)

/-- The logarithm of `u (F u - b) / e^T` in the disc which vanishes at the centre. -/
theorem exists_log_at {K : Set ℂ} (hK : Hull K) {b : ℂ} (hb : b ∈ K) :
    ∃ N : ℂ → ℂ, DifferentiableOn ℂ N (ball 0 1) ∧ N 0 = 0 ∧
      ∀ u ∈ (puncDisc : Set ℂ), Complex.exp (N u) = u * (F K u - b) / Real.exp (capOf K) := by
  have hd : DifferentiableOn ℂ (betah K b) (ball 0 1) := by
    simpa using betah_diff (arc := fun _ => b) (q := 0) hK
  have h0 : betah K b 0 = 1 := by simp [betah]
  have hne : ∀ u ∈ ball (0 : ℂ) 1, betah K b u ≠ 0 := by
    intro u hu
    rcases eq_or_ne u 0 with h | h
    · rw [h, h0]
      exact one_ne_zero
    have hp : u ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨mem_ball_zero_iff.1 hu, h⟩
    have hzb : F K u - b ≠ 0 := sub_ne_zero.2 fun hz => Hull.ext_disjoint (hK.F_mem hp) (hz ▸ hb)
    rw [betah, if_neg h]
    exact div_ne_zero (mul_ne_zero h hzb) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  obtain ⟨N, h1, h2, h3⟩ := IGBlueprint.Lib.N21_3.exists_log_ball hd hne h0
  refine ⟨N, h1, h2, fun u hu => ?_⟩
  rw [h3 u (mem_ball_zero_iff.2 (mem_punc.1 hu).1), betah, if_neg (mem_punc.1 hu).2]

/-- The logarithm of `(z - b) / z` exists outside the line up to a time, for `b` on it. -/
theorem exists_lineLog {e : PlaneRay} {T u : ℝ} (hg : e.geometricTo T) (hu : u ≤ T) {b : ℂ}
    (hb : b ∈ e.trace u) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (e.exterior u) ∧ Tendsto G (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ e.exterior u, Complex.exp (G z) = (z - b) / z := by
  have hK0 : Hull (e.trace u) := hull_trace hg hu
  have hf : reciprocalDisk (e.trace u) u (e.inv u) := (hg.2.2.2 u hu).2.1.1
  obtain ⟨A, hAd, hA0, hAe⟩ := exists_log_at hK0 hK0.zero
  obtain ⟨B, hBd, hB0, hBe⟩ := exists_log_at hK0 hb
  obtain ⟨-, -, hjc⟩ := Hull.ray_eq (e := e) (K := e.trace u) (by rw [capOf_trace hg hu])
  rw [capOf_trace hg hu] at hjc hAe hBe
  refine IGBlueprint.Lib.N21_3.exists_extLog_of hf (den := fun w => Complex.exp (A w - B w))
    ⟨(hAd.sub hBd).cexp, fun w _ => Complex.exp_ne_zero _, by simp [hA0, hB0]⟩
    (φ := fun z => (z - b) / z) fun x hx => ?_
  have hx' : x ∈ ext (e.trace u) := hx
  have hw := hK0.J_mem hx'
  have hj : e.jCoord u x = J (e.trace u) x := by rw [hjc]
  have hw0 : J (e.trace u) x ≠ 0 := (mem_punc.1 hw).2
  have hx0 : x ≠ 0 := fun h => Hull.ext_disjoint hx' (h ▸ hK0.zero)
  have hxb : x - b ≠ 0 := sub_ne_zero.2 fun h => Hull.ext_disjoint hx' (h ▸ hb)
  have he0 : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos u).ne'
  show (x - b) / x = (Complex.exp (A (e.jCoord u x) - B (e.jCoord u x)))⁻¹
  rw [hj, ← Complex.exp_neg, neg_sub, Complex.exp_sub, hBe _ hw, hAe _ hw, hK0.F_J hx', sub_zero]
  field_simp

theorem lineLog_spec {e : PlaneRay} {T u : ℝ} (hg : e.geometricTo T) (hu : u ≤ T) {b : ℂ}
    (hb : b ∈ e.trace u) :
    DifferentiableOn ℂ (lineLog (e.trace u) b) (e.exterior u) ∧
      Tendsto (lineLog (e.trace u) b) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ e.exterior u, Complex.exp (lineLog (e.trace u) b z) = (z - b) / z :=
  Classical.epsilon_spec (exists_lineLog hg hu hb)

theorem exterior_of_later (e : PlaneRay) {s t : ℝ} (hst : s ≤ t) : e.exterior t ⊆ e.exterior s :=
  fun _ hz => connectedComponentIn_mono pole (compl_subset_compl.2 (image_mono
    (insert_subset_insert (image_mono (Iic_subset_Iic.2 hst))))) hz

/-- A point off the line up to `u` which the chart of the later line reaches is outside the line up to
`u`. -/
theorem mem_exterior_of_near {e : PlaneRay} {T u : ℝ} (hg : e.geometricTo T) (hu : u ≤ T) {x : ℂ}
    (hx : x ∉ e.trace u) {a : ℂ} (ha : ‖a‖ = 1) (hFa : F (e.trace T) a = x) : x ∈ e.exterior u := by
  have hK0 : Hull (e.trace u) := hull_trace hg hu
  have hK : Hull (e.trace T) := hull_trace hg le_rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK0.comp.isClosed.isOpen_compl x hx
  have ha0 : a ≠ 0 := norm_pos_iff.1 (by rw [ha]; exact one_pos)
  have hsub : (puncDisc : Set ℂ) ⊆ closedBall 0 1 \ {0} := fun z hz =>
    ⟨mem_closedBall_zero_iff.2 (mem_punc.1 hz).1.le, (mem_punc.1 hz).2⟩
  have hc : Tendsto (F (e.trace T)) (𝓝[(puncDisc : Set ℂ)] a) (𝓝 x) :=
    hFa ▸ (hK.F_cont a ⟨mem_closedBall_zero_iff.2 ha.le, ha0⟩).mono hsub
  have := neBot_punc ha
  obtain ⟨v, hv1, hv2⟩ :=
    ((hc.eventually (ball_mem_nhds x hε)).and self_mem_nhdsWithin).exists
  have hv3 : F (e.trace T) v ∈ e.exterior u := exterior_of_later e hu (hK.F_mem hv2)
  have hP : IsPreconnected (pt '' ball x ε) :=
    (convex_ball x ε).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hsubP : pt '' ball x ε ⊆ (pt '' e.trace u)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h⟩
    have hzy : z = y := OnePoint.coe_injective h
    exact hball hy (hzy ▸ hz)
  have h5 := hP.subset_connectedComponentIn (mem_image_of_mem pt hv1) hsubP
  show pt x ∈ connectedComponentIn (pt '' e.trace u)ᶜ pole
  have hv4 : pt (F (e.trace T) v) ∈ connectedComponentIn (pt '' e.trace u)ᶜ pole := hv3
  rw [connectedComponentIn_eq hv4]
  exact h5 (mem_image_of_mem pt (mem_ball_self hε))

/-- The chart logarithm of the whole line is that of `z` and that of `(z - b) / z` outside the earlier
line. -/
theorem cN_split {e : PlaneRay} {T u : ℝ} (hg : e.geometricTo T) (hu : u ≤ T) {b : ℂ}
    (hb : b ∈ e.trace u) {N N0 : ℂ → ℂ} (hNd : DifferentiableOn ℂ N (ball 0 1)) (hN0 : N 0 = 0)
    (hNe : ∀ v ∈ (puncDisc : Set ℂ),
      Complex.exp (N v) = v * (F (e.trace T) v - b) / Real.exp T)
    (hMd : DifferentiableOn ℂ N0 (ball 0 1)) (hM0 : N0 0 = 0)
    (hMe : ∀ v ∈ (puncDisc : Set ℂ), Complex.exp (N0 v) = v * F (e.trace T) v / Real.exp T)
    {a : ℂ} (ha : ‖a‖ = 1) (hab : F (e.trace T) a ≠ b) (ha0 : F (e.trace T) a ≠ 0)
    (hx : F (e.trace T) a ∈ e.exterior u) :
    cN N a = cN N0 a + lineLog (e.trace u) b (F (e.trace T) a) := by
  have hK : Hull (e.trace T) := hull_trace hg le_rfl
  have hK0 : Hull (e.trace u) := hull_trace hg hu
  have hcap : capOf (e.trace T) = T := capOf_trace hg le_rfl
  obtain ⟨hGd, hG0, hGe⟩ := lineLog_spec hg hu hb
  have hsub : (puncDisc : Set ℂ) ⊆ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (mem_punc.1 hz).1
  have hmem : ∀ v ∈ (puncDisc : Set ℂ), F (e.trace T) v ∈ e.exterior u := fun v hv =>
    exterior_of_later e hu (hK.F_mem hv)
  have hbK : b ∈ e.trace T :=
    insert_subset_insert (image_mono (Iic_subset_Iic.2 hu)) hb
  set M : ℂ → ℂ := fun v => N v - N0 v - lineLog (e.trace u) b (F (e.trace T) v) with hM
  have hMc : ContinuousOn M (puncDisc : Set ℂ) :=
    ((hNd.continuousOn.mono hsub).sub (hMd.continuousOn.mono hsub)).sub
      (hGd.continuousOn.comp hK.F_diff.continuousOn hmem)
  have hM1 : ∀ v ∈ (puncDisc : Set ℂ), Complex.exp (M v) = 1 := by
    intro v hv
    have hv0 : v ≠ 0 := (mem_punc.1 hv).2
    have hz0 : F (e.trace T) v ≠ 0 := fun h => Hull.ext_disjoint (hK.F_mem hv) (h ▸ hK.zero)
    have hzb : F (e.trace T) v - b ≠ 0 :=
      sub_ne_zero.2 fun h => Hull.ext_disjoint (hK.F_mem hv) (h ▸ hbK)
    have he0 : (Real.exp T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne'
    simp only [hM]
    rw [Complex.exp_sub, Complex.exp_sub, hNe v hv, hMe v hv, hGe _ (hmem v hv)]
    field_simp
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hlim : ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) → G 0 = 0 →
      Tendsto G (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
    intro G hG hG00
    have h := (hG.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := (puncDisc : Set ℂ)))
    rwa [hG00] at h
  have hMl : Tendsto M (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
    have h := ((hlim N hNd hN0).sub (hlim N0 hMd hM0)).sub (hG0.comp (tendsto_F_zero hK))
    simpa [hM, Function.comp_def] using h
  have hconst : ∀ v ∈ (puncDisc : Set ℂ), M v = 0 := by
    intro v hv
    have h1 : ∀ w ∈ (puncDisc : Set ℂ), M w = M v := fun w hw =>
      const_of_exp_eq_one isPreconnected_punc hMc hM1 hw hv
    have h2 : Tendsto M (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 (M v)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (h1 w hw).symm)
    have : (𝓝[(puncDisc : Set ℂ)] (0 : ℂ)).NeBot := by
      rw [nhds_punc]
      infer_instance
    exact tendsto_nhds_unique h2 hMl
  have ha0' : a ≠ 0 := norm_pos_iff.1 (by rw [ha]; exact one_pos)
  have hsub' : (puncDisc : Set ℂ) ⊆ closedBall 0 1 \ {0} := fun z hz =>
    ⟨mem_closedBall_zero_iff.2 (mem_punc.1 hz).1.le, (mem_punc.1 hz).2⟩
  have hNT := (exists_boundary_N hK (b := b) (N := N) (hNd.continuousOn.mono hsub)
    (fun v hv => (hNe v hv).trans (by rw [hcap])) ha hab).2.1
  have hMT := (exists_boundary_N hK (b := 0) (N := N0) (hMd.continuousOn.mono hsub)
    (fun v hv => (hMe v hv).trans (by rw [hcap, sub_zero])) ha ha0).2.1
  have hFa : Tendsto (F (e.trace T)) (𝓝[(puncDisc : Set ℂ)] a) (𝓝 (F (e.trace T) a)) :=
    (hK.F_cont a ⟨mem_closedBall_zero_iff.2 ha.le, ha0'⟩).mono hsub'
  have hGa := (hGd.continuousOn.continuousAt (hK0.isOpen_ext.mem_nhds hx)).tendsto.comp hFa
  have h2 : Tendsto N (𝓝[(puncDisc : Set ℂ)] a)
      (𝓝 (cN N0 a + lineLog (e.trace u) b (F (e.trace T) a))) := by
    refine (hMT.add hGa).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have h := hconst v hv
    simp only [hM] at h
    simp only [Function.comp_apply]
    linear_combination -h
  have := neBot_punc ha
  exact tendsto_nhds_unique hNT h2

end IGBlueprint.PrintedP5
