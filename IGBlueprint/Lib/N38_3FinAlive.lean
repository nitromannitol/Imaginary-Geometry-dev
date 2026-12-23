import IGBlueprint.Lib.N38_3FinDefs
import IGBlueprint.Lib.N28_2P10Hit

/-!
# Node 38.3: circle points on the boundary of the domain, and the open set of living points

* `alive_of_closure`: a circle point which lies in the closure of the domain at time `s` and is not on the trace up to `s`
  has a flow which keeps off the driver up to `s`. The flow is the backward image of an access to the point.
* `alive_open`: living points are an open set, in the point and in the time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N38_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.RadialChordal (MarkFlow)

variable {W : Angle}

/-- The point `a` of the circle has a flow which keeps off the driver up to `T`. -/
def Live (W : Angle) (a T : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, θ 0 = a ∧ MarkFlow W T θ ∧ ∀ x ∈ Icc (0 : ℝ) T, Real.sin ((θ x - W x.toNNReal) / 2) ≠ 0

theorem sin_half_ne {x : ℝ} (h : ∀ k : ℤ, x ≠ 2 * π * k) : Real.sin (x / 2) ≠ 0 := fun h0 => by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
  exact h k (by linarith)

/-- **A circle point off the trace on the boundary of the domain has not been swallowed.** -/
theorem alive_of_closure (hA : AllGen W) {s : ℝ≥0} {a : ℝ} (hno : ∀ u ≤ s, radialTip W u ≠ cis a)
    (hcl : cis a ∈ closure (radialDomain W s)) : Live W a s := by
  have hpi := Real.pi_pos
  obtain ⟨y, hy⟩ := N28_2P10.exists_access hA hcl
  let p : ℝ → ℝ := fun u => (coverStep W u.toNNReal s y).re
  have hle : ∀ u ∈ Icc (0 : ℝ) s, u.toNNReal ≤ s := fun u hu => Real.toNNReal_le_iff_le_coe.2 hu.2
  have hval : ∀ u ∈ Icc (0 : ℝ) s, radialCoverInv W u.toNNReal (coverStep W u.toNNReal s y) = (a : ℂ) :=
    fun u hu => by rw [← coverInv_step hA (hle u hu) (by simp), hy]
  have hreal : ∀ u ∈ Icc (0 : ℝ) s, (coverStep W u.toNNReal s y).im = 0 := fun u hu =>
    N28_2P10.real_of_value hA (coverStep_im hA (by simp)) (hval u hu)
  have hcoe : ∀ u ∈ Icc (0 : ℝ) s, coverStep W u.toNNReal s y = (p u : ℂ) :=
    fun u hu => Complex.ext (by simp [p]) (by simpa using hreal u hu)
  have hne : ∀ u ∈ Icc (0 : ℝ) s, ∀ k : ℤ, p u - W u.toNNReal ≠ 2 * π * k := by
    intro u hu k h
    have h1 := hval u hu
    rw [hcoe u hu, show p u = W u.toNNReal + 2 * π * k by linarith] at h1
    have h2 := (radialCoverInv_spec hA.cont (hA.gen0 u.toNNReal)).2.2.2.2.2.2 (W u.toNNReal : ℂ) k
    push_cast at h1
    rw [h2] at h1
    change radialCoverTip W u.toNNReal + 2 * π * k = _ at h1
    refine hno u.toNNReal (hle u hu) ?_
    rw [← radialCoverTip_exp hA.cont (hA.gen0 _), N23_1Fin.cis_eq_exp]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
    rw [show radialCoverTip W u.toNNReal = (a : ℂ) - 2 * π * k by linear_combination h1]
    push_cast
    ring
  have hWc : Continuous fun u : ℝ => W u.toNNReal := hA.cont.comp continuous_real_toNNReal
  have hpc : ContinuousOn p (Icc 0 (s : ℝ)) := continuousOn_backre hA s y le_rfl
  have hgc : ContinuousOn (fun u => p u - W u.toNNReal) (Icc 0 (s : ℝ)) := hpc.sub hWc.continuousOn
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) s := ⟨le_rfl, s.2⟩
  have hsep : ∀ x ∈ Icc (0 : ℝ) s, Real.sin ((p x - W x.toNNReal) / 2) ≠ 0 := fun x hx =>
    sin_half_ne (hne x hx)
  set k : ℤ := ⌊(p 0 - W (0 : ℝ).toNNReal) / (2 * π)⌋ with hk
  have hk1 : 2 * π * k < p 0 - W (0 : ℝ).toNNReal := lt_of_le_of_ne
    (by have := Int.floor_le ((p 0 - W (0 : ℝ).toNNReal) / (2 * π))
        rw [le_div_iff₀ (by positivity)] at this; linarith) (hne 0 h0m k).symm
  have hk2 : p 0 - W (0 : ℝ).toNNReal < 2 * π * (k + 1) := by
    have := Int.lt_floor_add_one ((p 0 - W (0 : ℝ).toNNReal) / (2 * π))
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hin : ∀ u ∈ Icc (0 : ℝ) s, p u - W u.toNNReal ∈ Ioo (2 * π * k) (2 * π * (k + 1)) := fun u hu => by
    have hsub : Icc 0 u ⊆ Icc (0 : ℝ) s := Icc_subset_Icc_right hu.2
    constructor
    · by_contra! h
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hu.1 (hgc.mono hsub) ⟨h, hk1.le⟩
      exact hne x (hsub hx) k he
    · by_contra! h
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc hu.1 (hgc.mono hsub) ⟨hk2.le, h⟩
      exact hne x (hsub hx) (k + 1) (by push_cast; exact he)
  -- the access moved to the first sheet
  have hstep : ∀ u : ℝ, coverStep W u.toNNReal s ((y - 2 * π * k : ℝ) : ℂ) = coverStep W u.toNNReal s y - 2 * π * k :=
    fun u => by
      have h := coverStep_deck hA (u := u.toNNReal) (v := s) (y : ℂ) (-k)
      push_cast at h ⊢
      rw [show (y : ℂ) - 2 * π * k = y + 2 * π * -k by ring, h]
      ring
  have hre : ∀ u : ℝ, (coverStep W u.toNNReal s ((y - 2 * π * k : ℝ) : ℂ)).re = p u - 2 * π * k := fun u => by
    rw [hstep, Complex.sub_re]
    simp [p]
  have hcot : ∀ u : ℝ, Real.cot ((p u - 2 * π * k - W u.toNNReal) / 2) = Real.cot ((p u - W u.toNNReal) / 2) := fun u => by
    have := RadialChordal.cot_add_int_mul_pi ((p u - 2 * π * k - W u.toNNReal) / 2) k
    rw [← this]
    congr 1
    ring
  have hint : ∀ u ∈ Icc (0 : ℝ) s, p u = p 0 + ∫ v in (0 : ℝ)..u, Real.cot ((p v - W v.toNNReal) / 2) := fun u hu => by
    have hsub : Icc 0 u ⊆ Icc (0 : ℝ) s := Icc_subset_Icc_right hu.2
    have h := back_integral hA s (y - 2 * π * k) le_rfl hu.1 hu.2 (fun v hv => by
      rw [hstep, Complex.sub_im, hreal v (hsub hv)]; simp) (fun v hv => by
      rw [hre]
      have := hin v (hsub hv)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩)
    simp only [hre, hcot] at h
    linarith
  have hcc : ContinuousOn (fun v => Real.cot ((p v - W v.toNNReal) / 2)) (Icc 0 (s : ℝ)) :=
    SW.continuousOn_zc hpc hWc.continuousOn hsep
  refine ⟨p, ?_, fun x hx => ?_, hsep⟩
  · have h1 : coverStep W (0 : ℝ).toNNReal s y = a := by
      rw [← hy]; unfold coverStep; rw [Real.toNNReal_zero, N23_1Fin.shiftW_zero, tsub_zero]
    show (coverStep W (0 : ℝ).toNNReal s y).re = a
    rw [h1, Complex.ofReal_re]
  · exact ((SW.hasDerivWithinAt_integral_Icc hcc hx).const_add (p 0)).congr_of_mem hint hx

theorem cot_shift (x y : ℝ) (k : ℤ) : Real.cot ((x + 2 * π * k - y) / 2) = Real.cot ((x - y) / 2) := by
  rw [show (x + 2 * π * k - y) / 2 = (x - y) / 2 + k * π by ring, RadialChordal.cot_add_int_mul_pi]

/-- Only the class of the angle matters. -/
theorem Live.shift {a T : ℝ} (h : Live W a T) (k : ℤ) : Live W (a + 2 * π * k) T := by
  obtain ⟨θ, h0, h1, h2⟩ := h
  refine ⟨fun x => θ x + 2 * π * k, by simp only [h0], fun x hx => ?_, fun x hx => ?_⟩
  · rw [cot_shift]
    exact (h1 x hx).add_const _
  · show Real.sin ((θ x + 2 * π * k - W x.toNNReal) / 2) ≠ 0
    rw [show (θ x + 2 * π * k - W x.toNNReal) / 2 = (θ x - W x.toNNReal) / 2 + k * π by ring]
    exact RadialChordal.sin_add_int_mul_pi_ne (h2 x hx) k

theorem Live.mono {a T T' : ℝ} (h : Live W a T) (hT : T' ≤ T) : Live W a T' := by
  obtain ⟨θ, h0, h1, h2⟩ := h
  have hsub : Icc (0 : ℝ) T' ⊆ Icc 0 T := Icc_subset_Icc_right hT
  exact ⟨θ, h0, fun x hx => (h1 x (hsub hx)).mono hsub, fun x hx => h2 x (hsub hx)⟩

theorem live_open_pos (hW : Continuous W) {b s : ℝ} (hs : 0 ≤ s) {θ : ℝ → ℝ} (h0 : θ 0 = b) (h1 : MarkFlow W s θ)
    (h2 : ∀ x ∈ Icc (0 : ℝ) s, 0 < Real.sin ((W x.toNNReal - θ x) / 2)) :
    ∃ δ > 0, ∀ a, |a - b| < δ → Live W a (s + δ) := by
  let g : ℝ → ℝ := fun x => W x.toNNReal
  have hg : Continuous g := hW.comp continuous_real_toNNReal
  have hθc : ContinuousOn θ (Icc 0 s) := fun x hx => (h1 x hx).continuousWithinAt
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hs)
    (Real.continuous_sin.comp_continuousOn ((hg.continuousOn.sub hθc).div_const 2))
  set k := Real.sin ((g x₀ - θ x₀) / 2) / 3 with hkd
  have hk : 0 < k := div_pos (h2 x₀ hx₀) (by norm_num)
  have hk3 : ∀ x ∈ Icc 0 s, 3 * k ≤ Real.sin ((g x - θ x) / 2) := fun x hx => by
    have : Real.sin ((g x₀ - θ x₀) / 2) ≤ Real.sin ((g x - θ x) / 2) := hmin hx
    rw [hkd]; linarith
  have hs1 : (0 : ℝ) ≤ s + 1 := by linarith
  have hex := fun x => SW.pole_exists (w := g) hs1 hg.continuousOn hk x
  choose Θ hΘ0 hΘ using hex
  set K := Real.toNNReal (1 / k + 1 / (k * k)) with hK
  have hL : ∀ t, LipschitzWith K (clampF g k t) := fun t => clampF_lipschitz g hk t
  have hΘc : ∀ x, ContinuousOn (Θ x) (Icc 0 (s + 1)) := fun x r hr => (hΘ x r hr).continuousWithinAt
  have hΘd : ∀ x, ∀ t ∈ Ico 0 (s + 1), HasDerivWithinAt (Θ x) (clampF g k t (Θ x t)) (Ici t) t := fun x t ht =>
    ((hΘ x t ⟨ht.1, ht.2.le⟩).mono (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE ht.2)
  -- the clamped solution from `b` is `θ` up to `s`
  have hlip : ∀ u v : ℝ, |Real.sin u - Real.sin v| ≤ |u - v| := fun u v => by
    have := Real.lipschitzWith_sin.dist_le_mul u v
    simpa [Real.dist_eq] using this
  have heq : ∀ t ∈ Icc 0 s, Θ b t = θ t := fun t ht => by
    have h := dist_le_of_trajectories_ODE (v := fun t => clampF g k t) (K := K) (δ := 0) hL
      ((hΘc b).mono (Icc_subset_Icc_right (by linarith : s ≤ s + 1)))
      (fun r hr => hΘd b r ⟨hr.1, by linarith [hr.2]⟩) hθc (fun r hr => by
        have hrs : r ∈ Icc 0 s := ⟨hr.1, hr.2.le⟩
        have e : clampF g k r (θ r) = Real.cot ((θ r - W r.toNNReal) / 2) := by
          rw [clampF_eq (by linarith [hk3 r hrs]), ← RadialChordal.cot_neg_half]
        rw [e]
        exact ((h1 r hrs).mono (Icc_subset_Icc_left hr.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hr.2))
      (by rw [hΘ0, h0, dist_self]) t ht
    rw [zero_mul] at h
    exact dist_le_zero.1 h
  have hsm : s ∈ Icc 0 (s + 1) := ⟨hs, by linarith⟩
  have hcw : ContinuousWithinAt (fun x => Real.sin ((g x - Θ b x) / 2)) (Icc 0 (s + 1)) s :=
    Real.continuous_sin.continuousAt.comp_continuousWithinAt
      ((hg.continuousWithinAt.sub (hΘc b s hsm)).div_const 2)
  have hev : ∀ᶠ x in 𝓝[Icc 0 (s + 1)] s, 2 * k < Real.sin ((g x - Θ b x) / 2) :=
    hcw.eventually_const_lt (by
      show 2 * k < Real.sin ((g s - Θ b s) / 2)
      rw [heq s ⟨hs, le_rfl⟩]
      linarith [hk3 s ⟨hs, le_rfl⟩])
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  set M := Real.exp (K * (s + 1)) with hM
  have hM0 : 0 < M := Real.exp_pos _
  refine ⟨min (min (ε / 2) 1) (k / M), by positivity, fun a ha => ?_⟩
  set δ := min (min (ε / 2) 1) (k / M) with hδ
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδM : δ * M ≤ k := by
    have : δ ≤ k / M := min_le_right _ _
    rwa [le_div_iff₀ hM0] at this
  have hsub : Icc 0 (s + δ) ⊆ Icc 0 (s + 1) := Icc_subset_Icc_right (by linarith)
  have hb2 : ∀ x ∈ Icc 0 (s + δ), 2 * k ≤ Real.sin ((g x - Θ b x) / 2) := fun x hx => by
    rcases le_total x s with h | h
    · rw [heq x ⟨hx.1, h⟩]
      linarith [hk3 x ⟨hx.1, h⟩]
    · exact (hεb (y := x) (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hx.2]) (hsub hx)).le
  have ha2 : ∀ x ∈ Icc 0 (s + δ), k ≤ Real.sin ((g x - Θ a x) / 2) := fun x hx => by
    have h := dist_le_of_trajectories_ODE (v := fun t => clampF g k t) (K := K) (δ := |a - b|) hL
      (hΘc a) (hΘd a) (hΘc b) (hΘd b) (by rw [hΘ0, hΘ0, Real.dist_eq]) x (hsub hx)
    rw [Real.dist_eq, sub_zero] at h
    have h3 : |a - b| * Real.exp (K * x) ≤ k := by
      refine le_trans (mul_le_mul ha.le (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)) hδM
      exact mul_le_mul_of_nonneg_left (hsub hx).2 K.2
    have h4 := hlip ((g x - Θ b x) / 2) ((g x - Θ a x) / 2)
    rw [show (g x - Θ b x) / 2 - (g x - Θ a x) / 2 = (Θ a x - Θ b x) / 2 by ring, abs_div, abs_two] at h4
    have h5 := (abs_le.1 h4).2
    have h6 := hb2 x hx
    have h7 : (0 : ℝ) ≤ |Θ a x - Θ b x| := abs_nonneg _
    linarith
  refine ⟨Θ a, hΘ0 a, SW.pole_of_clamp (fun r hr => (hΘ a r (hsub hr)).mono hsub) ha2, fun x hx => ?_⟩
  exact RadialChordal.sin_neg_half_ne (hk.trans_le (ha2 x hx)).ne'

/-- **The living points are an open set.** -/
theorem live_open (hW : Continuous W) {b s : ℝ} (hs : 0 ≤ s) (h : Live W b s) :
    ∃ δ > 0, ∀ a, |a - b| < δ → Live W a (s + δ) := by
  obtain ⟨θ, h0, h1, h2⟩ := h
  have hθc : ContinuousOn θ (Icc 0 s) := fun x hx => (h1 x hx).continuousWithinAt
  have hc : ContinuousOn (fun x => Real.sin ((W x.toNNReal - θ x) / 2)) (Icc 0 s) :=
    Real.continuous_sin.comp_continuousOn
      (((hW.comp continuous_real_toNNReal).continuousOn.sub hθc).div_const 2)
  have hne : ∀ x ∈ Icc 0 s, Real.sin ((W x.toNNReal - θ x) / 2) ≠ 0 := fun x hx =>
    RadialChordal.sin_neg_half_ne (h2 x hx)
  have h0m : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs⟩
  rcases (hne 0 h0m).lt_or_gt with hneg | hpos
  · have hall : ∀ x ∈ Icc (0 : ℝ) s, 0 < Real.sin ((W x.toNNReal - (θ x + 2 * π * (1 : ℤ))) / 2) := fun x hx => by
      have hlt : Real.sin ((W x.toNNReal - θ x) / 2) < 0 := by
        by_contra! h
        obtain ⟨y, hy, he⟩ := intermediate_value_Icc hx.1 (hc.mono (Icc_subset_Icc_right hx.2)) ⟨hneg.le, h⟩
        exact hne y ⟨hy.1, hy.2.trans hx.2⟩ he
      rw [show (W x.toNNReal - (θ x + 2 * π * (1 : ℤ))) / 2 = (W x.toNNReal - θ x) / 2 - π by push_cast; ring,
        Real.sin_sub_pi]
      linarith
    obtain ⟨δ, hδ, h⟩ := live_open_pos hW hs (b := b + 2 * π * (1 : ℤ)) (θ := fun x => θ x + 2 * π * (1 : ℤ))
      (by simp only [h0]) (fun x hx => by rw [cot_shift]; exact (h1 x hx).add_const _) hall
    refine ⟨δ, hδ, fun a ha => ?_⟩
    have := (h (a + 2 * π * (1 : ℤ)) (by rwa [add_sub_add_right_eq_sub])).shift (-1)
    convert this using 1
    push_cast; ring
  · refine live_open_pos hW hs h0 h1 fun x hx => ?_
    by_contra! h
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc' hx.1 (hc.mono (Icc_subset_Icc_right hx.2)) ⟨h, hpos.le⟩
    exact hne y ⟨hy.1, hy.2.trans hx.2⟩ he

/-- A living point has living rational neighbours. -/
theorem live_rat (hW : Continuous W) {b s : ℝ} (hs : 0 ≤ s) (h : Live W b s) :
    ∃ a T : ℚ, s < T ∧ Live W a T := by
  obtain ⟨δ, hδ, h1⟩ := live_open hW hs h
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show b < b + δ by linarith)
  obtain ⟨T, hT1, hT2⟩ := exists_rat_btwn (show s < s + δ by linarith)
  exact ⟨a, T, hT1, (h1 a (by rw [abs_of_pos (by linarith)]; linarith)).mono hT2.le⟩

end IGBlueprint.Lib.N38_3Fin
