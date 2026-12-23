import IGBlueprint.Lib.N66_2FinFlo
import IGBlueprint.Lib.N28_1FinRadGood
import IGBlueprint.Lib.N29_1Near
import QuantumZipper.Proofs.Loewner.CaraRZ
import QuantumZipper.Proofs.Loewner.CoreArc3b
import InteractingSLE.Foundations.Loewner.Capacity
import InteractingSLE.Foundations.Loewner.RealPoints

/-!
# Node 66.2: the inclusion along the two flows

`flow_of_sol`, `sol_of_flow`: solutions of the chordal equation on `[s,s+h]` are the forward solutions of the driver from the time `s`.
`Loc.fwd`, `Loc.real`: the relation between the inclusions at two times, for points of the half-plane and for real points off the driver.
`Loc.near_tip`: shortly after a time the inclusion takes real points near the driver near the global driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N23_1Fin (AllGen)
open QuantumZipper (IsForwardSol fwdMap fwdHull)

/-- The driver from the time `s`, on the real line. -/
def sh (W : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ → ℝ := fun r => W (s + r.toNNReal) - W s

section
variable {W : ℝ≥0 → ℝ} {s h : ℝ≥0}

theorem sh_cont (hW : Continuous W) (s : ℝ≥0) : Continuous (sh W s) :=
  (hW.comp (continuous_const.add continuous_real_toNNReal)).sub continuous_const

theorem sh_zero : sh W s 0 = 0 := by simp [sh]

theorem sh_at {r : ℝ} (hr : 0 ≤ r) : sh W s r = W ((s : ℝ) + r).toNNReal - W s := by
  rw [sh, Real.toNNReal_add s.coe_nonneg hr, Real.toNNReal_coe]

/-- A forward solution as a solution of the chordal equation. -/
theorem flow_of_sol {ζ : ℂ} {u : ℝ → ℂ} (hu : IsForwardSol (sh W s) (ζ - W s) h u) :
    Flow W s (s + h) (fun r => u (r - s) + W r.toNNReal) ∧ u 0 + W s = ζ := by
  have hh : (0 : ℝ) ≤ h := h.2
  refine ⟨fun r hr => ?_, by rw [(hu.2 0 ⟨le_rfl, hh⟩).2, intervalIntegral.integral_same, sh_zero]; simp⟩
  have hm : ∀ q ∈ Icc (s : ℝ) (s + h : ℝ≥0), q - s ∈ Icc (0 : ℝ) h := fun q hq => by
    rw [NNReal.coe_add] at hq; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hr' := hm r hr
  refine ⟨fun he => (hu.2 _ hr').1 (by simpa using he), ?_⟩
  have hne : ∀ q ∈ Icc (0 : ℝ) h, u q ≠ 0 := fun q hq => (hu.2 q hq).1
  have hc : ContinuousOn (fun q => (2 : ℂ) / u q) (Icc (0 : ℝ) h) := continuousOn_const.div hu.1 hne
  have : Fact (r - (s : ℝ) ∈ Icc (0 : ℝ) h) := ⟨hr'⟩
  have h1 : HasDerivWithinAt (fun τ => ∫ q in (0 : ℝ)..τ, (2 : ℂ) / u q) (2 / u (r - s)) (Icc (0 : ℝ) h) (r - s) :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hc.mono (by rw [uIcc_of_le hr'.1]; exact Icc_subset_Icc_right hr'.2)).intervalIntegrable)
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc _) (hc _ hr')
  have h2 : HasDerivWithinAt (fun q : ℝ => q - s) 1 (Icc (s : ℝ) (s + h : ℝ≥0)) r := ((hasDerivAt_id r).sub_const _).hasDerivWithinAt
  have h3 : HasDerivWithinAt (fun q : ℝ => ∫ p in (0 : ℝ)..(q - s), (2 : ℂ) / u p) ((1 : ℝ) • (2 / u (r - s))) (Icc (s : ℝ) (s + h : ℝ≥0)) r :=
    HasDerivWithinAt.scomp (g₁ := fun τ => ∫ q in (0 : ℝ)..τ, (2 : ℂ) / u q) r h1 h2 hm
  refine (h3.const_add ζ).congr_of_mem (fun q hq => ?_) hr |>.congr_deriv ?_
  · rw [(hu.2 _ (hm q hq)).2, sh_at (hm q hq).1, add_sub_cancel]
    push_cast; ring
  · simp

/-- A solution of the chordal equation as a forward solution. -/
theorem sol_of_flow (hW : Continuous W) {X : ℝ → ℂ} (hX : Flow W s (s + h) X) :
    IsForwardSol (sh W s) (X s - W s) h fun r => X (s + r) - W ((s : ℝ) + r).toNNReal := by
  have hm : ∀ q ∈ Icc (0 : ℝ) h, (s : ℝ) + q ∈ Icc (s : ℝ) (s + h : ℝ≥0) := fun q hq => by
    rw [NNReal.coe_add]; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hc : ContinuousOn (fun r : ℝ => X (s + r) - W ((s : ℝ) + r).toNNReal) (Icc (0 : ℝ) h) :=
    (hX.contX.comp (continuous_const.add continuous_id).continuousOn hm).sub
      (Complex.continuous_ofReal.comp ((cont_real hW).comp (continuous_const.add continuous_id))).continuousOn
  have hne : ∀ q ∈ Icc (0 : ℝ) h, X (s + q) - W ((s : ℝ) + q).toNNReal ≠ 0 := fun q hq => sub_ne_zero.2 (hX _ (hm q hq)).1
  refine ⟨hc, fun r hr => ⟨hne r hr, ?_⟩⟩
  have h1 : ∫ q in (0 : ℝ)..r, 2 / (X (s + q) - W ((s : ℝ) + q).toNNReal) = X (s + r) - X (s + 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (f := fun q : ℝ => X (s + q))
      ((hX.contX.comp (continuous_const.add continuous_id).continuousOn hm).mono (Icc_subset_Icc_right hr.2)) (fun q hq => ?_) ?_
    · have hq' : q ∈ Ioo (0 : ℝ) h := ⟨hq.1, hq.2.trans_le hr.2⟩
      have h2 := (hX _ (hm q (Ioo_subset_Icc_self hq'))).2.hasDerivAt (Icc_mem_nhds (by linarith [hq.1])
        (by rw [NNReal.coe_add]; linarith [hq'.2]))
      exact h2.comp_const_add (s : ℝ) q
    · refine ContinuousOn.intervalIntegrable_of_Icc hr.1 ?_
      exact (continuousOn_const.div hc hne).mono (Icc_subset_Icc_right hr.2)
  rw [h1, sh_at hr.1, add_zero]
  push_cast; ring

end

/-! ### The inclusions at two times -/

section
variable {W L R : ℝ≥0 → ℝ} {w : Angle} {σ : ℝ≥0 → ℝ≥0} {G : ℝ≥0 → ℂ → ℂ} (hL : Loc W L R w σ G)
include hL

theorem Loc.closed (t : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) : G t z ∈ closure D := by
  have h1 : z ∈ closure H := by
    show z ∈ closure QuantumZipper.H
    rw [InteractingSLE.closure_H]; exact hz
  exact ((hL.cont t z hz).mono fun v (hv : 0 < v.im) => le_of_lt hv).mem_closure h1 (hL.inD t)

/-- **The inclusions at two times** at a point of the half-plane. -/
theorem Loc.fwd {s t : ℝ≥0} (hst : s ≤ t) {ζ : ℂ} (hζ : ζ ∈ H) (hn : ζ - W s ∉ fwdHull (sh W s) (t - s : ℝ≥0)) :
    fwdMap (sh W s) (t - s : ℝ≥0) (ζ - W s) + W t ∈ H ∧
      G s ζ = radialInv (shiftW w (σ s)) (σ t - σ s) (G t (fwdMap (sh W s) (t - s : ℝ≥0) (ζ - W s) + W t)) := by
  have hc := sh_cont hL.driver s
  have hz : 0 < (ζ - W s).im := by simpa using (show 0 < ζ.im from hζ)
  have hh : (0 : ℝ) ≤ (t - s : ℝ≥0) := NNReal.coe_nonneg _
  obtain ⟨u, hu⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull hh hz hn
  obtain ⟨h1, h2⟩ := flow_of_sol hu
  have h3 := (QuantumZipper.im_isForwardSol_le hc hz hu).2
  have hts : s + (t - s) = t := add_tsub_cancel_of_le hst
  have htr : (t : ℝ) - s = (t - s : ℝ≥0) := (NNReal.coe_sub hst).symm
  rw [hts] at h1
  have h4 := hL.step s t hst _ h1 fun r hr => by
    show 0 < (_ : ℂ).im
    simpa using h3 (r - s) ⟨by linarith [hr.1], by rw [← htr]; linarith [hr.2]⟩
  rw [QuantumZipper.fwdMap_eq hc hz hu ⟨hh, le_rfl⟩]
  simp only [sub_self, Real.toNNReal_coe, htr] at h4
  rw [h2] at h4
  refine ⟨?_, h4⟩
  show 0 < (_ : ℂ).im
  simpa using h3 _ ⟨hh, le_rfl⟩

/-- **The inclusions at two times** along a real solution. -/
theorem Loc.real {s t : ℝ≥0} (hst : s ≤ t) {X : ℝ → ℝ} (hX : RFlow W s t X) :
    G s (X s) = radialInv (shiftW w (σ s)) (σ t - σ s) (G t (X t)) := by
  have hc := sh_cont hL.driver s
  have hh : (0 : ℝ) ≤ (t - s : ℝ≥0) := NNReal.coe_nonneg _
  have hts : s + (t - s) = t := add_tsub_cancel_of_le hst
  have htr : (s : ℝ) + (t - s : ℝ≥0) = t := by rw [← NNReal.coe_add, hts]
  have h1 := sol_of_flow (h := t - s) hL.driver (by rw [hts]; exact hX.flow)
  obtain ⟨δ, hδ, hlow⟩ := InteractingSLE.exists_two_mul_le_norm_of_isForwardSol hh h1
  have h2 := InteractingSLE.tendsto_fwdMap_of_isForwardSol hc hh h1
  simp only [htr, Real.toNNReal_coe] at h2
  -- the points of the half-plane near `X s`
  have hsub : Tendsto (fun ζ : ℂ => ζ - W s) (𝓝[H] (X s : ℂ)) (𝓝[QuantumZipper.H] ((X s : ℂ) - W s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    show 0 < (_ : ℂ).im
    simpa using (show 0 < ζ.im from hζ)
  have hnot : ∀ᶠ ζ in 𝓝[H] (X s : ℂ), ζ ∈ H ∧ ζ - W s ∉ fwdHull (sh W s) (t - s : ℝ≥0) := by
    have hev : ∀ᶠ ζ in 𝓝 (X s : ℂ), ‖(ζ - W s) - ((X s : ℂ) - W s)‖ * Real.exp (2 / δ ^ 2 * (t - s : ℝ≥0)) < δ := by
      have hc' : Continuous fun ζ : ℂ => ‖(ζ - W s) - ((X s : ℂ) - W s)‖ * Real.exp (2 / δ ^ 2 * (t - s : ℝ≥0)) := by fun_prop
      refine (hc'.tendsto _).eventually_lt_const ?_
      simpa using hδ
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with ζ hζ hζ'
    exact ⟨hζ, InteractingSLE.not_mem_fwdHull_of_isForwardSol hc h1 hδ hlow (by simpa using (show 0 < ζ.im from hζ)) hζ'⟩
  have h3 : Tendsto (fun ζ : ℂ => fwdMap (sh W s) (t - s : ℝ≥0) (ζ - W s) + W t) (𝓝[H] (X s : ℂ)) (𝓝[H] (X t : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hnot.mono fun ζ hζ => (hL.fwd hst hζ.1 hζ.2).1⟩
    have := (h2.comp hsub).add_const (W t : ℂ)
    rwa [sub_add_cancel] at this
  have hnb : (𝓝[H] (X s : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    show (X s : ℂ) ∈ closure QuantumZipper.H
    rw [InteractingSLE.closure_H]; show 0 ≤ (_ : ℂ).im; simp)
  have hsubH : H ⊆ {z : ℂ | 0 ≤ z.im} := fun v (hv : 0 < v.im) => le_of_lt hv
  have h4 : Tendsto (G s) (𝓝[H] (X s : ℂ)) (𝓝 (G s (X s))) := ((hL.cont s) _ (by simp)).mono_left (nhdsWithin_mono _ hsubH)
  have h5 : Tendsto (G t) (𝓝[H] (X t : ℂ)) (𝓝[closure D] (G t (X t))) :=
    tendsto_nhdsWithin_iff.2 ⟨((hL.cont t) _ (by simp)).mono_left (nhdsWithin_mono _ hsubH),
      eventually_of_mem self_mem_nhdsWithin fun v hv => subset_closure (hL.inD t hv)⟩
  have hg := hL.gen.gen (σ s) (σ t - σ s)
  have h6 := ((hg.1 _ (hL.closed t (z := (X t : ℂ)) (by simp))).tendsto.comp h5).comp h3
  exact tendsto_nhds_unique h4 (h6.congr' (hnot.mono fun ζ hζ => (hL.fwd hst hζ.1 hζ.2).2.symm))

/-- **Shortly after a time, real points near the driver go near the global driver.** -/
theorem Loc.near_tip (c : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ t : ℝ≥0, c ≤ t → (t : ℝ) < c + δ → ∀ x : ℝ, |x - W t| < δ →
    ‖G t x - cis (w (σ t))‖ < ε := by
  -- the inclusion at the time `c` near the driver
  obtain ⟨η, hη, h1⟩ := Metric.continuousOn_iff.1 (hL.cont c) (W c) (by simp) (ε / 4) (by positivity)
  let κ := min (ε / 160) (1 / 4)
  have hκ : 0 < κ := by positivity
  have hκ1 : 20 * κ < ε / 4 := by have := min_le_left (ε / 160) (1 / 4); simp only [κ]; linarith
  have hκ2 : κ ≤ 1 / 4 := min_le_right _ _
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hwσ : Continuous fun t => w (σ t) := hL.gen.cont.comp hL.clockC
  -- the moduli of continuity
  have m1 : ∀ᶠ t in 𝓝 c, |W t - W c| < η / 200 :=
    (Metric.continuousAt_iff'.1 (hL.driver.continuousAt (x := c)) (η / 200) (by positivity)).mono fun t ht => by rwa [Real.dist_eq] at ht
  have m2 : ∀ᶠ t in 𝓝 c, |w (σ t) - w (σ c)| < κ :=
    (Metric.continuousAt_iff'.1 (hwσ.continuousAt (x := c)) κ hκ).mono fun t ht => by rwa [Real.dist_eq] at ht
  have m3 : ∀ᶠ t in 𝓝 c, ((σ t - σ c : ℝ≥0) : ℝ) ≤ κ ^ 2 := by
    have h : Continuous fun t => ((σ t - σ c : ℝ≥0) : ℝ) := NNReal.continuous_coe.comp (hL.clockC.sub continuous_const)
    exact ((h.tendsto c).eventually_lt_const (by simpa using pow_pos hκ 2)).mono fun t ht => ht.le
  have m4 : ∀ᶠ t in 𝓝 c, ‖cis (w (σ t)) - cis (w (σ c))‖ < ε / 4 :=
    (Metric.continuousAt_iff'.1 ((hcis.comp hwσ).continuousAt (x := c)) (ε / 4) (by positivity)).mono fun t ht => by rwa [dist_eq_norm] at ht
  obtain ⟨δ₁, hδ₁, h2⟩ := Metric.eventually_nhds_iff.1 (m1.and (m2.and (m3.and m4)))
  refine ⟨min δ₁ (min (η / 200) ((η / 200) ^ 2)), by positivity, fun t hct ht x hx => ?_⟩
  have d1 := min_le_left δ₁ (min (η / 200) ((η / 200) ^ 2))
  have d2 : min δ₁ (min (η / 200) ((η / 200) ^ 2)) ≤ η / 200 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : min δ₁ (min (η / 200) ((η / 200) ^ 2)) ≤ (η / 200) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hct' : (c : ℝ) ≤ t := NNReal.coe_le_coe.2 hct
  have hall : ∀ q : ℝ≥0, c ≤ q → q ≤ t → |W q - W c| < η / 200 ∧ |w (σ q) - w (σ c)| < κ ∧ ((σ q - σ c : ℝ≥0) : ℝ) ≤ κ ^ 2 ∧
      ‖cis (w (σ q)) - cis (w (σ c))‖ < ε / 4 := fun q h3 h4 => h2 (by
    have h3' : (c : ℝ) ≤ q := NNReal.coe_le_coe.2 h3
    have h4' : (q : ℝ) ≤ t := NNReal.coe_le_coe.2 h4
    rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]; linarith)
  obtain ⟨e1, -, e3, e4⟩ := hall t hct le_rfl
  rcases hct.eq_or_lt with rfl | hlt
  · have h3 := h1 (x : ℂ) (by simp) (by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith)
    rw [hL.tip, dist_eq_norm] at h3; linarith
  -- a point of the half-plane near `x`
  have hnb : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    show (x : ℂ) ∈ closure QuantumZipper.H
    rw [InteractingSLE.closure_H]; show 0 ≤ (_ : ℂ).im; simp)
  have hsubH : H ⊆ {z : ℂ | 0 ≤ z.im} := fun v (hv : 0 < v.im) => le_of_lt hv
  have n1 : ∀ᶠ z in 𝓝[H] (x : ℂ), ‖G t z - G t x‖ < ε / 4 := by
    have h : Tendsto (G t) (𝓝[H] (x : ℂ)) (𝓝 (G t x)) := ((hL.cont t) _ (by simp)).mono_left (nhdsWithin_mono _ hsubH)
    exact ((Metric.tendsto_nhds.1 h) (ε / 4) (by positivity)).mono fun z hz => by rwa [dist_eq_norm] at hz
  have n2 : ∀ᶠ z in 𝓝[H] (x : ℂ), ‖z - (x : ℂ)‖ < η / 200 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (x : ℂ) (by positivity : 0 < η / 200))] with z hz
    rwa [mem_ball, dist_eq_norm] at hz
  have n0 : ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ H := self_mem_nhdsWithin
  obtain ⟨z, hzH, hz1, hz2⟩ := (n0.and (n1.and n2)).exists
  -- the point `a` whose image it is
  have hsc := sh_cont hL.driver c
  have hh : (0 : ℝ) < (t - c : ℝ≥0) := NNReal.coe_pos.2 (tsub_pos_of_lt hlt)
  have hosc : ∀ r ∈ Icc (0 : ℝ) (t - c : ℝ≥0), |sh W c r| ≤ η / 200 := fun r hr => by
    refine (hall (c + r.toNNReal) le_self_add ?_).1.le
    have : r.toNNReal ≤ t - c := Real.toNNReal_le_iff_le_coe.2 hr.2
    calc c + r.toNNReal ≤ c + (t - c) := by gcongr
      _ = t := add_tsub_cancel_of_le hct
  obtain ⟨a, haK, hae⟩ := (InteractingSLE.isMapOut_fwdMap hsc sh_zero hh.le).1.2.surjOn (show z - W c ∈ QuantumZipper.H by
    show 0 < (_ : ℂ).im
    simpa using (show 0 < z.im from hzH))
  have e : sh W c (t - c : ℝ≥0) = W t - W c := by rw [sh, Real.toNNReal_coe, add_tsub_cancel_of_le hct]
  have hae' : fwdMap (sh W c) (t - c : ℝ≥0) a = z - W t := by
    simp only [e] at hae
    push_cast at hae
    linear_combination hae
  have h3 := QuantumZipper.CoreArc.norm_fwdMap_sub_le_uniform hsc sh_zero hh hosc haK
  rw [hae'] at h3
  have hsq : Real.sqrt (t - c : ℝ≥0) ≤ η / 200 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [NNReal.coe_sub hct]; linarith
  have hna : ‖a‖ < η := by
    have h4 : a = -(z - W t - a) + (z - x) + ((x - W t : ℝ) : ℂ) := by push_cast; ring
    have h5 : ‖a‖ ≤ ‖z - W t - a‖ + ‖z - x‖ + |x - W t| := by
      conv_lhs => rw [h4]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
      rw [norm_neg]
    linarith
  obtain ⟨-, h6⟩ := hL.fwd hct (ζ := a + W c) (by
    show 0 < (_ : ℂ).im
    simpa using (show 0 < a.im from haK.1)) (by rw [add_sub_cancel_right]; exact haK.2)
  rw [add_sub_cancel_right, hae', sub_add_cancel] at h6
  have h7 := h1 (a + W c) (by
    show 0 ≤ (_ : ℂ).im
    simpa using (show 0 < a.im from haK.1).le) (by rw [dist_eq_norm, add_sub_cancel_right]; exact hna)
  rw [hL.tip, dist_eq_norm] at h7
  -- the global transition is near the identity
  have h8 := N29_1.radialInv_near_of_osc (W := shiftW w (σ c)) (c := σ t - σ c) (RadSew.continuous_shiftW hL.gen.cont _) hκ hκ2 e3
    (fun r hr => by
      have hr2 : r.toNNReal ≤ σ t - σ c := Real.toNNReal_le_iff_le_coe.2 hr.2
      have hm : σ c + r.toNNReal ∈ Icc (σ c) (σ t) := ⟨le_self_add, by
        calc σ c + r.toNNReal ≤ σ c + (σ t - σ c) := by gcongr
          _ = σ t := add_tsub_cancel_of_le (hL.clock.monotone hct)⟩
      obtain ⟨q, hq, he⟩ := intermediate_value_Icc hct hL.clockC.continuousOn hm
      have := (hall q hq.1 hq.2).2.1
      simp only [shiftW, add_zero]
      rw [← he]; exact this.le) (G t z) (hL.inD t hzH)
  rw [← h6] at h8
  have h9 : G t x - cis (w (σ t)) = -(G t z - G t x) + (-(G c (a + W c) - G t z)) + (G c (a + W c) - cis (w (σ c))) +
      (-(cis (w (σ t)) - cis (w (σ c)))) := by ring
  rw [h9]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans_lt ?_
  rw [norm_neg, norm_neg, norm_neg]
  linarith

end

end IGBlueprint.Lib.N66_2Fin
