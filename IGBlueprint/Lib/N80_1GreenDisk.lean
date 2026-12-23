import IGBlueprint.Lib.N80_1GreenUnique
import IGBlueprint.Lib.Koebe
import InteractingSLE.Frozen.Spec.IsConformalRadius

/-! The Green function of a domain given by a conformal map of the disk is the disk one. The boundary condition is asked at
finite frontier points only; the map has to extend to one arc of the circle, and this already pins the function. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Set Filter Metric Complex InnerProductSpace
open scoped Topology Real ComplexConjugate

namespace IGBlueprint.Lib.N80GreenDisk

/-- The properties asked of a Green kernel of `V`. -/
def IsGreen (V : Set ℂ) (G : ℂ → ℂ → ℝ) : Prop :=
  (∀ z ∈ V, HarmonicOnNhd (G z) (V \ {z}) ∧
    Tendsto (fun w => G z w + Real.log ‖w - z‖) (𝓝[≠] z)
      (𝓝 (Real.log (Classical.epsilon (InteractingSLE.IsConformalRadius V z)))) ∧
    ∀ w ∈ frontier V, Tendsto (G z) (𝓝[V] w) (𝓝 0)) ∧
  ∀ z w, z ∈ V → w ∈ V → z ≠ w → G z w = G w z

/-- The Green function of the disk. -/
noncomputable def g0 (a b : ℂ) : ℝ := Real.log (‖1 - a * conj b‖ / ‖a - b‖)

theorem den_ne {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 1 - a * conj b ≠ 0 := by
  intro h
  have h1 : a * conj b = 1 := (sub_eq_zero.1 h).symm
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_conj, norm_one] at h2
  have h3 := mul_le_of_le_one_right (norm_nonneg a) hb.le
  linarith

theorem g0_comm (a b : ℂ) : g0 a b = g0 b a := by
  unfold g0
  have h1 : ‖1 - a * conj b‖ = ‖1 - b * conj a‖ := by
    rw [← Complex.norm_conj, map_sub, map_one, map_mul, Complex.conj_conj, mul_comm]
  rw [h1, norm_sub_rev a b]

theorem normSq_diff (a b : ℂ) :
    ‖1 - a * conj b‖ ^ 2 - ‖a - b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  simp only [Complex.sq_norm, normSq_apply]
  simp
  ring

/-- The disk Green function tends to 0 at the circle. -/
theorem g0_tendsto {α : Type*} {l : Filter α} {a : ℂ} (ha : ‖a‖ < 1) {b : α → ℂ} (hb : ∀ᶠ x in l, ‖b x‖ < 1)
    (h1 : Tendsto (fun x => ‖b x‖) l (𝓝 1)) : Tendsto (fun x => g0 a (b x)) l (𝓝 0) := by
  have h2 : ∀ᶠ x in l, (1 - ‖a‖) / 2 ≤ ‖a - b x‖ := by
    have h3 : ∀ᶠ x in l, (1 + ‖a‖) / 2 < ‖b x‖ := h1.eventually_const_lt (by linarith)
    filter_upwards [h3] with x hx
    have := norm_sub_norm_le (b x) a
    rw [norm_sub_rev] at this
    linarith
  have hc : 0 < (1 - ‖a‖) / 2 := by linarith
  have h4 : Tendsto (fun x => (1 - ‖a‖ ^ 2) * (1 - ‖b x‖ ^ 2) / ‖a - b x‖ ^ 2) l (𝓝 0) := by
    have h5 : Tendsto (fun x => (1 - ‖a‖ ^ 2) * (1 - ‖b x‖ ^ 2) / ((1 - ‖a‖) / 2) ^ 2) l (𝓝 0) := by
      have h6 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.pow 2)).const_mul (1 - ‖a‖ ^ 2)
      rw [one_pow, sub_self, mul_zero] at h6
      have h7 := h6.div_const (((1 - ‖a‖) / 2) ^ 2)
      rwa [zero_div] at h7
    have ha2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    refine squeeze_zero' ?_ ?_ h5
    · filter_upwards [hb] with x hx
      have : 0 ≤ 1 - ‖b x‖ ^ 2 := by nlinarith [norm_nonneg (b x)]
      positivity
    · filter_upwards [hb, h2] with x hx hx2
      have : 0 ≤ 1 - ‖b x‖ ^ 2 := by nlinarith [norm_nonneg (b x)]
      exact div_le_div_of_nonneg_left (mul_nonneg ha2 this) (by positivity) (pow_le_pow_left₀ hc.le hx2 2)
  have h8 : Tendsto (fun x => Real.log (1 + (1 - ‖a‖ ^ 2) * (1 - ‖b x‖ ^ 2) / ‖a - b x‖ ^ 2) / 2) l (𝓝 0) := by
    have h9 := ((h4.const_add 1).log (by norm_num)).div_const 2
    rwa [add_zero, Real.log_one, zero_div] at h9
  refine h8.congr' ?_
  filter_upwards [hb, h2] with x hx hx2
  have hab : 0 < ‖a - b x‖ := lt_of_lt_of_le hc hx2
  have e : 1 + (1 - ‖a‖ ^ 2) * (1 - ‖b x‖ ^ 2) / ‖a - b x‖ ^ 2 = (‖1 - a * conj (b x)‖ / ‖a - b x‖) ^ 2 := by
    rw [← normSq_diff, div_pow]
    field_simp
    ring
  rw [e, Real.log_pow, g0]
  push_cast
  ring

/-- A harmonic function composed with a holomorphic one, locally. -/
theorem harmonicAt_comp {u : ℂ → ℝ} {T : ℂ → ℂ} {z : ℂ} (hu : HarmonicAt u (T z)) (hT : AnalyticAt ℂ T z) :
    HarmonicAt (fun v => u (T v)) z := by
  obtain ⟨e, he, h⟩ := Metric.isOpen_iff.1 (isOpen_setOf_harmonicAt (f := u)) (T z) hu
  obtain ⟨G, hG, hre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := u) (z := T z) (R := e) h
  have h1 : AnalyticAt ℂ (fun v => G (T v)) z := AnalyticAt.comp (g := G) (f := T) (hG _ (mem_ball_self he)) hT
  refine (harmonicAt_congr_nhds ?_).1 h1.harmonicAt_re
  filter_upwards [hT.continuousAt.preimage_mem_nhds (ball_mem_nhds _ he)] with v hv using hre hv

/-- Maximum principle: a harmonic function which is nearly nonpositive near the frontier is nonpositive. -/
theorem le_zero_of_frontier {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hb : Bornology.IsBounded D)
    (hne : D ≠ univ) {d : ℂ → ℝ} (hd : HarmonicOnNhd d D)
    (h0 : ∀ x ∈ frontier D, ∀ e > (0 : ℝ), ∀ᶠ y in 𝓝[D] x, d y < e) : ∀ x ∈ D, d x ≤ 0 := by
  intro x1 hx1
  by_contra hpos
  push Not at hpos
  set K := {x | x ∈ D ∧ d x1 ≤ d x} with hK
  have hKc : IsClosed K := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxD : x ∈ D := by
      by_contra h
      have hfr : x ∈ frontier D := by
        refine ⟨closure_mono (fun y hy => hy.1) hx, ?_⟩
        rwa [hD.interior_eq]
      have h1 := h0 x hfr (d x1) hpos
      rw [eventually_nhdsWithin_iff] at h1
      obtain ⟨y, hy, hyK⟩ := mem_closure_iff_nhds.1 hx _ h1
      exact absurd (hy hyK.1) (not_lt.2 hyK.2)
    refine ⟨hxD, ?_⟩
    have h1 : d x ∈ closure (Ici (d x1)) :=
      ContinuousWithinAt.mem_closure (hd x hxD).1.continuousAt.continuousWithinAt hx (fun y hy => hy.2)
    rwa [closure_Ici] at h1
  have hKb : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc (hb.subset fun y hy => hy.1)
  have hKd : ContinuousOn d K := fun y hy => (hd y hy.1).1.continuousAt.continuousWithinAt
  obtain ⟨x0, hx0, hmax⟩ := hKb.exists_isMaxOn ⟨x1, hx1, le_rfl⟩ hKd
  set M := d x0 with hM
  have hMpos : 0 < M := lt_of_lt_of_le hpos hx0.2
  have hle : ∀ y ∈ D, d y ≤ M := by
    intro y hy
    by_cases h : d x1 ≤ d y
    · exact hmax ⟨hy, h⟩
    · exact (not_le.1 h).le.trans hx0.2
  have hopen : IsOpen {y | y ∈ D ∧ d y = M} := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy, hyM⟩
    obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 hD y hy
    refine mem_of_superset (ball_mem_nhds y he) fun z hz => ⟨hsub hz, ?_⟩
    have h1 := N80GreenUnique.eq_of_le_centre (u := d) (x := y) (r := e) (hd.mono hsub) (fun w hw => by
      rw [hyM]
      exact hle w (hsub hw)) z hz
    rw [h1, hyM]
  have hsubD : D ⊆ {y | y ∈ D ∧ d y = M} := by
    refine hc.subset_of_closure_inter_subset hopen ⟨x0, hx0.1, hx0.1, rfl⟩ ?_
    rintro y ⟨hy, hyD⟩
    refine ⟨hyD, ?_⟩
    have h1 : d y ∈ closure ({M} : Set ℝ) :=
      ContinuousWithinAt.mem_closure (hd y hyD).1.continuousAt.continuousWithinAt hy (fun z hz => hz.2)
    simpa using h1
  obtain ⟨y, hy⟩ := nonempty_frontier_iff.2 ⟨⟨x1, hx1⟩, hne⟩
  have hne' : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy.1
  have h1 := h0 y hy M hMpos
  have h2 : ∀ᶠ z in 𝓝[D] y, False := by
    filter_upwards [h1, self_mem_nhdsWithin] with z hz hzD
    exact lt_irrefl M ((hsubD hzD).2 ▸ hz)
  obtain ⟨_, h3⟩ := h2.exists
  exact h3

/-- A point is removable for a harmonic function which is continuous there. -/
theorem harmonicAt_removable {u : ℂ → ℝ} {a : ℂ} {R : ℝ} (hR : 0 < R) (hu : HarmonicOnNhd u (ball a R \ {a}))
    (hca : ContinuousAt u a) : HarmonicAt u a := by
  set r : ℝ := R / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrR : r < R := by rw [hr_def]; linarith
  set v : ℂ → ℝ := fun y => u (a + y) with hv
  have hvh : ∀ y : ℂ, ‖y‖ < R → y ≠ 0 → HarmonicAt v y := by
    intro y hy hy0
    refine harmonicAt_comp (T := fun t => a + t) (hu _ ⟨?_, ?_⟩) (analyticAt_const.add analyticAt_id)
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hy
    · simpa using hy0
  have hv0 : ContinuousAt v 0 := by
    refine ContinuousAt.comp (g := u) (f := fun t => a + t) ?_ (continuous_const.add continuous_id).continuousAt
    simpa using hca
  have hvc : ContinuousOn v (closedBall 0 r) := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    by_cases h : y = 0
    · rw [h]; exact hv0.continuousWithinAt
    · exact (hvh y (lt_of_le_of_lt hy hrR) h).1.continuousAt.continuousWithinAt
  have hvs : ContinuousOn v (sphere 0 r) := hvc.mono sphere_subset_closedBall
  set P := N80GreenUnique.poissonInt r v with hP
  have hPh : HarmonicOnNhd P (ball 0 r) := N80GreenUnique.poissonInt_harmonic hr hvs
  -- the difference vanishes off the centre
  have key : ∀ d : ℂ → ℝ, (∀ y ∈ ball (0 : ℂ) r \ {0}, HarmonicAt d y) → ContinuousAt d 0 →
      (∀ ζ ∈ sphere (0 : ℂ) r, Tendsto d (𝓝[ball 0 r] ζ) (𝓝 0)) →
      (∀ y ∈ ball (0 : ℂ) r, |d y| ≤ 1 + |d 0| → True) → (∃ C, ∀ y ∈ ball (0 : ℂ) r, d y ≤ C) →
      ∀ x ∈ ball (0 : ℂ) r, x ≠ 0 → d x ≤ 0 := by
    rintro d hdh _ hdb _ ⟨C, hC⟩ x hx hx0
    have hxr : ‖x‖ < r := mem_ball_zero_iff.1 hx
    have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hL : 0 < Real.log r - Real.log ‖x‖ := sub_pos.2 (Real.log_lt_log hx0' hxr)
    have main : ∀ ε > (0 : ℝ), d x ≤ ε * (Real.log r - Real.log ‖x‖) := by
      intro ε hε
      set δ : ℝ := min (‖x‖ / 2) (r * Real.exp (-(|C| + 1) / ε)) with hδdef
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      have hδx : δ < ‖x‖ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      set D : Set ℂ := {y | δ < ‖y‖ ∧ ‖y‖ < r} with hD
      have hDo : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
      have hDc : IsPreconnected D := by
        -- the annulus is the image of a rectangle
        have h1 : D = (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioo δ r ×ˢ univ) := by
          ext y
          constructor
          · intro hy
            exact ⟨(‖y‖, arg y), ⟨hy, mem_univ _⟩, by simp [circleMap, norm_mul_exp_arg_mul_I]⟩
          · rintro ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
            have hs0 : 0 < s := hδ.trans hs.1
            have h2 : ‖circleMap 0 s t‖ = s := by rw [norm_circleMap_zero, abs_of_pos hs0]
            change δ < ‖circleMap 0 s t‖ ∧ ‖circleMap 0 s t‖ < r
            rw [h2]
            exact hs
        rw [h1]
        refine ((convex_Ioo δ r).isPreconnected.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
        unfold circleMap
        fun_prop
      have hDb : Bornology.IsBounded D :=
        (Metric.isBounded_ball (x := (0 : ℂ)) (r := r)).subset fun y hy => mem_ball_zero_iff.2 hy.2
      have hDne : D ≠ univ := by
        intro h
        have h1 : (0 : ℂ) ∈ D := h ▸ mem_univ _
        have h2 := h1.1
        rw [norm_zero] at h2
        exact lt_irrefl _ (hδ.trans h2)
      set e : ℂ → ℝ := fun y => d y + ε * (Real.log ‖y‖ - Real.log r) with he
      have heh : HarmonicOnNhd e D := by
        intro y hy
        have hy0 : y ≠ 0 := norm_pos_iff.1 (hδ.trans hy.1)
        have h1 : HarmonicAt d y := hdh y ⟨mem_ball_zero_iff.2 hy.2, hy0⟩
        have h2 : HarmonicAt (fun t : ℂ => Real.log ‖t‖) y :=
          AnalyticAt.harmonicAt_log_norm (f := fun t : ℂ => t) analyticAt_id hy0
        have h3 : HarmonicAt (fun t : ℂ => Real.log ‖t‖ - Real.log r) y := h2.sub (harmonicAt_const _)
        exact h1.add (h3.const_smul (c := ε))
      have h5 := le_zero_of_frontier hDo hDc hDb hDne heh (fun y hy η hη => ?_) x ⟨hδx, hxr⟩
      · have : e x = d x + ε * (Real.log ‖x‖ - Real.log r) := rfl
        rw [this] at h5
        linarith
      · have hcl : δ ≤ ‖y‖ ∧ ‖y‖ ≤ r := by
          have h6 : closure D ⊆ {t : ℂ | δ ≤ ‖t‖ ∧ ‖t‖ ≤ r} :=
            closure_minimal (fun t ht => ⟨ht.1.le, ht.2.le⟩)
              ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
          exact h6 hy.1
        have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hδ hcl.1
        have hlog : ContinuousAt (fun t : ℂ => ε * (Real.log ‖t‖ - Real.log r)) y :=
          ((continuous_norm.continuousAt.log hy0.ne').sub continuousAt_const).const_mul ε
        have hny : y ∉ D := fun h => hy.2 (by rwa [hDo.interior_eq])
        rcases hcl.2.lt_or_eq with h | h
        · -- the inner circle
          have hyδ : ‖y‖ = δ := by
            rcases hcl.1.lt_or_eq with h' | h'
            · exact absurd ⟨h', h⟩ hny
            · exact h'.symm
          have hey : HarmonicAt d y := hdh y ⟨mem_ball_zero_iff.2 h, norm_pos_iff.1 hy0⟩
          have h7 : ContinuousAt e y := hey.1.continuousAt.add hlog
          have h8 : e y < η := by
            have h9 : d y ≤ C := hC y (mem_ball_zero_iff.2 h)
            have h10 : Real.log δ - Real.log r ≤ -(|C| + 1) / ε := by
              have h11 := Real.log_le_log hδ (min_le_right _ _ : δ ≤ r * Real.exp (-(|C| + 1) / ε))
              rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp] at h11
              linarith
            have h12 := mul_le_mul_of_nonneg_left h10 hε.le
            rw [mul_div_cancel₀ _ hε.ne'] at h12
            have h13 := le_abs_self C
            have : e y = d y + ε * (Real.log ‖y‖ - Real.log r) := rfl
            rw [this, hyδ]
            linarith
          exact (h7.eventually_lt_const h8).filter_mono nhdsWithin_le_nhds
        · -- the outer circle
          have h7 : Tendsto e (𝓝[D] y) (𝓝 (0 + ε * (Real.log ‖y‖ - Real.log r))) :=
            ((hdb y (mem_sphere_zero_iff_norm.2 h)).mono_left
              (nhdsWithin_mono _ fun t ht => mem_ball_zero_iff.2 ht.2)).add (hlog.tendsto.mono_left nhdsWithin_le_nhds)
          rw [h, sub_self, mul_zero, add_zero] at h7
          exact h7.eventually_lt_const hη
    by_contra h
    push Not at h
    have h1 := main (d x / (2 * (Real.log r - Real.log ‖x‖))) (by positivity)
    have h2 : d x / (2 * (Real.log r - Real.log ‖x‖)) * (Real.log r - Real.log ‖x‖) = d x / 2 := by
      field_simp
    rw [h2] at h1
    linarith
  -- apply to the difference of v and its Poisson integral
  have hPb : ∀ ζ ∈ sphere (0 : ℂ) r, Tendsto (fun y => v y - P y) (𝓝[ball 0 r] ζ) (𝓝 0) := by
    intro ζ hζ
    have h1 : Tendsto v (𝓝[ball 0 r] ζ) (𝓝 (v ζ)) :=
      ((hvc ζ (sphere_subset_closedBall hζ)).mono ball_subset_closedBall)
    have h2 := h1.sub (N80GreenUnique.poissonInt_tendsto hr hvs hζ)
    rwa [sub_self] at h2
  have hbd : ∃ C, ∀ y ∈ ball (0 : ℂ) r, |v y - P y| ≤ C := by
    have hext : ContinuousOn (fun y => if ‖y‖ < r then v y - P y else 0) (closedBall 0 r) := by
      intro y hy
      rw [mem_closedBall_zero_iff] at hy
      rcases hy.lt_or_eq with h | h
      · have h1 : (fun t => v t - P t) =ᶠ[𝓝 y] fun t => if ‖t‖ < r then v t - P t else 0 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with t ht
          exact (if_pos ht).symm
        have h2 : ContinuousAt v y := (hvc.continuousAt (mem_of_superset
          ((isOpen_lt continuous_norm continuous_const).mem_nhds h) fun t ht => mem_closedBall_zero_iff.2 (le_of_lt ht)))
        exact ((h2.sub (hPh y (mem_ball_zero_iff.2 h)).1.continuousAt).congr h1).continuousWithinAt
      · have h1 := hPb y (mem_sphere_zero_iff_norm.2 h)
        rw [ContinuousWithinAt, if_neg (by rw [h]; exact lt_irrefl r), Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨η, hη, h2⟩ := Metric.tendsto_nhdsWithin_nhds.1 h1 ε hε
        refine ⟨η, hη, fun t _ ht => ?_⟩
        split_ifs with h3
        · exact h2 (mem_ball_zero_iff.2 h3) ht
        · simpa using hε
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hext
    refine ⟨C, fun y hy => ?_⟩
    have h1 := hC y (ball_subset_closedBall hy)
    rwa [if_pos (mem_ball_zero_iff.1 hy), Real.norm_eq_abs] at h1
  obtain ⟨C, hC⟩ := hbd
  have hdh : ∀ y ∈ ball (0 : ℂ) r \ {0}, HarmonicAt (fun y => v y - P y) y := fun y hy =>
    (hvh y ((mem_ball_zero_iff.1 hy.1).trans hrR) hy.2).sub (hPh y hy.1)
  have hdc : ContinuousAt (fun y => v y - P y) 0 := hv0.sub (hPh 0 (mem_ball_self hr)).1.continuousAt
  have hz : ∀ x ∈ ball (0 : ℂ) r, x ≠ 0 → v x = P x := by
    intro x hx hx0
    have h1 := key (fun y => v y - P y) hdh hdc hPb (fun _ _ _ => trivial)
      ⟨C, fun y hy => le_trans (le_abs_self _) (hC y hy)⟩ x hx hx0
    have h2 := key (fun y => -(v y - P y)) (fun y hy => (hdh y hy).neg) hdc.neg (fun ζ hζ => by
      have h := (hPb ζ hζ).neg
      rwa [neg_zero] at h) (fun _ _ _ => trivial)
      ⟨C, fun y hy => le_trans (neg_le_abs _) (hC y hy)⟩ x hx hx0
    linarith
  have h0 : v 0 = P 0 := by
    have h1 : Tendsto (fun y => v y - P y) (𝓝[≠] (0 : ℂ)) (𝓝 (v 0 - P 0)) := hdc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun y => v y - P y) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr)] with y hy hyr
      exact (sub_eq_zero.2 (hz y hyr hy)).symm
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)
  have hva : HarmonicAt v 0 := by
    refine (harmonicAt_congr_nhds ?_).2 (hPh 0 (mem_ball_self hr))
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with y hy
    by_cases h : y = 0
    · rw [h]; exact h0
    · exact hz y hy h
  have h1 : HarmonicAt (fun t => v (t - a)) a := by
    refine harmonicAt_comp (T := fun t => t - a) ?_ (analyticAt_id.sub analyticAt_const)
    simpa using hva
  have e : (fun t => v (t - a)) = u := by
    funext t
    simp [hv]
  rwa [e] at h1

/-- Disk automorphism taking 0 to `a`. -/
noncomputable def mob (a x : ℂ) : ℂ := (x + a) / (1 + conj a * x)

theorem mob_den {a x : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) : 1 + conj a * x ≠ 0 := by
  have h := den_ne (a := -x) (b := a) (by rwa [norm_neg]) ha
  intro h0
  apply h
  linear_combination h0

theorem mob_mem {a x : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) : ‖mob a x‖ < 1 := by
  have h1 := normSq_diff (-x) a
  have h2 : ‖1 - -x * conj a‖ = ‖1 + conj a * x‖ := by
    congr 1; ring
  have h3 : ‖-x - a‖ = ‖x + a‖ := by
    rw [← norm_neg]; congr 1; ring
  rw [h2, h3, norm_neg] at h1
  have h4 : 0 < (1 - ‖x‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
    have : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    have : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
    apply mul_pos <;> linarith
  have h5 : 0 < ‖1 + conj a * x‖ := norm_pos_iff.2 (mob_den ha hx)
  unfold mob
  rw [norm_div, div_lt_one h5]
  nlinarith [norm_nonneg (x + a)]

theorem mob_neg_mob {a x : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) : mob (-a) (mob a x) = x := by
  have h1 := mob_den ha hx
  have h2 : 1 - a * conj a ≠ 0 := den_ne ha ha
  have h1' : 1 + x * conj a ≠ 0 := by rwa [mul_comm]
  unfold mob
  rw [map_neg]
  have h3 : 1 + -conj a * ((x + a) / (1 + conj a * x)) = (1 - a * conj a) / (1 + conj a * x) := by
    field_simp
    ring
  have h4 : (x + a) / (1 + conj a * x) + -a = x * (1 - a * conj a) / (1 + conj a * x) := by
    field_simp
    ring
  rw [h3, h4, div_eq_iff (div_ne_zero h2 h1), mul_div_assoc]

theorem mob_hasDerivAt {a : ℂ} : HasDerivAt (mob a) (1 - a * conj a) 0 := by
  have h := ((hasDerivAt_id' (0 : ℂ)).add_const a).div (((hasDerivAt_id' (0 : ℂ)).const_mul (conj a)).const_add 1)
    (by simp)
  have e : (1 - a * conj a) = (1 * (1 + conj a * 0) - (0 + a) * (conj a * 1)) / (1 + conj a * 0) ^ 2 := by
    simp
  rw [e]
  exact h

theorem mob_diff {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (mob a) (ball 0 1) := by
  refine DifferentiableOn.fun_div ((differentiable_id.add_const a).differentiableOn)
    ((differentiable_id.const_mul (conj a)).const_add 1).differentiableOn fun x hx => ?_
  exact mob_den ha (mem_ball_zero_iff.1 hx)

section
variable {φ : ℂ → ℂ} {V : Set ℂ}

theorem open_map (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hi : InjOn φ (ball 0 1)) :
    ∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (φ '' s) := by
  rcases (hφ.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | h
  · have h1 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
    have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have h3 := hi h1 h2 ((hc _ h1).trans (hc _ h2).symm)
    norm_num at h3
  · exact h

/-- The inverse of a conformal map of the disk. -/
theorem inverse (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hb : BijOn φ (ball 0 1) V) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ V ∧ MapsTo ψ V (ball 0 1) ∧ (∀ w ∈ V, φ (ψ w) = w) ∧
      (∀ a ∈ ball (0 : ℂ) 1, ψ (φ a) = a) ∧ IsOpen V := by
  have hop := open_map hφ hb.injOn
  have hV : IsOpen V := by
    rw [← hb.image_eq]; exact hop _ subset_rfl isOpen_ball
  set ψ := Function.invFunOn φ (ball 0 1) with hψ
  have hm : MapsTo ψ V (ball 0 1) := by
    rw [← hb.image_eq]; exact fun w hw => Function.invFunOn_mem hw
  have hr : ∀ w ∈ V, φ (ψ w) = w := by
    rw [← hb.image_eq]; exact fun w hw => Function.invFunOn_eq hw
  have hl : ∀ a ∈ ball (0 : ℂ) 1, ψ (φ a) = a := fun a ha => hb.injOn.leftInvOn_invFunOn ha
  have hc : ∀ w ∈ V, ContinuousAt ψ w := by
    intro w hw s hs
    obtain ⟨o, hos, ho, hwo⟩ := _root_.mem_nhds_iff.1 hs
    have h1 : IsOpen (φ '' (o ∩ ball 0 1)) := hop _ inter_subset_right (ho.inter isOpen_ball)
    have h2 : w ∈ φ '' (o ∩ ball 0 1) := ⟨ψ w, ⟨hwo, hm hw⟩, hr w hw⟩
    rw [mem_map]
    refine mem_of_superset (h1.mem_nhds h2) ?_
    rintro y ⟨x, hx, rfl⟩
    rw [mem_preimage, hl x hx.2]
    exact hos hx.1
  refine ⟨ψ, fun w hw => ?_, hm, hr, hl, hV⟩
  have h1 : HasDerivAt φ (deriv φ (ψ w)) (ψ w) :=
    ((hφ _ (hm hw)).differentiableAt (isOpen_ball.mem_nhds (hm hw))).hasDerivAt
  have h2 := HasDerivAt.of_local_left_inverse (hc w hw) h1 (IGBlueprint.Lib.Koebe.deriv_ne_zero hφ hb.injOn (hm hw))
    (by filter_upwards [hV.mem_nhds hw] with y hy using hr y hy)
  exact h2.differentiableAt.differentiableWithinAt

/-- The conformal radius of `V` at `φ a`. -/
theorem radius (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hb : BijOn φ (ball 0 1) V) {a : ℂ} (ha : ‖a‖ < 1) :
    Classical.epsilon (InteractingSLE.IsConformalRadius V (φ a)) = ‖deriv φ a‖ * (1 - ‖a‖ ^ 2) := by
  have ham : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha
  have hna : ‖-a‖ < 1 := by rwa [norm_neg]
  have hmm : ∀ c : ℂ, ‖c‖ < 1 → MapsTo (mob c) (ball 0 1) (ball 0 1) := fun c hc x hx =>
    mem_ball_zero_iff.2 (mob_mem hc (mem_ball_zero_iff.1 hx))
  set F := fun x => φ (mob a x) with hF
  have hFd : DifferentiableOn ℂ F (ball 0 1) := hφ.comp (mob_diff ha) (hmm a ha)
  have hMbij : BijOn (mob a) (ball 0 1) (ball 0 1) := by
    refine InvOn.bijOn (f' := mob (-a)) ⟨fun x hx => mob_neg_mob ha (mem_ball_zero_iff.1 hx), fun x hx => ?_⟩
      (hmm a ha) (hmm _ hna)
    have h := mob_neg_mob hna (mem_ball_zero_iff.1 hx)
    rwa [neg_neg] at h
  have hFb : BijOn F (ball 0 1) V := hb.comp hMbij
  have hM0 : mob a 0 = a := by simp [mob]
  have hF0 : F 0 = φ a := by simp only [hF, hM0]
  have hFder : deriv F 0 = deriv φ a * (1 - a * conj a) := by
    have h1 : HasDerivAt φ (deriv φ a) (mob a 0) := by
      rw [hM0]
      exact ((hφ _ ham).differentiableAt (isOpen_ball.mem_nhds ham)).hasDerivAt
    exact (h1.comp 0 mob_hasDerivAt).deriv
  have hnorm : ‖1 - a * conj a‖ = 1 - ‖a‖ ^ 2 := by
    rw [Complex.mul_conj', ← ofReal_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg]
    have : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha.le
    linarith
  have hex : InteractingSLE.IsConformalRadius V (φ a) (‖deriv φ a‖ * (1 - ‖a‖ ^ 2)) :=
    ⟨F, hFd, hFb, hF0, by rw [hFder, norm_mul, hnorm]⟩
  have huniq : ∀ r s, InteractingSLE.IsConformalRadius V (φ a) r → InteractingSLE.IsConformalRadius V (φ a) s →
      r ≤ s := by
    rintro r s ⟨f1, d1, b1, z1, n1⟩ ⟨f2, d2, b2, z2, n2⟩
    obtain ⟨ψ2, hψd, hψm, hψr, hψl, hVo⟩ := inverse d2 b2
    have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
    have hψ0 : ψ2 (φ a) = 0 := by
      have h := hψl 0 h00
      rwa [z2] at h
    set g := fun x => ψ2 (f1 x) with hg
    have hgd : DifferentiableOn ℂ g (ball 0 1) := hψd.comp d1 b1.mapsTo
    have hg0 : g 0 = 0 := by rw [hg]; simp only [z1, hψ0]
    have h1 : ‖deriv g 0‖ ≤ 1 := by
      refine Complex.norm_deriv_le_one_of_mapsTo_ball hgd (fun x hx => ?_) one_pos
      rw [hg0]
      exact ball_subset_closedBall (hψm (b1.mapsTo hx))
    have h2 : f1 =ᶠ[𝓝 (0 : ℂ)] fun x => f2 (g x) := by
      filter_upwards [isOpen_ball.mem_nhds h00] with x hx using (hψr _ (b1.mapsTo hx)).symm
    have h3 : HasDerivAt g (deriv g 0) 0 := ((hgd 0 h00).differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    have h4 : HasDerivAt f2 (deriv f2 0) (g 0) := by
      rw [hg0]
      exact ((d2 0 h00).differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    have h5 : deriv f1 0 = deriv f2 0 * deriv g 0 := by
      rw [h2.deriv_eq]
      exact (h4.comp 0 h3).deriv
    rw [← n1, ← n2, h5, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  have h := Classical.epsilon_spec (p := InteractingSLE.IsConformalRadius V (φ a)) ⟨_, hex⟩
  exact le_antisymm (huniq _ _ h hex) (huniq _ _ hex h)

/-- Every Green kernel of `V` is the disk one in the chart, and there is one. -/
theorem green_eq (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hb : BijOn φ (ball 0 1) V) {ζ0 : ℂ} (hζ : ‖ζ0‖ = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (harc : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖ζ - ζ0‖ < δ → ∃ w, Tendsto φ (𝓝[ball 0 1] ζ) (𝓝 w)) :
    ∀ a ∈ ball (0 : ℂ) 1, ∀ b ∈ ball (0 : ℂ) 1, a ≠ b →
      Classical.epsilon (IsGreen V) (φ a) (φ b) = g0 a b := by
  obtain ⟨ψ, hψd, hψm, hψr, hψl, hVo⟩ := inverse hφ hb
  have hψc : ContinuousOn ψ V := hψd.continuousOn
  -- near the frontier the chart goes to the circle
  have hfr : ∀ w0 ∈ frontier V, Tendsto (fun w => ‖ψ w‖) (𝓝[V] w0) (𝓝 1) := by
    intro w0 hw0
    have hw0V : w0 ∉ V := fun h => hw0.2 (by rwa [hVo.interior_eq])
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hK : IsCompact (φ '' closedBall 0 (1 - min ε (1 / 2))) := by
      refine (isCompact_closedBall _ _).image_of_continuousOn (hφ.continuousOn.mono ?_)
      exact closedBall_subset_ball (by
        have : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
        linarith)
    have hw0K : w0 ∉ φ '' closedBall 0 (1 - min ε (1 / 2)) := by
      rintro ⟨x, hx, rfl⟩
      refine hw0V (hb.mapsTo (closedBall_subset_ball ?_ hx))
      have : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
      linarith
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hw0K)]
      with w hw hwK
    have h1 : ‖ψ w‖ < 1 := mem_ball_zero_iff.1 (hψm hw)
    have h2 : 1 - min ε (1 / 2) < ‖ψ w‖ := by
      by_contra h
      exact hwK ⟨ψ w, mem_closedBall_zero_iff.2 (not_lt.1 h), hψr w hw⟩
    have h3 := min_le_left ε (1 / 2)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- the slope of the chart
  have hslope : ∀ a ∈ ball (0 : ℂ) 1, Tendsto (fun b => Real.log ‖φ b - φ a‖ + g0 a b) (𝓝[≠] a)
      (𝓝 (Real.log (‖deriv φ a‖ * (1 - ‖a‖ ^ 2)))) := by
    intro a ha
    have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
    have hd : HasDerivAt φ (deriv φ a) a := ((hφ _ ha).differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
    have hd0 : deriv φ a ≠ 0 := IGBlueprint.Lib.Koebe.deriv_ne_zero hφ hb.injOn ha
    have h1 : Tendsto (fun b => ‖slope φ a b‖) (𝓝[≠] a) (𝓝 ‖deriv φ a‖) := hd.tendsto_slope.norm
    have h2 : Tendsto (fun b => ‖1 - a * conj b‖) (𝓝[≠] a) (𝓝 (1 - ‖a‖ ^ 2)) := by
      have h3 : Continuous fun b : ℂ => ‖1 - a * conj b‖ :=
        (continuous_const.sub (continuous_const.mul continuous_conj)).norm
      have h4 := h3.tendsto a
      have e : ‖1 - a * conj a‖ = 1 - ‖a‖ ^ 2 := by
        rw [Complex.mul_conj', ← ofReal_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg]
        have : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha'.le
        linarith
      rw [e] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have hpos : 0 < 1 - ‖a‖ ^ 2 := by
      have : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
      linarith
    have h5 := (h1.mul h2).log (mul_pos (norm_pos_iff.2 hd0) hpos).ne'
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ha)] with b hb' hbm
    have hba : b - a ≠ 0 := sub_ne_zero.2 hb'
    have hφne : φ b - φ a ≠ 0 := sub_ne_zero.2 fun h => hb' (hb.injOn hbm ha h)
    have hden := den_ne ha' (mem_ball_zero_iff.1 hbm)
    have hab : ‖a - b‖ ≠ 0 := by
      rw [norm_sub_rev]; exact norm_ne_zero_iff.2 hba
    rw [g0, ← Real.log_mul (norm_ne_zero_iff.2 hφne) (div_ne_zero (norm_ne_zero_iff.2 hden) hab)]
    congr 1
    rw [slope_def_field, norm_div, norm_sub_rev b a]
    ring
  have hne : ∀ z ∈ V, ∀ᶠ w in 𝓝[≠] z, w ∈ V ∧ ψ w ≠ ψ z := by
    intro z hz
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hz)] with w hw hwV
    refine ⟨hwV, fun h => hw ?_⟩
    have h1 := congrArg φ h
    rwa [hψr w hwV, hψr z hz] at h1
  -- the disk function is a Green kernel
  have hex : IsGreen V (fun z w => g0 (ψ z) (ψ w)) := by
    constructor
    · intro z hz
      have ha : ‖ψ z‖ < 1 := mem_ball_zero_iff.1 (hψm hz)
      refine ⟨fun w hw => ?_, ?_, fun w0 hw0 => ?_⟩
      · have hwV := hw.1
        have hwz : w ≠ z := hw.2
        have hψa : AnalyticAt ℂ ψ w := hψd.analyticAt (hVo.mem_nhds hwV)
        have hb1 : ‖ψ w‖ < 1 := mem_ball_zero_iff.1 (hψm hwV)
        have hab : ψ z - ψ w ≠ 0 := by
          refine sub_ne_zero.2 fun h => hwz ?_
          have h1 := congrArg φ h
          rw [hψr w hwV, hψr z hz] at h1
          exact h1.symm
        have h1 : HarmonicAt (fun v => Real.log ‖1 - conj (ψ z) * ψ v‖) w := by
          refine AnalyticAt.harmonicAt_log_norm (analyticAt_const.sub (analyticAt_const.mul hψa)) ?_
          have h := den_ne (a := ψ w) (b := ψ z) hb1 ha
          rwa [mul_comm] at h
        have h2 : HarmonicAt (fun v => Real.log ‖ψ z - ψ v‖) w :=
          AnalyticAt.harmonicAt_log_norm (analyticAt_const.sub hψa) hab
        refine (harmonicAt_congr_nhds ?_).1 (h1.sub h2)
        have h3 : ∀ᶠ v in 𝓝 w, v ∈ V ∧ ψ z - ψ v ≠ 0 :=
          Filter.Eventually.and (hVo.mem_nhds hwV)
            ((continuousAt_const.sub hψa.continuousAt).eventually_ne hab)
        filter_upwards [h3] with v hv
        have hbv : ‖ψ v‖ < 1 := mem_ball_zero_iff.1 (hψm hv.1)
        have e : ‖1 - conj (ψ z) * ψ v‖ = ‖1 - ψ z * conj (ψ v)‖ := by
          rw [← Complex.norm_conj, map_sub, map_one, map_mul, Complex.conj_conj]
        rw [Pi.sub_apply, g0, e, Real.log_div (norm_ne_zero_iff.2 (den_ne ha hbv)) (norm_ne_zero_iff.2 hv.2)]
      · have h1 : Tendsto ψ (𝓝[≠] z) (𝓝[≠] (ψ z)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, (hne z hz).mono fun w hw => hw.2⟩
          exact ((hψc.continuousAt (hVo.mem_nhds hz)).tendsto).mono_left nhdsWithin_le_nhds
        have h2 := (hslope (ψ z) (hψm hz)).comp h1
        have e : Classical.epsilon (InteractingSLE.IsConformalRadius V z) = ‖deriv φ (ψ z)‖ * (1 - ‖ψ z‖ ^ 2) := by
          have h := radius hφ hb ha
          rwa [hψr z hz] at h
        rw [e]
        refine h2.congr' ((hne z hz).mono fun w hw => ?_)
        rw [Function.comp_apply, hψr w hw.1, hψr z hz, add_comm]
      · refine g0_tendsto ha ?_ (hfr w0 hw0)
        filter_upwards [self_mem_nhdsWithin] with w hw using mem_ball_zero_iff.1 (hψm hw)
    · intro z w _ _ _
      exact g0_comm _ _
  -- uniqueness
  set G := Classical.epsilon (IsGreen V) with hGdef
  have hG : IsGreen V G := Classical.epsilon_spec ⟨_, hex⟩
  set h : ℂ → ℂ → ℝ := fun a b => if a = b then 0 else G (φ a) (φ b) - g0 a b with hh
  have hφne : ∀ a ∈ ball (0 : ℂ) 1, ∀ b ∈ ball (0 : ℂ) 1, a ≠ b → φ a ≠ φ b := fun a ha b hb' hab e =>
    hab (hb.injOn ha hb' e)
  have hsym : ∀ a ∈ ball (0 : ℂ) 1, ∀ b ∈ ball (0 : ℂ) 1, h a b = h b a := by
    intro a ha b hb'
    by_cases hab : a = b
    · rw [hab]
    · simp only [hh, if_neg hab, if_neg (Ne.symm hab)]
      rw [hG.2 _ _ (hb.mapsTo ha) (hb.mapsTo hb') (hφne a ha b hb' hab), g0_comm]
  have hharm : ∀ a ∈ ball (0 : ℂ) 1, HarmonicOnNhd (h a) (ball 0 1) := by
    intro a ha
    have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
    have hoff : ∀ b ∈ ball (0 : ℂ) 1, b ≠ a → HarmonicAt (h a) b := by
      intro b hb' hba
      have hφa : AnalyticAt ℂ φ b := hφ.analyticAt (isOpen_ball.mem_nhds hb')
      have h1 : HarmonicAt (fun v => G (φ a) (φ v)) b := by
        refine harmonicAt_comp (T := φ) ?_ hφa
        exact (hG.1 _ (hb.mapsTo ha)).1 _ ⟨hb.mapsTo hb', (hφne b hb' a ha hba)⟩
      have h2 : HarmonicAt (fun v => (fun z w => g0 (ψ z) (ψ w)) (φ a) (φ v)) b := by
        refine harmonicAt_comp (T := φ) (u := fun w => g0 (ψ (φ a)) (ψ w)) ?_ hφa
        exact (hex.1 _ (hb.mapsTo ha)).1 _ ⟨hb.mapsTo hb', (hφne b hb' a ha hba)⟩
      refine (harmonicAt_congr_nhds ?_).1 (h1.sub h2)
      filter_upwards [isOpen_ball.mem_nhds hb', isOpen_ne.mem_nhds hba] with v hv hva
      simp only [Pi.sub_apply, hh, if_neg (Ne.symm hva), hψl a ha, hψl v hv]
    intro b hb'
    by_cases hba : b = a
    swap
    · exact hoff b hb' hba
    rw [hba]
    refine harmonicAt_removable (R := 1 - ‖a‖) (by linarith) (fun v hv => ?_) ?_
    · refine hoff v (mem_ball_zero_iff.2 ?_) hv.2
      have h1 := hv.1
      rw [mem_ball, dist_eq_norm] at h1
      have h2 := norm_le_insert' v a
      linarith
    · have h1 : Tendsto φ (𝓝[≠] a) (𝓝[≠] (φ a)) := by
        refine tendsto_nhdsWithin_iff.2
          ⟨(hφ.continuousOn.continuousAt (isOpen_ball.mem_nhds ha)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ha)] with v hv hvm
        exact hφne v hvm a ha hv
      have h2 := ((hG.1 _ (hb.mapsTo ha)).2.1.comp h1).sub (hslope a ha)
      rw [radius hφ hb ha', sub_self] at h2
      have h3 : Tendsto (h a) (𝓝[≠] a) (𝓝 0) := by
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        simp only [Function.comp_apply, hh, if_neg (Ne.symm hv)]
        ring
      have h4 : h a a = 0 := by simp only [hh, if_true]
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, h4]
      exact h3
  have hdiag : ∀ a ∈ ball (0 : ℂ) 1, h a a = 0 := fun a _ => by simp only [hh, if_true]
  have harc' : ∀ a ∈ ball (0 : ℂ) 1, ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖ζ - ζ0‖ < δ →
      Tendsto (h a) (𝓝[ball 0 1] ζ) (𝓝 0) := by
    intro a ha ζ hζ1 hζ2
    have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
    obtain ⟨w, hw⟩ := harc ζ hζ1 hζ2
    have hne0 : (𝓝[ball (0 : ℂ) 1] ζ).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hζ1]
    have hbm : ∀ᶠ b in 𝓝[ball (0 : ℂ) 1] ζ, b ∈ ball (0 : ℂ) 1 := self_mem_nhdsWithin
    have hwcl : w ∈ closure V := mem_closure_of_tendsto hw (hbm.mono fun b hb' => hb.mapsTo hb')
    have hwV : w ∉ V := by
      intro h
      have h1 : Tendsto (fun b => ψ (φ b)) (𝓝[ball 0 1] ζ) (𝓝 (ψ w)) :=
        (hψc.continuousAt (hVo.mem_nhds h)).tendsto.comp hw
      have h2 : Tendsto (fun b : ℂ => b) (𝓝[ball 0 1] ζ) (𝓝 (ψ w)) :=
        h1.congr' (hbm.mono fun b hb' => hψl b hb')
      have h3 := tendsto_nhds_unique h2 (tendsto_id.mono_left nhdsWithin_le_nhds)
      have h4 := mem_ball_zero_iff.1 (hψm h)
      rw [h3, hζ1] at h4
      exact lt_irrefl _ h4
    have hwfr : w ∈ frontier V := ⟨hwcl, by rwa [hVo.interior_eq]⟩
    have hw' : Tendsto φ (𝓝[ball 0 1] ζ) (𝓝[V] w) :=
      tendsto_nhdsWithin_iff.2 ⟨hw, hbm.mono fun b hb' => hb.mapsTo hb'⟩
    have h1 := ((hG.1 _ (hb.mapsTo ha)).2.2 w hwfr).comp hw'
    have h2 : Tendsto (g0 a) (𝓝[ball 0 1] ζ) (𝓝 0) := by
      refine g0_tendsto ha' (b := fun b => b) (hbm.mono fun b hb' => mem_ball_zero_iff.1 hb') ?_
      rw [← hζ1]
      exact continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    refine h3.congr' ?_
    have h4 : ∀ᶠ b in 𝓝[ball (0 : ℂ) 1] ζ, b ≠ a := by
      refine mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds fun h => ?_)
      rw [h] at hζ1
      rw [hζ1] at ha'
      exact lt_irrefl _ ha'
    filter_upwards [h4] with b hb'
    simp only [Function.comp_apply, hh, if_neg (Ne.symm hb')]
  intro a ha b hb' hab
  have h0 := N80GreenUnique.symm_harm_zero h hsym hharm hdiag hζ hδ harc' a ha b hb'
  simp only [hh, if_neg hab] at h0
  linarith
end

end IGBlueprint.Lib.N80GreenDisk

#print axioms IGBlueprint.Lib.N80GreenDisk.green_eq
