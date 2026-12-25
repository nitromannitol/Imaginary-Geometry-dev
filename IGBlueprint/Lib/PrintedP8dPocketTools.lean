import Mathlib

/-! # Persistence into a pocket: three facts about holomorphic functions

A continuous function which is holomorphic off the real line is holomorphic. A function into the
punctured disk with boundary values on the circle along the diameter extends by reflection to a
univalent function on the whole disk without zeros. A harmonic measure barrier in a half disk. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate Interval

namespace IGBlueprint.PrintedIV.P8d

/-- The boundary integral of a rectangle. -/
private def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • ∫ y : ℝ in z.im..w.im, f (z.re + y * I)

private theorem rectInt_off {f : ℂ → ℂ} {z w : ℂ}
    (hc : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hd : ∀ x ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im),
      DifferentiableAt ℂ f x) : rectInt f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f z w ∅ countable_empty hc
    fun x hx => hd x hx.1

/-- A continuous function on a disk which is holomorphic off the real line is holomorphic. -/
theorem differentiableOn_of_off_real {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hc : ContinuousOn f (ball c R))
    (hd : ∀ z ∈ ball c R, z.im ≠ 0 → DifferentiableAt ℂ f z) : DifferentiableOn ℂ f (ball c R) := by
  refine ((Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).1
    ⟨fun z w hzw => ?_, hc⟩)
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  change rectInt f z w = 0
  have hsub : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ ball c R := hzw
  have key : ∀ z' w' : ℂ, [[z'.re, w'.re]] ×ℂ [[z'.im, w'.im]] ⊆ ball c R →
      (0 ≤ min z'.im w'.im ∨ max z'.im w'.im ≤ 0) → rectInt f z' w' = 0 := by
    intro z' w' hs h0
    refine rectInt_off (hc.mono hs) fun x hx => ?_
    have hx' : x ∈ [[z'.re, w'.re]] ×ℂ [[z'.im, w'.im]] :=
      ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
    refine hd x (hs hx') fun h => ?_
    have h1 := hx.2.1
    have h2 := hx.2.2
    rw [h] at h1 h2
    rcases h0 with h0 | h0
    · exact absurd h1 (not_lt.2 h0)
    · exact absurd h2 (not_lt.2 h0)
  by_cases h0 : (0 : ℝ) ∈ [[z.im, w.im]]
  swap
  · refine key z w hsub ?_
    rw [uIcc, mem_Icc, not_and_or, not_le, not_le] at h0
    rcases h0 with h0 | h0
    · exact Or.inl h0.le
    · exact Or.inr h0.le
  have hs1 : [[z.im, (0 : ℝ)]] ⊆ [[z.im, w.im]] := uIcc_subset_uIcc left_mem_uIcc h0
  have hs2 : [[(0 : ℝ), w.im]] ⊆ [[z.im, w.im]] := uIcc_subset_uIcc h0 right_mem_uIcc
  have h1 : rectInt f z (w.re : ℂ) = 0 := by
    refine key z w.re (fun x hx => hsub ?_) ?_
    · simp only [ofReal_re, ofReal_im] at hx
      exact ⟨hx.1, hs1 hx.2⟩
    · rw [ofReal_im]
      rcases le_total z.im 0 with h | h
      · exact Or.inr (max_le h le_rfl)
      · exact Or.inl (le_min h le_rfl)
  have h2 : rectInt f (z.re : ℂ) w = 0 := by
    refine key z.re w (fun x hx => hsub ?_) ?_
    · simp only [ofReal_re, ofReal_im] at hx
      exact ⟨hx.1, hs2 hx.2⟩
    · rw [ofReal_im]
      rcases le_total w.im 0 with h | h
      · exact Or.inr (max_le le_rfl h)
      · exact Or.inl (le_min le_rfl h)
  have hint : ∀ a : ℝ, a ∈ [[z.re, w.re]] → ∀ s t : ℝ, [[s, t]] ⊆ [[z.im, w.im]] →
      IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume s t := by
    intro a ha s t hst
    refine (hc.comp (by fun_prop : Continuous fun y : ℝ => (a : ℂ) + y * I).continuousOn
      fun y hy => hsub ?_).intervalIntegrable
    refine ⟨?_, ?_⟩
    · simpa using ha
    · simpa using hst hy
  have a1 := intervalIntegral.integral_add_adjacent_intervals
    (hint w.re right_mem_uIcc _ _ hs1) (hint w.re right_mem_uIcc _ _ hs2)
  have a2 := intervalIntegral.integral_add_adjacent_intervals
    (hint z.re left_mem_uIcc _ _ hs1) (hint z.re left_mem_uIcc _ _ hs2)
  have e1 : rectInt f z w = rectInt f z (w.re : ℂ) + rectInt f (z.re : ℂ) w := by
    simp only [rectInt, ofReal_re, ofReal_im, ← a1, ← a2, smul_add]
    ring
  rw [e1, h1, h2, add_zero]

/-- **Reflection across the diameter.** A univalent function from the upper half disk into the
punctured disk whose boundary values on the diameter lie on the circle is the restriction of a
univalent function on the disk without zeros. -/
theorem exists_reflection {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F ({z | 0 < z.im} ∩ ball 0 1))
    (hi : InjOn F ({z | 0 < z.im} ∩ ball 0 1))
    (h1 : ∀ w ∈ ({z | 0 < z.im} ∩ ball (0 : ℂ) 1), ‖F w‖ < 1 ∧ F w ≠ 0)
    (hlim : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      Tendsto F (𝓝[{z | 0 < z.im} ∩ ball 0 1] (x : ℂ)) (𝓝 ζ)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ InjOn G (ball 0 1) ∧
      EqOn G F ({z | 0 < z.im} ∩ ball 0 1) ∧ ∀ w ∈ ball (0 : ℂ) 1, G w ≠ 0 := by
  set U : Set ℂ := {z | 0 < z.im} ∩ ball 0 1 with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_im).inter isOpen_ball
  set B : Set ℂ := {z | 0 ≤ z.im} ∩ ball 0 1 with hB
  have hreal : ∀ w ∈ ball (0 : ℂ) 1, w.im = 0 → w.re ∈ Ioo (-1 : ℝ) 1 ∧ (w.re : ℂ) = w := by
    intro w hw h0
    have he : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [h0])
    refine ⟨?_, he⟩
    rw [mem_ball_zero_iff, ← he, norm_real, Real.norm_eq_abs, abs_lt] at hw
    exact hw
  have hBU : B ⊆ closure U := by
    intro w hw
    rcases (show 0 ≤ w.im from hw.1).lt_or_eq with h | h
    · exact subset_closure ⟨h, hw.2⟩
    have h2 : Tendsto (fun t : ℝ => w + t * I) (𝓝[>] 0) (𝓝 w) := by
      have : Continuous fun t : ℝ => w + t * I := by fun_prop
      have h3 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h3
    refine mem_closure_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin, h2.eventually (isOpen_ball.mem_nhds hw.2)] with t ht hb
    refine ⟨?_, hb⟩
    change 0 < (w + t * I).im
    simpa [← h] using ht
  have hex : ∀ w ∈ B, ∃ y, Tendsto F (𝓝[U] w) (𝓝 y) := by
    intro w hw
    rcases (show 0 ≤ w.im from hw.1).lt_or_eq with h | h
    · exact ⟨F w, (hF.continuousOn w ⟨h, hw.2⟩)⟩
    obtain ⟨hr, he⟩ := hreal w hw.2 h.symm
    obtain ⟨ζ, -, hζ⟩ := hlim _ hr
    rw [he] at hζ
    exact ⟨ζ, hζ⟩
  set E := extendFrom U F with hE
  have hEc : ContinuousOn E B := continuousOn_extendFrom hBU hex
  have hEU : EqOn E F U := fun w hw =>
    extendFrom_eq (subset_closure hw) (hF.continuousOn w hw)
  have hEr : ∀ w ∈ ball (0 : ℂ) 1, w.im = 0 → ‖E w‖ = 1 := by
    intro w hw h0
    obtain ⟨hr, he⟩ := hreal w hw h0
    obtain ⟨ζ, hζ1, hζ⟩ := hlim _ hr
    rw [he] at hζ
    have : E w = ζ := extendFrom_eq (hBU ⟨h0.ge, hw⟩) hζ
    rw [this, hζ1]
  have hconj : ∀ w ∈ ball (0 : ℂ) 1, conj w ∈ ball (0 : ℂ) 1 := by
    intro w hw
    rwa [mem_ball_zero_iff, RCLike.norm_conj, ← mem_ball_zero_iff]
  set G : ℂ → ℂ := fun w => if 0 ≤ w.im then E w else (conj (E (conj w)))⁻¹ with hG
  have hGu : ∀ w, 0 ≤ w.im → G w = E w := fun w h => if_pos h
  have hGl : ∀ w ∈ ball (0 : ℂ) 1, w.im ≤ 0 → G w = (conj (E (conj w)))⁻¹ := by
    intro w hw h
    rcases h.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    have hc : conj w = w := Complex.ext (by simp) (by simp [h])
    rw [hGu w h.ge, hc, ← Complex.inv_eq_conj (hEr w hw h), inv_inv]
  -- size of the values on the two sides
  have hup : ∀ w ∈ U, ‖G w‖ < 1 ∧ G w ≠ 0 ∧ G w = F w := by
    intro w hw
    have e1 : G w = F w := by rw [hGu w (le_of_lt hw.1), hEU hw]
    exact ⟨e1 ▸ (h1 w hw).1, e1 ▸ (h1 w hw).2, e1⟩
  have hcU : ∀ w ∈ ball (0 : ℂ) 1, w.im < 0 → conj w ∈ U := fun w hw h =>
    ⟨by change 0 < (conj w).im; simpa using h, hconj w hw⟩
  have hlow : ∀ w ∈ ball (0 : ℂ) 1, w.im < 0 → 1 < ‖G w‖ ∧ G w = (conj (F (conj w)))⁻¹ := by
    intro w hw h
    have e1 : G w = (conj (F (conj w)))⁻¹ := by rw [hGl w hw h.le, hEU (hcU w hw h)]
    have h2 := h1 _ (hcU w hw h)
    refine ⟨?_, e1⟩
    rw [e1, norm_inv, RCLike.norm_conj]
    exact (one_lt_inv₀ (norm_pos_iff.2 h2.2)).2 h2.1
  have hmid : ∀ w ∈ ball (0 : ℂ) 1, w.im = 0 → ‖G w‖ = 1 := fun w hw h => by
    rw [hGu w h.ge]; exact hEr w hw h
  have hne : ∀ w ∈ ball (0 : ℂ) 1, G w ≠ 0 := by
    intro w hw h0
    rcases lt_trichotomy w.im 0 with h | h | h
    · have := (hlow w hw h).1; rw [h0, norm_zero] at this; linarith
    · have := hmid w hw h; rw [h0, norm_zero] at this; linarith
    · exact (hup w ⟨h, hw⟩).2.1 h0
  -- continuity
  have hcB : ContinuousOn G B := hEc.congr fun w hw => hGu w hw.1
  set B' : Set ℂ := {z | z.im ≤ 0} ∩ ball 0 1 with hB'
  have hcB' : ContinuousOn G B' := by
    have hm : MapsTo (fun w : ℂ => conj w) B' B := fun w hw =>
      ⟨by change 0 ≤ (conj w).im; simpa using hw.1, hconj w hw.2⟩
    have h2 : ContinuousOn (fun w => conj (E (conj w))) B' :=
      continuous_conj.comp_continuousOn (hEc.comp continuous_conj.continuousOn hm)
    refine (h2.inv₀ fun w hw h0 => hne w hw.2 ?_).congr fun w hw => hGl w hw.2 hw.1
    rw [hGl w hw.2 hw.1, h0, inv_zero]
  have hGc : ContinuousOn G (ball 0 1) := by
    intro w hw
    rcases lt_trichotomy w.im 0 with h | h | h
    · refine (hcB' w ⟨h.le, hw⟩).continuousAt ?_ |>.continuousWithinAt
      exact inter_mem ((isOpen_lt continuous_im continuous_const).mem_nhds h |> mem_of_superset
        <| fun z (hz : z.im < 0) => hz.le) (isOpen_ball.mem_nhds hw)
    · have h3 := (hcB w ⟨h.ge, hw⟩).union (hcB' w ⟨h.le, hw⟩)
      refine h3.mono fun z hz => ?_
      rcases le_total 0 z.im with h4 | h4
      · exact Or.inl ⟨h4, hz⟩
      · exact Or.inr ⟨h4, hz⟩
    · refine (hcB w ⟨h.le, hw⟩).continuousAt ?_ |>.continuousWithinAt
      exact inter_mem ((isOpen_lt continuous_const continuous_im).mem_nhds h |> mem_of_superset
        <| fun z (hz : 0 < z.im) => hz.le) (isOpen_ball.mem_nhds hw)
  have hGd : DifferentiableOn ℂ G (ball 0 1) := by
    refine differentiableOn_of_off_real hGc fun w hw h => ?_
    rcases lt_or_gt_of_ne h with h | h
    · have h2 : DifferentiableAt ℂ (fun v => (conj (F (conj v)))⁻¹) w := by
        have h3 : DifferentiableAt ℂ F (conj w) := hF.differentiableAt (hUo.mem_nhds (hcU w hw h))
        have h4 := h3.conj_conj
        rw [Complex.conj_conj] at h4
        refine h4.inv ?_
        exact (map_ne_zero _).2 (h1 _ (hcU w hw h)).2
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hw,
        (isOpen_lt continuous_im continuous_const).mem_nhds h] with v hv hv'
      exact (hlow v hv hv').2
    · refine (hF.differentiableAt (hUo.mem_nhds ⟨h, hw⟩)).congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds ⟨h, hw⟩] with v hv
      exact (hup v hv).2.2
  refine ⟨G, hGd, ?_, fun w hw => (hup w hw).2.2, hne⟩
  -- injectivity
  have hiU : InjOn G U := fun x hx y hy h =>
    hi hx hy (by rw [← (hup x hx).2.2, ← (hup y hy).2.2, h])
  have hopen : ∀ x ∈ ball (0 : ℂ) 1, ∀ s ∈ 𝓝 x, G '' s ∈ 𝓝 (G x) := by
    intro x hx s hs
    have ha := hGd.analyticOnNhd isOpen_ball
    rcases (ha x hx).eventually_constant_or_nhds_le_map_nhds with hc | hc
    swap
    · exact hc (image_mem_map hs)
    exfalso
    have hcst : EqOn G (fun _ => G x) (ball 0 1) :=
      ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected
        hx hc
    have h01 : (I / 2 : ℂ) ∈ U := ⟨by simp, by rw [mem_ball_zero_iff]; norm_num⟩
    have h02 : (I / 3 : ℂ) ∈ U := ⟨by simp, by rw [mem_ball_zero_iff]; norm_num⟩
    have := hiU h01 h02 (by rw [hcst h01.2, hcst h02.2])
    have := congrArg Complex.im this
    norm_num at this
  intro x hx y hy hxy
  have side : ∀ v ∈ ball (0 : ℂ) 1, (‖G v‖ < 1 ↔ 0 < v.im) ∧ (1 < ‖G v‖ ↔ v.im < 0) := by
    intro v hv
    rcases lt_trichotomy v.im 0 with h | h | h
    · have := (hlow v hv h).1
      exact ⟨⟨fun c => by linarith, fun c => by linarith⟩, ⟨fun _ => h, fun _ => this⟩⟩
    · have := hmid v hv h
      exact ⟨⟨fun c => by linarith, fun c => by linarith⟩,
        ⟨fun c => by linarith, fun c => by linarith⟩⟩
    · have := (hup v ⟨h, hv⟩).1
      exact ⟨⟨fun _ => h, fun _ => this⟩, ⟨fun c => by linarith, fun c => by linarith⟩⟩
  rcases lt_trichotomy x.im 0 with h | h | h
  · have hy' : y.im < 0 := (side y hy).2.1 (hxy ▸ (side x hx).2.2 h)
    have ex := (hlow x hx h).2
    have ey := (hlow y hy hy').2
    have h2 : F (conj x) = F (conj y) := by
      have := congrArg (fun v : ℂ => conj v⁻¹) (ex.symm.trans (hxy.trans ey))
      simpa using this
    exact (starRingEnd ℂ).injective (hi (hcU x hx h) (hcU y hy hy') h2)
  · by_contra hne'
    have hy' : y.im = 0 := by
      have h2 := hmid x hx h
      rw [hxy] at h2
      rcases lt_trichotomy y.im 0 with c | c | c
      · have := (hlow y hy c).1; linarith
      · exact c
      · have := (hup y ⟨c, hy⟩).1; linarith
    obtain ⟨s, t, hso, hto, hxs, hyt, hst⟩ := t2_separation hne'
    have h3 := hopen x hx (s ∩ ball 0 1) (inter_mem (hso.mem_nhds hxs) (isOpen_ball.mem_nhds hx))
    have h4 := hopen y hy (t ∩ ball 0 1) (inter_mem (hto.mem_nhds hyt) (isOpen_ball.mem_nhds hy))
    rw [← hxy] at h4
    have h5 := inter_mem h3 h4
    have h6 : G x ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
      exact (hmid x hx h).le
    obtain ⟨v, ⟨⟨a, ha, hav⟩, ⟨b, hb, hbv⟩⟩, hv⟩ := mem_closure_iff_nhds.1 h6 _ h5
    rw [mem_ball_zero_iff] at hv
    have ha' : a ∈ U := ⟨(side a ha.2).1.1 (hav ▸ hv), ha.2⟩
    have hb' : b ∈ U := ⟨(side b hb.2).1.1 (hbv ▸ hv), hb.2⟩
    have hab := hiU ha' hb' (hav.trans hbv.symm)
    exact disjoint_left.1 hst ha.1 (hab ▸ hb.1)
  · have hy' : 0 < y.im := (side y hy).1.1 (hxy ▸ (side x hx).1.2 h)
    exact hiU ⟨h, hx⟩ ⟨hy', hy⟩ hxy

/-- A holomorphic function on a bounded region whose real part has no positive boundary limit has
non positive real part. -/
theorem re_nonpos_of_frontier {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUb : Bornology.IsBounded U) (hne : (frontier U).Nonempty) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U)
    (hb : ∀ x ∈ frontier U, ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝[U] x, (F w).re < ε) :
    ∀ w ∈ U, (F w).re ≤ 0 := by
  intro w0 hw0
  by_contra hpos
  rw [not_le] at hpos
  set K := {w ∈ U | (F w0).re ≤ (F w).re} with hK
  have hKsub : K ⊆ U := fun w hw => hw.1
  have hKc : IsClosed K := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hne' : (𝓝[K] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hge : ∀ᶠ w in 𝓝[K] x, (F w0).re ≤ (F w).re :=
      eventually_nhdsWithin_of_forall fun w hw => hw.2
    by_cases hxU : x ∈ U
    · have h1 : Tendsto (fun w => (F w).re) (𝓝[K] x) (𝓝 (F x).re) :=
        (continuous_re.tendsto _).comp
          ((hF.differentiableAt (hU.mem_nhds hxU)).continuousAt.mono_left nhdsWithin_le_nhds)
      exact ⟨hxU, ge_of_tendsto h1 hge⟩
    have hxf : x ∈ frontier U := by
      rw [hU.frontier_eq]; exact ⟨closure_mono hKsub hx, hxU⟩
    have h2 := (hb x hxf _ hpos).filter_mono (nhdsWithin_mono x hKsub)
    obtain ⟨w, h3, h4⟩ := (h2.and hge).exists
    exact absurd h4 (not_le.2 h3)
  have hKcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc (hUb.subset hKsub)
  have hKne : K.Nonempty := ⟨w0, hw0, le_rfl⟩
  obtain ⟨m, hm, hmax⟩ := hKcomp.exists_isMaxOn hKne
    (continuous_re.comp_continuousOn (hF.continuousOn.mono hKsub))
  have hmaxU : ∀ w ∈ U, (F w).re ≤ (F m).re := by
    intro w hw
    rcases le_or_gt (F w0).re (F w).re with h | h
    · exact hmax ⟨hw, h⟩
    · exact h.le.trans hm.2
  have hexp : IsMaxOn (norm ∘ fun w => Complex.exp (F w)) U m := fun w hw => by
    simp only [Function.comp_apply, mem_setOf_eq, Complex.norm_exp]
    exact Real.exp_le_exp.2 (hmaxU w hw)
  have hcst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUc hU hF.cexp (hKsub hm) hexp
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ closure U ∧ x ∉ U := by rwa [hU.frontier_eq] at hx
  have hne' : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx'.1
  obtain ⟨w, h1, h2⟩ := ((hb x hx _ hpos).and self_mem_nhdsWithin).exists
  have h3 := congrArg norm (hcst h2)
  simp only [Function.const_apply, Complex.norm_exp, Real.exp_eq_exp] at h3
  exact absurd (h3 ▸ hm.2) (not_le.2 h1)

/-- The harmonic measure of the semicircle in the upper half disk about `x0`. -/
def barrier (x0 r : ℝ) (w : ℂ) : ℝ := 2 / π * (((r : ℂ) + (w - x0)) / ((r : ℂ) - (w - x0))).arg

theorem tendsto_barrier (x0 : ℝ) {r : ℝ} (hr : 0 < r) (s : Set ℂ) :
    Tendsto (barrier x0 r) (𝓝[s] (x0 : ℂ)) (𝓝 0) := by
  have h0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have h1 : ContinuousAt (fun w : ℂ => ((r : ℂ) + (w - x0)) / ((r : ℂ) - (w - x0))) x0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ => (r : ℂ) + (w - x0)) x0).div
      (by fun_prop : ContinuousAt (fun w : ℂ => (r : ℂ) - (w - x0)) x0) (by simpa using h0)
  have h2 : ((r : ℂ) + ((x0 : ℂ) - x0)) / ((r : ℂ) - ((x0 : ℂ) - x0)) = 1 := by
    rw [sub_self, add_zero, sub_zero, div_self h0]
  have h3 : ContinuousAt (fun w : ℂ => (((r : ℂ) + (w - x0)) / ((r : ℂ) - (w - x0))).arg) x0 :=
    (continuousAt_arg (by rw [h2]; exact one_mem_slitPlane)).comp h1
  have h4 := (h3.tendsto.const_mul (2 / π)).mono_left (nhdsWithin_le_nhds (s := s))
  rw [h2, arg_one, mul_zero] at h4
  exact h4

/-- **Barrier estimate.** A bounded harmonic function in a half disk which vanishes on the diameter
is bounded by a multiple of the harmonic measure of the semicircle. -/
theorem abs_re_le_barrier {Φ : ℂ → ℂ} {x0 r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ Φ (ball (x0 : ℂ) r ∩ {z | 0 < z.im}))
    (hM : ∀ w ∈ ball (x0 : ℂ) r ∩ {z | 0 < z.im}, |(Φ w).re| ≤ M)
    (hc : ∀ x : ℂ, 0 < x.im → ‖x - x0‖ = r → ContinuousAt Φ x)
    (h0 : ∀ x : ℂ, x.im = 0 → ‖x - x0‖ ≤ r →
      Tendsto (fun w => (Φ w).re) (𝓝[ball (x0 : ℂ) r ∩ {z | 0 < z.im}] x) (𝓝 0))
    {w : ℂ} (hw : w ∈ ball (x0 : ℂ) r ∩ {z | 0 < z.im}) :
    |(Φ w).re| ≤ M * barrier x0 r w := by
  set U := ball (x0 : ℂ) r ∩ {z | 0 < z.im} with hUdef
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hUb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_left
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM w hw)
  -- the quotient on the half disk
  have hden : ∀ v : ℂ, ‖v - x0‖ ≤ r → 0 < v.im → (r : ℂ) - (v - x0) ≠ 0 := by
    intro v _ hv h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hqim : ∀ v : ℂ, ‖v - x0‖ ≤ r → 0 < v.im →
      0 < (((r : ℂ) + (v - x0)) / ((r : ℂ) - (v - x0))).im := by
    intro v hv hv'
    have h1 : 0 < normSq ((r : ℂ) - (v - x0)) := normSq_pos.2 (hden v hv hv')
    have h2 : (((r : ℂ) + (v - x0)) / ((r : ℂ) - (v - x0))).im
        = 2 * r * v.im / normSq ((r : ℂ) - (v - x0)) := by
      rw [div_im, ← sub_div]
      congr 1
      simp only [add_im, ofReal_im, sub_im, sub_re, ofReal_re, add_re]
      ring
    rw [h2]
    exact div_pos (by positivity) h1
  have hUn : ∀ v ∈ U, ‖v - x0‖ ≤ r := fun v hv => by
    rw [← dist_eq_norm]; exact (mem_ball.1 hv.1).le
  set L : ℂ → ℂ := fun v =>
    (-(M * (2 / π) : ℝ) : ℂ) * I * Complex.log (((r : ℂ) + (v - x0)) / ((r : ℂ) - (v - x0))) with hL
  have hLre : ∀ v, (L v).re = M * barrier x0 r v := by
    intro v
    simp only [hL, barrier, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im,
      log_im, log_re]
    ring
  have hLd : ∀ v : ℂ, ‖v - x0‖ ≤ r → 0 < v.im → DifferentiableAt ℂ L v := by
    intro v hv hv'
    have h1 : DifferentiableAt ℂ (fun v : ℂ => ((r : ℂ) + (v - x0)) / ((r : ℂ) - (v - x0))) v :=
      (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => (r : ℂ) + (v - x0)) v).div
        (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => (r : ℂ) - (v - x0)) v) (hden v hv hv')
    exact (h1.clog (Or.inr (hqim v hv hv').ne')).const_mul _
  have hbar : ∀ v ∈ U, 0 ≤ M * barrier x0 r v := by
    intro v hv
    refine mul_nonneg hM0 (mul_nonneg (by positivity) ?_)
    exact arg_nonneg_iff.2 (hqim v (hUn v hv) hv.2).le
  -- apply the maximum principle to both signs
  have main : ∀ s : ℝ, |s| = 1 → ∀ v ∈ U, s * (Φ v).re - M * barrier x0 r v ≤ 0 := by
    intro s hs v hv
    have hre : ∀ v, ((s : ℂ) * Φ v - L v).re = s * (Φ v).re - M * barrier x0 r v := by
      intro v
      rw [sub_re, re_ofReal_mul, hLre]
    rw [← hre]
    have hsM : ∀ v ∈ U, s * (Φ v).re ≤ M := by
      intro v hv
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hs, one_mul]
      exact hM v hv
    refine re_nonpos_of_frontier hUo hUc hUb ?_ (F := fun v => (s : ℂ) * Φ v - L v)
      ((hd.const_mul _).sub fun v hv => (hLd v (hUn v hv) hv.2).differentiableWithinAt)
      (fun x hx ε hε => ?_) v hv
    · refine ⟨x0, ?_⟩
      rw [hUo.frontier_eq]
      refine ⟨?_, fun h => ?_⟩
      · have h2 : Tendsto (fun t : ℝ => (x0 : ℂ) + t * I) (𝓝[>] 0) (𝓝 (x0 : ℂ)) := by
          have : Continuous fun t : ℝ => (x0 : ℂ) + t * I := by fun_prop
          have h3 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa using h3
        refine mem_closure_of_tendsto h2 ?_
        filter_upwards [self_mem_nhdsWithin, h2.eventually (ball_mem_nhds _ hr)] with t ht hb
        exact ⟨hb, by change 0 < ((x0 : ℂ) + t * I).im; simpa using ht⟩
      · have : (0 : ℝ) < (x0 : ℂ).im := h.2
        simp at this
    have hxc : x ∈ closure U ∧ x ∉ U := by rwa [hUo.frontier_eq] at hx
    have hx1 : ‖x - x0‖ ≤ r := by
      have : x ∈ closedBall (x0 : ℂ) r :=
        closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall hxc.1
      rwa [mem_closedBall, dist_eq_norm] at this
    have hx2 : 0 ≤ x.im :=
      closure_minimal (s := U) (t := {z : ℂ | 0 ≤ z.im})
        (fun z hz => le_of_lt (show 0 < z.im from hz.2))
        (isClosed_le continuous_const continuous_im) hxc.1
    simp only [hre]
    rcases hx2.lt_or_eq with hx3 | hx3
    swap
    · have h1 := ((h0 x hx3.symm hx1).const_mul s)
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with v hv hvU
      have := hbar v hvU
      linarith
    have hx4 : ‖x - x0‖ = r := by
      refine le_antisymm hx1 (not_lt.1 fun h => hxc.2 ⟨?_, hx3⟩)
      rwa [mem_ball, dist_eq_norm]
    have hq : ((r : ℂ) + (x - x0)) / ((r : ℂ) - (x - x0)) ∈ slitPlane := Or.inr (hqim x hx1 hx3).ne'
    have hqre : (((r : ℂ) + (x - x0)) / ((r : ℂ) - (x - x0))).re = 0 := by
      have h1 : (x.re - x0) * (x.re - x0) + x.im * x.im = r * r := by
        have h2 := Complex.sq_norm (x - x0)
        rw [hx4, normSq_apply] at h2
        simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h2
        nlinarith
      rw [div_re, ← add_div]
      refine div_eq_zero_iff.2 (Or.inl ?_)
      simp only [add_re, ofReal_re, sub_re, add_im, ofReal_im, sub_im]
      nlinarith
    have harg : barrier x0 r x = 1 := by
      have h1 : (((r : ℂ) + (x - x0)) / ((r : ℂ) - (x - x0))).arg = π / 2 :=
        arg_eq_pi_div_two_iff.2 ⟨hqre, hqim x hx1 hx3⟩
      rw [barrier, h1]
      field_simp
    have hbc : ContinuousAt (barrier x0 r) x := by
      have h1 : ContinuousAt (fun w : ℂ => ((r : ℂ) + (w - x0)) / ((r : ℂ) - (w - x0))) x :=
        (by fun_prop : ContinuousAt (fun w : ℂ => (r : ℂ) + (w - x0)) x).div
          (by fun_prop : ContinuousAt (fun w : ℂ => (r : ℂ) - (w - x0)) x) (hden x hx1 hx3)
      have h2 : ContinuousAt
          (fun w : ℂ => (((r : ℂ) + (w - x0)) / ((r : ℂ) - (w - x0))).arg) x :=
        ContinuousAt.comp (g := arg)
          (f := fun w : ℂ => ((r : ℂ) + (w - x0)) / ((r : ℂ) - (w - x0))) (x := x)
          (continuousAt_arg hq) h1
      exact h2.const_mul _
    have h1 : Tendsto (fun v => s * (Φ v).re - M * barrier x0 r v) (𝓝[U] x)
        (𝓝 (s * (Φ x).re - M * 1)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      rw [← harg]
      exact (((continuous_re.tendsto _).comp (hc x hx3 hx4).tendsto).const_mul s).sub
        (hbc.tendsto.const_mul M)
    have h2 : s * (Φ x).re ≤ M := by
      have hne' : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxc.1
      refine le_of_tendsto ((((continuous_re.tendsto _).comp (hc x hx3 hx4).tendsto).const_mul s).mono_left
        (nhdsWithin_le_nhds (s := U))) (eventually_nhdsWithin_of_forall hsM)
    exact h1.eventually (gt_mem_nhds (by linarith))
  have a := main 1 abs_one w hw
  have b := main (-1) (by rw [abs_neg, abs_one]) w hw
  exact abs_le.2 ⟨by linarith, by linarith⟩

end IGBlueprint.PrintedIV.P8d
