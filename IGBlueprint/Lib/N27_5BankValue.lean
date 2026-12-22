import IGBlueprint.Lib.N27_5BankCoord
import IGBlueprint.Lib.N27_5BankMatch
import IGBlueprint.Lib.N27_1_MarkFace
import IGBlueprint.Lib.N27_1_FiniteMarks
import IGBlueprint.Lib.N29_1OldBank

/-! The boundary value of a chart read through one side: the mean, the arg and
log correction and the lift of the chart derivative cancel on the flat side. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3

/-- The reciprocal harmonic function is continuous at a boundary point off its
marks. -/
theorem harmonic_continuousAt (a : CircleWord) (k C : ℝ) {z0 : ℂ} (hz : ‖z0‖ ≤ 1)
    (hw : z0 ≠ cis a.w) (hv : ∀ i, z0 ≠ cis (a.v i)) :
    ContinuousAt (a.harmonic k C) z0 := by
  have key : ∀ v : ℝ, z0 ≠ cis v →
      ContinuousAt (fun z => (1 - z * cis (-v)).arg) z0 := by
    intro v hzv
    have h1 : ‖z0 * cis (-v)‖ ≤ 1 := by
      rw [norm_mul, cis, norm_exp_ofReal_mul_I, mul_one]; exact hz
    have h2 : z0 * cis (-v) ≠ 1 := by
      intro h
      refine hzv ?_
      have h3 : cis (-v) * cis v = 1 := by
        unfold cis
        rw [← exp_add, show ((-v : ℝ) : ℂ) * I + (v : ℂ) * I = 0 by push_cast; ring, exp_zero]
      calc z0 = z0 * (cis (-v) * cis v) := by rw [h3, mul_one]
        _ = cis v := by rw [← mul_assoc, h, one_mul]
    have h4 : 1 - z0 * cis (-v) ∈ slitPlane := by
      refine mem_slitPlane_iff.2 ?_
      rcases lt_or_ge (z0 * cis (-v)).re 1 with h5 | h5
      · exact Or.inl (by rw [sub_re, one_re]; linarith)
      · refine Or.inr ?_
        rw [sub_im, one_im, zero_sub, neg_ne_zero]
        intro h6
        have h7 : (z0 * cis (-v)).re ≤ 1 := (re_le_norm _).trans h1
        exact h2 (Complex.ext (by rw [one_re]; linarith) (by rw [one_im]; exact h6))
    have h5 : ContinuousAt (fun z : ℂ => 1 - z * cis (-v)) z0 :=
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt
    exact ContinuousAt.comp (g := Complex.arg) (f := fun z : ℂ => 1 - z * cis (-v))
      (continuousAt_arg h4) h5
  have h1 : ContinuousAt (fun z => ∑ i, a.ρ i / Real.sqrt k * (1 - z * cis (-a.v i)).arg) z0 :=
    tendsto_finsetSum _ fun i _ => (key _ (hv i)).const_mul _
  exact (continuousAt_const.sub ((key _ hw).const_mul _)).sub h1

/-- The divided difference of a map whose derivative has positive real part has
positive real part. -/
theorem re_divided_pos {G : ℂ → ℂ} {B : Set ℂ} (hB : Convex ℝ B)
    (hd : ∀ z ∈ B, DifferentiableAt ℂ G z) (hpos : ∀ z ∈ B, 0 < (deriv G z).re)
    {a b : ℂ} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    0 < ((G b - G a) / (b - a)).re := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + (t : ℂ) * (b - a) ∈ B := fun t ht => by
    have h1 := hB.add_smul_sub_mem ha hb ht
    rwa [Complex.real_smul] at h1
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => (G (a + (t : ℂ) * (b - a)) / (b - a)).re)
      (deriv G (a + (t : ℂ) * (b - a))).re t := by
    intro t ht
    have h1 : HasDerivAt (fun w : ℂ => a + w * (b - a)) (b - a) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (b - a)).const_add a
    have h2 := (hd _ (hmem t ht)).hasDerivAt.comp (t : ℂ) h1
    have h3 := h2.div_const (b - a)
    rw [mul_div_cancel_right₀ _ hne] at h3
    exact reCLM.hasFDerivAt.comp_hasDerivAt t h3.comp_ofReal
  have hm : StrictMonoOn (fun t : ℝ => (G (a + (t : ℂ) * (b - a)) / (b - a)).re)
      (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hD t ht').deriv]
    exact hpos _ (hmem t ht')
  have h1 := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have e0 : a + ((0 : ℝ) : ℂ) * (b - a) = a := by simp
  have e1 : a + ((1 : ℝ) : ℂ) * (b - a) = b := by simp
  dsimp only at h1
  rw [e0, e1] at h1
  rw [sub_div, sub_re]
  linarith

/-- **The lift of the chart derivative on a side.** Where the chart is a side
map after `G`, its lift is the side's phase, the small argument of `G'` and the
whole turns of the traversal. -/
theorem lift_on_face {f g : ℂ → ℂ} {z0 : ℂ} {r : ℚ} {F : ℂ → ℝ} {L Λ : ℂ → ℂ → ℝ}
    {G : ℂ → ℂ} {x0 δ : ℝ} {m : ℤ}
    (hδ : 0 < δ) (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hf : DifferentiableOn ℂ f (halfDisk 1)) (hgc : ContinuousOn g (closure (halfDisk r)))
    (hL : PairLift (closure (halfDisk r)) g L) (hF : Lift (halfDisk r) g F)
    (hdiag : ∀ z ∈ halfDisk r, Tendsto (L z) (𝓝[≠] z) (𝓝 (F z)))
    (hgd : DifferentiableOn ℂ g (halfDisk r))
    (hG : DifferentiableOn ℂ G (ball (x0 : ℂ) δ))
    (hup : ∀ w ∈ ball (x0 : ℂ) δ ∩ IGBlueprint.H, G w ∈ halfDisk r ∧ f w = g (G w) + z0)
    (hreal : ∀ y ∈ Ioo (x0 - δ) (x0 + δ), (G y).im = 0 ∧ (G y).re ∈ Ioo (-(r : ℝ)) r ∧
      0 < (deriv G y).re ∧ (deriv G y).im = 0)
    (hΛ : ChordLift f Λ)
    (hflat : ∀ x x' : ℝ, x ∈ Ioo (-1 : ℝ) 1 → x' ∈ Ioo (-1 : ℝ) 1 →
      x ∈ Ioo (x0 - δ) (x0 + δ) → x' ∈ Ioo (x0 - δ) (x0 + δ) → x < x' →
      Λ x x' = L (G x) (G x') + m * (2 * π)) :
    ∃ δ' > 0, δ' ≤ δ ∧ ∀ w ∈ ball (x0 : ℂ) δ' ∩ IGBlueprint.H,
      Λ w w = F (G w) + (deriv G w).arg + m * (2 * π) := by
  have hx0 : (x0 : ℂ) ∈ ball (x0 : ℂ) δ := mem_ball_self hδ
  have hx0I : x0 ∈ Ioo (x0 - δ) (x0 + δ) := ⟨by linarith, by linarith⟩
  have hGan : AnalyticOnNhd ℂ G (ball (x0 : ℂ) δ) := hG.analyticOnNhd isOpen_ball
  have hdc : ContinuousAt (fun z => (deriv G z).re) (x0 : ℂ) :=
    continuous_re.continuousAt.comp (hGan.deriv _ hx0).continuousAt
  have h1 : ∀ᶠ z in 𝓝 (x0 : ℂ), 0 < (deriv G z).re ∧ z ∈ ball (x0 : ℂ) δ :=
    (hdc.eventually (lt_mem_nhds (hreal x0 hx0I).2.2.1)).and (isOpen_ball.mem_nhds hx0)
  obtain ⟨δ', hδ', hsub'⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set ρ := min δ' δ with hρdef
  have hρ : 0 < ρ := lt_min hδ' hδ
  have hρδ : ρ ≤ δ := min_le_right _ _
  have hBsub : ball (x0 : ℂ) ρ ⊆ ball (x0 : ℂ) δ := ball_subset_ball hρδ
  have hBpos : ∀ z ∈ ball (x0 : ℂ) ρ, 0 < (deriv G z).re := fun z hz =>
    (hsub' z (ball_subset_ball (min_le_left _ _) hz)).1
  have hBd : ∀ z ∈ ball (x0 : ℂ) ρ, DifferentiableAt ℂ G z := fun z hz =>
    hG.differentiableAt (isOpen_ball.mem_nhds (hBsub hz))
  have hUsub : ball (x0 : ℂ) ρ ∩ IGBlueprint.H ⊆ ball (x0 : ℂ) δ ∩ IGBlueprint.H :=
    inter_subset_inter_left _ hBsub
  have hdd : ∀ a ∈ ball (x0 : ℂ) ρ, ∀ b ∈ ball (x0 : ℂ) ρ, a ≠ b →
      0 < ((G b - G a) / (b - a)).re := fun a ha b hb hab =>
    re_divided_pos (convex_ball _ _) hBd hBpos ha hb hab
  have hGne : ∀ a ∈ ball (x0 : ℂ) ρ, ∀ b ∈ ball (x0 : ℂ) ρ, a ≠ b → G a ≠ G b := by
    intro a ha b hb hab h
    have := hdd a ha b hb hab
    rw [h, sub_self, zero_div, zero_re] at this
    exact lt_irrefl _ this
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const continuous_im
  have hUo : IsOpen (ball (x0 : ℂ) ρ ∩ IGBlueprint.H) := isOpen_ball.inter hH
  have hfat : ∀ w ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H, extendFrom (halfDisk 1) f w = f w := by
    intro w hw
    have hw1 : w ∈ halfDisk 1 := hsub (hUsub hw)
    exact extendFrom_eq (subset_closure hw1)
      (hf.continuousOn w hw1)
  have hdomU : ∀ a ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H, ∀ b ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H,
      (a, b) ∈ chordDomain := fun a ha b hb =>
    ⟨Or.inl (hsub (hUsub ha)), Or.inl (hsub (hUsub hb)), fun _ => hsub (hUsub ha)⟩
  -- the lift built from the side
  set Λf : ℂ → ℂ → ℝ := fun a b => L (G a) (G b) + ((G b - G a) / (b - a)).arg with hΛf
  have hcl : ∀ a ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H, G a ∈ closure (halfDisk (r : ℝ)) :=
    fun a ha => subset_closure (hup a (hUsub ha)).1
  have hΛfa : ∀ a ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H, ∀ b ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H,
      a ≠ b → ArgOf (Λf a b) (chord f (a, b)) := by
    intro a ha b hb hab
    have hne := hGne a ha.1 b hb.1 hab
    have a1 := (hL.2 _ (hcl a ha) _ (hcl b hb) hne).1
    have hpos := hdd a ha.1 b hb.1 hab
    have hq0 : (G b - G a) / (b - a) ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
    have a2 := argOf_mul a1 ⟨hq0, (norm_mul_exp_arg_mul_I _).symm⟩
    have h3 : (g (G b) - g (G a)) / (G b - G a) * ((G b - G a) / (b - a)) = chord f (a, b) := by
      have h4 : G b - G a ≠ 0 := sub_ne_zero.2 hne.symm
      rw [chord, if_neg hab]
      dsimp only
      rw [hfat a ha, hfat b hb, (hup a (hUsub ha)).2, (hup b (hUsub hb)).2,
        div_mul_div_cancel₀ h4, add_sub_add_right_eq_sub]
    rwa [h3] at a2
  -- the diagonal inside
  have hstep : ∀ w ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H,
      ∃ n : ℤ, Λ w w - (F (G w) + (deriv G w).arg) = n * (2 * π) ∧
        ∀ w' ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H, w' ≠ w → Λ w w' - Λf w w' = n * (2 * π) := by
    intro w hw
    have hGw := (hup w (hUsub hw)).1
    have hd0 : 0 < (deriv G w).re := hBpos w hw.1
    have hslit : deriv G w ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl hd0)
    have hchw : chord f (w, w) = deriv g (G w) * deriv G w := by
      have h2 : f =ᶠ[𝓝 w] fun v => g (G v) + z0 := by
        filter_upwards [hUo.mem_nhds hw] with v hv using (hup v (hUsub hv)).2
      have h3 : HasDerivAt (fun v => g (G v) + z0) (deriv g (G w) * deriv G w) w :=
        ((hgd.differentiableAt ((isOpen_halfDisk_face _).mem_nhds hGw)).hasDerivAt.comp w
          (hBd w hw.1).hasDerivAt).add_const z0
      rw [chord, if_pos rfl]
      exact h2.deriv_eq.trans h3.deriv
    have hww : ArgOf (Λ w w) (chord f (w, w)) := hΛ.2 _ (hdomU w hw w hw)
    have hwF : ArgOf (F (G w) + (deriv G w).arg) (chord f (w, w)) := by
      rw [hchw]
      exact argOf_mul (hF.2 _ hGw) ⟨slitPlane_ne_zero hslit, (norm_mul_exp_arg_mul_I _).symm⟩
    obtain ⟨n, hn⟩ := argOf_sub_turns hww hwF
    refine ⟨n, hn, ?_⟩
    set E : ℂ → ℝ := fun w' => if w' = w then n * (2 * π) else Λ w w' - Λf w w' with hE
    have hEc : ContinuousOn E (ball (x0 : ℂ) ρ ∩ IGBlueprint.H) := by
      intro w' hw'
      refine ContinuousAt.continuousWithinAt ?_
      have hΛc : ∀ v ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H, ContinuousAt (fun z => Λ w z) v := by
        intro v hv
        have h1 : ContinuousOn (fun z => Λ w z) (ball (x0 : ℂ) ρ ∩ IGBlueprint.H) :=
          hΛ.1.comp (f := fun z => (w, z))
            (continuous_const.prodMk continuous_id).continuousOn fun z hz => hdomU w hw z hz
        exact h1.continuousAt (hUo.mem_nhds hv)
      by_cases hcase : w' = w
      · subst hcase
        have hE0 : E w' = n * (2 * π) := if_pos rfl
        rw [ContinuousAt, hE0, ← nhdsNE_sup_pure w', tendsto_sup]
        refine ⟨?_, by rw [← hE0]; exact tendsto_pure_nhds _ _⟩
        have hmem : ∀ᶠ z in 𝓝[≠] w', z ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H ∧ z ≠ w' :=
          Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hw))
            self_mem_nhdsWithin
        have t1 : Tendsto (fun z => Λ w' z) (𝓝[≠] w') (𝓝 (Λ w' w')) :=
          (hΛc w' hw).tendsto.mono_left nhdsWithin_le_nhds
        have hGt : Tendsto G (𝓝[≠] w') (𝓝[≠] (G w')) := by
          refine tendsto_nhdsWithin_iff.2
            ⟨(hBd w' hw.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [hmem] with z hz using hGne z hz.1.1 w' hw.1 hz.2
        have t2 : Tendsto (fun z => L (G w') (G z)) (𝓝[≠] w') (𝓝 (F (G w'))) :=
          (hdiag _ hGw).comp hGt
        have t3 : Tendsto (fun z => (G z - G w') / (z - w')) (𝓝[≠] w') (𝓝 (deriv G w')) := by
          have := hasDerivAt_iff_tendsto_slope.1 (hBd w' hw.1).hasDerivAt
          refine this.congr fun z => ?_
          rw [slope_def_field]
        have t4 := (continuousAt_arg hslit).tendsto.comp t3
        have t5 : Tendsto (fun z => Λ w' z - Λf w' z) (𝓝[≠] w') (𝓝 (n * (2 * π))) := by
          rw [← hn]
          exact t1.sub (t2.add t4)
        refine t5.congr' ?_
        filter_upwards [hmem] with z hz
        exact (if_neg hz.2).symm
      · have hne' : ∀ᶠ z in 𝓝 w', z ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H ∧ z ≠ w :=
          Filter.Eventually.and (hUo.mem_nhds hw') (isOpen_ne.mem_nhds hcase)
        have h1 : ContinuousAt (fun z => Λ w z - Λf w z) w' := by
          refine (hΛc w' hw').sub (ContinuousAt.add ?_ ?_)
          · have hopen : IsOpen {z : ℂ × ℂ | z.1 ≠ z.2} :=
              isOpen_ne_fun continuous_fst continuous_snd
            have hGw' := (hup w' (hUsub hw')).1
            have hne : G w ≠ G w' := hGne w hw.1 w' hw'.1 (Ne.symm hcase)
            have h2 : ContinuousAt (Function.uncurry L) (G w, G w') := by
              refine hL.1.continuousAt ?_
              have h3 : (halfDisk (r : ℝ) ×ˢ halfDisk (r : ℝ)) ∩ {z : ℂ × ℂ | z.1 ≠ z.2} ∈
                  𝓝 (G w, G w') :=
                (((isOpen_halfDisk_face _).prod (isOpen_halfDisk_face _)).inter hopen).mem_nhds
                  ⟨⟨hGw, hGw'⟩, hne⟩
              exact mem_of_superset h3 fun z hz =>
                ⟨subset_closure hz.1.1, subset_closure hz.1.2, hz.2⟩
            have h4 : ContinuousAt (fun z => (G w, G z)) w' :=
              continuousAt_const.prodMk (hBd w' hw'.1).continuousAt
            exact ContinuousAt.comp (f := fun z => (G w, G z)) (g := Function.uncurry L) h2 h4
          · have h2 : ContinuousAt (fun z => (G z - G w) / (z - w)) w' :=
              ((hBd w' hw'.1).continuousAt.sub continuousAt_const).div
                (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hcase)
            have h3 : (G w' - G w) / (w' - w) ∈ slitPlane :=
              mem_slitPlane_iff.2 (Or.inl (hdd w hw.1 w' hw'.1 (Ne.symm hcase)))
            exact ContinuousAt.comp (g := Complex.arg) (f := fun z => (G z - G w) / (z - w))
              (continuousAt_arg h3) h2
        refine h1.congr ?_
        filter_upwards [hne'] with z hz
        exact (if_neg hz.2).symm
    have hEint : ∀ a ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H, ∃ k : ℤ, E a = k * (2 * π) := by
      intro a ha
      by_cases hcase : a = w
      · exact ⟨n, if_pos hcase⟩
      · obtain ⟨k, hk⟩ := argOf_sub_turns (hΛ.2 _ (hdomU w hw a ha))
          (hΛfa w hw a ha (Ne.symm hcase))
        exact ⟨k, (if_neg hcase).trans hk⟩
    intro w' hw' hne
    have h1 := const_of_turns ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
      hEc (fun a ha b hb => by
        obtain ⟨k1, hk1⟩ := hEint a ha
        obtain ⟨k2, hk2⟩ := hEint b hb
        exact ⟨k1 - k2, by rw [hk1, hk2]; push_cast; ring⟩) w' hw' w hw
    have h2 : E w' = Λ w w' - Λf w w' := if_neg hne
    have h3 : E w = n * (2 * π) := if_pos rfl
    rw [← h2, h1, h3]
  -- one flat pair fixes the number of turns
  set x : ℝ := x0 - ρ / 2 with hxdef
  set x' : ℝ := x0 + ρ / 2 with hx'def
  have hxx : x < x' := by rw [hxdef, hx'def]; linarith
  have hxρ : (x : ℂ) ∈ ball (x0 : ℂ) ρ := by
    rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt, hxdef]
    constructor <;> linarith
  have hx'ρ : (x' : ℂ) ∈ ball (x0 : ℂ) ρ := by
    rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt, hx'def]
    constructor <;> linarith
  have hxI : x ∈ Ioo (x0 - δ) (x0 + δ) := by
    rw [hxdef]; constructor <;> linarith
  have hx'I : x' ∈ Ioo (x0 - δ) (x0 + δ) := by
    rw [hx'def]; constructor <;> linarith
  have h1x : ∀ y : ℝ, (y : ℂ) ∈ ball (x0 : ℂ) ρ → y ∈ Ioo (-1 : ℝ) 1 := by
    intro y hy
    have h2 : (y : ℂ) ∈ closure (ball (x0 : ℂ) ρ ∩ IGBlueprint.H) := by
      refine isOpen_ball.inter_closure ⟨hy, ?_⟩
      have h3 : (y : ℂ) ∈ closure {z : ℂ | (0 : ℝ) < z.im} := by
        rw [Complex.closure_setOf_lt_im]; simp
      exact h3
    have h3 : (y : ℂ) ∈ closure (halfDisk 1) := closure_mono (fun z hz => hsub (hUsub hz)) h2
    have h4 : ‖(y : ℂ)‖ ≤ 1 := by
      have h5 : closure (halfDisk 1) ⊆ closedBall (0 : ℂ) 1 :=
        closure_minimal (fun z hz => ball_subset_closedBall hz.2) isClosed_closedBall
      exact mem_closedBall_zero_iff.1 (h5 h3)
    rw [norm_real, Real.norm_eq_abs] at h4
    refine abs_lt.1 (lt_of_le_of_ne h4 fun h5 => ?_)
    -- an end point of the interval has room on both sides
    rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs] at hy
    set ε := (ρ - |y - x0|) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hbig : ∀ v : ℝ, |v - y| ≤ ε → |v| ≤ 1 := fun v hv => by
      have h6 : (v : ℂ) ∈ closure (ball (x0 : ℂ) ρ ∩ IGBlueprint.H) := by
        refine isOpen_ball.inter_closure ⟨?_, ?_⟩
        · rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs]
          have h7 := abs_sub_le v y x0
          rw [hε] at hv; linarith
        · have h8 : (v : ℂ) ∈ closure {z : ℂ | (0 : ℝ) < z.im} := by
            rw [Complex.closure_setOf_lt_im]; simp
          exact h8
      have h9 : closure (halfDisk 1) ⊆ closedBall (0 : ℂ) 1 :=
        closure_minimal (fun z hz => ball_subset_closedBall hz.2) isClosed_closedBall
      have h10 := mem_closedBall_zero_iff.1
        (h9 (closure_mono (fun z hz => hsub (hUsub hz)) h6))
      rwa [norm_real, Real.norm_eq_abs] at h10
    have a1 := abs_le.1 (hbig (y + ε) (by rw [add_sub_cancel_left, abs_of_pos hε0]))
    have a2 := abs_le.1 (hbig (y - ε) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε0]))
    rcases abs_cases y with ⟨h6, _⟩ | ⟨h6, _⟩
    · linarith [a1.2]
    · linarith [a2.1]
  have hflatm : ∀ y : ℝ, (y : ℂ) ∈ ball (x0 : ℂ) ρ → y ∈ Ioo (x0 - δ) (x0 + δ) →
      Tendsto (extendFrom (halfDisk 1) f) (𝓝[ball (x0 : ℂ) ρ ∩ IGBlueprint.H] (y : ℂ))
        (𝓝 (extendFrom (halfDisk 1) f y)) ∧ extendFrom (halfDisk 1) f y = g (G y) + z0 := by
    intro y hy hyI
    have hr := hreal y hyI
    have hGy : G y = (((G y).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [ofReal_re]
      · rw [ofReal_im]; exact hr.1
    have hGcl : G y ∈ closure (halfDisk (r : ℝ)) := by
      refine mem_closure_halfDisk ?_ (by rw [hr.1])
      rw [hGy, norm_real, Real.norm_eq_abs]
      exact abs_lt.2 hr.2.1
    have hlimf : Tendsto f (𝓝[ball (x0 : ℂ) ρ ∩ IGBlueprint.H] (y : ℂ)) (𝓝 (g (G y) + z0)) := by
      have h1 : Tendsto G (𝓝[ball (x0 : ℂ) ρ ∩ IGBlueprint.H] (y : ℂ))
          (𝓝[closure (halfDisk (r : ℝ))] (G y)) := by
        refine tendsto_nhdsWithin_iff.2
          ⟨(hBd _ hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with v hv using hcl v hv
      have h2 := ((hgc _ hGcl).tendsto.comp h1).add_const z0
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv using ((hup v (hUsub hv)).2).symm
    have hle : 𝓝[halfDisk 1] (y : ℂ) = 𝓝[ball (x0 : ℂ) ρ ∩ IGBlueprint.H] (y : ℂ) := by
      refine le_antisymm (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
        (nhdsWithin_mono _ fun z hz => hsub (hUsub hz))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy),
        self_mem_nhdsWithin] with v h1 h2 using ⟨h1, h2.1⟩
    have hcl1 : (y : ℂ) ∈ closure (halfDisk 1) := by
      refine closure_mono (fun z hz => hsub (hUsub hz)) (isOpen_ball.inter_closure ⟨hy, ?_⟩)
      have h3 : (y : ℂ) ∈ closure {z : ℂ | (0 : ℝ) < z.im} := by
        rw [Complex.closure_setOf_lt_im]; simp
      exact h3
    have hext : extendFrom (halfDisk 1) f y = g (G y) + z0 :=
      extendFrom_eq hcl1 (hle ▸ hlimf)
    refine ⟨?_, hext⟩
    rw [hext]
    refine hlimf.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv using (hfat v hv).symm
  obtain ⟨hexx, hex⟩ := hflatm x hxρ hxI
  obtain ⟨hexx', hex'⟩ := hflatm x' hx'ρ hx'I
  have hxm := h1x x hxρ
  have hx'm := h1x x' hx'ρ
  have hxne : (x : ℂ) ≠ (x' : ℂ) := fun h => hxx.ne (ofReal_inj.1 h)
  have hdomx : ((x : ℂ), (x' : ℂ)) ∈ chordDomain :=
    ⟨Or.inr ⟨x, hxm, rfl⟩, Or.inr ⟨x', hx'm, rfl⟩, fun h => absurd h hxne⟩
  haveI := neBot_upper x
  haveI := neBot_upper x'
  have hne1 : (𝓝[ball (x0 : ℂ) ρ ∩ IGBlueprint.H] (x : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (isOpen_ball.inter_closure ⟨hxρ, ?_⟩)
    have h3 : (x : ℂ) ∈ closure {z : ℂ | (0 : ℝ) < z.im} := by
      rw [Complex.closure_setOf_lt_im]; simp
    exact h3
  have hne2 : (𝓝[ball (x0 : ℂ) ρ ∩ IGBlueprint.H] (x' : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (isOpen_ball.inter_closure ⟨hx'ρ, ?_⟩)
    have h3 : (x' : ℂ) ∈ closure {z : ℂ | (0 : ℝ) < z.im} := by
      rw [Complex.closure_setOf_lt_im]; simp
    exact h3
  set lx := 𝓝[ball (x0 : ℂ) ρ ∩ IGBlueprint.H] (x : ℂ) with hlx
  set lx' := 𝓝[ball (x0 : ℂ) ρ ∩ IGBlueprint.H] (x' : ℂ) with hlx'
  have hmemP : ∀ᶠ p : ℂ × ℂ in lx ×ˢ lx',
      p.1 ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H ∧ p.2 ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H ∧
        p.1 ≠ p.2 := by
    have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((x : ℂ), (x' : ℂ)), p.1 ≠ p.2 :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hxne
    have h2 : ∀ᶠ p : ℂ × ℂ in lx ×ˢ lx', p.1 ≠ p.2 := by
      refine h1.filter_mono ?_
      rw [nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
    have h3 : ∀ᶠ p : ℂ × ℂ in lx ×ˢ lx', p.1 ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H :=
      tendsto_fst.eventually (show ∀ᶠ v in lx, v ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H
        from self_mem_nhdsWithin)
    have h4 : ∀ᶠ p : ℂ × ℂ in lx ×ˢ lx', p.2 ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H :=
      tendsto_snd.eventually (show ∀ᶠ v in lx', v ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H
        from self_mem_nhdsWithin)
    filter_upwards [h2, h3, h4] with p a b c using ⟨b, c, a⟩
  have hPle : lx ×ˢ lx' ≤ 𝓝[chordDomain] ((x : ℂ), (x' : ℂ)) := by
    refine le_inf ?_ (le_principal_iff.2 (hmemP.mono fun p hp => hdomU _ hp.1 _ hp.2.1))
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  have tΛ : Tendsto (fun p : ℂ × ℂ => Λ p.1 p.2) (lx ×ˢ lx') (𝓝 (Λ x x')) :=
    (hΛ.1 _ hdomx).tendsto.mono_left hPle
  have tG : Tendsto (fun p : ℂ × ℂ => G p.1) (lx ×ˢ lx') (𝓝 (G x)) :=
    ((hBd _ hxρ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_fst
  have tG' : Tendsto (fun p : ℂ × ℂ => G p.2) (lx ×ˢ lx') (𝓝 (G x')) :=
    ((hBd _ hx'ρ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_snd
  have hGxne : G x ≠ G x' := hGne _ hxρ _ hx'ρ hxne
  have hGcl : ∀ y : ℝ, y ∈ Ioo (x0 - δ) (x0 + δ) → G y ∈ closure (halfDisk (r : ℝ)) := by
    intro y hy
    have hr := hreal y hy
    refine mem_closure_halfDisk ?_ (by rw [hr.1])
    have hGy : G y = (((G y).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [ofReal_re]
      · rw [ofReal_im]; exact hr.1
    rw [hGy, norm_real, Real.norm_eq_abs]
    exact abs_lt.2 hr.2.1
  have tL : Tendsto (fun p : ℂ × ℂ => L (G p.1) (G p.2)) (lx ×ˢ lx')
      (𝓝 (L (G x) (G x'))) := by
    have h1 := hL.1 (G x, G x') ⟨hGcl x hxI, hGcl x' hx'I, hGxne⟩
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tG.prodMk_nhds tG', ?_⟩)
    filter_upwards [hmemP] with p hp
    exact ⟨hcl _ hp.1, hcl _ hp.2.1, hGne _ hp.1.1 _ hp.2.1.1 hp.2.2⟩
  have hqr : 0 < ((G x' - G x) / ((x' : ℂ) - x)).re := hdd _ hxρ _ hx'ρ hxne
  have tq : Tendsto (fun p : ℂ × ℂ => ((G p.2 - G p.1) / (p.2 - p.1)).arg) (lx ×ˢ lx')
      (𝓝 (((G x' - G x) / ((x' : ℂ) - x)).arg)) := by
    have h1 : Tendsto (fun p : ℂ × ℂ => (G p.2 - G p.1) / (p.2 - p.1)) (lx ×ˢ lx')
        (𝓝 ((G x' - G x) / ((x' : ℂ) - x))) := by
      refine (tG'.sub tG).div ?_ (sub_ne_zero.2 hxne.symm)
      exact ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_snd).sub
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_fst)
    exact (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl hqr))).tendsto.comp h1
  have hq0 : ((G x' - G x) / ((x' : ℂ) - x)).arg = 0 := by
    have h1 : (G x' - G x).im = 0 := by
      rw [sub_im, (hreal x' hx'I).1, (hreal x hxI).1, sub_zero]
    have h2 : G x' - G x = (((G x' - G x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [ofReal_re]
      · rw [ofReal_im]; exact h1
    have h3 : (G x' - G x) / ((x' : ℂ) - x) = (((G x' - G x).re / (x' - x) : ℝ) : ℂ) := by
      rw [h2]; push_cast; rw [ofReal_re]
    rw [h3]
    refine arg_ofReal_of_nonneg ?_
    have h4 := hqr
    rw [h3, ofReal_re] at h4
    exact h4.le
  have tD : Tendsto (fun p : ℂ × ℂ => Λ p.1 p.2 - Λf p.1 p.2) (lx ×ˢ lx')
      (𝓝 (m * (2 * π))) := by
    have h1 := tΛ.sub (tL.add tq)
    have h2 : Λ x x' - (L (G x) (G x') + ((G x' - G x) / ((x' : ℂ) - x)).arg) = m * (2 * π) := by
      rw [hq0, hflat x x' hxm hx'm hxI hx'I hxx]; ring
    rwa [h2] at h1
  -- the number of turns is the same everywhere
  have hUpre := ((convex_ball (x0 : ℂ) ρ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hEF : ContinuousOn (fun w => Λ w w - (F (G w) + (deriv G w).arg))
      (ball (x0 : ℂ) ρ ∩ IGBlueprint.H) := by
    refine ContinuousOn.sub ?_ (ContinuousOn.add ?_ ?_)
    · exact hΛ.1.comp (f := fun w => (w, w))
        (continuous_id.prodMk continuous_id).continuousOn fun w hw => hdomU w hw w hw
    · exact hF.1.comp (fun w hw => ((hBd w hw.1).continuousAt).continuousWithinAt)
        fun w hw => (hup w (hUsub hw)).1
    · intro w hw
      have h1 : ContinuousAt (deriv G) w := (hGan.deriv _ (hBsub hw.1)).continuousAt
      have h2 : deriv G w ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (hBpos w hw.1))
      exact ((continuousAt_arg h2).comp h1).continuousWithinAt
  have hconst := const_of_turns hUpre hEF (fun a ha b hb => by
    obtain ⟨k1, hk1, -⟩ := hstep a ha
    obtain ⟨k2, hk2, -⟩ := hstep b hb
    exact ⟨k1 - k2, by rw [hk1, hk2]; push_cast; ring⟩)
  have hfinal : ∀ w ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H,
      Λ w w - (F (G w) + (deriv G w).arg) = m * (2 * π) := by
    intro w hw
    obtain ⟨n, hn, hoff⟩ := hstep w hw
    -- another point fixes the same number on every pair
    have hpair : ∀ a ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H, ∀ b ∈ ball (x0 : ℂ) ρ ∩ IGBlueprint.H,
        b ≠ a → Λ a b - Λf a b = n * (2 * π) := by
      intro a ha b hb hab
      obtain ⟨k, hk, hk'⟩ := hstep a ha
      have h1 : (k : ℝ) * (2 * π) = n * (2 * π) := by
        rw [← hk, ← hn]; exact hconst a ha w hw
      rw [hk' b hb hab, h1]
    have h1 : Tendsto (fun p : ℂ × ℂ => Λ p.1 p.2 - Λf p.1 p.2) (lx ×ˢ lx')
        (𝓝 (n * (2 * π))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmemP] with p hp
      exact (hpair _ hp.1 _ hp.2.1 hp.2.2.symm).symm
    rw [hn]
    exact tendsto_nhds_unique h1 tD
  refine ⟨ρ, hρ, hρδ, fun w hw => ?_⟩
  have := hfinal w hw
  linarith

/-- **The chart derivative on a side.** The lift of a chart's derivative near a
flat point is the phase of the side it lies on, up to the turns of the
traversal. -/
theorem value_on_face {U : Window} {b : PlaneRay} {T s q : ℝ} {e : Side} {c r : ℚ}
    {g ψ : ℂ → ℂ} {p : ℝ → ℝ} {A : ℂ × ℂ → ℝ}
    (h : ExitReg U b T) (hqT : q ≤ T) (hl : LogExterior b q ψ) (ha : Attached b q ψ A)
    (hf : SmallFace U b T s q e c r g p ψ)
    (he : reciprocalDisk (b.trace q) q (b.inv q))
    {f G : ℂ → ℂ} {z0 : ℂ} {x0 δ : ℝ} {m : ℤ} {u : Passage} {dir : Bool} {τ : ℝ → ℝ}
    {Λ : ℂ → ℂ → ℝ}
    (hδ : 0 < δ) (hx0 : x0 ∈ Ioo (-1 : ℝ) 1)
    (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hG : DifferentiableOn ℂ G (ball (x0 : ℂ) δ))
    (hup : ∀ w ∈ ball (x0 : ℂ) δ ∩ IGBlueprint.H, G w ∈ halfDisk r ∧ f w = g (G w) + z0)
    (hreal : ∀ y ∈ Ioo (x0 - δ) (x0 + δ), (G y).im = 0 ∧ (G y).re ∈ Ioo (-(r : ℝ)) r ∧
      p (G y).re = τ y ∧ 0 < (deriv G y).re ∧ (deriv G y).im = 0)
    (horient : (e = Side.left ∧ StrictMonoOn τ (Ioo (x0 - δ) (x0 + δ))) ∨
      (e = Side.right ∧ StrictAntiOn τ (Ioo (x0 - δ) (x0 + δ))))
    (hdir : if dir then StrictMonoOn τ (Ioo (-1) 1) else StrictAntiOn τ (Ioo (-1) 1))
    (hu : ∀ t t', t < t' → t' ≤ q → u.arg t t' = (oldLine b T).arg t t' + m * (2 * π))
    (hΛ : ChordLift f Λ)
    (hflat : ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ z' ∈ Ioo (-1 : ℝ) 1, z < z' →
      Λ z z' = argSel u dir τ z z') :
    ∃ δ' > 0, δ' ≤ δ ∧ ∀ w ∈ ball (x0 : ℂ) δ' ∩ IGBlueprint.H,
      Λ w w = bankF b q c g (G w) + (deriv G w).arg + m * (2 * π) := by
  obtain ⟨L, hPL, hF, hdiag, hbank⟩ := markFace h hqT hl ha hf
  have hfd' := hf.1
  -- the orientation of the chart is that of the side
  have hdir' : (dir = true ∧ e = Side.left) ∨ (dir = false ∧ e = Side.right) := by
    set d1 := min δ (min (x0 + 1) (1 - x0)) with hd1
    have h0 : 0 < d1 := lt_min hδ (lt_min (by linarith [hx0.1]) (by linarith [hx0.2]))
    have h1 : d1 ≤ δ := min_le_left _ _
    have h2 : d1 ≤ x0 + 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : d1 ≤ 1 - x0 := (min_le_right _ _).trans (min_le_right _ _)
    have a1 : x0 - d1 / 2 ∈ Ioo (x0 - δ) (x0 + δ) := ⟨by linarith, by linarith⟩
    have a2 : x0 + d1 / 2 ∈ Ioo (x0 - δ) (x0 + δ) := ⟨by linarith, by linarith⟩
    have b1 : x0 - d1 / 2 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith [hx0.2]⟩
    have b2 : x0 + d1 / 2 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx0.1], by linarith⟩
    have hlt : x0 - d1 / 2 < x0 + d1 / 2 := by linarith
    rcases horient with ⟨he1, hm⟩ | ⟨he1, hm⟩ <;> cases hd : dir
    · simp [hd] at hdir
      exact absurd (hm a1 a2 hlt) (not_lt.2 (hdir b1 b2 hlt).le)
    · exact Or.inl ⟨rfl, he1⟩
    · exact Or.inr ⟨rfl, he1⟩
    · simp [hd] at hdir
      exact absurd (hm a1 a2 hlt) (not_lt.2 (hdir b1 b2 hlt).le)
  have hfl : ∀ x x' : ℝ, x ∈ Ioo (-1 : ℝ) 1 → x' ∈ Ioo (-1 : ℝ) 1 →
      x ∈ Ioo (x0 - δ) (x0 + δ) → x' ∈ Ioo (x0 - δ) (x0 + δ) → x < x' →
      Λ x x' = L (G x) (G x') + m * (2 * π) := by
    intro x x' hx hx' hxI hx'I hxx
    have r1 := hreal x hxI
    have r2 := hreal x' hx'I
    have g1 : G x = (((G x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [ofReal_re]
      · rw [ofReal_im]; exact r1.1
    have g2 : G x' = (((G x').re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [ofReal_re]
      · rw [ofReal_im]; exact r2.1
    have q1 : τ x < q := by rw [← r1.2.2.1]; exact hfd'.2.2.2.2.2.2.2.2.1 r1.2.1
    have q2 : τ x' < q := by rw [← r2.2.2.1]; exact hfd'.2.2.2.2.2.2.2.2.1 r2.2.1
    rw [hflat x hx x' hx' hxx]
    rcases hdir' with ⟨hd, he1⟩ | ⟨hd, he1⟩
    · simp [hd] at hdir
      have htt : τ x < τ x' := hdir hx hx' hxx
      have hpp : p (G x).re < p (G x').re := by rw [r1.2.2.1, r2.2.2.1]; exact htt
      have h1 := faceSecant h hqT hl ha hf _ r1.2.1 _ r2.2.1 hpp
      rw [r1.2.2.1, r2.2.2.1, he1] at h1
      have hne : (G x).re ≠ (G x').re := fun hh => by
        rw [hh] at hpp; exact lt_irrefl _ hpp
      have h2 := hbank _ r1.2.1 _ r2.2.1 hne
      rw [← g1, ← g2] at h2
      rw [← g1, ← g2] at h1
      show (if dir then u.arg (τ x) (τ x') else u.arg (τ x') (τ x) - π) = _
      rw [if_pos hd, hu _ _ htt q2.le, h1, h2]
      simp only [Side.select, reduceCtorEq, reduceIte]
      ring
    · simp [hd] at hdir
      have htt : τ x' < τ x := hdir hx hx' hxx
      have hpp : p (G x').re < p (G x).re := by rw [r1.2.2.1, r2.2.2.1]; exact htt
      have h1 := faceSecant h hqT hl ha hf _ r2.2.1 _ r1.2.1 hpp
      rw [r1.2.2.1, r2.2.2.1, he1] at h1
      have hne : (G x').re ≠ (G x).re := fun hh => by
        rw [hh] at hpp; exact lt_irrefl _ hpp
      have h2 := hbank _ r2.2.1 _ r1.2.1 hne
      rw [← g1, ← g2] at h2
      rw [← g1, ← g2] at h1
      have hGne : G x ≠ G x' := fun hh => hne (by rw [hh])
      have hcl : ∀ y : ℝ, y ∈ Ioo (x0 - δ) (x0 + δ) → G y ∈ closure (halfDisk (r : ℝ)) := by
        intro y hy
        have hr := hreal y hy
        refine mem_closure_halfDisk ?_ (by rw [hr.1])
        have hGy : G y = (((G y).re : ℝ) : ℂ) := by
          apply Complex.ext
          · rw [ofReal_re]
          · rw [ofReal_im]; exact hr.1
        rw [hGy, norm_real, Real.norm_eq_abs]
        exact abs_lt.2 hr.2.1
      have hsym : L (G x) (G x') = L (G x') (G x) :=
        (hPL.2 _ (hcl x hxI) _ (hcl x' hx'I) hGne).2
      show (if dir then u.arg (τ x) (τ x') else u.arg (τ x') (τ x) - π) = _
      rw [if_neg (by simp [hd]), hu _ _ htt q1.le, h1, hsym, h2]
      simp only [Side.select, reduceCtorEq, reduceIte]
      ring
  exact lift_on_face hδ hsub hfd hfd'.2.2.2.1 hPL hF hdiag (face_differentiableOn he hfd') hG hup
    (fun y hy => ⟨(hreal y hy).1, (hreal y hy).2.1, (hreal y hy).2.2.2.1,
      (hreal y hy).2.2.2.2⟩) hΛ hfl

theorem cis_ne_of_close {a b : ℝ} (h0 : a ≠ b) (h1 : |a - b| < 2 * π) : cis a ≠ cis b := by
  intro h
  unfold cis at h
  obtain ⟨n, h2⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h3 := congrArg Complex.im h2
  simp at h3
  have h4 : a - b = n * (2 * π) := by linarith
  have hπ : 0 < 2 * π := by positivity
  rw [h4, abs_mul, abs_of_pos hπ] at h1
  have h5 : |(n : ℝ)| < 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hπ.le
    linarith
  have h6 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h5
    exact Int.abs_lt_one_iff.1 this
  rw [h6, Int.cast_zero, zero_mul, sub_eq_zero] at h4
  exact h0 h4

/-- **The boundary value of the mean on a side.** With the side's phase, the
value and the logarithm taken out, the grounded mean tends to `∓λ`. -/
theorem mean_face {U : Window} {b : PlaneRay} {T s q : ℝ} {e : Side} {c r : ℚ}
    {g ψ : ℂ → ℂ} {t : ℝ → ℝ} {p : Seed} (hp : p.good)
    (h : ExitReg U b T) (hqT : q ≤ T) (hl : LogExterior b q ψ)
    (hf : SmallFace U b T s q e c r g t ψ)
    (he : reciprocalDisk (b.trace q) q (b.inv q))
    {x1 : ℝ} (hx1 : x1 ∈ Ioo (-(r : ℝ)) r) :
    Tendsto (fun v => b.mean p q (g v) - p.σ * bankF b q c g v
        - p.A * (ψ (faceW b q c v)).im - p.b * (ψ (faceW b q c v)).re)
      (𝓝[halfDisk r] (x1 : ℂ)) (𝓝 (e.select (-lam p.q) (lam p.q))) := by
  have hfd := hf.1
  set H : ℂ → ℝ := fun v => (b.lifted p.ρ q).harmonic p.q p.C (exp (I * ((c : ℂ) + v)))
      + p.r / fullTurn * ((c : ℝ) + v.re) - p.b * v.im - p.σ * π / 2 with hH
  have hEq : ∀ v ∈ halfDisk (r : ℝ), b.mean p q (g v) - p.σ * bankF b q c g v
      - p.A * (ψ (faceW b q c v)).im - p.b * (ψ (faceW b q c v)).re = H v := by
    intro v hv
    have hv0 : (0 : ℝ) < v.im := hv.1
    have hw : faceW b q c v ∈ rightHP := by
      show 0 < (faceW b q c v).re
      simpa [faceW] using hv0
    have hexp : exp (ψ (faceW b q c v)) = g v := (hf.2.2.1 v (subset_closure hv)).1
    have hD : diskLogPt b q (faceW b q c v) = g v := (hl.2.2.2.1 _ hw).1.symm.trans hexp
    have hext : g v ∈ b.exterior q := hD ▸ (hl.2.2.2.1 _ hw).2.1
    have hj : b.jCoord q (g v) = exp (I * ((c : ℂ) + v)) := by
      rw [face_value hfd hv]; exact jCoord_chart he (face_point_mem hv)
    have hQ : qLog b q (g v) = ψ (faceW b q c v) - q + I * ((c : ℂ) + v) := by
      have h1 := hl.2.2.1 _ hw
      rw [hD] at h1
      rw [h1]
      unfold faceW
      ring
    have hQi : (qLog b q (g v)).im = (ψ (faceW b q c v)).im + ((c : ℝ) + v.re) := by
      rw [hQ]; simp
    have hQr : (qLog b q (g v)).re = (ψ (faceW b q c v)).re - q - v.im := by
      rw [hQ]; simp; ring
    have hm : b.mean p q (g v) = (b.lifted p.ρ q).harmonic p.q p.C (exp (I * ((c : ℂ) + v)))
        + (p.a * (qLog b q (g v)).im - p.σ * (lLog b q (g v)).im
          + p.b * (qLog b q (g v)).re + p.b * q - π * p.σ) := by
      rw [PlaneRay.mean, if_pos hext, PlaneRay.extMean, hj]
      rfl
    have hF : bankF b q c g v = 2 * (qLog b q (g v)).im - (lLog b q (g v)).im - π
        - ((c : ℝ) + v.re) + π / 2 := rfl
    rw [hm, hF, hQi, hQr, hH]
    have ha : p.a = 2 * p.σ + p.A := rfl
    have hA : p.r / fullTurn = p.A + p.σ := by unfold Seed.A; ring
    dsimp only
    rw [ha, hA]
    ring
  have hX : b.X q ∈ Icc 0 fullTurn := (h.1.1.2.2.2 q hqT).1
  have hin : inSector b q e ((c : ℝ) + x1) := (hfd.2.2.2.2.2.2.2.2.2.2.1 x1 hx1).2.1
  have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1
  have hπ : 0 < π := Real.pi_pos
  have hft : fullTurn = 2 * π := rfl
  -- the point of the circle which the flat side sees
  have key : cis ((c : ℝ) + x1) ≠ cis (-b.U q) ∧ cis ((c : ℝ) + x1) ≠ cis (-b.V q) ∧
      (b.lifted p.ρ q).harmonic p.q p.C (cis ((c : ℝ) + x1))
        + p.r / fullTurn * ((c : ℝ) + x1) - p.σ * π / 2
        = e.select (-lam p.q) (lam p.q) := by
    have hV : b.V q = b.U q + b.X q := rfl
    have hlam : lam p.q = π / Real.sqrt p.q := by simp [lam, InteractingSLE.sleLambda]
    have hr : p.r = (p.ρ + 2) * (π / Real.sqrt p.q) := by rw [Seed.r, hlam]
    have hfl : p.r / fullTurn * fullTurn = p.r := div_mul_cancel₀ _ (by rw [hft]; positivity)
    cases e with
    | left =>
      have hin' : (c : ℝ) + x1 + b.U q ∈ Ioo (-(b.X q)) 0 := by
        simpa [inSector, Side.select] using hin
      have hx : (c : ℝ) + x1 + b.U q + fullTurn ∈ Ioo 0 fullTurn :=
        ⟨by linarith [hin'.1, hX.2], by linarith [hin'.2]⟩
      have hgt : fullTurn - b.X q < (c : ℝ) + x1 + b.U q + fullTurn := by linarith [hin'.1]
      have h1 := N29_1.reciprocal_boundary_mean hp (b.U q) (b.X q) hX hx hgt.ne'
      have hcis : cis ((c : ℝ) + x1 + b.U q + fullTurn - b.U q) = cis ((c : ℝ) + x1) := by
        rw [show (c : ℝ) + x1 + b.U q + fullTurn - b.U q = (c : ℝ) + x1 + 2 * π by
          rw [hft]; ring]
        unfold cis
        rw [ofReal_add, add_mul, exp_add,
          show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring,
          Complex.exp_two_pi_mul_I, mul_one]
      rw [hcis, if_neg (not_lt.2 hgt.le)] at h1
      refine ⟨cis_ne_of_close (fun hc => ?_) ?_, cis_ne_of_close (fun hc => ?_) ?_, ?_⟩
      · linarith [hin'.2]
      · rw [abs_lt, ← hft]
        constructor <;> linarith [hin'.1, hin'.2, hX.2]
      · rw [hV] at hc; linarith [hin'.1]
      · rw [hV, abs_lt, ← hft]
        constructor <;> linarith [hin'.1, hin'.2, hX.1, hX.2]
      · have hL : b.lifted p.ρ q = CircleWord.reciprocal (-b.U q) (-(b.U q + b.X q)) p.ρ := rfl
        rw [hL, h1]
        have h2 : p.r / fullTurn * ((c : ℝ) + x1 + b.U q + fullTurn - b.U q)
            = p.r / fullTurn * ((c : ℝ) + x1) + p.r := by
          rw [show (c : ℝ) + x1 + b.U q + fullTurn - b.U q = (c : ℝ) + x1 + fullTurn by ring,
            mul_add, hfl]
        rw [h2]
        simp only [Side.select, if_pos]
        rw [Seed.C, hlam, hr]
        ring
    | right =>
      have hin' : (c : ℝ) + x1 + b.U q ∈ Ioo 0 (fullTurn - b.X q) := by
        simpa [inSector, Side.select] using hin
      have hx : (c : ℝ) + x1 + b.U q ∈ Ioo 0 fullTurn :=
        ⟨hin'.1, by linarith [hin'.2, hX.1]⟩
      have h1 := N29_1.reciprocal_boundary_mean hp (b.U q) (b.X q) hX hx hin'.2.ne
      rw [add_sub_cancel_right, if_pos hin'.2, add_zero] at h1
      refine ⟨cis_ne_of_close (fun hc => ?_) ?_, cis_ne_of_close (fun hc => ?_) ?_, ?_⟩
      · linarith [hin'.1]
      · rw [abs_lt, ← hft]
        constructor <;> linarith [hin'.1, hin'.2, hX.1]
      · rw [hV] at hc; linarith [hin'.1, hin'.2, hX.1, hX.2]
      · rw [hV, abs_lt, ← hft]
        constructor <;> linarith [hin'.1, hin'.2, hX.1, hX.2]
      · have hL : b.lifted p.ρ q = CircleWord.reciprocal (-b.U q) (-(b.U q + b.X q)) p.ρ := rfl
        rw [hL, h1]
        simp only [Side.select, reduceCtorEq, if_false]
        rw [Seed.C, hlam, hr]
        ring
  have hz : exp (I * ((c : ℂ) + (x1 : ℂ))) = cis ((c : ℝ) + x1) := by
    unfold cis; congr 1; push_cast; ring
  have hHc : ContinuousAt H (x1 : ℂ) := by
    have h1 : ContinuousAt (fun v : ℂ => exp (I * ((c : ℂ) + v))) (x1 : ℂ) :=
      (continuous_exp.comp (continuous_const.mul
        (continuous_const.add continuous_id))).continuousAt
    have h2 : ContinuousAt ((b.lifted p.ρ q).harmonic p.q p.C) (exp (I * ((c : ℂ) + x1))) := by
      rw [hz]
      refine harmonic_continuousAt _ _ _ ?_ key.1 fun i => ?_
      · rw [cis, norm_exp_ofReal_mul_I]
      · have h3 : (b.lifted p.ρ q).v i = -b.V q :=
          congrArg Prod.fst (List.mem_singleton.1 (List.get_mem _ i))
        rw [h3]; exact key.2.1
    have h4 : ContinuousAt
        (fun v : ℂ => (b.lifted p.ρ q).harmonic p.q p.C (exp (I * ((c : ℂ) + v)))) (x1 : ℂ) :=
      ContinuousAt.comp (f := fun v : ℂ => exp (I * ((c : ℂ) + v)))
        (g := (b.lifted p.ρ q).harmonic p.q p.C) h2 h1
    refine ((h4.add ?_).sub ?_).sub continuousAt_const
    · exact continuousAt_const.mul (continuousAt_const.add continuous_re.continuousAt)
    · exact continuousAt_const.mul continuous_im.continuousAt
  have hval : H (x1 : ℂ) = e.select (-lam p.q) (lam p.q) := by
    rw [hH, ← key.2.2]
    dsimp only
    rw [hz, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have hT : Tendsto H (𝓝[halfDisk r] (x1 : ℂ)) (𝓝 (e.select (-lam p.q) (lam p.q))) :=
    hval ▸ hHc.tendsto.mono_left nhdsWithin_le_nhds
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv using (hEq v hv).symm

/-- **The global logarithm on a side.** A logarithm of `w - z0` which agrees at
the flat point with the lifted tip does so, with the same turns, near it. -/
theorem log_on_face {b : PlaneRay} {q : ℝ} {c r : ℚ} {f g G ψ lg : ℂ → ℂ} {O : Set ℂ}
    {z0 z1 : ℂ} {x0 δ : ℝ} {m : ℤ} (hO : IsOpen O) (hlg : DifferentiableOn ℂ lg O)
    (hexp : ∀ w ∈ O, exp (lg w) = w - z0) (hz1 : z1 ∈ O) (hδ : 0 < δ)
    (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hf : ContinuousOn f (halfDisk 1))
    (hG : ContinuousOn G (ball (x0 : ℂ) δ))
    (hup : ∀ w ∈ ball (x0 : ℂ) δ ∩ IGBlueprint.H, G w ∈ halfDisk r ∧ f w = g (G w) + z0)
    (hψ : ContinuousOn (ψ ∘ faceW b q c) (closure (halfDisk r)))
    (hψg : ∀ v ∈ halfDisk (r : ℝ), exp (ψ (faceW b q c v)) = g v)
    (hG0 : G x0 ∈ closure (halfDisk (r : ℝ)))
    (hlim : Tendsto f (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 z1))
    (hmark : lg z1 = ψ (faceW b q c (G x0)) + m * (2 * π * I)) :
    ∃ δ' > 0, δ' ≤ δ ∧ ∀ w ∈ ball (x0 : ℂ) δ' ∩ IGBlueprint.H,
      f w ∈ O ∧ lg (f w) = ψ (faceW b q c (G w)) + m * (2 * π * I) := by
  have h1 : ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), f w ∈ O := hlim.eventually (hO.mem_nhds hz1)
  obtain ⟨δ1, hδ1, hsub1⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set ρ := min δ1 δ with hρdef
  have hρ : 0 < ρ := lt_min hδ1 hδ
  have hρδ : ρ ≤ δ := min_le_right _ _
  set S := ball (x0 : ℂ) ρ ∩ IGBlueprint.H with hS
  have hSsub : S ⊆ ball (x0 : ℂ) δ ∩ IGBlueprint.H :=
    inter_subset_inter_left _ (ball_subset_ball hρδ)
  have hSO : ∀ w ∈ S, f w ∈ O := fun w hw =>
    hsub1 ⟨ball_subset_ball (min_le_left _ _) hw.1, hsub (hSsub hw)⟩
  have hSpre : IsPreconnected S :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  set E : ℂ → ℂ := fun w => lg (f w) - ψ (faceW b q c (G w)) with hE
  have hEc : ContinuousOn E S := by
    refine (hlg.continuousOn.comp (hf.mono (hSsub.trans hsub)) hSO).sub ?_
    exact hψ.comp (hG.mono (inter_subset_left.trans (ball_subset_ball hρδ)))
      fun w hw => subset_closure (hup w (hSsub hw)).1
  have hEint : ∀ w ∈ S, ∃ n : ℤ, E w = n * (2 * π * I) := by
    intro w hw
    have h2 : exp (lg (f w)) = exp (ψ (faceW b q c (G w))) := by
      rw [hexp _ (hSO w hw), hψg _ (hup w (hSsub hw)).1, (hup w (hSsub hw)).2,
        add_sub_cancel_right]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    exact ⟨n, by rw [hE]; dsimp only; rw [hn]; ring⟩
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have him : ∀ w ∈ S, ∀ n : ℤ, E w = n * (2 * π * I) → (E w).im = n * (2 * π) := by
    intro w _ n hn
    rw [hn]; simp
  have hconst : ∀ a ∈ S, ∀ a' ∈ S, (E a).im = (E a').im := by
    refine const_of_turns hSpre (continuous_im.comp_continuousOn hEc) fun a ha a' ha' => ?_
    obtain ⟨n, hn⟩ := hEint a ha
    obtain ⟨n', hn'⟩ := hEint a' ha'
    exact ⟨n - n', by rw [him a ha n hn, him a' ha' n' hn']; push_cast; ring⟩
  have hne : (𝓝[S] (x0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (isOpen_ball.inter_closure ⟨mem_ball_self hρ, ?_⟩)
    have h3 : (x0 : ℂ) ∈ closure {z : ℂ | (0 : ℝ) < z.im} := by
      rw [Complex.closure_setOf_lt_im]; simp
    exact h3
  have hle : 𝓝[S] (x0 : ℂ) ≤ 𝓝[halfDisk 1] (x0 : ℂ) :=
    nhdsWithin_mono _ (hSsub.trans hsub)
  have hlimE : Tendsto E (𝓝[S] (x0 : ℂ)) (𝓝 (m * (2 * π * I))) := by
    have t1 : Tendsto (fun w => lg (f w)) (𝓝[S] (x0 : ℂ)) (𝓝 (lg z1)) :=
      (hlg.continuousOn.continuousAt (hO.mem_nhds hz1)).tendsto.comp (hlim.mono_left hle)
    have t2 : Tendsto (fun w => ψ (faceW b q c (G w))) (𝓝[S] (x0 : ℂ))
        (𝓝 (ψ (faceW b q c (G x0)))) := by
      have hGc : ContinuousAt G (x0 : ℂ) := hG.continuousAt (ball_mem_nhds _ hδ)
      have t3 : Tendsto G (𝓝[S] (x0 : ℂ)) (𝓝[closure (halfDisk (r : ℝ))] (G x0)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hGc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact subset_closure (hup w (hSsub hw)).1
      exact (hψ _ hG0).tendsto.comp t3
    have := t1.sub t2
    rwa [hmark, add_sub_cancel_left] at this
  refine ⟨ρ, hρ, hρδ, fun w hw => ⟨hSO w hw, ?_⟩⟩
  obtain ⟨n, hn⟩ := hEint w hw
  have h3 : (E w).im = m * (2 * π) := by
    have t4 : Tendsto (fun a => (E a).im) (𝓝[S] (x0 : ℂ)) (𝓝 (E w).im) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a ha using (hconst a ha w hw).symm
    have t5 := (continuous_im.tendsto _).comp hlimE
    have h4 := tendsto_nhds_unique t4 t5
    simpa using h4
  have h5 : (n : ℝ) = (m : ℝ) := by
    have := (him w hw n hn).symm.trans h3
    exact mul_right_cancel₀ h2π this
  have h6 : n = m := by exact_mod_cast h5
  rw [h6, hE] at hn
  dsimp only at hn
  rw [← hn]; ring

end IGBlueprint.Lib.N27_5
