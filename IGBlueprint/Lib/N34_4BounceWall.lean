import IGBlueprint.Lib.N34_4BounceHelpers

/-!
# Node 34.4: the helper wall at a contact from inside (FACT 2 of the bounce step)

`wall_helper_of`: the ray `u` meets the wall `z` from one side of it at the time `r₁` of `z`. There is a ray of the
angle of the wall, from a dyadic point, which joins the wall just before the contact in both samples and has not been at
the contact point before. The wall may lie on the edge of the window, so the field alone does not tell that the helper
joins the wall in the second sample. The one input for this is `HB`: the bounce step for a ray and a wall of the same
angle which are both new at their contact (`bounce_fresh` and `bounce_land`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N31_7Fin (Sim)
open IGBlueprint.Lib.N27_3Fin (Straight)
open IGBlueprint.Lib.N32_1Fin (World pth)
open IGBlueprint.Lib.N32_2Fin (pth_ne)

/-! ### Simple times and new points -/

theorem sim_nhds {x : ℝ → ℂ} {u : ℂ} (hx : Ridge x u) {t : ℝ} (h : Sim x t) : ∀ᶠ t' in 𝓝 t, Sim x t' := by
  obtain ⟨d, hd, hc, hi⟩ := hx.arc t
  have h0 := h (Ioo (t - d) (t + d)) (Ioo_mem_nhds (by linarith) (by linarith))
  have h1 : ∀ᶠ t' in 𝓝 t, x t' ∈ (closure (x '' (Ioo (t - d) (t + d))ᶜ))ᶜ :=
    hx.cont.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h0)
  filter_upwards [h1, Ioo_mem_nhds (show t - d < t by linarith) (show t < t + d by linarith)] with t' h2 h3
  intro M hM hc'
  obtain ⟨a, b, hab, hM'⟩ := mem_nhds_iff_exists_Ioo_subset.1 hM
  have hsub : x '' Mᶜ ⊆ x '' (Icc (t - d) (t + d) \ Ioo a b) ∪ x '' (Ioo (t - d) (t + d))ᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    by_cases hr' : r ∈ Ioo (t - d) (t + d)
    · exact Or.inl ⟨r, ⟨Ioo_subset_Icc_self hr', fun h => hr (hM' h)⟩, rfl⟩
    · exact Or.inr ⟨r, hr', rfl⟩
  have h4 := closure_mono hsub hc'
  rw [closure_union] at h4
  rcases h4 with h4 | h4
  · have hcl : IsClosed (x '' (Icc (t - d) (t + d) \ Ioo a b)) :=
      ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hc.mono diff_subset)).isClosed
    rw [hcl.closure_eq] at h4
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := h4
    exact hr2 (hi hr1 (Ioo_subset_Icc_self h3) hr3 ▸ hab)
  · exact h2 h4

theorem fresh_window {x : ℝ → ℂ} (hc : Continuous x) {α β r : ℝ} (hi : InjOn x (Icc α β)) (hr : r ∈ Icc α β)
    (hout : x r ∉ closure (x '' (Ioo α β)ᶜ)) : ∀ a < r, x r ∉ closure (x '' Iic a) := by
  intro a ha h
  have hsub : x '' Iic a ⊆ x '' Icc α a ∪ x '' (Ioo α β)ᶜ := by
    rintro _ ⟨q, hq, rfl⟩
    by_cases hq' : q ∈ Ioo α β
    · exact Or.inl ⟨q, ⟨hq'.1.le, hq⟩, rfl⟩
    · exact Or.inr ⟨q, hq', rfl⟩
  have h4 := closure_mono hsub h
  rw [closure_union, ((isCompact_Icc.image hc).isClosed).closure_eq] at h4
  rcases h4 with ⟨q, hq, hqr⟩ | h4
  · have := hi ⟨hq.1, hq.2.trans (ha.le.trans hr.2)⟩ hr hqr
    exact absurd (this ▸ hq.2) (not_le.2 ha)
  · exact hout h4

/-- A ray which stays in `K` and then runs along `X` reaches the point `X r₁` for the first time. -/
theorem fresh_of {y X : ℝ → ℂ} (hX : Continuous X) (g : ℝ ≃o ℝ) {K : Set ℂ} (hK : IsClosed K) {a b m r₁ : ℝ}
    (hp : X r₁ ∉ K) (h1 : ∀ q ≤ a, y q ∈ K) (h2 : ∀ q ∈ Icc a b, y q = X (g q)) (hga : g a = m) (hgb : g b = r₁)
    (hmr : m ≤ r₁) (hi : InjOn X (Icc m r₁)) : ∀ r < b, y b ∉ closure (y '' Iic r) := by
  intro r hr h
  have hab : a ≤ b := by rw [← g.le_iff_le, hga, hgb]; exact hmr
  rw [h2 b ⟨hab, le_rfl⟩, hgb] at h
  have hsub : y '' Iic r ⊆ K ∪ X '' Icc m (g r) := by
    rintro _ ⟨q, hq, rfl⟩
    rcases le_total q a with hqa | hqa
    · exact Or.inl (h1 q hqa)
    · exact Or.inr ⟨g q, ⟨hga ▸ g.monotone hqa, g.monotone hq⟩, (h2 q ⟨hqa, (mem_Iic.1 hq).trans hr.le⟩).symm⟩
  have h4 := closure_mono hsub h
  rw [closure_union, hK.closure_eq, ((isCompact_Icc.image hX).isClosed).closure_eq] at h4
  rcases h4 with h4 | ⟨s, hs, hsr⟩
  · exact hp h4
  have hlt : g r < r₁ := hgb ▸ g.strictMono hr
  have := hi ⟨hs.1, hs.2.trans hlt.le⟩ ⟨hmr, le_rfl⟩ hsr
  exact absurd (this ▸ hs.2) (not_le.2 hlt)

/-! ### Straightenings -/

/-- A straightening near one time of a path, moved along the real line, straightens it at a nearby time. -/
theorem straight_shift {x : ℝ → ℂ} {f : Flattening} {r₀ r : ℝ} (hf : f.straight (pass x) r₀) {N : Set ℝ}
    (hN : N ∈ 𝓝 r) (hmono : StrictMonoOn (fun t => (f.F (x t)).re) N) (hre : ∀ t ∈ N, (f.F (x t)).im = 0) :
    ∃ f' : Flattening, f'.straight (pass x) r ∧ ∀ p, (f'.F p).im = (f.F p).im := by
  have h0 : (f.F (x r)).im = 0 := hre r (mem_of_mem_nhds hN)
  refine ⟨⟨f.F.trans (Homeomorph.addRight (-(f.F (x r)))), f.L⟩, ⟨⟨hf.1.1, fun z hz w hw hzw => ?_⟩, ?_, N, hN,
    fun a ha b hb hab => ?_, fun t ht => ?_⟩, fun p => ?_⟩
  · have h1 := hf.1.2 z hz w hw hzw
    have h2 : (f.F w + -(f.F (x r))) - (f.F z + -(f.F (x r))) = f.F w - f.F z := by ring
    change ArgOf (f.L z w) (((f.F w + -(f.F (x r))) - (f.F z + -(f.F (x r)))) / (w - z)) ∧ f.L z w = f.L w z
    rw [h2]
    exact h1
  · change f.F (x r) + -(f.F (x r)) = 0
    exact add_neg_cancel _
  · change (f.F (x a) + -(f.F (x r))).re < (f.F (x b) + -(f.F (x r))).re
    rw [Complex.add_re, Complex.add_re]
    have h1 := hmono ha hb hab
    dsimp only at h1
    linarith
  · change (f.F (x t) + -(f.F (x r))).im = 0
    rw [Complex.add_im, Complex.neg_im, hre t ht, h0]
    simp
  · change (f.F p + -(f.F (x r))).im = (f.F p).im
    rw [Complex.add_im, Complex.neg_im, h0]
    simp

/-- Two straightenings of one path at one time have the same sides. -/
theorem sides_agree {x : ℝ → ℂ} {f f' : Flattening} {r : ℝ} (hf : f.straight (pass x) r)
    (hf' : f'.straight (pass x) r) (hx : LocArc x r) : ∀ᶠ z in 𝓝 (x r),
      (0 < (f.F z).im ↔ 0 < (f'.F z).im) ∧ ((f.F z).im < 0 ↔ (f'.F z).im < 0) := by
  obtain ⟨d₀, hd₀, hc, -⟩ := hx
  obtain ⟨-, h0, N, hN, hmono, hreal⟩ := id hf
  obtain ⟨-, h0', N', hN', hmono', hreal'⟩ := id hf'
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN hN')
  obtain ⟨d, hd, hdd, hdε⟩ : ∃ d > 0, d ≤ d₀ ∧ d ≤ ε / 2 :=
    ⟨min d₀ (ε / 2), lt_min hd₀ (by linarith), min_le_left _ _, min_le_right _ _⟩
  have h2 : Icc (r - d) (r + d) ⊆ N ∩ N' := fun u hu => hεN (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have h3 : Icc (r - d) (r + d) ⊆ Icc (r - d₀) (r + d₀) := Icc_subset_Icc (by linarith) (by linarith)
  have hF : Straight f.F (pass x).pos r d :=
    ⟨hd, h0, hmono.mono (h2.trans inter_subset_left), fun u hu => hreal u (h2 hu).1⟩
  have hF' : Straight f'.F (pass x).pos r d :=
    ⟨hd, h0', hmono'.mono (h2.trans inter_subset_right), fun u hu => hreal' u (h2 hu).2⟩
  have hcx : ContinuousOn (pass x).pos (Icc (r - d) (r + d)) := hc.mono h3
  refine N27_3Fin.same_side hf.1 hf'.1 univ_mem f'.F.continuous.continuousOn hF hF' hcx ?_
  filter_upwards [hF'.on_arc hcx] with z hz h0
  obtain ⟨u, hu, rfl⟩ := hz h0
  exact hF.real u hu

/-- A ray of the same family which starts on one side of a wall stays on the closed side of it. -/
theorem stays_side {X y : ℝ → ℂ} {z v : ℂ} (hX : Ridge X z) (hy : Ridge y v)
    (hcr : ∀ s t, X s = y t → CR X y s t) (f : Flattening) (d : Side) (T : ℝ) (hv : 0 < d.sign * (f.F v).im)
    (hline : ∀ q ≤ T, (f.F (y q)).im = 0 → ∃ r, X r = y q ∧
      ∃ f' : Flattening, f'.straight (pass X) r ∧ ∀ p, (f'.F p).im = (f.F p).im) :
    ∀ q ≤ T, 0 ≤ d.sign * (f.F (y q)).im := by
  intro q₁ hq₁
  by_contra hneg
  rw [not_le] at hneg
  set g : ℝ → ℝ := fun q => d.sign * (f.F (y q)).im with hg
  have hgc : Continuous g := continuous_const.mul (Complex.continuous_im.comp (f.F.continuous.comp hy.cont))
  have hbot : ∀ᶠ q in atBot, 0 < g q := by
    have h1 : Tendsto g atBot (𝓝 (d.sign * (f.F v).im)) :=
      (continuous_const.mul (Complex.continuous_im.comp f.F.continuous)).continuousAt.tendsto.comp hy.bot
    exact h1.eventually (eventually_gt_nhds hv)
  obtain ⟨B, hB⟩ := eventually_atBot.1 hbot
  set Z : Set ℝ := {q | q ≤ T ∧ g q < 0} with hZ
  have hne : Z.Nonempty := ⟨q₁, hq₁, hneg⟩
  have hbdd : BddBelow Z := ⟨B, fun q hq => by
    by_contra h
    exact absurd hq.2 (not_lt.2 (hB q (not_le.1 h).le).le)⟩
  set q₂ := sInf Z with hq₂
  have hq₂T : q₂ ≤ T := (csInf_le hbdd ⟨hq₁, hneg⟩).trans hq₁
  have hbefore : ∀ u < q₂, 0 ≤ g u := fun u hu => by
    by_contra h
    exact absurd (csInf_le hbdd ⟨(hu.le.trans hq₂T), not_le.1 h⟩) (not_le.2 hu)
  have h0 : g q₂ = 0 := by
    refine le_antisymm ?_ ?_
    · have h1 : Z ⊆ {q | g q ≤ 0} := fun q hq => hq.2.le
      exact (isClosed_le hgc continuous_const).closure_subset_iff.2 h1 (csInf_mem_closure hne hbdd)
    · have h1 : Iio q₂ ⊆ {q | 0 ≤ g q} := fun u hu => hbefore u hu
      have h2 : q₂ ∈ closure (Iio q₂) := by rw [closure_Iio]; exact self_mem_Iic
      exact (isClosed_le continuous_const hgc).closure_subset_iff.2 h1 h2
  have hds : d.sign ≠ 0 := by cases d <;> simp [Side.sign]
  have him : (f.F (y q₂)).im = 0 := (mul_eq_zero.1 h0).resolve_left hds
  obtain ⟨r, hr, f', hf', him'⟩ := hline q₂ hq₂T him
  have hafter : ∀ κ > 0, ∃ u, q₂ ≤ u ∧ u < q₂ + κ ∧ g u < 0 := fun κ hκ => by
    obtain ⟨u, hu, hu'⟩ := exists_lt_of_csInf_lt hne (show sInf Z < q₂ + κ by rw [← hq₂]; linarith)
    exact ⟨u, csInf_le hbdd hu, hu', hu.2⟩
  have CRq := hcr r q₂ hr
  have hfwd : ¬ Co X y r q₂ := by
    rintro ⟨u, hu, φ, hφ, hF⟩
    obtain ⟨-, -, N, hN, -, hreal⟩ := id hf'
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    -- a time `a` just after `r` with all of `[r, a]` on the line
    obtain ⟨a, har, hau, haε⟩ : ∃ a, r < a ∧ a ≤ u ∧ a < r + ε := by
      have h2 : r < min u (r + ε / 2) := lt_min hu (by linarith)
      exact ⟨min u (r + ε / 2), h2, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
    have hamem : a ∈ Icc r u := ⟨har.le, hau⟩
    -- every time of `y` just after `q₂` is a time of the wall
    have hφa : q₂ < φ a := hφ ▸ hF.mono ⟨le_rfl, hu.le⟩ hamem har
    obtain ⟨w, hw1, hw2, hw3⟩ := hafter (φ a - q₂) (by linarith)
    have hcont : ContinuousOn φ (Icc r a) := hF.cont.mono (Icc_subset_Icc_right hau)
    have hw4 : w ∈ Icc (φ r) (φ a) := ⟨by rw [hφ]; exact hw1, by linarith⟩
    obtain ⟨b, hb, hbw⟩ := intermediate_value_Icc har.le hcont hw4
    have hbu : b ∈ Icc r u := ⟨hb.1, hb.2.trans hau⟩
    have hbN : (f'.F (X b)).im = 0 := hreal b (hεN (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hb.1, hb.2]))
    have h5 : g w = 0 := by
      change d.sign * (f.F (y w)).im = 0
      rw [← hbw, hF.pos b hbu, ← him' (X b), hbN, mul_zero]
    linarith
  rcases CRq.side with h | ⟨e, f'', hf'', hev⟩
  · exact hfwd h
  have hs := sides_agree hf' hf'' (hX.arc r)
  rw [hr] at hs
  have hs' := hy.cont.continuousAt.eventually hs
  have hboth : ∀ᶠ u in 𝓝 q₂, 0 ≤ f''.height e (pass y) u ∧
      ((0 < (f'.F (y u)).im ↔ 0 < (f''.F (y u)).im) ∧ ((f'.F (y u)).im < 0 ↔ (f''.F (y u)).im < 0)) :=
    hev.and hs'
  obtain ⟨κ, hκ, hκs⟩ := Metric.eventually_nhds_iff_ball.1 hboth
  -- the side of the second straightening, in terms of `g`
  have hside : (∀ u ∈ ball q₂ κ, 0 ≤ g u) ∨ ∀ u ∈ ball q₂ κ, g u ≤ 0 := by
    have key : ∀ u ∈ ball q₂ κ, 0 ≤ -e.sign * (f.F (y u)).im := fun u hu => by
      obtain ⟨h1, h2, h3⟩ := hκs u hu
      change 0 ≤ -e.sign * (f''.F (y u)).im at h1
      rw [← him']
      cases e
      · simp only [Side.sign] at h1 ⊢
        have : 0 ≤ (f''.F (y u)).im := by linarith
        have : ¬ (f'.F (y u)).im < 0 := fun h => absurd (h3.1 h) (not_lt.2 this)
        linarith [not_lt.1 this]
      · simp only [Side.sign] at h1 ⊢
        have : (f''.F (y u)).im ≤ 0 := by linarith
        have : ¬ 0 < (f'.F (y u)).im := fun h => absurd (h2.1 h) (not_lt.2 this)
        linarith [not_lt.1 this]
    have hcases : d.sign = -e.sign ∨ d.sign = e.sign := by cases d <;> cases e <;> simp [Side.sign]
    rcases hcases with h | h
    · exact Or.inl fun u hu => by
        change 0 ≤ d.sign * (f.F (y u)).im
        rw [h]; exact key u hu
    · refine Or.inr fun u hu => ?_
      change d.sign * (f.F (y u)).im ≤ 0
      rw [h]
      linarith [key u hu]
  rcases hside with h | h
  · obtain ⟨w, hw1, hw2, hw3⟩ := hafter κ hκ
    exact absurd hw3 (not_lt.2 (h w (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)))
  have hline0 : ∀ u ∈ Ioc (q₂ - κ / 2) q₂, (f'.F (y u)).im = 0 := fun u hu => by
    have hu' : u ∈ ball q₂ κ := by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have h1 : g u = 0 := by
      refine le_antisymm (h u hu') ?_
      rcases hu.2.eq_or_lt with h2 | h2
      · rw [h2, h0]
      · exact hbefore u h2
    rw [him']
    exact (mul_eq_zero.1 h1).resolve_left hds
  rcases runs_along hy.cont (hy.arc q₂) hr hf' hX.cont.continuousAt hX.cont (a := q₂ - κ / 2) (by linarith) hline0
    with h1 | h1
  · exact hfwd (CRq.keep h1)
  · exact CRq.norev h1

/-! ### Transport of running together, and pasts -/

theorem co_transport {α β α' β' : ℝ → ℂ} {a b : ℝ} (g h : ℝ ≃o ℝ) (hα : ∀ᶠ r in 𝓝 a, α' (g r) = α r)
    (hβ : ∀ᶠ r in 𝓝 b, β' (h r) = β r) (hco : Co α β a b) : Co α' β' (g a) (h b) := by
  obtain ⟨u, hu, φ, hφ, hF⟩ := hco
  have h1 : Tendsto φ (𝓝[Icc a u] a) (𝓝 b) := hφ ▸ (hF.cont a ⟨le_rfl, hu.le⟩)
  have h2 : ∀ᶠ r in 𝓝[Icc a u] a, α' (g r) = α r ∧ β' (h (φ r)) = β (φ r) :=
    (hα.filter_mono nhdsWithin_le_nhds).and (h1.eventually hβ)
  obtain ⟨κ, hκ, hκs⟩ := Metric.mem_nhdsWithin_iff.1 h2
  obtain ⟨u', hau', hu'u, hu'κ⟩ : ∃ u' > a, u' ≤ u ∧ u' ≤ a + κ / 2 :=
    ⟨min u (a + κ / 2), lt_min hu (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hm : ∀ r ∈ Icc (g a) (g u'), g.symm r ∈ Icc a u' := fun r hr =>
    ⟨by rw [← g.le_iff_le, g.apply_symm_apply]; exact hr.1,
      by rw [← g.le_iff_le, g.apply_symm_apply]; exact hr.2⟩
  have hm' : MapsTo g.symm (Icc (g a) (g u')) (Icc a u) := fun r hr => Icc_subset_Icc_right hu'u (hm r hr)
  refine ⟨g u', g.strictMono hau', fun r => h (φ (g.symm r)), by simp [hφ], ⟨?_, ?_, ?_⟩⟩
  · exact h.continuous.comp_continuousOn (hF.cont.comp g.symm.continuous.continuousOn hm')
  · exact fun p hp q hq hpq => h.strictMono (hF.mono (hm' hp) (hm' hq) (g.symm.strictMono hpq))
  · intro r hr
    have h3 : g.symm r ∈ ball a κ ∩ Icc a u := by
      refine ⟨?_, hm' hr⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(hm r hr).1, (hm r hr).2]
    obtain ⟨h4, h5⟩ := hκs h3
    rw [h5, hF.pos _ (hm' hr), ← h4, g.apply_symm_apply]

theorem exists_flip (e : ℝ ≃o ℝ) : ∃ g : ℝ ≃o ℝ, ∀ r, g r = -e (-r) :=
  ⟨StrictMono.orderIsoOfSurjective (fun r => -e (-r))
    (fun a b hab => neg_lt_neg (e.strictMono (neg_lt_neg hab)))
    (fun w => ⟨-e.symm (-w), by simp⟩), fun _ => rfl⟩

/-- A past agreement up to every earlier time holds up to the time itself. -/
theorem past_sup {x y : ℝ → ℂ} {u : ℂ} (hy : ∀ s, LocArc y s) (hyc : Continuous y)
    (hytop : Tendsto y atTop (Bornology.cobounded ℂ)) (hxc : Continuous x) (hbot : Tendsto x atBot (𝓝 u))
    (hne : ∀ r, x r ≠ u) {a : ℝ} (h : ∀ q < a, ∃ σ : ℝ ≃o ℝ, ∀ r ≤ q, y (σ r) = x r) :
    ∃ σ : ℝ ≃o ℝ, ∀ r ≤ a, y (σ r) = x r := by
  choose sel hsel using h
  have hmid : ∀ r < a, (r + a) / 2 < a := fun r hr => by linarith
  set g : ℝ → ℝ := fun r => if hr : r < a then sel ((r + a) / 2) (hmid r hr) r else 0 with hg
  have hgq : ∀ q (hq : q < a), ∀ r ≤ q, g r = sel q hq r := fun q hq r hr => by
    have hra : r < a := hr.trans_lt hq
    simp only [hg, dif_pos hra]
    exact past_iso_unique hy hbot hne (hsel _ (hmid r hra)) (hsel q hq) (by linarith) hr
  have hyg : ∀ r < a, y (g r) = x r := fun r hr => by
    rw [hgq _ (hmid r hr) r (by linarith)]; exact hsel _ (hmid r hr) r (by linarith)
  have hmono : StrictMonoOn g (Iio a) := fun r hr r' hr' hrr => by
    have hq := hmid r' hr'
    have h1 : r' ≤ (r' + a) / 2 := by linarith [mem_Iio.1 hr']
    rw [hgq _ hq r (hrr.le.trans h1), hgq _ hq r' h1]
    exact (sel _ hq).strictMono hrr
  have hbdd : BddAbove (g '' Iio a) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image hxc : IsCompact (x '' Icc (a - 1) a)).isBounded.exists_norm_le
    obtain ⟨B, hB⟩ := eventually_atTop.1 ((tendsto_norm_cobounded_atTop.comp hytop).eventually_gt_atTop M)
    refine ⟨max B (g (a - 1)), ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    rcases le_total r (a - 1) with h1 | h1
    · exact (hmono.monotoneOn hr (show a - 1 < a by linarith) h1).trans (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    by_contra h2
    have h3 := hB (g r) (not_le.1 h2).le
    rw [Function.comp_apply, hyg r hr] at h3
    exact absurd h3 (not_lt.2 (hM _ ⟨r, ⟨h1, (mem_Iio.1 hr).le⟩, rfl⟩))
  set L := sSup (g '' Iio a) with hL
  have hnem : (g '' Iio a).Nonempty := ⟨g (a - 1), a - 1, show a - 1 < a by linarith, rfl⟩
  have hlt : ∀ r < a, g r < L := fun r hr => by
    have h1 : g r < g ((r + a) / 2) := hmono hr (hmid r hr) (by linarith)
    exact h1.trans_le (le_csSup hbdd ⟨_, hmid r hr, rfl⟩)
  have hyL : y L = x a := by
    have h1 : Tendsto g (𝓝[<] a) (𝓝 L) := by
      refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
      · obtain ⟨_, ⟨r, hr, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hnem hb
        filter_upwards [Ioo_mem_nhdsLT (show r < a from hr)] with s hs
        exact h2.trans (hmono hr hs.2 hs.1)
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hlt s hs).trans hb
    have h2 : Tendsto (fun r => y (g r)) (𝓝[<] a) (𝓝 (y L)) := hyc.continuousAt.tendsto.comp h1
    have h3 : Tendsto (fun r => y (g r)) (𝓝[<] a) (𝓝 (x a)) := by
      refine (hxc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hyg s hs).symm
    exact tendsto_nhds_unique h2 h3
  set G : ℝ → ℝ := fun r => if r < a then g r else L + (r - a) with hG
  have hGlt : ∀ r < a, G r = g r := fun r hr => by simp only [hG, if_pos hr]
  have hGge : ∀ r, a ≤ r → G r = L + (r - a) := fun r hr => by simp only [hG, if_neg (not_lt.2 hr)]
  have hGm : StrictMono G := fun r r' hrr => by
    rcases lt_or_ge r' a with h1 | h1
    · rw [hGlt r (hrr.trans h1), hGlt r' h1]; exact hmono (hrr.trans h1) h1 hrr
    rcases lt_or_ge r a with h2 | h2
    · rw [hGlt r h2, hGge r' h1]; linarith [hlt r h2]
    · rw [hGge r h2, hGge r' h1]; linarith
  have hGs : Function.Surjective G := fun w => by
    rcases le_or_gt L w with h1 | h1
    · exact ⟨a + (w - L), by rw [hGge _ (by linarith)]; ring⟩
    obtain ⟨_, ⟨r, hr, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hnem h1
    have hr' : r < a := hr
    have hm := hmid r hr'
    have ha1 : a - 1 < a := by linarith
    obtain ⟨r₀, hr₀, hr₀w⟩ : ∃ r₀ ≤ r, g r₀ ≤ w := by
      set p := min (min (a - 1) r) ((sel _ ha1).symm w) with hp
      have hp1 : p ≤ a - 1 := (min_le_left _ _).trans (min_le_left _ _)
      refine ⟨p, (min_le_left _ _).trans (min_le_right _ _), ?_⟩
      rw [hgq _ ha1 p hp1]
      have := (sel _ ha1).monotone (show p ≤ (sel _ ha1).symm w from min_le_right _ _)
      rwa [(sel _ ha1).apply_symm_apply] at this
    have hcont : ContinuousOn g (Icc r₀ r) := by
      refine (sel _ hm).continuous.continuousOn.congr fun s hs => ?_
      exact hgq _ hm s (by linarith [hs.2])
    obtain ⟨s, hs, hsw⟩ := intermediate_value_Icc hr₀ hcont ⟨hr₀w, h2.le⟩
    exact ⟨s, by rw [hGlt s (hs.2.trans_lt hr')]; exact hsw⟩
  refine ⟨StrictMono.orderIsoOfSurjective G hGm hGs, fun r hr => ?_⟩
  change y (G r) = x r
  rcases hr.lt_or_eq with h1 | h1
  · rw [hGlt r h1]; exact hyg r h1
  · rw [h1, hGge a le_rfl, sub_self, add_zero]; exact hyL

/-! ### The helper wall -/

variable {k : ℝ} {hk : flowing k} {hG : PlaneGraph (sd k)} {F : WPField (sd k).r → PlaneRay} {S : Set ℂ}
  {h₁ h₂ : PlaneField}

/-- **FACT 2: the helper wall at a contact from inside.** `HB` is the bounce step for two rays of angle `θ`, each new at
the contact. -/
theorem wall_helper_of (A₁ : RaySampleGood hk hG F S h₁) (A₂ : RaySampleGood hk hG F S h₂) (hS : dyadicSeeds ⊤ ⊆ S)
    {W : Window} (hW : ∃ n : ℤ, restrictField W h₂ = shift (restrictField W h₁) (n * period k))
    {u z : ℂ} (hz : z ∈ S) {θ : ℝ} (hθ : θ = π/2 ∨ θ = -π/2) {s r₁ r₂ : ℝ}
    (hc : pth (N32_1Fin.rays F θ h₁) z r₁ = pth (N32_1Fin.rays F (π/2) h₁) u s)
    (hwall : ∃ ε > 0, ∃ σ : ℝ ≃o ℝ, σ r₁ = r₂ ∧ ∀ r, |r - r₁| < ε →
      pth (N32_1Fin.rays F θ h₂) z (σ r) = pth (N32_1Fin.rays F θ h₁) z r)
    (hside : ∃ (f : Flattening) (d : Side), f.straight (pass (pth (N32_1Fin.rays F θ h₁) z)) r₁ ∧
      (∀ᶠ p in 𝓝 (pth (N32_1Fin.rays F θ h₁) z r₁), 0 < d.sign * (f.F p).im → p ∈ points W) ∧
      ∀ᶠ r in 𝓝 s, 0 ≤ d.sign * (f.F (pth (N32_1Fin.rays F (π/2) h₁) u r)).im)
    (hin : ¬ Co (neg (pth (N32_1Fin.rays F θ h₁) z)) (neg (pth (N32_1Fin.rays F (π/2) h₁) u)) (-r₁) (-s))
    {cu : ℂ} {sc : ℝ}
    (hg : ∃ ε > 0, ∃ τ : ℝ ≃o ℝ, τ s = sc ∧ ∀ r, |r - s| < ε →
      pth (N32_1Fin.rays F (π/2) h₁) cu (τ r) = pth (N32_1Fin.rays F (π/2) h₁) u r)
    (hfx : ∀ r < sc, pth (N32_1Fin.rays F (π/2) h₁) cu sc ∉ (pass (pth (N32_1Fin.rays F (π/2) h₁) cu)).earlier r)
    (HB : ∀ cu ∈ S, ∀ av ∈ S, av ≠ cu → ∀ sc tc r₁' r₂' : ℝ,
      (∃ σ : Iic sc ≃o Iic tc, ∀ r : Iic sc,
        pth (N32_1Fin.rays F θ h₂) cu (σ r) = pth (N32_1Fin.rays F θ h₁) cu r) →
      (∀ r < sc, pth (N32_1Fin.rays F θ h₁) cu sc ∉ (pass (pth (N32_1Fin.rays F θ h₁) cu)).earlier r) →
      (pth (N32_1Fin.rays F θ h₁) av r₁' = pth (N32_1Fin.rays F θ h₁) cu sc ∧
        (∃ ε > 0, ∃ σw : ℝ ≃o ℝ, σw r₁' = r₂' ∧ ∀ r, |r - r₁'| < ε →
          pth (N32_1Fin.rays F θ h₂) av (σw r) = pth (N32_1Fin.rays F θ h₁) av r) ∧
        (∀ r < r₁', pth (N32_1Fin.rays F θ h₁) av r₁' ∉ (pass (pth (N32_1Fin.rays F θ h₁) av)).earlier r) ∧
        (∀ r < r₂', pth (N32_1Fin.rays F θ h₂) av r₂' ∉ (pass (pth (N32_1Fin.rays F θ h₂) av)).earlier r) ∧
        (∃ (f : Flattening) (d : Side), f.straight (pass (pth (N32_1Fin.rays F θ h₁) av)) r₁' ∧
          (∀ᶠ p in 𝓝 (pth (N32_1Fin.rays F θ h₁) av r₁'), 0 < d.sign * (f.F p).im → p ∈ points W) ∧
          ∀ᶠ r in 𝓝 sc, 0 ≤ d.sign * (f.F (pth (N32_1Fin.rays F θ h₁) cu r)).im) ∧
        ¬ Co (neg (pth (N32_1Fin.rays F θ h₁) av)) (neg (pth (N32_1Fin.rays F θ h₁) cu)) (-r₁') (-sc)) →
      ∃ s' > sc, ∃ t' > tc, ∃ σ : Iic s' ≃o Iic t', ∀ r : Iic s',
        pth (N32_1Fin.rays F θ h₂) cu (σ r) = pth (N32_1Fin.rays F θ h₁) cu r) :
    ∃ av ∈ S, (av, θ) ≠ (cu, π/2) ∧ ∃ r₁' r₂' : ℝ,
      pth (N32_1Fin.rays F θ h₁) av r₁' = pth (N32_1Fin.rays F (π/2) h₁) cu sc ∧
      (∃ ε > 0, ∃ σw : ℝ ≃o ℝ, σw r₁' = r₂' ∧ ∀ r, |r - r₁'| < ε →
        pth (N32_1Fin.rays F θ h₂) av (σw r) = pth (N32_1Fin.rays F θ h₁) av r) ∧
      (∀ r < r₁', pth (N32_1Fin.rays F θ h₁) av r₁' ∉ (pass (pth (N32_1Fin.rays F θ h₁) av)).earlier r) ∧
      (∀ r < r₂', pth (N32_1Fin.rays F θ h₂) av r₂' ∉ (pass (pth (N32_1Fin.rays F θ h₂) av)).earlier r) ∧
      (∃ (f : Flattening) (d : Side), f.straight (pass (pth (N32_1Fin.rays F θ h₁) av)) r₁' ∧
        (∀ᶠ p in 𝓝 (pth (N32_1Fin.rays F θ h₁) av r₁'), 0 < d.sign * (f.F p).im → p ∈ points W) ∧
        ∀ᶠ r in 𝓝 sc, 0 ≤ d.sign * (f.F (pth (N32_1Fin.rays F (π/2) h₁) cu r)).im) ∧
      ¬ Co (neg (pth (N32_1Fin.rays F θ h₁) av)) (neg (pth (N32_1Fin.rays F (π/2) h₁) cu)) (-r₁') (-sc) := by
  obtain ⟨ε, hε, σ, hσr, hσ⟩ := hwall
  obtain ⟨f, d, hf, hfW, hfs⟩ := hside
  obtain ⟨ε₂, hε₂, τ, hτs, hτ⟩ := hg
  have hN : fieldCongr (sd k).r (restrictField W h₁) (restrictField W h₂) := by
    rw [sd_r hk]; exact hW
  have V₁ := A₁.view hθ
  have V₂ := A₂.view hθ
  set X := pth (N32_1Fin.rays F θ h₁) z with hX
  set Y := pth (N32_1Fin.rays F θ h₂) z with hY
  have RX : Ridge X z := V₁.ridge hz
  have RY : Ridge Y z := V₂.ridge hz
  -- the neighbourhood of the contact
  set V : Set ℂ := {p | 0 < d.sign * (f.F p).im → p ∈ points W} with hVdef
  have hVi : interior V ∈ 𝓝 (X r₁) := interior_mem_nhds.2 hfW
  obtain ⟨-, hF0, N0, hN0, hmono0, hre0⟩ := id hf
  change f.F (X r₁) = 0 at hF0
  change StrictMonoOn (fun t => (f.F (X t)).re) N0 at hmono0
  change ∀ t ∈ N0, (f.F (X t)).im = 0 at hre0
  obtain ⟨η, hη, hηN, hηV, hηi, hηε⟩ : ∃ η > 0, Icc (r₁ - η) (r₁ + η) ⊆ N0 ∧
      (∀ a ∈ Icc (r₁ - η) (r₁ + η), X a ∈ interior V) ∧ InjOn X (Icc (r₁ - η) (r₁ + η)) ∧ η < ε := by
    have h1 : ∀ᶠ a in 𝓝 r₁, a ∈ N0 ∧ X a ∈ interior V :=
      Filter.Eventually.and hN0 (RX.cont.continuousAt.preimage_mem_nhds hVi)
    obtain ⟨η₁, hη₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    obtain ⟨d₁, hd₁, -, hi⟩ := RX.arc r₁
    obtain ⟨η, hη, ha, hb, hcc⟩ : ∃ η > 0, η ≤ η₁ / 2 ∧ η ≤ d₁ ∧ η ≤ ε / 2 :=
      ⟨min (min (η₁ / 2) d₁) (ε / 2), lt_min (lt_min (by linarith) hd₁) (by linarith),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
    have h3 : ∀ a ∈ Icc (r₁ - η) (r₁ + η), a ∈ ball r₁ η₁ := fun a h => by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [h.1, h.2]
    exact ⟨η, hη, fun a h => (h2 a (h3 a h)).1, fun a h => (h2 a (h3 a h)).2,
      hi.mono (Icc_subset_Icc (by linarith) (by linarith)), by linarith⟩
  -- a time of the wall which is simple in both samples
  obtain ⟨t, hstX, hstY, htr⟩ : ∃ t, Sim X t ∧ Sim Y (σ t) ∧ t ∈ Ioo (r₁ - η) r₁ := by
    obtain ⟨t₁, ht₁, hs₁⟩ := exists_sim_time V₁ hz (p := r₁ - η) (q := r₁) (by linarith)
    have h1 : ∀ᶠ a in 𝓝 t₁, Sim X a ∧ a ∈ Ioo (r₁ - η) r₁ :=
      (sim_nhds RX hs₁).and (Ioo_mem_nhds ht₁.1 ht₁.2)
    obtain ⟨κ, hκ, hκs⟩ := Metric.eventually_nhds_iff_ball.1 h1
    obtain ⟨t₂, ht₂, hs₂⟩ := exists_sim_time V₂ hz (p := σ (t₁ - κ / 2)) (q := σ (t₁ + κ / 2))
      (σ.strictMono (by linarith))
    have h2 : σ.symm t₂ ∈ ball t₁ κ := by
      have h3 : t₁ - κ / 2 < σ.symm t₂ := by rw [← σ.lt_iff_lt, σ.apply_symm_apply]; exact ht₂.1
      have h4 : σ.symm t₂ < t₁ + κ / 2 := by rw [← σ.lt_iff_lt, σ.apply_symm_apply]; exact ht₂.2
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    exact ⟨σ.symm t₂, (hκs _ h2).1, by rw [σ.apply_symm_apply]; exact hs₂, (hκs _ h2).2⟩
  obtain ⟨δ, hδ, hδ1, hδ2, hδY⟩ : ∃ δ > 0, r₁ - η < t - δ ∧ t + δ < r₁ ∧ InjOn Y (Icc (σ (t - δ)) (σ (t + δ))) := by
    obtain ⟨d₂, hd₂, -, hi⟩ := RY.arc (σ t)
    have h1 : ∀ᶠ a in 𝓝 t, σ a ∈ Ioo (σ t - d₂) (σ t + d₂) :=
      σ.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨κ, hκ, hκs⟩ := Metric.eventually_nhds_iff_ball.1 h1
    obtain ⟨δ, hδ, ha, hb, hcc⟩ : ∃ δ > 0, δ ≤ κ / 2 ∧ δ ≤ (t - (r₁ - η)) / 2 ∧ δ ≤ (r₁ - t) / 2 :=
      ⟨min (min (κ / 2) ((t - (r₁ - η)) / 2)) ((r₁ - t) / 2),
        lt_min (lt_min (by linarith) (by linarith [htr.1])) (by linarith [htr.2]),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
    have h2 : σ (t - δ) ∈ Ioo (σ t - d₂) (σ t + d₂) := hκs _ (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h3 : σ (t + δ) ∈ Ioo (σ t - d₂) (σ t + d₂) := hκs _ (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨δ, hδ, by linarith [htr.1], by linarith [htr.2], hi.mono (Icc_subset_Icc h2.1.le h3.2.le)⟩
  have hsubN : ∀ a ∈ Icc (t - δ) (t + δ), a ∈ Icc (r₁ - η) (r₁ + η) := fun a ha =>
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have htN : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  set c : ℂ := f.F (X t) with hcdef
  have hcim : c.im = 0 := hre0 t (hηN (hsubN t htN))
  have hcre : c.re < 0 := by
    have h1 := hmono0 (hηN (hsubN t htN)) (hηN ⟨by linarith, by linarith⟩) htr.2
    simp only [hF0, Complex.zero_re] at h1
    exact h1
  have hg1 : (f.F (X (t - δ))).re < c.re :=
    hmono0 (hηN (hsubN _ ⟨le_rfl, by linarith⟩)) (hηN (hsubN t htN)) (by linarith)
  have hg2 : c.re < (f.F (X (t + δ))).re :=
    hmono0 (hηN (hsubN t htN)) (hηN (hsubN _ ⟨by linarith, le_rfl⟩)) (by linarith)
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ3⟩ : ∃ ρ > 0, (f.F (X (t - δ))).re - c.re < -ρ ∧ ρ < (f.F (X (t + δ))).re - c.re ∧
      ρ < -c.re := by
    obtain ⟨m, hm, ha, hb, hcc⟩ : ∃ m > 0, m ≤ c.re - (f.F (X (t - δ))).re ∧ m ≤ (f.F (X (t + δ))).re - c.re ∧
        m ≤ -c.re :=
      ⟨min (min (c.re - (f.F (X (t - δ))).re) ((f.F (X (t + δ))).re - c.re)) (-c.re),
        lt_min (lt_min (by linarith) (by linarith)) (by linarith),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
    exact ⟨m / 2, by linarith, by linarith, by linarith, by linarith⟩
  set K : Set ℂ := {p | ‖f.F p - c‖ ≤ ρ} with hKdef
  have hK : IsClosed K := isClosed_le ((f.F.continuous.sub continuous_const).norm) continuous_const
  have hXK : X r₁ ∉ K := fun h => by
    change ‖f.F (X r₁) - c‖ ≤ ρ at h
    rw [hF0, zero_sub, norm_neg] at h
    have h1 := Complex.abs_re_le_norm c
    rw [abs_of_neg hcre] at h1
    linarith
  set O : Set ℂ := interior V ∩ (closure (X '' (Ioo (t - δ) (t + δ))ᶜ))ᶜ ∩
    (closure (Y '' (Ioo (σ (t - δ)) (σ (t + δ)))ᶜ))ᶜ ∩ {p | ‖f.F p - c‖ < ρ} with hOdef
  have hOo : IsOpen O := ((isOpen_interior.inter isClosed_closure.isOpen_compl).inter
    isClosed_closure.isOpen_compl).inter (isOpen_lt ((f.F.continuous.sub continuous_const).norm) continuous_const)
  have hOK : O ⊆ K := fun p hp => by
    change ‖f.F p - c‖ ≤ ρ
    exact le_of_lt hp.2
  have hXN : ∀ a, X a ∈ O → a ∈ Ioo (t - δ) (t + δ) := fun a ha => by
    by_contra h
    exact ha.1.1.2 (subset_closure ⟨a, h, rfl⟩)
  have hYt : Y (σ t) = X t := hσ t (by rw [abs_lt]; constructor <;> linarith [htr.1, htr.2])
  have hXtO : X t ∈ O := by
    refine ⟨⟨⟨hηV t (hsubN t htN), hstX _ (Ioo_mem_nhds (by linarith) (by linarith))⟩, ?_⟩, ?_⟩
    · rw [← hYt]
      exact hstY _ (Ioo_mem_nhds (σ.strictMono (by linarith)) (σ.strictMono (by linarith)))
    · change ‖f.F (X t) - c‖ < ρ
      rw [← hcdef, sub_self, norm_zero]
      exact hρ
  have hOline : ∀ p ∈ O, (f.F p).im = 0 → ∃ a ∈ Ioo (t - δ) (t + δ), X a = p := fun p hp h0 => by
    have h1 : |(f.F p - c).re| < ρ := (Complex.abs_re_le_norm _).trans_lt hp.2
    rw [Complex.sub_re, abs_lt] at h1
    have hcont : ContinuousOn (fun a => (f.F (X a)).re) (Icc (t - δ) (t + δ)) :=
      (Complex.continuous_re.comp (f.F.continuous.comp RX.cont)).continuousOn
    obtain ⟨a, ha, hav⟩ := intermediate_value_Ioo (by linarith) hcont
      (show (f.F p).re ∈ Ioo (f.F (X (t - δ))).re (f.F (X (t + δ))).re from
        ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    refine ⟨a, ha, f.F.injective (Complex.ext hav ?_)⟩
    rw [hre0 a (hηN (hsubN a (Ioo_subset_Icc_self ha))), h0]
  -- new points of the wall, in both samples
  have hfrX : ∀ a, X a ∈ O → ∀ b < a, X a ∉ closure (X '' Iic b) := fun a ha =>
    fresh_window RX.cont (hηi.mono fun b hb => hsubN b hb) (Ioo_subset_Icc_self (hXN a ha)) ha.1.1.2
  have hwσ : ∀ a ∈ Ioo (t - δ) (t + δ), Y (σ a) = X a := fun a ha =>
    hσ a (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2])
  have hfrY : ∀ a, X a ∈ O → ∀ b < σ a, Y (σ a) ∉ closure (Y '' Iic b) := fun a ha => by
    have h1 := hXN a ha
    refine fresh_window RY.cont hδY ⟨σ.monotone h1.1.le, σ.monotone h1.2.le⟩ ?_
    rw [hwσ a h1]
    exact ha.1.2
  -- the helper on the side of the contact
  obtain ⟨fc, hfc, hfcim⟩ := straight_shift (r := t) hf (N := N0)
    (mem_of_superset (Ioo_mem_nhds (show r₁ - η < t from htr.1) (show t < r₁ + η by linarith [htr.2]))
      (Ioo_subset_Icc_self.trans hηN)) hmono0 hre0
  obtain ⟨v, hv, hvO, hvd, s', t', hm, h1⟩ := A₁.forkAt hθ hz t hstX fc hfc O (hOo.mem_nhds hXtO) d
  rw [hfcim] at hvd
  have hvS : v ∈ S := hS hv
  set y₁ := pth (N32_1Fin.rays F θ h₁) v with hy₁
  set y₂ := pth (N32_1Fin.rays F θ h₂) v with hy₂
  have R₁ : Ridge y₁ v := V₁.ridge hvS
  have R₂ : Ridge y₂ v := V₂.ridge hvS
  have hs' : s' ∈ Ioo (t - δ) (t + δ) := by
    refine hXN _ ?_
    rw [show X s' = y₁ t' from hm.pos]
    exact h1 t' le_rfl
  have hs'O : X s' ∈ O := by rw [show X s' = y₁ t' from hm.pos]; exact h1 t' le_rfl
  obtain ⟨ee, hee⟩ := hm
  obtain ⟨E, hEs, hE⟩ := iso_of_Ici ee
  have hEy : ∀ a ≥ s', y₁ (E a) = X a := fun a ha => by rw [hE a ha]; exact hee ⟨a, ha⟩
  obtain ⟨m', hm', hm'N, hm'O⟩ : ∃ m' > s', m' < t + δ ∧ ∀ a ∈ Icc s' m', X a ∈ O := by
    have h2 : ∀ᶠ a in 𝓝 s', X a ∈ O ∧ a < t + δ :=
      Filter.Eventually.and (RX.cont.continuousAt.preimage_mem_nhds (hOo.mem_nhds hs'O)) (eventually_lt_nhds hs'.2)
    obtain ⟨κ, hκ, hκs⟩ := Metric.eventually_nhds_iff_ball.1 h2
    have h3 : ∀ a ∈ Icc s' (s' + κ / 2), a ∈ ball s' κ := fun a ha => by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2]
    exact ⟨s' + κ / 2, by linarith, (hκs _ (h3 _ ⟨by linarith, le_rfl⟩)).2, fun a ha => (hκs a (h3 a ha)).1⟩
  set T₁ := E m' with hT₁
  have hO₁ : ∀ q ≤ T₁, y₁ q ∈ O := fun q hq => by
    rcases le_total q t' with h | h
    · exact h1 q h
    have h2 : s' ≤ E.symm q := by rw [← E.le_iff_le, E.apply_symm_apply, hEs]; exact h
    have h3 : E.symm q ≤ m' := by rw [← E.le_iff_le, E.apply_symm_apply]; exact hq
    have h4 := hEy _ h2
    rw [E.apply_symm_apply] at h4
    rw [h4]
    exact hm'O _ ⟨h2, h3⟩
  have hshift : ∀ a ∈ Ioo (t - δ) (t + δ), ∃ f' : Flattening, f'.straight (pass X) a ∧
      ∀ p, (f'.F p).im = (f.F p).im := fun a ha =>
    straight_shift hf (N := N0) (mem_of_superset
      (Ioo_mem_nhds (show r₁ - η < a by linarith [ha.1]) (show a < r₁ + η by linarith [ha.2]))
      (Ioo_subset_Icc_self.trans hηN)) hmono0 hre0
  have hsd : ∀ q ≤ T₁, 0 ≤ d.sign * (f.F (y₁ q)).im := by
    refine stays_side RX R₁ (V₁.cL z hz v hvS) f d T₁ hvd fun q hq h0 => ?_
    obtain ⟨a, ha, haq⟩ := hOline _ (hO₁ q hq) h0
    obtain ⟨f', hf', him⟩ := hshift a ha
    exact ⟨a, haq, f', hf', him⟩
  have hvW : v ∈ points W := interior_subset hvO.1.1.1 hvd
  -- the helper runs along the wall before the contact, with the same past in the two samples
  have hDone : ∃ m m'' : ℝ, ∃ φ : ℝ → ℝ, r₁ - η < m ∧ m < m'' ∧ m'' < r₁ ∧ ContinuousOn φ (Icc m m'') ∧
      StrictMonoOn φ (Icc m m'') ∧ (∀ a ∈ Icc m m'', y₁ (φ a) = X a) ∧ φ m ≤ T₁ ∧
      ∃ G : ℝ ≃o ℝ, ∀ q ≤ φ m'', y₂ (G q) = y₁ q := by
    by_contra hD
    have hsup : ∃ G : ℝ ≃o ℝ, ∀ q ≤ T₁, y₂ (G q) = y₁ q := by
      set P : Set ℝ := {q | q ≤ T₁ ∧ ∃ G : ℝ ≃o ℝ, ∀ a ≤ q, y₂ (G a) = y₁ a} with hP
      have hbdd : BddAbove P := ⟨T₁, fun q hq => hq.1⟩
      have hne : P.Nonempty := by
        have h2 : ∀ᶠ q in atBot, y₁ q ∈ points W ∧ q ≤ T₁ :=
          Filter.Eventually.and (R₁.bot.eventually (W.2.mem_nhds hvW)) (eventually_le_atBot T₁)
        obtain ⟨q₀, hq₀⟩ := eventually_atBot.1 h2
        obtain ⟨T, T', hT, e, he⟩ := start_same (A₁.rd hθ hvS) (A₂.rd hθ hvS) hN hvW (t := q₀)
          (fun q hq => (hq₀ q hq).1)
        obtain ⟨G, -, hG'⟩ := iso_of_Iic e
        refine ⟨q₀, (hq₀ q₀ le_rfl).2, G, fun a ha => ?_⟩
        rw [hG' a (ha.trans hT.le)]
        exact he ⟨a, ha.trans hT.le⟩
      set q₁ := sSup P with hq₁
      have hq₁T : q₁ ≤ T₁ := csSup_le hne fun q hq => hq.1
      have hq₁P : ∃ G : ℝ ≃o ℝ, ∀ a ≤ q₁, y₂ (G a) = y₁ a := by
        refine past_sup R₂.arc R₂.cont R₂.top R₁.cont R₁.bot (pth_ne V₁ hvS) fun q hq => ?_
        obtain ⟨p, hp, hqp⟩ := exists_lt_of_lt_csSup hne hq
        obtain ⟨G, hG'⟩ := hp.2
        exact ⟨G, fun a ha => hG' a (ha.trans hqp.le)⟩
      rcases hq₁T.eq_or_lt with h | hlt
      · exact h ▸ hq₁P
      exfalso
      obtain ⟨G, hG'⟩ := hq₁P
      have hpast := past_of_iso (x := y₁) (y := y₂) G (s := q₁) rfl hG'
      have hbey : ∃ a > q₁, ∃ b > G q₁, ∃ τ' : Iic a ≃o Iic b, ∀ r : Iic a, y₂ (τ' r) = y₁ r := by
        by_cases hqW : y₁ q₁ ∈ points W
        · rcases hθ with rfl | rfl
          · exact inner_twins_of (hG := hG) hk A₁.world A₂.world (A₁.fork _ (mem_insert _ _))
              (fun a b h u hu => A₁.read u hu a b h) (fun a b h u hu => A₂.read u hu a b h) hS hW hvS hpast hqW
          · exact twins_neg hS A₁ A₂ hN rfl hvS hpast hqW
        have hqO := hO₁ q₁ hq₁T
        have h0 : (f.F (y₁ q₁)).im = 0 := by
          have h2 : d.sign * (f.F (y₁ q₁)).im = 0 :=
            le_antisymm (not_lt.1 fun h => hqW (interior_subset hqO.1.1.1 h)) (hsd q₁ hq₁T)
          have hds : d.sign ≠ 0 := by cases d <;> simp [Side.sign]
          exact (mul_eq_zero.1 h2).resolve_left hds
        obtain ⟨a, ha, haq⟩ := hOline _ hqO h0
        have haO : X a ∈ O := haq ▸ hqO
        by_cases hco : Co (neg X) (neg y₁) (-a) (-q₁)
        · exfalso
          apply hD
          obtain ⟨w, hw, χ, hχ, hF⟩ := hco
          obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, r₁ - η < m ∧ -w < m ∧ m < a := by
            have h2 : max (-w) (r₁ - η) < a := max_lt (by linarith) (by linarith [ha.1])
            obtain ⟨m, hm1, hm2⟩ := exists_between h2
            exact ⟨m, (le_max_right _ _).trans_lt hm1, (le_max_left _ _).trans_lt hm1, hm2⟩
          have hmap : ∀ b ∈ Icc m a, -b ∈ Icc (-a) w := fun b hb =>
            ⟨by linarith [hb.2], by linarith [hb.1]⟩
          have hφa : -χ (-a) = q₁ := by rw [hχ, neg_neg]
          have hφm : StrictMonoOn (fun b => -χ (-b)) (Icc m a) := fun p hp q hq hpq =>
            neg_lt_neg (hF.mono (hmap q hq) (hmap p hp) (neg_lt_neg hpq))
          refine ⟨m, a, fun b => -χ (-b), hm1, hm3, by linarith [ha.2], ?_, hφm, fun b hb => ?_, ?_, G, ?_⟩
          · exact (hF.cont.comp continuousOn_neg hmap).neg
          · have h2 := hF.pos (-b) (hmap b hb)
            change y₁ (-χ (-b)) = X (- -b) at h2
            rwa [neg_neg] at h2
          · have h2 := hφm ⟨le_rfl, hm3.le⟩ ⟨hm3.le, le_rfl⟩ hm3
            simp only [hφa] at h2
            exact h2.le.trans hlt.le
          · intro q hq
            exact hG' q (hq.trans hφa.le)
        -- the helper meets the wall without coming along it
        obtain ⟨f', hf', him⟩ := hshift a ha
        have hXa : X a ∈ interior V := haO.1.1.1
        obtain ⟨w, hwS, hwz, sc', tc', hpast', ⟨κ, hκ, τ', hτ's, hτ'⟩, hfr, hback⟩ :=
          ray_helper_of hS A₁ A₂ hN hθ hθ hvS hz (s := q₁) (t := G q₁) (r₁ := a) hpast haq (f := f') (d := d) hf'
            (by
              filter_upwards [mem_interior_iff_mem_nhds.1 hXa] with p hp h
              exact hp (him p ▸ h))
            (by
              filter_upwards [eventually_lt_nhds hlt] with q hq
              rw [him]
              exact hsd q hq.le)
            hco
        set w₁ := pth (N32_1Fin.rays F θ h₁) w with hw₁
        have htend : Tendsto τ'.symm (𝓝 sc') (𝓝 q₁) :=
          τ'.symm.continuous.tendsto' _ _ (by rw [← hτ's, τ'.symm_apply_apply])
        have hrun : ∀ᶠ r in 𝓝 sc', w₁ r = y₁ (τ'.symm r) ∧ τ'.symm r < T₁ := by
          have h2 : ∀ᶠ q in 𝓝 q₁, |q - q₁| < κ ∧ q < T₁ := by
            refine Filter.Eventually.and ?_ (eventually_lt_nhds hlt)
            filter_upwards [ball_mem_nhds q₁ hκ] with q hq
            rwa [mem_ball, Real.dist_eq] at hq
          filter_upwards [htend.eventually h2] with r hr
          have h3 := hτ' _ hr.1
          rw [τ'.apply_symm_apply] at h3
          exact ⟨h3, hr.2⟩
        have hwsc : w₁ sc' = y₁ q₁ := by
          have h2 := hrun.self_of_nhds.1
          rwa [← hτ's, τ'.symm_apply_apply, hτ's] at h2
        refine hback (HB w hwS z hz hwz.symm sc' tc' a (σ a) hpast' hfr ⟨haq.trans hwsc.symm, ?_, ?_, ?_, ?_, ?_⟩)
        · refine ⟨ε - (r₁ - a), by linarith [ha.1], σ, rfl, fun r hr => hσ r ?_⟩
          rw [abs_lt] at hr ⊢
          constructor <;> linarith [hr.1, hr.2, ha.2]
        · intro b hb
          change X a ∉ closure (X '' (univ ∩ Iic b))
          rw [univ_inter]
          exact hfrX a haO b hb
        · intro b hb
          change Y (σ a) ∉ closure (Y '' (univ ∩ Iic b))
          rw [univ_inter]
          exact hfrY a haO b hb
        · refine ⟨f', d, hf', ?_, ?_⟩
          · filter_upwards [mem_interior_iff_mem_nhds.1 hXa] with p hp h
            exact hp (him p ▸ h)
          · filter_upwards [hrun] with r hr
            rw [him, show pth (N32_1Fin.rays F θ h₁) w r = y₁ (τ'.symm r) from hr.1]
            exact hsd _ hr.2.le
        · intro h
          apply hco
          obtain ⟨gn, hgn⟩ := exists_flip τ'.symm
          have h2 := co_transport (α' := neg X) (β' := neg y₁) (OrderIso.refl ℝ) gn
            (Eventually.of_forall fun r => rfl) (by
              have h3 : Tendsto (fun r : ℝ => -r) (𝓝 (-sc')) (𝓝 sc') := by
                have := (continuous_neg (G := ℝ)).tendsto (-sc'); rwa [neg_neg] at this
              filter_upwards [h3.eventually hrun] with r hr
              change y₁ (-(gn r)) = w₁ (-r)
              rw [hgn, neg_neg, hr.1]) h
          have h4 : gn (-sc') = -q₁ := by rw [hgn, neg_neg, ← hτ's, τ'.symm_apply_apply]
          rwa [h4] at h2
      obtain ⟨a, ha, b, hb, τ', hτ'⟩ := hbey
      obtain ⟨Φ, -, hΦ⟩ := iso_of_Iic τ'
      have hmem : min a T₁ ∈ P := ⟨min_le_right _ _, Φ, fun q hq => by
        rw [hΦ q (hq.trans (min_le_left _ _))]
        exact hτ' ⟨q, hq.trans (min_le_left _ _)⟩⟩
      exact absurd (le_csSup hbdd hmem) (not_le.2 (lt_min ha hlt))
    obtain ⟨G, hG'⟩ := hsup
    exact hD ⟨s', m', E, by linarith [hs'.1], hm', by linarith, E.continuous.continuousOn,
      E.strictMono.strictMonoOn _, fun a ha => hEy a ha.1, by rw [hEs]; exact (hEs ▸ E.monotone hm'.le), G, hG'⟩
  -- the helper joins the wall in both samples
  obtain ⟨m, m'', φ, hm1, hm2, hm3, hφc, hφm, hφ, hφT, G, hG'⟩ := hDone
  have hco₁ : Co X y₁ m (φ m) := ⟨m'', hm2, φ, rfl, ⟨hφc, hφm, hφ⟩⟩
  obtain ⟨e₁, he₁⟩ := mat_of_rule RX R₁ (V₁.cL z hz v hvS) hco₁
  obtain ⟨E₁, hE₁s, hE₁⟩ := iso_of_Ici e₁
  have hE₁y : ∀ a ≥ m, y₁ (E₁ a) = X a := fun a ha => by rw [hE₁ a ha]; exact he₁ ⟨a, ha⟩
  have hco₂ : Co Y y₂ (σ m) (G (φ m)) := by
    have hmem : ∀ a ∈ Icc (σ m) (σ m''), σ.symm a ∈ Icc m m'' := fun a ha =>
      ⟨by rw [← σ.le_iff_le, σ.apply_symm_apply]; exact ha.1,
        by rw [← σ.le_iff_le, σ.apply_symm_apply]; exact ha.2⟩
    refine ⟨σ m'', σ.strictMono hm2, fun a => G (φ (σ.symm a)), by simp, ⟨?_, ?_, fun a ha => ?_⟩⟩
    · exact G.continuous.comp_continuousOn (hφc.comp σ.symm.continuous.continuousOn hmem)
    · exact fun p hp q hq hpq => G.strictMono (hφm (hmem p hp) (hmem q hq) (σ.symm.strictMono hpq))
    have h2 := hmem a ha
    rw [hG' _ (hφm.monotoneOn h2 ⟨hm2.le, le_rfl⟩ h2.2), hφ _ h2]
    have h3 := hσ (σ.symm a) (by rw [abs_lt]; constructor <;> linarith [h2.1, h2.2])
    rw [σ.apply_symm_apply] at h3
    exact h3.symm
  obtain ⟨e₂, he₂⟩ := mat_of_rule RY R₂ (V₂.cL z hz v hvS) hco₂
  obtain ⟨E₂, hE₂s, hE₂⟩ := iso_of_Ici e₂
  have hE₂y : ∀ a ≥ σ m, y₂ (E₂ a) = Y a := fun a ha => by rw [hE₂ a ha]; exact he₂ ⟨a, ha⟩
  have hmr : m < r₁ := hm2.trans hm3
  have hy₁r : y₁ (E₁ r₁) = X r₁ := hE₁y _ hmr.le
  have hfr₁ : ∀ r < E₁ r₁, y₁ (E₁ r₁) ∉ closure (y₁ '' Iic r) := by
    refine fresh_of RX.cont E₁.symm hK (a := E₁ m) (m := m) hXK (fun q hq => ?_) (fun q hq => ?_)
      (by simp) (by simp) hmr.le (hηi.mono (Icc_subset_Icc hm1.le (by linarith)))
    · exact hOK (hO₁ q (hq.trans (hE₁s ▸ hφT)))
    · have h2 : m ≤ E₁.symm q := by rw [← E₁.le_iff_le, E₁.apply_symm_apply]; exact hq.1
      have h3 := hE₁y _ h2
      rwa [E₁.apply_symm_apply] at h3
  have hfr₂ : ∀ r < E₂ r₂, y₂ (E₂ r₂) ∉ closure (y₂ '' Iic r) := by
    rw [← hσr]
    refine fresh_of RX.cont (E₂.symm.trans σ.symm) hK (a := E₂ (σ m)) (m := m) hXK (fun q hq => ?_)
      (fun q hq => ?_) (by simp) (by simp) hmr.le (hηi.mono (Icc_subset_Icc hm1.le (by linarith)))
    · rw [hE₂s] at hq
      have h2 : G.symm q ≤ φ m := by rw [← G.le_iff_le, G.apply_symm_apply]; exact hq
      have h3 := hG' _ (h2.trans (hφm.monotoneOn ⟨le_rfl, hm2.le⟩ ⟨hm2.le, le_rfl⟩ hm2.le))
      rw [G.apply_symm_apply] at h3
      rw [h3]
      exact hOK (hO₁ _ (h2.trans hφT))
    · have h2 : σ m ≤ E₂.symm q := by rw [← E₂.le_iff_le, E₂.apply_symm_apply]; exact hq.1
      have h3 : E₂.symm q ≤ σ r₁ := by rw [← E₂.le_iff_le, E₂.apply_symm_apply]; exact hq.2
      have h4 := hE₂y _ h2
      rw [E₂.apply_symm_apply] at h4
      rw [h4]
      have h5 : m ≤ σ.symm (E₂.symm q) := by rw [← σ.le_iff_le, σ.apply_symm_apply]; exact h2
      have h6 : σ.symm (E₂.symm q) ≤ r₁ := by rw [← σ.le_iff_le, σ.apply_symm_apply]; exact h3
      have h7 := hσ (σ.symm (E₂.symm q)) (by rw [abs_lt]; constructor <;> linarith)
      rw [σ.apply_symm_apply] at h7
      exact h7
  have hcusc : pth (N32_1Fin.rays F (π/2) h₁) cu sc = X r₁ := by
    have h2 := hτ s (by simpa using hε₂)
    rw [hτs] at h2
    exact h2.trans hc.symm
  have hfr₁' : ∀ r < E₁ r₁, y₁ (E₁ r₁) ∉ (pass y₁).earlier r := fun r hr => by
    change y₁ (E₁ r₁) ∉ closure (y₁ '' (univ ∩ Iic r))
    rw [univ_inter]
    exact hfr₁ r hr
  have hnco : ¬ Co (neg y₁) (neg (pth (N32_1Fin.rays F (π/2) h₁) cu)) (-(E₁ r₁)) (-sc) := by
    intro h
    apply hin
    obtain ⟨g1, hg1⟩ := exists_flip E₁.symm
    obtain ⟨g2, hg2⟩ := exists_flip τ.symm
    have hneg : ∀ a : ℝ, Tendsto (fun r : ℝ => -r) (𝓝 (-a)) (𝓝 a) := fun a => by
      have := (continuous_neg (G := ℝ)).tendsto (-a); rwa [neg_neg] at this
    have h2 := co_transport (α' := neg X) (β' := neg (pth (N32_1Fin.rays F (π/2) h₁) u)) g1 g2 (by
      have h3 : ∀ᶠ q in 𝓝 (E₁ r₁), m < E₁.symm q :=
        (E₁.symm.continuous.tendsto' _ _ (E₁.symm_apply_apply r₁)).eventually (eventually_gt_nhds hmr)
      filter_upwards [(hneg (E₁ r₁)).eventually h3] with r hr
      change X (-(g1 r)) = y₁ (-r)
      rw [hg1, neg_neg]
      have h4 := hE₁y _ hr.le
      rw [E₁.apply_symm_apply] at h4
      exact h4.symm) (by
      have h3 : ∀ᶠ q in 𝓝 sc, |τ.symm q - s| < ε₂ := by
        have h4 : Tendsto τ.symm (𝓝 sc) (𝓝 s) :=
          τ.symm.continuous.tendsto' _ _ (by rw [← hτs, τ.symm_apply_apply])
        filter_upwards [h4.eventually (ball_mem_nhds s hε₂)] with q hq
        simpa only [mem_ball, Real.dist_eq] using hq
      filter_upwards [(hneg sc).eventually h3] with r hr
      change pth (N32_1Fin.rays F (π/2) h₁) u (-(g2 r)) = pth (N32_1Fin.rays F (π/2) h₁) cu (-r)
      rw [hg2, neg_neg]
      have h5 := hτ _ hr
      rw [τ.apply_symm_apply] at h5
      exact h5.symm) h
    have h6 : g1 (-(E₁ r₁)) = -r₁ := by rw [hg1, neg_neg, E₁.symm_apply_apply]
    have h7 : g2 (-sc) = -s := by rw [hg2, neg_neg, ← hτs, τ.symm_apply_apply]
    rwa [h6, h7] at h2
  refine ⟨v, hvS, ?_, E₁ r₁, E₂ r₂, hy₁r.trans hcusc.symm, ?_, hfr₁', ?_, ?_, hnco⟩
  · intro h
    obtain ⟨hvc, hθc⟩ := Prod.mk.inj h
    have hyc : pth (N32_1Fin.rays F (π/2) h₁) cu = y₁ := by rw [hy₁, hvc, hθc]
    have h2 : y₁ (E₁ r₁) = y₁ sc := by rw [hy₁r, ← hcusc, hyc]
    have h3 : E₁ r₁ = sc := by
      rcases lt_trichotomy (E₁ r₁) sc with h4 | h4 | h4
      · refine absurd ?_ (hfx _ h4)
        rw [hyc]
        change y₁ sc ∈ closure (y₁ '' (univ ∩ Iic (E₁ r₁)))
        exact subset_closure ⟨E₁ r₁, ⟨mem_univ _, self_mem_Iic⟩, h2⟩
      · exact h4
      · refine absurd ?_ (hfr₁ _ h4)
        exact subset_closure ⟨sc, self_mem_Iic, h2.symm⟩
    apply hnco
    rw [hyc, h3]
    exact ⟨-sc + 1, by linarith, id, rfl, ⟨continuousOn_id, strictMonoOn_id, fun _ _ => rfl⟩⟩
  · obtain ⟨κ, hκ, hκs⟩ := Metric.eventually_nhds_iff_ball.1
      ((E₁.symm.continuous.tendsto' _ _ (E₁.symm_apply_apply r₁)).eventually
        (Ioo_mem_nhds (show max m (r₁ - ε) < r₁ from max_lt hmr (by linarith)) (show r₁ < r₁ + ε by linarith)))
    refine ⟨κ, hκ, (E₁.symm.trans σ).trans E₂, by simp [hσr], fun q hq => ?_⟩
    have h2 := hκs q (by rwa [mem_ball, Real.dist_eq])
    have h3 : m ≤ E₁.symm q := ((le_max_left _ _).trans_lt h2.1).le
    have h4 : r₁ - ε < E₁.symm q := (le_max_right _ _).trans_lt h2.1
    change y₂ (E₂ (σ (E₁.symm q))) = y₁ q
    rw [hE₂y _ (σ.monotone h3), hσ _ (by rw [abs_lt]; constructor <;> linarith [h2.2])]
    have h5 := hE₁y _ h3
    rw [E₁.apply_symm_apply] at h5
    exact h5.symm
  · intro r hr
    change y₂ (E₂ r₂) ∉ closure (y₂ '' (univ ∩ Iic r))
    rw [univ_inter]
    exact hfr₂ r hr
  · refine ⟨f, d, ⟨hf.1, ?_, E₁.symm ⁻¹' (N0 ∩ Ioi m), ?_, ?_, ?_⟩, ?_, ?_⟩
    · change f.F (y₁ (E₁ r₁)) = 0
      rw [hy₁r]; exact hF0
    · exact (E₁.symm.continuous.tendsto' _ _ (E₁.symm_apply_apply r₁)).eventually
        (Filter.Eventually.and hN0 (eventually_gt_nhds hmr))
    · intro a ha b hb hab
      have h2 : ∀ q, m ≤ E₁.symm q → y₁ q = X (E₁.symm q) := fun q hq => by
        have h3 := hE₁y _ hq
        rwa [E₁.apply_symm_apply] at h3
      change (f.F (y₁ a)).re < (f.F (y₁ b)).re
      rw [h2 a ha.2.le, h2 b hb.2.le]
      exact hmono0 ha.1 hb.1 (E₁.symm.strictMono hab)
    · intro a ha
      have h3 := hE₁y _ ha.2.le
      rw [E₁.apply_symm_apply] at h3
      change (f.F (y₁ a)).im = 0
      rw [h3]
      exact hre0 _ ha.1
    · rw [show pth (N32_1Fin.rays F θ h₁) v (E₁ r₁) = X r₁ from hy₁r]
      exact hfW
    · have h4 : Tendsto τ.symm (𝓝 sc) (𝓝 s) :=
        τ.symm.continuous.tendsto' _ _ (by rw [← hτs, τ.symm_apply_apply])
      have h3 : ∀ᶠ q in 𝓝 s, |q - s| < ε₂ := by
        filter_upwards [ball_mem_nhds s hε₂] with q hq
        simpa only [mem_ball, Real.dist_eq] using hq
      filter_upwards [h4.eventually (hfs.and h3)] with q hq
      have h5 := hτ _ hq.2
      rw [τ.apply_symm_apply] at h5
      rw [h5]
      exact hq.1

end IGBlueprint.Lib.N34_4
