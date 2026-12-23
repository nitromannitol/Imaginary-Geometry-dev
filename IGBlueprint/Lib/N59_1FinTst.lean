import IGBlueprint.Lib.N59_1FinCut
import IGBlueprint.Lib.N59_1FinOvr
import IGBlueprint.Lib.N27_3K7Side

/-!
# Node 59.1: two walks which land together

`straddle`: the inverse image, in the chart of an excursion, of a connected set which avoids the rest of the excursion does not
reach from the points between the tip and the landing to other real points. `no_common`: the core of Step 3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (RH LocalRead isOpen_uh points_half)
open QuantumZipper (Hbar)

variable {Z Q : Set ℂ} {Φ : ℂ → ℂ} {ϕ : ℂ → ℝ} {Y : ℝ}

/-- **No straddling.** -/
theorem straddle (h : Tip 0 .right Z Y Φ ϕ) (hZ : IsCompact Z) (hr : ∀ x : ℝ, (x : ℂ) ∈ Z → x = 0 ∨ x = Y) (hQ : IsPreconnected Q)
    (hQH : Q ⊆ H) (hQZ : ∀ z ∈ Q, z ∉ Z) {x w : ℝ} (hx : (x : ℂ) ∈ closure Q) (hw : (w : ℂ) ∈ closure Q) (h0 : 0 < w) (hY : w < Y)
    (hx0 : x ≠ 0) (hxY : x ≠ Y) : 0 < x ∧ x < Y := by
  by_contra hn
  have hxZ : (x : ℂ) ∉ Z := fun h1 => (hr x h1).elim hx0 hxY
  obtain ⟨v, hv⟩ : ∃ v : ℝ, Φ v = x := by
    rcases hx0.lt_or_gt with h1 | h1
    · exact h.back_surj hZ hr (by show 1 * x < 0; linarith)
    · have h2 : Y < x := lt_of_le_of_ne (not_lt.1 fun h3 => hn ⟨h1, h3⟩) hxY.symm
      obtain ⟨s, hs, h3⟩ := h.pos_surj (v := x - Y) (by linarith)
      refine ⟨Side.right.sign * s, ?_⟩
      rw [real_of (h.im_ray (ray_of .right hs))]
      have h4 : (1 : ℝ) * ((Φ ((Side.right.sign * s : ℝ) : ℂ)).re - Y) = x - Y := h3
      congr 1; linarith
  obtain ⟨ε, hε, hb⟩ := h.half_disk hv hxZ
  obtain ⟨q, hq, hq'⟩ := Metric.mem_closure_iff.1 hx ε hε
  have hsub : Q ⊆ Φ '' H := h.grab hQ hQH hQZ ⟨q, hq, hb ⟨by rwa [mem_ball, dist_comm], hQH hq⟩⟩
  obtain ⟨z, hz, hz'⟩ := closure_image h.plate (closure_mono hsub hw)
  have hwZ : (w : ℂ) ∉ Z := fun h1 => (hr w h1).elim h0.ne' hY.ne
  rcases (show (0 : ℝ) ≤ z.im from hz).eq_or_lt with h1 | h1
  · have h2 := real_of h1.symm
    rw [h2] at hz'
    obtain ⟨h3, -, h4⟩ := h.free_real (x := z.re) (by rw [hz']; exact hwZ)
    rcases side_cases .right h3 with h5 | ⟨s, h5, h6⟩
    · have h7 : 0 < z.re := by have : (0 : ℝ) < 1 * z.re := h5; linarith
      have h8 := h.pos_pos h7
      have h9 : (0 : ℝ) < 1 * ((Φ ((1 * z.re : ℝ) : ℂ)).re - Y) := h8
      rw [one_mul, one_mul, hz', Complex.ofReal_re] at h9
      linarith
    · have h7 := h4 s h5
      rw [hz', Complex.ofReal_re, h6] at h7
      have : Side.right.sign = 1 := rfl
      rw [this] at h7; linarith
  · have h2 : 0 < (Φ z).im := h.plate.up h1
    rw [hz'] at h2; simp at h2

theorem strip_up (p q η : ℝ) : IsPreconnected (strip p q η ∩ H) := by
  have h1 : strip p q η ∩ H = (Complex.reCLM ⁻¹' Ioo (p - η) (q + η) ∩ Complex.imCLM ⁻¹' Ioo (-η) η) ∩ H := by
    ext z
    simp only [strip, mem_inter_iff, abs_lt, mem_preimage, Complex.reCLM_apply, Complex.imCLM_apply, mem_Ioo]
    exact Iff.rfl
  rw [h1]
  exact ((((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)).inter (convex_halfSpace_im_gt 0)).isPreconnected

/-- The argument of the coordinate change is zero where both points are free. -/
theorem flat_both {r r' : ℝ} {T T' : Set ℂ} {e e' : ℂ} {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} {U : Set ℂ} (hA : Slit r T e fA θA)
    (hB : Slit r' T' e' fB θB) (hU : Over fA fB U) {x w : ℝ} (hx : (x : ℂ) ∈ U) (hw : trans fA fB x = w) (h1 : fA x ∉ T) (h2 : fB w ∉ T') :
    Tendsto (fun z => θA z - θB (trans fA fB z)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have h3 := hA.flat x (hA.free_real h1).1 h1
  have h4 := hB.flat w (hB.free_real h2).1 h2
  have h5 : Tendsto (trans fA fB) (𝓝[H] (x : ℂ)) (𝓝[H] (w : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hw]
      exact (((trans_diff hA.plate hB.plate hU).differentiableAt (hU.isOpen.mem_nhds hx)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.isOpen.mem_nhds hx)] with z hz hz'
      exact trans_mem hU hz' hz
  have := h3.sub (h4.comp h5)
  rwa [sub_zero] at this

/-- **The turn at a landing from both sides.** `A` lands on the right side of its root, `B` on the left side. -/
theorem no_common {k : ℝ} (hk : flowing k) {g : HField} {r r' y ρ : ℝ} {S S' A B : Curve} {a b t v : ℝ} (hA : A.Simple) (hB : B.Simple)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ico (0 : ℝ) t) (hb : b ∈ Ico (0 : ℝ) v) (h : A.part a t = B.part b v)
    (hop : ∀ s ∈ Ioo a t, A.run s ∈ half) (hy : A.run t = realPt y)
    (hρ : 0 < ρ) (hfar : ∀ z ∈ ball (y : ℂ) ρ, (pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a) ∧ pt z ∉ S'.trace ∧ pt z ∉ B.run '' Icc 0 b)
    (hside : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → r < w ∧ w < r')
    {fA₀ fB : ℂ → ℂ} {θA₀ θB : ℂ → ℝ} (tA₀ : Tip r .right (seen S A t) y fA₀ θA₀)
    (cA : ∀ t₀ < t, ∃ u ∈ Ioo a t, t₀ < u ∧ ∃ h η Φ ϕ Z Y, Cut k g r .right S A a t u fA₀ θA₀ h η Φ ϕ Z Y)
    (tB : Tip r' .left (seen S' B v) y fB θB)
    (cB : ∀ t₀ < v, ∃ u ∈ Ioo b v, t₀ < u ∧ ∃ h η Φ ϕ Z Y, Cut k g r' .left S' B b v u fB θB h η Φ ϕ Z Y) : False := by
  have hy' : B.run v = realPt y := (arc_run h).2 ▸ hy
  have hrs : ∀ s ∈ Ioc a t, A.run s ≠ pole := fun s hs => by
    rcases hs.2.eq_or_lt with h1 | h1
    · rw [h1, hy]; exact OnePoint.coe_ne_infty _
    · intro h2
      obtain ⟨z, -, h3⟩ := h2 ▸ hop s ⟨hs.1, h1⟩
      exact OnePoint.coe_ne_infty _ h3
  have himg : A.run '' Icc a t = B.run '' Icc b v := arc_image ha.1 ha.2.le ht.2.le hb.1 hb.2.le hv.2.le h
  have hrsB : ∀ s ∈ Ioc b v, B.run s ≠ pole := fun s hs => by
    obtain ⟨c, hc, h1, -, h3⟩ : ∃ c ∈ Icc a t, A.run c = B.run s ∧ True ∧ a < c := by
      obtain ⟨c, hc, h1⟩ : B.run s ∈ A.run '' Icc a t := himg ▸ mem_image_of_mem _ ⟨hs.1.le, hs.2⟩
      refine ⟨c, hc, h1, trivial, lt_of_le_of_ne hc.1 fun h2 => ?_⟩
      rw [← h2, (arc_run h).1] at h1
      exact hs.1.ne (hB ⟨hb.1, hb.2.le.trans hv.2.le⟩ ⟨hb.1.trans hs.1.le, hs.2.trans hv.2.le⟩ h1)
    rw [← h1]; exact hrs c ⟨h3, hc.2⟩
  -- points of the closed set of `B` close to `y`
  have hTB : ∀ z ∈ ball (y : ℂ) ρ, z ∈ seen S' B v → ∃ s ∈ Ioc b v, pt z = B.run s := by
    intro z hz h1
    rcases (seen_iff hv.1.le hv.2.le).1 h1 with h2 | ⟨s, hs, h2⟩
    · exact absurd h2 (hfar z hz).2.1
    · refine ⟨s, ⟨not_le.1 fun h3 => (hfar z hz).2.2 ⟨s, ⟨hs.1, h3⟩, h2⟩, hs.2⟩, h2.symm⟩
  -- the interval in the chart of `B`
  have hball0 : ∀ᶠ z in 𝓝 (0 : ℂ), fB (fold z) ∈ ball (y : ℂ) ρ := by
    have h1 := (cont_fold tB.plate).tendsto (0 : ℂ)
    rw [fold_zero, tB.tip] at h1
    exact h1.eventually (ball_mem_nhds _ hρ)
  obtain ⟨δ₀, hδ₀, hb₀⟩ := Metric.eventually_nhds_iff_ball.1 hball0
  have hreal₀ : ∀ x : ℝ, |x| < δ₀ → fB x ∈ ball (y : ℂ) ρ := fun x hx => by
    have := hb₀ x (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs])
    rwa [fold_real] at this
  have hposT : ∀ x : ℝ, 0 < x → fB x ∈ ball (y : ℂ) ρ → fB x ∈ seen S' B v := by
    intro x hx hxb
    by_contra hn
    obtain ⟨-, h2, h3⟩ := tB.free_real hn
    have h4 := h3 .right (by show (0 : ℝ) < 1 * x; linarith)
    rw [real_of h2] at hxb
    have h5 := (hside _ hxb).2
    have : Side.right.sign = 1 := rfl
    rw [this] at h4; linarith
  obtain ⟨x', hx'0, hx'1, hx'y⟩ : ∃ x' : ℝ, 0 < x' ∧ x' < δ₀ ∧ fB x' ≠ y := by
    by_contra hn
    push Not at hn
    have h1 : ∀ w : ℝ, (w : ℂ) ∈ ball ((δ₀ / 2 : ℝ) : ℂ) (δ₀ / 2) → fB w = y := fun w hw => by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hw
      exact hn w (by linarith [hw.1]) (by linarith [hw.2])
    have h2 := real_strict tB.plate (x := δ₀ / 2) (δ := δ₀ / 2) fun w hw => by rw [h1 w hw, Complex.ofReal_im]
    have h3 : ∀ w ∈ Ioo (δ₀ / 2 - δ₀ / 2) (δ₀ / 2 + δ₀ / 2), (fB (w : ℝ)).re = y := fun w hw => by
      rw [hn w (by linarith [hw.1]) (by linarith [hw.2]), Complex.ofReal_re]
    have h4 : δ₀ / 3 ∈ Ioo (δ₀ / 2 - δ₀ / 2) (δ₀ / 2 + δ₀ / 2) := ⟨by linarith, by linarith⟩
    have h5 : δ₀ / 2 ∈ Ioo (δ₀ / 2 - δ₀ / 2) (δ₀ / 2 + δ₀ / 2) := ⟨by linarith, by linarith⟩
    have h6 := h2 h4 h5 (by linarith)
    simp only [h3 _ h4, h3 _ h5] at h6
    exact lt_irrefl _ h6
  have hx'b := hreal₀ x' (by rwa [abs_of_pos hx'0])
  obtain ⟨s', hs', he'⟩ := hTB _ hx'b (hposT x' hx'0 hx'b)
  have hs'v : s' < v := lt_of_le_of_ne hs'.2 fun h1 => hx'y (OnePoint.coe_injective (by
    show pt (fB x') = pt y
    rw [he', h1]; exact hy'))
  obtain ⟨s, hs, hsr, -, hsa⟩ := arc_cut hA hB ha.1 ha.2 ht.2.le hb.1 hb.2 hv.2.le h (c := s') ⟨hs'.1.le, hs'v⟩
  replace hs : s ∈ Ioo a t := ⟨(hsa hs'.1).1, hs.2⟩
  obtain ⟨u, hu, hsu, fA, θA, Φ, ϕ, Z, Y, cut⟩ := cA s hs.2
  obtain ⟨u', hu', hsu', fB', θB', Φ', ϕ', Z', Y', cut'⟩ := cB s' hs'v
  have hfB : fB x' = value (A.run s) := by rw [hsr, ← he']; rfl
  obtain ⟨ε₁, hε₁, R₁⟩ := cut'.read tB.plate hB hb.1 hv.2.le hrsB hu'.2.le (s := s') ⟨hs'.1, hsu'⟩ hx'0 (by rw [← he']; rfl)
  have hu0 : 0 ≤ u := ha.1.trans hu.1.le
  -- the closed set of `A` close to `y`
  have hAB : ∀ w ∈ Icc a t, ∀ z, pt z = A.run w → z ∈ seen S' B v := by
    intro w hw z hz
    obtain ⟨w', hw', h1⟩ : A.run w ∈ B.run '' Icc b v := himg ▸ mem_image_of_mem _ hw
    exact (seen_iff hv.1.le hv.2.le).2 (Or.inr ⟨w', ⟨hb.1.trans hw'.1, hw'.2⟩, h1.trans hz.symm⟩)
  have hTT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ seen S A u → z ∈ seen S' B v := by
    intro z hz h1
    rcases (seen_iff hu0 (hu.2.le.trans ht.2.le)).1 h1 with h2 | ⟨w, hw, h2⟩
    · exact absurd h2 (hfar z hz).1.1
    · exact hAB w ⟨le_of_lt (not_le.1 fun h3 => (hfar z hz).1.2 ⟨w, ⟨hw.1, h3⟩, h2⟩), hw.2.trans hu.2.le⟩ z h2.symm
  have hY : fA Y = y := by
    have h1 := cut.comp 0 (by have := real_mem 0; rwa [Complex.ofReal_zero] at this)
    rw [tA₀.tip, cut.tip.tip] at h1; exact h1.symm
  have hY0 : 0 < Y := by
    have h1 : (0 : ℝ) < 1 * (Y - 0) := cut.tip.side
    linarith
  have hyT : (y : ℂ) ∉ seen S A u := fun h1 =>
    hu.2.ne' (not_seen hA hu0 hu.2.le ht.2.le hy.symm (hfar y (mem_ball_self hρ)).1.1 h1)
  -- the strip
  set η₀ := (δ₀ - x') / 2 with hη₀
  have hη0 : 0 < η₀ := by linarith
  set V := strip (-x') x' η₀ with hV
  have hVo : IsOpen V := strip_open _ _ _
  have hVb : ∀ z ∈ V, fB (fold z) ∈ ball (y : ℂ) ρ := fun z hz => hb₀ z (by
    rw [mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_
    have h1 : |z.re| < x' + η₀ := abs_lt.2 ⟨by linarith [hz.1.1], hz.1.2⟩
    linarith [hz.2])
  have hVb' : ∀ z ∈ V, z ∈ Hbar → fB z ∈ ball (y : ℂ) ρ := fun z hz hz' => by have := hVb z hz; rwa [fold_of hz'] at this
  have hrV : ∀ x : ℝ, x ∈ Ioo (-x' - η₀) (x' + η₀) → (x : ℂ) ∈ V := fun x hx => ⟨by rwa [Complex.ofReal_re], by
    rw [Complex.ofReal_im, abs_zero]; exact hη0⟩
  have hVA : ∀ z ∈ V, z ∈ H → fB z ∈ fA '' H := by
    have h1 : IsPreconnected (fB '' (V ∩ H)) := (strip_up _ _ _).image _ (tB.plate.cont.mono fun w hw => H_sub hw.2)
    have h2 : fB '' (V ∩ H) ⊆ fA '' H := by
      refine cut.slit.grab h1 ?_ ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩; exact tB.plate.up hw.2
      · rintro _ ⟨w, hw, rfl⟩ h3; exact tB.disj w hw.2 (hTT _ (hVb' w hw.1 (H_sub hw.2)) h3)
      · obtain ⟨ε, hε, h3⟩ := cut.slit.half_disk hY hyT
        have h4 := tendsto_real tB.plate 0
        rw [Complex.ofReal_zero, tB.tip] at h4
        have : (𝓝[H] (0 : ℂ)).NeBot := by have := neBot_real 0; rwa [Complex.ofReal_zero] at this
        have h5 : V ∈ 𝓝 (0 : ℂ) := hVo.mem_nhds (by have := hrV 0 ⟨by linarith, by linarith⟩; rwa [Complex.ofReal_zero] at this)
        have h9 : ∀ᶠ z in 𝓝[H] (0 : ℂ), z ∈ H := self_mem_nhdsWithin
        obtain ⟨z, h6, h7, h8⟩ := ((h4.eventually (ball_mem_nhds _ hε)).and (h9.and (nhdsWithin_le_nhds h5))).exists
        exact ⟨fB z, mem_image_of_mem _ ⟨h8, h7⟩, h3 ⟨h6, tB.plate.up h7⟩⟩
    exact fun z hz hz' => h2 (mem_image_of_mem _ ⟨hz, hz'⟩)
  -- real points close to `x'`
  obtain ⟨δ₁, hδ₁, hb₁⟩ : ∃ δ₁ > 0, ∀ z ∈ ball (x' : ℂ) δ₁, fB (fold z) ∉ (fun s => value (A.run s)) '' Icc u t := by
    have h1 : IsCompact ((fun s => value (A.run s)) '' Icc u t) := by
      refine isCompact_Icc.image_of_continuousOn fun w hw => ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.comp (g := value) (N4_5.continuousAt_value (hrs w ⟨hu.1.trans_le hw.1, hw.2⟩)) ?_
      exact (N17_2Window.continuous_run A).continuousAt
    have h2 : fB x' ∉ (fun s => value (A.run s)) '' Icc u t := by
      rintro ⟨w, hw, h3⟩
      have h4 : A.run w = A.run s := by
        rw [← N17_2Chart.pt_value (hrs w ⟨hu.1.trans_le hw.1, hw.2⟩), ← N17_2Chart.pt_value (hrs s ⟨hs.1, hs.2.le⟩), ← hfB]
        exact congrArg pt h3
      have h5 := hA ⟨hu0.trans hw.1, hw.2.trans ht.2.le⟩ ⟨ha.1.trans hs.1.le, hs.2.le.trans ht.2.le⟩ h4
      linarith [hw.1]
    have h3 := (cont_fold tB.plate).tendsto (x' : ℂ)
    rw [fold_real] at h3
    exact Metric.eventually_nhds_iff_ball.1 (h3.eventually (h1.isClosed.isOpen_compl.mem_nhds h2))
  set U : Set ℂ := V ∩ ({z | z.im ≠ 0} ∪ ({z | 0 < z.re} ∩ ball (x' : ℂ) δ₁) ∪ {z | z.re < 0}) with hU
  have hUo : IsOpen U := hVo.inter (((isOpen_ne.preimage Complex.continuous_im).union
    ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball)).union (isOpen_lt Complex.continuous_re continuous_const))
  have hO : Over fB fA U := by
    refine ⟨hUo, ?_, fun z hz hz' => hVA z hz.1 hz', ?_⟩
    · rintro z ⟨h1, h2⟩
      refine ⟨⟨by rw [Complex.conj_re]; exact h1.1, by rw [Complex.conj_im, abs_neg]; exact h1.2⟩, ?_⟩
      rcases h2 with (h2 | h2) | h2
      · exact Or.inl (Or.inl (by show (conj z).im ≠ 0; rw [Complex.conj_im]; exact neg_ne_zero.2 h2))
      · exact Or.inl (Or.inr ⟨by show 0 < (conj z).re; rw [Complex.conj_re]; exact h2.1, ball_conj h2.2⟩)
      · exact Or.inr (by show (conj z).re < 0; rw [Complex.conj_re]; exact h2)
    · rintro x ⟨h1, h2⟩ h3
      have h4 : 0 < (fB x).im := by obtain ⟨z, hz, h4⟩ := h3; rw [← h4]; exact cut.slit.plate.up hz
      rcases h2 with (h2 | h2) | h2
      · exact h2 (Complex.ofReal_im x)
      · have h5 := hb₁ _ h2.2
        rw [fold_real] at h5
        have h6 := hVb' _ h1 (real_mem x)
        have h7 : 0 < x := by have := h2.1; simpa using this
        obtain ⟨w', hw', h8⟩ := hTB _ h6 (hposT x h7 h6)
        obtain ⟨w, hw, h9⟩ : B.run w' ∈ A.run '' Icc a t := himg ▸ mem_image_of_mem _ ⟨hw'.1.le, hw'.2⟩
        have h10 : w < u := not_le.1 fun h11 => h5 ⟨w, ⟨h11, hw.2⟩, by
          show value (A.run w) = _
          rw [h9, ← h8]; rfl⟩
        obtain ⟨z, hz, h12⟩ := h3
        exact cut.slit.disj z hz (h12 ▸ (seen_iff hu0 (hu.2.le.trans ht.2.le)).2 (Or.inr ⟨w, ⟨ha.1.trans hw.1, h10.le⟩, h9.trans h8.symm⟩))
      · have h5 : x < 0 := by simpa using h2
        rw [tB.im_ray (by show (0 : ℝ) < -1 * x; linarith)] at h4
        exact lt_irrefl _ h4
  set G := trans fB fA with hG
  have hx'V : (x' : ℂ) ∈ V := hrV x' ⟨by linarith, by linarith⟩
  have hx'U : (x' : ℂ) ∈ U := ⟨hx'V, Or.inl (Or.inr ⟨by simpa using hx'0, mem_ball_self hδ₁⟩)⟩
  have hG₁ : G x' = ((G x').re : ℂ) := real_of (trans_real tB.plate cut.slit.plate hO hx'U)
  set x₁ := (G x').re with hx₁
  have hfx₁ : fA x₁ = value (A.run s) := by
    rw [← hG₁, ← hfB]; exact trans_eq tB.plate cut.slit.plate hO hx'U (real_mem x')
  have hne : ∀ w ∈ Icc u t, value (A.run w) ≠ value (A.run s) := fun w hw h1 => by
    have hw' : w ∈ Ioc a t := ⟨hu.1.trans_le hw.1, hw.2⟩
    have h2 : A.run w = A.run s := by
      rw [← N17_2Chart.pt_value (hrs w hw'), ← N17_2Chart.pt_value (hrs s ⟨hs.1, hs.2.le⟩), h1]
    have h3 := hA ⟨hu0.trans hw.1, hw.2.trans ht.2.le⟩ ⟨ha.1.trans hs.1.le, hs.2.le.trans ht.2.le⟩ h2
    linarith [hw.1]
  have hx₁0 : x₁ ≠ 0 := fun h1 => hne u ⟨le_rfl, hu.2.le⟩ (by rw [← hfx₁, h1, Complex.ofReal_zero, cut.slit.tip])
  have hx₁Y : x₁ ≠ Y := fun h1 => hne t ⟨hu.2.le, le_rfl⟩ (by rw [← hfx₁, h1, hY, hy]; rfl)
  -- a free point of `B` close to the tip
  obtain ⟨G₀, δ₂, hδ₂, hc₀, hG₀, hkey, hmono⟩ := near_free cut.slit hY hyT
  set m : ℝ := if x₁ < Y then max 0 x₁ else 0 with hm
  have hmY : m < Y := by
    rw [hm]; split_ifs with h1
    · exact max_lt hY0 h1
    · exact hY0
  have hq0 : ContinuousAt (fun x : ℝ => (fB x).re) 0 := by
    have h1 : Continuous fun x : ℝ => fB x := tB.plate.cont.comp_continuous Complex.continuous_ofReal real_mem
    exact (Complex.continuous_re.comp h1).continuousAt
  have hq00 : (fB ((0 : ℝ) : ℂ)).re = y := by rw [Complex.ofReal_zero, tB.tip, Complex.ofReal_re]
  have hyI : y ∈ Ioo (y - δ₂) (y + δ₂) := ⟨by linarith, by linarith⟩
  have ev1 : ∀ᶠ x : ℝ in 𝓝 0, (fB x).re ∈ Ioo (y - δ₂) (y + δ₂) := by
    refine hq0.eventually (isOpen_Ioo.mem_nhds ?_)
    show (fB ((0 : ℝ) : ℂ)).re ∈ _
    rw [hq00]; exact hyI
  have ev2 : ∀ᶠ x : ℝ in 𝓝 0, m < (G₀ ((fB x).re : ℝ)).re := by
    have h1 : ContinuousAt (fun x : ℝ => (G₀ ((fB x).re : ℝ)).re) 0 :=
      ContinuousAt.comp (g := fun v : ℝ => (G₀ v).re) (f := fun x : ℝ => (fB x).re) (by
        show ContinuousAt _ (fB ((0 : ℝ) : ℂ)).re
        rw [hq00]; exact hc₀) hq0
    refine h1.eventually (lt_mem_nhds ?_)
    show m < (G₀ ((fB ((0 : ℝ) : ℂ)).re : ℝ)).re
    rw [hq00, hG₀]; exact hmY
  obtain ⟨κ, hκ, hbκ⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and ev2)
  set x₂ : ℝ := -(min κ x' / 2) with hx₂
  have hmin : 0 < min κ x' := lt_min hκ hx'0
  have hx₂0 : x₂ < 0 := by linarith
  have hx₂' : -x' < x₂ := by have := min_le_right κ x'; linarith
  obtain ⟨hI, hmw⟩ := hbκ x₂ (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_neg hx₂0]; have := min_le_left κ x'; linarith)
  have hray : x₂ ∈ Side.left.ray := by show (0 : ℝ) < -1 * x₂; linarith
  have hfr := tB.free x₂ hray
  have hre₂ : fB x₂ = ((fB x₂).re : ℂ) := real_of (tB.im_ray hray)
  have hltY : (fB x₂).re < y := by
    have h1 := tB.pos_pos (s := -x₂) (by linarith)
    have h2 : (0 : ℝ) < -1 * ((fB ((-1 * -x₂ : ℝ) : ℂ)).re - y) := h1
    rw [show (-1 : ℝ) * -x₂ = x₂ by ring] at h2; linarith
  obtain ⟨hw1, hw2⟩ := hkey _ hI
  set w := (G₀ ((fB x₂).re : ℝ)).re with hw
  have hwY : w < Y := by rw [← hG₀]; exact hmono hI hyI hltY
  have hx₂V : (x₂ : ℂ) ∈ V := hrV x₂ ⟨by linarith, by linarith⟩
  have hx₂U : (x₂ : ℂ) ∈ U := ⟨hx₂V, Or.inr (by simpa using hx₂0)⟩
  have hfw : fA w = fB x₂ := by rw [← hw1, hw2, ← hre₂]
  have hwT : fA w ∉ seen S A u := fun h1 => hfr (hTT _ (hVb' _ hx₂V (real_mem x₂)) (hfw ▸ h1))
  have hG₂ : G x₂ = w := by
    have h1 := real_of (trans_real tB.plate cut.slit.plate hO hx₂U)
    have h2 : fA (G x₂) = fB x₂ := trans_eq tB.plate cut.slit.plate hO hx₂U (real_mem x₂)
    refine cut.slit.single (by rw [show G x₂ = _ from h1]; exact real_mem _) (real_mem w) (h2.trans hfw.symm) ?_
    rw [h2, ← hfw]; exact hwT
  have hm0 : 0 ≤ m := by rw [hm]; split_ifs; exacts [le_max_left _ _, le_rfl]
  -- the point `x₁` is before the landing point
  have hVU : V ∩ H ⊆ U := fun z hz => ⟨hz.1, Or.inl (Or.inl (show (0 : ℝ) < z.im from hz.2).ne')⟩
  have hGc : ContinuousOn G U := (trans_diff tB.plate cut.slit.plate hO).continuousOn
  have hclos : ∀ x : ℝ, (x : ℂ) ∈ V → (x : ℂ) ∈ U → G x ∈ closure (G '' (V ∩ H)) := fun x h1 h2 =>
    ((hGc x h2).mono hVU).mem_closure_image (hVo.inter_closure ⟨h1, mem_closure_uh (real_mem x)⟩)
  obtain ⟨hx₁p, hx₁Y'⟩ := straddle cut.tip cut.cpt cut.real ((strip_up _ _ _).image _ (hGc.mono hVU))
    (by rintro _ ⟨z, hz, rfl⟩; exact trans_mem hO (hVU hz) hz.2)
    (by
      rintro _ ⟨z, hz, rfl⟩ h1
      obtain ⟨w', hw', h2⟩ := cut.image _ h1
      have h3 : fA (G z) = fB z := trans_eq tB.plate cut.slit.plate hO (hVU hz) (H_sub hz.2)
      have h4 : pt (fB z) = A.run w' := by rw [← h3, h2]; exact N17_2Chart.pt_value (hrs w' ⟨hu.1.trans_le hw'.1, hw'.2⟩)
      exact tB.disj z hz.2 (hAB w' ⟨hu.1.le.trans hw'.1, hw'.2⟩ _ h4))
    (x := x₁) (w := w) (hG₁ ▸ hclos x' hx'V hx'U) (hG₂ ▸ hclos x₂ hx₂V hx₂U) (hm0.trans_lt hmw) hwY hx₁0 hx₁Y
  have hlt : x₁ < w := by
    rw [hm, ite_eq_left hx₁Y'] at hmw; exact (le_max_right _ _).trans_lt hmw
  -- the turn
  obtain ⟨n, hn, -, hT⟩ := trans_turn tB.plate cut.slit.plate hO hx'U
  have hfull := turn_back tB.plate cut.slit.plate hO (p := x₂) (q := x') (η := η₀) (by linarith) hη0
    (fun z hz => hVU ⟨⟨⟨by linarith [hz.1.1.1], hz.1.1.2⟩, hz.1.2⟩, hz.2⟩) hx₂U hx'U
    (flat_both tB.toSlit cut.slit hO hx₂U hG₂ hfr hwT) hn (by
      show (G x').re < (G x₂).re
      rw [hG₂, Complex.ofReal_re]; exact hlt)
  obtain ⟨ε₂, hε₂, R₂⟩ := read_local cut.slit.plate (cut.bank s ⟨hs.1, hsu⟩ x₁ hx₁p hfx₁)
  obtain ⟨ε₃, hε₃, R₃⟩ := hT (chi k) g ε₂ (fun _ => lam k) hε₂ R₂
  have h1 := N59_2Fin.read_unique hε₁ hε₃ R₁ R₃ .left
  have h2 : chi k * (n * (2 * π)) = 0 := by linarith
  have h3 := (mul_eq_zero.1 h2).resolve_left (N27_3K7.chi_pos hk).ne'
  rw [h3, abs_zero] at hfull
  linarith [Real.pi_pos]

end IGBlueprint.Lib.N59_1Fin
