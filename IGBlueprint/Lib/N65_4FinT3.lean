import IGBlueprint.Lib.N65_4FinT1
import IGBlueprint.Lib.N59_1FinTst
import IGBlueprint.Lib.N67_1FinTrn

/-!
# Node 65.4: no common landing on two sides, with turns

`two_sides`: two walks in fields which agree near `y` do not land together at `y` on two sides of their roots, when the walk on the right side has at least the angle of
the walk on the left side. This is `N59_1Fin.no_common` for two fields and two angles.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (RH LocalRead isOpen_uh points_half)
open QuantumZipper (Hbar)

/-- **Two walks do not land together on two sides**, in fields which agree near the landing point, when the angle of the walk on the right side is at least the
angle of the walk on the left side. (The proof is the one of `N59_1Fin.no_common`; the turn is now taken with its sign.) -/
theorem two_sides {k : ℝ} (hk : flowing k) {gA gB : HField} {a₁ b₁ : ℝ} (hab : b₁ ≤ a₁) {O : Set ℂ} (hOo : IsOpen O) (hsame : Same O gA gB) {r r' y ρ : ℝ} {S S' A B : Curve} {a b t v : ℝ} (hA : A.Simple) (hB : B.Simple)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ico (0 : ℝ) t) (hb : b ∈ Ico (0 : ℝ) v) (h : A.part a t = B.part b v)
    (hop : ∀ s ∈ Ioo a t, A.run s ∈ half) (hy : A.run t = realPt y)
    (hρ : 0 < ρ) (hρO : ball (y : ℂ) ρ ⊆ O) (hfar : ∀ z ∈ ball (y : ℂ) ρ, (pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a) ∧ pt z ∉ S'.trace ∧ pt z ∉ B.run '' Icc 0 b)
    (hside : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → r < w ∧ w < r')
    {fA₀ fB : ℂ → ℂ} {θA₀ θB : ℂ → ℝ} (tA₀ : Tip r .right (seen S A t) y fA₀ θA₀)
    (cA : ∀ t₀ < t, ∃ u ∈ Ioo a t, t₀ < u ∧ ∃ h η Φ ϕ Z Y, Cut k (shift gA a₁) r .right S A a t u fA₀ θA₀ h η Φ ϕ Z Y)
    (tB : Tip r' .left (seen S' B v) y fB θB)
    (cB : ∀ t₀ < v, ∃ u ∈ Ioo b v, t₀ < u ∧ ∃ h η Φ ϕ Z Y, Cut k (shift gB b₁) r' .left S' B b v u fB θB h η Φ ϕ Z Y) : False := by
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
  have hWstrip : ∀ x : ℝ, x ∈ Icc (-x') x' → ball (x : ℂ) η₀ ∩ H ⊆ V ∩ H := fun x hx z hz => by
    have h1 := hz.1
    rw [mem_ball, Complex.dist_eq] at h1
    have h2 := (Complex.abs_re_le_norm (z - x)).trans_lt h1
    have h3 := (Complex.abs_im_le_norm (z - x)).trans_lt h1
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h2
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3
    exact ⟨⟨⟨by linarith [hx.1, h2.1], by linarith [hx.2, h2.2]⟩, h3⟩, hz.2⟩
  have hfull := N67_1Fin.turn_over (G := G) (W := V ∩ H) (p := x₂) (q := x') (δ := η₀) hO.isOpen (trans_diff tB.plate cut.slit.plate hO)
    (trans_inj tB.plate cut.slit.plate hO) (fun z hz hz' => trans_mem hO hz hz')
    (fun x hx => ⟨trans_real tB.plate cut.slit.plate hO hx, trans_deriv tB.plate cut.slit.plate hO hx⟩) (trans_lift tB.plate cut.slit.plate hO)
    (hVo.inter isOpen_uh) (strip_up _ _ _) inter_subset_right hVU (by linarith) hx₂U hx'U hη0 (hWstrip x₂ ⟨by linarith, by linarith⟩)
    (hWstrip x' ⟨by linarith, le_rfl⟩) (flat_both tB.toSlit cut.slit hO hx₂U hG₂ hfr hwT) (by
      show (G x').re < (G x₂).re
      rw [hG₂, Complex.ofReal_re]; exact hlt)
  have := neBot_real x'
  have hn2 : (n : ℝ) * (2 * π) = 2 * π := tendsto_nhds_unique hn hfull
  obtain ⟨ε₂, hε₂, R₂⟩ := read_local cut.slit.plate (cut.bank s ⟨hs.1, hsu⟩ x₁ hx₁p hfx₁)
  obtain ⟨ε₄, hε₄, R₄⟩ := read_same (hsame.shift hOo a₁) hOo cut.slit.plate hε₂ (by rw [hfx₁, ← hfB]; exact hρO hx'b) R₂
  obtain ⟨ε₃, hε₃, R₃⟩ := hT (chi k) (shift gB a₁) ε₄ (fun _ => lam k) hε₄ R₄
  have h1 := N59_2Fin.read_unique hε₁ hε₃ (read_unshift tB.plate R₁) (read_unshift tB.plate R₃) .left
  rw [hn2] at h1
  have h3 := mul_pos (N27_3K7.chi_pos hk) (show 0 < 2 * π by positivity)
  linarith

end IGBlueprint.Lib.N65_4Fin
