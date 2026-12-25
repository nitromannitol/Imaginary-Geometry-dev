import MoT.S08EG

/-!
# Piece 8f, part E: the end `+∞` of a chart with a free end

`FreeEnd.ultra`: if `F` has a free end (`Anc6.FreeEnd`) in a convex domain, then the only way in the strip to the force is the end `+∞`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint TopologicalSpace
open scoped Real NNReal

namespace MoT.S08F
open Anc6 Anc8 S08E

theorem exp_neg_im {z : ℂ} : (Complex.exp (-z)).im = -(Real.exp (-z.re) * Real.sin z.im) := by
  simp [Complex.exp_im]

/-- A point with negative imaginary part is `exp (-z)` for a point `z` of the strip. -/
theorem exists_exp {ζ : ℂ} (h : ζ.im < 0) : ∃ z ∈ S, Complex.exp (-z) = ζ ∧ ‖ζ‖ = Real.exp (-z.re) := by
  have h1 : -ζ ∈ QuantumZipper.H := show 0 < (-ζ).im by rw [Complex.neg_im]; linarith
  have h0 : -ζ ≠ 0 := fun h2 => by rw [neg_eq_zero.1 h2] at h; exact lt_irrefl _ h
  have h2 := toH_ofH h0
  rw [toH, neg_inj] at h2
  exact ⟨ofH (-ζ), ofH_mem h1, h2, by conv_lhs => rw [← h2, Complex.norm_exp, Complex.neg_re]⟩

/-- A real point is a limit of `exp (-z)` along a side. -/
theorem exists_side {x : ℝ} (hx : x ≠ 0) (h1 : |x| < 1) : ∃ X : ℝ, 0 < X ∧ ∃ y : ℝ, (y = 0 ∨ y = π) ∧
    Tendsto (fun z : ℂ => Complex.exp (-z)) (edge X y) (𝓝 (x : ℂ)) := by
  have hc : ∀ X y : ℝ, Tendsto (fun z : ℂ => Complex.exp (-z)) (edge X y) (𝓝 (Complex.exp (-((X : ℂ) + y * Complex.I)))) := fun X y =>
    ((Complex.continuous_exp.comp continuous_neg).tendsto _).mono_left nhdsWithin_le_nhds
  have h2 : 0 < -Real.log |x| := neg_pos.2 (Real.log_neg (abs_pos.2 hx) h1)
  have h3 := toH_low (-Real.log |x|)
  have h4 := toH_up (-Real.log |x|)
  rw [neg_neg, Real.exp_log (abs_pos.2 hx)] at h3 h4
  rw [toH] at h3 h4
  refine ⟨_, h2, ?_⟩
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨π, Or.inr rfl, ?_⟩
    have := hc (-Real.log |x|) π
    rw [← neg_neg (Complex.exp _), h4, ← Complex.ofReal_neg] at this
    nth_rewrite 2 [abs_of_neg h] at this; rwa [neg_neg] at this
  · refine ⟨0, Or.inl rfl, ?_⟩
    have := hc (-Real.log |x|) 0
    rw [← neg_neg (Complex.exp _), h3, Complex.ofReal_neg, neg_neg] at this
    nth_rewrite 2 [abs_of_pos h] at this; exact this

variable {𝒟 : Anc6.Frame} {F : ℂ → ℂ} {U V : ℂ}

theorem tendsto_exp_pos : Tendsto (fun z : ℂ => Complex.exp (-z)) endPos (𝓝 0) := by
  have h := tendsto_toH_pos.neg
  rw [neg_zero] at h
  exact h.congr fun z => by rw [toH, neg_neg]

theorem freeEnd_pos (h : FreeEnd 𝒟 F U V) : Tendsto F endPos (𝓝 V) := by
  obtain ⟨ε, hε, g, hg, -, h0, hF⟩ := h.analytic
  have h1 : Tendsto g (𝓝 0) (𝓝 V) := h0 ▸ (hg.continuousOn.continuousAt (ball_mem_nhds _ hε)).tendsto
  refine (h1.comp tendsto_exp_pos).congr' ?_
  filter_upwards [tendsto_exp_pos (ball_mem_nhds _ hε), S_mem_endPos] with z hz hS
  exact (hF z hS hz).symm

/-- **The way to the force.** -/
theorem freeEnd_ultra (h : FreeEnd 𝒟 F U V) (hcv : Convex ℝ (points 𝒟.win)) (𝒰 : Ultrafilter ℂ) (hS : S ∈ 𝒰) (hF : Tendsto F 𝒰 (𝓝 V)) :
    (𝒰 : Filter ℂ) ≤ endPos := by
  set O := points 𝒟.win with hO
  have hOo : IsOpen O := 𝒟.win.2
  obtain ⟨ε, hε, g, hg, hgi, h0, hFg⟩ := h.analytic
  intro A hA
  obtain ⟨M, hM⟩ := mem_endPos.1 hA
  set r := min (min ε 1) (Real.exp (-M)) with hr
  have hr0 : 0 < r := lt_min (lt_min hε one_pos) (Real.exp_pos _)
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hsub : ball (0 : ℂ) r ⊆ ball 0 ε := ball_subset_ball hrε
  have han := (hg.mono hsub).analyticOnNhd isOpen_ball
  -- images of open sets are open
  have hopen : ∀ s ⊆ ball (0 : ℂ) r, IsOpen s → IsOpen (g '' s) := by
    rcases han.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨c, hc⟩ | h3
    · exfalso
      have a1 : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
      have a2 := hgi (hsub a1) (hsub (mem_ball_self hr0)) ((hc _ a1).trans (hc _ (mem_ball_self hr0)).symm)
      rw [Complex.ofReal_eq_zero] at a2; linarith
    · exact h3
  have hV : V ∈ g '' ball (0 : ℂ) r := ⟨0, mem_ball_self hr0, h0⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hopen _ Subset.rfl isOpen_ball) V hV
  set L := g '' (ball (0 : ℂ) r ∩ {ζ | ζ.im < 0}) with hL
  set R := g '' (ball (0 : ℂ) r ∩ {ζ | 0 < ζ.im}) with hR
  have hLo : IsOpen L := hopen _ inter_subset_left (isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const))
  have hRo : IsOpen R := hopen _ inter_subset_left (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
  have hLR : Disjoint L R := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have := hgi (hsub hy.1) (hsub hx.1) he
    rw [this] at hy; exact lt_asymm (show x.im < 0 from hx.2) hy.2
  have hreal : ∀ ζ ∈ ball (0 : ℂ) r, ζ.im = 0 → g ζ ∉ O := by
    intro ζ hζ hi hgO
    have e : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [hi])
    have hfr : ∀ p ∈ frontier O, p ∉ O := fun p hp hpO => by
      rw [hOo.frontier_eq] at hp; exact hp.2 hpO
    by_cases hz : ζ.re = 0
    · rw [e, hz, Complex.ofReal_zero, h0] at hgO; exact hfr V h.force hgO
    · have hn : |ζ.re| < 1 := (Complex.abs_re_le_norm ζ).trans_lt ((mem_ball_zero_iff.1 hζ).trans_le hr1)
      obtain ⟨X, hX, y, hy, hlim⟩ := exists_side hz hn
      obtain ⟨p, hp, -, -, hFp⟩ := h.sides X hX y hy
      rw [← e] at hlim
      have := neBot_edge X hy
      have h3 : Tendsto F (edge X y) (𝓝 (g ζ)) := by
        refine (((hg.continuousOn.continuousAt (isOpen_ball.mem_nhds (hsub hζ))).tendsto).comp hlim).congr' ?_
        filter_upwards [hlim (isOpen_ball.mem_nhds (hsub hζ)), S_mem_edge X y] with z hz hS
        exact (hFg z hS hz).symm
      rw [tendsto_nhds_unique h3 hFp] at hgO; exact hfr p hp hgO
  have hcover : ball V δ ∩ O ⊆ L ∪ R := by
    rintro w ⟨hw, hwO⟩
    obtain ⟨ζ, hζ, rfl⟩ := hball hw
    rcases lt_trichotomy ζ.im 0 with h1 | h1 | h1
    · exact Or.inl ⟨ζ, ⟨hζ, h1⟩, rfl⟩
    · exact absurd hwO (hreal ζ hζ h1)
    · exact Or.inr ⟨ζ, ⟨hζ, h1⟩, rfl⟩
  have hLF : ∀ w ∈ L, ∃ z ∈ S, M ≤ z.re ∧ F z = w := by
    rintro _ ⟨ζ, ⟨hζ, h1⟩, rfl⟩
    obtain ⟨z, hz, h2, h3⟩ := exists_exp h1
    refine ⟨z, hz, ?_, by rw [hFg z hz (h2 ▸ hsub hζ), h2]⟩
    have h4 := (mem_ball_zero_iff.1 hζ).trans_le (min_le_right _ _)
    rw [h3] at h4
    have := Real.exp_lt_exp.1 h4; linarith
  have hne : ((ball V δ ∩ O) ∩ L).Nonempty := by
    have h1 := (freeEnd_pos h) (ball_mem_nhds V hδ)
    have h2 := tendsto_exp_pos (ball_mem_nhds _ hr0)
    obtain ⟨z, ⟨hz1, hz2⟩, hzS⟩ := (inter_mem (inter_mem h1 h2) S_mem_endPos : _ ∈ endPos) |> Filter.nonempty_of_mem
    refine ⟨F z, ⟨hz1, h.conf.maps hzS⟩, Complex.exp (-z), ⟨hz2, ?_⟩, (hFg z hzS (hsub hz2)).symm⟩
    show (Complex.exp (-z)).im < 0
    rw [exp_neg_im, neg_lt_zero]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mem_S.1 hzS).1 (mem_S.1 hzS).2)
  have hall : ball V δ ∩ O ⊆ L := ((convex_ball V δ).inter hcv).isPreconnected.subset_left_of_subset_union hLo hRo hLR hcover hne
  filter_upwards [hF (ball_mem_nhds V hδ), hS] with z hz hzS
  obtain ⟨z', hz', h1, h2⟩ := hLF _ (hall ⟨hz, h.conf.maps hzS⟩)
  rw [h.conf.inj hz' hzS h2] at h1
  exact hM ⟨h1, hzS⟩

/-- Points of the domain near the force are in the image. -/
theorem freeEnd_near (h : FreeEnd 𝒟 F U V) {b : ℕ → ℂ} (hb : ∀ᶠ n in atTop, b n ∈ points 𝒟.win) (hl : Tendsto b atTop (𝓝 V)) :
    ∀ᶠ n in atTop, b n ∈ F '' S := by
  obtain ⟨ε, hε, hs⟩ := h.near
  filter_upwards [hb, hl (ball_mem_nhds V hε)] with n h1 h2
  obtain ⟨z, hz, he⟩ := hs ⟨h2, h1⟩
  exact ⟨z, (mem_rightStrip.1 hz).1, he⟩

theorem freeEnd_right (h : FreeEnd 𝒟 F U V) {X : ℝ} (hX : 0 < X) {y : ℝ} (hy : y = 0 ∨ y = π) :
    ∃ ζ, ζ ∉ points 𝒟.win ∧ Tendsto F (edge X y) (𝓝 ζ) := by
  obtain ⟨ζ, h1, -, -, h2⟩ := h.sides X hX y hy
  refine ⟨ζ, fun h3 => ?_, h2⟩
  rw [IsOpen.frontier_eq (s := points 𝒟.win) 𝒟.win.2] at h1; exact h1.2 h3

end MoT.S08F
