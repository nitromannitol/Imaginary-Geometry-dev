import IGBlueprint.Lib.N80_1GreenUnique

/-!
# Node 79.1, `LayerStep`: the reflection at the real axis

A function which is analytic above the real axis, with limits `I * h` on the axis, has near each point `x` of the axis the real part of an
analytic function `G` as odd reflection, and `h` is the imaginary part of `G` plus a constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N79_1Foy

open IGBlueprint.Lib.N80GreenUnique

/-- The open upper half plane. -/
def up : Set ℂ := {z | 0 < z.im}

theorem isOpen_up : IsOpen up := isOpen_lt continuous_const continuous_im

theorem oddExt_shift (u : ℂ → ℝ) (x : ℝ) (z : ℂ) : oddExt (fun y => u (y + x)) z = oddExt u (z + x) := by
  simp [oddExt]

/-- An analytic function whose real part vanishes on a convex open set is constant there. -/
theorem const_of_re {S : Set ℂ} (hS : IsOpen S) (hc : Convex ℝ S) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f S)
    (h0 : ∀ z ∈ S, (f z).re = 0) : ∀ z ∈ S, ∀ y ∈ S, f z = f y := by
  intro z hz y hy
  rcases (hf.analyticOnNhd hS).is_constant_or_isOpen hc.isPreconnected with ⟨w, hw⟩ | h
  · rw [hw z hz, hw y hy]
  · exfalso
    have h1 := h S subset_rfl hS
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 h1 (f z) (mem_image_of_mem f hz)
    have h2 : f z + (δ / 2 : ℝ) ∈ ball (f z) δ := by
      rw [mem_ball, dist_eq, add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    obtain ⟨v, hv, he⟩ := hb h2
    have h3 := h0 v hv
    rw [he, add_re, h0 z hz, ofReal_re] at h3
    linarith

theorem local_rep {f : ℂ → ℂ} {h : ℝ → ℝ} {x R : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball (x : ℂ) R ∩ up))
    (hl : ∀ s : ℝ, |s - x| < R → Tendsto f (𝓝[up] (s : ℂ)) (𝓝 (I * h s))) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball (x : ℂ) R) ∧
      (∀ z ∈ ball (x : ℂ) R, (G z).re = oddExt (fun z => (f z).re) z) ∧
      ∃ c : ℝ, ∀ s : ℝ, |s - x| < R → h s = (G s).im + c := by
  have hop : IsOpen (ball (x : ℂ) R ∩ up) := isOpen_ball.inter isOpen_up
  have hin : ∀ z ∈ half R, z + x ∈ ball (x : ℂ) R ∩ up := fun z hz => ⟨by simpa [dist_eq] using hz.1, by simpa [up] using hz.2⟩
  have hd1 : DifferentiableOn ℂ (fun z => f (z + x)) (half R) :=
    hf.comp (differentiableOn_id.add_const _) hin
  have h1 : HarmonicOnNhd (oddExt fun z => (f (z + x)).re) (ball 0 R) := by
    refine oddExt_harmonic (fun z hz => ((hd1.analyticOnNhd (isOpen_half R)) z hz).harmonicAt_re) fun s hs => ?_
    have h2 : Tendsto (fun z : ℂ => z + x) (𝓝[half R] (s : ℂ)) (𝓝[up] ((s + x : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun z : ℂ => z + x := by fun_prop
        have h3 := this.tendsto (s : ℂ)
        rw [ofReal_add]
        exact h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using (hin z hz).2
    have h4 := (continuous_re.tendsto _).comp ((hl (s + x) (by simpa using hs)).comp h2)
    simpa [Function.comp_def] using h4
  obtain ⟨G₀, hG₀, hGr₀⟩ := h1.exists_analyticOnNhd_ball_re_eq
  have hsh : ∀ z ∈ ball (x : ℂ) R, z - x ∈ ball (0 : ℂ) R := fun z hz => by simpa [dist_eq] using hz
  obtain ⟨G, hG, hGr⟩ : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball (x : ℂ) R) ∧ ∀ z ∈ ball (x : ℂ) R, (G z).re = oddExt (fun z => (f z).re) z := by
    refine ⟨fun z => G₀ (z - x), ?_, fun z hz => ?_⟩
    · exact (hG₀.differentiableOn.comp (differentiableOn_id.sub_const _) hsh).analyticOnNhd isOpen_ball
    · have h3 := hGr₀ (hsh z hz)
      simp only at h3
      rw [h3, oddExt_shift (fun z => (f z).re) x, sub_add_cancel]
  have hpt : ∀ s : ℝ, |s - x| < R → (s : ℂ) ∈ ball (x : ℂ) R := fun s hs => by
    rw [mem_ball, dist_eq, ← ofReal_sub, norm_real]; exact hs
  have hcst : ∃ c : ℂ, ∀ z ∈ ball (x : ℂ) R ∩ up, f z - G z = c := by
    have h1 := const_of_re hop ((convex_ball _ _).inter ((convex_halfSpace_im_gt 0))) (hf.sub (hG.differentiableOn.mono inter_subset_left))
      (fun z hz => by
        have h2 := hGr z hz.1
        have h3 : 0 < z.im := hz.2
        rw [Pi.sub_apply, sub_re, h2, oddExt, ite_eq_left h3, sub_self])
    have h3 : (x : ℂ) + (R / 2 : ℝ) * I ∈ ball (x : ℂ) R ∩ up := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      · simp [up, hR]
    exact ⟨_, fun z hz => h1 z hz _ h3⟩
  obtain ⟨c, hc⟩ := hcst
  refine ⟨G, hG, hGr, c.im, fun s hs => ?_⟩
  have hne : (𝓝[up] (s : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : closure up = {z : ℂ | 0 ≤ z.im} := closure_setOfPred_lt_im 0
    rw [this]; simp
  have h1 : Tendsto (fun z => f z - G z) (𝓝[up] (s : ℂ)) (𝓝 (I * h s - G s)) :=
    (hl s hs).sub (((hG _ (hpt s hs)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun z => f z - G z) (𝓝[up] (s : ℂ)) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hpt s hs))] with z h1 h2
    exact (hc z ⟨h2, h1⟩).symm
  have h3 := congrArg Complex.im (tendsto_nhds_unique h1 h2)
  simp at h3
  linarith

end IGBlueprint.Lib.N79_1Foy
