import IGBlueprint.Lib.N79_1FoyRef
import InteractingSLE.Spec.Analysis.SchwarzHarmonic
import InteractingSLE.Spec.Sec7.Aux37SideReflect
import IGBlueprint.Geometry

/-!
# 78.1, `boundary_steps`: comparison of two boundary charts

`turn_near`: a univalent map of an upper half disk into the unit disk whose modulus tends to 1 at the real diameter has boundary values `cis (θ s)`, with `θ`
continuous and strictly increasing. This is the local comparison of the boundary of the region with the boundary of a cell or of the exterior of a ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace

namespace IGBlueprint.Lib.N78_Bds

open IGBlueprint
open QuantumZipper (H Hbar)
open InteractingSLE.Analysis.SchwarzHarmonic InteractingSLE.Sec7.Aux37Side

/-- A continuous logarithm of an analytic function is analytic. -/
theorem diff_of_exp {S : Set ℂ} (hS : IsOpen S) {f g : ℂ → ℂ} (hf : ContinuousOn f S) (hg : DifferentiableOn ℂ g S)
    (h : ∀ z ∈ S, exp (f z) = g z) : DifferentiableOn ℂ f S := by
  intro z hz
  have hSz := hS.mem_nhds hz
  have hfz : ContinuousAt f z := hf.continuousAt hSz
  have hgz : g z ≠ 0 := h z hz ▸ exp_ne_zero _
  have h1 : ∀ᶠ w in 𝓝 z, f w = f z + log (g w / g z) := by
    have h2 : ∀ᶠ w in 𝓝 z, dist (f w) (f z) < Real.pi := hfz.eventually (ball_mem_nhds _ Real.pi_pos)
    filter_upwards [h2, hSz] with w hw hwS
    have h3 : |(f w - f z).im| < Real.pi := (abs_im_le_norm _).trans_lt (by rwa [← dist_eq])
    rw [← h w hwS, ← h z hz, ← exp_sub, log_exp (abs_lt.1 h3).1 (abs_lt.1 h3).2.le]
    ring
  have h4 : DifferentiableAt ℂ (fun w => f z + log (g w / g z)) z := by
    refine (DifferentiableAt.clog ((hg.differentiableAt hSz).div_const _) ?_).const_add _
    rw [div_self hgz]; exact one_mem_slitPlane
  exact (h4.congr_of_eventuallyEq h1).differentiableWithinAt

theorem mem_ball_real {x r s : ℝ} : (s : ℂ) ∈ ball (x : ℂ) r ↔ s ∈ Ioo (x - r) (x + r) := ofReal_mem_ball_iff

theorem conj_ball {x r : ℝ} {z : ℂ} (hz : z ∈ ball (x : ℂ) r) : (starRingEnd ℂ) z ∈ ball (x : ℂ) r := by
  rw [mem_ball, dist_eq] at hz ⊢
  rwa [show (starRingEnd ℂ) z - (x : ℂ) = (starRingEnd ℂ) (z - x) by simp, norm_conj]

/-- **The local comparison.** -/
theorem turn_near {G : ℂ → ℂ} {x r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ G (H ∩ ball (x : ℂ) r)) (hi : InjOn G (H ∩ ball (x : ℂ) r))
    (hlt : ∀ z ∈ H ∩ ball (x : ℂ) r, ‖G z‖ < 1)
    (hlim : ∀ s ∈ Ioo (x - r) (x + r), Tendsto (fun z => ‖G z‖) (𝓝[H] (s : ℂ)) (𝓝 1)) :
    ∃ ε > 0, ε ≤ r ∧ ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioo (x - ε) (x + ε)) ∧ StrictMonoOn θ (Ioo (x - ε) (x + ε)) ∧
      ∀ s ∈ Ioo (x - ε) (x + ε), Tendsto G (𝓝[H] (s : ℂ)) (𝓝 (cis (θ s))) := by
  -- a smaller half disk without zeros
  obtain ⟨ε, hε, hεr, hne⟩ : ∃ ε > 0, ε ≤ r ∧ ∀ z ∈ H ∩ ball (x : ℂ) ε, G z ≠ 0 := by
    have h1 : ∀ᶠ z in 𝓝[H] (x : ℂ), 0 < ‖G z‖ :=
      (hlim x ⟨by linarith, by linarith⟩).eventually_const_lt zero_lt_one
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨min δ r, lt_min hδ hr, min_le_right _ _, fun z hz =>
      norm_pos_iff.1 (h2 ⟨ball_subset_ball (min_le_left _ _) hz.2, hz.1⟩)⟩
  set O := H ∩ ball (x : ℂ) ε with hO
  have hOr : O ⊆ H ∩ ball (x : ℂ) r := inter_subset_inter_right _ (ball_subset_ball hεr)
  have hOo : IsOpen O := QuantumZipper.isOpen_H.inter isOpen_ball
  have hOc : Convex ℝ O := (convex_halfSpace_im_gt (0 : ℝ)).inter (convex_ball _ _)
  have hOn : O.Nonempty := ⟨x + (ε / 2 : ℝ) * I, by show 0 < ((x : ℂ) + (ε / 2 : ℝ) * I).im; simp [hε],
    by rw [mem_ball, dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]; linarith⟩
  have hIoo : Ioo (x - ε) (x + ε) ⊆ Ioo (x - r) (x + r) := Ioo_subset_Ioo (by linarith) (by linarith)
  -- the logarithm
  have hOs : IsSimplyConnected O := by
    have := hOc.contractibleSpace hOn
    exact (inferInstance : SimplyConnectedSpace O)
  obtain ⟨l, hlc, hle⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    hOs hOo ((hd.mono hOr).continuousOn)
    (by rintro ⟨z, hz, h0⟩; exact hne z hz h0)
  have hld : DifferentiableOn ℂ l O := diff_of_exp hOo hlc (hd.mono hOr) hle
  have hlre : ∀ z ∈ O, (l z).re = Real.log ‖G z‖ := fun z hz => by
    rw [← hle hz, Function.comp_apply, norm_exp, Real.log_exp]
  -- its real part vanishes on the diameter
  have hu : HarmonicOnNhd (fun z => (l z).re) (ball (x : ℂ) ε ∩ H) := fun z hz =>
    ((hld.analyticOnNhd hOo) z ⟨hz.2, hz.1⟩).harmonicAt_re
  have hE : HarmonicOnNhd (oddExtension fun z => (l z).re) (ball (x : ℂ) ε) := by
    refine harmonicOnNhd_oddExtension isOpen_ball (fun z hz => conj_ball hz) hu fun s hs => ?_
    have h1 := hlim s (hIoo (mem_ball_real.1 hs))
    have h2 : Tendsto (fun z => Real.log ‖G z‖) (𝓝[ball (x : ℂ) ε ∩ H] (s : ℂ)) (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at this
      exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hlre z ⟨hz.2, hz.1⟩).symm
  obtain ⟨F, hF, hFre⟩ := hE.exists_analyticOnNhd_ball_re_eq
  -- `l` extends
  obtain ⟨z₀, hz₀⟩ := hOn
  have hOb : O ⊆ ball (x : ℂ) ε := inter_subset_right
  have hcon := N79_1Foy.const_of_re hOo hOc (f := fun z => l z - F z) (hld.sub (hF.differentiableOn.mono hOb)) fun z hz => by
    have h1 := hFre (hOb hz)
    simp only [oddExtension_of_pos (show 0 < z.im from hz.1)] at h1
    have h2 : (F z).re = (l z).re := h1
    rw [sub_re, h2, sub_self]
  set c := l z₀ - F z₀ with hc
  have hlF : ∀ z ∈ O, l z = F z + c := fun z hz => by
    have := hcon z hz z₀ hz₀
    rw [hc]; linear_combination this
  have hcre : c.re = 0 := by
    have h1 := hFre (hOb hz₀)
    simp only [oddExtension_of_pos (show 0 < z₀.im from hz₀.1)] at h1
    have h2 : (F z₀).re = (l z₀).re := h1
    rw [hc, sub_re, h2, sub_self]
  set w : ℂ → ℂ := fun z => -I * (F z + c) with hw
  have hwd : DifferentiableOn ℂ w (ball (x : ℂ) ε) := (hF.differentiableOn.add_const _).const_mul _
  have hwe : ∀ z, exp (w z * I) = exp (F z + c) := fun z => by
    congr 1; simp only [hw]; linear_combination (-(F z + c)) * I_mul_I
  have hwG : ∀ z ∈ O, exp (w z * I) = G z := fun z hz => by rw [hwe, ← hlF z hz]; exact hle hz
  have hwim : ∀ z, (w z).im = -(F z).re := fun z => by simp [hw, hcre]
  have hR : InteractingSLE.R16.IsRealBoundaryConformal w x ε := by
    refine ⟨hwd.mono inter_subset_right, hwd.continuousOn.mono inter_subset_right, fun z hz h0 => ?_, fun z hz => ?_, fun a ha b hb hab => ?_⟩
    · have h1 : (F z).re = oddExtension (fun z => (l z).re) z := hFre hz
      rw [hwim, h1, oddExtension_of_im_eq_zero h0, neg_zero]
    · show 0 < (w z).im
      have h1 : (F z).re = oddExtension (fun z => (l z).re) z := hFre hz.2
      rw [hwim, h1, oddExtension_of_pos (show 0 < z.im from hz.1), hlre z hz, neg_pos]
      exact Real.log_neg (norm_pos_iff.2 (hne z hz)) (hlt z (hOr hz))
    · refine hi (hOr ha) (hOr hb) ?_
      rw [← hwG a ha, ← hwG b hb, hab]
  refine ⟨ε, hε, hεr, fun s => (w s).re, ?_, strictMonoOn_re hR, fun s hs => ?_⟩
  · exact continuous_re.comp_continuousOn (hwd.continuousOn.comp continuous_ofReal.continuousOn fun s hs => mem_ball_real.2 hs)
  · have hsb := mem_ball_real.2 hs
    have h1 : ContinuousAt (fun z => exp (w z * I)) (s : ℂ) :=
      (((hwd.continuousOn.continuousAt (isOpen_ball.mem_nhds hsb)).mul continuousAt_const)).cexp
    have h2 : ((w s).re : ℂ) = w s := by
      refine Complex.ext (ofReal_re _) ?_
      rw [ofReal_im, hR.2.2.1 s hsb (ofReal_im s)]
    unfold cis
    rw [h2]
    refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hsb)] with z h3 h4
    exact hwG z ⟨h3, h4⟩

end IGBlueprint.Lib.N78_Bds
