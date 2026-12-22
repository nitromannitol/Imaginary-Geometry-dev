import IGBlueprint.Lib.N9_3FinPiece
import IGBlueprint.Lib.N9_2Koebe
import IGBlueprint.Lib.N6_4FinSpec
import IGBlueprint.Lib.N6_5FinSide

/-!
# Node 9.3: the side derivative at a point with room

If a simple half-plane chord misses the disk of radius `h |x|` about the real point `x`, then the
normalized boundary derivative `sideD` at `x` is at most `48 / h` (Schwarz reflection and Koebe).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open N9_8 (ispec)
open N6_6Region

variable {c : Curve} {x : ℝ} {p : Pocket}

theorem half_ball (hp : ispec c x p) {r : ℝ} (hr : 0 < r)
    (hb : ∀ z ∈ ball (x : ℂ) r, pt z ∉ c.trace) :
    ∀ z ∈ QuantumZipper.H ∩ ball (x : ℂ) r, pt z ∈ onSphere p.dom := by
  have hcon : IsPreconnected (pt '' (ball (x : ℂ) r ∩ QuantumZipper.H)) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image pt
      OnePoint.continuous_coe.continuousOn
  have hxD := base_closure hp.1 hp.2.1
  obtain ⟨_, ⟨y, hyB, rfl⟩, hyD⟩ := mem_closure_iff.1 hxD (pt '' ball (x : ℂ) r)
    (OnePoint.isOpenMap_coe _ isOpen_ball) ⟨_, mem_ball_self hr, rfl⟩
  have hyH : y ∈ QuantumZipper.H := N17_2Chart.mem_half.1 (dom_in hp.1 hyD).1
  have h1 := hcon.subset_of_closure_inter_subset (dom_region hp.1).1
    ⟨pt y, ⟨y, ⟨hyB, hyH⟩, rfl⟩, hyD⟩ (by
      rintro _ ⟨hz, ⟨z, ⟨hzB, hzH⟩, rfl⟩⟩
      exact dom_closed hp.1 ⟨hz, ⟨z, hzH, rfl⟩, hb z hzB⟩)
  exact fun z hz => h1 ⟨z, ⟨hz.2, hz.1⟩, rfl⟩

theorem closed_ball' (hp : ispec c x p) {r : ℝ} (hr : 0 < r)
    (hb : ∀ z ∈ ball (x : ℂ) r, pt z ∉ c.trace) :
    ∀ z ∈ QuantumZipper.Hbar ∩ ball (x : ℂ) r, pt z ∈ closure (onSphere p.dom) := by
  rintro z ⟨hz, hzb⟩
  refine mem_closure_iff.2 fun O hO hzO => ?_
  have h1 : pt ⁻¹' O ∩ ball (x : ℂ) r ∈ 𝓝 z :=
    ((hO.preimage OnePoint.continuous_coe).inter isOpen_ball).mem_nhds ⟨hzO, hzb⟩
  have h2 : Tendsto (fun t : ℝ => z + (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have h3 : Continuous fun t : ℝ => z + (t : ℂ) * Complex.I := by fun_prop
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h4
  obtain ⟨t, ht, ht0⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
  have hH : z + (t : ℂ) * Complex.I ∈ QuantumZipper.H := by
    show 0 < (z + (t : ℂ) * Complex.I).im
    have h5 : 0 ≤ z.im := hz
    have h6 : (0 : ℝ) < t := ht0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re]
    linarith
  exact ⟨_, ht.1, half_ball hp hr hb _ ⟨hH, ht.2⟩⟩

/-- **The side derivative at a point with room.** -/
theorem sideD_le (hs : c.Simple) (hc : halfChord c) (hx : x ≠ 0) {h : ℝ} (hh : 0 < h)
    (hb : ∀ z ∈ ball (x : ℂ) (h * |x|), pt z ∉ c.trace) : sideD c x ≤ 48 / h := by
  have hr : 0 < h * |x| := mul_pos hh (abs_pos.2 hx)
  set r := h * |x| with hrd
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hs hc.1 hc.2.1 hc.2.2
    (x := x) (hb _ (mem_ball_self hr))
  obtain ⟨d, hd, hd1, hd2⟩ := N6_6.realDerivatives hp.1 (N6_5Fin.sign_mem _) hp.2.2.1
  have hsd : sideD c x = |x| / d := by
    rw [N6_6.sideD_eq hp, N6_6.realInv_at hp, hd2.deriv, abs_div, abs_mul, N6_5Fin.abs_sign, div_one,
      abs_inv, abs_of_pos hd, div_eq_mul_inv]
  have hchart := hp.1.2.2.2.2.1.1
  have e0 : p.chart (pt 0) ∈ c.trace := by
    rw [hchart.2.1]; exact N9_8.run_mem_trace c _
  have e1 : p.chart pole ∈ c.trace := by
    rw [hchart.2.2]; exact N9_8.run_mem_trace c _
  set T := InverseOn p.chart (closure half) with hT
  have hTs : ∀ q ∈ closure (onSphere p.dom), T q ∈ closure half ∧ p.chart (T q) = q := fun q hq => by
    rw [← N6_6Branch.closed_image hp.1] at hq
    exact N14_1.inverseOn_spec hq
  have hcl := closed_ball' hp hr hb
  have hop := half_ball hp hr hb
  have hne : ∀ z ∈ QuantumZipper.Hbar ∩ ball (x : ℂ) r, T (pt z) ≠ pole ∧ T (pt z) ≠ pt 0 := by
    intro z hz
    have h1 := (hTs _ (hcl z hz)).2
    exact ⟨fun e => hb z hz.2 (by rw [← h1, e]; exact e1),
      fun e => hb z hz.2 (by rw [← h1, e]; exact e0)⟩
  set ψ : ℂ → ℂ := fun z => value (T (pt z)) with hψ
  have hψT : ∀ z ∈ QuantumZipper.Hbar ∩ ball (x : ℂ) r, pt (ψ z) = T (pt z) := fun z hz =>
    N17_2Chart.pt_value (hne z hz).1
  have hsub : QuantumZipper.H ∩ ball (x : ℂ) r ⊆ QuantumZipper.Hbar ∩ ball (x : ℂ) r :=
    fun z hz => ⟨QuantumZipper.H_subset_Hbar hz.1, hz.2⟩
  have himg : ∀ z ∈ QuantumZipper.H ∩ ball (x : ℂ) r, T (pt z) ∈ half := by
    intro z hz
    have h1 := hop z hz
    rw [← N9_8.image_half hp.1] at h1
    obtain ⟨q, hq, hqe⟩ := h1
    rw [← hqe, hT, N6_6Branch.inverse_at hp.1 (subset_closure hq)]
    exact hq
  have hcont : ContinuousOn ψ (QuantumZipper.Hbar ∩ ball (x : ℂ) r) := by
    intro z hz
    have h1 := (N6_6Branch.inverse_continuous hp.1).comp
      OnePoint.continuous_coe.continuousOn hcl z hz
    have h2 : ContinuousAt value (T (pt z)) := by
      rw [← hψT z hz]; exact SphereRiemann.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun z => T (pt z)) h2 h1
  have hinj : InjOn ψ (QuantumZipper.Hbar ∩ ball (x : ℂ) r) := by
    intro z hz w hw e
    have h1 : T (pt z) = T (pt w) := by rw [← hψT z hz, ← hψT w hw, e]
    have h2 := congrArg p.chart h1
    rw [(hTs _ (hcl z hz)).2, (hTs _ (hcl w hw)).2] at h2
    exact OnePoint.coe_injective h2
  have hdiff : DifferentiableOn ℂ ψ (QuantumZipper.H ∩ ball (x : ℂ) r) := by
    have hcb := N17_2Chart.conformal (N6_4Fin.pole_dom hp.1) hp.1.2.2.2.2.1
    have hi := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hcb
    refine (hi.1.mono fun z hz => hop z hz).congr fun z hz => ?_
    have hz' : z ∈ localCoord p.chart '' H := hcb.2.surjOn (hop z hz)
    have h1 := Function.invFunOn_mem hz'
    have h2 := Function.invFunOn_eq hz'
    have h3 := N17_2Chart.chart_pt (N6_4Fin.pole_dom hp.1) hp.1.2.2.2.2.1
      (z := Function.invFunOn (localCoord p.chart) H z) h1
    rw [h2] at h3
    show value (T (pt z)) = _
    rw [← h3, hT, N6_6Branch.inverse_at hp.1 (subset_closure ⟨_, h1, rfl⟩)]
    rfl
  have hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (ψ z).im = 0 := by
    intro z hz hz0
    have hm : z ∈ QuantumZipper.Hbar ∩ ball (x : ℂ) r := ⟨hz0.ge, hz⟩
    have h1 := hTs _ (hcl z hm)
    rcases N7_3Fin.closed_cases h1.1 with h2 | h2 | ⟨t, h2⟩
    · have h3 : p.chart (T (pt z)) ∈ onSphere p.dom := by
        rw [← N9_8.image_half hp.1]; exact ⟨_, h2, rfl⟩
      rw [h1.2] at h3
      have h4 : 0 < z.im := N17_2Chart.mem_half.1 (dom_in hp.1 h3).1
      linarith
    · exact absurd h2 (hne z hm).1
    · rw [← hψT z hm] at h2
      rw [OnePoint.coe_injective h2, Complex.ofReal_im]
  have hreal' : {z | z ∈ ball (x : ℂ) r ∧ z.im = 0} ⊆ QuantumZipper.Hbar ∩ ball (x : ℂ) r :=
    fun z hz => ⟨show 0 ≤ z.im from hz.2.ge, hz.1⟩
  obtain ⟨G, hG, hGe, hGk⟩ := N9_2Koebe.koebe_boundary (K := {0}) hr hdiff hcont hreal
    (fun z hz => by
      have h1 := himg z hz
      rw [← hψT z (hsub hz)] at h1
      exact N17_2Chart.mem_half.1 h1)
    (hinj.mono hsub) (hinj.mono hreal') (singleton_nonempty _)
    (fun w hw => by rw [hw]; simp) (fun z hz e => (hne z hz).2 (by rw [← hψT z hz, e]))
  have hxm : (x : ℂ) ∈ QuantumZipper.Hbar ∩ ball (x : ℂ) r :=
    ⟨show (0 : ℝ) ≤ (x : ℂ).im by simp, mem_ball_self hr⟩
  have hval : ψ x = ((p.side.sign : ℝ) : ℂ) := by
    have h1 : T (pt x) = realPt p.side.sign := by
      have h2 := N6_6Branch.inverse_at hp.1 (N9_8.realPt_mem_closure_half p.side.sign)
      rwa [hp.2.2.1] at h2
    have h3 := hψT x hxm
    rw [h1] at h3
    exact OnePoint.coe_injective h3
  have hinf : infDist (ψ x) {(0 : ℂ)} = 1 := by
    rw [infDist_singleton, hval, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      N6_5Fin.abs_sign]
  rw [hinf] at hGk
  have hder : HasDerivAt (fun y : ℝ => (G y).re) (deriv G x).re x := by
    have h1 : HasDerivAt G (deriv G x) (x : ℂ) :=
      (hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    exact h1.real_of_complex
  have heq : (fun y : ℝ => (G y).re) =ᶠ[𝓝 x] p.realInv := by
    have h1 : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ ball (x : ℂ) r :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_self hr))
    filter_upwards [h1] with y hy
    show (G y).re = (value (T (realPt y))).re
    have h2 : (y : ℂ) ∈ QuantumZipper.Hbar ∩ ball (x : ℂ) r :=
      ⟨show (0 : ℝ) ≤ (y : ℂ).im by simp, hy⟩
    rw [hGe h2]
    rfl
  have hdd : (deriv G x).re = d⁻¹ := (heq.hasDerivAt_iff.1 hder).unique hd2
  have h5 : d⁻¹ ≤ ‖deriv G (x : ℂ)‖ := by
    rw [← hdd]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have h6 : QuantumZipper.CA.Koebe.koebeCovConst * r * d⁻¹ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left h5
      (mul_nonneg QuantumZipper.CA.Koebe.koebeCovConst_pos.le hr.le)) hGk
  rw [hsd, le_div_iff₀ hh]
  unfold QuantumZipper.CA.Koebe.koebeCovConst at h6
  rw [hrd] at h6
  rw [div_eq_mul_inv]
  nlinarith

end IGBlueprint.Lib.N9_3Fin
