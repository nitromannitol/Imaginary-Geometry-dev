import IGBlueprint.Geometry
import QuantumZipper.Proofs.Complex.BasicsReflection
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
For the bound on the mean near an old arc.  A univalent function of the half disk with values in
the punctured unit disk and boundary values of modulus one on the segment extends by reflection
in the circle to a univalent function of the whole disk which omits zero.
-/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.PrintedP5

/-- The reflection in the unit circle of a function of the half disk. -/
noncomputable def circleReflect (F : ℂ → ℂ) (Z : ℝ → ℂ) (w : ℂ) : ℂ :=
  if 0 < w.im then F w else if w.im < 0 then (conj (F (conj w)))⁻¹ else Z w.re

theorem cayley_back {ζ a : ℂ} (hζ : ζ ≠ 0) (ha : ζ + a ≠ 0) :
    ζ * (I - I * (ζ - a) / (ζ + a)) / (I + I * (ζ - a) / (ζ + a)) = a := by
  have h1 : I - I * (ζ - a) / (ζ + a) = I * (2 * a) / (ζ + a) := by field_simp; ring
  have h2 : I + I * (ζ - a) / (ζ + a) = I * (2 * ζ) / (ζ + a) := by field_simp; ring
  rw [h1, h2]
  field_simp

theorem cayley_real {ζ a : ℂ} (hζ : ‖ζ‖ = 1) (ha : ‖a‖ = 1) :
    (I * (ζ - a) / (ζ + a)).im = 0 := by
  have h1 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hζ, one_pow]
  have h2 : a.re * a.re + a.im * a.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, ha, one_pow]
  have h3 : (ζ - a).re * (ζ + a).re + (ζ - a).im * (ζ + a).im = 0 := by
    simp only [sub_re, add_re, sub_im, add_im]
    linear_combination h1 - h2
  rw [mul_div_assoc, I_mul_im, div_re, ← add_div, h3, zero_div]

/-- The reflected function is univalent on the whole disk and omits zero. -/
theorem circleReflect_univalent {F : ℂ → ℂ} {Z : ℝ → ℂ} {x0 ρ : ℝ}
    (hd : DifferentiableOn ℂ F (IGBlueprint.H ∩ ball (x0 : ℂ) ρ))
    (hinj : InjOn F (IGBlueprint.H ∩ ball (x0 : ℂ) ρ))
    (hF : ∀ w ∈ IGBlueprint.H ∩ ball (x0 : ℂ) ρ, F w ≠ 0 ∧ ‖F w‖ < 1)
    (hZ : ∀ x : ℝ, (x : ℂ) ∈ ball (x0 : ℂ) ρ →
      ‖Z x‖ = 1 ∧ Tendsto F (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 (Z x)))
    (hZinj : ∀ x y : ℝ, (x : ℂ) ∈ ball (x0 : ℂ) ρ → (y : ℂ) ∈ ball (x0 : ℂ) ρ →
      Z x = Z y → x = y) :
    DifferentiableOn ℂ (circleReflect F Z) (ball (x0 : ℂ) ρ) ∧
      InjOn (circleReflect F Z) (ball (x0 : ℂ) ρ) ∧
      ∀ w ∈ ball (x0 : ℂ) ρ, circleReflect F Z w ≠ 0 := by
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const continuous_im
  have hHm : ∀ v : ℂ, v ∈ IGBlueprint.H ↔ 0 < v.im := fun v => Iff.rfl
  have hconj : ∀ v ∈ ball (x0 : ℂ) ρ, conj v ∈ ball (x0 : ℂ) ρ := by
    intro v hv
    rw [mem_ball, dist_eq_norm, ← conj_ofReal x0, ← map_sub, RCLike.norm_conj,
      ← dist_eq_norm]
    exact hv
  have hre : ∀ v : ℂ, v.im = 0 → ((v.re : ℝ) : ℂ) = v := fun v hv =>
    Complex.ext (by simp) (by simp [hv])
  have hFd : ∀ v ∈ ball (x0 : ℂ) ρ, 0 < v.im → DifferentiableAt ℂ F v := fun v hv h =>
    hd.differentiableAt ((hH.inter isOpen_ball).mem_nhds ⟨h, hv⟩)
  have hup : ∀ v : ℂ, 0 < v.im → circleReflect F Z v = F v := fun v hv => if_pos hv
  have hlow : ∀ v : ℂ, v.im < 0 → circleReflect F Z v = (conj (F (conj v)))⁻¹ := by
    intro v hv
    unfold circleReflect
    rw [if_neg (not_lt.2 hv.le), if_pos hv]
  have hmid : ∀ v : ℂ, v.im = 0 → circleReflect F Z v = Z v.re := by
    intro v hv
    unfold circleReflect
    rw [if_neg (by rw [hv]; exact lt_irrefl _), if_neg (by rw [hv]; exact lt_irrefl _)]
  have hcm : ∀ v ∈ ball (x0 : ℂ) ρ, v.im < 0 → conj v ∈ IGBlueprint.H ∩ ball (x0 : ℂ) ρ := by
    intro v hv h
    exact ⟨by rw [hHm, conj_im]; linarith, hconj v hv⟩
  have hdiff : ∀ w ∈ ball (x0 : ℂ) ρ, DifferentiableAt ℂ (circleReflect F Z) w := by
    intro w hw
    rcases lt_trichotomy w.im 0 with h | h | h
    · have hm := hcm w hw h
      have h1 := (hFd (conj w) hm.2 hm.1).conj_conj
      rw [conj_conj] at h1
      have h2 : DifferentiableAt ℂ (fun v => (conj (F (conj v)))⁻¹) w :=
        h1.fun_inv ((map_ne_zero _).2 (hF _ hm).1)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with v hv
      exact hlow v hv
    · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = w := ⟨w.re, hre w h⟩
      obtain ⟨hζ, hlim⟩ := hZ x hw
      set ζ := Z x with hζdef
      have hζ0 : ζ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hζ; exact zero_ne_one hζ
      obtain ⟨δ1, hδ1, hn⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim (1 / 2) (by norm_num)
      have hx' : dist (x : ℂ) x0 < ρ := hw
      set r := min δ1 (ρ - dist (x : ℂ) x0) with hr
      have hr0 : 0 < r := lt_min hδ1 (by linarith)
      have hsub : ball (x : ℂ) r ⊆ ball (x0 : ℂ) ρ := by
        intro v hv
        have h1 : dist v x < ρ - dist (x : ℂ) x0 := lt_of_lt_of_le hv (min_le_right _ _)
        exact lt_of_le_of_lt (dist_triangle v x x0) (by linarith)
      have hle : ∀ (y : ℝ), (y : ℂ) ∈ ball (x0 : ℂ) ρ → ∀ (c : ℂ) (ε : ℝ) (s : Set ℂ),
          s ∈ 𝓝 (y : ℂ) → (∀ v ∈ IGBlueprint.H ∩ s, dist (F v) c ≤ ε) → dist (Z y) c ≤ ε := by
        intro y hy c ε s hs h
        haveI : NeBot (𝓝[IGBlueprint.H] (y : ℂ)) := by
          refine mem_closure_iff_nhdsWithin_neBot.1 ?_
          change (y : ℂ) ∈ closure {z : ℂ | 0 < z.im}
          rw [Complex.closure_setOf_lt_im]
          simp
        refine le_of_tendsto (((hZ y hy).2).dist tendsto_const_nhds) ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hs] with v h1 h2
          using h v ⟨h1, h2⟩
      set G0 : ℂ → ℂ := fun v => if 0 < v.im then F v else Z v.re with hG0
      have hG0up : ∀ v : ℂ, 0 < v.im → G0 v = F v := fun v hv => if_pos hv
      have hG0mid : ∀ v : ℂ, v.im = 0 → G0 v = Z v.re := fun v hv =>
        if_neg (by rw [hv]; exact lt_irrefl _)
      set S : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ ball (x : ℂ) r with hS
      have hnear : ∀ v ∈ S, dist (G0 v) ζ ≤ 1 / 2 := by
        rintro v ⟨hv0, hvb⟩
        rcases (show 0 ≤ v.im from hv0).lt_or_eq with h1 | h1
        · rw [hG0up v h1]
          exact (hn h1 (lt_of_lt_of_le hvb (min_le_left _ _))).le
        · rw [hG0mid v h1.symm]
          have hvb' : ((v.re : ℝ) : ℂ) ∈ ball (x : ℂ) r := by rw [hre v h1.symm]; exact hvb
          refine hle v.re (hsub hvb') ζ _ (ball (x : ℂ) r) (isOpen_ball.mem_nhds hvb') ?_
          intro u hu
          exact (hn hu.1 (lt_of_lt_of_le hu.2 (min_le_left _ _))).le
      have hden : ∀ v ∈ S, ζ + G0 v ≠ 0 := by
        intro v hv h0
        have h1 := hnear v hv
        rw [dist_eq_norm, show G0 v - ζ = -(2 * ζ) by linear_combination h0, norm_neg,
          norm_mul, hζ] at h1
        norm_num at h1
      have hG0c : ContinuousOn G0 S := by
        intro a ha
        rcases (show 0 ≤ a.im from ha.1).lt_or_eq with h1 | h1
        · have hc := (hFd a (hsub ha.2) h1).continuousAt
          refine (hc.congr ?_).continuousWithinAt
          filter_upwards [hH.mem_nhds h1] with v hv using (hG0up v hv).symm
        · have hab : ((a.re : ℝ) : ℂ) ∈ ball (x0 : ℂ) ρ := by
            rw [hre a h1.symm]; exact hsub ha.2
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨δ2, hδ2, h2⟩ :=
            Metric.tendsto_nhdsWithin_nhds.1 (hZ a.re hab).2 (ε / 2) (half_pos hε)
          rw [hre a h1.symm] at h2
          refine ⟨δ2 / 2, half_pos hδ2, fun {v} hv hva => ?_⟩
          rw [hG0mid a h1.symm]
          rcases (show 0 ≤ v.im from hv.1).lt_or_eq with h3 | h3
          · rw [hG0up v h3]
            exact lt_trans (h2 h3 (by linarith)) (by linarith)
          · rw [hG0mid v h3.symm]
            have hvb' : ((v.re : ℝ) : ℂ) ∈ ball (x0 : ℂ) ρ := by
              rw [hre v h3.symm]; exact hsub hv.2
            refine lt_of_le_of_lt (hle v.re hvb' (Z a.re) (ε / 2) (ball a δ2) ?_ ?_)
              (by linarith)
            · rw [hre v h3.symm]
              exact isOpen_ball.mem_nhds (show dist v a < δ2 by linarith)
            · intro u hu
              exact (h2 hu.1 hu.2).le
      set g : ℂ → ℂ := fun v => I * (ζ - G0 v) / (ζ + G0 v) with hg
      have hgd : DifferentiableOn ℂ g (QuantumZipper.H ∩ ball (x : ℂ) r) := by
        intro v hv
        have hv0 : 0 < v.im := hv.1
        have hF1 := hFd v (hsub hv.2) hv0
        have hne : ζ + F v ≠ 0 := by
          have := hden v ⟨le_of_lt hv0, hv.2⟩
          rwa [hG0up v hv0] at this
        have h1 : DifferentiableAt ℂ (fun u => I * (ζ - F u) / (ζ + F u)) v :=
          ((hF1.const_sub ζ).const_mul I).fun_div (hF1.const_add ζ) hne
        refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
        filter_upwards [hH.mem_nhds hv0] with u hu
        simp only [hg, hG0up u hu]
      have hgc : ContinuousOn g (QuantumZipper.Hbar ∩ ball (x : ℂ) r) :=
        (continuousOn_const.mul (continuousOn_const.sub hG0c)).div
          (continuousOn_const.add hG0c) hden
      have hgr : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (g z).im = 0 := by
        intro z hz h0
        have hz' : ((z.re : ℝ) : ℂ) ∈ ball (x0 : ℂ) ρ := by rw [hre z h0]; exact hsub hz
        simp only [hg, hG0mid z h0]
        exact cayley_real hζ (hZ z.re hz').1
      obtain ⟨K, hK, hKe, hKs⟩ := QuantumZipper.CA.exists_reflection_extension hgd hgc hgr
      have hE : ∀ v ∈ ball (x : ℂ) r, circleReflect F Z v = ζ * (I - K v) / (I + K v) := by
        intro v hv
        rcases lt_or_ge v.im 0 with h1 | h1
        · have hcv : conj v ∈ ball (x : ℂ) r := by
            rw [mem_ball, dist_eq_norm, ← conj_ofReal x, ← map_sub, RCLike.norm_conj,
              ← dist_eq_norm]
            exact hv
          have hc0 : 0 < (conj v).im := by rw [conj_im]; linarith
          have h2 := hKs (conj v) hcv
          rw [conj_conj] at h2
          have h3 : K (conj v) = g (conj v) := hKe ⟨le_of_lt hc0, hcv⟩
          have hm := hF _ (hcm v (hsub hv) h1)
          set b : ℂ := (conj (F (conj v)))⁻¹ with hb
          have hb1 : 1 < ‖b‖ := by
            rw [hb, norm_inv, RCLike.norm_conj]
            exact (one_lt_inv₀ (norm_pos_iff.2 hm.1)).2 hm.2
          have hb0 : b ≠ 0 := by
            intro h; rw [h, norm_zero] at hb1; linarith
          have hzb : ζ + b ≠ 0 := by
            intro h
            have : b = -ζ := by linear_combination h
            rw [this, norm_neg, hζ] at hb1
            exact lt_irrefl _ hb1
          have hcF : conj (F (conj v)) = b⁻¹ := by rw [hb, inv_inv]
          have h4 : K v = I * (ζ - b) / (ζ + b) := by
            rw [h2, h3]
            simp only [hg, hG0up _ hc0]
            rw [map_div₀, map_mul, map_sub, map_add, conj_I, ← Complex.inv_eq_conj hζ, hcF]
            have : ζ⁻¹ + b⁻¹ ≠ 0 := by
              rw [inv_add_inv hζ0 hb0]
              exact div_ne_zero hzb (mul_ne_zero hζ0 hb0)
            have hbz : b + ζ ≠ 0 := by rwa [add_comm]
            field_simp
            ring
          rw [hlow v h1, ← hb, h4, cayley_back hζ0 hzb]
        · have h2 : K v = g v := hKe ⟨h1, hv⟩
          have h3 : circleReflect F Z v = G0 v := by
            rcases h1.lt_or_eq with h4 | h4
            · rw [hup v h4, hG0up v h4]
            · rw [hmid v h4.symm, hG0mid v h4.symm]
          rw [h3, h2]
          exact (cayley_back hζ0 (hden v ⟨h1, hv⟩)).symm
      have hxr : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr0
      have hKx : K (x : ℂ) = 0 := by
        rw [hKe ⟨show (0 : ℝ) ≤ (x : ℂ).im by simp, hxr⟩]
        have : G0 (x : ℂ) = ζ := by
          rw [hG0mid _ (ofReal_im x), ofReal_re]
        simp only [hg, this, sub_self, mul_zero, zero_div]
      have hKd := hK.differentiableAt (isOpen_ball.mem_nhds hxr)
      have h1 : DifferentiableAt ℂ (fun v => ζ * (I - K v) / (I + K v)) (x : ℂ) :=
        ((hKd.const_sub I).const_mul ζ).fun_div (hKd.const_add I)
          (by rw [hKx, add_zero]; exact I_ne_zero)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hxr] with v hv using hE v hv
    · refine (hFd w hw h).congr_of_eventuallyEq ?_
      filter_upwards [hH.mem_nhds h] with v hv using hup v hv
  have hnU : ∀ w ∈ ball (x0 : ℂ) ρ, 0 < w.im → ‖circleReflect F Z w‖ < 1 := by
    intro w hw h
    rw [hup w h]
    exact (hF w ⟨h, hw⟩).2
  have hnM : ∀ w ∈ ball (x0 : ℂ) ρ, w.im = 0 → ‖circleReflect F Z w‖ = 1 := by
    intro w hw h
    rw [hmid w h]
    exact (hZ w.re (by rw [hre w h]; exact hw)).1
  have hnL : ∀ w ∈ ball (x0 : ℂ) ρ, w.im < 0 → 1 < ‖circleReflect F Z w‖ := by
    intro w hw h
    have hm := hF _ (hcm w hw h)
    rw [hlow w h, norm_inv, RCLike.norm_conj]
    exact (one_lt_inv₀ (norm_pos_iff.2 hm.1)).2 hm.2
  refine ⟨fun w hw => (hdiff w hw).differentiableWithinAt, fun a ha b hb hab => ?_,
    fun w hw h0 => ?_⟩
  · have hn : ‖circleReflect F Z a‖ = ‖circleReflect F Z b‖ := by rw [hab]
    rcases lt_trichotomy a.im 0 with h | h | h <;>
      rcases lt_trichotomy b.im 0 with h' | h' | h'
    · rw [hlow a h, hlow b h'] at hab
      have h1 := (starRingEnd ℂ).injective (inv_injective hab)
      exact (starRingEnd ℂ).injective (hinj (hcm a ha h) (hcm b hb h') h1)
    · linarith [hnL a ha h, hnM b hb h']
    · linarith [hnL a ha h, hnU b hb h']
    · linarith [hnM a ha h, hnL b hb h']
    · rw [hmid a h, hmid b h'] at hab
      have h1 := hZinj a.re b.re (by rw [hre a h]; exact ha) (by rw [hre b h']; exact hb) hab
      rw [← hre a h, ← hre b h', h1]
    · linarith [hnM a ha h, hnU b hb h']
    · linarith [hnU a ha h, hnL b hb h']
    · linarith [hnU a ha h, hnM b hb h']
    · rw [hup a h, hup b h'] at hab
      exact hinj ⟨h, ha⟩ ⟨h', hb⟩ hab
  · have h1 : ‖circleReflect F Z w‖ = 0 := by rw [h0, norm_zero]
    rcases lt_trichotomy w.im 0 with h | h | h
    · linarith [hnL w hw h]
    · linarith [hnM w hw h]
    · exact (hF w ⟨h, hw⟩).1 (by rw [← hup w h]; exact h0)

end IGBlueprint.PrintedP5
