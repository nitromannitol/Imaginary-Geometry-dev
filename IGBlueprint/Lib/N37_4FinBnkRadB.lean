import IGBlueprint.Lib.N37_4FinBnkRadA
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Node 37.4, parts of `BankPath`: the radius of the chart in a ball of the domain

`f : D → U` conformal with inverse `g` and `f 0 = 0`, and the ball of radius `ε` around `0` is in `U`. `RadCht.reflect`: by the maximum principle
`|g (r² / conj z)| ≤ |g z|` for `z` in the domain with `r < |z|`. So `|g|` grows along the radii of the ball (`RadCht.grow`), and
`RadCht.radius`: the image of the radius to `v` stays in the ball of radius `|f v| < ε` (the ball is convex for the hyperbolic metric of `U`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib

/-- A chart of a domain which contains the ball of radius `ε`. -/
structure RadCht (f g : ℂ → ℂ) (U : Set ℂ) (ε : ℝ) : Prop where
  opn : IsOpen U
  fd : DifferentiableOn ℂ f D
  gd : DifferentiableOn ℂ g U
  fU : MapsTo f D U
  gD : MapsTo g U D
  gf : ∀ z ∈ D, g (f z) = z
  fg : ∀ z ∈ U, f (g z) = z
  zero : f 0 = 0
  sub : ball 0 ε ⊆ U

namespace RadCht
variable {f g : ℂ → ℂ} {U : Set ℂ} {ε : ℝ} (h : RadCht f g U ε)
include h

theorem fat {v : ℂ} (hv : v ∈ D) : DifferentiableAt ℂ f v := (h.fd v hv).differentiableAt (isOpen_ball.mem_nhds hv)

theorem gat {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℂ g z := (h.gd z hz).differentiableAt (h.opn.mem_nhds hz)

theorem reflect {r : ℝ} (hr : 0 < r) (hrε : r < ε) {w : ℂ} (hrw : r < ‖f w‖) : ‖g ((r : ℂ) ^ 2 / conj (f w))‖ ≤ ‖w‖ := by
  have hsub : closedBall (0 : ℂ) r ⊆ U := (closedBall_subset_ball hrε).trans h.sub
  have hin : ∀ {x : ℂ}, r ≤ ‖x‖ → (r : ℂ) ^ 2 / conj x ∈ closedBall (0 : ℂ) r := fun {x} hx => by
    rw [mem_closedBall_zero_iff, norm_div, norm_pow, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg hr.le,
      div_le_iff₀ (hr.trans_le hx)]
    nlinarith
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn ⟨0, mem_closedBall_self hr.le⟩
    ((h.gd.continuousOn.mono hsub).norm)
  set m := ‖g z₀‖ with hm
  have hm1 : m < 1 := rad_mem_D.1 (h.gD (hsub hz₀))
  have hle : ∀ {x : ℂ}, r ≤ ‖x‖ → ‖g ((r : ℂ) ^ 2 / conj x)‖ ≤ m := fun hx => hmax (hin hx)
  rcases le_or_gt m ‖w‖ with hmw | hmw
  · exact (hle hrw.le).trans hmw
  have hm0 : 0 < m := (norm_nonneg _).trans_lt hmw
  have hbD : closedBall (0 : ℂ) m ⊆ D := closedBall_subset_ball hm1
  let P : Set ℂ := ball 0 m ∩ {w | r < ‖f w‖}
  let C : Set ℂ := closedBall 0 m ∩ {w | r ≤ ‖f w‖}
  have hC : IsClosed C := by
    have := ((h.fd.continuousOn.mono hbD).norm).preimage_isClosed_of_isClosed isClosed_closedBall (isClosed_Ici (a := r))
    exact this
  have hPC : closure P ⊆ C := closure_minimal (fun x hx => ⟨ball_subset_closedBall hx.1, (show r < ‖f x‖ from hx.2).le⟩) hC
  let p : ℂ → ℂ := fun w => conj (g (conj ((r : ℂ) ^ 2 / f w))) / w
  have hpn : ∀ w, ‖p w‖ = ‖g ((r : ℂ) ^ 2 / conj (f w))‖ / ‖w‖ := fun w => by
    simp only [p, norm_div, Complex.norm_conj, map_div₀, map_pow, Complex.conj_ofReal]
  have hne : ∀ x ∈ C, x ≠ 0 ∧ f x ≠ 0 := fun x hx => by
    have h1 : f x ≠ 0 := norm_pos_iff.1 (hr.trans_le hx.2)
    exact ⟨fun h0 => h1 (by rw [h0, h.zero]), h1⟩
  have hpd : DifferentiableOn ℂ p (closure P) := fun x hx => by
    have hxC := hPC hx
    obtain ⟨h1, h2⟩ := hne x hxC
    have h3 : DifferentiableAt ℂ (fun w => (r : ℂ) ^ 2 / f w) x := (differentiableAt_const _).div (h.fat (hbD hxC.1)) h2
    have h4 : conj ((r : ℂ) ^ 2 / f x) ∈ U := by
      have := hsub (hin hxC.2)
      simpa only [map_div₀, map_pow, Complex.conj_ofReal] using this
    have h5 : DifferentiableAt ℂ (conj ∘ g ∘ conj) ((r : ℂ) ^ 2 / f x) := by
      have := (h.gat h4).conj_conj
      rwa [Complex.conj_conj] at this
    exact ((h5.comp x h3).div differentiableAt_id h1).differentiableWithinAt
  have hkey := Complex.norm_le_of_forall_mem_frontier_norm_le (f := p) (U := P) (C := 1) (isBounded_ball.subset inter_subset_left)
    hpd.diffContOnCl (fun x hx => ?_) (subset_closure (show w ∈ P from ⟨mem_ball_zero_iff.2 hmw, hrw⟩))
  · rw [hpn] at hkey
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => (hr.trans hrw).ne' (by rw [h0, h.zero, norm_zero])
    rwa [div_le_one hw0] at hkey
  · have hPo : IsOpen P := by
      have h1 := (h.fd.continuousOn.mono (ball_subset_closedBall.trans hbD)).norm.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := r))
      exact h1
    rw [hPo.frontier_eq] at hx
    have hxC := hPC hx.1
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (hne x hxC).1
    rw [hpn, div_le_one hx0]
    by_cases h1 : ‖x‖ < m
    · have h2 : ‖f x‖ = r := le_antisymm (not_lt.1 fun h2 => hx.2 ⟨mem_ball_zero_iff.2 h1, h2⟩) hxC.2
      have h3 : (r : ℂ) ^ 2 / conj (f x) = f x := by
        rw [div_eq_iff ((map_ne_zero _).2 (hne x hxC).2), Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]
        push_cast; rfl
      rw [h3, h.gf x (hbD hxC.1)]
    · exact (hle hxC.2).trans (not_lt.1 h1)

/-- The modulus of the inverse chart grows along the radii of the ball. -/
theorem grow {z : ℂ} (hz : ‖z‖ < ε) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : ‖g (a * z)‖ ≤ ‖g z‖ := by
  have hz' : z ∈ U := h.sub (mem_ball_zero_iff.2 hz)
  have hg0 : g 0 = 0 := by
    have := h.gf 0 (mem_ball_self one_pos)
    rwa [h.zero] at this
  rcases ha.1.eq_or_lt with h0 | h0
  · rw [← h0, Complex.ofReal_zero, zero_mul, hg0, norm_zero]; exact norm_nonneg _
  rcases ha.2.eq_or_lt with h1 | h1
  · rw [h1, Complex.ofReal_one, one_mul]
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [mul_zero]
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hs : √a < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  have hs0 : 0 < √a := Real.sqrt_pos.2 h0
  have hrz : √a * ‖z‖ < ‖z‖ := by nlinarith
  have key := h.reflect (r := √a * ‖z‖) (by positivity) (hrz.trans hz) (w := g z) (by rw [h.fg z hz']; exact hrz)
  rw [h.fg z hz'] at key
  have e : ((√a * ‖z‖ : ℝ) : ℂ) ^ 2 / conj z = a * z := by
    rw [div_eq_iff ((map_ne_zero _).2 hz0), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, mul_pow,
      Real.sq_sqrt h0.le]
    push_cast; rfl
  rwa [e] at key

/-- The logarithmic derivative of the inverse chart. -/
theorem grow_deriv {z : ℂ} (hz : ‖z‖ < ε) : 0 ≤ (conj (g z) * (deriv g z * z)).re := by
  have hz' : z ∈ U := h.sub (mem_ball_zero_iff.2 hz)
  have h1 : HasDerivAt (fun t : ℝ => g (t * z)) (deriv g z * z) 1 := by
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z 1 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const z
    have h3 : HasDerivAt g (deriv g z) (((1 : ℝ) : ℂ) * z) := by
      rw [Complex.ofReal_one, one_mul]; exact (h.gat hz').hasDerivAt
    exact h3.comp (1 : ℝ) h2
  have h2 := h1.norm_sq
  have h3 := (h2.hasDerivWithinAt (s := Icc (0 : ℝ) 1)).nonneg_of_monotoneOn (by
      rw [accPt_principal_iff_nhdsWithin]
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_ |>.mono (nhdsWithin_mono _ (s := Ico (0 : ℝ) 1) fun x hx => ⟨⟨hx.1, hx.2.le⟩, hx.2.ne⟩)
      rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
    (fun s hs t ht hst => by
      rcases ht.1.eq_or_lt with h0 | h0
      · have : s = t := le_antisymm hst (h0 ▸ hs.1)
        rw [this]
      have h4 : ‖(t : ℂ) * z‖ < ε := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        nlinarith [norm_nonneg z, ht.2]
      have h5 := h.grow h4 (a := s / t) ⟨div_nonneg hs.1 ht.1, (div_le_one h0).2 hst⟩
      rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ h0.ne'] at h5
      exact pow_le_pow_left₀ (norm_nonneg _) h5 2)
  rw [Complex.ofReal_one, one_mul, Complex.inner, mul_comm (deriv g z * z)] at h3
  linarith

/-- The logarithmic derivative of the chart. -/
theorem run_deriv {v : ℂ} (hv : v ∈ D) (hε : ‖f v‖ < ε) : 0 ≤ (conj (f v) * (deriv f v * v)).re := by
  have h1 := h.grow_deriv hε
  rw [h.gf v hv] at h1
  have h2 : deriv g (f v) * deriv f v = 1 := by
    have h3 : HasDerivAt (g ∘ f) (deriv g (f v) * deriv f v) v := (h.gat (h.fU hv)).hasDerivAt.comp v (h.fat hv).hasDerivAt
    have h4 : HasDerivAt (g ∘ f) 1 v := (hasDerivAt_id v).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hv) fun x hx => h.gf x hx)
    exact h3.unique h4
  have e : conj (f v) * (deriv f v * v) = conj (conj v * (deriv g (f v) * f v)) * (‖deriv f v‖ ^ 2 : ℝ) := by
    have h5 : conj (deriv g (f v)) * conj (deriv f v) = 1 := by rw [← map_mul, h2, map_one]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_mul, Complex.conj_conj]
    linear_combination (- v * conj (f v) * deriv f v) * h5
  rw [e, Complex.re_mul_ofReal, Complex.conj_re]
  positivity

/-- **The image of a radius stays in the ball of its end.** -/
theorem radius {v : ℂ} (hv : v ∈ D) (hε : ‖f v‖ < ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖f (s * v)‖ ≤ ‖f v‖ := by
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * v ∈ D := fun t ht => by
    rw [rad_mem_D, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have := rad_mem_D.1 hv
    nlinarith [norm_nonneg v, ht.2]
  let G : ℝ → ℝ := fun t => ‖f (t * v)‖ ^ 2
  have hG : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (2 * (conj (f (t * v)) * (deriv f (t * v) * v)).re) t := fun t ht => by
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * v) v t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v
    have h3 := ((h.fat (hin t ht)).hasDerivAt.comp t h2).norm_sq
    rw [Complex.inner, mul_comm (deriv f (t * v) * v)] at h3
    exact h3
  have hGc : ContinuousOn G (Icc 0 1) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hGn : ∀ t ∈ Ioc (0 : ℝ) 1, G t < ε ^ 2 → 0 ≤ 2 * (conj (f (t * v)) * (deriv f (t * v) * v)).re := fun t ht hlt => by
    have h4 : ‖f (t * v)‖ < ε := lt_of_pow_lt_pow_left₀ 2 ((norm_nonneg _).trans hε.le) hlt
    have h5 := h.run_deriv (hin t ⟨ht.1.le, ht.2⟩) h4
    rw [show conj (f (t * v)) * (deriv f (t * v) * (t * v)) = (conj (f (t * v)) * (deriv f (t * v) * v)) * (t : ℝ) by ring,
      Complex.re_mul_ofReal] at h5
    exact mul_nonneg zero_le_two (nonneg_of_mul_nonneg_left h5 ht.1)
  have hG1 : G 1 = ‖f v‖ ^ 2 := by simp [G]
  have hmain : G s ≤ G 1 := by
    by_contra! hlt
    have hε2 : G 1 < ε ^ 2 := by rw [hG1]; exact pow_lt_pow_left₀ hε (norm_nonneg _) two_ne_zero
    obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min hlt hε2)
    let T : Set ℝ := Icc s 1 ∩ G ⁻¹' Ici c
    have hsub : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hs.1
    have hT : IsCompact T := isCompact_Icc.of_isClosed_subset ((hGc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨b, hb, hbm⟩ := hT.exists_isGreatest ⟨s, ⟨le_rfl, hs.2⟩, (hc2.trans_le (min_le_left _ _)).le⟩
    have hb0 : 0 ≤ b := hs.1.trans hb.1.1
    have hmono : MonotoneOn G (Icc b 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hGc.mono (Icc_subset_Icc_left hb0)) (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Icc] at ht
        exact (hG t ⟨hb0.trans ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        rw [(hG t ⟨hb0.trans ht.1.le, ht.2.le⟩).deriv]
        refine hGn t ⟨hb0.trans_lt ht.1, ht.2.le⟩ ?_
        have h6 : G t < c := by
          by_contra! h7
          exact absurd (hbm ⟨⟨hb.1.1.trans ht.1.le, ht.2.le⟩, h7⟩) (not_le.2 ht.1)
        exact h6.trans (hc2.trans_le (min_le_right _ _))
    have h8 : c ≤ G b := hb.2
    exact absurd ((h8.trans (hmono ⟨le_rfl, hb.1.2⟩ ⟨hb.1.2, le_rfl⟩ hb.1.2)).trans_lt hc1) (lt_irrefl _)
  rw [hG1] at hmain
  exact le_of_sq_le_sq hmain (norm_nonneg _)

end RadCht

end IGBlueprint.Lib.N37_4Fin
