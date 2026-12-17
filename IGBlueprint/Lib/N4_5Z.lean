import IGBlueprint.Lib.N4_5X
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Node 4.5, the frozen value: univalence data from boundary limits

A univalent map `Ψ` of `ℍ ∩ B(0, R)` into `ℍ` (`R > 1`) with real limits `B x` at the real points
of `B(0, R)` has `B 0 < B 1`, and the normalized map `(Ψ − B 0)/(B 1 − B 0)`, extended by its
limits, satisfies the univalence hypotheses `N4_5X.Univ` of the frozen value (`univ_of_limits`).
The order comes from Schwarz reflection: the reflected map is univalent, real on the real line and
maps `ℍ` into `ℍ`, so its derivative is positive on the real line.

This reduces the boundary part of the flow data to the existence of the boundary limits.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex

namespace IGBlueprint.Lib.N4_5Z

local notation "QH" => QuantumZipper.H
local notation "QHb" => QuantumZipper.Hbar

open IGBlueprint.Lib.N4_5X

theorem real_mem_ball {x : ℝ} {R : ℝ} (hx : |x| < R) : (x : ℂ) ∈ ball (0 : ℂ) R := by
  rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx

theorem nhdsWithin_A {x : ℝ} {R : ℝ} (hx : |x| < R) :
    𝓝[QH ∩ ball 0 R] (x : ℂ) = 𝓝[QH] (x : ℂ) :=
  nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (real_mem_ball hx)))

theorem mem_closure_A {x : ℝ} {R : ℝ} (hx : |x| < R) : (x : ℂ) ∈ closure (QH ∩ ball 0 R) := by
  rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_A hx]
  exact nhdsWithin_QH_neBot x

theorem eq_ofReal_re {z : ℂ} (hz : z.im = 0) : z = ((z.re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simp [hz])

/-- **Univalence data from boundary limits.** -/
theorem univ_of_limits {Ψ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hd : DifferentiableOn ℂ Ψ (QH ∩ ball 0 R)) (hinj : InjOn Ψ (QH ∩ ball 0 R))
    (hmap : MapsTo Ψ (QH ∩ ball 0 R) QH) {B : ℝ → ℝ}
    (hB : ∀ x : ℝ, |x| < R → Tendsto Ψ (𝓝[QH] (x : ℂ)) (𝓝 (B x : ℂ))) :
    B 0 < B 1 ∧ ∃ ψ : ℂ → ℂ,
      (∀ z ∈ QH, ψ z = (((B 1 - B 0)⁻¹ : ℝ) : ℂ) * Ψ z + ((-(B 0) / (B 1 - B 0) : ℝ) : ℂ)) ∧
      Univ ψ R := by
  set A := QH ∩ ball (0 : ℂ) R
  set E := QHb ∩ ball (0 : ℂ) R
  set Ψe := extendFrom A Ψ
  have hreal_of : ∀ z ∈ ball (0 : ℂ) R, z.im = 0 → |z.re| < R := fun z hz h0 => by
    have := hz; rw [eq_ofReal_re h0] at this
    rwa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at this
  have e1 : ∀ z ∈ A, Ψe z = Ψ z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hd z hz).continuousWithinAt
  have e2 : ∀ x : ℝ, |x| < R → Ψe x = B x := fun x hx =>
    extendFrom_eq (mem_closure_A hx) (by rw [nhdsWithin_A hx]; exact hB x hx)
  have hEA : E ⊆ closure A := fun z hz => by
    rcases (show (0 : ℝ) ≤ z.im from hz.1).lt_or_eq with h | h
    · exact subset_closure ⟨h, hz.2⟩
    · rw [eq_ofReal_re h.symm]; exact mem_closure_A (hreal_of z hz.2 h.symm)
  have e3 : ContinuousOn Ψe E := by
    refine continuousOn_extendFrom hEA fun z hz => ?_
    rcases (show (0 : ℝ) ≤ z.im from hz.1).lt_or_eq with h | h
    · exact ⟨Ψ z, (hd z ⟨h, hz.2⟩).continuousWithinAt⟩
    · have hx := hreal_of z hz.2 h.symm
      refine ⟨B z.re, ?_⟩
      rw [eq_ofReal_re h.symm, nhdsWithin_A hx]; exact hB _ hx
  have e4 : ∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (Ψe z).im = 0 := fun z hz h0 => by
    rw [eq_ofReal_re h0, e2 _ (hreal_of z hz h0)]; simp
  have hdA : DifferentiableOn ℂ Ψe A := hd.congr e1
  have hinjA : InjOn Ψe A := fun u hu v hv h => hinj hu hv (by rwa [e1 u hu, e1 v hv] at h)
  have hmapA : MapsTo Ψe A QH := fun z hz => by rw [e1 z hz]; exact hmap hz
  obtain ⟨G, hGd, hGi, hGE⟩ := IGBlueprint.Lib.N4_5U.exists_univalent_reflection hdA hinjA hmapA e3 e4
  -- the derivative of `G` on the real points of the disc
  have hGat : ∀ t : ℝ, |t| < R → HasDerivAt G (deriv G t) t := fun t ht =>
    ((hGd _ (real_mem_ball ht)).differentiableAt (isOpen_ball.mem_nhds (real_mem_ball ht))).hasDerivAt
  have hGreal : ∀ t : ℝ, |t| < R → G t = B t := fun t ht => by
    rw [hGE ⟨show (0 : ℝ) ≤ ((t : ℝ) : ℂ).im by simp, real_mem_ball ht⟩, e2 t ht]
  have hpos : ∀ t : ℝ, |t| < R → 0 < (deriv G t).re := fun t ht => by
    have htB := real_mem_ball ht
    have hgim : (deriv G t).im = 0 := by
      refine IGBlueprint.Lib.N4_5.im_deriv_eq_zero (hGat t ht) ?_
      have hc' : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝 t) (𝓝 (t : ℂ)) :=
        Complex.continuous_ofReal.tendsto t
      filter_upwards [hc'.eventually (isOpen_ball.mem_nhds htB)] with y hy
      have hy' : |y| < R := by
        have := hy; rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at this
        exact this
      rw [hGreal y hy']
      simp
    have hgre : 0 ≤ (deriv G t).re := by
      refine IGBlueprint.Lib.N4_5.re_deriv_nonneg (hGat t ht) (by rw [hGreal t ht]; simp) ?_
      have hc' : Tendsto (fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
        have : Continuous fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [hc'.eventually (isOpen_ball.mem_nhds htB), eventually_mem_nhdsWithin]
        with y hy hy0
      have hy0' : (0 : ℝ) < y := hy0
      have hyH : (t : ℂ) + (y : ℂ) * Complex.I ∈ A :=
        ⟨by show (0 : ℝ) < ((t : ℂ) + (y : ℂ) * Complex.I).im; simpa using hy0', hy⟩
      rw [hGE ⟨show (0 : ℝ) ≤ ((t : ℂ) + (y : ℂ) * Complex.I).im from le_of_lt hyH.1, hy⟩]
      exact hmapA hyH
    have hg0 : deriv G t ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hGd hGi htB
    exact lt_of_le_of_ne hgre fun h => hg0 (Complex.ext h.symm hgim)
  -- the order of `B 0` and `B 1`
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, |t| < R := fun t ht => by
    rw [abs_of_nonneg ht.1]; linarith [ht.2]
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => (G t).re)
    (fun t => (deriv G t).re) zero_lt_one
    (fun t ht => (hGat t (hI t ht)).real_of_complex.continuousAt.continuousWithinAt)
    (fun t ht => (hGat t (hI t (Ioo_subset_Icc_self ht))).real_of_complex)
  have h01 : B 0 < B 1 := by
    have h := hpos c (hI c (Ioo_subset_Icc_self hc))
    rw [hcs, hGreal 1 (hI 1 ⟨zero_le_one, le_rfl⟩), hGreal 0 (hI 0 ⟨le_rfl, zero_le_one⟩)] at h
    simp only [Complex.ofReal_re, sub_zero, div_one] at h
    linarith
  refine ⟨h01, ?_⟩
  -- the normalized map
  have hlam : 0 < (B 1 - B 0)⁻¹ := inv_pos.2 (by linarith)
  set lam : ℝ := (B 1 - B 0)⁻¹
  set μ : ℝ := -(B 0) / (B 1 - B 0)
  classical
  set ψ : ℂ → ℂ := fun z => if z ∈ QH then (lam : ℂ) * Ψ z + μ else (lam : ℂ) * Ψe z + μ
  have hψA : ∀ z ∈ A, ψ z = (lam : ℂ) * Ψ z + μ := fun z hz => by simp [ψ, hz.1]
  have hψE : ∀ z ∈ E, ψ z = (lam : ℂ) * Ψe z + μ := fun z hz => by
    by_cases h : z ∈ QH
    · simp only [ψ, h, ↓reduceIte, e1 z ⟨h, hz.2⟩]
    · simp only [ψ, h, ↓reduceIte]
  have hval : ∀ x : ℝ, |x| < R → ψ x = ((lam * B x + μ : ℝ) : ℂ) := fun x hx => by
    rw [hψE x ⟨by simp [QuantumZipper.Hbar], real_mem_ball hx⟩, e2 x hx]; push_cast; ring
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam.ne'
  refine ⟨ψ, fun z hz => by simp [ψ, hz], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hd.const_mul (lam : ℂ)).add_const (μ : ℂ)).congr hψA
  · intro u hu v hv h
    rw [hψA u hu, hψA v hv] at h
    exact hinj hu hv (mul_left_cancel₀ hlam0 (add_right_cancel h))
  · intro z hz
    rw [hψA z hz]
    show 0 < ((lam : ℂ) * Ψ z + μ).im
    simpa using mul_pos hlam (hmap hz)
  · exact ContinuousOn.congr (f := fun z => (lam : ℂ) * Ψe z + μ)
      ((continuousOn_const.mul e3).add continuousOn_const) hψE
  · intro z hz h0
    rw [eq_ofReal_re h0, hval _ (hreal_of z hz h0)]; simp
  · have := hval 0 (by rw [abs_zero]; linarith)
    rw [Complex.ofReal_zero] at this
    rw [this]
    simp only [lam, μ]
    norm_num
    field_simp
    ring
  · have := hval 1 (by rw [abs_one]; exact hR)
    rw [Complex.ofReal_one] at this
    rw [this]
    have hne : B 1 - B 0 ≠ 0 := by linarith
    simp only [lam, μ]
    rw [Complex.ofReal_eq_one]
    field_simp
    ring

end IGBlueprint.Lib.N4_5Z
