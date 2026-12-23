import IGBlueprint.Lib.N64_4FinDefs
import IGBlueprint.Lib.N10_8FinSep

/-!
# Node 64.4: the order of the contacts of a simple curve of the half-plane

`Arm.order`: a simple curve in the closed half-plane from `0` to the pole visits each of the two rays in the order of the distance to `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib

theorem real_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := N43_3Fin.realPt_injective h

theorem realPt_ne_pole (x : ℝ) : realPt x ≠ pole := OnePoint.coe_ne_infty _

theorem mem_run {Z : Curve} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Z.run t ∈ Z.trace := ⟨t, ht, rfl⟩

namespace Arm

variable {Z : Curve} (h : Arm Z)
include h

theorem run_zero : Z.run 0 = pt 0 := h.start
theorem run_one : Z.run 1 = pole := h.finish

theorem ne_pole {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : Z.run t ≠ pole := fun e =>
  ht.2.ne (h.simple ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h.run_one.symm))

theorem ne_zero {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : Z.run t ≠ pt 0 := fun e =>
  ht.1.ne' (h.simple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h.run_zero.symm))

theorem lt_one {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (e : Z.run t = realPt x) : t < 1 :=
  lt_of_le_of_ne ht.2 fun h1 => by rw [h1, h.run_one] at e; exact realPt_ne_pole x e.symm

theorem pos {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (e : Z.run t = realPt x) (hx : x ≠ 0) : 0 < t :=
  lt_of_le_of_ne ht.1 fun h1 => by
    rw [← h1, h.run_zero] at e
    exact hx (real_inj (e.symm.trans (by unfold realPt; rw [Complex.ofReal_zero])))

theorem im_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ (value (Z.run t)).im := by
  have h1 := h.sub (mem_run ht)
  revert h1
  generalize Z.run t = q
  intro h1
  induction q using OnePoint.rec with
  | infty => exact le_rfl
  | coe z => exact N10_8Fin.mem_closed.1 h1

/-- **The contacts are visited in the order of the distance to the start.** -/
theorem order {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p t : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hpt : p < t) {x y : ℝ}
    (hx : Z.run p = realPt x) (hy : Z.run t = realPt y) (hx0 : 0 < σ * x) (hy0 : 0 < σ * y) : σ * x < σ * y := by
  by_contra hn
  have hne : x ≠ y := fun e => hpt.ne (h.simple hp ht (by rw [hx, hy, e]))
  have hlt : σ * y < σ * x := lt_of_le_of_ne (not_lt.1 hn) fun e => hne <| by
    rcases hσ with rfl | rfl <;> linarith
  have ht1 := h.lt_one ht hy
  have hcr := N1_2.continuousOn_run Z
  -- the part up to `p`, moved so that `y` is at `0`
  have hv : ∀ {a b : ℝ}, 0 ≤ a → b < 1 → ContinuousOn (fun s => value (Z.run s) - y) (Icc a b) := fun {a b} ha hb =>
    ((N10_8Fin.Wc.value_cont (K := Z.run '' Icc a b) (by
      rintro ⟨s, hs, e⟩; exact h.ne_pole ⟨ha.trans hs.1, hs.2.trans_lt hb⟩ e)).comp
      (hcr.mono (Icc_subset_Icc ha hb.le)) fun s hs => ⟨s, hs, rfl⟩).sub continuousOn_const
  set J : Set ℂ := (fun s => value (Z.run s) - y) '' Icc 0 p
  have hp1 : p < 1 := hpt.trans ht1
  have hJ : IsCompact J := isCompact_Icc.image_of_continuousOn (hv le_rfl hp1)
  have hJc : IsPreconnected J := isPreconnected_Icc.image _ (hv le_rfl hp1)
  have him : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ (value (Z.run s) - y).im := fun s hs => by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h.im_nonneg hs
  obtain ⟨R, hR⟩ := hJ.isBounded.exists_norm_le
  -- a late time where the curve is far away
  obtain ⟨u, hu, hu1, hRu⟩ : ∃ u, t ≤ u ∧ u < 1 ∧ R < ‖value (Z.run u) - y‖ := by
    set K₀ : Set Sph := pt '' closedBall (y : ℂ) R
    have hK₀ : IsClosed K₀ := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have h1 : Z.run 1 ∈ K₀ᶜ := by rw [h.run_one]; rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e
    have h2 : ∀ᶠ s in 𝓝[Icc 0 1] (1:ℝ), Z.run s ∈ K₀ᶜ := (hcr 1 ⟨zero_le_one, le_rfl⟩) (hK₀.isOpen_compl.mem_nhds h1)
    have h3 : ∀ᶠ s in 𝓝[<] (1:ℝ), Z.run s ∈ K₀ᶜ ∧ s ∈ Ico t 1 := by
      refine Filter.Eventually.and ?_ (Ico_mem_nhdsLT ht1)
      have h4 : 𝓝[<] (1:ℝ) ≤ 𝓝[Icc 0 1] (1:ℝ) := by
        rw [← nhdsWithin_Ico_eq_nhdsLT (zero_lt_one' ℝ)]
        exact nhdsWithin_mono _ Ico_subset_Icc_self
      exact h4 h2
    obtain ⟨s, h4, h5⟩ := h3.exists
    refine ⟨s, h5.1, h5.2, ?_⟩
    by_contra hc
    refine h4 ⟨value (Z.run s), ?_, N17_2Chart.pt_value (h.ne_pole ⟨ht.1.trans h5.1, h5.2⟩)⟩
    rw [mem_closedBall, Complex.dist_eq]; exact not_lt.1 hc
  set K : Set ℂ := (fun s => value (Z.run s) - y) '' Icc t u
  have hK : IsPreconnected K := isPreconnected_Icc.image _ (hv ht.1 hu1)
  have e0 : value (Z.run 0) - y = ((-y : ℝ) : ℂ) := by rw [h.run_zero]; show (0:ℂ) - y = _; push_cast; ring
  have ex : value (Z.run p) - y = ((x - y : ℝ) : ℂ) := by rw [hx]; show (x:ℂ) - y = _; push_cast; ring
  have ey : value (Z.run t) - y = 0 := by rw [hy]; show (y:ℂ) - y = _; ring
  have m0 : ((-y : ℝ) : ℂ) ∈ J := ⟨0, ⟨le_rfl, hp.1⟩, e0⟩
  have mx : ((x - y : ℝ) : ℂ) ∈ J := ⟨p, ⟨hp.1, le_rfl⟩, ex⟩
  have key : (K ∩ J).Nonempty := by
    have a1 : ∀ z ∈ J, 0 ≤ z.im := by rintro _ ⟨s, hs, rfl⟩; exact him s ⟨hs.1, hs.2.trans hp.2⟩
    have a2 : ∀ z ∈ K, 0 ≤ z.im := by rintro _ ⟨s, hs, rfl⟩; exact him s ⟨ht.1.trans hs.1, hs.2.trans hu1.le⟩
    have a3 : (0:ℂ) ∈ K := ⟨t, ⟨le_rfl, hu⟩, ey⟩
    have a4 : value (Z.run u) - y ∈ K := ⟨u, ⟨hu, le_rfl⟩, rfl⟩
    have a5 : ∀ z ∈ J, ‖z‖ < ‖value (Z.run u) - y‖ := fun z hz => (hR z hz).trans_lt hRu
    rcases hσ with rfl | rfl
    · exact N10_8Fin.cross_far hJ hJc a1 (xL := -y) (xR := x - y) (by linarith) (by linarith) m0 mx hK a2 a3 a4 a5
    · exact N10_8Fin.cross_far hJ hJc a1 (xL := x - y) (xR := -y) (by linarith) (by linarith) mx m0 hK a2 a3 a4 a5
  obtain ⟨_, ⟨s, hs, rfl⟩, ⟨s', hs', e⟩⟩ := key
  have e1 : value (Z.run s') = value (Z.run s) := by simpa using e
  have b1 := N17_2Chart.pt_value (h.ne_pole ⟨hs'.1, hs'.2.trans_lt hp1⟩)
  have b2 := N17_2Chart.pt_value (h.ne_pole ⟨ht.1.trans hs.1, hs.2.trans_lt hu1⟩)
  have := h.simple ⟨hs'.1, hs'.2.trans hp.2⟩ ⟨ht.1.trans hs.1, hs.2.trans hu1.le⟩ (by rw [← b1, ← b2, e1])
  linarith [hs.1, hs'.2]

end Arm

end IGBlueprint.Lib.N64_4Fin
