import IGBlueprint.Lib.N62_6FinQEGeo
import IGBlueprint.Lib.N62_6FinWgm

/-!
# Node 62.6: the index of a landing, for the western corner

`exists_idxW`: every regular landing is seen by an index. `wall_height`: the height of the wall in the frame at the corner. `exists_adm`: a radius in the frame for every
distance from the landing point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {h : HField}

theorem wall_height (hc : chi k ≠ 0) (b : ℝ) (n : ℤ) : wallH k θ n .left + period k + eaPhi k θ b n * chi k = lam k - b := by
  rw [eaPhi_chi hc]
  show (lam k - period k + n * period k - θ * chi k) + period k + (θ * chi k - lam k - (-lam k + n * period k) - b) = _
  ring

/-- Near the corner the map of the slit is near the landing point. -/
theorem near_corner (hR : Read k θ d z G ρ p x t Z) (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w)
    (hh : h ∈ G) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w : ℂ, 0 ≤ w.im → ‖w‖ < δ → ‖Φ ((ρ h).1, (p .left (ρ h) : ℂ) + w) - x (ρ h)‖ < ε := by
  obtain ⟨e, -, he, S⟩ := rec_slit hR hh
  have h0 : hf (ρ h).1 ((e .left : ℝ) : ℂ) = (x (ρ h) : ℂ) := OnePoint.coe_injective ((S.f_real _).symm.trans ((S.corner _).2 (.inl rfl)))
  have hc := S.cont ((e .left : ℝ) : ℂ) (Complex.ofReal_im _).ge
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 hc ε hε
  refine ⟨δ, hδ, fun w hw hwδ => ?_⟩
  have h2 : 0 ≤ ((p .left (ρ h) : ℂ) + w).im := by rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hw
  have h3 := h1 h2 (by rw [he, dist_eq_norm, add_sub_cancel_left]; exact hwδ)
  rwa [h0, dist_eq_norm, ← hΦ _ _ _ _ _ S _ h2] at h3

theorem exists_adm (hR : Read k θ d z G ρ p x t Z) (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w)
    (hh : h ∈ G) {ε : ℝ} (hε : 0 < ε) (R : ℝ) : ∃ R' : ℚ, R ≤ R' ∧ Adm Φ p x R' ε (ρ h) := by
  obtain ⟨δ, hδ, h1⟩ := near_corner hR hΦ hh hε
  obtain ⟨R', h2⟩ := exists_rat_gt (max R δ⁻¹)
  refine ⟨R', ((le_max_left _ _).trans_lt h2).le, fun a b hb hn => ?_⟩
  set w : ℂ := ((a:ℝ):ℂ) + ((b:ℝ):ℂ) * Complex.I with hw
  have hwi : w.im = b := by simp [hw]
  have hR0 : δ⁻¹ < ‖w‖ := ((le_max_right _ _).trans_lt h2).trans hn
  have h3 := h1 (-w⁻¹) (by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg, hwi]; exact div_nonneg hb (Complex.normSq_nonneg _))
    (by rw [norm_neg, norm_inv]; exact inv_lt_of_inv_lt₀ hδ hR0)
  rw [← sub_eq_add_neg] at h3
  exact h3.le

/-- **The index.** -/
theorem exists_idxW (hR : Read k θ d z G ρ p x t Z) (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w)
    (hh : h ∈ G) (hx : x (ρ h) ∉ (d.changes : Set ℝ)) : ∃ i : Idx, Loc d Φ p x .left i (ρ h) := by
  set y := x (ρ h) with hy
  obtain ⟨η, hη, hdis⟩ : ∃ η > 0, Disjoint (ball y η) (d.changes : Set ℝ) := by
    obtain ⟨η, hη, h1⟩ := Metric.isOpen_iff.1 d.changes.finite_toSet.isClosed.isOpen_compl y hx
    exact ⟨η, hη, disjoint_left.2 fun u hu => h1 hu⟩
  obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn (show y - η/8 < y by linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show η/2 < 3*η/4 by linarith)
  have hmy : |y - m| < η/8 := by rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨δ, hδ, h1⟩ := near_corner hR hΦ hh (show 0 < η/4 by linarith)
  obtain ⟨e, -, he, S⟩ := rec_slit hR hh
  have hw : 0 < (ρ h).2.2 - p .left (ρ h) := by
    have h3 : (⟨k,θ,d,z,h⟩ : Arrival).seam = (ρ h).2.2 := congrArg (fun r : Rec => r.2.2) (hR.record h hh)
    have h4 := S.mid.1
    rw [he, h3] at h4; linarith
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (lt_min hδ hw)
  have hr2 := hr1.trans_le (min_le_left _ _)
  have hr3 := hr1.trans_le (min_le_right _ _)
  refine ⟨((ρ h).2.1, m, s, r), rfl, ?_, ?_, hr0, ?_, ?_⟩
  · refine hdis.mono_left fun u hu => ?_
    have h4 : |u - m| < s := by rw [mem_ball, Real.dist_eq] at hu; exact hu
    rw [mem_ball, Real.dist_eq]
    have h3 := abs_sub_le u m y
    rw [abs_sub_comm (m:ℝ) y] at h3
    linarith
  · show y ∈ ball (m:ℝ) s
    rw [mem_ball, Real.dist_eq]; linarith
  · show (Φ ((ρ h).1, ((p .left (ρ h) + (-1:ℝ) * (r:ℝ) : ℝ) : ℂ))).re ∈ ball (m:ℝ) s
    have h3 := h1 (((-1:ℝ) * (r:ℝ) : ℝ) : ℂ) (Complex.ofReal_im _).ge (by rw [Complex.norm_real, neg_one_mul, norm_neg, Real.norm_of_nonneg hr0.le]; exact hr2)
    rw [← Complex.ofReal_add] at h3
    have h4 := ((Φ ((ρ h).1, ((p .left (ρ h) + (-1:ℝ) * (r:ℝ) : ℝ) : ℂ)) - ((y:ℝ):ℂ))).abs_re_le_norm
    rw [Complex.sub_re, Complex.ofReal_re] at h4
    rw [mem_ball, Real.dist_eq]
    have h5 := abs_sub_le (Φ ((ρ h).1, ((p .left (ρ h) + (-1:ℝ) * (r:ℝ) : ℝ) : ℂ))).re y m
    linarith
  · show (r:ℝ) < (-1:ℝ) * (p .left (ρ h) - (ρ h).2.2)
    linarith

end IGBlueprint.Lib.N62_6Fin
