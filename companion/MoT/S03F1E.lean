import MoT.S03F1D

/-!
# F1, part E: the Möbius maps (F1 (b))
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Logarithm of a quotient identity. -/
theorem log_quot {A B D p q : ℂ} (hB : B ≠ 0) (hD : D ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : A * (p * q) = D * B) :
    -Real.log ‖A‖ = -Real.log ‖B‖ + (Real.log ‖p‖ - Real.log ‖D‖ / 2) +
      (Real.log ‖q‖ - Real.log ‖D‖ / 2) := by
  have h1 := congrArg (fun x : ℂ => Real.log ‖x‖) h
  have hA : A ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact mul_ne_zero hD hB h.symm
  simp only [norm_mul] at h1
  rw [Real.log_mul (norm_ne_zero_iff.2 hA)
    (mul_ne_zero (norm_ne_zero_iff.2 hp) (norm_ne_zero_iff.2 hq)),
    Real.log_mul (norm_ne_zero_iff.2 hp) (norm_ne_zero_iff.2 hq),
    Real.log_mul (norm_ne_zero_iff.2 hD) (norm_ne_zero_iff.2 hB)] at h1
  linarith

theorem cont_log {V : Window} {p : ℂ → ℂ} (hp : Continuous p) (h0 : ∀ z ∈ points V, p z ≠ 0) (c : ℝ) :
    ContinuousOn (fun z => Real.log ‖p z‖ - c) (points V) :=
  (hp.norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (h0 z hz)).sub continuousOn_const

/-- A map with `(f z - f w) p z p w = D (z - w)`, `p` without zeros, is conformal. -/
theorem conf_of_quot {U V : Window} {f p : ℂ → ℂ} {D : ℂ} (hD : D ≠ 0)
    (hd : DifferentiableOn ℂ f (points V))
    (h : ∀ z ∈ points V, ∀ w ∈ points V, (f z - f w) * (p z * p w) = D * (z - w))
    (hm : MapsTo f (points V) (points U)) : Conf f V U := by
  refine ⟨hd, fun z hz w hw e => ?_, hm⟩
  have h1 := h z hz w hw
  rw [show f z = f w from e, sub_self, zero_mul] at h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hD)

theorem mob_quot {a b c d z w : ℂ} (hz : c * z + d ≠ 0) (hw : c * w + d ≠ 0) :
    ((a * z + b) / (c * z + d) - (a * w + b) / (c * w + d)) * ((c * z + d) * (c * w + d)) =
      (a * d - b * c) * (z - w) := by
  rw [div_sub_div _ _ hz hw, div_mul_cancel₀ _ (mul_ne_zero hz hw)]; ring

theorem diff_mob {V : Window} {a b c d : ℂ} (hV : ∀ z ∈ points V, c * z + d ≠ 0) :
    DifferentiableOn ℂ (fun z => (a * z + b) / (c * z + d)) (points V) :=
  DifferentiableOn.div (by fun_prop) (by fun_prop) hV

theorem free_moebius_aux {U V : Window} {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hV : ∀ z ∈ points V, c * z + d ≠ 0)
    (hm : MapsTo (fun z => (a * z + b) / (c * z + d)) (points V) (points U))
    {h : Ω → Fld U} (hh : IsFree U kerC P h) :
    IsFree V kerC P fun ω => comp V (fun z => (a * z + b) / (c * z + d)) (h ω) := by
  refine comp_free (conf_of_quot (p := fun z => c * z + d) hdet (diff_mob hV)
    (fun z hz w hw => mob_quot (hV z hz) (hV w hw)) hm) (ker_kerC V)
    (cont_log (p := fun z => c * z + d) (by fun_prop) hV (Real.log ‖a * d - b * c‖ / 2)) ?_ hh
  intro z hz w hw hzw
  exact log_quot (sub_ne_zero.2 hzw) hdet (hV z hz) (hV w hw) (mob_quot (hV z hz) (hV w hw))

theorem mem_half {z : ℂ} : z ∈ points hWin ↔ 0 < z.im := Iff.rfl

theorem mem_disk {z : ℂ} : z ∈ points dWin ↔ ‖z‖ < 1 := by
  show z ∈ interior IGBlueprint.D ↔ _
  rw [show IGBlueprint.D = Metric.ball (0 : ℂ) 1 from rfl, Metric.isOpen_ball.interior_eq]
  simp

theorem sub_star_ne {z a : ℂ} (hz : 0 < z.im) (ha : 0 < a.im) : z - star a ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem im_ne {a : ℂ} (ha : 0 < a.im) : a - star a ≠ 0 := sub_star_ne ha ha

/-- F1 (b) for the disk. -/
theorem free_disk_half_aux {a c : ℂ} (hc : ‖c‖ = 1) (ha : 0 < a.im)
    {h : Ω → Fld dWin} (hh : IsFree dWin kerD P h) :
    IsFree hWin kerH P fun ω => comp hWin (fun z => c * ((z - a) / (z - star a))) (h ω) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hcc : c * star c = 1 := by
    have := Complex.mul_conj c
    rw [Complex.normSq_eq_norm_sq, hc] at this
    simpa using this
  have hp : ∀ z ∈ points hWin, z - star a ≠ 0 := fun z hz => sub_star_ne hz ha
  have hD : c * (a - star a) ≠ 0 := mul_ne_zero hc0 (im_ne ha)
  have q1 : ∀ z ∈ points hWin, ∀ w ∈ points hWin,
      (c * ((z - a) / (z - star a)) - c * ((w - a) / (w - star a))) *
        ((z - star a) * (w - star a)) = c * (a - star a) * (z - w) := by
    intro z hz w hw
    have := hp z hz; have := hp w hw
    field_simp; ring
  have q2 : ∀ z ∈ points hWin, ∀ w ∈ points hWin,
      (1 - c * ((z - a) / (z - star a)) * star (c * ((w - a) / (w - star a)))) *
        ((z - star a) * star (w - star a)) = (star a - a) * (z - star w) := by
    intro z hz w hw
    have h1 := hp z hz
    have h2 : star w - a ≠ 0 := by
      have := star_ne_zero.2 (hp w hw)
      rwa [star_sub, star_star] at this
    have e : star (c * ((w - a) / (w - star a))) = star c * ((star w - star a) / (star w - a)) := by
      simp [star_sub]
    rw [e, star_sub, star_star]
    have e2 : c * ((z - a) / (z - star a)) * (star c * ((star w - star a) / (star w - a))) =
        (z - a) / (z - star a) * ((star w - star a) / (star w - a)) := by
      calc _ = c * star c * ((z - a) / (z - star a) * ((star w - star a) / (star w - a))) := by ring
        _ = _ := by rw [hcc, one_mul]
    rw [e2]
    field_simp; ring
  have hconf : Conf (fun z => c * ((z - a) / (z - star a))) hWin dWin := by
    refine conf_of_quot (p := fun z => z - star a) hD ?_ q1 fun z hz => ?_
    · exact (differentiableOn_const c).mul (DifferentiableOn.div (by fun_prop) (by fun_prop) hp)
    · rw [mem_disk, norm_mul, hc, one_mul, norm_div, div_lt_one (norm_pos_iff.2 (hp z hz))]
      have hz' : 0 < z.im := hz
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp
      nlinarith [mul_pos hz' ha]
  refine comp_free hconf (ker_kerH hWin)
    (a := fun z => 2 * (Real.log ‖z - star a‖ - Real.log ‖a - star a‖ / 2))
    (continuousOn_const.mul (cont_log (p := fun z => z - star a) (by fun_prop) hp _)) ?_ hh
  intro z hz w hw hzw
  have hz' : 0 < z.im := hz
  have hw' : 0 < w.im := hw
  have l1 := log_quot (sub_ne_zero.2 hzw) hD (hp z hz) (hp w hw) (q1 z hz w hw)
  have l2 := log_quot (sub_star_ne hz' hw') (neg_ne_zero.2 (im_ne ha) |> fun h => by
    rwa [neg_sub] at h) (hp z hz) (star_ne_zero.2 (hp w hw)) (q2 z hz w hw)
  rw [norm_mul, hc, one_mul] at l1
  rw [norm_star, norm_sub_rev (star a) a] at l2
  unfold kerD kerH
  rw [sub_eq_add_neg, l1, l2]; ring

/-- F1 (b), inverse direction. -/
theorem free_half_disk_aux {a : ℂ} (ha : 0 < a.im) {h : Ω → HField} (hh : IsFree hWin kerH P h) :
    IsFree dWin kerD P fun ω => comp dWin (fun z => (a - star a * z) / (1 - z)) (h ω) := by
  have hp : ∀ z ∈ points dWin, 1 - z ≠ 0 := fun z hz h => by
    rw [mem_disk, ← sub_eq_zero.1 h, norm_one] at hz
    exact lt_irrefl _ hz
  have hps : ∀ z ∈ points dWin, 1 - star z ≠ 0 := fun z hz => by
    have := star_ne_zero.2 (hp z hz)
    rwa [star_sub, star_one] at this
  have q1 : ∀ z ∈ points dWin, ∀ w ∈ points dWin,
      ((a - star a * z) / (1 - z) - (a - star a * w) / (1 - w)) * ((1 - z) * (1 - w)) =
        (a - star a) * (z - w) := by
    intro z hz w hw
    have := hp z hz; have := hp w hw
    field_simp; ring
  have q2 : ∀ z ∈ points dWin, ∀ w ∈ points dWin,
      ((a - star a * z) / (1 - z) - star ((a - star a * w) / (1 - w))) * ((1 - z) * star (1 - w)) =
        (a - star a) * (1 - z * star w) := by
    intro z hz w hw
    have h1 := hp z hz; have h2 := hps w hw
    have e : star ((a - star a * w) / (1 - w)) = (star a - a * star w) / (1 - star w) := by
      simp [star_sub]
    rw [e, star_sub, star_one]
    field_simp; ring
  have h1z : ∀ z ∈ points dWin, ∀ w ∈ points dWin, 1 - z * star w ≠ 0 := by
    intro z hz w hw h
    rw [mem_disk] at hz hw
    have h1 : ‖z * star w‖ < 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_right (norm_nonneg _) hw.le).trans_lt hz
    rw [← sub_eq_zero.1 h, norm_one] at h1
    exact lt_irrefl _ h1
  have hconf : Conf (fun z => (a - star a * z) / (1 - z)) dWin hWin := by
    refine conf_of_quot (p := fun z => 1 - z) (im_ne ha)
      (DifferentiableOn.div (by fun_prop) (by fun_prop) hp) q1 fun z hz => ?_
    have h2 := q2 z hz z hz
    have h3 : (1 - z) * star (1 - z) = ((Complex.normSq (1 - z) : ℝ) : ℂ) := Complex.mul_conj _
    have h4 : z * star z = ((Complex.normSq z : ℝ) : ℂ) := Complex.mul_conj _
    rw [h3, h4] at h2
    have h5 := congrArg Complex.im h2
    set g := (a - star a * z) / (1 - z) with hg
    have h6 : 2 * g.im * Complex.normSq (1 - z) = 2 * a.im * (1 - Complex.normSq z) := by
      have e1 : (g - star g) * ((Complex.normSq (1 - z) : ℝ) : ℂ) =
        ((2 * g.im * Complex.normSq (1 - z) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [two_mul]
      have e2 : (a - star a) * (1 - ((Complex.normSq z : ℝ) : ℂ)) =
        ((2 * a.im * (1 - Complex.normSq z) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [two_mul]
      rw [e1, e2] at h5
      simpa using h5
    have h7 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 (hp z hz)
    have h8 : Complex.normSq z < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      rw [mem_disk] at hz
      exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
    show 0 < g.im
    by_contra hneg
    have h9 : 0 < 2 * a.im * (1 - Complex.normSq z) := by
      have : 0 < 1 - Complex.normSq z := by linarith
      positivity
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) h7.le]
  refine comp_free hconf ker_kerD
    (a := fun z => 2 * (Real.log ‖1 - z‖ - Real.log ‖a - star a‖ / 2))
    (continuousOn_const.mul (cont_log (p := fun z => 1 - z) (by fun_prop) hp _)) ?_ hh
  intro z hz w hw hzw
  have l1 := log_quot (sub_ne_zero.2 hzw) (im_ne ha) (hp z hz) (hp w hw) (q1 z hz w hw)
  have l2 := log_quot (h1z z hz w hw) (im_ne ha) (hp z hz) (star_ne_zero.2 (hp w hw)) (q2 z hz w hw)
  rw [norm_star] at l2
  unfold kerD kerH
  rw [sub_eq_add_neg, l1, l2]; ring

/-- F1 (b), automorphisms of the half-plane. -/
theorem free_half_half_aux {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    {h : Ω → HField} (hh : IsFree hWin kerH P h) :
    IsFree hWin kerH P fun ω =>
      comp hWin (fun z => ((a : ℂ) * z + b) / ((c : ℂ) * z + d)) (h ω) := by
  have hD : (a : ℂ) * d - b * c ≠ 0 := by exact_mod_cast hdet.ne'
  have hp : ∀ z ∈ points hWin, (c : ℂ) * z + d ≠ 0 := by
    intro z hz h
    have hz' : 0 < z.im := hz
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp at h1 h2
    rcases h1 with h1 | h1
    · rw [h1] at h2 hdet
      simp at h2
      rw [h2] at hdet
      simp at hdet
    · exact hz'.ne' h1
  have q2 : ∀ z ∈ points hWin, ∀ w ∈ points hWin,
      (((a : ℂ) * z + b) / (c * z + d) - star (((a : ℂ) * w + b) / (c * w + d))) *
        ((c * z + d) * star ((c : ℂ) * w + d)) = ((a : ℂ) * d - b * c) * (z - star w) := by
    intro z hz w hw
    have e1 : star ((c : ℂ) * w + d) = c * star w + d := by simp
    have h2 : (c : ℂ) * star w + d ≠ 0 := by rw [← e1]; exact star_ne_zero.2 (hp w hw)
    have e : star (((a : ℂ) * w + b) / (c * w + d)) = (a * star w + b) / (c * star w + d) := by simp
    rw [e, e1]
    exact mob_quot (hp z hz) h2
  have hconf : Conf (fun z => ((a : ℂ) * z + b) / ((c : ℂ) * z + d)) hWin hWin := by
    refine conf_of_quot (p := fun z => (c : ℂ) * z + d) hD (diff_mob hp)
      (fun z hz w hw => mob_quot (hp z hz) (hp w hw)) fun z hz => ?_
    have h2 := q2 z hz z hz
    have hz' : 0 < z.im := hz
    set g := ((a : ℂ) * z + b) / (c * z + d) with hg
    have h3 : ((c : ℂ) * z + d) * star ((c : ℂ) * z + d) =
      ((Complex.normSq ((c : ℂ) * z + d) : ℝ) : ℂ) := Complex.mul_conj _
    rw [h3] at h2
    have h5 := congrArg Complex.im h2
    have h6 : 2 * g.im * Complex.normSq ((c : ℂ) * z + d) = (a * d - b * c) * (2 * z.im) := by
      have e1 : (g - star g) * ((Complex.normSq ((c : ℂ) * z + d) : ℝ) : ℂ) =
        ((2 * g.im * Complex.normSq ((c : ℂ) * z + d) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [two_mul]
      have e2 : ((a : ℂ) * d - b * c) * (z - star z) =
        (((a * d - b * c) * (2 * z.im) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [two_mul]
      rw [e1, e2] at h5
      simpa using h5
    have h7 : 0 < Complex.normSq ((c : ℂ) * z + d) := Complex.normSq_pos.2 (hp z hz)
    show 0 < g.im
    by_contra hneg
    have h9 : 0 < (a * d - b * c) * (2 * z.im) := by positivity
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) h7.le]
  refine comp_free hconf (ker_kerH hWin)
    (a := fun z => 2 * (Real.log ‖(c : ℂ) * z + d‖ - Real.log ‖(a : ℂ) * d - b * c‖ / 2))
    (continuousOn_const.mul (cont_log (p := fun z => (c : ℂ) * z + d) (by fun_prop) hp _)) ?_ hh
  intro z hz w hw hzw
  have hz' : 0 < z.im := hz
  have hw' : 0 < w.im := hw
  have l1 := log_quot (sub_ne_zero.2 hzw) hD (hp z hz) (hp w hw) (mob_quot (hp z hz) (hp w hw))
  have l2 := log_quot (sub_star_ne hz' hw') hD (hp z hz) (star_ne_zero.2 (hp w hw)) (q2 z hz w hw)
  rw [norm_star] at l2
  unfold kerH
  rw [sub_eq_add_neg, l1, l2]; ring

end MoT.S03F1
