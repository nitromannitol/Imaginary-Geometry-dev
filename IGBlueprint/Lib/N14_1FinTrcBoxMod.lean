import IGBlueprint.Lib.N14_1FinTrcBoxCore
import IGBlueprint.Lib.N14_1FinOvlPar
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N62_6FinGst
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N3_2Star
import IGBlueprint.Lib.N67_1FinImg

/-!
# Boxes on models: from the models to the arms

* `arm_of_model`: a model of the window `4 a` is an arm of the half height `4 a` off the angles up to `2 θ`.
* `Arm.turned`: the reflected and reversed curve is again an arm.
* `safe b φ`: the open set of the points of `half` between the levels `-b` and `b`, above the angle `φ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcBox
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N14_1FinOvl (high_log low_log)

variable {A a θ φ b : ℝ} {Γ γ : Curve}

theorem atLevel_log {h : ℝ} {ζ : ℂ} : logPoint ζ ∈ atLevel h ↔ ζ.re = h := by
  show ¬ high h (logPoint ζ) ∧ ¬ low h (logPoint ζ) ↔ _
  rw [high_log, low_log, not_lt, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem band_log {r : ℝ} {ζ : ℂ} : logPoint ζ ∈ band 0 r ↔ |ζ.re| ≤ r := by
  show ¬ high (0 + r) (logPoint ζ) ∧ ¬ low (0 - r) (logPoint ζ) ↔ _
  rw [high_log, low_log, not_lt, not_lt, abs_le, zero_add, zero_sub]
  exact and_comm

/-- The points of the closed half plane in a band have a logarithm in the closed strip. -/
theorem exists_log {r : ℝ} {p : Sph} (h1 : p ∈ closure half) (h2 : p ∈ band 0 r) :
    ∃ ζ : ℂ, 0 ≤ ζ.im ∧ ζ.im ≤ Real.pi ∧ |ζ.re| ≤ r ∧ p = logPoint ζ := by
  have hp : p ≠ pole := fun h => h2.1 (Or.inl h)
  obtain ⟨z, hz, rfl⟩ := N62_6Fin.closure_half_im h1 hp
  have hz0 : z ≠ 0 := fun h => h2.2 (Or.inl (congrArg pt h))
  have e : pt z = logPoint (Complex.log z) := by unfold logPoint; rw [Complex.exp_log hz0]
  rw [e] at h2
  refine ⟨Complex.log z, ?_, Complex.log_im_le_pi z, band_log.1 h2, e⟩
  rw [Complex.log_im]; exact Complex.arg_nonneg_iff.2 hz

theorem log_wall (y : ℝ) : logPoint ⟨y, Real.pi⟩ = realPt (-Real.exp y) := by
  show pt (Complex.exp ⟨y, Real.pi⟩) = pt _
  congr 1
  apply Complex.ext
  · rw [Complex.exp_re, Real.cos_pi, mul_neg_one, Complex.ofReal_re]
  · rw [Complex.exp_im, Real.sin_pi, mul_zero, Complex.ofReal_im]

/-- **The models are arms.** -/
theorem arm_of_model (h : Model a θ γ) : Arm (4 * a) (2 * θ) γ := by
  have hp : ∀ p ∈ γ.trace, ∃ ζ : ℂ, 0 ≤ ζ.im ∧ ζ.im ≤ Real.pi ∧ |ζ.re| ≤ 4 * a ∧ p = logPoint ζ := fun p hp =>
    exists_log (h.sub hp).1 (h.sub hp).2
  refine ⟨h.simple, hp, ?_, ?_, fun r s hrs => ?_, h.clear⟩
  · obtain ⟨ζ, h0, h1, -, e⟩ := hp _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    exact ⟨ζ, h0, h1, atLevel_log.1 (e ▸ h.start), e⟩
  · obtain ⟨ζ, h0, h1, -, e⟩ := hp _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    exact ⟨ζ, h0, h1, atLevel_log.1 (e ▸ h.finish), e⟩
  · by_contra hn
    push Not at hn
    have hsub : Ioo (-Real.exp s) (-Real.exp r) ⊆ γ.realTrace ∩ Side.left.ray := fun x hx => by
      have hx0 : 0 < -x := by linarith [hx.2, Real.exp_pos r]
      refine ⟨?_, ?_⟩
      · have h1 := hn (Real.log (-x)) ⟨by rw [Real.lt_log_iff_exp_lt hx0]; linarith [hx.2],
          by rw [Real.log_lt_iff_lt_exp hx0]; linarith [hx.1]⟩
        rw [log_wall, Real.exp_log hx0, neg_neg] at h1
        exact h1
      · show 0 < Side.left.sign * x
        simp only [Side.sign]; linarith
    have hne : (Ioo (-Real.exp s) (-Real.exp r)).Nonempty := nonempty_Ioo.2 (neg_lt_neg (Real.exp_lt_exp.2 hrs))
    have := (hne.mono (interior_maximal hsub isOpen_Ioo))
    have hw : interior (γ.realTrace ∩ Side.left.ray) = ∅ := h.wall
    rw [hw] at this
    exact not_nonempty_empty this

/-! ### The top end -/

theorem cont_anti : Continuous antiExchange := N3_2.continuous_mirror.comp N17_2Rev.continuous_exchange

theorem anti_logPoint (ζ : ℂ) : antiExchange (logPoint ζ) = logPoint (-(starRingEnd ℂ) ζ) := by
  unfold logPoint
  rw [N3_2.anti_pt (Complex.exp_ne_zero _), ← Complex.exp_neg, ← Complex.exp_conj, map_neg]

theorem mem_turned {ζ : ℂ} : logPoint ζ ∈ ((Γ.map antiExchange).rev).trace ↔ logPoint (-(starRingEnd ℂ) ζ) ∈ Γ.trace := by
  rw [N14_1.trace_rev_eq, N7_1C.trace_map Γ cont_anti]
  constructor
  · rintro ⟨p, hp, e⟩
    rw [← anti_logPoint, ← e, N3_2.anti_invol]; exact hp
  · intro h
    exact ⟨_, h, by rw [anti_logPoint]; congr 1; simp⟩

/-- **The reflected and reversed curve is an arm.** -/
theorem Arm.turned (h : Arm A φ Γ) : Arm A φ (Γ.map antiExchange).rev := by
  refine ⟨N14_1.simple_rev (N67_1Fin.simple_map h.simple cont_anti N3_2.anti_invol.injective), fun p hp => ?_, ?_, ?_,
    fun r s hrs => ?_, fun ζ h0 h1 hm => ?_⟩
  · rw [N14_1.trace_rev_eq, N7_1C.trace_map Γ cont_anti] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨ζ, h0, h1, h2, rfl⟩ := h.pts q hq
    exact ⟨_, by simpa using h0, by simpa using h1, by simpa using h2, anti_logPoint ζ⟩
  · obtain ⟨ζ, h0, h1, h2, e⟩ := h.finish
    refine ⟨-(starRingEnd ℂ) ζ, by simpa using h0, by simpa using h1, by simpa using h2, ?_⟩
    rw [N31_6.start_rev, N6_3Fin.map_finish_of cont_anti, e, anti_logPoint]
  · obtain ⟨ζ, h0, h1, h2, e⟩ := h.start
    refine ⟨-(starRingEnd ℂ) ζ, by simpa using h0, by simpa using h1, by simp [h2], ?_⟩
    rw [N31_6.finish_rev, N6_3Fin.map_start_of cont_anti, e, anti_logPoint]
  · obtain ⟨y, hy, hn⟩ := h.wall (-s) (-r) (neg_lt_neg hrs)
    refine ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, fun hm => hn ?_⟩
    have := mem_turned.1 hm
    convert this using 2
    apply Complex.ext <;> simp
  · exact h.clear _ (by simpa using h0) (by simpa using h1) (mem_turned.1 hm)

/-! ### The room for a box -/

/-- The points between the levels `-b` and `b` above the angle `φ`. -/
def safe (b φ : ℝ) : Set Sph :=
  pt '' {z : ℂ | 0 < z.im ∧ 0 < (z * Complex.exp (-(φ * Complex.I))).im ∧ Real.exp (-b) < ‖z‖ ∧ ‖z‖ < Real.exp b}

theorem safe_open : IsOpen (safe b φ) := by
  refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const (Complex.continuous_im.comp (by fun_prop))).inter
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)))

theorem safe_half : safe b φ ⊆ half := by
  rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.1, rfl⟩

theorem turn_im (ζ : ℂ) : (Complex.exp ζ * Complex.exp (-(φ * Complex.I))).im = Real.exp ζ.re * Real.sin (ζ.im - φ) := by
  rw [← Complex.exp_add, Complex.exp_im]
  simp [sub_eq_add_neg]

theorem mem_safe (hφ : 0 ≤ φ) {ζ : ℂ} (h0 : φ < ζ.im) (h1 : ζ.im < Real.pi) (h2 : |ζ.re| < b) : logPoint ζ ∈ safe b φ := by
  obtain ⟨h3, h4⟩ := abs_lt.1 h2
  refine ⟨Complex.exp ζ, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) h1)
  · rw [turn_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 h3
  · rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 h4

theorem safe_band : safe b φ ⊆ band 0 b := by
  rintro _ ⟨z, ⟨h0, -, h2, h3⟩, rfl⟩
  have hz : z ≠ 0 := fun h => by simp [h] at h0
  have e : pt z = logPoint (Complex.log z) := by unfold logPoint; rw [Complex.exp_log hz]
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [e, band_log, Complex.log_re, abs_le]
  exact ⟨((Real.lt_log_iff_exp_lt hp).2 h2).le, ((Real.log_lt_iff_lt_exp hp).2 h3).le⟩

theorem safe_off (hφ : φ ≤ Real.pi) {ζ : ℂ} (h0 : 0 ≤ ζ.im) (h1 : ζ.im ≤ φ) : logPoint ζ ∉ safe b φ := by
  rintro ⟨z, ⟨-, h2, -, -⟩, e⟩
  rw [show z = Complex.exp ζ from OnePoint.coe_injective e, turn_im] at h2
  exact absurd h2 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))))

/-- **The box of an arm**, near the level 0 and above the angle `φ'`. -/
theorem Arm.exists_box (h : Arm A φ Γ) (hA : 0 < A) {φ' : ℝ} (h0 : 0 ≤ φ') (h1 : φ' ≤ φ) (h2 : φ' ≤ Real.pi) (hb : 0 < b) :
    ∃ (G : EndBox) (τ r : ℝ), 0 < r ∧ G.valid ∧ G.area ⊆ band 0 b ∧
      (∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ φ' → logPoint ζ ∉ G.area) ∧
      Γ.trace ∩ G.area ⊆ G.F '' {z ∈ EndBox.frame | z.im = 0} ∧
      ∀ x ∈ Icc (-4 : ℝ) 5, τ + r * x ∈ Ioo (0 : ℝ) 1 ∧ G.F x = Γ.run (τ + r * x) := by
  obtain ⟨τ, hτ, ζ, i1, i2, i3, e⟩ := h.inner hA hb
  obtain ⟨G, r, hr, c1, c2, c3, c4, c5⟩ := h.box hA hτ (safe_open (b := b) (φ := φ')) (e ▸ mem_safe h0 (h1.trans_lt i1) i2 i3)
  exact ⟨G, τ, r, hr, ⟨c1, c2, c3.trans safe_half⟩, c3.trans safe_band, fun ζ j0 j1 hm => safe_off h2 j0 j1 (c3 hm), c4, c5⟩

/-- The axis of such a box is the part of the curve between the two ends of the frame. -/
theorem axis_image {G : EndBox} {τ r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ Icc (-4 : ℝ) 5, τ + r * x ∈ Ioo (0 : ℝ) 1 ∧ G.F x = Γ.run (τ + r * x)) :
    Γ.run '' Icc (τ + r * (-4)) (τ + r * 5) = G.F '' {z ∈ EndBox.frame | z.im = 0} := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hx : (t - τ) / r ∈ Icc (-4 : ℝ) 5 := ⟨by rw [le_div_iff₀ hr]; linarith [ht.1], by rw [div_le_iff₀ hr]; linarith [ht.2]⟩
    refine ⟨((t - τ) / r : ℝ), ⟨⟨by simpa using hx, by simp⟩, by simp⟩, ?_⟩
    rw [(h _ hx).2, mul_div_cancel₀ _ hr.ne']; congr 1; ring
  · rintro ⟨z, ⟨hz, h0⟩, rfl⟩
    refine ⟨τ + r * z.re, ⟨?_, ?_⟩, ?_⟩
    · nlinarith [hz.1.1]
    · nlinarith [hz.1.2]
    · rw [← (h _ hz.1).2]; congr 1; exact Complex.ext (by simp) (by simp [h0])

end IGBlueprint.Lib.N14_1FinTrcBox
