import IGBlueprint.Lib.N11_4LrsWay
import IGBlueprint.Lib.N10_8FinSep

/-!
# Node 11.4, the short curve at a label: the slit ring

`dom r R`: the plane ring `r < |z| < R` without the lower half of the imaginary axis.  It holds a little more than the half ring, on both sides of the
real line, so a chord of the closed half plane which touches a wall can be treated as one which does not.  `ring_conn`, `frame_conn`: the ring and its complement
are connected.  `lowq`: the part of the ring below one of the two walls.  `sep`: an arc of the closed half plane across the ring separates the two parts below the walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib

/-- The ring, slit along the lower half of the imaginary axis. -/
def dom (r R : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < R ∧ (0 < z.im ∨ z.re ≠ 0)}

/-- The part of the ring below the wall `s`. -/
def lowq (s : Side) (r R : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < R ∧ z.im < 0 ∧ 0 < s.sign * z.re}

theorem dom_open (r R : ℝ) : IsOpen (dom r R) := by
  refine (isOpen_lt continuous_const continuous_norm).inter ((isOpen_lt continuous_norm continuous_const).inter ?_)
  exact (isOpen_lt continuous_const Complex.continuous_im).union (isOpen_ne_fun Complex.continuous_re continuous_const)

theorem dom_mono {r r' R R' : ℝ} (h : r ≤ r') (h' : R' ≤ R) : dom r' R' ⊆ dom r R := fun _ hz => ⟨h.trans_lt hz.1, hz.2.1.trans_le h', hz.2.2⟩

theorem lowq_dom (s : Side) (r R : ℝ) : lowq s r R ⊆ dom r R := fun z hz => ⟨hz.1, hz.2.1, Or.inr fun h => by
  have := hz.2.2.2; rw [h, mul_zero] at this; exact lt_irrefl _ this⟩

theorem slit_iff {z : ℂ} : z * -Complex.I ∈ slitPlane ↔ (0 < z.im ∨ z.re ≠ 0) := by
  rw [Complex.mem_slitPlane_iff]
  simp [Complex.mul_re, Complex.mul_im]

theorem dom_conn {r R : ℝ} (hr : 0 < r) : IsPreconnected (dom r R) := by
  have e : dom r R = (fun q : ℝ × ℝ => (q.1 : ℂ) * (Complex.exp (q.2 * Complex.I) * Complex.I)) '' (Ioo r R ×ˢ Ioo (-Real.pi) Real.pi) := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := Complex.mem_slitPlane_iff_arg.1 (slit_iff.2 h3)
      refine ⟨(‖z‖, (z * -Complex.I).arg), ⟨⟨h1, h2⟩, ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) h4.1⟩⟩, ?_⟩
      have h5 := Complex.norm_mul_exp_arg_mul_I (z * -Complex.I)
      have h6 : ‖z * -Complex.I‖ = ‖z‖ := by simp
      rw [h6] at h5
      change (‖z‖ : ℂ) * (Complex.exp ((z * -Complex.I).arg * Complex.I) * Complex.I) = z
      rw [← mul_assoc, h5, mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, mul_one]
    · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      have x0 : 0 < x := hr.trans h1
      have n : ‖(x : ℂ) * (Complex.exp (y * Complex.I) * Complex.I)‖ = x := by
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg x0.le]
      refine ⟨n.symm ▸ h1, n.symm ▸ h2, slit_iff.1 ?_⟩
      have e2 : (x : ℂ) * (Complex.exp (y * Complex.I) * Complex.I) * -Complex.I = (x : ℂ) * Complex.exp (y * Complex.I) := by
        linear_combination (-(x : ℂ) * Complex.exp (y * Complex.I)) * Complex.I_mul_I
      change (x : ℂ) * (Complex.exp (y * Complex.I) * Complex.I) * -Complex.I ∈ slitPlane
      have e3 : ((x : ℂ) * Complex.exp (y * Complex.I)).arg = y := by
        rw [Complex.exp_mul_I]; exact Complex.arg_mul_cos_add_sin_mul_I x0 ⟨h3, h4.le⟩
      rw [e2, Complex.mem_slitPlane_iff_arg, e3]
      exact ⟨h4.ne, mul_ne_zero (Complex.ofReal_ne_zero.2 x0.ne') (Complex.exp_ne_zero _)⟩
  rw [e]
  refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- The point `ρ (sign s cos φ - i sin φ)`. -/
def turned (s : Side) (ρ φ : ℝ) : ℂ := ⟨s.sign * (ρ * Real.cos φ), -(ρ * Real.sin φ)⟩

theorem turned_cont (s : Side) : Continuous fun q : ℝ × ℝ => turned s q.1 q.2 := by
  have : (fun q : ℝ × ℝ => turned s q.1 q.2) =
      fun q => ((s.sign * (q.1 * Real.cos q.2) : ℝ) : ℂ) + ((-(q.1 * Real.sin q.2) : ℝ) : ℂ) * Complex.I := by
    funext q
    apply Complex.ext <;>
      simp only [turned, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im] <;> ring
  rw [this]
  fun_prop

theorem sgn_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem turned_norm (s : Side) {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) : ‖turned s ρ φ‖ = ρ := by
  have h : ‖turned s ρ φ‖ ^ 2 = ρ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [turned]
    have h1 := Real.sin_sq_add_cos_sq φ
    have h2 := sgn_sq s
    linear_combination (ρ * Real.cos φ) ^ 2 * h2 + ρ ^ 2 * h1
  exact (sq_eq_sq₀ (norm_nonneg _) hρ).1 h

theorem turned_lowq (s : Side) {r R ρ φ : ℝ} (hr : 0 < r) (h1 : ρ ∈ Ioo r R) (h2 : φ ∈ Ioo 0 (Real.pi / 2)) : turned s ρ φ ∈ lowq s r R := by
  have ρ0 := hr.trans h1.1
  refine ⟨by rw [turned_norm s ρ0.le]; exact h1.1, by rw [turned_norm s ρ0.le]; exact h1.2, ?_, ?_⟩
  · have := mul_pos ρ0 (Real.sin_pos_of_pos_of_lt_pi h2.1 (by linarith [h2.2, Real.pi_pos]))
    change -(ρ * Real.sin φ) < 0
    linarith
  · change 0 < s.sign * (s.sign * (ρ * Real.cos φ))
    rw [← mul_assoc, sgn_sq, one_mul]
    exact mul_pos ρ0 (Real.cos_pos_of_mem_Ioo ⟨by linarith [h2.1, Real.pi_pos], h2.2⟩)

/-- Every point below the wall comes from an angle. -/
theorem lowq_turned (s : Side) {r R : ℝ} {z : ℂ} (hz : z ∈ lowq s r R) : ∃ φ ∈ Ioo 0 (Real.pi / 2), z = turned s ‖z‖ φ := by
  obtain ⟨-, -, h3, h4⟩ := hz
  set w : ℂ := ⟨s.sign * z.re, -z.im⟩ with hw
  have wn : ‖w‖ = ‖z‖ := by
    have : ‖w‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [hw]
      linear_combination z.re ^ 2 * sgn_sq s
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have w1 : 0 < w.re := h4
  have w2 : 0 < w.im := by change 0 < -z.im; linarith
  have c := Complex.norm_mul_cos_arg w
  have d := Complex.norm_mul_sin_arg w
  rw [wn] at c d
  refine ⟨w.arg, ⟨?_, ?_⟩, ?_⟩
  · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 w2.le) fun h => ?_
    exact w2.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  · have := (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl w1))
    exact (abs_lt.1 this).2
  · apply Complex.ext
    · change z.re = s.sign * (‖z‖ * Real.cos w.arg)
      rw [c]; change z.re = s.sign * (s.sign * z.re)
      rw [← mul_assoc, sgn_sq, one_mul]
    · change z.im = -(‖z‖ * Real.sin w.arg)
      rw [d]; change z.im = - -z.im
      rw [neg_neg]

theorem lowq_conn (s : Side) {r R : ℝ} (hr : 0 < r) : IsPreconnected (lowq s r R) := by
  have e : lowq s r R = (fun q : ℝ × ℝ => turned s q.1 q.2) '' (Ioo r R ×ˢ Ioo 0 (Real.pi / 2)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨φ, h1, h2⟩ := lowq_turned s hz
      exact ⟨(‖z‖, φ), ⟨⟨hz.1, hz.2.1⟩, h1⟩, h2.symm⟩
    · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, rfl⟩
      exact turned_lowq s hr h1 h2
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (turned_cont s).continuousOn

/-- A point of the wall belongs to the closure of the part below. -/
theorem wall_closure (s : Side) {r R x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo r R) : ((s.sign * x : ℝ) : ℂ) ∈ closure (lowq s r R) := by
  have h1 : Tendsto (fun φ : ℝ => turned s x φ) (𝓝[>] 0) (𝓝 ((s.sign * x : ℝ) : ℂ)) := by
    have h2 : Continuous fun φ : ℝ => turned s x φ := (turned_cont s).comp (by fun_prop : Continuous fun φ : ℝ => (x, φ))
    have h3 := h2.tendsto 0
    have h4 : turned s x 0 = ((s.sign * x : ℝ) : ℂ) := by apply Complex.ext <;> simp [turned]
    rw [h4] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  have : ∀ᶠ φ : ℝ in 𝓝[>] 0, φ ∈ Ioo 0 (Real.pi / 2) := Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
  exact this.mono fun φ hφ => turned_lowq s hr hx hφ

/-- The complement of the slit ring on the sphere. -/
def frame (r R : ℝ) : Set Sph := (pt '' dom r R)ᶜ

theorem frame_closed (r R : ℝ) : IsClosed (frame r R) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ (dom_open r R)).isClosed_compl

theorem mem_frame {r R : ℝ} {z : ℂ} : pt z ∈ frame r R ↔ z ∉ dom r R := by
  constructor
  · exact fun h hz => h ⟨z, hz, rfl⟩
  · rintro h ⟨w, hw, e⟩
    exact h (OnePoint.coe_injective e ▸ hw)

theorem pole_frame (r R : ℝ) : pole ∈ frame r R := by
  rintro ⟨z, -, h⟩
  exact OnePoint.coe_ne_infty z h

/-- A ray with the pole. -/
def beam (u : ℂ) (a : ℝ) : Set Sph := insert pole ((fun x : ℝ => pt (x * u)) '' Ici a)

theorem mem_beam {u : ℂ} {a x : ℝ} (h : a ≤ x) {z : ℂ} (e : (x : ℂ) * u = z) : pt z ∈ beam u a := Or.inr ⟨x, h, congrArg pt e⟩

theorem beam_conn {u : ℂ} (hu : u ≠ 0) (a : ℝ) : IsPreconnected (beam u a) := by
  have h1 : IsPreconnected ((fun x : ℝ => pt (x * u)) '' Ici a) :=
    isPreconnected_Ici.image _ (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) * u)).continuousOn
  refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  have h2 : Tendsto (fun x : ℝ => pt (x * u)) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    have : (fun x : ℝ => ‖(x : ℂ) * u‖) = fun x => |x| * ‖u‖ := by funext x; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [this]
    exact tendsto_abs_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hu)
  exact mem_closure_of_tendsto h2 ((eventually_ge_atTop a).mono fun x hx => ⟨x, hx, rfl⟩)

theorem frame_conn {r R : ℝ} (hR : 0 < R) : IsPreconnected (frame r R) := by
  refine isPreconnected_of_forall pole fun q hq => ?_
  have slit : beam (-Complex.I) 0 ⊆ frame r R := by
    refine insert_subset (pole_frame r R) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine mem_frame.2 fun h => ?_
    rcases h.2.2 with h1 | h1
    · have hx' : (0 : ℝ) ≤ x := hx
      simp at h1; linarith
    · exact h1 (by simp)
  have sc := beam_conn (neg_ne_zero.2 Complex.I_ne_zero) 0
  induction q using OnePoint.rec with
  | infty => exact ⟨_, slit, mem_insert _ _, mem_insert _ _, sc⟩
  | coe z =>
    have hz : z ∉ dom r R := mem_frame.1 hq
    by_cases h1 : ‖z‖ ≤ r
    · set S : Set Sph := (fun x : ℝ => pt (x * z)) '' Icc 0 1 with hS
      have seg : IsPreconnected S :=
        isPreconnected_Icc.image _ (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) * z)).continuousOn
      have s1 : pt z ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
      have s0 : pt 0 ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      refine ⟨S ∪ beam (-Complex.I) 0, union_subset ?_ slit, Or.inr (mem_insert _ _), Or.inl s1, seg.union (pt 0) s0 (mem_beam le_rfl (by simp)) sc⟩
      rintro _ ⟨x, hx, rfl⟩
      refine mem_frame.2 fun h => not_le.2 h.1 ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans h1
    · by_cases h2 : R ≤ ‖z‖
      · have z0 : z ≠ 0 := norm_pos_iff.1 (hR.trans_le h2)
        refine ⟨beam z 1, insert_subset (pole_frame r R) ?_, mem_insert _ _, mem_beam le_rfl (by simp), beam_conn z0 1⟩
        rintro _ ⟨x, hx, rfl⟩
        have hx' : (1 : ℝ) ≤ x := hx
        refine mem_frame.2 fun h => not_lt.2 ?_ h.2.1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact h2.trans (le_mul_of_one_le_left (norm_nonneg _) hx')
      · have h3 : ¬ (0 < z.im ∨ z.re ≠ 0) := fun h => hz ⟨not_le.1 h1, not_le.1 h2, h⟩
        push Not at h3
        exact ⟨_, slit, mem_insert _ _, mem_beam (x := -z.im) (by linarith [h3.1]) (by apply Complex.ext <;> simp [h3.2]), sc⟩

end IGBlueprint.Lib.N11_4Lrw
