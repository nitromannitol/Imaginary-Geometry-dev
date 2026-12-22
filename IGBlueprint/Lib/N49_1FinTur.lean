import IGBlueprint.Lib.N49_1FinLaw

/-!
# Node 49.1: the word of the cut and the word of the new branch

`tw w v₀ v₁ v₂ K`: the word with the closing mark `v₁` and two marks of weight zero, the form of each cut of the branch. `turns_tw`: the map
`mk' c` of 36.2 (turn by `c`, keep the closing mark) takes its radial law to the law of a word with one mark. `res_tw`: hence almost every
path of its kernel is, turned by `c = 2π - v₁`, the path which `jointDisk` reads from the turned field at the word `cw α K`, `α = (w+c)/2`,
and the turned field has the law of the field of this word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N36_2Fin.Rad (cw rcw tc cc mk mk' mk'_eq measurable_mk' mkQ measurable_mkQ past_mk mk_V cont_mk live_three live_one legal_cw live_cw ordered_rcw live_rcw Turns kernel_image rot rot_rot rot_apply meas_rot turns_mk Rd ae_rd map_turn dom_turn cis_add cis_mul_neg)

variable {K w v₀ v₁ v₂ c q μ β α : ℝ} {r : Radial}

/-- The word of a cut. -/
def tw (w v₀ v₁ v₂ K : ℝ) : CircleWord := ⟨w, [(v₀, 0, 0), (v₁, K - 6, 0), (v₂, 0, 0)]⟩

theorem atCut_tw (r : Radial) (t : ℝ≥0) : r.atCut (tw w v₀ v₁ v₂ K) t = tw (r.W t) (r.V 0 t) (r.V 1 t) (r.V 2 t) K := rfl

/-- The word with one mark. -/
def ow (w v₁ c K : ℝ) : CircleWord := CircleWord.reciprocal (w + c) (v₁ + (c - 2 * π)) (K - 6)

theorem ow_eq (w v₁ : ℝ) : ow w v₁ (2 * π - v₁) K = rcw 0 ((w + (2 * π - v₁)) / 2) K := by
  unfold ow rcw
  congr 1 <;> ring

theorem sum_tw (f : (tw w v₀ v₁ v₂ K).Idx → ℝ) : ∑ i, f i = f ⟨0, by simp [tw]⟩ + f ⟨1, by simp [tw]⟩ + f ⟨2, by simp [tw]⟩ :=
  Fin.sum_univ_three (M := ℝ) f

theorem sum_ow (f : (ow w v₁ c K).Idx → ℝ) : ∑ i, f i = f ⟨0, by simp [ow, CircleWord.reciprocal]⟩ := Fin.sum_univ_one (M := ℝ) f

theorem tw_gap (h : (tw w v₀ v₁ v₂ K).ordered) : v₁ - w ∈ Icc 0 (2 * π) := by
  have h9 := h.2 ⟨1, by simp [tw]⟩
  have h9 : v₁ + 2 * π * ((0 : ℤ) : ℝ) - w ∈ Icc 0 (2 * π) := h9
  push_cast at h9
  rwa [mul_zero, add_zero] at h9

theorem ordered_ow (h : v₁ - w ∈ Icc 0 (2 * π)) : (ow w v₁ c K).ordered := by
  have e : ∀ i, (ow w v₁ c K).gap i = v₁ - w := fun i => by
    have : i = ⟨0, by simp [ow, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst this
    show v₁ + (c - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - (w + c) = _
    push_cast; ring
  exact ⟨fun i j _ => by rw [e, e], fun i => by rw [e]; exact h⟩

theorem gap_tw (i : (ow w v₁ c K).Idx) : (mk c r).gap (ow w v₁ c K) i = r.gap (tw w v₀ v₁ v₂ K) ⟨1, by simp [tw]⟩ := by
  have : i = ⟨0, by simp [ow, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
  subst this
  funext t
  show r.V 1 t + (c - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - (r.W t + c) = r.V 1 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t
  push_cast; ring

theorem force_tw (t : ℝ≥0) : ∑ i, (ow w v₁ c K).ρ i * cotInt ((mk c r).gap (ow w v₁ c K) i) t =
    ∑ i, (tw w v₀ v₁ v₂ K).ρ i * cotInt (r.gap (tw w v₀ v₁ v₂ K) i) t := by
  rw [sum_ow, sum_tw, gap_tw (v₀ := v₀) (v₂ := v₂)]
  show (K - 6) * _ = 0 * _ + (K - 6) * _ + 0 * _
  ring

theorem solves_tw (hK : 4 < K) {B : Angle} (h : r.solves q μ (tw w v₀ v₁ v₂ K) B) : (mk c r).solves q μ (ow w v₁ c K) B := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  have hc := cont_mk (θ := c) ⟨h1, h2⟩
  refine ⟨⟨hc.1, hc.2, fun i hi => mk_V (by have : 1 ≤ i := hi; omega), fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨h6, h7⟩ := h4 t ht
    refine ⟨congrArg (· + c) h6, fun i => ?_⟩
    show (if i = 0 then _ else _) = if i = 0 then _ else _
    rw [h7 1]; rfl
  · obtain ⟨h6, h7, h8, h10⟩ := h5 t ht
    rw [atCut_tw] at h6 h7
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
    · exact ordered_ow (c := c) (tw_gap h6)
    · exact iff_of_false (live_one hK _ _) fun he => live_three hK _ _ _ _ (h7.2 he)
    · rw [gap_tw (v₀ := v₀) (v₂ := v₂)]; exact (h8 _).1
    · rw [gap_tw (v₀ := v₀) (v₂ := v₂)]
      have hi : i = ⟨0, by simp [ow, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
      subst hi
      have := (h8 ⟨1, by simp [tw]⟩).2
      show r.V 1 t + (c - 2 * π) = v₁ + (c - 2 * π) + _
      rw [show r.V 1 t = v₁ + _ from this]; ring
    · rw [force_tw (v₀ := v₀) (v₂ := v₂)]
      show r.W t + c = w + c + _ + _ - _
      rw [h10]
      show w + _ + _ - _ + c = _
      ring

theorem radial_tw (hq : 0 < q) (hK : 4 < K) (h : (tw w v₀ v₁ v₂ K).ordered) :
    radial q μ (ow w v₁ c K) = (radial q μ (tw w v₀ v₁ v₂ K)).map (mk' c) := by
  obtain ⟨P, hP, F, X, ⟨-, hX, hB, hA, hs⟩, hXc, hL⟩ :=
    N21_1Pair.exists_radialCode_experiment (μ := μ) hq h (live_three hK _ _ _ _)
  refine N21_1Pair.radialLaw_unique hq (N40_2Rep.radial_spec hq (ordered_ow (tw_gap h))) ⟨⟨_, _, P⟩, F, mk' c ∘ X, _, ⟨hP,
    (measurable_mk' c).comp hX, hB, fun t => ?_, ?_⟩, ((measurable_mk' c).comp hX).aemeasurable, ?_⟩
  · have : (fun ω => (mk' c (X ω)).past t) = mkQ c ∘ fun ω => (X ω).past t := by
      funext ω; rw [mk'_eq (hXc ω), past_mk]; rfl
    show Measurable[F t] (fun ω => (mk' c (X ω)).past t)
    rw [this]; exact (measurable_mkQ c).comp (hA t)
  · filter_upwards [hs] with ω hω
    show (mk' c (X ω)).solves _ _ _ _
    rw [mk'_eq (hXc ω)]; exact solves_tw hK hω
  · rw [← hL, Measure.map_map (measurable_mk' c) hX]

theorem inn_tw (t : ℝ≥0) : (mk c r).innovation (ow w v₁ c K) q β t = r.innovation (tw w v₀ v₁ v₂ K) q β t := by
  unfold Radial.innovation
  rw [force_tw (v₀ := v₀) (v₂ := v₂)]
  show (r.W t + c - (w + c) + _) / _ - _ = (r.W t - w + _) / _ - _
  ring

theorem turns_tw (hq : 0 < q) (hK : 4 < K) (h : (tw w v₀ v₁ v₂ K).ordered) : Turns q β c (tw w v₀ v₁ v₂ K) (ow w v₁ c K) (mk' c) :=
  ⟨measurable_mk' c, radial_tw hq hK h, fun r hr t => by rw [mk'_eq hr, inn_tw (v₀ := v₀) (v₂ := v₂)],
    fun r hr t w => by rw [mk'_eq hr, N36_2Fin.Rad.poisson_mk], fun r hr => by rw [mk'_eq hr]; rfl⟩

/-! ### The means -/

/-- The constant of the cuts. -/
def cq (K : ℝ) : ℝ := cc K + (K - 6) * π / Real.sqrt K

theorem harm_tw (C : ℝ) (z : ℂ) : (tw w v₀ v₁ v₂ K).harmonic K C z = C - (w + (K - 6) * v₁ / 2) / Real.sqrt K -
    2 / Real.sqrt K * (1 - z * cis (-w)).arg - (K - 6) / Real.sqrt K * (1 - z * cis (-v₁)).arg := by
  unfold CircleWord.harmonic
  rw [sum_tw, sum_tw]
  show C - (w + (0 * _ + (K - 6) * v₁ + 0 * _) / 2) / _ - 2 / _ * (1 - z * cis (-w)).arg -
    (0 / _ * _ + (K - 6) / _ * (1 - z * cis (-v₁)).arg + 0 / _ * _) = _
  ring

theorem harm_ow (C : ℝ) (z : ℂ) : (ow w v₁ c K).harmonic K C z = C - (w + c + (K - 6) * (v₁ + (c - 2 * π)) / 2) / Real.sqrt K -
    2 / Real.sqrt K * (1 - z * cis (-(w + c))).arg - (K - 6) / Real.sqrt K * (1 - z * cis (-(v₁ + (c - 2 * π)))).arg := by
  unfold CircleWord.harmonic
  rw [sum_ow, sum_ow]
  rfl

theorem cis_two_pi' : cis (2 * π) = 1 := by unfold cis; push_cast; exact Complex.exp_two_pi_mul_I

/-- The constant of the branch does not depend on the target. -/
theorem tc_const (hK : 4 < K) (h : α ∈ Ioo 0 π) : tc K α = cq K := by
  obtain ⟨hy, ha⟩ := N36_2Fin.Rad.cis_half h
  have h1 := N36_2Fin.Rad.harm_eq (θ := 0) hK hy 0
  rw [ha, N36_2Fin.Rad.tc_eq hy, ha] at h1
  have h2 : rcw 0 α K = ow (2 * α) (2 * π) 0 K := by unfold rcw ow; congr 1 <;> ring
  have h3 : cw α K = tw (2 * α) (2 * α) (2 * π) (2 * α + 2 * π) K := rfl
  rw [h2, h3, harm_ow, harm_tw] at h1
  simp only [mul_zero, zero_mul, sub_zero, Complex.arg_one, add_zero] at h1
  unfold cq
  have h4 : (Real.sqrt K) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  field_simp at h1 ⊢
  linarith

theorem harm_turn (hK : 4 < K) (z : ℂ) : (ow w v₁ c K).harmonic K (cc K) z =
    (tw w v₀ v₁ v₂ K).harmonic K (cq K) (cis (-c) * z) + chi K * c := by
  rw [harm_ow, harm_tw]
  have e1 : cis (-c) * z * cis (-w) = z * cis (-(w + c)) := by
    rw [show -(w + c) = -c + -w by ring, cis_add]; ring
  have e2 : cis (-c) * z * cis (-v₁) = z * cis (-(v₁ + (c - 2 * π))) := by
    rw [show -(v₁ + (c - 2 * π)) = -c + -v₁ + 2 * π by ring, cis_add, cis_add, cis_two_pi']; ring
  rw [e1, e2, N36_2Fin.Rad.chi_eq (by linarith)]
  unfold cq
  have h4 : (Real.sqrt K) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  field_simp
  ring

end IGBlueprint.Lib.N49_1Fin
