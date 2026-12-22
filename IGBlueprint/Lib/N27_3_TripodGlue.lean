import IGBlueprint.Lib.N27_3_Tripod

/-!
Gluing the three face maps and an angular map outside the half disc into one homeomorphism of the
plane that moves one tripod onto another (planar step of node 27.3).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)
open scoped Classical ComplexConjugate

namespace IGBlueprint.Lib.N27_3Tripod

open IGBlueprint.Lib.N30_1Arc IGBlueprint.Lib.N5_4
open IGBlueprint

/-! ### The angular map -/

/-- The piecewise affine increasing map of `[0, π]` that sends `a` to `b`. -/
def angMap (a b θ : ℝ) : ℝ :=
  if θ ≤ a then θ * (b / a) else Real.pi - (Real.pi - θ) * ((Real.pi - b) / (Real.pi - a))

section Angle

variable {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) Real.pi) (hb : b ∈ Ioo (0 : ℝ) Real.pi)

include ha hb in
theorem continuous_angMap : Continuous (angMap a b) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx => ?_
  have h1 : Real.pi - a ≠ 0 := by linarith [ha.2]
  have h2 : a ≠ 0 := ha.1.ne'
  rw [show x = a from hx]
  field_simp
  ring

include ha in
theorem angMap_zero : angMap a b 0 = 0 := by rw [angMap, if_pos ha.1.le, zero_mul]

include ha in
theorem angMap_pi : angMap a b Real.pi = Real.pi := by
  rw [angMap, if_neg (not_le.2 ha.2), sub_self, zero_mul, sub_zero]

include ha hb in
theorem angMap_gt {θ : ℝ} (h : a < θ) : b < angMap a b θ := by
  rw [angMap, if_neg (not_le.2 h)]
  have h1 : (0 : ℝ) < Real.pi - a := by linarith [ha.2]
  have h2 : (0 : ℝ) < Real.pi - b := by linarith [hb.2]
  have h3 : (Real.pi - θ) * ((Real.pi - b) / (Real.pi - a)) < Real.pi - b := by
    rw [← mul_div_assoc, div_lt_iff₀ h1, mul_comm (Real.pi - b)]
    exact mul_lt_mul_of_pos_right (by linarith) h2
  linarith

include ha hb in
theorem angMap_mem {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) Real.pi) : angMap a b θ ∈ Icc (0 : ℝ) Real.pi := by
  have h1 : (0 : ℝ) < Real.pi - a := by linarith [ha.2]
  have h2 : (0 : ℝ) < Real.pi - b := by linarith [hb.2]
  rcases le_or_gt θ a with h3 | h3
  · rw [angMap, if_pos h3, ← mul_div_assoc]
    refine ⟨div_nonneg (mul_nonneg h.1 hb.1.le) ha.1.le, ?_⟩
    have h4 : θ * b / a ≤ b := by
      rw [div_le_iff₀ ha.1, mul_comm b]
      exact mul_le_mul_of_nonneg_right h3 hb.1.le
    exact h4.trans hb.2.le
  · refine ⟨(hb.1.trans (angMap_gt ha hb h3)).le, ?_⟩
    rw [angMap, if_neg (not_le.2 h3)]
    have : 0 ≤ (Real.pi - θ) * ((Real.pi - b) / (Real.pi - a)) :=
      mul_nonneg (by linarith [h.2]) (div_nonneg h2.le h1.le)
    linarith

include ha hb in
theorem angMap_angMap (θ : ℝ) : angMap b a (angMap a b θ) = θ := by
  have h1 : Real.pi - a ≠ 0 := by linarith [ha.2]
  have h2 : Real.pi - b ≠ 0 := by linarith [hb.2]
  have h3 : a ≠ 0 := ha.1.ne'
  have h4 : b ≠ 0 := hb.1.ne'
  rcases le_or_gt θ a with h | h
  · have h5 : angMap a b θ = θ * (b / a) := by rw [angMap, if_pos h]
    have h6 : θ * (b / a) ≤ b := by
      rw [← mul_div_assoc, div_le_iff₀ ha.1, mul_comm b]
      exact mul_le_mul_of_nonneg_right h hb.1.le
    rw [h5, angMap, if_pos h6]
    field_simp
  · have h5 := angMap_gt ha hb h
    rw [angMap, if_neg (not_le.2 h5), angMap, if_neg (not_le.2 h)]
    field_simp
    ring

include ha in
/-- The angular map is affine between an end of `[0, π]` and `a`. -/
theorem angMap_affine {θ₀ τ : ℝ} (h0 : θ₀ = 0 ∨ θ₀ = Real.pi) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    angMap a b ((1 - τ) * θ₀ + τ * a) = (1 - τ) * θ₀ + τ * b := by
  have h3 : a ≠ 0 := ha.1.ne'
  have h1 : Real.pi - a ≠ 0 := by linarith [ha.2]
  rcases h0 with h | h <;> subst h
  · have h2 : τ * a ≤ a := mul_le_of_le_one_left ha.1.le hτ.2
    rw [mul_zero, zero_add, zero_add, angMap, if_pos h2]
    field_simp
  · rcases eq_or_lt_of_le hτ.2 with h | h
    · subst h
      rw [sub_self, zero_mul, zero_add, zero_add, one_mul, one_mul, angMap, if_pos le_rfl]
      field_simp
    · have h2 : a < (1 - τ) * Real.pi + τ * a := by
        have := mul_pos (sub_pos.2 h) (sub_pos.2 ha.2)
        linarith
      rw [angMap, if_neg (not_le.2 h2)]
      field_simp
      ring

/-- The map outside the half disc. -/
def outerMap (a b : ℝ) (z : ℂ) : ℂ :=
  (‖z‖ : ℂ) * Complex.exp ((angMap a b z.arg : ℂ) * Complex.I)

theorem norm_outerMap (z : ℂ) : ‖outerMap a b z‖ = ‖z‖ := norm_exp_point (norm_nonneg z) _

theorem arg_mem_of_im_nonneg {z : ℂ} (h : 0 ≤ z.im) : z.arg ∈ Icc (0 : ℝ) Real.pi :=
  ⟨Complex.arg_nonneg_iff.2 h, Complex.arg_le_pi z⟩

include ha hb in
theorem im_outerMap {z : ℂ} (h : 0 ≤ z.im) : 0 ≤ (outerMap a b z).im := by
  have h1 := angMap_mem ha hb (arg_mem_of_im_nonneg h)
  rw [outerMap, im_exp_point]
  exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi h1.1 h1.2)

include ha hb in
theorem outerMap_outerMap {z : ℂ} (h : 0 ≤ z.im) : outerMap b a (outerMap a b z) = z := by
  have h1 := angMap_mem ha hb (arg_mem_of_im_nonneg h)
  by_cases hz : z = 0
  · simp [outerMap, hz]
  have h2 : (outerMap a b z).arg = angMap a b z.arg := arg_exp_point (norm_pos_iff.2 hz) h1
  show (‖outerMap a b z‖ : ℂ) * Complex.exp ((angMap b a (outerMap a b z).arg : ℂ) * Complex.I) = z
  rw [norm_outerMap, h2, angMap_angMap ha hb]
  exact Complex.norm_mul_exp_arg_mul_I z

include ha in
theorem outerMap_real (x : ℝ) : outerMap a b (x : ℂ) = x := by
  have h1 : angMap a b (x : ℂ).arg = (x : ℂ).arg := by
    rcases le_or_gt 0 x with h | h
    · rw [Complex.arg_ofReal_of_nonneg h, angMap_zero ha]
    · rw [Complex.arg_ofReal_of_neg h, angMap_pi ha]
  rw [outerMap, h1]
  exact Complex.norm_mul_exp_arg_mul_I _

include ha in
theorem outerMap_point {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    outerMap a b ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (R : ℂ) * Complex.exp ((angMap a b θ : ℂ) * Complex.I) := by
  rw [outerMap, norm_exp_point hR.le, arg_exp_point hR hθ]

include ha hb in
theorem continuousOn_outerMap {R : ℝ} (hR : 0 < R) :
    ContinuousOn (outerMap a b) {z : ℂ | 0 ≤ z.im ∧ R ≤ ‖z‖} := by
  have harg : ContinuousOn Complex.arg {z : ℂ | 0 ≤ z.im ∧ R ≤ ‖z‖} := by
    intro z hz
    by_cases h : z.re < 0 ∧ z.im = 0
    · exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h.1 h.2).mono fun w hw => hw.1
    · refine (Complex.continuousAt_arg ?_).continuousWithinAt
      rw [Complex.mem_slitPlane_iff]
      by_contra h'
      rw [not_or, not_lt, not_not] at h'
      have h1 : z.re = 0 := le_antisymm h'.1 (not_lt.1 fun h2 => h ⟨h2, h'.2⟩)
      have h2 : z = 0 := Complex.ext h1 h'.2
      have h3 := hz.2
      rw [h2, norm_zero] at h3
      linarith
  unfold outerMap
  refine (Complex.continuous_ofReal.comp continuous_norm).continuousOn.mul
    (Complex.continuous_exp.comp_continuousOn (ContinuousOn.mul ?_ continuousOn_const))
  exact Complex.continuous_ofReal.comp_continuousOn
    ((continuous_angMap ha hb).comp_continuousOn harg)

end Angle

/-! ### Face maps -/

namespace Tripod

variable {s R : ℝ} (T T' : Tripod s R) (hs : s = 1 ∨ s = -1) (hR : 1 < R)

include hs hR in
theorem exists_face (i : Fin 3) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ t ∈ Icc (0 : ℝ) 1, F (u₀ t) = T.U i t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, F (v₀ t) = T.V i t) ∧ F '' (H ∩ D) = T.face i :=
  exists_param_straighten (T.isArc_U hs hR i) (T.isArc_V hs hR i) (T.inter_UV hs hR i)

/-- A parametrization of the `i`-th face. -/
def faceParam (i : Fin 3) : ℂ ≃ₜ ℂ := (T.exists_face hs hR i).choose

/-- The map from the `i`-th face of `T` to that of `T'`. -/
def faceMap (i : Fin 3) : ℂ ≃ₜ ℂ := (T.faceParam hs hR i).symm.trans (T'.faceParam hs hR i)

theorem faceMap_apply (i : Fin 3) (z : ℂ) :
    T.faceMap T' hs hR i z = T'.faceParam hs hR i ((T.faceParam hs hR i).symm z) := rfl

theorem faceMap_faceMap (i : Fin 3) (z : ℂ) :
    T'.faceMap T hs hR i (T.faceMap T' hs hR i z) = z := by
  simp [faceMap_apply]

theorem faceMap_U (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.faceMap T' hs hR i (T.U i t) = T'.U i t := by
  rw [faceMap_apply, ← (T.exists_face hs hR i).choose_spec.1 t ht]
  change T'.faceParam hs hR i ((T.faceParam hs hR i).symm (T.faceParam hs hR i (u₀ t))) = _
  rw [Homeomorph.symm_apply_apply]
  exact (T'.exists_face hs hR i).choose_spec.1 t ht

theorem faceMap_V (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.faceMap T' hs hR i (T.V i t) = T'.V i t := by
  rw [faceMap_apply, ← (T.exists_face hs hR i).choose_spec.2.1 t ht]
  change T'.faceParam hs hR i ((T.faceParam hs hR i).symm (T.faceParam hs hR i (v₀ t))) = _
  rw [Homeomorph.symm_apply_apply]
  exact (T'.exists_face hs hR i).choose_spec.2.1 t ht

theorem faceMap_image (i : Fin 3) : T.faceMap T' hs hR i '' T.face i = T'.face i := by
  have h1 : T.faceParam hs hR i '' (H ∩ D) = T.face i := (T.exists_face hs hR i).choose_spec.2.2
  have h2 : T'.faceParam hs hR i '' (H ∩ D) = T'.face i := (T'.exists_face hs hR i).choose_spec.2.2
  rw [← h1, ← h2, image_image]
  exact image_congr fun z _ => by rw [faceMap_apply, Homeomorph.symm_apply_apply]

theorem faceMap_clos (i : Fin 3) {z : ℂ} (hz : z ∈ closure (T.face i)) :
    T.faceMap T' hs hR i z ∈ closure (T'.face i) := by
  rw [← T.faceMap_image T' hs hR i, ← Homeomorph.image_closure]
  exact mem_image_of_mem _ hz

/-! ### Face closures -/

include hs hR in
theorem clos_eq (i : Fin 3) : closure (T.face i) = T.face i ∪ T.bd i :=
  InteractingSLE.WangWu.closure_jordanIn (T.isJordan_bd hs hR i)

include hs hR in
theorem bd_sub (i : Fin 3) : T.bd i ⊆ closure (T.face i) := by
  rw [T.clos_eq hs hR]; exact subset_union_right

include hs hR in
theorem clos_sub (i : Fin 3) : closure (T.face i) ⊆ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ R} := by
  refine closure_minimal (fun z hz => ?_)
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_norm continuous_const))
  have h := (T.faces hs hR).1 i hz
  exact ⟨h.1.le, h.2.le⟩

include hs hR in
theorem mem_bd_of_two {i j : Fin 3} (hij : i ≠ j) {z : ℂ} (hi : z ∈ closure (T.face i))
    (hj : z ∈ closure (T.face j)) : z ∈ T.bd i := by
  rw [T.clos_eq hs hR] at hi
  refine hi.resolve_left fun h => ?_
  have ho : IsOpen (T.face i) := InteractingSLE.WangWu.isOpen_jordanIn (T.isJordan_bd hs hR i)
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hj _ ho h
  exact disjoint_left.1 ((T.faces hs hR).2.1 i j hij) hw1 hw2

/-! ### Boundary points -/

include hs hR in
theorem segN_pt {z : ℂ} (hz : z ∈ arc (seg 0 ((-s * R : ℝ) : ℂ))) :
    z.im = 0 ∧ 0 ≤ -s * z.re := by
  have h4 : z ∈ arc (seg (((-s) * 0 : ℝ) : ℂ) (((-s) * R : ℝ) : ℂ)) := by
    rw [mul_zero, Complex.ofReal_zero]; exact hz
  obtain ⟨h5, h6, -⟩ := segs_re (s := -s)
    (by rcases hs with h | h <;> subst h <;> norm_num) hR h4 (zero_le_one.trans hR.le)
  exact ⟨h5, h6⟩

include hs hR in
theorem segS_pt {z : ℂ} (hz : z ∈ arc (seg (s : ℂ) ((s * R : ℝ) : ℂ))) :
    z.im = 0 ∧ 1 ≤ s * z.re := by
  have h4 : z ∈ arc (seg ((s * 1 : ℝ) : ℂ) ((s * R : ℝ) : ℂ)) := by rw [mul_one]; exact hz
  obtain ⟨h5, h6, -⟩ := segs_re hs hR h4 hR.le
  exact ⟨h5, h6⟩

include hR in
theorem semi_norm {x : ℝ} {z : ℂ} (hz : z ∈ arc (semi R (θs x) T.θq)) : ‖z‖ = R :=
  (T.semi_pt hR (θs_mem x) hz).choose_spec.2.2.1

include hR in
theorem real_mem_semi {x : ℝ} (hx : x = 1 ∨ x = -1) {z : ℂ} (h0 : z.im = 0) (h1 : 0 ≤ x * z.re)
    (h2 : ‖z‖ = R) : z ∈ arc (semi R (θs x) T.θq) := by
  have h3 : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0])
  have h4 : |z.re| = R := by rwa [h3, Complex.norm_real, Real.norm_eq_abs] at h2
  have h5 : x * z.re = R := by
    rw [← h4, ← abs_of_nonneg h1, abs_mul, abs_s hx, one_mul]
  have h6 : z = (R : ℂ) * Complex.exp ((θs x : ℂ) * Complex.I) := by
    rw [exp_θs hx, h3]
    congr 1
    have := ss hx
    linear_combination x * h5 - z.re * this
  rw [h6]
  exact mem_arc_semi left_mem_uIcc

theorem mem_bd0 {z : ℂ} :
    z ∈ T.bd 0 ↔ z ∈ arc T.α ∨ z ∈ arc (seg 0 (s : ℂ)) ∨ z ∈ arc T.β := by
  change z ∈ arc T.α ∪ arc T.vI ↔ _
  rw [T.arc_vI]
  rfl

include hs hR in
theorem mem_bd1 {z : ℂ} :
    z ∈ T.bd 1 ↔ (z ∈ arc T.α ∨ z ∈ arc T.γ) ∨
      z ∈ arc (seg 0 ((-s * R : ℝ) : ℂ)) ∨ z ∈ arc (semi R (θs (-s)) T.θq) := by
  change z ∈ arc T.uII ∪ arc T.vII ↔ _
  rw [T.arc_uII, T.arc_vII hs hR]
  rfl

include hs hR in
theorem mem_bd2 {z : ℂ} :
    z ∈ T.bd 2 ↔ (z ∈ arc T.β ∨ z ∈ arc T.γ) ∨
      z ∈ arc (seg (s : ℂ) ((s * R : ℝ) : ℂ)) ∨ z ∈ arc (semi R (θs s) T.θq) := by
  change z ∈ arc T.uIII ∪ arc T.vIII ↔ _
  rw [T.arc_uIII, T.arc_vIII hs hR]
  rfl

theorem norm_s (hs : s = 1 ∨ s = -1) : ‖(s : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_s hs]

include hs hR in
theorem bd01 {z : ℂ} (h0 : z ∈ T.bd 0) (h1 : z ∈ T.bd 1) : z ∈ arc T.α := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hss := ss hs
  rw [T.mem_bd0] at h0
  rw [T.mem_bd1 hs hR] at h1
  rcases h0 with h0 | h0 | h0
  · exact h0
  · obtain ⟨a1, a2, -, a4⟩ := seg0_pt hs hR h0
    rcases h1 with (h1 | h1) | h1 | h1
    · exact h1
    · rcases T.γ_cases h1 with h | h
      · exact absurd (h ▸ T.γnorm) a4.ne
      · exact absurd h (not_mem_HD (Or.inl a1))
    · have b := (segN_pt hs hR h1).2
      have h2 : s * z.re = 0 := le_antisymm (by linarith) a2
      have h3 : z = 0 := by
        refine Complex.ext ?_ a1
        rw [Complex.zero_re]
        linear_combination s * h2 - z.re * hss
      exact h3 ▸ ⟨0, mem01, T.α0⟩
    · exact absurd (T.semi_norm hR h1) a4.ne
  · rcases h1 with (h1 | h1) | h1 | h1
    · exact h1
    · exact T.βγ_mem h0 h1 ▸ T.c_mem_α
    · obtain ⟨b1, b2⟩ := segN_pt hs hR h1
      rcases T.β_cases h0 with h | h
      · rw [h, Complex.ofReal_re] at b2
        nlinarith
      · exact absurd h (not_mem_HD (Or.inl b1))
    · have b := T.semi_norm hR h1
      rcases T.β_cases h0 with h | h
      · rw [h, norm_s hs] at b
        exact absurd b hR.ne
      · exact absurd h (not_mem_HD (Or.inr b))

include hs hR in
theorem bd02 {z : ℂ} (h0 : z ∈ T.bd 0) (h2 : z ∈ T.bd 2) : z ∈ arc T.β := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hss := ss hs
  rw [T.mem_bd0] at h0
  rw [T.mem_bd2 hs hR] at h2
  rcases h0 with h0 | h0 | h0
  · rcases h2 with (h2 | h2) | h2 | h2
    · exact h2
    · exact T.αγ_mem h0 h2 ▸ T.c_mem_β
    · obtain ⟨b1, b2⟩ := segS_pt hs hR h2
      rcases T.α_cases h0 with h | h
      · rw [h, Complex.zero_re, mul_zero] at b2
        linarith
      · exact absurd h (not_mem_HD (Or.inl b1))
    · have b := T.semi_norm hR h2
      rcases T.α_cases h0 with h | h
      · rw [h, norm_zero] at b
        exact absurd b hR0.ne
      · exact absurd h (not_mem_HD (Or.inr b))
  · obtain ⟨a1, -, a3, a4⟩ := seg0_pt hs hR h0
    rcases h2 with (h2 | h2) | h2 | h2
    · exact h2
    · rcases T.γ_cases h2 with h | h
      · exact absurd (h ▸ T.γnorm) a4.ne
      · exact absurd h (not_mem_HD (Or.inl a1))
    · have b := (segS_pt hs hR h2).2
      have h3 : s * z.re = 1 := le_antisymm a3 b
      have h4 : z = (s : ℂ) := by
        refine Complex.ext ?_ (by simpa using a1)
        rw [Complex.ofReal_re]
        linear_combination s * h3 - z.re * hss
      exact h4 ▸ ⟨0, mem01, T.β0⟩
    · exact absurd (T.semi_norm hR h2) a4.ne
  · exact h0

include hs hR in
theorem bd12 {z : ℂ} (h1 : z ∈ T.bd 1) (h2 : z ∈ T.bd 2) : z ∈ arc T.γ := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with h | h <;> subst h <;> norm_num
  have hq : T.γ 1 ∈ arc T.γ := ⟨1, mem11, rfl⟩
  have hsm : ∀ w : ℂ, w ∈ arc (semi R (θs s) T.θq) → w ∈ arc (semi R (θs (-s)) T.θq) →
      w ∈ arc T.γ := fun w a b => T.semi_inter hR hs a b ▸ hq
  rw [T.mem_bd1 hs hR] at h1
  rw [T.mem_bd2 hs hR] at h2
  rcases h1 with (h1 | h1) | h1 | h1
  · rcases h2 with (h2 | h2) | h2 | h2
    · exact T.αβ_mem h1 h2 ▸ T.c_mem_γ
    · exact h2
    · obtain ⟨b1, b2⟩ := segS_pt hs hR h2
      rcases T.α_cases h1 with h | h
      · rw [h, Complex.zero_re, mul_zero] at b2
        linarith
      · exact absurd h (not_mem_HD (Or.inl b1))
    · have b := T.semi_norm hR h2
      rcases T.α_cases h1 with h | h
      · rw [h, norm_zero] at b
        exact absurd b hR0.ne
      · exact absurd h (not_mem_HD (Or.inr b))
  · exact h1
  · obtain ⟨a1, a2⟩ := segN_pt hs hR h1
    rcases h2 with (h2 | h2) | h2 | h2
    · rcases T.β_cases h2 with h | h
      · rw [h, Complex.ofReal_re] at a2
        nlinarith [ss hs]
      · exact absurd h (not_mem_HD (Or.inl a1))
    · exact h2
    · have b := (segS_pt hs hR h2).2
      linarith
    · exact hsm z h2 (T.real_mem_semi hR hs' a1 a2 (T.semi_norm hR h2))
  · have a := T.semi_norm hR h1
    rcases h2 with (h2 | h2) | h2 | h2
    · rcases T.β_cases h2 with h | h
      · rw [h, norm_s hs] at a
        exact absurd a hR.ne
      · exact absurd h (not_mem_HD (Or.inr a))
    · exact h2
    · obtain ⟨b1, b2⟩ := segS_pt hs hR h2
      exact hsm z (T.real_mem_semi hR hs b1 (zero_le_one.trans b2) a) h1
    · exact hsm z h2 h1

/-! ### Agreement -/

theorem uII_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : T.U 1 (t / 2) = T.α t := cat_left ht
theorem uII_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : T.U 1 ((1 + t) / 2) = T.γ t :=
  cat_right T.α1 ht
theorem uIII_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : T.U 2 (t / 2) = T.β t := cat_left ht
theorem uIII_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : T.U 2 ((1 + t) / 2) = T.γ t :=
  cat_right T.β1 ht
theorem vI_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : T.V 0 ((1 + t) / 2) = T.β t :=
  cat_right (by rw [T.β0]; simp [seg]) ht

theorem half_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t / 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem half_mem' {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 + t) / 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem map_α0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : T.faceMap T' hs hR 0 (T.α t) = T'.α t :=
  T.faceMap_U T' hs hR 0 ht

theorem map_α1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : T.faceMap T' hs hR 1 (T.α t) = T'.α t := by
  rw [← T.uII_left ht, T.faceMap_U T' hs hR 1 (half_mem ht), T'.uII_left ht]

theorem map_β0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : T.faceMap T' hs hR 0 (T.β t) = T'.β t := by
  rw [← T.vI_right ht, T.faceMap_V T' hs hR 0 (half_mem' ht), T'.vI_right ht]

theorem map_β2 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : T.faceMap T' hs hR 2 (T.β t) = T'.β t := by
  rw [← T.uIII_left ht, T.faceMap_U T' hs hR 2 (half_mem ht), T'.uIII_left ht]

theorem map_γ1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : T.faceMap T' hs hR 1 (T.γ t) = T'.γ t := by
  rw [← T.uII_right ht, T.faceMap_U T' hs hR 1 (half_mem' ht), T'.uII_right ht]

theorem map_γ2 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : T.faceMap T' hs hR 2 (T.γ t) = T'.γ t := by
  rw [← T.uIII_right ht, T.faceMap_U T' hs hR 2 (half_mem' ht), T'.uIII_right ht]

theorem agree01 {z : ℂ} (h0 : z ∈ closure (T.face 0)) (h1 : z ∈ closure (T.face 1)) :
    T.faceMap T' hs hR 0 z = T.faceMap T' hs hR 1 z := by
  obtain ⟨t, ht, rfl⟩ := T.bd01 hs hR (T.mem_bd_of_two hs hR (by decide : (0 : Fin 3) ≠ 1) h0 h1)
    (T.mem_bd_of_two hs hR (by decide : (1 : Fin 3) ≠ 0) h1 h0)
  rw [T.map_α0 T' hs hR ht, T.map_α1 T' hs hR ht]

theorem agree02 {z : ℂ} (h0 : z ∈ closure (T.face 0)) (h2 : z ∈ closure (T.face 2)) :
    T.faceMap T' hs hR 0 z = T.faceMap T' hs hR 2 z := by
  obtain ⟨t, ht, rfl⟩ := T.bd02 hs hR (T.mem_bd_of_two hs hR (by decide : (0 : Fin 3) ≠ 2) h0 h2)
    (T.mem_bd_of_two hs hR (by decide : (2 : Fin 3) ≠ 0) h2 h0)
  rw [T.map_β0 T' hs hR ht, T.map_β2 T' hs hR ht]

theorem agree12 {z : ℂ} (h1 : z ∈ closure (T.face 1)) (h2 : z ∈ closure (T.face 2)) :
    T.faceMap T' hs hR 1 z = T.faceMap T' hs hR 2 z := by
  obtain ⟨t, ht, rfl⟩ := T.bd12 hs hR (T.mem_bd_of_two hs hR (by decide : (1 : Fin 3) ≠ 2) h1 h2)
    (T.mem_bd_of_two hs hR (by decide : (2 : Fin 3) ≠ 1) h2 h1)
  rw [T.map_γ1 T' hs hR ht, T.map_γ2 T' hs hR ht]

theorem map_semi (i : Fin 3) {x τ : ℝ} {a : ℂ → Prop} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hx : x = 1 ∨ x = -1)
    (hV : ∀ S : Tripod s R, S.V i ((1 + τ) / 2) = semi R (θs x) S.θq τ) (hR : 1 < R)
    (hs : s = 1 ∨ s = -1) :
    T.faceMap T' hs hR i (semi R (θs x) T.θq τ) = outerMap T.θq T'.θq (semi R (θs x) T.θq τ) := by
  have hR0 : (0 : ℝ) < R := by linarith
  have h1 : T.faceMap T' hs hR i (semi R (θs x) T.θq τ) = semi R (θs x) T'.θq τ := by
    rw [← hV T, T.faceMap_V T' hs hR i (half_mem' hτ), hV T']
  have h2 : θs x = 0 ∨ θs x = Real.pi := by unfold θs; split_ifs <;> simp
  have h3 : (1 - τ) * θs x + τ * T.θq ∈ Icc (0 : ℝ) Real.pi := by
    have := (convex_Icc (0 : ℝ) Real.pi) (θs_mem x) (Ioo_subset_Icc_self T.θq_mem)
      (sub_nonneg.2 hτ.2) hτ.1 (by ring)
    simpa using this
  rw [h1]
  unfold semi
  rw [outerMap_point T.θq_mem hR0 h3, angMap_affine T.θq_mem h2 hτ]

include hR in
theorem vII_right (hs : s = 1 ∨ s = -1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    T.V 1 ((1 + τ) / 2) = semi R (θs (-s)) T.θq τ := by
  refine cat_right ?_ hτ
  have h : semi R (θs (-s)) T.θq 0 = ((-s * R : ℝ) : ℂ) := by
    rw [← exp_θn hs]; simp [semi]
  rw [h]; simp [seg]

include hR in
theorem vIII_right (hs : s = 1 ∨ s = -1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    T.V 2 ((1 + τ) / 2) = semi R (θs s) T.θq τ := by
  refine cat_right ?_ hτ
  have h : semi R (θs s) T.θq 0 = ((s * R : ℝ) : ℂ) := by
    rw [← exp_θs hs]; simp [semi]
  rw [h]; simp [seg]

theorem agree_out (i : Fin 3) {z : ℂ} (hi : z ∈ closure (T.face i)) (hz : R ≤ ‖z‖) :
    T.faceMap T' hs hR i z = outerMap T.θq T'.θq z := by
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with h | h <;> subst h <;> norm_num
  have hn : ‖z‖ = R := le_antisymm (T.clos_sub hs hR i hi).2 hz
  have hbd : z ∈ T.bd i := by
    rw [T.clos_eq hs hR] at hi
    exact hi.resolve_left fun h => not_mem_HD (Or.inr hn) ((T.faces hs hR).1 i h)
  have hα : z ∉ arc T.α := by
    intro h
    rcases T.α_cases h with h | h
    · rw [h, norm_zero] at hn
      linarith
    · exact not_mem_HD (Or.inr hn) h
  have hβ : z ∉ arc T.β := by
    intro h
    rcases T.β_cases h with h | h
    · rw [h, norm_s hs] at hn
      linarith
    · exact not_mem_HD (Or.inr hn) h
  have hγ : z ∈ arc T.γ → z = T.γ 1 := fun h =>
    (T.γ_cases h).resolve_right (not_mem_HD (Or.inr hn))
  have hq : ∀ x : ℝ, T.γ 1 ∈ arc (semi R (θs x) T.θq) := by
    intro x
    rw [← T.exp_θq hR]
    exact mem_arc_semi right_mem_uIcc
  fin_cases i
  · change z ∈ T.bd 0 at hbd
    change T.faceMap T' hs hR 0 z = _
    rw [T.mem_bd0] at hbd
    rcases hbd with h | h | h
    · exact absurd h hα
    · exact absurd hn (seg0_pt hs hR h).2.2.2.ne
    · exact absurd h hβ
  · change z ∈ T.bd 1 at hbd
    change T.faceMap T' hs hR 1 z = _
    have key : z ∈ arc (semi R (θs (-s)) T.θq) := by
      rw [T.mem_bd1 hs hR] at hbd
      rcases hbd with (h | h) | h | h
      · exact absurd h hα
      · exact hγ h ▸ hq _
      · obtain ⟨a1, a2⟩ := segN_pt hs hR h
        exact T.real_mem_semi hR hs' a1 a2 hn
      · exact h
    obtain ⟨τ, hτ, rfl⟩ := key
    exact T.map_semi T' 1 (a := fun _ => True) hτ hs' (fun S => S.vII_right hR hs hτ) hR hs
  · change z ∈ T.bd 2 at hbd
    change T.faceMap T' hs hR 2 z = _
    have key : z ∈ arc (semi R (θs s) T.θq) := by
      rw [T.mem_bd2 hs hR] at hbd
      rcases hbd with (h | h) | h | h
      · exact absurd h hβ
      · exact hγ h ▸ hq _
      · obtain ⟨a1, a2⟩ := segS_pt hs hR h
        exact T.real_mem_semi hR hs a1 (zero_le_one.trans a2) hn
      · exact h
    obtain ⟨τ, hτ, rfl⟩ := key
    exact T.map_semi T' 2 (a := fun _ => True) hτ hs (fun S => S.vIII_right hR hs hτ) hR hs

/-! ### The glued map on the closed upper half plane -/

/-- The glued map. -/
def glue (z : ℂ) : ℂ :=
  if z ∈ closure (T.face 0) then T.faceMap T' hs hR 0 z
  else if z ∈ closure (T.face 1) then T.faceMap T' hs hR 1 z
  else if z ∈ closure (T.face 2) then T.faceMap T' hs hR 2 z
  else outerMap T.θq T'.θq z

theorem glue_face (i : Fin 3) {z : ℂ} (hz : z ∈ closure (T.face i)) :
    T.glue T' hs hR z = T.faceMap T' hs hR i z := by
  unfold glue
  fin_cases i
  · change z ∈ closure (T.face 0) at hz
    rw [if_pos hz]; rfl
  · change z ∈ closure (T.face 1) at hz
    split_ifs with h0
    · exact T.agree01 T' hs hR h0 hz
    · rfl
  · change z ∈ closure (T.face 2) at hz
    split_ifs with h0 h1
    · exact T.agree02 T' hs hR h0 hz
    · exact T.agree12 T' hs hR h1 hz
    · rfl

theorem glue_out {z : ℂ} (hz : R ≤ ‖z‖) : T.glue T' hs hR z = outerMap T.θq T'.θq z := by
  unfold glue
  split_ifs with h0 h1 h2
  · exact T.agree_out T' hs hR 0 h0 hz
  · exact T.agree_out T' hs hR 1 h1 hz
  · exact T.agree_out T' hs hR 2 h2 hz
  · rfl

/-- On the real segment the face maps are the identity. -/
theorem real_face {x : ℝ} (hx : |x| ≤ R) :
    ∃ i : Fin 3, (x : ℂ) ∈ closure (T.face i) ∧ T.faceMap T' hs hR i x = x := by
  have hss := ss hs
  have h1 : |s * x| ≤ R := by rwa [abs_mul, abs_s hs, one_mul]
  have h2 := abs_le.1 h1
  have key : ∀ (i : Fin 3) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 → ∀ w : ℝ → ℂ, w τ = x →
      (∀ S : Tripod s R, S.V i (τ / 2) = w τ) →
      (x : ℂ) ∈ closure (T.face i) ∧ T.faceMap T' hs hR i x = x := by
    intro i τ hτ w hw hV
    have h3 : T.V i (τ / 2) = x := (hV T).trans hw
    refine ⟨T.bd_sub hs hR i (Or.inr ⟨τ / 2, half_mem hτ, h3⟩), ?_⟩
    have h4 := T.faceMap_V T' hs hR i (half_mem hτ)
    rwa [h3, (hV T').trans hw] at h4
  rcases le_total (s * x) 0 with h | h
  · have m : (x : ℂ) ∈ arc (seg 0 ((-s * R : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_zero]
      refine mem_arc_seg_real ?_
      rcases hs with h' | h' <;> subst h'
      · rw [uIcc_of_ge (by linarith)]
        constructor <;> linarith
      · rw [uIcc_of_le (by linarith)]
        constructor <;> linarith
    obtain ⟨τ, hτ, e⟩ := m
    exact ⟨1, key 1 τ hτ (seg 0 ((-s * R : ℝ) : ℂ)) e fun S =>
      (show S.vII (τ / 2) = seg 0 ((-s * R : ℝ) : ℂ) τ from cat_left hτ)⟩
  rcases le_total (s * x) 1 with h' | h'
  · have m : (x : ℂ) ∈ arc (seg 0 (s : ℂ)) := by
      rw [← Complex.ofReal_zero]
      refine mem_arc_seg_real ?_
      rcases hs with h'' | h'' <;> subst h''
      · rw [uIcc_of_le (by linarith)]
        constructor <;> linarith
      · rw [uIcc_of_ge (by linarith)]
        constructor <;> linarith
    obtain ⟨τ, hτ, e⟩ := m
    exact ⟨0, key 0 τ hτ (seg 0 (s : ℂ)) e fun S =>
      (show S.vI (τ / 2) = seg 0 (s : ℂ) τ from cat_left hτ)⟩
  · have m : (x : ℂ) ∈ arc (seg (s : ℂ) ((s * R : ℝ) : ℂ)) := by
      refine mem_arc_seg_real ?_
      rcases hs with h'' | h'' <;> subst h''
      · rw [uIcc_of_le (by linarith)]
        constructor <;> linarith
      · rw [uIcc_of_ge (by linarith)]
        constructor <;> linarith
    obtain ⟨τ, hτ, e⟩ := m
    exact ⟨2, key 2 τ hτ (seg (s : ℂ) ((s * R : ℝ) : ℂ)) e fun S =>
      (show S.vIII (τ / 2) = seg (s : ℂ) ((s * R : ℝ) : ℂ) τ from cat_left hτ)⟩

theorem glue_real (x : ℝ) : T.glue T' hs hR x = x := by
  rcases le_or_gt |x| R with h | h
  · obtain ⟨i, hi, e⟩ := T.real_face T' hs hR h
    rw [T.glue_face T' hs hR i hi, e]
  · rw [T.glue_out T' hs hR (by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.le),
      outerMap_real T.θq_mem]

include hs hR in
theorem cover {z : ℂ} (hz : 0 ≤ z.im) : (∃ i : Fin 3, z ∈ closure (T.face i)) ∨ R ≤ ‖z‖ := by
  rcases le_or_gt R ‖z‖ with h | h
  · exact Or.inr h
  refine Or.inl ?_
  rcases eq_or_lt_of_le hz with h0 | h0
  · have h1 : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h0])
    have h2 : |z.re| ≤ R := by
      rw [h1, Complex.norm_real, Real.norm_eq_abs] at h
      exact h.le
    obtain ⟨i, hi, -⟩ := T.real_face T hs hR h2
    exact ⟨i, h1.symm ▸ hi⟩
  · have hb : ∀ (i : Fin 3), z ∈ T.bd i → ∃ i : Fin 3, z ∈ closure (T.face i) :=
      fun i hi => ⟨i, T.bd_sub hs hR i hi⟩
    rcases (T.faces hs hR).2.2 ⟨h0, h⟩ with ((((h1 | h1) | h1) | h1) | h1) | h1
    · exact ⟨0, subset_closure h1⟩
    · exact ⟨1, subset_closure h1⟩
    · exact ⟨2, subset_closure h1⟩
    · exact hb 0 ((T.mem_bd0).2 (Or.inl h1))
    · exact hb 0 ((T.mem_bd0).2 (Or.inr (Or.inr h1)))
    · exact hb 1 ((T.mem_bd1 hs hR).2 (Or.inl (Or.inr h1)))

theorem continuousOn_glue : ContinuousOn (T.glue T' hs hR) {z : ℂ | 0 ≤ z.im} := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hf : ∀ i : Fin 3, ContinuousOn (T.glue T' hs hR) (closure (T.face i)) := fun i =>
    (T.faceMap T' hs hR i).continuous.continuousOn.congr fun z hz => T.glue_face T' hs hR i hz
  have ho : ContinuousOn (T.glue T' hs hR) {z : ℂ | 0 ≤ z.im ∧ R ≤ ‖z‖} :=
    (continuousOn_outerMap T.θq_mem T'.θq_mem hR0).congr fun z hz => T.glue_out T' hs hR hz.2
  have hc : IsClosed {z : ℂ | 0 ≤ z.im ∧ R ≤ ‖z‖} :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_const continuous_norm)
  have h01 := (hf 0).union_of_isClosed (hf 1) isClosed_closure isClosed_closure
  have h012 := h01.union_of_isClosed (hf 2) (isClosed_closure.union isClosed_closure)
    isClosed_closure
  have hall := h012.union_of_isClosed ho
    ((isClosed_closure.union isClosed_closure).union isClosed_closure) hc
  refine hall.mono fun z hz => ?_
  rcases T.cover hs hR hz with ⟨i, hi⟩ | h
  · refine Or.inl ?_
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · exact Or.inr ⟨hz, h⟩

theorem glue_inv {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (T.glue T' hs hR z).im ∧ T'.glue T hs hR (T.glue T' hs hR z) = z := by
  rcases T.cover hs hR hz with ⟨i, hi⟩ | h
  · have h1 := T.faceMap_clos T' hs hR i hi
    rw [T.glue_face T' hs hR i hi]
    exact ⟨(T'.clos_sub hs hR i h1).1, by rw [T'.glue_face T hs hR i h1, T.faceMap_faceMap]⟩
  · rw [T.glue_out T' hs hR h]
    refine ⟨im_outerMap T.θq_mem T'.θq_mem hz, ?_⟩
    rw [T'.glue_out T hs hR (by rwa [norm_outerMap]), outerMap_outerMap T.θq_mem T'.θq_mem hz]

theorem glue_pos {z : ℂ} (hz : 0 < z.im) : 0 < (T.glue T' hs hR z).im := by
  obtain ⟨h1, h2⟩ := T.glue_inv T' hs hR hz.le
  refine lt_of_le_of_ne h1 fun h => ?_
  have h3 : T.glue T' hs hR z = ((T.glue T' hs hR z).re : ℂ) := Complex.ext rfl (by simp [← h])
  rw [h3, T'.glue_real T hs hR] at h2
  rw [← h2, Complex.ofReal_im] at hz
  exact lt_irrefl 0 hz

/-! ### The plane homeomorphism -/

/-- The glued map extended by reflection. -/
def planeMap (z : ℂ) : ℂ :=
  if 0 ≤ z.im then T.glue T' hs hR z else conj (T.glue T' hs hR (conj z))

theorem planeMap_planeMap (z : ℂ) : T'.planeMap T hs hR (T.planeMap T' hs hR z) = z := by
  rcases le_or_gt 0 z.im with h | h
  · obtain ⟨h1, h2⟩ := T.glue_inv T' hs hR h
    rw [planeMap, planeMap, if_pos h, if_pos h1, h2]
  · have h0 : 0 < (conj z).im := by rw [Complex.conj_im]; linarith
    have h1 := T.glue_pos T' hs hR h0
    have h2 : ¬ 0 ≤ (conj (T.glue T' hs hR (conj z))).im := by
      rw [Complex.conj_im]; linarith
    rw [planeMap, planeMap, if_neg (not_le.2 h), if_neg h2, Complex.conj_conj,
      (T.glue_inv T' hs hR h0.le).2, Complex.conj_conj]

theorem continuous_planeMap : Continuous (T.planeMap T' hs hR) := by
  unfold planeMap
  refine continuous_if_le continuous_const Complex.continuous_im (T.continuousOn_glue T' hs hR)
    ?_ fun z hz => ?_
  · refine Complex.continuous_conj.comp_continuousOn
      ((T.continuousOn_glue T' hs hR).comp Complex.continuous_conj.continuousOn fun z hz => ?_)
    show 0 ≤ (conj z).im
    rw [Complex.conj_im]
    exact neg_nonneg.2 hz
  · have h1 : z = (z.re : ℂ) := Complex.ext rfl (by simp [← hz])
    rw [h1, Complex.conj_ofReal, T.glue_real, Complex.conj_ofReal]

end Tripod

/-- Any two tripods are moved onto each other by a homeomorphism of the plane that fixes the real
axis and preserves both half planes. -/
theorem exists_tripod_homeo {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR : 1 < R) (T T' : Tripod s R) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ x : ℝ, G x = x) ∧ (∀ z : ℂ, 0 < z.im → 0 < (G z).im) ∧
      (∀ z : ℂ, z.im < 0 → (G z).im < 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G (T.α t) = T'.α t ∧ G (T.β t) = T'.β t ∧ G (T.γ t) = T'.γ t := by
  let G : ℂ ≃ₜ ℂ :=
    { toFun := T.planeMap T' hs hR
      invFun := T'.planeMap T hs hR
      left_inv := T.planeMap_planeMap T' hs hR
      right_inv := T'.planeMap_planeMap T hs hR
      continuous_toFun := T.continuous_planeMap T' hs hR
      continuous_invFun := T'.continuous_planeMap T hs hR }
  have happ : ∀ z : ℂ, 0 ≤ z.im → G z = T.glue T' hs hR z := fun z hz => if_pos hz
  refine ⟨G, fun x => ?_, fun z hz => ?_, fun z hz => ?_, fun t ht => ?_⟩
  · rw [happ _ (Complex.ofReal_im x).ge, T.glue_real]
  · rw [happ z hz.le]
    exact T.glue_pos T' hs hR hz
  · have h : G z = conj (T.glue T' hs hR (conj z)) := if_neg (not_le.2 hz)
    have h0 : 0 < (conj z).im := by rw [Complex.conj_im]; linarith
    have h1 := T.glue_pos T' hs hR h0
    rw [h, Complex.conj_im]
    linarith
  · have key : ∀ (i : Fin 3) (w : ℂ), w ∈ T.bd i → G w = T.faceMap T' hs hR i w := by
      intro i w hw
      have h1 := T.bd_sub hs hR i hw
      rw [happ w (T.clos_sub hs hR i h1).1, T.glue_face T' hs hR i h1]
    refine ⟨?_, ?_, ?_⟩
    · rw [key 0 _ ((T.mem_bd0).2 (Or.inl ⟨t, ht, rfl⟩)), T.map_α0 T' hs hR ht]
    · rw [key 0 _ ((T.mem_bd0).2 (Or.inr (Or.inr ⟨t, ht, rfl⟩))), T.map_β0 T' hs hR ht]
    · rw [key 1 _ ((T.mem_bd1 hs hR).2 (Or.inl (Or.inr ⟨t, ht, rfl⟩))), T.map_γ1 T' hs hR ht]

/-- The straight tripod. -/
def modelTripod (s R : ℝ) (hs : s = 1 ∨ s = -1) (hR : 1 < R) : Tripod s R where
  α t := (t : ℂ) * Complex.I
  β t := (s : ℂ) + (t : ℂ) * (Complex.I - s)
  γ t := ((1 + t * (R - 1) : ℝ) : ℂ) * Complex.I
  αc := by fun_prop
  αi x _ y _ h := by
    have := congrArg Complex.im h
    simpa using this
  βc := by fun_prop
  βi x _ y _ h := by
    have := congrArg Complex.im h
    simpa using this
  γc := by fun_prop
  γi x _ y _ h := by
    have h1 := congrArg Complex.im h
    simp only [Complex.mul_I_im, Complex.ofReal_re] at h1
    exact mul_right_cancel₀ (by linarith : R - 1 ≠ 0) (by linarith)
  α0 := by simp
  β0 := by simp
  α1 := by simp
  β1 := by simp
  αin t ht := by
    refine ⟨by simpa using ht.1, ?_⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2.trans_lt hR
  βin t ht := by
    refine ⟨by simpa using ht.1, ?_⟩
    have h1 : (s : ℂ) + (t : ℂ) * (Complex.I - s) = ((1 - t : ℝ) : ℂ) * s + (t : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1]
    refine lt_of_le_of_lt (norm_add_le _ _) (lt_of_eq_of_lt ?_ hR)
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1.le,
      Real.norm_eq_abs, Tripod.abs_s hs]
    ring
  γin t ht := by
    have h0 : 0 < 1 + t * (R - 1) := by nlinarith [ht.1]
    refine ⟨by simpa using h0, ?_⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    nlinarith [ht.2]
  γnorm := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, one_mul,
      show (1 : ℝ) + (R - 1) = R by ring, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R)]
  γim := by
    simp
    linarith
  αβ t _ u _ h := by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    have hs0 : s ≠ 0 := by rcases hs with h | h <;> subst h <;> norm_num
    have h3 : (1 - u) * s = 0 := by linarith
    have h4 : u = 1 := by
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact absurd h hs0
    exact ⟨h2.trans h4, h4⟩
  αγ t ht u hu h := by
    have h2 := congrArg Complex.im h
    simp at h2
    have h3 : 0 ≤ u * (R - 1) := mul_nonneg hu.1 (by linarith)
    have h4 : u * (R - 1) = 0 := by linarith [ht.2]
    have h5 : u = 0 := (mul_eq_zero.1 h4).resolve_right (by linarith : R - 1 ≠ 0)
    exact ⟨by linarith, h5⟩
  βγ t _ u _ h := by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    have hs0 : s ≠ 0 := by rcases hs with h | h <;> subst h <;> norm_num
    have h3 : (1 - t) * s = 0 := by linarith
    have h4 : t = 1 := by
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact absurd h hs0
    have h5 : u * (R - 1) = 0 := by linarith
    exact ⟨h4, (mul_eq_zero.1 h5).resolve_right (by linarith : R - 1 ≠ 0)⟩

end IGBlueprint.Lib.N27_3Tripod
