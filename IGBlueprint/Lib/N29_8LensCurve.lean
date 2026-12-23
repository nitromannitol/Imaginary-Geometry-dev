import IGBlueprint.Lib.N29_5FinCurve

/-!
# Node 29.8: the packed line stopped at a time

`clk T` is the time of the packed line at the time `t` of the line packed up to `T`. `stopped_par`: the
stopped packed line is a simple curve. `stopped_walls`: two of its points in order are two points of the
whole packed line in the same order, with the same open piece between them, and with times up to `T`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function

namespace IGBlueprint.Lib.N29_8Lens
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

local notation "𝕀" => unitInterval

/-! ### Two points of a simple curve on another clock -/

section Par
variable {X : Curve} {r : ℝ → Sph} {φ : ℝ → ℝ} (h : Par X r φ)
include h

theorem par_inj : InjOn r 𝕀 := fun s hs t ht he =>
  h.mono.injOn hs ht (h.simple (h.mem s hs) (h.mem t ht) (by rw [h.run s hs, h.run t ht, he]))

theorem par_first {s : ℝ} (hs : s ∈ 𝕀) : X.firstTime {r s} = φ s := by
  rw [← h.run s hs]; exact firstTime_run h.simple (h.mem s hs)

theorem par_point {x : Sph} (hx : x ∈ X.trace) : ∃ s ∈ 𝕀, x = r s := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ := h.surj u hu
  exact ⟨s, hs, h.run s hs⟩

theorem par_open {s t : ℝ} (hs : s ∈ 𝕀) (ht : t ∈ 𝕀) (hst : s < t) :
    (X.between (r s) (r t)).openTrace = r '' Ioo s t := by
  have e2 : X.between (r s) (r t) = X.part (φ s) (φ t) := by
    unfold Curve.between; rw [par_first h hs, par_first h ht]
  have hφ := h.mono hs ht hst
  have h0 := (h.mem s hs).1
  have h1 := (h.mem t ht).2
  have hi := par_inj h
  rw [e2, openTrace_simple (N4_5B.simple_part h.simple h0 hφ h1), N15_1.trace_part _ h0 hφ.le h1,
    h.image hs ht, N1_1J.part_start, N1_1J.part_finish, h.run s hs, h.run t ht]
  have hI : Icc s t ⊆ 𝕀 := Icc_subset_Icc hs.1 ht.2
  ext p
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun e => hn (Or.inl (by rw [e])),
      lt_of_le_of_ne hx.2 fun e => hn (Or.inr (by rw [e]; rfl))⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxI := hI (Ioo_subset_Icc_self hx)
    refine ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
    rintro (he | he)
    · exact hx.1.ne' (hi hxI hs he)
    · exact hx.2.ne (hi hxI ht he)

end Par

/-! ### The clock of the stopped line -/

/-- The time of the packed line at the time `t` of the line packed up to `T`. -/
def clk (T t : ℝ) : ℝ := t / (t + Real.exp (-T))

theorem clk_den {T t : ℝ} (ht : 0 ≤ t) : 0 < t + Real.exp (-T) := add_pos_of_nonneg_of_pos ht (Real.exp_pos _)

theorem clk_zero (T : ℝ) : clk T 0 = 0 := by simp [clk]

theorem clk_mem {T t : ℝ} (ht : 0 ≤ t) : 0 ≤ clk T t ∧ clk T t < 1 :=
  ⟨div_nonneg ht (clk_den ht).le, (div_lt_one (clk_den ht)).2 (lt_add_of_pos_right _ (Real.exp_pos _))⟩

theorem clk_pos {T t : ℝ} (ht : 0 < t) : 0 < clk T t := div_pos ht (clk_den ht.le)

theorem clk_mono {T s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : clk T s < clk T t := by
  unfold clk
  rw [div_lt_div_iff₀ (clk_den hs) (clk_den (hs.trans hst.le))]
  nlinarith [mul_pos (sub_pos.2 hst) (Real.exp_pos (-T))]

theorem clk_cont (T : ℝ) : ContinuousOn (clk T) (Ici 0) :=
  continuousOn_id.div (continuousOn_id.add continuousOn_const) fun _ ht => (clk_den ht).ne'

theorem lt_clk {T t : ℝ} (ht : 0 < t) : lt (clk T t) = T + Real.log t := by
  have h1 := (clk_den (T := T) ht.le).ne'
  have h2 := (Real.exp_pos (-T)).ne'
  have e : clk T t / (1 - clk T t) = t * Real.exp T := by
    have h3 : 1 - clk T t = Real.exp (-T) / (t + Real.exp (-T)) := by unfold clk; field_simp; ring
    rw [h3]; unfold clk
    rw [div_div_div_cancel_right₀ h1, Real.exp_neg, div_inv_eq_mul]
  unfold lt
  rw [e, Real.log_mul ht.ne' (Real.exp_pos T).ne', Real.log_exp]; ring

theorem clk_image {T s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : clk T '' Ioo s t = Ioo (clk T s) (clk T t) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨clk_mono hs hx.1, clk_mono (hs.trans hx.1.le) hx.2⟩
  · exact intermediate_value_Ioo hst.le ((clk_cont T).mono fun x hx => hs.trans hx.1)

/-! ### The stopped line -/

variable {a : Passage}

/-- The packed line up to `T` runs through the arc of the line on the clock `clk T`. -/
theorem stopped_par (ha : ProperLine a.pos) (T : ℝ) :
    ∃ φ, Par (a.packedTo T) (fun t => pt (lineArc a.pos (clk T t))) φ := by
  have hm : ∀ u : unitInterval, clk T u ∈ Icc (0 : ℝ) 1 := fun u => ⟨(clk_mem u.2.1).1, (clk_mem u.2.1).2.le⟩
  have hc : Continuous fun u : unitInterval => pt (lineArc a.pos (clk T u)) :=
    OnePoint.continuous_coe.comp ((lineArc_continuousOn ha).comp_continuous
      ((clk_cont T).comp_continuous continuous_subtype_val fun u => u.2.1) hm)
  have hci : ∀ u v : unitInterval, clk T u = clk T v → u = v := fun u v h => by
    refine Subtype.ext ?_
    rcases lt_trichotomy (u : ℝ) v with h1 | h1 | h1
    · exact absurd h (clk_mono u.2.1 h1).ne
    · exact h1
    · exact absurd h (clk_mono v.2.1 h1).ne'
  have hi : Injective (⟨_, hc⟩ : RawCurve) := fun u v h =>
    hci u v (lineArc_injOn ha (hm u) (hm v) (OnePoint.coe_injective h))
  have e : a.packedTo T = Curve.ofRaw ⟨_, hc⟩ := by
    refine N1_2.ofFun_eq_ofRaw fun u => ?_
    show pt (lineArc a.pos (clk T u)) = _
    rcases u.2.1.eq_or_lt with h0 | h0
    · rw [← h0, clk_zero, lineArc_zero, ite_eq_left le_rfl]
    · rw [ite_eq_right (not_le.2 h0), lineArc_mid ⟨clk_pos h0, (clk_mem h0.le).2⟩, lt_clk h0, packed_eq]
  obtain ⟨φ, h⟩ := par_ofRaw hi
  rw [e]
  refine ⟨φ, h.simple, h.mem, fun t ht => (h.run t ht).trans ?_, h.mono, h.surj⟩
  rw [projIcc_of_mem _ ht]; rfl

/-- **Two points of the stopped line**, read on the whole line. -/
theorem stopped_walls (ha : ProperLine a.pos) {T : ℝ} {x y : Sph} (hne : x ≠ y)
    (hp : (a.packedTo T).precedes x y) :
    ∃ s₀ s₁, 0 ≤ s₀ ∧ s₀ < s₁ ∧ s₁ ∈ Ioo (0 : ℝ) 1 ∧ lt s₁ ≤ T ∧
      x = pt (lineArc a.pos s₀) ∧ y = pt (lineArc a.pos s₁) ∧
      ((a.packedTo T).between x y).openTrace = pt '' (lineArc a.pos '' Ioo s₀ s₁) := by
  obtain ⟨φ, h⟩ := stopped_par ha T
  obtain ⟨s, hs, rfl⟩ := par_point h hp.1
  obtain ⟨t, ht, rfl⟩ := par_point h hp.2.1
  have hst : s < t := by
    have h1 := hp.2.2
    rw [par_first h hs, par_first h ht, h.mono.le_iff_le hs ht] at h1
    exact lt_of_le_of_ne h1 fun h2 => hne (by rw [h2])
  have ht0 : 0 < t := lt_of_le_of_lt hs.1 hst
  refine ⟨clk T s, clk T t, (clk_mem hs.1).1, clk_mono hs.1 hst, ⟨clk_pos ht0, (clk_mem ht0.le).2⟩, ?_, rfl, rfl, ?_⟩
  · rw [lt_clk ht0]; linarith [Real.log_nonpos ht0.le ht.2]
  · rw [par_open h hs ht hst, ← clk_image hs.1 hst, image_image, image_image]

/-- The order and the open piece on the whole line. -/
theorem whole_walls (ha : ProperLine a.pos) {T : ℝ} {x y : Sph} (hne : x ≠ y)
    (hp : (a.packedTo T).precedes x y) :
    a.packedLine.precedes x y ∧
      (a.packedLine.between x y).openTrace = ((a.packedTo T).between x y).openTrace := by
  obtain ⟨s₀, s₁, h0, h01, h1, -, rfl, rfl, hb⟩ := stopped_walls ha hne hp
  have hs : s₀ ∈ Icc (0 : ℝ) 1 := ⟨h0, h01.le.trans h1.2.le⟩
  have ht : s₁ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h1
  exact ⟨(precedes_iff ha hs ht).2 h01.le, by rw [hb]; exact (between_eq ha hs ht h01).2⟩

end IGBlueprint.Lib.N29_8Lens
