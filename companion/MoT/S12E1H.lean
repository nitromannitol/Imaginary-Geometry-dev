import MoT.S12E1G

/-!
# 12-E1, part H: the one map on the union of the three arcs
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0
open IGBlueprint.Lib.N5_3Fin (shore shore_cases)
open scoped ENNReal Classical

namespace MoT.S12E1

variable {γ : ℝ} {R R' : Measure ℂ → HField} {x y : Weld}

/-- The map of the arcs: at the time `u` of the arc `i` it is the point of the other arc `i` at the same length. -/
def glue (x y : Weld) (z : Sph) : Sph :=
  if h : ∃ i : Option Side, ∃ u ∈ Icc (0 : ℝ) 1, (G x i).run u = z then
    (G y h.choose).run (sh x y h.choose h.choose_spec.choose) else z

theorem arcs_eq (x : Weld) : arcs x = ⋃ i, (G x i).trace := by
  ext z
  simp only [arcs, mem_iUnion]
  constructor
  · rintro (h | rfl | ⟨a, rfl⟩)
    · exact ⟨none, h⟩
    · exact ⟨some .left, 1, ⟨zero_le_one, le_rfl⟩, ray_one _⟩
    · rcases le_total 0 a with h | h
      · obtain ⟨v, hv, e⟩ := ray_time (s := .right) (S12G.ray_shore (by simpa [Side.sign] using h))
        exact ⟨some .right, v, hv, e⟩
      · obtain ⟨v, hv, e⟩ := ray_time (s := .left) (S12G.ray_shore (by simpa [Side.sign] using h))
        exact ⟨some .left, v, hv, e⟩
  · rintro ⟨_ | s, h⟩
    · exact Or.inl h
    · obtain ⟨v, hv, rfl⟩ := h
      rcases shore_cases (ray_mem_shore s hv) with e | ⟨a, -, e⟩
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨a, e.symm⟩)

/-- The two rays meet only at their ends. -/
theorem rays_meet {s s' : Side} (hne : s ≠ s') {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (e : (rayCurve s).run u = (rayCurve s').run v) : (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases shore_cases (ray_mem_shore s hu) with h | ⟨a, ha, h⟩
  · exact Or.inr ⟨ray_simple s hu h1 (h.trans (ray_one s).symm),
      ray_simple s' hv h1 (e.symm.trans (h.trans (ray_one s').symm))⟩
  · rcases shore_cases (ray_mem_shore s' hv) with h' | ⟨b, hb, h'⟩
    · exact absurd (h.symm.trans (e.trans h')) (OnePoint.coe_ne_infty _)
    · obtain rfl : a = b := Lib.N4_5D.realPt_inj (h.symm.trans (e.trans h'))
      have : a = 0 := by
        cases s <;> cases s' <;> simp_all [Side.sign] <;> linarith
      subst this
      have hz : realPt 0 = pt 0 := by simp [realPt]
      exact Or.inl ⟨ray_simple s hu h0 (h.trans (hz.trans (ray_zero s).symm)),
        ray_simple s' hv h0 (h'.trans (hz.trans (ray_zero s').symm))⟩

section

variable (hx : Weldable γ R x) (hy : Weldable γ R' y) (hl : ∀ s, ∃ J P Q, Lists γ x y s J P Q)
include hx hy hl

theorem sh_zero (i : Option Side) : sh x y i 0 = 0 :=
  shift_zero (arc_all hx i) (arc_all hy i) (total_eq hx hy hl i)

theorem sh_one (i : Option Side) : sh x y i 1 = 1 :=
  shift_one (arc_all hx i) (arc_all hy i) (total_eq hx hy hl i)

/-- **The three maps agree wherever two arcs meet.** -/
theorem agree (i j : Option Side) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (e : (G x i).run u = (G x j).run v) : (G y i).run (sh x y i u) = (G y j).run (sh x y j v) := by
  rcases i with _ | s <;> rcases j with _ | s'
  · rw [hx.simple hu hv e]
  · exact contact_transfer hx hy hl hu hv e
  · exact (contact_transfer hx hy hl hv hu e.symm).symm
  · rcases eq_or_ne s s' with rfl | hne
    · rw [ray_simple s hu hv e]
    · rcases rays_meet hne hu hv e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sh_zero hx hy hl, sh_zero hx hy hl]
        exact (ray_zero s).trans (ray_zero s').symm
      · rw [sh_one hx hy hl, sh_one hx hy hl]
        exact (ray_one s).trans (ray_one s').symm

theorem glue_run (i : Option Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    glue x y ((G x i).run u) = (G y i).run (sh x y i u) := by
  have h : ∃ j : Option Side, ∃ v ∈ Icc (0 : ℝ) 1, (G x j).run v = (G x i).run u := ⟨i, u, hu, rfl⟩
  unfold glue
  rw [dite_eq_left h]
  exact agree hx hy hl _ _ h.choose_spec.choose_spec.1 hu h.choose_spec.choose_spec.2

theorem glue_cont_arc (i : Option Side) : ContinuousOn (glue x y) (G x i).trace := by
  -- the arc is a compact image of the times
  let f : Icc (0 : ℝ) 1 → (G x i).trace := fun u => ⟨(G x i).run u, u, u.2, rfl⟩
  have hf : Continuous f := ((cont_run _).comp continuous_subtype_val).subtype_mk _
  have hq : IsQuotientMap f := hf.isClosedMap.isQuotientMap hf fun ⟨_, u, hu, e⟩ => ⟨⟨u, hu⟩, Subtype.ext e⟩
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  have h1 : Continuous fun u : Icc (0 : ℝ) 1 => (G y i).run (sh x y i u) :=
    (cont_run _).comp (continuousOn_iff_continuous_domRestrict.1
      (shift_cont (arc_all hx i) (arc_all hy i) (total_eq hx hy hl i)))
  exact h1.congr fun u => (glue_run hx hy hl i u.2).symm

theorem glue_cont : ContinuousOn (glue x y) (arcs x) := by
  have hc : ∀ i, IsClosed (G x i).trace := fun i => Lib.N9_8.isClosed_trace _
  have e : arcs x = (G x none).trace ∪ ((G x (some .left)).trace ∪ (G x (some .right)).trace) := by
    rw [arcs_eq]; ext z; simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨_ | _ | _, h⟩
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
    · rintro (h | h | h)
      exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]
  rw [e]
  exact (glue_cont_arc hx hy hl _).union_of_isClosed
    ((glue_cont_arc hx hy hl _).union_of_isClosed (glue_cont_arc hx hy hl _) (hc _) (hc _)) (hc _)
    ((hc _).union (hc _))

theorem glue_maps : MapsTo (glue x y) (arcs x) (arcs y) := by
  intro z hz
  rw [arcs_eq] at hz ⊢
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
  rw [glue_run hx hy hl i hu]
  exact mem_iUnion.2 ⟨i, _, sh_mem hx hy hl i hu, rfl⟩

theorem glue_inv {z : Sph} (hz : z ∈ arcs x) : glue y x (glue x y z) = z := by
  have hl' : ∀ s, ∃ J P Q, Lists γ y x s J P Q := fun s => by
    obtain ⟨J, P, Q, h⟩ := hl s; exact ⟨J, Q, P, h.symm⟩
  rw [arcs_eq] at hz
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
  rw [glue_run hx hy hl i hu, glue_run hy hx hl' i (sh_mem hx hy hl i hu)]
  exact congrArg _ (shift_shift (arc_all hy i) (arc_all hx i) (total_eq hx hy hl i).symm hu)

theorem glue_bij : BijOn (glue x y) (arcs x) (arcs y) := by
  have hl' : ∀ s, ∃ J P Q, Lists γ y x s J P Q := fun s => by
    obtain ⟨J, P, Q, h⟩ := hl s; exact ⟨J, Q, P, h.symm⟩
  exact ⟨glue_maps hx hy hl, fun a ha b hb e => by
    rw [← glue_inv hx hy hl ha, ← glue_inv hx hy hl hb, e],
    fun z hz => ⟨glue y x z, glue_maps hy hx hl' hz, glue_inv hy hx hl' hz⟩⟩

/-- The measures of the open arcs correspond. -/
theorem glue_measure (i : Option Side) : ((N x i).restrict ((G x i).run '' Ioo 0 1)).map (glue x y) =
      (N y i).restrict ((G y i).run '' Ioo 0 1) ∧
    AEMeasurable (glue x y) ((N x i).restrict ((G x i).run '' Ioo 0 1)) := by
  have hX := arc_all hx i
  have hY := arc_all hy i
  have hT := total_eq hx hy hl i
  have hm : AEMeasurable (glue x y) ((N x i).restrict ((G x i).run '' Ioo 0 1)) :=
    ((glue_cont_arc hx hy hl i).aemeasurable (Lib.N9_8.isClosed_trace _).measurableSet).mono_measure
      (Measure.restrict_mono (image_mono Ioo_subset_Icc_self) le_rfl)
  refine ⟨?_, hm⟩
  rw [← time_run hX, ← time_run hY, ← time_map hX hY hT] at *
  rw [AEMeasurable.map_map_of_aemeasurable hm (cont_run _).measurable.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (cont_run _).measurable.aemeasurable (shift_aem hX hY hT)]
  refine Measure.map_congr ?_
  filter_upwards [time_ae hX] with u hu
  exact glue_run hx hy hl i (Ioo_subset_Icc_self hu)

end

end MoT.S12E1
