import MoT.S12E1H

/-!
# 12-E1, part I: the map on the real line, in the real coordinate
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0
open IGBlueprint.Lib.N5_3Fin (shore shore_cases)
open scoped ENNReal

namespace MoT.S12E1

variable {γ : ℝ} {R R' : Measure ℂ → HField} {x y : Weld} {s : Side}

/-- The map of the arcs on the real line. -/
def rho (x y : Weld) (a : ℝ) : ℝ := (value (glue x y (realPt a))).re

/-- The length on the ray, by times and by distances. -/
theorem ray_len (hx : Weldable γ R x) {v b : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ s.sign * b)
    (e : (rayCurve s).run v = realPt b) : len (N x (some s)) (G x (some s)) v = x.ray (raySet s (Ioc 0 |b|)) := by
  have hs : ∀ a : ℝ, |s.sign * a| = |a| := fun a => by rw [abs_mul, Lib.N14_1.abs_sign, one_mul]
  have hss : ∀ a : ℝ, s.sign * (s.sign * a) = a := fun a => by cases s <;> simp [Side.sign]
  have hle : x.ray (raySet s (Ioc 0 |b|)) ≤ x.ray (raySet s (Ioo 0 |b|)) := by
    refine (measure_mono (t := raySet s (Ioo 0 |b|) ∪ {b}) ?_).trans
      ((measure_union_le _ _).trans (by rw [ray_atom hx, add_zero]))
    rintro _ ⟨r, hr, rfl⟩
    rcases hr.2.eq_or_lt with h | h
    · refine Or.inr ?_
      show s.sign * r = b
      rw [h, S12G.abs_side hb, hss]
    · exact Or.inl ⟨r, ⟨hr.1, h⟩, rfl⟩
  rw [len, N_ray]
  refine Eq.trans (congrArg _ ?_) (le_antisymm (measure_mono (image_mono Ioo_subset_Ioc_self)) hle)
  ext a; constructor
  · rintro ⟨u, hu, e'⟩
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le.trans hv.2⟩
    obtain ⟨a', ha', e''⟩ : (rayCurve s).run u ∈ s.physicalRay :=
      ray_open s ▸ mem_image_of_mem _ ⟨hu.1, hu.2.trans_le hv.2⟩
    obtain rfl : a' = a := Lib.N4_5D.realPt_inj (e''.trans e')
    have h0 : 0 < s.sign * a' := ha'
    have h1 := ray_height s hu' hv hu.2
    simp only [Function.comp_apply, ← e'', e] at h1
    exact ⟨s.sign * a', ⟨h0, S12G.abs_side h0.le ▸ S12G.height_iff.1 h1⟩, hss a'⟩
  · rintro ⟨r, hr, rfl⟩
    have h0 : 0 < s.sign * (s.sign * r) := by rw [hss]; exact hr.1
    obtain ⟨u, hu, e'⟩ : realPt (s.sign * r) ∈ (rayCurve s).run '' Ioo 0 1 := by
      rw [ray_open]; exact ⟨_, h0, rfl⟩
    refine ⟨u, ⟨hu.1, ((ray_height s).lt_iff_lt (Ioo_subset_Icc_self hu) hv).1 ?_⟩, e'⟩
    simp only [Function.comp_apply, e, e']
    exact S12G.height_iff.2 (by rw [hs, abs_of_pos hr.1]; exact hr.2)

section

variable (hx : Weldable γ R x) (hy : Weldable γ R' y) (hl : ∀ s, ∃ J P Q, Lists γ x y s J P Q)
include hx hy hl

/-- A real point: its time, the time of its image, and the image. -/
theorem rho_spec {a : ℝ} (ha : 0 ≤ s.sign * a) : ∃ u ∈ Icc (0 : ℝ) 1, (rayCurve s).run u = realPt a ∧
    glue x y (realPt a) = realPt (rho x y a) ∧ (rayCurve s).run (sh x y (some s) u) = realPt (rho x y a) ∧
    0 ≤ s.sign * rho x y a := by
  obtain ⟨u, hu, e⟩ := ray_time (S12G.ray_shore ha)
  have h1 := glue_run hx hy hl (some s) hu
  rw [show (G x (some s)).run u = realPt a from e] at h1
  have hu' := sh_mem hx hy hl (some s) hu
  have h2 : (rayCurve s).run (sh x y (some s) u) ∈ shore s := ray_mem_shore s hu'
  rcases shore_cases h2 with h | ⟨b, hb, h⟩
  · exfalso
    have h3 : sh x y (some s) u = 1 := ray_simple s hu' ⟨zero_le_one, le_rfl⟩ (h.trans (ray_one s).symm)
    rw [← sh_one hx hy hl (some s)] at h3
    have h4 := (sh_mono hx hy hl (some s)).injOn hu ⟨zero_le_one, le_rfl⟩ h3
    rw [h4, ray_one] at e
    exact OnePoint.coe_ne_infty _ e.symm
  · have h3 : glue x y (realPt a) = realPt b := h1.trans h
    have h4 : rho x y a = b := by unfold rho; rw [h3]; simp [realPt, value, pt]
    rw [h4]
    exact ⟨u, hu, e, h3, h, hb⟩

theorem rho_glue (a : ℝ) : glue x y (realPt a) = realPt (rho x y a) := by
  rcases le_total 0 a with h | h
  · obtain ⟨-, -, -, h1, -⟩ := rho_spec (s := .right) hx hy hl (a := a) (by simpa [Side.sign] using h)
    exact h1
  · obtain ⟨-, -, -, h1, -⟩ := rho_spec (s := .left) hx hy hl (a := a) (by simpa [Side.sign] using h)
    exact h1

theorem glue_zero : glue x y (pt 0) = pt 0 := by
  have h := glue_run hx hy hl (some .left) (u := 0) ⟨le_rfl, zero_le_one⟩
  rw [sh_zero hx hy hl] at h
  rwa [show (G x (some .left)).run 0 = pt 0 from ray_zero _, show (G y (some .left)).run 0 = pt 0 from ray_zero _] at h

theorem glue_top : glue x y pole = pole := by
  have h := glue_run hx hy hl (some .left) (u := 1) ⟨zero_le_one, le_rfl⟩
  rw [sh_one hx hy hl] at h
  rwa [show (G x (some .left)).run 1 = pole from ray_one _, show (G y (some .left)).run 1 = pole from ray_one _] at h

theorem rho_zero : rho x y 0 = 0 := by
  have hz : realPt 0 = pt 0 := by simp [realPt]
  have h := rho_glue hx hy hl 0
  rw [hz, glue_zero hx hy hl, ← hz] at h
  exact (Lib.N4_5D.realPt_inj h).symm

theorem rho_abs {a b : ℝ} (ha : 0 ≤ s.sign * a) (hb : 0 ≤ s.sign * b) (h : s.sign * a < s.sign * b) :
    s.sign * rho x y a < s.sign * rho x y b := by
  obtain ⟨u, hu, e, -, e', hr⟩ := rho_spec hx hy hl ha
  obtain ⟨v, hv, f, -, f', hr'⟩ := rho_spec hx hy hl hb
  rw [← S12G.height_side ha hb, ← e, ← f] at h
  have h1 := ((ray_height s).lt_iff_lt hu hv).1 h
  have h2 := sh_mono hx hy hl (some s) hu hv h1
  have h3 := ray_height s (sh_mem hx hy hl (some s) hu) (sh_mem hx hy hl (some s) hv) h2
  simp only [Function.comp_apply, e', f'] at h3
  exact (S12G.height_side hr hr').1 h3

theorem rho_mono : StrictMono (rho x y) := by
  have h0 := rho_zero hx hy hl
  have hr : ∀ {a b : ℝ}, 0 ≤ a → a < b → rho x y a < rho x y b := fun {a b} ha hab => by
    have := rho_abs (s := .right) hx hy hl (a := a) (b := b) (by simpa [Side.sign] using ha)
      (by simpa [Side.sign] using ha.trans hab.le) (by simpa [Side.sign] using hab)
    simpa [Side.sign] using this
  have hl' : ∀ {a b : ℝ}, b ≤ 0 → a < b → rho x y a < rho x y b := fun {a b} hb hab => by
    have := rho_abs (s := .left) hx hy hl (a := b) (b := a) (by simpa [Side.sign] using hb)
      (by simpa [Side.sign] using hab.le.trans hb) (by simpa [Side.sign] using hab)
    simpa [Side.sign] using this
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · exact hr ha hab
  rcases le_or_gt b 0 with hb | hb
  · exact hl' hb hab
  · calc rho x y a < rho x y 0 := hl' le_rfl ha
      _ < rho x y b := hr le_rfl hb

theorem rho_onto : Function.Surjective (rho x y) := by
  intro b
  obtain ⟨s, hb⟩ : ∃ s : Side, 0 ≤ s.sign * b := by
    rcases le_total 0 b with h | h
    · exact ⟨.right, by simpa [Side.sign] using h⟩
    · exact ⟨.left, by simpa [Side.sign] using h⟩
  obtain ⟨v, hv, e⟩ := ray_time (S12G.ray_shore hb)
  obtain ⟨u, hu, rfl⟩ : v ∈ sh x y (some s) '' Icc 0 1 := by
    have := shift_onto (arc_all hx (some s)) (arc_all hy (some s)) (total_eq hx hy hl (some s))
    exact this.symm ▸ hv
  rcases shore_cases (ray_mem_shore s hu) with h | ⟨a, ha, h⟩
  · have h1 : u = 1 := ray_simple s hu ⟨zero_le_one, le_rfl⟩ (h.trans (ray_one s).symm)
    rw [h1, sh_one hx hy hl, ray_one] at e
    exact absurd e.symm (OnePoint.coe_ne_infty _)
  · refine ⟨a, ?_⟩
    have h1 := glue_run hx hy hl (some s) hu
    rw [show (G x (some s)).run u = realPt a from h, rho_glue hx hy hl] at h1
    exact Lib.N4_5D.realPt_inj (h1.trans e)

theorem rho_ray (s : Side) {a : ℝ} (ha : 0 ≤ a) :
    y.ray (raySet s (Ioc 0 |rho x y (s.sign * a)|)) = x.ray (raySet s (Ioc 0 a)) := by
  have h0 : 0 ≤ s.sign * (s.sign * a) := by
    rw [show s.sign * (s.sign * a) = a by cases s <;> simp [Side.sign]]; exact ha
  obtain ⟨u, hu, e, -, e', hr⟩ := rho_spec hx hy hl h0
  rw [← ray_len hy (sh_mem hx hy hl (some s) hu) hr e']
  have h1 := (shift_spec (arc_all hx (some s)) (arc_all hy (some s)) (total_eq hx hy hl (some s)) hu).2
  refine h1.trans ((ray_len hx hu h0 e).trans ?_)
  rw [abs_mul, Lib.N14_1.abs_sign, one_mul, abs_of_nonneg ha]

/-- The measures on the real line correspond. -/
theorem rho_map : x.ray.map (rho x y) = y.ray := by
  have hc : Continuous (rho x y) := (rho_mono hx hy hl).monotone.continuous_of_surjective (rho_onto hx hy hl)
  have hray : ∀ s : Side, MeasurableSet s.ray := fun s => (Lib.N3_2.ray_open s).measurableSet
  -- a set of reals, cut into its parts on the two rays
  have cut : ∀ {R : Measure ℂ → HField} {x : Weld}, Weldable γ R x → ∀ {A : Set ℝ}, MeasurableSet A →
      x.ray A = x.ray (A ∩ Side.left.ray) + x.ray (A ∩ Side.right.ray) := by
    intro R x hx A hA
    have hd : Disjoint (A ∩ Side.left.ray) (A ∩ Side.right.ray) := by
      refine disjoint_left.2 fun a h h' => ?_
      have h1 : 0 < Side.left.sign * a := h.2
      have h2 : 0 < Side.right.sign * a := h'.2
      simp only [Side.sign] at h1 h2; linarith
    rw [← measure_union hd (hA.inter (hray _))]
    refine le_antisymm ?_ (measure_mono (union_subset inter_subset_left inter_subset_left))
    refine (measure_mono (t := (A ∩ Side.left.ray ∪ A ∩ Side.right.ray) ∪ {0}) fun a ha => ?_).trans
      ((measure_union_le _ _).trans (by rw [ray_atom hx, add_zero]))
    rcases lt_trichotomy a 0 with h | h | h
    · exact Or.inl (Or.inl ⟨ha, show 0 < Side.left.sign * a by simpa [Side.sign] using h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨ha, show 0 < Side.right.sign * a by simpa [Side.sign] using h⟩)
  have part : ∀ (s : Side) {B : Set ℝ}, MeasurableSet B →
      x.ray (rho x y ⁻¹' B ∩ s.ray) = y.ray (B ∩ s.ray) := by
    intro s B hB
    have hB' : MeasurableSet (realPt '' B) := emb_real.measurableSet_image' hB
    have inj : Function.Injective realPt := emb_real.injective
    have pre : ∀ A : Set ℝ, realPt ⁻¹' (realPt '' A ∩ s.physicalRay) = A ∩ s.ray := fun A => by
      rw [Side.physicalRay, ← image_inter inj, preimage_image_eq _ inj]
    have ho : ∀ z : Weld, (G z (some s)).run '' Ioo 0 1 = s.physicalRay := fun _ => ray_open s
    obtain ⟨h1, h2⟩ := glue_measure hx hy hl (some s)
    have h3 := congrArg (fun m : Measure Sph => m (realPt '' B)) h1
    rw [Measure.map_apply_of_aemeasurable h2 hB', Measure.restrict_apply hB', ho y, N_ray, pre] at h3
    rw [← h3, ho x, Measure.restrict_apply₀' ?_, N_ray]
    · congr 1
      ext a
      constructor
      · rintro ⟨ha, hs⟩
        exact ⟨⟨_, ha, (rho_glue hx hy hl a).symm⟩, a, hs, rfl⟩
      · rintro ⟨⟨b, hb, e⟩, a', hs, e'⟩
        obtain rfl : a' = a := inj e'
        rw [rho_glue hx hy hl] at e
        exact ⟨show rho x y a' ∈ B from inj e ▸ hb, hs⟩
    · exact (emb_real.measurableSet_image' (hray s)).nullMeasurableSet
  ext B hB
  rw [Measure.map_apply hc.measurable hB, cut hx (hc.measurable hB), cut hy hB, part _ hB, part _ hB]

end

end MoT.S12E1
