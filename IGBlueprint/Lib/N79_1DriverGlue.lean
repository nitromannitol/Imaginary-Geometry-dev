import IGBlueprint.Lib.N20_0CausalTrace
import IGBlueprint.Lib.N20_0WindowCover
import IGBlueprint.Lib.N20_0PlaneMeas

/-! Node 79.1: the driver of a stopped generated ray, continued by a generated
radial driver.

`U` is the driver of the generated ray `a` up to the time `t0`, and its exterior
chains are generated at every start time from `t0` on. Then `U` is the driver of a
generated ray, which agrees with `a` up to `t0`.

The tail hypothesis is asked at every start time `s ≥ t0`, not only at `t0`:
passing generation from `t0` to later start times is a restart theorem for radial
chains, which is not proved here. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Glue

open IGBlueprint IGBlueprint.Lib.N20_0 RadSew

/-- Generation of the exterior chains at every start time of a continuous
driver, from a generated ray up to `t0` and the chains started after `t0`. -/
theorem exteriorGenerated_glue {U : ℝ → ℝ} (hU : Continuous U) {t0 : ℝ} {a : PlaneRay}
    (ha : a.generated) (haU : EqOn a.U U (Iic t0))
    (htail : ∀ s, t0 ≤ s → Continuous (radialTip (exteriorDriver U s)) ∧
      ∀ u : ℝ≥0, diskGenerated (exteriorDriver U s) u) :
    exteriorGenerated U := by
  intro t
  rcases le_total t0 t with ht | ht
  · exact htail t ht
  have hgU := exteriorGenerated_of_generated ha
  let W := exteriorDriver U t
  have hW : Continuous W := continuous_exteriorDriver hU t
  let p : ℝ≥0 := (t0 - t).toNNReal
  have hp : (p : ℝ) = t0 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht)
  have hearly : ∀ u ≤ p, cis (W u) = cis (exteriorDriver a.U t u) := by
    intro u hu
    have hu' : (u : ℝ) ≤ t0 - t := hp ▸ NNReal.coe_le_coe.2 hu
    have hm : t + (u : ℝ) ∈ Iic t0 := show t + (u : ℝ) ≤ t0 by linarith
    simp only [W, exteriorDriver]
    rw [haU hm]
  have h1 (u : ℝ≥0) (hu : u ≤ p) : diskGenerated W u :=
    (diskGenerated_prefix_of_cis fun v hv => hearly v (hv.trans hu)).2 ((hgU t).2 u)
  have h1c : ContinuousOn (radialTip W) (Icc 0 p) :=
    ((hgU t).1.continuousOn).congr fun u hu => (radial_geometry_prefix_of_cis hearly u hu.2).2.2.2
  have hsh : shiftW W p = exteriorDriver U t0 := by
    funext u
    simp only [shiftW, W, exteriorDriver, NNReal.coe_add, hp]
    congr 2
    ring
  have h2 : ∀ u : ℝ≥0, diskGenerated (shiftW W p) u := by rw [hsh]; exact (htail t0 le_rfl).2
  have h2c : Continuous (radialTip (shiftW W p)) := by rw [hsh]; exact (htail t0 le_rfl).1
  refine ⟨?_, fun u => ?_⟩
  · refine continuous_iff_continuousAt.2 fun u => ?_
    have hc := continuousOn_tip_add hW (h1 p le_rfl) (ρ := u + 1) (fun v _ => h2 v) h1c h2c.continuousOn
    refine (hc u ⟨zero_le, ?_⟩).continuousAt ?_
    · exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_left zero_le)
    · have hlt : u < p + (u + 1) :=
        (lt_add_one u).trans_le (le_add_of_nonneg_left zero_le)
      refine mem_of_superset (Iio_mem_nhds hlt) fun v hv => ⟨zero_le, le_of_lt hv⟩
  · rcases le_total u p with hu | hu
    · exact h1 u hu
    · have := diskGenerated_add hW (h1 p le_rfl) (ρ := u - p) fun v _ => h2 v
      rwa [add_tsub_cancel_of_le hu] at this

/-- The glued ray: it is generated for every admissible separator, it follows `a`
up to `t0`, and its curve up to `t0` is that of `a`. -/
theorem generated_glue {U : ℝ → ℝ} (hU : Continuous U) {t0 : ℝ} {a : PlaneRay}
    (ha : a.generated) (haU : EqOn a.U U (Iic t0))
    (htail : ∀ s, t0 ≤ s → Continuous (radialTip (exteriorDriver U s)) ∧
      ∀ u : ℝ≥0, diskGenerated (exteriorDriver U s) u)
    {X : ℝ → ℝ} (hX : ∀ t, X t ∈ Icc 0 (2 * π)) :
    (⟨U, X, exteriorTipM U⟩ : PlaneRay).generated ∧
      (∀ t ≤ t0, exteriorTipM U t = a.η t) ∧
      (⟨U, X, exteriorTipM U⟩ : PlaneRay).prefixTo t0 = a.prefixTo t0 := by
  have hη : ∀ t ≤ t0, exteriorTipM U t = a.η t := fun t ht =>
    exteriorTipM_of_prefix ha hU fun r hr => by
      rw [haU (show r ∈ Iic t0 from hr.trans ht)]
  refine ⟨generated_of_exteriorGenerated hU (exteriorGenerated_glue hU ha haU htail) hX, hη, ?_⟩
  have congr : ∀ {f g : ℝ → Sph}, (∀ u ∈ unitInterval, f u = g u) →
      Curve.ofFun f = Curve.ofFun g := by
    intro f g h
    have e : (fun c : RawCurve => ∀ u : unitInterval, c u = f u) =
        (fun c => ∀ u : unitInterval, c u = g u) :=
      funext fun c => propext ⟨fun hc u => (hc u).trans (h u u.2),
        fun hc u => (hc u).trans (h u u.2).symm⟩
    unfold Curve.ofFun
    rw [e]
  unfold PlaneRay.prefixTo
  refine congr fun x hx => ?_
  change (if x ≤ 0 then pt 0 else pt (exteriorTipM U (t0 + Real.log x))) =
    (if x ≤ 0 then pt 0 else pt (a.η (t0 + Real.log x)))
  split_ifs with h0
  · rfl
  · rw [hη _ (by linarith [Real.log_nonpos (le_of_lt (not_le.1 h0)) hx.2])]

/-- The tail hypothesis from the driver read from the time `t0`. -/
theorem tail_of_shifted {U : ℝ → ℝ} {t0 : ℝ}
    (hV : exteriorGenerated (fun u => U (t0 + u))) :
    ∀ s, t0 ≤ s → Continuous (radialTip (exteriorDriver U s)) ∧
      ∀ u : ℝ≥0, diskGenerated (exteriorDriver U s) u := by
  intro s _
  have h : exteriorDriver (fun u => U (t0 + u)) (s - t0) = exteriorDriver U s := by
    funext u
    simp only [exteriorDriver]
    congr 2
    ring
  have := hV (s - t0)
  rwa [h] at this

#print axioms generated_glue
#print axioms tail_of_shifted

end IGBlueprint.Lib.N79_1Glue
