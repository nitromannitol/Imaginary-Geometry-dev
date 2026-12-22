import IGBlueprint.Lib.N15_8FinArc
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N4_6RandomEdge
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N17_2Step

/-!
# Node 15.8: continuing a path along another one

`glue (z, x)` is `z` followed by the part of `x` from the end of `z`. It is measurable, it joins `x`
at the end of `z`, and every path which joins `x` is of this form.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- `z` followed by the part of `x` from the end of `z`. -/
def glue (q : Curve × Curve) : Curve := q.1.join (q.2.part (q.2.firstTime {q.1.finish}) 1)

section Meas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem measurable_end : Measurable fun q : Curve × Curve => q.2.firstTime {q.1.finish} := by
  have h1 : Measurable fun q : Curve × Curve => (ContinuousMap.const I q.1.finish : RawCurve) := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    exact (N1_1.measurable_run 1).comp measurable_fst
  have h2 := N4_6RandomEdge.measurable_firstTime_edge.comp (measurable_snd.prodMk h1)
  have h3 : (fun p : Curve × RawCurve => p.1.firstTime (range p.2)) ∘
      (fun q : Curve × Curve => (q.2, (ContinuousMap.const I q.1.finish : RawCurve))) =
        fun q : Curve × Curve => q.2.firstTime {q.1.finish} := by
    funext q
    show q.2.firstTime (range fun _ : I => q.1.finish) = _
    rw [range_const]
  rwa [h3] at h2

theorem measurable_glue : Measurable glue :=
  CurveMeas.measurable_join.comp (measurable_fst.prodMk
    (CurveMeas.measurable_part.comp (measurable_snd.prodMk (measurable_end.prodMk measurable_const))))

end Meas

theorem firstTime_run {x : Curve} (hx : x.Simple) {σ : ℝ} (hσ : σ ∈ I) :
    x.firstTime {x.run σ} = σ := by
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec (c := x) (z := x.run σ) ⟨σ, hσ, rfl⟩
  exact hx h1 hσ h2

theorem simple_ne {c : Curve} (hc : c.Simple) : c.start ≠ c.finish := fun h =>
  zero_ne_one (hc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)

variable {x y z : Curve} {σ τ : ℝ}

/-- **The continuation.** -/
theorem glue_spec (hx : x.Simple) (hz : z.Simple) (hσ : σ ∈ Ioo (0 : ℝ) 1) (hm : x.run σ = z.finish)
    (hoff : ∀ q ∈ z.trace, q ∈ x.run '' Icc σ 1 → q = z.finish) :
    (glue (z, x)).Simple ∧ ∃ τ ∈ Ioo (0 : ℝ) 1, (glue (z, x)).part 0 τ = z ∧
      (glue (z, x)).part τ 1 = x.part σ 1 := by
  have e : glue (z, x) = z.join (x.part σ 1) := by
    show z.join (x.part (x.firstTime {z.finish}) 1) = _
    rw [← hm, firstTime_run hx ⟨hσ.1.le, hσ.2.le⟩]
  have hab : z.finish = (x.part σ 1).start := by rw [N31_6.start_part, hm]
  have hb : (x.part σ 1).Simple := N4_5B.simple_part hx hσ.1.le hσ.2 le_rfl
  have hbt : (x.part σ 1).trace = x.run '' Icc σ 1 := N15_1.trace_part x hσ.1.le hσ.2.le le_rfl
  have hs : (z.join (x.part σ 1)).Simple := N7_3Fin.simple_join hab hz hb fun p hp hp' => by
    rw [← hab]; exact hoff p hp (hbt ▸ hp')
  rw [e]
  obtain ⟨θ, h0, h1, h2, h3⟩ := N1_1J.join_parts hab
    ⟨1, ⟨zero_le_one, le_rfl⟩, fun h => simple_ne hz h.symm⟩ (simple_ne hb)
  exact ⟨hs, θ, ⟨h0, h1⟩, h2, h3⟩

/-- The continuation joins `x` when `z` meets `x` only at its end. -/
theorem glue_joined (hx : x.Simple) (hz : z.Simple) (hσ : σ ∈ Ioo (0 : ℝ) 1) (hm : x.run σ = z.finish)
    (hoff : ∀ q ∈ z.trace, q ∈ x.trace → q = z.finish) :
    (glue (z, x)).Simple ∧ ∃ τ, Joined x (glue (z, x)) σ τ ∧ (glue (z, x)).part 0 τ = z := by
  have hI : Icc σ 1 ⊆ I := Icc_subset_Icc hσ.1.le le_rfl
  obtain ⟨h1, τ, hτ, h2, h3⟩ := glue_spec hx hz hσ hm fun q hq hq' =>
    hoff q hq (image_mono hI hq')
  refine ⟨h1, τ, ⟨hσ, hτ, h3.symm, ?_⟩, h2⟩
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hve⟩
  have h4 : (glue (z, x)).run v ∈ z.trace := by
    have h6 := N15_1.trace_part (glue (z, x)) le_rfl hτ.1.le hτ.2.le
    rw [h2] at h6
    rw [h6]
    exact ⟨v, ⟨hv.1, hv.2.le⟩, rfl⟩
  have h5 := hoff _ h4 (hve ▸ ⟨u, ⟨hu.1, hu.2.le.trans hσ.2.le⟩, rfl⟩)
  rw [hve, ← hm] at h5
  exact absurd (hx ⟨hu.1, hu.2.le.trans hσ.2.le⟩ ⟨hσ.1.le, hσ.2.le⟩ h5) (ne_of_lt hu.2)

/-- **A path which joins `x` is the continuation of its first part.** -/
theorem Joined.eq_glue (h : Joined x y σ τ) (hx : x.Simple) (hy : y.Simple) :
    y = glue (y.part 0 τ, x) := by
  have e1 : (y.part 0 τ).finish = x.run σ := by rw [N31_6.finish_part, h.meet]
  show y = (y.part 0 τ).join (x.part (x.firstTime {(y.part 0 τ).finish}) 1)
  rw [e1, firstTime_run hx ⟨h.s.1.le, h.s.2.le⟩, h.tail]
  exact (N1_1J.join_part y h.t (N1_1.Lc_pos_of_ne (simple_ne hy)) fun he =>
    h.t.2.ne (hy ⟨h.t.1.le, h.t.2.le⟩ ⟨zero_le_one, le_rfl⟩ he)).symm

end IGBlueprint.Lib.N15_8Fin
