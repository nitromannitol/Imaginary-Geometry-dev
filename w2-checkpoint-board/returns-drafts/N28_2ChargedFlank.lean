import IGBlueprint.Lib.N28_2OldCircleClock
import IGBlueprint.Lib.N28_2ActualOpeningEarly
import IGBlueprint.Lib.N29_1OpeningGap

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A charged-side contact in an arbitrarily small real opening
lands at an arbitrarily small positive *oriented* circle angle.
The sign is the actual normalized derivative branch of the chart. -/
theorem opening_charged_angles (w v ρ : ℝ) (z : ℂ) (R b : ℝ)
    (hR : 0<R) (hz : 8*R<z.im) (e : Side) (ε : ℝ) (hε : 0<ε) :
    let o := PlaneTurn.before w v ρ z R b
    ∃ δ>0,∀ t∈e.ray,|t|<δ → ∃ x∈Ioo 0 ε,o.f (t:ℂ)=cis (w+e.sign*x) := by
  intro o
  let θ := fun t : ℝ => (o.lift (t:ℂ)).im-w
  obtain ⟨hmono,hθ0,hbound⟩ := N29_1.opening_real_gap w v ρ z R b hR hz
  obtain ⟨hL,hD⟩ := N29_1.opening_log_specs w v ρ z R b hR hz
  let I := Ioo (-(3*R)) (3*R)
  have hi0 : (0:ℝ)∈I := ⟨by linarith,by linarith⟩
  have hθ : ContinuousOn θ I := (Complex.continuous_im.comp_continuousOn
    (hL.1.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => by
      rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]; exact ht)).sub continuousOn_const
  have hθc : ContinuousAt θ 0 := (hθ 0 hi0).continuousAt (Ioo_mem_nhds hi0.1 hi0.2)
  obtain ⟨r,hr,hθr⟩ := Metric.continuousAt_iff.1 hθc ε hε
  let δ := min r (3*R)
  refine ⟨δ,lt_min hr (by positivity),?_⟩
  intro t ht htδ
  have htI : t∈I := abs_lt.1 (htδ.trans_le (min_le_right _ _))
  have hθB := hθr (show dist t 0<r by rw [Real.dist_eq,sub_zero]; exact htδ.trans_le (min_le_left _ _))
  rw [hθ0,Real.dist_eq,sub_zero] at hθB
  have hsgn : 0<e.sign*θ t := by
    cases e with
    | left =>
      have ht' : t<0 := by simpa [Side.ray,Side.sign] using ht
      have h := hmono htI hi0 ht'
      rw [hθ0] at h
      simpa [Side.sign] using h
    | right =>
      have ht' : 0<t := by simpa [Side.ray,Side.sign] using ht
      have h := hmono hi0 htI ht'
      rw [hθ0] at h
      simpa [Side.sign] using h
  refine ⟨e.sign*θ t,⟨hsgn,?_⟩,?_⟩
  · cases e <;> simp [Side.sign] <;> linarith [(abs_lt.1 hθB).1,(abs_lt.1 hθB).2]
  · have he : e.sign*(e.sign*θ t)=θ t := by cases e <;> ring_nf <;> simp [Side.sign]
    rw [he,show w+θ t=(o.lift (t:ℂ)).im by dsimp [θ]; ring]
    exact (N29_1.opening_real_arguments w v ρ z R b hR hz t htI).2.1

end IGBlueprint.Lib.N28_2
