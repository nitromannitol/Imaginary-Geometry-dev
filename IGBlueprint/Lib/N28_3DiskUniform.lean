import IGBlueprint.Lib.N28_3ChartTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open LQGMetric QuantumZipper.CA

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- There is one Borel full-measure event for the absolute disk noise,
on which every valid reciprocal opening has zero limiting noise in its
actual bank tests. The event uses only the two fixed reference charts. -/
theorem exists_uniform_disk_noise_bank_event :
    ∃ E : Set DiskField, MeasurableSet E ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {g : Ω → DiskField}, IsZeroBoundaryGFF dWin g P → ∀ᵐ sample ∂P, g sample ∈ E) ∧
      ∀ g ∈ E, ∀ (w v ρ : ℝ) (z : ℂ) (R x : ℝ)
        (hv : (PlaneTurn.before w v ρ z R x).valid),
        let o := PlaneTurn.before w v ρ z R x
        let ho := opening_full_disk w v ρ z R x (by linarith [hv.2.1,hv.2.2.1])
        let φ := fun n => bankTest (hCap (2*o.R)) (bumpIn o.interval) n
        let Φ := fun n => (⟨(φ n : ℂ → ℝ),(φ n).contDiff,(φ n).hasCompactSupport,
          (φ n).tsupport_subset.trans (fun _ hw => (PlaneTurn.mem_of_points_hCap hw).1)⟩ : HTest)
        Tendsto (fun n => g (confPushTest ho (Φ n))) atTop (𝓝 0) := by
  obtain ⟨E,hEm,hEae,hEgood⟩ := exists_boundary_good_set
  let D := {g : DiskField | ∀ i : Fin 2, distPullback (boundaryAtlas_conformal i) g ∈ E}
  refine ⟨D,?_,?_,?_⟩
  · have he : D = ⋂ i : Fin 2, (distPullback (boundaryAtlas_conformal i)) ⁻¹' E := by
      ext g
      simp [D]
    rw [he]
    exact MeasurableSet.iInter fun i => hEm.preimage (measurable_distPullback (boundaryAtlas_conformal i))
  · intro Ω _ P _ g hg
    change ∀ᵐ sample ∂P, ∀ i : Fin 2, distPullback (boundaryAtlas_conformal i) (g sample) ∈ E
    exact ae_all_iff.2 fun i => hEae (isZeroBoundaryGFF_distPullback (boundaryAtlas_conformal i) hg)
  · intro g hg w v ρ z R x hv o ho φ Φ
    obtain ⟨i,hi⟩ := opening_bank_ne_reference_pole w v ρ z R x hv
    let o₀ := boundaryAtlas i
    have h₀ : 0 < o₀.z.im := by simp [o₀,boundaryAtlas,PlaneTurn.before]
    have hz : 0 < o.z.im := by linarith [hv.2.1,hv.2.2.1]
    let hf₀ := boundaryAtlas_conformal i
    obtain ⟨a,b,c,d,hdet,hm,hBcomp⟩ := opening_chart_change o₀ o h₀ hz hf₀ ho
    let B := realMobius d (-b) (-c) a
    have hdet' : 0 < d*a-(-b)*(-c) := by nlinarith
    have hB : IsConformalBijection B hWin hWin :=
      ⟨fun y hy => (hasDerivAt_realMobius (realMobius_denom_ne_zero hdet' hy)).differentiableAt.differentiableWithinAt,
        bijOn_realMobius_H hdet'⟩
    let g₀ := distPullback hf₀ g
    have hg₀ : g₀ ∈ E := hg i
    have hclear := inverse_mobius_clear_on_bank o₀ o h₀ hz hdet hBcomp hi
    have hψclear : ∀ u ∈ tsupport (bumpIn o.interval), -c*u+a ≠ 0 :=
      fun u hu => hclear u ((BankTest.bump_spec hv).2.2.2.2.1 hu)
    have hlim := mobius_bank_zero_of_boundary_good g₀ (hEgood _ hg₀) hdet hB hv hψclear
    have hcompose : EqOn o.f (o₀.f ∘ B) hWin := by
      intro y hy
      change o.f y = o₀.f (realMobius d (-b) (-c) a y)
      rw [← hBcomp y hy]
      have hyD := ho.2.mapsTo hy
      obtain ⟨u,hu,he⟩ := hf₀.2.surjOn hyD
      rw [← he,(opening_inv_f_inside o₀ h₀ hu).2]
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    change g₀ (confPushTest hB (Φ n)) = g (confPushTest ho (Φ n))
    rw [show g₀ = distPullback hf₀ g from rfl,distPullback_apply,
      ← confPushTest_eq_comp hB hf₀ ho hcompose]

end IGBlueprint.Lib.N28_3
