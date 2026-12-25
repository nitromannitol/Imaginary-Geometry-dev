import IGBlueprint.Lib.G19Disk
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
A conformal map of the half plane onto a set which has an access chart by a circular domain extends to the closed half
plane through the chart: the circular domain is the disc and every boundary point of the half plane has a boundary
point of the disc at which the chart takes the extended value.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.G19

open IGBlueprint

set_option quotPrecheck false in
local notation "U" => {z : ℂ | 0 < z.im}

theorem reach {F : SphereMap} {O A : Set ℂ} {R : ℝ} (hO : circularDomain O)
    (hE : Extended F (pt '' O) (pt '' A)) (hAR : A ⊆ closedBall 0 R) {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hfim : f '' U = A) :
    ∃ fb φ φb : ℂ → ℂ, ContinuousOn fb {z | 0 ≤ z.im} ∧ EqOn fb f U ∧
      InjOn φb {z | 0 ≤ z.im} ∧ (∀ x : ℝ, φb x ∈ frontier O) ∧
      (∀ x : ℝ, fb x = localCoord F (φb x)) ∧
      (∀ x : ℝ, Tendsto φ (𝓝[U] (x : ℂ)) (𝓝[O] (φb x))) ∧ (∀ w ∈ U, localCoord F (φ w) = f w) := by
  have hOo : IsOpen O := by
    obtain ⟨l, a, r, h⟩ := hO
    dsimp only at h
    rw [h.2.2]
    exact isOpen_ball.sdiff (isClosed_iUnion_of_finite fun i => isClosed_closedBall)
  obtain ⟨hFd, hFb, hFc⟩ := plane_chart hOo hE hAR
  set F' := localCoord F with hF'
  have hFi : InjOn F' O := hFb.injOn
  set e := QuantumZipper.CA.univalentOPH hOo hFd hFi with he
  have hfA : ∀ w ∈ U, f w ∈ F' '' O := fun w hw => by
    rw [hFb.image_eq, ← hfim]
    exact mem_image_of_mem f hw
  have hes : ∀ z ∈ O, e.symm (F' z) = z := fun z hz =>
    QuantumZipper.CA.univalentOPH_symm_apply_apply hOo hFd hFi hz
  have hse : ∀ w ∈ F' '' O, F' (e.symm w) = w := fun w hw =>
    QuantumZipper.CA.univalentOPH_apply_symm_apply hOo hFd hFi hw
  set φ : ℂ → ℂ := fun w => e.symm (f w) with hφ
  have hFφ : ∀ w ∈ U, F' (φ w) = f w := fun w hw => hse _ (hfA w hw)
  have hφm : MapsTo φ U O := fun w hw => by
    obtain ⟨z, hz, hze⟩ := hfA w hw
    show e.symm (f w) ∈ O
    rw [← hze, hes z hz]
    exact hz
  have hφd : DifferentiableOn ℂ φ U :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm hOo hFd hFi).comp hfd fun w hw =>
      hfA w hw
  have hφb : BijOn φ U O := by
    refine ⟨hφm, fun a ha b hb hab => hfi ha hb ?_, fun z hz => ?_⟩
    · rw [← hFφ a ha, ← hFφ b hb, hab]
    · have hzA : F' z ∈ f '' U := by
        rw [hfim]
        exact hFb.mapsTo hz
      obtain ⟨w, hw, hwe⟩ := hzA
      refine ⟨w, hw, ?_⟩
      show e.symm (f w) = z
      rw [hwe, hes z hz]
  have hOD : O = IGBlueprint.D := no_holes hO hOo hφd hφb
  have hcl : closure O = closedBall (0:ℂ) 1 := by
    rw [hOD]
    exact closure_ball 0 one_ne_zero
  obtain ⟨φb, hbe, hbc, hbi, hbn, hble⟩ := disk_ext hφd (hOD ▸ hφb)
  have hmaps : MapsTo φb {z : ℂ | 0 ≤ z.im} (closure O) := fun z hz => by
    rw [hcl]
    exact mem_closedBall_zero_iff.2 (hble z hz)
  have hsub : U ⊆ {z : ℂ | 0 ≤ z.im} := fun w (hw : 0 < w.im) => hw.le
  refine ⟨F' ∘ φb, φ, φb, hFc.comp hbc hmaps, fun w hw => ?_, hbi, fun x => ?_,
    fun x => rfl, fun x => ?_, hFφ⟩
  · show F' (φb w) = f w
    rw [hbe hw, hFφ w hw]
  · rw [hOo.frontier_eq, hcl]
    refine ⟨mem_closedBall_zero_iff.2 (hbn x).le, fun h => ?_⟩
    rw [hOD] at h
    exact (mem_ball_zero_iff.1 h).ne (hbn x)
  · have hx : (x:ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
    have h1 : Tendsto φb (𝓝[U] (x:ℂ)) (𝓝 (φb x)) :=
      (hbc x hx).mono_left (nhdsWithin_mono _ hsub)
    have h2 : φb =ᶠ[𝓝[U] (x:ℂ)] φ := eventually_mem_nhdsWithin.mono fun w hw => hbe hw
    refine tendsto_nhdsWithin_iff.2 ⟨h1.congr' h2, ?_⟩
    exact eventually_mem_nhdsWithin.mono fun w hw => hφm hw

end IGBlueprint.Lib.G19
