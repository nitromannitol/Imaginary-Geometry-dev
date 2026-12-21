import IGBlueprint.Lib.N62_4LocalDiskInverse
import IGBlueprint.Lib.N62_4SymmetricUpper
import IGBlueprint.Lib.N62_4ExteriorDerivative

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)

/-- The transition between two normalized exchanged end germs has a
symmetric injective analytic germ and a positively grounded exterior
derivative. Both inverse and forward maps preserve the upper side. -/
theorem exists_germ_transition {F G : ℂ → ℂ} {r : ℝ} (hr : 0<r)
    (hFd : DifferentiableOn ℂ F (ball 0 r)) (hGd : DifferentiableOn ℂ G (ball 0 r))
    (hF0 : F 0=0) (hG0 : G 0=0) (hFp : 0<deriv F 0) (hGp : 0<deriv G 0)
    (hFs : ∀ z∈ball (0:ℂ) r,F (conj z)=conj (F z))
    (hGs : ∀ z∈ball (0:ℂ) r,G (conj z)=conj (G z)) :
    ∃ a>0,a<r ∧ ∃ b>0,∃ I T : ℂ→ℂ,
      InjOn F (ball 0 a) ∧ DifferentiableOn ℂ I (ball 0 b) ∧
      MapsTo I (ball 0 b) (ball 0 a) ∧ MapsTo I (ball 0 b∩H) H ∧
      MapsTo I (ball 0 b∩Hbar) Hbar ∧ EqOn (F∘I) id (ball 0 b) ∧
      DifferentiableOn ℂ T (ball 0 b) ∧ InjOn T (ball 0 b) ∧
      EqOn T (G∘I) (ball 0 b) ∧ T 0=0 ∧
      (∀ z∈ball (0:ℂ) b,T (conj z)=conj (T z)) ∧
      MapsTo T (ball 0 b∩H) H ∧ MapsTo T (ball 0 b∩Hbar) Hbar ∧
      ∀ z:ℂ,z≠0 → -z⁻¹∈ball 0 b →
        DifferentiableAt ℂ (fun z=>-(T (-z⁻¹))⁻¹) z ∧
        0<(deriv (fun z=>-(T (-z⁻¹))⁻¹) z).re := by
  obtain ⟨a,ha,har,b,hb,I,hFi,hId,hIm,hI0,hIp,hIR,hIs⟩ :=
    exists_symmetric_local_inverse hr hFd hF0 hFp hFs
  obtain ⟨c,hc,hcr,d,hd,J,hGi,-,-,-,-,-,-⟩ :=
    exists_symmetric_local_inverse hr hGd hG0 hGp hGs
  have hInear : ∀ᶠ z in 𝓝 (0:ℂ),I z∈ball 0 c := by
    have h := (hId.continuousOn.continuousAt (ball_mem_nhds _ hb)).tendsto
    rw [hI0] at h
    exact h.eventually (ball_mem_nhds _ hc)
  obtain ⟨ρ,hρ,hρI⟩ := Metric.eventually_nhds_iff.mp hInear
  let e := min b ρ/2
  have he : 0<e := div_pos (lt_min hb hρ) (by norm_num)
  have heb : e<b := by dsimp [e]; linarith [min_le_left b ρ]
  have heρ : e≤ρ := by dsimp [e]; linarith [min_le_right b ρ]
  have hIe : MapsTo I (ball 0 e) (ball 0 c) := fun z hz=>hρI (ball_subset_ball heρ hz)
  let T := G∘I
  have hTd : DifferentiableOn ℂ T (ball 0 e) := (hGd.mono (ball_subset_ball hcr.le)).comp
    (hId.mono (ball_subset_ball heb.le)) hIe
  have hIi : InjOn I (ball 0 b) := by
    intro z hz w hw he
    have h1 := hIR hz
    have h2 := hIR hw
    exact h1.symm.trans ((congrArg F he).trans h2)
  have hTi : InjOn T (ball 0 e) := hGi.comp (hIi.mono (ball_subset_ball heb.le)) hIe
  have hT0 : T 0=0 := by change G (I 0)=0; rw [hI0,hG0]
  have hTp : 0<deriv T 0 := by
    have hG := (hGd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have hI := (hId.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hb))).hasDerivAt
    have h := ((hI0.symm ▸ hG).comp 0 hI).deriv
    rw [hI0] at h
    rw [show T=G∘I from rfl,h]
    exact mul_pos hGp hIp
  have hTs (z : ℂ) (hz : z∈ball (0:ℂ) e) : T (conj z)=conj (T z) := by
    change G (I (conj z))=conj (G (I z))
    rw [hIs z (ball_subset_ball heb.le hz),hGs _ (ball_subset_ball hcr.le (hIe hz))]
  obtain ⟨δ,hδ,hδe,hExt⟩ := exterior_derivative_positive he hTd hT0 hTp
  have hδb := hδe.trans heb
  have hIupper := symmetric_ball_upper hb hId hIi hIp hIs
  have hTupper := symmetric_ball_upper he hTd hTi hTp hTs
  refine ⟨a,ha,har,δ,hδ,I,T,hFi,hId.mono (ball_subset_ball hδb.le),
    hIm.mono_left (ball_subset_ball hδb.le),
    hIupper.1.mono_left (inter_subset_inter_left _ (ball_subset_ball hδb.le)),
    hIupper.2.mono_left (inter_subset_inter_left _ (ball_subset_ball hδb.le)),
    hIR.mono (ball_subset_ball hδb.le),
    hTd.mono (ball_subset_ball hδe.le),hTi.mono (ball_subset_ball hδe.le),
    fun z _=>rfl,hT0,fun z hz=>hTs z (ball_subset_ball hδe.le hz),
    hTupper.1.mono_left (inter_subset_inter_left _ (ball_subset_ball hδe.le)),
    hTupper.2.mono_left (inter_subset_inter_left _ (ball_subset_ball hδe.le)),hExt⟩

end IGBlueprint.Lib.N62_4
