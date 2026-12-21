import IGBlueprint.Lib.N28_2WallReferenceKernel
import IGBlueprint.Lib.N28_2LocalProjectiveKernel

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N22_1 N21_2 N20_0 PlaneTurn

/-- Each compact interior trial level has a universal conditional
kernel, chosen before the larger normalized ambient domain.
On the actual reference cap the full wall code kernel has exactly
these one-level marginals with the literal centered field reads. -/
theorem wall_reference_level_kernels {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {k : ℝ} (hk : flowing k) (c : ℝ)
    (hUnique : ∀ n,∀ S S' : Measure (PlaneRay×PlaneField),
      AbsoluteExitLaw (.flow k 0 0) (exhauster (around (hCap 3) Complex.I) n) S →
      AbsoluteExitLaw (.flow k 0 0) (exhauster (around (hCap 3) Complex.I) n) S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) →
      S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S') :
    let U := around hWin Complex.I
    let C := around (hCap 3) Complex.I
    let V := exhauster C
    let O := fun n=>V (n+1)
    let p := Seed.flow k 0 0
    let μ := maximal p U (fun _=>c)
    let G := fun x : MaxPair U=>moveField (hCap 3) (-Complex.I) 0 x.2
    let R := fun n (g : Fld (hCap 3))=>restrictDist (O n) (moveField C Complex.I 0 g)
    ∃ L : (n : ℕ)→Kernel (Fld (O n)) PlaneCode,∃ _ : ∀ n,IsMarkovKernel (L n),
      (∀ n,Measurable (R n)) ∧
      (∀ n,∀ W m,properData W m → O n≤W → exitWindow (V n) W →
        Given (maximal p W m) Prod.snd (fun x=>encodePlane (Ray.stop W (V n) x.1))
          ((L n).comap (restrictDist (O n)) (measurable_restrictDist _))) ∧
      ∀ K : Kernel (Fld (hCap 3)) (ℕ→PlaneCode),∀ _ : IsMarkovKernel K,
        Given μ G (fun x=>localTrialCode U C x.1) K →
        (∀ n,∀ᵐ g∂μ.map G,(K g).map (fun z=>z n)=L n (R n g)) ∧
        (∀ i j,i≤j→∀ᵐ g∂μ.map G,∀ᵐ z∂K g,z i=trialClip C i j (z j)) := by
  intro U C V O p μ G R
  obtain ⟨hU,hC,hCU,_⟩ := wall_trial_geometry c
  have hp := (ordinary_seed_calibration hk).1
  have hE : Exhausts C V := Classical.epsilon_spec (n22_1 p C (fun _=>0) hp hC).2.1
  have hMax := maximal_reference_law hp hU
  letI : IsProbabilityMeasure μ := hMax.1.1
  have hTop : hWin≠⊤ := by
    intro he
    have : (0:ℂ)∈points hWin := by rw [he];trivial
    simp [hWin,QuantumZipper.H] at this
  have hCTop : hCap 3≠⊤ := by
    intro he
    have : (0:ℂ)∈points (hCap 3) := by rw [he];trivial
    exact (lt_irrefl 0) (by simpa using (mem_of_points_hCap this).1)
  have hCH : hCap 3≤hWin := fun _ hz=>(mem_of_points_hCap hz).1
  have hOV (n : ℕ) : exitWindow (V n) (O n) :=
    ⟨(hE.1 n).1.1,(hE.1 n).1.2.1,(hE.1 n).2⟩
  have hOC (n : ℕ) : O n≤C := subset_closure.trans (hE.1 (n+1)).1.2.2.2
  have hVU (n : ℕ) : exitWindow (V n) U := ⟨(hE.1 n).1.1,(hE.1 n).1.2.1,
    (hE.1 n).1.2.2.1,(hE.1 n).1.2.2.2.trans hCU⟩
  have hL (n : ℕ) := maximal_local_exit_read hh hp (hOV n) (hUnique n)
  choose L hL hRead using hL
  letI (n : ℕ) : IsMarkovKernel (L n) := hL n
  have hRm (n : ℕ) : Measurable (R n) :=
    (measurable_restrictDist _).comp (measurable_moveField_center hCTop Complex.I 0)
  have hMove : (moveField hWin (-Complex.I) 0 : Fld U→Fld hWin)=distPullback (around_translate_bij hTop Complex.I) := by
    funext g
    simpa [N25_2.regular_zero] using moveField_translate_formula hTop Complex.I 0 g
  have hPhysEq : (moveField (hCap 3) (-Complex.I) 0 : Fld U→Fld (hCap 3))=
      (restrictField (hCap 3))∘(moveField hWin (-Complex.I) 0) := by
    funext g
    simpa only [neg_zero] using (restrict_helper_move hTop hCH Complex.I 0 g).symm
  have hMoveM : Measurable (moveField hWin (-Complex.I) 0 : Fld U→Fld hWin) :=
    hMove.symm ▸ measurable_distPullback _
  have hPhys : Measurable (moveField (hCap 3) (-Complex.I) 0 : Fld U→Fld (hCap 3)) :=
    hPhysEq.symm ▸ (N25_2.measurable_restrictField hCH).comp hMoveM
  have hGm : Measurable G := hPhys.comp measurable_snd
  have hFactor (n : ℕ) (g : Fld U) :
      R n (moveField (hCap 3) (-Complex.I) 0 g)=restrictDist (O n) g := by
    change restrictDist (O n) (moveField C Complex.I 0 (moveField (hCap 3) (-Complex.I) 0 g))=_
    rw [show moveField C Complex.I 0 (moveField (hCap 3) (-Complex.I) 0 g)=restrictField C g by
      simpa only [neg_zero] using moveField_center_back hTop hCTop hCH Complex.I 0 g,
      N25_2.restrictField_eq hCU,N25_2.restrictDist_restrictDist (hOC n) hCU]
  refine ⟨L,hL,hRm,fun n W m hW hOW hVW=>(hRead n W m hW hOW hVW).2,?_⟩
  intro K hK hGiven
  letI := hK
  let F := fun x : MaxPair U=>localTrialCode U C x.1
  have hFm : Measurable F := (measurable_localTrialCode U C).comp measurable_fst
  refine ⟨?_,?_⟩
  · intro n
    let Kₙ := (L n).comap (R n) (hRm n)
    have hLocal := (hRead n U (fun _=>c) hU ((hOC n).trans hCU) (hVU n)).2
    have hLocal' : Given μ Prod.snd (fun x=>F x n)
        (fun g=>Kₙ (moveField (hCap 3) (-Complex.I) 0 g)) := by
      have h := RMk.given_congr hLocal EventuallyEq.rfl
        (hMax.2.2.mono fun x hx=>(congrFun (localTrialCode_eq hx) n).symm)
      apply N20_0.given_kernel_congr h (ae_of_all _ fun g=>?_)
      rw [Kernel.comap_apply,Kernel.comap_apply,hFactor n g]
    have hGivenLocal : Given μ G (fun x=>F x n) Kₙ :=
      given_factor_observation measurable_snd _ hPhys Kₙ.measurable (fun _=>inferInstance) hLocal'
    have hGivenK : Given μ G (fun x=>F x n) (K.map (fun z=>z n)) :=
      N20_0.given_kernel_congr (N29_2.given_comp_output hGiven (measurable_pi_apply n))
        (ae_of_all _ fun g=>(Kernel.map_apply K (measurable_pi_apply n) g).symm)
    letI : IsProbabilityMeasure (μ.map G) := Measure.isProbabilityMeasure_map hGm.aemeasurable
    filter_upwards [given_sigmaFinite_kernel_unique hGm ((measurable_pi_apply n).comp hFm)
      (K.map (fun z=>z n)) Kₙ hGivenK hGivenLocal] with g hg
    rwa [Kernel.map_apply K (measurable_pi_apply n),Kernel.comap_apply] at hg
  · have hUE : Exhausts U (exhauster U) :=
      Classical.epsilon_spec (n22_1 p U (fun _=>c) hp hU).2.1
    apply given_projective_consistency hGm hFm K hGiven (trialClip C) (measurable_trialClip C)
    intro i j hij
    filter_upwards [ae_maximal_geometry hp hk.2 hU,hMax.2.2] with x hx hy
    exact localTrialCode_consistent hUE hE hCU hx.1 (fun n=>(hx.2 n).1) hy hij

end IGBlueprint.Lib.N28_2
