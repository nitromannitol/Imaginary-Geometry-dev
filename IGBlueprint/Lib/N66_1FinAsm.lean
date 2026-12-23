import IGBlueprint.Lib.N66_1FinGeo
import IGBlueprint.Lib.N57_2FinPrd
import IGBlueprint.Lib.N29_8FinProc
import IGBlueprint.Lib.N57_2FinCls
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N56_9FinAsm

/-!
# Node 66.1: the assembly

The conditional law given the banks and the mean is a law as in `FibreStep`; its averages over the mean, for fixed banks, are again product laws (`mix`),
and these are the conditional laws given the banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (meas_cov cond_ae cond_fibre cond_tower)

variable {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {X : Curve}

/-- **A mixture of laws with the same product law.** -/
theorem mix {d : Chamber → RoundCell} (hm : ∀ C ∈ Z.disks, Measurable ((d C).coverField K u)) {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {N : Ω → Measure HField} (hN : ∀ᵐ x ∂ρ, coverFields K w u Z d (N x)) {J : Measure HField}
    (hJ : ∀ A, MeasurableSet A → ∫⁻ x, N x A ∂ρ = J A) : coverFields K w u Z d J := by
  have hc : ∀ {A : Set HField} {c : ℝ≥0∞}, MeasurableSet A → (∀ᵐ x ∂ρ, N x A = c) → J A = c := fun hA h => by
    rw [← hJ _ hA, lintegral_congr_ae h]; simp
  have hl : ∀ C ∈ Z.disks, ∀ S, MeasurableSet S → ∀ᵐ x ∂ρ, N x ((d C).coverField K u ⁻¹' S) = (((d C).b.innerWord K).field K) S := fun C hC S hS => by
    filter_upwards [hN] with x hx
    rw [← (hx.1 C hC).2.2, Measure.map_apply (hm C hC) hS]
  obtain ⟨x0, hx0⟩ := hN.exists
  refine ⟨fun C hC => ⟨(hx0.1 C hC).1, (hm C hC).aemeasurable, ?_⟩, ?_⟩
  · ext S hS
    rw [Measure.map_apply (hm C hC) hS]
    exact hc (hm C hC hS) (hl C hC S hS)
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hs
    have hp : ∀ C ∈ S, J ((d C.val).coverField K u ⁻¹' sets C) = (((d C.val).b.innerWord K).field K) (sets C) := fun C hC =>
      hc (hm C.1 C.2 (hs C hC)) (hl C.1 C.2 _ (hs C hC))
    rw [Finset.prod_congr rfl hp]
    refine hc (Finset.measurableSet_biInter _ fun C hC => hm C.1 C.2 (hs C hC)) ?_
    have ha : ∀ᵐ x ∂ρ, ∀ C : Z.disks, C ∈ S → N x ((d C.val).coverField K u ⁻¹' sets C) = (((d C.val).b.innerWord K).field K) (sets C) := by
      have := (S.finite_toSet).countable
      have h1 : ∀ᵐ x ∂ρ, ∀ C ∈ (S : Set Z.disks), N x ((d C.val).coverField K u ⁻¹' sets C) = (((d C.val).b.innerWord K).field K) (sets C) :=
        (ae_ball_iff this).2 fun C hC => hl C.1 C.2 _ (hs C hC)
      exact h1
    filter_upwards [hN, ha] with x hx hx2
    have h2 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hx.2) S (sets := sets) hs
    rw [h2]
    exact Finset.prod_congr rfl fun C hC => hx2 C hC

/-- **The assembly.** -/
theorem assemble (hU : UniqueStep) (hS : ShapeStep) (hM : MeasStep) (hL : LocalStep) (hC : CellStep) (hR : ReadStep) (hF : FibreStep) (hi : Inputs) : Statement := by
  intro K w u hK hw hu
  have hprob : IsProbabilityMeasure (w.field K) := N15_8Fin.isProb_field K _
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  set P := w.field K with hP
  set Z0 := geometricBanks K w u with hZ0
  have hq : ∀ᵐ g ∂P, joined (fusedAt K w g u) = Z0 g ∧ properShape K w u g (Z0 g) := by
    filter_upwards [hS hi K w u hK hw hu] with g hg
    have h1 : properShape K w u g (Z0 g) := Classical.epsilon_spec ⟨_, hg⟩
    exact ⟨hU K w u g _ _ hu hg h1, h1⟩
  have hZ : AEMeasurable Z0 P := (hM hi K w u hK hw hu).congr (hq.mono fun g h => h.1)
  obtain ⟨T, hT⟩ := hL hi K w u hK hw hu hZ (hq.mono fun g h => h.2)
  have hTm : AEMeasurable T P := hT.green.1
  have hcell : ∀ᵐ g ∂P, ∀ C ∈ (Z0 g).disks, ∃ d : RoundCell, d.coverValid K w u (Z0 g) C := by
    filter_upwards [hC hi K w u hK hw hu, hq] with g h1 h2
    have := h1 (h2.1 ▸ h2.2)
    rwa [h2.1] at this
  have hread : ∀ᵐ g ∂P, ∀ C ∈ (Z0 g).disks, ∀ d : RoundCell, d.coverValid K w u (Z0 g) C → Heights d.b (outF d K u g) := by
    filter_upwards [hR hi K w u hK hw hu, hq] with g h1 h2
    have := h1 (h2.1 ▸ h2.2)
    rwa [h2.1] at this
  have hbp : Nonempty BankPair := ⟨Z0 0⟩
  set Z1 := hZ.mk Z0
  set T1 := hTm.mk T
  have hZ1 : Measurable Z1 := hZ.measurable_mk
  have hT1 : Measurable T1 := hTm.measurable_mk
  have eZ : ∀ᵐ g ∂P, Z0 g = Z1 g := hZ.ae_eq_mk
  have eT : ∀ᵐ g ∂P, T g = T1 g := hTm.ae_eq_mk
  let V : HField → BankPair × HField := fun g => (Z1 g, T1 g)
  have hV : Measurable V := hZ1.prodMk hT1
  let κ : BankPair → Measure HField := fun z => condDistrib (id : HField → HField) Z1 P z
  let ν : HField → Measure HField := fun g => condDistrib (id : HField → HField) V P (V g)
  have hout : Measurable (centeredOut (dual K)) := N56_9Fin.meas_out _
  -- the characters on the fibres
  have hchar : ∀ᵐ g ∂P, ∀ φ : HTest, ∫ h, cis (centeredOut (dual K) h φ) ∂ν g = charGaussian (T g φ) (greenCov (H \ trc u (Z0 g)) φ φ) := by
    have hopen : ∀ᵐ g ∂P, IsOpen (H \ trc u (Z0 g)) ∧ H \ trc u (Z0 g) ⊆ points hWin := by
      filter_upwards [hq] with g hg using ⟨off_open hu hg.2.2.2.2.2, sdiff_subset⟩
    let κo : BankPair × HField → Measure HField := fun x => (condDistrib (id : HField → HField) V P x).map (centeredOut (dual K))
    have hκo : Measurable κo := (Measure.measurable_map _ hout).comp (condDistrib (id : HField → HField) V P).measurable
    have hV0 : AEMeasurable (fun g => (Z0 g, T g)) P := hZ.prodMk hTm
    have eV : (fun g => (Z0 g, T g)) =ᵐ[P] V := by
      filter_upwards [eZ, eT] with g h1 h2
      show (Z0 g, T g) = (Z1 g, T1 g); rw [h1, h2]
    have hG : Given P (fun g => (Z0 g, T g)) (centeredOut (dual K)) κo := by
      refine ⟨hV0, hout.aemeasurable, hκo.aemeasurable, ae_of_all _ fun x => (Measure.isProbabilityMeasure_map_iff hout.aemeasurable).2 inferInstance, fun A B hA hB => ?_⟩
      have e1 : ((fun g => (Z0 g, T g)) ⁻¹' A : Set HField) =ᵐ[P] V ⁻¹' A := by
        filter_upwards [eV] with g h
        refine propext ?_
        show (Z0 g, T g) ∈ A ↔ V g ∈ A
        rw [show (Z0 g, T g) = V g from h]
      have e2 : ({g | (Z0 g, T g) ∈ A ∧ centeredOut (dual K) g ∈ B} : Set HField) =ᵐ[P] V ⁻¹' A ∩ id ⁻¹' (centeredOut (dual K) ⁻¹' B) :=
        e1.inter (ae_eq_refl _)
      rw [measure_congr e2, Measure.restrict_congr_set e1, ← setLIntegral_preimage_condDistrib hV aemeasurable_id (hout hB) hA]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [eV] with g h
      show _ = κo (Z0 g, T g) B
      rw [show (Z0 g, T g) = V g from h, Measure.map_apply hout hB]
    have h1 := N27_3K1.fib_char (U := hWin) N29_8Fin.adm hG hopen hT.green
    filter_upwards [h1, eV] with g h2 h3 φ
    have h4 := h2 φ
    rw [show (Z0 g, T g) = V g from h3] at h4
    rw [← h4]
    exact (integral_map (μ := ν g) hout.aemeasurable ((show Continuous cis by unfold cis; fun_prop).measurable.comp (LQGMetric.measurable_distOn_apply φ)).aestronglyMeasurable).symm
  -- the law on a fibre
  have hfib : ∀ᵐ g ∂P, ∀ d : Chamber → RoundCell, (∀ C ∈ (Z1 g).disks, (d C).coverValid K w u (Z1 g) C) → coverFields K w u (Z1 g) d (ν g) := by
    filter_upwards [hq, hchar, hT.harm, hT.grows, eZ, cond_ae hV hread, cond_ae hV eZ, cond_fibre hV (P := P)] with g a1 a2 a3 a4 a5 a6 a7 a8 d hd
    rw [← a5] at hd ⊢
    refine hF K w u hK hu (Z0 g) _ (T g) d (ν g) (by infer_instance) a1.2.2.2.2.2 a3 a4 a2 hd ?_
    filter_upwards [a6, a7, a8] with g' b1 b2 b3 C hC
    have e : Z0 g' = Z0 g := by rw [b2, a5]; exact congrArg Prod.fst b3
    rw [e] at b1
    exact b1 C hC _ (hd C hC)
  have hκm : Measurable κ := (condDistrib (id : HField → HField) Z1 P).measurable
  refine ⟨κ, ⟨hZ, aemeasurable_id, hκm.aemeasurable, ae_of_all _ fun z => by infer_instance, fun A B hA hB => ?_⟩, ?_⟩
  · have e1 : (Z0 ⁻¹' A : Set HField) =ᵐ[P] Z1 ⁻¹' A := by
      filter_upwards [eZ] with g h
      refine propext ?_
      show Z0 g ∈ A ↔ Z1 g ∈ A
      rw [h]
    have e2 : ({g | Z0 g ∈ A ∧ id g ∈ B} : Set HField) =ᵐ[P] Z1 ⁻¹' A ∩ id ⁻¹' B := e1.inter (ae_eq_refl _)
    rw [measure_congr e2, Measure.restrict_congr_set e1, ← setLIntegral_preimage_condDistrib hZ1 aemeasurable_id hB hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [eZ] with g h
    show _ = κ (Z0 g) B
    rw [h]
  · rw [Measure.map_congr hZ.ae_eq_mk]
    refine AeFactor.ae_map_of_ae hZ1 ?_
    have ht := cond_tower (P := P) hV hZ1 (ψ := Prod.fst) (ae_of_all _ fun g => rfl)
    filter_upwards [hq, hcell, eZ, ht, cond_ae hZ1 hfib, cond_fibre hZ1 (P := P)] with g a1 a2 a3 a4 a5 a6
    rw [a3] at a2
    have hnr : Nonempty RoundCell := ⟨⟨fun _ => pole, fun _ _ => 0, ⟨fun _ => 0, ∅⟩⟩⟩
    choose! d hd using a2
    refine ⟨d, mix (ρ := κ (Z1 g)) (N := ν) (fun C hC => ?_) ?_ a4⟩
    · have ho := occ_disk a1.2.2.2.2.2 (a3 ▸ hC)
      exact meas_cov hu (hd C hC) ho.1 ho.2
    · filter_upwards [a5, a6] with g' b1 b2
      have := b1 d (by rw [b2]; exact hd)
      rwa [b2] at this

end IGBlueprint.Lib.N66_1Fin
