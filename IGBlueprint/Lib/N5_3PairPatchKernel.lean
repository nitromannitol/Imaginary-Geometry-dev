import IGBlueprint.Lib.N5_3PairSlitRecovery
import IGBlueprint.Lib.N5_3MatchedPairWindow
import IGBlueprint.Lib.N5_3SampledMarked

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- Mapping a conditional experiment and its observation through a measurable
change of observation is the corresponding mapped conditional kernel. -/
theorem compProd_map_observation {X Y Z T : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace T]
    (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Z) [IsMarkovKernel κ]
    (e : X ≃ᵐ Y) {F : X × Z → T} (hF : Measurable F) :
    (μ ⊗ₘ κ).map (fun z => (e z.1,F z)) =
      μ.map e ⊗ₘ ((dependentReadKernel κ F).fst.comap e.symm e.symm.measurable) := by
  let K := (dependentReadKernel κ F).fst
  letI : IsMarkovKernel (dependentReadKernel κ F) := dependentReadKernel_markov κ hF
  have hK (x : X) : K x = (κ x).map (fun z => F (x,z)) := by
    change (dependentReadKernel κ F).fst x = _
    have hFx : Measurable (fun z => (F (x,z),z)) := (hF.prodMk measurable_snd).comp measurable_prodMk_left
    rw [Kernel.fst_apply,dependentReadKernel_apply κ hF,Measure.map_map measurable_fst hFx]
    rfl
  let E : X × Z → Y × T := fun z => (e z.1,F z)
  have hE : Measurable E := (e.measurable.comp measurable_fst).prodMk hF
  ext A hA
  rw [Measure.map_apply hE hA,Measure.compProd_apply (hE hA),Measure.compProd_apply hA]
  let B (y : Y) := (K.comap e.symm e.symm.measurable) y ((Prod.mk y) ⁻¹' A)
  have hB : Measurable B := (K.comap e.symm e.symm.measurable).measurable_kernel_prodMk_left hA
  rw [lintegral_map hB e.measurable]
  refine lintegral_congr fun x => ?_
  change κ x ((Prod.mk x) ⁻¹' (E ⁻¹' A)) = K (e.symm (e x)) ((Prod.mk (e x)) ⁻¹' A)
  have hFx : Measurable (fun z => F (x,z)) := hF.comp measurable_prodMk_left
  rw [e.symm_apply_apply,hK,Measure.map_apply hFx (measurable_prodMk_left hA)]
  rfl

/-- A patch on a fixed observed pair is the restricted field on the
complement, with this domain included as an observed constant. -/
theorem pairPatch_fixed_law {c y : Curve} {P Q : Measure HField}
    (h : P.map (restrictField (pairWindow c y)) = Q.map (restrictField (pairWindow c y))) :
    P.map (fun H => pairPatch (c,y,H)) = Q.map (fun H => pairPatch (c,y,H)) := by
  let W := pairWindow c y
  have hW : W ≤ hWin := by intro z hz; change z ∈ points W at hz; rw [points_pairWindow] at hz; exact hz.1
  let J : Fld W → Patch := fun H => ⟨W,H⟩
  have hJ : Measurable J := by
    apply N2_3.measurable_patch_iff.2
    refine ⟨measurable_const,fun φ => ?_⟩
    by_cases hφ : tsupport φ ⊆ points W
    · simpa only [J,Patch.read,if_pos hφ] using (LQGMetric.measurable_distOn_apply (asTest W φ))
    · simp only [J,Patch.read,if_neg hφ]; exact measurable_const
  change P.map (J ∘ restrictField W) = Q.map (J ∘ restrictField W)
  rw [←Measure.map_map hJ (N25_2.measurable_restrictField hW),
    ←Measure.map_map hJ (N25_2.measurable_restrictField hW),h]

/-- The two actual sampling orders have identical laws of the observed
pair and the entire complementary field patch, hence identical full laws. -/
theorem sampled_full_law {k d : ℝ} (hk : ordinary k) (hd : 0 < d) {w v : Word}
    (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    {F G : Curve × HField → Curve} (hF : Measurable F) (hG : Measurable G)
    (hFg : Given (paired k w) Prod.fst F (holderDraw k v .right (d/lam k-2)))
    (hGg : Given (paired k v) Prod.fst G (holderDraw k w .left (d/lam k-2)))
    (hFb : ReadsBranches k d (d/lam k-2) w .right F)
    (hGb : ReadsBranches k (-d) (d/lam k-2) v .left G)
    (hpair : (paired k w).map (fun z => (z.1,F z)) = (paired k v).map (fun z => (G z,z.1))) :
    (paired k w).map (fun z => (z.1,F z,z.2)) =
      (paired k v).map (fun z => (G z,z.1,shift z.2 d)) := by
  let b := d/lam k-2
  have hlam := lam_pos hk.1
  have hb : -2 < b := by dsimp [b]; linarith [div_pos hd hlam]
  have hsepR : Side.right.sign*lam k-d = -Side.right.sign*lam k*(1+b) := by
    change 1*lam k-d = -(1:ℝ)*lam k*(1+(d/lam k-2))
    field_simp [hlam.ne']; ring
  have hsepL : Side.left.sign*lam k-(-d) = -Side.left.sign*lam k*(1+b) := by
    change (-1)*lam k-(-d) = -(-1:ℝ)*lam k*(1+(d/lam k-2))
    field_simp [hlam.ne']; ring
  have hrev : DiffBy k (-d) v w := by intro x hx; have hh := h x (by rwa [union_comm]); linarith
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hv.1
  obtain ⟨P,hP,hPL,hPA⟩ := sampled_marked_condition hk hw hv h hb hsepR hF hFg hFb
  obtain ⟨Q,hQ,hQL,hQA⟩ := sampled_marked_condition hk hv hw hrev hb hsepL hG hGg hGb
  letI := hP
  letI := hQ
  let μ := (paired k w).map (fun z => (z.1,F z))
  let ν := (paired k v).map (fun z => (z.1,G z))
  let e : (Curve × Curve) ≃ᵐ (Curve × Curve) := MeasurableEquiv.prodComm
  have hνμ : ν.map e = μ := by
    change ((paired k v).map (fun z => (z.1,G z))).map e = μ
    rw [Measure.map_map e.measurable (measurable_fst.prodMk hG)]
    exact hpair.symm
  have hQA' : ∀ᵐ z ∂μ, (z.2.Simple ∧ halfChord z.2) ∧ SideThin .left z.2 ∧
      Pasted z.2 z.1 .left ∧ MarkedCondition k (-d) b hk.1 v .left Q (z.2,z.1) := by
    rw [←hνμ]
    apply AeFactor.ae_map_of_ae e.measurable
    exact hQA
  let A : (Curve × Curve) × HField → Patch := fun z => pairPatch (z.1.1,z.1.2,z.2)
  let B : (Curve × Curve) × HField → Patch := fun z => pairPatch (z.1.2,z.1.1,shift z.2 d)
  have hmS : Measurable (fun H : HField => shift H d) := N25_2.measurable_add_fld _
  have hA : Measurable A := measurable_pairPatch.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hB : Measurable B := measurable_pairPatch.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk (hmS.comp measurable_snd)))
  let K := (dependentReadKernel P A).fst
  let L := (dependentReadKernel Q B).fst.comap e.symm e.symm.measurable
  letI : IsMarkovKernel (dependentReadKernel P A) := dependentReadKernel_markov P hA
  letI : IsMarkovKernel (dependentReadKernel Q B) := dependentReadKernel_markov Q hB
  have hK (z : Curve × Curve) : K z = (P z).map (fun H => A (z,H)) := by
    change (dependentReadKernel P A).fst z = _
    have hFz : Measurable (fun H => (A (z,H),H)) := (hA.prodMk measurable_snd).comp measurable_prodMk_left
    rw [Kernel.fst_apply,dependentReadKernel_apply P hA,Measure.map_map measurable_fst hFz]
    rfl
  have hL (z : Curve × Curve) : L z = (Q (e.symm z)).map (fun H => B (e.symm z,H)) := by
    change ((dependentReadKernel Q B).fst.comap e.symm e.symm.measurable) z = _
    have hFz : Measurable (fun H => (B (e.symm z,H),H)) := (hB.prodMk measurable_snd).comp measurable_prodMk_left
    rw [Kernel.comap_apply,Kernel.fst_apply,dependentReadKernel_apply Q hB,Measure.map_map measurable_fst hFz]
    rfl
  have hKL : K =ᵐ[μ] L := by
    filter_upwards [hPA,hQA'] with z hp hq
    obtain ⟨hc,hm,hcy,hMP⟩ := hp
    obtain ⟨hy,hn,hyc,hMQ⟩ := hq
    obtain ⟨hIP,hWP⟩ := cell_law_of_markedCondition hw hv h hb hc hcy hMP
    obtain ⟨hIQ,hWQ⟩ := cell_law_of_markedCondition hv hw hrev hb hy hyc hMQ
    have hWindow := matched_pairWindow_law hk.1 hw hv h hb hc hy hm hn hcy hyc hIP hIQ hWP hWQ
    have hPatch := pairPatch_fixed_law hWindow
    rw [hK,hL]
    let patch : HField → Patch := fun H => A (z,H)
    have hpM : Measurable patch := hA.comp measurable_prodMk_left
    change (P z).map patch = ((Q (z.2,z.1)).map (fun H => shift H d)).map patch at hPatch
    rw [Measure.map_map hpM hmS] at hPatch
    exact hPatch
  have hComp := Measure.compProd_congr hKL
  have hleft : (μ ⊗ₘ P).map (fun z => (z.1,A z)) = μ ⊗ₘ K := by
    have hh := compProd_map_observation μ P (MeasurableEquiv.refl (Curve × Curve)) hA
    change _ = μ.map id ⊗ₘ K.comap id measurable_id at hh
    rwa [Measure.map_id,Kernel.comap_id] at hh
  have hright : (ν ⊗ₘ Q).map (fun z => (e z.1,B z)) = μ ⊗ₘ L := by
    rw [←hνμ]
    exact compProd_map_observation ν Q e hB
  have hPatchPair := hleft.trans (hComp.trans hright.symm)
  let AR : (Curve × Curve) × HField → (Curve × Curve) × Patch := fun z => (z.1,A z)
  let BR : (Curve × Curve) × HField → (Curve × Curve) × Patch := fun z => (e z.1,B z)
  let FP : Curve × HField → (Curve × Curve) × HField := fun z => ((z.1,F z),z.2)
  let GP : Curve × HField → (Curve × Curve) × HField := fun z => ((z.1,G z),z.2)
  have hmAR : Measurable AR := measurable_fst.prodMk hA
  have hmBR : Measurable BR := (e.measurable.comp measurable_fst).prodMk hB
  have hmFP : Measurable FP := (measurable_fst.prodMk hF).prodMk measurable_snd
  have hmGP : Measurable GP := (measurable_fst.prodMk hG).prodMk measurable_snd
  change (μ ⊗ₘ P).map AR = (ν ⊗ₘ Q).map BR at hPatchPair
  rw [←hPL,←hQL,Measure.map_map hmAR hmFP,Measure.map_map hmBR hmGP] at hPatchPair
  let assoc : ((Curve × Curve) × Patch) ≃ᵐ (Curve × Curve × Patch) := MeasurableEquiv.prodAssoc
  have hPatchTriple := congrArg (fun M : Measure ((Curve × Curve) × Patch) => M.map assoc) hPatchPair
  rw [Measure.map_map assoc.measurable (hmAR.comp hmFP),Measure.map_map assoc.measurable (hmBR.comp hmGP)] at hPatchTriple
  obtain ⟨hSupportP,hSupportQ⟩ := sampled_slit_support hk hw hv h hF hG hpair
  apply full_law_of_pairPatch (s := 1/8) (by norm_num) (by norm_num) hSupportP hSupportQ
  have hM : Measurable (fun z : Curve × Curve × HField => (z.1,z.2.1,pairPatch z)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_pairPatch)
  have hF' : Measurable (fun z : Curve × HField => (z.1,F z,z.2)) :=
    measurable_fst.prodMk (hF.prodMk measurable_snd)
  have hG' : Measurable (fun z : Curve × HField => (G z,z.1,shift z.2 d)) :=
    hG.prodMk (measurable_fst.prodMk (hmS.comp measurable_snd))
  rw [Measure.map_map hM hF',Measure.map_map hM hG']
  exact hPatchTriple

end IGBlueprint.Lib.N5_3
