import IGBlueprint.Lib.N49_1FinMkv

/-!
# Node 49.1: the strong Markov property of the branch, assembly (`markovStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N36_2Fin.Rad (cw tc tc_eq circ_eq legal_cw)
open IGBlueprint.Lib.RMk (Rec)

variable {K : ℝ} {v : ℂ}

/-- The record of the branch at the stop, and the rest with its field. -/
def Fr (K : ℝ) (v : ℂ) (τ : Radial → ℝ≥0) (g : HField) : Rec := (RT K v g).record (cw v.arg K) (τ (RT K v g))
def Gr (K : ℝ) (v : ℂ) (τ : Radial → ℝ≥0) (g : HField) : DiskPair :=
  ((RT K v g).rest (τ (RT K v g)), (RT K v g).rechart 0 (chi K) 0 (τ (RT K v g)) (diskTargetField K v g))

theorem given_branch (h35 : Open35_3) (hK : 4 < K) (hv : v ∈ H) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (radial K (0 / Real.sqrt K) (cw v.arg K)) Radial.past τ) :
    Given (J K) (Fr K v τ) (Gr K v τ) fun z => diskK K 0 (cq K) z.2.2 := by
  have hK0 : 0 < K := by linarith
  have hα := arg_mem' hv
  have hl : ∀ᵐ r ∂radial K (0 / Real.sqrt K) (cw v.arg K), r.life = ⊤ := by
    obtain ⟨ε, h0, hc⟩ := N35_2Fin.exists_cls (legal_cw hK hα)
    exact (N35_2Fin.ae_good hK0 h0 hc).mono fun r h => h.1.life
  obtain ⟨M, hM⟩ := N35_2Fin.exists_data (N35_2Fin.diskK_spec K 0 (cq K) hK0) (legal_cw hK hα).1 hl
  have h := hM.given τ hτ
  rw [strength_cw hK0] at h
  have hm : Measurable fun g => (RT K v g, diskTargetField K v g) :=
    (measurable_RT hK0 hv).prodMk (N33_1Fin.measurable_diskTargetField K hv)
  have e : diskK K 0 (cq K) (cw v.arg K) = (J K).map fun g => (RT K v g, diskTargetField K v g) := by
    rw [← tc_const hK hα]; exact (pair_law h35 hK hv).2.symm
  rw [e] at h
  exact N27_1Fin.given_pull hm h

theorem RT_hF {y : ℂ} (hy : y ∈ H) (h : DiskField) : RT K y (hF K y h) = IGBlueprint.jointDisk K 0 ((tc K y.arg, cw y.arg K), h) := by
  show IGBlueprint.jointDisk K 0 ((Word.bare.diskConstant K y, Word.bare.circular K y), diskTargetField K y (hF K y h)) = _
  rw [circ_eq, tc_eq hy, dtf_hF K hy]

theorem ext_qs {f f' : Angle} (hf : Continuous f) (hf' : Continuous f') {d : ℝ} (h : ∀ n, f (qs n) = f' (qs n) + d) (t : ℝ≥0) : f t = f' t + d :=
  congrFun (Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) hf (hf'.add continuous_const) (by rintro _ ⟨n, rfl⟩; exact h n)) t

theorem markovStep (h35 : Open35_3) : MarkovStep := fun K hK v hv T hT => by
  have h4 : 4 < K := hK.1
  have hK0 : 0 < K := by linarith
  have hprob : IsProbabilityMeasure (J K) := N15_8Fin.isProb_field K .bare
  obtain ⟨τ, -, hτ, hTe⟩ := exists_stop h35 h4 hv hT
  have hg := given_branch h35 h4 hv hτ
  have hFa := hg.1
  set F' := hFa.mk (Fr K v τ)
  have hF' : Measurable F' := hFa.measurable_mk
  have hFe : Fr K v τ =ᵐ[J K] F' := hFa.ae_eq_mk
  have hg' := N27_1Fin.given_congr hg hFe
  obtain ⟨ε, h0, hgood⟩ := good_ae h35 h4 hv
  have hfine := fineStep h35 K hK v hv
  -- the record at a path
  have hO : ∀ᵐ g ∂J K, F' g ∈ zO K := by
    filter_upwards [hFe, hgood] with g h1 h2
    rw [← h1]
    exact ⟨(h2.1.cut _).ord, _, _, _, _, rfl⟩
  have hread : ∀ᵐ g ∂J K, zW (F' g) = (ct K v g (T g)).W ∧ zV (F' g) = (ct K v g (T g)).V ∧ (F' g).1 = T g ∧
      ob (F' g).2.1 = oneMark (RT K v g) 1 (T g) := by
    filter_upwards [hFe, hTe] with g h1 h2
    rw [← h1, h2]; exact ⟨rfl, rfl, rfl, rfl⟩
  set Sep : Set HField := {g | (ct K v g (T g)).separated}
  have hsep : ∀ᵐ g ∂J K, g ∈ Sep ↔ F' g ∈ zS := by
    filter_upwards [hread] with g h1
    show (ct K v g (T g)).V - (ct K v g (T g)).W ∈ Ioo 0 (2*π) ↔ zV (F' g) - zW (F' g) ∈ Ioo 0 (2*π)
    rw [h1.1, h1.2.1]
  have hSn : NullMeasurableSet Sep (J K) := ⟨F' ⁻¹' zS, hF' meas_zS, hsep.mono fun g h => propext h⟩
  -- the field of the cut
  have hy : ∀ᵐ g ∂J K, g ∈ Sep → (ct K v g (T g)).v ∈ H ∧ (ct K v g (T g)).v = zy (F' g) ∧ (ct K v g (T g)).v.arg = zα (F' g) ∧
      (ct K v g (T g)).field K g = T1 K (F' g, Gr K v τ g) := by
    filter_upwards [hread, hfine, hTe] with g h1 h2 h3 hs
    have hc : Cu (ct K v g (T g)) := h2.cu hv hs
    have e1 : (fullTurn - (ct K v g (T g)).gap) / 2 = zα (F' g) := by
      unfold zα zc; rw [h1.1, h1.2.1]
      show (2*π - ((ct K v g (T g)).V - (ct K v g (T g)).W)) / 2 = _
      ring
    have e2 : (ct K v g (T g)).v = zy (F' g) := by unfold zy; rw [← e1]; rfl
    have hm : zα (F' g) ∈ Ioo 0 π := by
      have h5 : (ct K v g (T g)).gap ∈ Ioo 0 fullTurn := hs
      rw [← e1]; unfold fullTurn at h5 ⊢; constructor <;> linarith [h5.1, h5.2]
    refine ⟨hc.v_mem, e2, by rw [e2]; exact (N36_2Fin.Rad.cis_half hm).2, ?_⟩
    rw [field_hF hc K g]
    show hF K (ct K v g (T g)).v (nf K (2*π - (ct K v g (T g)).V) ((RT K v g).rechart 0 (chi K) 0 (T g) (diskTargetField K v g))) =
      hF K (sn (zy (F' g))) (nf K (2*π - zV (F' g)) ((RT K v g).rechart 0 (chi K) 0 (τ (RT K v g)) (diskTargetField K v g)))
    rw [← e2, sn_eq hc.v_mem, h1.2.1, h3]
  have hker : ∀ᵐ g ∂J K, F' g ∈ zS → (diskK K 0 (cq K) (F' g).2.2).map (fun x => T1 K (F' g, x)) = J K :=
    hO.mono fun g h1 h2 => ker_law h35 h4 h1 h2
  have hT1a : AEMeasurable (fun g => T1 K (F' g, Gr K v τ g)) (J K) := meas_T1.comp_aemeasurable (hF'.aemeasurable.prodMk hg.2.1)
  have hrs : ∀ {p : HField → Prop}, (∀ᵐ g ∂J K, g ∈ Sep → p g) → ∀ᵐ g ∂(J K).restrict Sep, p g := fun h => (ae_restrict_iff'₀ hSn).2 h
  have hfe : (fun g => T1 K (F' g, Gr K v τ g)) =ᵐ[(J K).restrict Sep] fun g => (ct K v g (T g)).field K g :=
    hrs (hy.mono fun g h1 h2 => (h1 h2).2.2.2.symm)
  let R : Rec → ℝ≥0 × (ℝ≥0 → ℝ × ℝ) := fun z => (z.1, ob z.2.1)
  have hR : Measurable R := measurable_fst.prodMk (meas_ob.comp measurable_snd.fst)
  have hRe : ∀ᵐ g ∂J K, R (F' g) = (T g, oneMark (RT K v g) 1 (T g)) := hread.mono fun g h => Prod.ext h.2.2.1 h.2.2.2
  refine ⟨⟨((hR.comp hF').aemeasurable.congr hRe).restrict, hT1a.restrict.congr hfe, aemeasurable_const, ae_of_all _ fun _ => hprob,
    fun A B hA hB => ?_⟩, ?_⟩
  · have hA' : MeasurableSet (R ⁻¹' A ∩ zS) := (hR hA).inter meas_zS
    have k := giv_law hg' hF' meas_T1 hker hA' inter_subset_right hB
    rw [setLIntegral_const]
    have k1 : (J K).restrict Sep {g | (T g, oneMark (RT K v g) 1 (T g)) ∈ A ∧ (ct K v g (T g)).field K g ∈ B} =
        J K {g | F' g ∈ R ⁻¹' A ∩ zS ∧ T1 K (F' g, Gr K v τ g) ∈ B} := by
      rw [Measure.restrict_apply₀' hSn]
      refine measure_congr ?_
      filter_upwards [hy, hsep, hRe] with g h1 h2 h3
      refine propext ?_
      show ((T g, oneMark (RT K v g) 1 (T g)) ∈ A ∧ (ct K v g (T g)).field K g ∈ B) ∧ g ∈ Sep ↔ (R (F' g) ∈ A ∧ F' g ∈ zS) ∧ _
      rw [h3, ← h2]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, c⟩, (h1 c).2.2.2 ▸ b⟩
      · rintro ⟨⟨a, c⟩, b⟩; exact ⟨⟨a, (h1 c).2.2.2.symm ▸ b⟩, c⟩
    have k2 : (J K).restrict Sep ((fun g => (T g, oneMark (RT K v g) 1 (T g))) ⁻¹' A) = J K (F' ⁻¹' (R ⁻¹' A ∩ zS)) := by
      rw [Measure.restrict_apply₀' hSn]
      refine measure_congr ?_
      filter_upwards [hsep, hRe] with g h2 h3
      refine propext ?_
      show (T g, oneMark (RT K v g) 1 (T g)) ∈ A ∧ g ∈ Sep ↔ R (F' g) ∈ A ∧ F' g ∈ zS
      rw [h3, ← h2]
    rw [k1, k2]; exact k
  · refine hrs ?_
    have hQ := giv_ae hg' hF' meas_zS (meas_Qs hK0) (hO.mono fun g h1 h2 => ker_path h4 h1 h2)
    filter_upwards [hQ, hy, hsep, hread, hTe] with g h1 h2 h3 h5 h6 hs
    obtain ⟨a1, a2, a3, a4⟩ := h2 hs
    obtain ⟨q1, q2, q3⟩ := h1 (h3.1 hs)
    have e : RT K (ct K v g (T g)).v ((ct K v g (T g)).field K g) = T2 K (F' g, Gr K v τ g) := by
      rw [a4]
      show RT K _ (hF K (sn (zy (F' g))) (nfm K ((Gr K v τ g).2, zc (F' g)))) = _
      rw [← a2, sn_eq a1, RT_hF a1, a3]; rfl
    show Cts (RT K _ _) ∧ Res _ (RT K _ _) _
    rw [e]
    have ec : zc (F' g) = 2*π - (RT K v g).V 1 (T g) := by unfold zc; rw [h5.2.1]; rfl
    refine ⟨q1, fun t => ?_⟩
    have b1 := ext_qs q1.1 q2.1 (fun n => (q3 n).1) t
    have b2 := ext_qs (q1.2 1) (q2.2 1) (fun n => (q3 n).2) t
    rw [ec] at b1 b2
    rw [h6] at b1 b2 ⊢
    exact ⟨b1, b2⟩

end IGBlueprint.Lib.N49_1Fin
