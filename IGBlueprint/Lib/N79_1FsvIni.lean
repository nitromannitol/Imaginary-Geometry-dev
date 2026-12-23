import IGBlueprint.Lib.N79_1FsvTxt
import IGBlueprint.Lib.N79_1FobNoi

/-!
# Node 79.1, second line: the survey at the time 0

`cut_zero`: at the time 0 nothing of the second line is seen, and the mean is the mean of the word of the gap. Only the law of the field given the record of the stub is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N29_1 (ExteriorRecord)
open IGBlueprint.Lib.N21_1Pair (RadialCode diskWin_admissible points_diskWin encodeRadial measurable_encodeRadial)

variable {p : PairParameters} {v : ℝ}

/-- The path of the word of the gap `x`, held at the time 0. -/
def held (v x : ℝ) : Radial := ⟨fun _ => v, fun i _ => if i = 0 then v else if i = 1 then v + x else if i = 2 then v else 0, ⊤⟩

theorem measurable_held (v : ℝ) : Measurable (held v) := by
  refine measurable_comap_iff.2 ?_
  refine measurable_const.prodMk (Measurable.prodMk ?_ (measurable_const.prodMk ?_))
  · refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun s => ?_
    show Measurable fun x : ℝ => if i = 0 then v else if i = 1 then v + x else if i = 2 then v else 0
    split_ifs
    · exact measurable_const
    · exact measurable_const.add measurable_id
    · exact measurable_const
    · exact measurable_const
  · have h : (fun x : ℝ => decide (Continuous (held v x).W ∧ ∀ i, Continuous ((held v x).V i))) = fun _ => true := by
      funext x
      exact decide_eq_true ⟨continuous_const, fun _ => continuous_const⟩
    show Measurable fun x : ℝ => decide (Continuous (held v x).W ∧ ∀ i, Continuous ((held v x).V i))
    rw [h]; exact measurable_const

theorem stp_zero {r : Radial} {x α β : ℝ} (h : Marked r (forceWord (v + x) v α β)) : stp 0 r = held v x := by
  obtain ⟨h1, -, h3, h4⟩ := h
  have hV : ∀ i : Fin 3, r.V i.val 0 = (forceWord (v + x) v α β).v i := fun i => by
    have h5 := ((h4 0).2.2 i).2
    rw [h5]
    show _ + cotInt _ 0 = _
    unfold cotInt
    rw [NNReal.coe_zero, intervalIntegral.integral_same, add_zero]
  have hm : ∀ s : ℝ≥0, min 0 s = 0 := fun s => min_eq_left (zero_le (a := s))
  unfold stp held
  congr 1
  · funext s; rw [hm]; exact h3
  · funext i s
    rw [hm]
    rcases i with _ | _ | _ | i
    · exact hV 0
    · exact hV 1
    · exact hV 2
    · rw [h1.2.2.1 (i + 3) (by show 3 ≤ i + 3; omega)]; simp

/-- At the time 0 the observation is the record of the stub. -/
theorem gt_zero {Y : Smp p → Radial} (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) :
    Gt p Y 0 = readSigma (wpField (ps p).r) fun k => (one p k).record (ps p).ρ 1 := by
  let c : ExteriorRecord → RadialCode := fun z => encodeRadial (held v (z.2.2.w - RMk.headV z.2.2))
  have hc : Measurable c := measurable_encodeRadial.comp ((measurable_held v).comp
    ((RMk.measurable_cw.comp measurable_snd.snd).sub (RMk.measurable_headV.comp measurable_snd.snd)))
  have he : ∀ᵐ k ∂wpField (ps p).r, cod 0 (Y k) = c ((one p k).record (ps p).ρ 1) := by
    filter_upwards [hY] with k hk
    rw [cod_eq ⟨hk.marked.1.1, hk.marked.1.2.1⟩ hk.marked.2.1, stp_zero hk.marked]
    show encodeRadial (held v ((one p k).X 1)) = encodeRadial (held v ((one p k).w 1 - ((one p k).w 1 - (one p k).X 1)))
    rw [sub_sub_cancel]
  refine MeasurableSpace.ext fun A => ?_
  unfold Gt
  rw [mem_readSigma, mem_readSigma]
  refine and_congr_right fun _ => ⟨fun ⟨B, hB, h⟩ => ?_, fun ⟨B, hB, h⟩ => ?_⟩
  · refine ⟨(fun z => (z, c z)) ⁻¹' B, (measurable_id.prodMk hc) hB, ?_⟩
    filter_upwards [h, he] with k h1 h2
    rw [h1]
    show ((one p k).record (ps p).ρ 1, cod 0 (Y k)) ∈ B ↔ _
    rw [h2]; rfl
  · exact ⟨Prod.fst ⁻¹' B, measurable_fst hB, h⟩

/-- A free field with a harmonic mean is shifted like the free field. -/
theorem gff_shift {m : ℂ → ℝ} (hm : Harmonic D m) (ψ χ : DiskTest) :
    ∫ h, cis (h (ψ + dirTest χ)) ∂gffLaw dWin m = lc ψ χ * ∫ h, cis (h ψ) ∂gffLaw dWin m := by
  have hl : LocallyIntegrableOn m (points dWin) := by
    rw [points_diskWin]; exact hm.continuousOn.locallyIntegrableOn RadGen.isOpen_D.measurableSet
  have h0 : regular dWin m (dirTest χ) = 0 := by
    exact harmonic_dir (A := D) RadGen.isOpen_D ⟨m, hm, fun φ _ => N25_2.regular_apply hl φ⟩ (by rw [← points_diskWin]; exact χ.tsupport_subset)
  rw [N27_4.integral_cis_gffLaw diskWin_admissible hl, N27_4.integral_cis_gffLaw diskWin_admissible hl, ← N25_2.regular_apply hl, ← N25_2.regular_apply hl,
    map_add, h0, add_zero, cov_quad le_rfl χ.tsupport_subset]
  unfold charGaussian lc
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem harm_fore (x : ℝ) : Harmonic D ((fore p v x).harmonic p.q (cst p)) := N21_3.harmonicOnNhd_harmonic _ _ _

/-- **The survey at the time 0.** -/
theorem cut_zero (hp : p.good) {Y : Smp p → Radial} (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) {φ : Smp p → DiskField}
    (hφ : Starts p v φ) : Cut p Y φ 0 fun k => (fore p v (gap p k)).harmonic p.q (cst p) := by
  have i0 : IsProbabilityMeasure (wpField (ps p).r) := (Classical.epsilon_spec
    (N21_2.existsUnique_isWPField_seed (ps_good hp)).exists : IsWPField (wpField (ps p).r)).1
  obtain ⟨L, hG, hL⟩ := hφ.law
  obtain ⟨κ, hκ, hκL, -⟩ := N1_1.map_pair_eq_compProd hG
  set F : Smp p → ExteriorRecord := fun k => (one p k).record (ps p).ρ 1 with hF
  have hκF : ∀ᵐ k ∂wpField (ps p).r, κ (F k) = gffLaw dWin ((fore p v (gap p k)).harmonic p.q (cst p)) := by
    filter_upwards [ae_of_ae_map hG.1 hκL, hL] with k h1 h2
    rw [h1, h2]
  have hGκ : Given (wpField (ps p).r) F φ κ := by
    refine ⟨hG.1, hG.2.1, κ.measurable.aemeasurable, ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
    rw [hG.2.2.2.2 A B hA hB]
    exact lintegral_congr_ae (ae_restrict_of_ae ((ae_of_ae_map hG.1 hκL).mono fun k hk => by
      show L (F k) B = κ (F k) B
      rw [hk]))
  have hd : ∀ r : Radial, r.dom 0 = D := fun r => dom_zero r.W
  have hcond : ∀ ψ : DiskTest, condExp (Gt p Y 0) (wpField (ps p).r) (fun x => cis (φ x ψ)) =ᵐ[wpField (ps p).r]
      fun k => ∫ h, cis (h ψ) ∂gffLaw dWin ((fore p v (gap p k)).harmonic p.q (cst p)) := fun ψ => by
    rw [gt_zero hY]
    filter_upwards [N22_1.condExp_readSigma_given_ae hGκ (measurable_cisf ψ) fun _ => (N22_1Fin.norm_cis _).le, hκF] with k h1 h2
    exact h1.trans (by rw [h2])
  refine ⟨ae_of_all _ fun k => by rw [hd]; exact harm_fore _, fun ψ => ?_, fun ψ χ E hE _ => ?_, ae_of_all _ fun k => ?_⟩
  · filter_upwards [hcond ψ] with k h1 _
    rw [h1, N27_4.integral_cis_gffLaw diskWin_admissible (fore_int v _), hd, points_diskWin]
    rfl
  · have hle : Gt p Y 0 ≤ (inferInstance : MeasurableSpace (Smp p)) := N21_3.readSigma_le _ _
    rw [← setIntegral_condExp hle (integrable_test hφ.meas _) hE, ← setIntegral_condExp hle (integrable_test hφ.meas _) hE, ← integral_const_mul]
    refine setIntegral_congr_ae (hle _ hE) ?_
    filter_upwards [hcond (ψ + dirTest χ), hcond ψ] with k h1 h2 _
    rw [h1, h2, gff_shift (harm_fore _)]
  · exact ⟨fmean p v (gap p k), fun ψ _ => N25_2.regular_apply (fore_int v _) ψ⟩

end IGBlueprint.Lib.N79_1Fsv
