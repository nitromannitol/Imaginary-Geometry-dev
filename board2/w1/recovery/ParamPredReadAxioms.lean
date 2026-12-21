import IGBlueprint.Lib.N21_1ParamWordAt
import IGBlueprint.Lib.N21_1DiskPredRead

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- The driving noise reading is Borel jointly in the finite lifted
word, the continuous radial code, and the observation time. -/
theorem measurable_paramInnovationRead {N : ℕ} (q b : ℝ) :
    Measurable (fun p : (ParamWord N × RadialCode) × ℝ≥0 =>
      diskInnovationRead (paramWord N p.1.1) q b (p.1.2,p.2)) := by
  have h (i : Fin N) : Measurable fun p : (ParamWord N × RadialCode) × ℝ≥0 => cotInt (paramGap i p.1) p.2 :=
    measurable_cotInt_at (g := fun p : (ParamWord N × RadialCode) × ℝ≥0 => paramGap i p.1)
      ((measurable_paramGap i).comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd
  have hρ (i : Fin N) : Measurable fun p : (ParamWord N × RadialCode) × ℝ≥0 => (p.1.1.2 i).2.1 :=
    (((measurable_pi_apply i).comp measurable_fst.fst.snd).snd.fst)
  have hW := measurable_decodeRadial_W.comp (measurable_fst.snd.prodMk measurable_snd :
    Measurable (fun p : (ParamWord N × RadialCode) × ℝ≥0 => (p.1.2,p.2)))
  have he : (fun p : (ParamWord N × RadialCode) × ℝ≥0 => diskInnovationRead (paramWord N p.1.1) q b (p.1.2,p.2)) =
      fun p => ((decodeRadial p.1.2).W p.2-p.1.1.1+(∑ i : Fin N,(p.1.1.2 i).2.1*cotInt (paramGap i p.1) p.2)/2)/Real.sqrt q-b*p.2 := by
    funext p
    unfold diskInnovationRead Radial.innovation
    dsimp only [Prod.fst,Prod.snd,paramWord_w]
    congr 2
    rw [← Equiv.sum_comp (paramLabel p.1.1)]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [paramLabel_ρ]
    have hh : (decodeRadial p.1.2).gap (paramWord N p.1.1) (paramLabel p.1.1 i)=paramGap i p.1 :=
      funext fun t => paramGap_eq i p.1.1 p.1.2 t
    rw [hh]
  rw [he]
  exact (((hW.sub measurable_fst.fst.fst).add ((Finset.measurable_sum _ fun i _ => (hρ i).mul (h i)).div_const 2)).div_const _).sub
    (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_snd))

/-- The predictable sum reading is jointly Borel at every supplied
extended stopping time, including the terminal lifetime. -/
theorem measurable_paramDiskPredReadAt {N : ℕ} (q b : ℝ) (φ : DiskTest) (n : ℕ) :
    Measurable (fun p : (ParamWord N × RadialCode) × ℝ≥0∞ => diskPredReadAt (paramWord N p.1.1) q b φ n (p.1.2,p.2)) := by
  let δ := ((n:ℝ)+1)⁻¹
  let Δ (i : ℕ) := (i:ℝ)*δ
  let V (i : ℕ) (p : (ParamWord N × RadialCode) × ℝ≥0∞) :=
    diskInnovationRead (paramWord N p.1.1) q b (p.1.2,(min p.2 (↑(Δ i).toNNReal:ℝ≥0∞)).toNNReal)
  have hV (i : ℕ) : Measurable (V i) := by
    let h (p : (ParamWord N × RadialCode) × ℝ≥0∞) : (ParamWord N × RadialCode) × ℝ≥0 :=
      (p.1,(min p.2 (↑(Δ i).toNNReal:ℝ≥0∞)).toNNReal)
    have hm : Measurable h := measurable_fst.prodMk (ENNReal.measurable_toNNReal.comp (measurable_snd.min measurable_const))
    change Measurable ((fun p : (ParamWord N × RadialCode) × ℝ≥0 =>
      diskInnovationRead (paramWord N p.1.1) q b (p.1.2,p.2)) ∘ h)
    exact (measurable_paramInnovationRead (N := N) q b).comp hm
  let K (p : ((ParamWord N × RadialCode) × ℝ≥0∞) × ℝ) := diskTestPoissonRead φ (p.1.1.2.1,p.2.toNNReal)
  have hK : Measurable K := (measurable_diskTestPoissonRead φ).comp
    (measurable_fst.fst.snd.fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hA (i : ℕ) : Measurable fun p : (ParamWord N × RadialCode) × ℝ≥0∞ => ∫ u in Δ (i-1)..Δ i,K (p,u) := by
    have hle : Δ (i-1)≤Δ i := grid_mono n (Nat.sub_le i 1)
    let I := Ioc (Δ (i-1)) (Δ i)
    have he : (fun p : (ParamWord N × RadialCode) × ℝ≥0∞ => ∫ u in Δ (i-1)..Δ i,K (p,u))=
      fun p : (ParamWord N × RadialCode) × ℝ≥0∞ => ∫ u,(univ ×ˢ I).indicator K (p,u) := by
      funext p
      rw [intervalIntegral.integral_of_le hle,← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (ae_of_all _ fun u => by simp [Set.indicator_apply,I])
    rw [he]
    exact ((hK.indicator (MeasurableSet.univ.prod measurableSet_Ioc)).stronglyMeasurable.integral_prod_right').measurable
  change Measurable fun p : (ParamWord N × RadialCode) × ℝ≥0∞ => ∑ i∈Finset.range ((n+1)^2),
    (∫ u in Δ (i-1)..Δ i,K (p,u))/δ*(V (i+1) p-V i p)
  exact Finset.measurable_sum _ fun i _ => ((hA i).div_const δ).mul ((hV (i+1)).sub (hV i))

end IGBlueprint.Lib.N21_1Pair
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_paramInnovationRead
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_paramDiskPredReadAt
