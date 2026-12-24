import IGBlueprint.Lib.N78_MvcFib
import IGBlueprint.Lib.N78_MvcPul
import IGBlueprint.Lib.N78_MvcWrd
import IGBlueprint.Lib.N78_MvcJon
import IGBlueprint.Lib.N78_MvaRec
import IGBlueprint.Lib.N43_2FinCls

/-!
# Node 78.1, `ContSidesStep`: the mean of the record in the slit

`ae_mean`: almost surely the mean of the record, pulled back to the slit, has the integrals of `flowMean` of the chord against the small bumps.
`fr_of`: hence the frame `Fr`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mco
open IGBlueprint.Lib.N42_1Fin (fib condExp_readSigma)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N78_Kmn (bmp)

variable {q : ℝ} {w : Word} {z : ℂ} {Cn : HField → Curve} {g : Ray × Curve → ℂ → ℝ}

/-- The small bumps. -/
def bb (n i : ℕ) : HTest := bmp n (TopologicalSpace.denseSeq ℂ i)

/-- The removed set is that of the seed line and its continuation. -/
theorem set_eq (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, N62_2Fin.curveOf z (seedLine q w z 0 h) = (arr q w z h).stem := by
  filter_upwards [ae_stem (w := w) hq hz] with h a
  rw [line_eq hz]; exact a

/-- **The characters given the coded pair.** -/
theorem rec_char (hq : flowing q) (hz : z ∈ H) (hCn : Measurable Cn) (R : Rec (w.field q) (fun h => (seedLine q w z 0 h, Cn h)) (contSet z) g) (φ : HTest) :
    (w.field q)[fun h : HField => cis (h φ) | observed fun h => (cod q w z h, Cn h)] =ᵐ[w.field q]
      fun h => charGaussian (regular hWin (g (seedLine q w z 0 h, Cn h)) φ) (greenCov (H \ contSet z (seedLine q w z 0 h, Cn h)) φ φ) := by
  have hdR : ∀ᵐ h ∂w.field q, seedLine q w z 0 h = decR (cod q w z h) := by
    have hgood := N43_2Fin.ae_rg_half (θ := 0) hq (N7_1H.stepsOf_valid q w) hz
    rw [N43_2Fin.law_stepsOf w] at hgood
    filter_upwards [hgood] with h hh
    rw [line_eq hz]
    exact (decR_encR fun n => (hh.adm n).good).symm
  have hsig : readSigma (w.field q) (fun h => (seedLine q w z 0 h, Cn h)) = readSigma (w.field q) fun h => (cod q w z h, Cn h) :=
    le_antisymm
      (N42_1Fin.readSigma_mono_of (f := fun x : RayStd × Curve => (decR x.1, x.2)) ((measurable_decR.comp measurable_fst).prodMk measurable_snd)
        (hdR.mono fun h a => Prod.ext a rfl))
      (N42_1Fin.readSigma_mono_of (f := fun x : Ray × Curve => (encR x.1, x.2)) ((measurable_encR.comp measurable_fst).prodMk measurable_snd)
        (ae_of_all _ fun h => Prod.ext (by show cod q w z h = encR (seedLine q w z 0 h); rw [line_eq hz]; rfl) rfl))
  have hci : Integrable (fun h : HField => cis (h φ)) (w.field q) := N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable
  have a1 := condExp_readSigma R.meas hci
  rw [hsig] at a1
  exact ((condExp_readSigma ((meas_cod hq hz).prodMk hCn) hci).symm.trans a1).trans (R.green.2.2 φ)

theorem meas_int (hq : flowing q) (χ : HTest) : Measurable fun p : Word × Curve => ∫ u, flowMean q p.1 p.2 u * χ u := by
  have h1 : Measurable fun x : (Word × Curve) × ℂ => flowMean q x.1.1 x.1.2 x.2 * χ x.2 :=
    ((N78_Kme.flowMeas q hq.1 hq.2).comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      (χ.continuous.measurable.comp measurable_snd)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

theorem aem_fst {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure HField} {D : HField → X × Y} (hD : AEMeasurable D μ) :
    AEMeasurable (fun h => (D h).1) μ := measurable_fst.comp_aemeasurable hD

theorem aem_int {μ : Measure HField} (hq : flowing q) (χ : HTest) {D : HField → Word × Curve} (hD : AEMeasurable D μ) :
    AEMeasurable (fun h => ∫ u, flowMean q (D h).1 (D h).2 u * χ u) μ := (meas_int hq χ).comp_aemeasurable hD

theorem null_all {μ : Measure HField} {Z : HField → HField} (hZ : AEMeasurable Z μ) {I : ℕ → ℕ → HField → ℝ} (hI : ∀ n i, AEMeasurable (I n i) μ) :
    NullMeasurableSet {h | ∀ n i : ℕ, Z h (bb n i) = I n i h} μ := by
  have e : {h | ∀ n i : ℕ, Z h (bb n i) = I n i h} = ⋂ n : ℕ, ⋂ i : ℕ, {h | Z h (bb n i) = I n i h} := by
    ext h; simp only [mem_iInter, mem_ofPred_eq]
  rw [e]
  exact NullMeasurableSet.iInter fun n => NullMeasurableSet.iInter fun i =>
    nullMeasurableSet_eq_fun ((LQGMetric.measurable_distOn_apply (bb n i)).comp_aemeasurable hZ) (hI n i)

/-- **The mean of the record in the slit**, against the small bumps. -/
theorem ae_mean (hq : flowing q) (hw : w.legal) (hz : z ∈ H) (hCn : Measurable Cn) (hCe : ∀ᵐ h ∂w.field q, Cn h = contLine q w z h)
    (R : Rec (w.field q) (fun h => (seedLine q w z 0 h, Cn h)) (contSet z) g) : ∀ᵐ h ∂w.field q, Goes (arr q w z h) → ∀ n i : ℕ,
      pullAdd hWin (Uy (arr q w z h).stem (cor q w z h)) (my q (arr q w z h).stem (cor q w z h)) (regular hWin (g (seedLine q w z 0 h, Cn h))) (bb n i) =
        ∫ u, flowMean q (contWord q w z h) (chd q w z h) u * bb n i u := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine N43_5Fin.ae_of_fib (d := cod q w z) (null_imp hq hz ?_) ?_
  · have h1 := aem_slit (w := w) hq hz R.green.1
    have h2 := aem_fst (aem_dat (w := w) hq hz)
    dsimp only at h2
    have h3 := fun n i : ℕ => aem_int hq (bb n i) h2
    exact null_all h1 h3
  · filter_upwards [fibres (w := w) hq hz, CondKernelAe.ae_ae_condExpKernel (m := observed (cod q w z)) hCe,
      fibre_all hq hz hCn (T := fun h => regular hWin (g (seedLine q w z 0 h, Cn h))) (A := fun h => H \ contSet z (seedLine q w z 0 h, Cn h))
        (ae_of_all _ fun h => ⟨R.opens _, sdiff_subset⟩) (rec_char hq hz hCn R)] with h₀ F a1 a2
    by_cases hG : Goes (arr q w z h₀)
    · filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun i => fibre_mean hq hw hCn F hG a1 a2 (bb n i)] with h b _ using b
    · filter_upwards [F.same] with h a h' using absurd (a.2.2.1 h') hG

/-- **The frame.** -/
theorem fr_of (hq : flowing q) {h : HField} (S : Slit (arr q w z h).stem z (arr q w z h).x (arr q w z h).port (arr q w z h).seam)
    (hc : ContinuousOn (my q (arr q w z h).stem (cor q w z h)) H) (hG : Goes (arr q w z h)) (hgood : Good q (contWord q w z h) (chd q w z h) (off q w z h))
    {G : ℂ → ℝ} (hh : Harmonic (H \ TT (arr q w z h).stem (cor q w z h) (chd q w z h)) G) (hi : LocallyIntegrableOn G (points hWin))
    (hm : ∀ n i : ℕ, pullAdd hWin (Uy (arr q w z h).stem (cor q w z h)) (my q (arr q w z h).stem (cor q w z h)) (regular hWin G) (bb n i) =
      ∫ u, flowMean q (contWord q w z h) (chd q w z h) u * bb n i u) :
    Fr q (arr q w z h).stem z (arr q w z h).x (arr q w z h).seam (arr q w z h).port (arr q w z h).chosen (chd q w z h) G
      (flowMean q (contWord q w z h) (chd q w z h)) := by
  set L := (arr q w z h).stem
  set y := cor q w z h
  set c := chd q w z h
  have cU := Uy_conf S y
  have hO : IsOpen (H \ c.finiteTrace) := open_off c
  have hsub : MapsTo (Uy L y) (H \ c.finiteTrace) (H \ TT L y c) := fun u hu => by
    show Uy L y u ∈ H \ (L.finiteTrace ∪ (c.map (Fy L y)).finiteTrace)
    rw [off_eq S y hgood.inn.sub]
    exact .inr ⟨u, hu, rfl⟩
  have hGc : ContinuousOn G (H \ TT L y c) := fun u hu => (hh u hu).1.continuousAt.continuousWithinAt
  have hf1 : ContinuousOn (fun u => G (Uy L y u)) (H \ c.finiteTrace) := hGc.comp (cU.hol.continuousOn.mono sdiff_subset) hsub
  have hf2 : ContinuousOn (my q L y) (H \ c.finiteTrace) := hc.mono sdiff_subset
  have key : EqOn (fun u => G (Uy L y u) + my q L y u) (flowMean q (contWord q w z h) c) (H \ c.finiteTrace) := by
    refine N78_Kmv.eq_of_bumps hO sdiff_subset (hf1.add hf2) (fun u hu => (hgood.wide.harm u hu).1.continuousAt.continuousWithinAt) fun n i hB => ?_
    have hs := (N78_Kmv.bmp_supp n (TopologicalSpace.denseSeq ℂ i)).trans hB
    refine Eq.trans ?_ (hm n i)
    rw [cU.pull hc, N25_2.regular_apply hi]
    refine Eq.trans ?_ (congrArg (· + _) (cU.push_int (bb n i) G).symm)
    exact (integral_congr_ae (Eventually.of_forall fun u => add_mul _ _ _)).trans
      (integral_add (N4_5ZM.integrable_mul_of_cont _ (hf1.mono hs)) (N4_5ZM.integrable_mul_of_cont _ (hf2.mono hs)))
  refine ⟨S, hG.2.2, hgood.inn, hgood.far, fun u hu => ?_, hgood.wide.sides, fun t ht => hgood.lim hq S hG ht⟩
  rw [← key hu]
  show G (Uy L y u) - chi q * L.hydroArg (u + (y : ℂ)) = G (Uy L y u) + ((0 * chi q - chi q * L.hydroArg (u + (y : ℂ))) + 0 * chi q)
  ring

end IGBlueprint.Lib.N78_Mvc
