import IGBlueprint.Lib.N78_MocMea
import IGBlueprint.Lib.N78_MocFib
import IGBlueprint.Lib.N43_5FinArP
import IGBlueprint.Lib.N43_5FinAsm

/-!
# Node 78.1, the continuation: `contKernStep`

The seed line with its continuation has a free kernel. In the fibre of the seed line the characters given the continuation are those of `fib_char`; the
continuation and the chord in the chart determine each other (`inn_inj`). `char_of_fibers` and `kern_of_char` give the kernel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Moc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mco
open IGBlueprint.Lib.N43_5Fin (Kern)
open IGBlueprint.Lib.N42_1Fin (fib GaussOn integrable_cis)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N62_7Fin (Slit)

variable {q : ℝ} {w : Word} {z : ℂ}

theorem line_eq (hz : z ∈ H) : seedLine q w z 0 = halfRay q 0 (N7_1H.stepsOf q w) z := by
  unfold seedLine halfRay
  exact congrArg Classical.epsilon (funext fun F => propext (N78_Mpk.seedLine_iff hz F))

theorem const_trace (p : Sph) : (Curve.const p).trace = {p} := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact N5_2Fin.run_const (q := p) (F := fun _ => p) (fun _ => rfl) t ht
  · rintro rfl
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, N5_2Fin.run_const (q := u) (F := fun _ => u) (fun _ => rfl) 0 ⟨le_rfl, zero_le_one⟩⟩

theorem const_finite {L : Curve} : L.finiteTrace ∪ (Curve.const L.finish).finiteTrace = L.finiteTrace := by
  refine union_eq_left.2 fun v hv => ?_
  have h : pt v ∈ (Curve.const L.finish).trace := hv
  rw [const_trace] at h
  show pt v ∈ L.trace
  rw [show pt v = L.finish from h]
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- What the seed line and the curve `C h` leave open. -/
def lft (q : ℝ) (w : Word) (z : ℂ) (C : HField → Curve) (h : HField) : Set ℂ := H \ ((arr q w z h).stem.finiteTrace ∪ (C h).finiteTrace)

/-- **The characters in the fibres of the seed line**, given the continuation. -/
theorem fibre_char (hq : flowing q) (hw : w.legal) {C : HField → Curve} (hC : Measurable C) {h₀ : HField} (F : Fibre q w z h₀)
    (he : ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, C h = contLine q w z h) (φ : HTest) :
    (fib (w.field q) (cod q w z) h₀)[fun h : HField => cis (h φ) | observed C] =ᵐ[fib (w.field q) (cod q w z) h₀]
      fun h => charGaussian ((fib (w.field q) (cod q w z) h₀)[fun h : HField => h φ | observed C] h) (greenCov (lft q w z C h) φ φ) := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hκ : IsProbabilityMeasure (fib (w.field q) (cod q w z) h₀) := inferInstance
  set κ := fib (w.field q) (cod q w z) h₀
  set L := (arr q w z h₀).stem
  have hopen : IsOpen (H \ L.finiteTrace) := QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)
  by_cases hG : Goes (arr q w z h₀)
  · obtain ⟨S, hc, hl, hs⟩ := F.goes hG
    obtain ⟨r1, r2⟩ := corner_word hq hw S hG
    set y := cor q w z h₀
    obtain ⟨d1, d2, d3, d4⟩ := Dy_facts S y
    let r : HField → Curve := fun h => graphPath q (contWord q w z h₀) (pullAdd hWin (Uy L y) (my q L y) h)
    have hr : Measurable r := (N47_3Fin.graph_spec hq.1 r1.1).1.comp ((Uy_conf S y).meas_pull hc)
    have hin : ∀ᵐ h ∂κ, Inn (r h) ∧ C h = (r h).map (Fy L y) := by
      filter_upwards [he, F.same, hs, chord_fib hq hw F hG] with h a1 ⟨_, a2, a3⟩ ⟨a4, _, _⟩ ⟨a5, a6⟩
      have e : r h = chd q w z h := a5.symm
      refine ⟨e ▸ a6, ?_⟩
      rw [a1, contLine_eq (a3.2 hG), a4, a2, e]
      exact Fy_map S y a6.sub
    have hinj : InjOn (fun c : Curve => c.map (Fy L y)) {c | Inn c} := fun c hc c' hc' h =>
      inn_inj (Fy_cont S y) (Fy_inj S y) (Fy_off S y) hc hc' h
    have : Nonempty Curve := ⟨Curve.const pole⟩
    have : StandardBorelSpace Curve := N56_3Fin.borel_curve
    have hsig : readSigma κ C = readSigma κ r := sig_eq hC hr (Φ := fun c => c.map (Fy L y))
      (Φ' := Function.invFunOn (fun c : Curve => c.map (Fy L y)) {c | Inn c}) (hin.mono fun h a => a.2)
      (hin.mono fun h a => by rw [a.2]; exact (hinj.leftInvOn_invFunOn a.1).symm)
    have hfree : GaussOn κ (Dy L ∪ Uy L y '' H) id := by rw [d4]; exact F.free
    refine (fib_char hq (Uy_conf S y) hc r1 hl hfree d1 d2 d3 hC hsig φ).trans ?_
    filter_upwards [hin, F.same] with h a1 a2
    have e : lft q w z C h = Dy L ∪ Uy L y '' (H \ (r h).finiteTrace) := by
      unfold lft
      rw [a2.2.1, a1.2]; exact off_eq S y a1.1.sub
    show charGaussian _ (greenCov (Dy L ∪ Uy L y '' (H \ (r h).finiteTrace)) φ φ) = _
    rw [e]
  · have hdead : ∀ᵐ h ∂κ, C h = Curve.const L.finish := by
      filter_upwards [he, F.same] with h a1 ⟨_, a2, a3⟩
      rw [a1, contLine_const fun h' => hG (a3.1 h'), a2]
    have hint : Integrable (fun h : HField => h φ) κ := (F.free.memLp measurable_id hopen sdiff_subset φ).integrable one_le_two
    have e1 := N43_5Fin.condExp_const hC hdead (integrable_cis (P := κ) (X := fun h : HField => h φ) (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)
    have e2 := N43_5Fin.condExp_const hC hdead hint
    filter_upwards [e1, e2, hdead, F.same] with h b1 b2 b3 b4
    rw [b1, b2]
    have e : lft q w z C h = H \ L.finiteTrace := by
      unfold lft; rw [b4.2.1, b3, const_finite]
    rw [e]
    exact F.free φ

/-- **`ContKernStep`.** -/
theorem contKernStep : ContKernStep := by
  intro q w z hq hw hz
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hgff := N78_Mco.gff_word q w
  have hP : IsProbabilityMeasure (w.field q) := hgff.1
  have hae := aem_contLine hq hw hz
  set C : HField → Curve := hae.mk _ with hCd
  have hC : Measurable C := hae.measurable_mk
  have hCe : ∀ᵐ h ∂w.field q, C h = contLine q w z h := hae.ae_eq_mk.mono fun h a => a.symm
  have hd := meas_cod (w := w) hq hz
  have hst := ae_stem (w := w) hq hz
  have hfb := fibres (w := w) hq hz
  have hray : Measurable (seedLine q w z 0) := by
    rw [line_eq hz]; exact (N43_2Fin.version (θ := 0) hq (N7_1H.stepsOf_valid q w) hz).1
  -- the covariance is measurable
  have hcov : ∀ φ : HTest, AEMeasurable (fun h => greenCov (lft q w z C h) φ φ) (w.field q) := fun φ => by
    let ρ : N42_1Fin.RC := N42_1Fin.encR (N42_1Fin.normS default, false)
    have hm : Measurable fun h => (((cod q w z h, ρ), (N62_5Fin.crv q 0 (N7_1H.stepsOf q w) z h, C h)) : N43_5Fin.YR) :=
      (hd.prodMk measurable_const).prodMk ((N62_5Fin.meas_crv hq (N7_1H.stepsOf_valid q w) hz).prodMk hC)
    refine ⟨_, (N43_5Fin.mea_cov φ).comp hm, hst.mono fun h a => ?_⟩
    show greenCov (H \ ((arr q w z h).stem.finiteTrace ∪ (C h).finiteTrace)) φ φ =
      greenCov (H \ ((N62_5Fin.crv q 0 (N7_1H.stepsOf q w) z h).finiteTrace ∪ (C h).finiteTrace)) φ φ
    rw [a]
  have hint : ∀ φ : HTest, Integrable (fun h : HField => h φ) (w.field q) := fun φ => N26_1Fin.gff_integrable hgff φ
  have hchar : ∀ φ : HTest, (w.field q)[fun h : HField => cis (h φ) | observed fun h => (cod q w z h, C h)] =ᵐ[w.field q]
      fun h => charGaussian ((w.field q)[fun h : HField => h φ | observed fun h => (cod q w z h, C h)] h) (greenCov (lft q w z C h) φ φ) := fun φ => by
    refine N42_1Fin.char_of_fibers hd hC (integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable) (hint φ) (hcov φ) ?_
    filter_upwards [hfb, CondKernelAe.ae_ae_condExpKernel (m := observed (cod q w z)) hCe] with h₀ F a
    exact fibre_char hq hw hC F a φ
  -- the two records read the same
  have hdR : ∀ᵐ h ∂w.field q, seedLine q w z 0 h = decR (cod q w z h) := by
    have hgood := N43_2Fin.ae_rg_half (θ := 0) hq (N7_1H.stepsOf_valid q w) hz
    rw [N43_2Fin.law_stepsOf w] at hgood
    filter_upwards [hgood] with h hh
    rw [line_eq hz]
    exact (decR_encR fun n => (hh.adm n).good).symm
  have hsig : readSigma (w.field q) (fun h => (seedLine q w z 0 h, C h)) = readSigma (w.field q) fun h => (cod q w z h, C h) :=
    le_antisymm
      (N42_1Fin.readSigma_mono_of (f := fun x : RayStd × Curve => (decR x.1, x.2)) ((measurable_decR.comp measurable_fst).prodMk measurable_snd)
        (hdR.mono fun h a => Prod.ext a rfl))
      (N42_1Fin.readSigma_mono_of (f := fun x : Ray × Curve => (encR x.1, x.2)) ((measurable_encR.comp measurable_fst).prodMk measurable_snd)
        (ae_of_all _ fun h => Prod.ext (by show cod q w z h = encR (seedLine q w z 0 h); rw [line_eq hz]; rfl) rfl))
  obtain ⟨T, -, hT, -⟩ := N43_5Fin.kern_of_char (P := w.field q) (m := w.mean q) rfl (N43_5Fin.mean_word q w) hint (hd.prodMk hC)
    (F := fun h => (seedLine q w z 0 h, C h)) (hray.prodMk hC).aemeasurable hsig (S := contSet z) (fun O hO _ => contSet_meas z hO) (A := lft q w z C)
    (by
      filter_upwards [hst] with h a
      have e : lft q w z C h = H \ contSet z (seedLine q w z 0 h, C h) := by
        show _ = H \ ((N62_2Fin.curveOf z (seedLine q w z 0 h)).finiteTrace ∪ (C h).finiteTrace)
        rw [line_eq hz]
        exact congrArg (fun c : Curve => H \ (c.finiteTrace ∪ (C h).finiteTrace)) a.symm
      exact ⟨QuantumZipper.isOpen_H.sdiff ((ChartChoice.isClosed_finiteTrace _).union (ChartChoice.isClosed_finiteTrace _)), e⟩) hchar
  refine ⟨C, T, hC, ?_, hT⟩
  filter_upwards [hCe, hfb, chord_ae hq hw hz] with h a F b
  refine ⟨a, ?_⟩
  rw [N78_Mpk.seedCurve_eq hz, a]
  show (arr q w z h).stem.finish ∈ _
  by_cases hG : Goes (arr q w z h)
  · obtain ⟨S, -⟩ := F.goes hG
    obtain ⟨b1, b2⟩ := b hG
    rw [contLine_eq hG, Fy_map S _ b2]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, Fy_start S (arr q w z h).chosen b2 b1⟩
  · rw [contLine_const hG, const_trace]; rfl

/-- **`OneContinueStep`** from the two remaining parts. -/
theorem oneContinueStep_of' (hT : ContThinStep) (hM : ContMergeStep) : OneContinueStep := oneContinueStep_of contKernStep hT hM

end IGBlueprint.Lib.N78_Moc
