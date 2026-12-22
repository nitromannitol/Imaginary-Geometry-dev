import IGBlueprint.Lib.N21_1PartsLive
import IGBlueprint.Lib.N21_1DiskJointStop

/-!
# Node 21.1: a simultaneous mean gives the stopped field clauses

`green_mart_of_meanPath`: with a simultaneous version `M` of the conditional mean, the frozen
`GreenGiven` and `FieldMartAt` clauses hold at every record stop, with the mean `M (τ)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Parts

open IGBlueprint.Lib.N21_1Pair

/-- Two distributions with the same values on the countable generating tests agree. -/
theorem disk_ext_gen {h k : DiskField} (e : ∀ n, h (diskGen n) = k (diskGen n)) : h = k := by
  have he : diskGenValues h = diskGenValues k := funext e
  have h' := congrArg (fun v => LQGMetric.pairJInv dWin (diskGenLift v)) he
  simpa only [diskGenLift_eval, LQGMetric.pairJInv_pairJ] using h'

/-- Convergence in measure on the path marginal passes to the pair. -/
theorem tendstoInMeasure_comp_fst {ν : Measure DiskPair} {f : ℕ → Radial → ℝ} {g : Radial → ℝ}
    (h : TendstoInMeasure (ν.map Prod.fst) f atTop g) :
    TendstoInMeasure ν (fun n x => f n x.1) atTop (fun x => g x.1) := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => bot_le)
    fun n => Measure.le_map_apply (f := (Prod.fst : DiskPair → Radial)) measurable_fst.aemeasurable
      {r | ε ≤ edist (f n r) (g r)}

theorem green_mart_of_meanPath {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered)
    (hk : ¬a.killed) {P : Measure DiskPair} (hP : DiskTerminal q b C a P)
    {M : Radial → ℝ≥0 → DiskField} (hM : MeanPath q b C a M)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ) :
    let ν := P.restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life}
    let H := fun x : DiskPair => x.1.record a (τ x.1)
    let A := fun x : DiskPair => x.1.residual (τ x.1)
    let m := fun x : DiskPair => M x.1 (τ x.1)
    GreenGiven ν (readSigma ν H) Prod.snd m A ∧
      FieldMartAt ν (fun t x => x.1.innovation a q b t)
        (fun x => τ x.1) (fun x => x.1.poisson) (a.harmonic q C) A m := by
  intro ν H A m
  obtain ⟨P₀, F, X, J, hs, hL, hc, hJ, hG, hEval, -, -⟩ :=
    exists_diskGaussJoint_live (b := b) (C := C) hq ha hk
  have hQ := diskGaussJoint_terminal hq ha hs hL hc continuous_codeNoise (C := C)
    (fun φ => (hJ φ).1) (fun φ => (hJ φ).2.2) hG hEval
  obtain ⟨M₁, hM₁, hGreen, hMart⟩ := diskGaussJoint_green_recordStop (C := C) hq ha hs hL hc
    continuous_codeNoise hτ (fun φ => (hJ φ).1) (fun φ => (hJ φ).2.2) hG hEval
  rw [hQ.unique hq ha hP] at hGreen hMart
  have hset : NullMeasurableSet {r : Radial | (τ r : ℝ≥0∞) < r.life} (radial q (b/Real.sqrt q) a) :=
    nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hτ.1)
      IGBlueprint.Lib.OneUnique.measurable_life.aemeasurable
  have hνR := map_fst_restrict hP.1 hset
  have hlim (φ : DiskTest) := tendstoInMeasure_comp_fst (ν := ν) (hνR.symm ▸ hM.2.2 τ hτ φ)
  have heq (φ : DiskTest) : ∀ᵐ x ∂ν, M₁ x.1 φ = m x φ := by
    filter_upwards [tendstoInMeasure_ae_unique (hMart.1 φ) (hlim φ)] with x hx
    have hx' : against (a.harmonic q C) φ - M₁ x.1 φ = against (a.harmonic q C) φ - m x φ := hx
    linarith
  have hMm : (M₁ ∘ Prod.fst) =ᵐ[ν] m := by
    filter_upwards [ae_all_iff.2 fun n => heq (diskGen n)] with x hx
    exact disk_ext_gen hx
  refine ⟨⟨hGreen.1.congr hMm, fun B hB => ?_, fun φ => (hGreen.2.2 φ).trans ?_⟩, fun φ => ?_, hMart.2⟩
  · obtain ⟨S, hS, hSe⟩ := hGreen.2.1 B hB
    refine ⟨S, hS, ?_⟩
    filter_upwards [hSe, hMm] with x hx hxm
    rw [← hx, mem_preimage, mem_preimage, hxm]
  · filter_upwards [heq φ] with x hx
    simp only [Function.comp_apply, hx]
    rfl
  · exact hlim φ

end IGBlueprint.Lib.N21_1Parts
