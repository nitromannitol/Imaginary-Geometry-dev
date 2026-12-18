import IGBlueprint.Lib.N2_3KK
import IGBlueprint.Lib.N2_3Couple
import IGBlueprint.Lib.N4_1Meas
import InteractingSLE.Spec.Restart.DomainMarkovLocMain
import InteractingSLE.Spec.Supplement.Disintegrate

/-! # Node 4.6: the coupled law of the restart (IG.tex 1840-1845)

"Lemma optionalmark restarts with weights `v` there and zero on the new flank." The restart of a
coupling at a stopping time of its driving filtration is again a coupling, under almost every
conditional law given the stopped driving history. This is Leo's kernel form of the domain Markov
property (`InteractingSLE.Restart.DomainMarkov.kernelRestartCouplingStatement`).

* `frzPath_congr`, `stageOfC_congr`: a frozen stage reads its processes only before the
  lifetime.
* `isOptionalHullCoupling_cast`: an optional hull coupling of word data, re-indexed along equal
  lengths.
* **`ae_isCoupledLaw_restart`**: for a coupling of `w` on a standard Borel space, a finite stopping
  time `T` and a word `v ω` whose data are the force points at `T` relative to the driver (with
  the weights of `w`), almost surely before the lifetime, if `v ω₀` is ordered then the restarted
  stage (driver `W (T + ·) − W T`, marks `V (T + ·) − W T`, lifetime `ζ − T`) and the restarted
  field `restartField κ (h, K)` have, under `condExpKernel P 𝓓_T ω₀`, the coupled law of `v ω₀`.
* `ae_paired_restart`: the same for the paired law: the restarted path and field have, under
  `condExpKernel P 𝓓_T ω₀`, the law `paired κ (v ω₀)`.
* `ae_mem_of_kernel_law`: a random element whose conditional law given a past σ-algebra is, on a
  past event, a law `ν (d ω₀)` indexed by a past parameter, lies almost surely in every measurable
  set of full `ν x`-measure for the parameters `x` of a measurable set `M` (Leo's
  `Disintegrate.ae_imp_of_ae_condExpKernel_param`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6

open IGBlueprint InteractingSLE IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N2_3
open scoped Classical

/-! ### Frozen stages read their processes before the lifetime -/

theorem frzPath_congr (x₀ : ℝ) (T : ℝ≥0∞) {f g : ℝ≥0 → ℝ}
    (hfg : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → f t = g t) :
    StageLaw.frzPath x₀ T f = StageLaw.frzPath x₀ T g := by
  have hk : StageLaw.kill T f = StageLaw.kill T g := by
    funext t
    unfold StageLaw.kill
    split_ifs with ht
    · exact hfg t ht
    · rfl
  unfold StageLaw.frzPath
  rw [← StageLaw.frzVal_kill x₀ T f, hk, StageLaw.frzVal_kill]

theorem stageOfC_congr (w : Word) {Ω : Type} {W W' : ℝ≥0 → Ω → ℝ}
    {VL VL' : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR VR' : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {ζ ζ' : Ω → ℝ≥0∞} {ω : Ω} (hζ : ζ' ω = ζ ω)
    (hW : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → W' t ω = W t ω)
    (hL : ∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → VL' i t ω = VL i t ω)
    (hR : ∀ j, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → VR' j t ω = VR j t ω) :
    stageOfC w W' VL' VR' ζ' ω = stageOfC w W VL VR ζ ω := by
  have hD : StageLaw.driveOf w W' VL' VR' ζ' ω = StageLaw.driveOf w W VL VR ζ ω := by
    unfold StageLaw.driveOf StageLaw.mkDrive
    rw [hζ, frzPath_congr 0 (ζ ω) (hW · ·)]
    congr 1
    funext s i
    cases s <;> simp only [StageLaw.mkV] <;> split_ifs
    · exact frzPath_congr _ _ (hL _ · ·)
    · rfl
    · exact frzPath_congr _ _ (hR _ · ·)
    · rfl
  unfold stageOfC
  rw [hD]

/-! ### Re-indexing word data -/

theorem isOptionalHullCoupling_cast {κ : ℝ} {nL nR nL' nR' : ℕ} (eL : nL' = nL) (eR : nR' = nR)
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {xL' ρL' : Fin nL' → ℝ} {xR' ρR' : Fin nR' → ℝ}
    (hxL : ∀ i, xL' i = xL (Fin.cast eL i)) (hxR : ∀ j, xR' j = xR (Fin.cast eR j))
    (hρL : ∀ i, ρL' i = ρL (Fin.cast eL i)) (hρR : ∀ j, ρR' j = ρR (Fin.cast eR j))
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}
    (hC : IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 W VL VR B ζ h) :
    IsOptionalHullCoupling κ xL' xR' ρL' ρR' P 𝓕 W (fun i => VL (Fin.cast eL i))
      (fun j => VR (Fin.cast eR j)) B ζ h := by
  subst eL eR
  simp only [Fin.cast_eq_self] at hxL hxR hρL hρR ⊢
  obtain rfl : xL' = xL := funext hxL
  obtain rfl : xR' = xR := funext hxR
  obtain rfl : ρL' = ρL := funext hρL
  obtain rfl : ρR' = ρR := funext hρR
  exact hC

/-! ### The restart -/

open Sec5.Markov Sec7 LocalExt Restart.DomainMarkov in
/-- **The coupled law of the restart.** Under almost every conditional law given the stopped
driving history, the restarted stage and the restarted field have the coupled law of the
restarted word, when it is ordered. -/
theorem ae_isCoupledLaw_restart {κ : ℝ} (hκ : 0 < κ) {w : Word} {Ω : Type}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    {h : Ω → HField}
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0))
    (K : Ω → DrivingHist w.left.length w.right.length) (hKm : Measurable[hT.measurableSpace] K)
    (hK : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
      K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω)
    (v : Ω → Word) (hvL : ∀ ω, (v ω).left.length = w.left.length)
    (hvR : ∀ ω, (v ω).right.length = w.right.length)
    (hxL : ∀ ω i, (v ω).xL i = VL (Fin.cast (hvL ω) i) (T ω) ω - W (T ω) ω)
    (hxR : ∀ ω j, (v ω).xR j = VR (Fin.cast (hvR ω) j) (T ω) ω - W (T ω) ω)
    (hρL : ∀ ω i, (v ω).ρL i = w.ρL (Fin.cast (hvL ω) i))
    (hρR : ∀ ω j, (v ω).ρR j = w.ρR (Fin.cast (hvR ω) j)) :
    ∀ᵐ ω₀ ∂P, (T ω₀ : ℝ≥0∞) < ζ ω₀ → (v ω₀).ordered →
      IsCoupledLaw κ (v ω₀) ((condExpKernel P hT.measurableSpace ω₀).map fun ω =>
        (stageOfC (v ω₀) (restartDrv W T)
          (fun i => restartMark (VL (Fin.cast (hvL ω₀) i)) W T)
          (fun j => restartMark (VR (Fin.cast (hvR ω₀) j)) W T) (restartLife ζ T) ω,
         restartField κ (h ω, K ω))) := by
  have hres := kernelRestartCouplingStatement hκ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h hC hX T
    hT K hKm hK
  filter_upwards [hres] with ω₀ hω₀ hlt hord
  obtain ⟨𝓕', W', VL', VR', B', ζ', hC', hae⟩ := hω₀ hlt
  haveI : IsProbabilityMeasure (condExpKernel P hT.measurableSpace ω₀) := inferInstance
  have hC'' := isOptionalHullCoupling_cast (hvL ω₀) (hvR ω₀) (xL' := (v ω₀).xL)
    (xR' := (v ω₀).xR) (ρL' := (v ω₀).ρL) (ρR' := (v ω₀).ρR) (hxL ω₀) (hxR ω₀) (hρL ω₀)
    (hρR ω₀) hC'
  have hlaw := isCoupledLaw_of_coupling hκ hord hC''
  convert hlaw using 1
  refine Measure.map_congr ?_
  filter_upwards [hae] with ω ⟨hζ, hrest⟩
  refine Prod.ext ?_ rfl
  symm
  refine stageOfC_congr (v ω₀) hζ (fun t ht => (hrest t (hζ ▸ ht)).1)
    (fun i t ht => (hrest t (hζ ▸ ht)).2.1 _) (fun j t ht => (hrest t (hζ ▸ ht)).2.2 _)

/-- The stage of a coupling is measurable (as in `N2_3KK.isCoupledLaw_of_coupling`). -/
theorem measurable_stageOfC {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    Measurable (stageOfC w W VL VR ζ) := by
  have hE := hC.1
  have hDm : Measurable (StageLaw.driveOf w W VL VR ζ) :=
    StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hηm : Measurable fun ω => (stageOfC w W VL VR ζ ω).η :=
    measurable_ctrace_comp (measurable_pi_iff.2 fun t => (measurable_drive_W_at t).comp hDm)
      (measurable_drive_life.comp hDm)
  refine StageLaw.measurable_of_comap ?_
  simp only [Function.comp_def]
  refine hDm.prodMk (hηm.prodMk ?_)
  convert measurable_const (a := true) using 1
  funext ω
  exact decide_eq_true (StageLaw.continuous_creg _)

open Sec5.Markov Sec7 LocalExt Restart.DomainMarkov in
/-- **The paired law of the restart.** -/
theorem ae_paired_restart {κ : ℝ} (hκ : 0 < κ) {w : Word} {Ω : Type}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    {h : Ω → HField}
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0))
    (K : Ω → DrivingHist w.left.length w.right.length) (hKm : Measurable[hT.measurableSpace] K)
    (hK : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
      K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω)
    (v : Ω → Word) (hvL : ∀ ω, (v ω).left.length = w.left.length)
    (hvR : ∀ ω, (v ω).right.length = w.right.length)
    (hxL : ∀ ω i, (v ω).xL i = VL (Fin.cast (hvL ω) i) (T ω) ω - W (T ω) ω)
    (hxR : ∀ ω j, (v ω).xR j = VR (Fin.cast (hvR ω) j) (T ω) ω - W (T ω) ω)
    (hρL : ∀ ω i, (v ω).ρL i = w.ρL (Fin.cast (hvL ω) i))
    (hρR : ∀ ω j, (v ω).ρR j = w.ρR (Fin.cast (hvR ω) j)) :
    ∀ᵐ ω₀ ∂P, (T ω₀ : ℝ≥0∞) < ζ ω₀ → (v ω₀).ordered →
      (condExpKernel P hT.measurableSpace ω₀).map (fun ω =>
        ((stageOfC (v ω₀) (restartDrv W T)
          (fun i => restartMark (VL (Fin.cast (hvL ω₀) i)) W T)
          (fun j => restartMark (VR (Fin.cast (hvR ω₀) j)) W T) (restartLife ζ T) ω).path,
         restartField κ (h ω, K ω))) = paired κ (v ω₀) := by
  have hres := kernelRestartCouplingStatement hκ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h hC hX T
    hT K hKm hK
  filter_upwards [ae_isCoupledLaw_restart hκ hC hX T hT K hKm hK v hvL hvR hxL hxR hρL hρR, hres]
    with ω₀ hω₀ hres hlt hord
  have hμ := hω₀ hlt hord
  have hcoup : coupled κ (v ω₀) = _ :=
    N2_3.isCoupledLaw_unique hκ hord (Classical.epsilon_spec ⟨_, hμ⟩) hμ
  obtain ⟨𝓕', W', VL', VR', B', ζ', hC', hae⟩ := hres hlt
  have hC'' := isOptionalHullCoupling_cast (hvL ω₀) (hvR ω₀) (xL' := (v ω₀).xL)
    (xR' := (v ω₀).xR) (ρL' := (v ω₀).ρL) (ρR' := (v ω₀).ρR) (hxL ω₀) (hxR ω₀) (hρL ω₀)
    (hρR ω₀) hC'
  have hGm : AEMeasurable (fun ω =>
      (stageOfC (v ω₀) (restartDrv W T)
        (fun i => restartMark (VL (Fin.cast (hvL ω₀) i)) W T)
        (fun j => restartMark (VR (Fin.cast (hvR ω₀) j)) W T) (restartLife ζ T) ω,
       restartField κ (h ω, K ω))) (condExpKernel P hT.measurableSpace ω₀) := by
    refine ⟨fun ω => (stageOfC (v ω₀) W' (fun i => VL' (Fin.cast (hvL ω₀) i))
        (fun j => VR' (Fin.cast (hvR ω₀) j)) ζ' ω, restartField κ (h ω, K ω)),
      (measurable_stageOfC hC'').prodMk ((measurable_restartField κ).comp
        (hC.2.1.prodMk (hKm.mono hT.measurableSpace_le le_rfl))), ?_⟩
    filter_upwards [hae] with ω ⟨hζ, hrest⟩
    refine Prod.ext ?_ rfl
    exact (stageOfC_congr (v ω₀) hζ (fun t ht => (hrest t (hζ ▸ ht)).1)
      (fun i t ht => (hrest t (hζ ▸ ht)).2.1 _) (fun j t ht => (hrest t (hζ ▸ ht)).2.2 _)).symm
  have hF := N4_1.aemeasurable_pathPair hκ hord
  rw [hcoup] at hF
  unfold paired
  rw [hcoup, AEMeasurable.map_map_of_aemeasurable hF hGm]
  rfl

/-- **From conditional laws to an almost sure statement.** -/
theorem ae_mem_of_kernel_law {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {S : Type} [TopologicalSpace S] [SecondCountableTopology S] [T1Space S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {d : Ω → S} (hd : Measurable[m] d) {F : Set Ω}
    (hF : MeasurableSet[m] F) {Z : Type} [MeasurableSpace Z] {Y : Ω → Z} (hY : Measurable Y)
    {ν : S → Measure Z} (hlaw : ∀ᵐ ω₀ ∂P, ω₀ ∈ F → (condExpKernel P m ω₀).map Y = ν (d ω₀))
    {M : Set S} (hM : MeasurableSet M) {E : Set Z} (hE : MeasurableSet E)
    (hν : ∀ x ∈ M, ∀ᵐ z ∂ν x, z ∈ E) :
    ∀ᵐ ω ∂P, ω ∈ F → d ω ∈ M → Y ω ∈ E := by
  set A : Set (S × Ω) := (Mᶜ ×ˢ univ) ∪ (univ ×ˢ (Y ⁻¹' E)) with hA
  have hAm : MeasurableSet A :=
    (hM.compl.prod MeasurableSet.univ).union (MeasurableSet.univ.prod (hY hE))
  have h := Theorem14.Disintegrate.ae_imp_of_ae_condExpKernel_param (P := P) hm hd hAm hF ?_
  · filter_upwards [h] with ω hω hωF hωM
    rcases hω hωF with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd hωM h1
    · exact h2
  · filter_upwards [hlaw] with ω₀ hω₀ hω₀F
    by_cases hx : d ω₀ ∈ M
    · have h1 := hν _ hx
      rw [← hω₀ hω₀F] at h1
      have h2 := (ae_map_iff hY.aemeasurable hE).1 h1
      filter_upwards [h2] with ω hω
      exact Or.inr ⟨trivial, hω⟩
    · exact Eventually.of_forall fun ω => Or.inl ⟨hx, trivial⟩

end IGBlueprint.Lib.N4_6
