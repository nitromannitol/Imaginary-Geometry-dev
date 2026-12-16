import IGBlueprint.Lib.N2_3Stage
import InteractingSLE.Spec.Exist.Param12Kernel
import InteractingSLE.Spec.Exist.StagedCongr
import InteractingSLE.Spec.Exist.TransferHull
import InteractingSLE.Spec.Seal.Final
import InteractingSLE.Frozen.Spec.exists_isOptionalHullCoupling

/-!
# Node 2.3, clause 1: existence and uniqueness of the coupled law

* `isOptionalHullCoupling_congr`: the optional hull coupling survives replacing the killed driving
  `(W, V^L, V^R, ζ)` by one that agrees with it almost surely before the lifetime and is again an
  integrated evolution (Leo's `Exist.Staged.IsOptionalHullCoupling.congr_ae`, with the force paths
  changed too).
* `exists_isCoupledLaw`: from Leo's IG I coupling (Theorem 1.1), freezing the paths at the lifetime
  (`StageLaw.driveOf`) and reading the trace off the driver (`StageLaw.ctrace`).
* `isCoupledLaw_unique`: two coupled laws are equal. Leo's common graph of the killed histories of
  two couplings (`Determination.exists_common_graph`, from Theorems 1.2–1.3) reads both stages off
  the field by one map (`N2_3.stageOfPaths_eq`), and the field law is the same
  (`Determination.map_field_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_3

open IGBlueprint InteractingSLE

/-! ### The optional hull coupling under modification before the lifetime -/

theorem isOptionalHullCoupling_congr {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 𝓕' : Filtration ℝ≥0 mΩ} {W W' : ℝ≥0 → Ω → ℝ} {VL VL' : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR VR' : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ ζ' : Ω → ℝ≥0∞}
    {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}
    (hC : IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 W VL VR B ζ h)
    (hE' : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕' W' VL' VR' B ζ')
    (hX' : IsMeasurableKilledDriving W' VL' VR' ζ')
    (hagree : ∀ᵐ ω ∂P, Exist.AgreeBefore W W' VL VL' VR VR' ζ ζ' ω) :
    IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕' W' VL' VR' B ζ' h := by
  obtain ⟨-, hhm, hgff, hX, hcl⟩ := hC
  refine ⟨hE', hhm, hgff, hX', fun τ hτ hτζ => ?_⟩
  have hfilt : drivingFiltration P hX = drivingFiltration P hX' :=
    Exist.drivingFiltration_congr_ae hX hX' hagree
  have hτ₀ : IsStoppingTime (drivingFiltration P hX) τ := by rw [hfilt]; exact hτ
  have hσ : hτ₀.measurableSpace = hτ.measurableSpace := Exist.measurableSpace_congr hfilt hτ₀ hτ
  obtain ⟨hloc, hform⟩ := hcl τ hτ₀ (by
    filter_upwards [hτζ, hagree] with ω h1 hω
    rw [← hω.1]; exact h1)
  have hgood : ∀ᵐ ω ∂P, (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) < ζ ω ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      W' t ω = W t ω ∧ (∀ i, VL' i t ω = VL i t ω) ∧ ∀ j, VR' j t ω = VR j t ω := by
    filter_upwards [hτζ, hagree] with ω h1 hω
    refine ⟨?_, hω.2⟩
    rw [← hω.1, Exist.Staged.coe_untopD_of_lt h1]; exact h1
  refine ⟨Exist.Staged.IsLocalSet.congr_ae hloc (hgood.mono fun ω hω =>
    Exist.Staged.fwdHull_eq_of_agree (fun t ht => (hω.2 t ht).1) hω.1), ?_⟩
  intro u' hu' φ
  set dL : Ω → Fin nL → ℝ := fun ω i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω
  set dR : Ω → Fin nR → ℝ := fun ω j => VR j ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω
  set dL' : Ω → Fin nL → ℝ := fun ω i => VL' i ((τ ω).untopD 0) ω - W' ((τ ω).untopD 0) ω
  set dR' : Ω → Fin nR → ℝ := fun ω j => VR' j ((τ ω).untopD 0) ω - W' ((τ ω).untopD 0) ω
  set u : Ω → ℂ → ℝ := fun ω => if dL' ω = dL ω ∧ dR' ω = dR ω then u' ω else
    (Spec.Provider.existsUnique_isBoundedHarmonicExtension_forceBoundaryData (κ := κ) (ρL := ρL)
      (ρR := ρR) (vL := dL ω) (vR := dR ω)).choose with hudef
  have hu : ∀ ω, IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR (dL ω) (dR ω))
      (forceJumpSet (dL ω) (dR ω)) (u ω) := by
    intro ω
    by_cases hω : dL' ω = dL ω ∧ dR' ω = dR ω
    · have := hu' ω
      change IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR (dL' ω) (dR' ω))
        (forceJumpSet (dL' ω) (dR' ω)) (u' ω) at this
      rw [hω.1, hω.2] at this
      simp only [hudef, if_pos hω]
      exact this
    · simp only [hudef, if_neg hω]
      exact (Spec.Provider.existsUnique_isBoundedHarmonicExtension_forceBoundaryData (κ := κ)
        (ρL := ρL) (ρR := ρR) (vL := dL ω) (vR := dR ω)).choose_spec.1
  have hold := hform u hu φ
  rw [hσ] at hold
  filter_upwards [hold, hgood] with ω hω ⟨hτω, hv⟩ hdisj
  have hW : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → W' t ω = W t ω := fun t ht => (hv t ht).1
  have hhull := Exist.Staged.fwdHull_eq_of_agree hW hτω
  have hEq := Exist.Staged.eqOn_Icc_of_agree hW hτω
  have hd : dL' ω = dL ω ∧ dR' ω = dR ω := by
    obtain ⟨h1, h2, h3⟩ := hv _ hτω
    exact ⟨funext fun i => by simp only [dL, dL', h1, h2],
      funext fun j => by simp only [dR, dR', h1, h3]⟩
  rw [hhull] at hdisj
  rw [hω hdisj]
  have huω : u ω = u' ω := by simp only [hudef, if_pos hd]
  have hint : (∫ z, couplingMean κ (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0) (u' ω) z * φ z) =
      ∫ z, couplingMean κ (fun s : ℝ => W' s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0) (u' ω) z * φ z := by
    congr 1
    funext z
    congr 1
    exact Sec7.Lemma71B.couplingMean_congr ((τ ω).untopD 0).2 hEq κ (u' ω) z
  rw [huω, Exist.Staged.loewnerGreenEnergy_congr hEq, hint]

/-! ### Existence of the coupled law -/

theorem exists_isCoupledLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∃ μ, IsCoupledLaw k w μ := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, W, VL, VR, B, ζ, h, hC⟩ :=
    InteractingSLE.exists_isOptionalHullCoupling.{0} k hk w.xL w.xR w.ρL w.ρR hw
  have hE := hC.1
  set D : Ω → Drive := StageLaw.driveOf w W VL VR ζ with hD
  have hDm : Measurable D := StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨hEv, hfrz⟩ := StageLaw.evolves_driveOf hk hE
  have hgood : ∀ᵐ ω ∂P, StageLaw.Good k w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) := by
    filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hk]
      with ω hp hl
    exact StageLaw.mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
      exact ⟨a, b, c, hh⟩
  let X : Ω → Stage := fun ω => { toDrive := D ω, η := StageLaw.ctrace (D ω) }
  have hηm : Measurable fun ω => (X ω).η :=
    measurable_ctrace_comp (measurable_pi_iff.2 fun t => (measurable_drive_W_at t).comp hDm)
      (measurable_drive_life.comp hDm)
  have hXm : Measurable X := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hDm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    exact decide_eq_true (StageLaw.continuous_creg _)
  have hE' : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P (usualAugmentation 𝓕 P)
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun j t ω => (X ω).toDrive.right w j t) B (fun ω => (X ω).life) := hEv.2
  have hX' := isMeasurableKilledDriving_of (w := w) hDm
  have hC' : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P (usualAugmentation 𝓕 P)
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun j t ω => (X ω).toDrive.right w j t) B (fun ω => (X ω).life) h := by
    refine isOptionalHullCoupling_congr hC hE' hX' ?_
    filter_upwards [hgood] with ω hω
    exact ⟨rfl, fun t ht => hω.2.2 t ht⟩
  have hgen : ∀ᵐ ω ∂P, (X ω).generated := by
    have h13 := InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace
      (hE := hE') hk hw
    filter_upwards [h13, hfrz, hE'.2.2.2.2] with ω h1 h2 h3
    obtain ⟨-, η₀, hη, hinf⟩ := h1
    exact StageLaw.generated_ctrace hη h2.1 h3.1 hinf
  refine ⟨P.map fun ω => (X ω, h ω), ⟨Ω, mΩ, P⟩, X, h,
    ⟨hXm, ⟨usualAugmentation 𝓕 P, B, hP, hC', hgen.mono fun ω hω => hω.1⟩, ?_⟩,
    (hXm.prodMk hC.2.1).aemeasurable, rfl⟩
  filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, h2⟩

/-! ### Uniqueness of the coupled law -/

/-- Leo's Theorem 1.2 as the named input of the determination results. -/
theorem theorem12 : InteractingSLE.Exist.Theorem12Statement.{0} := by
  intro κ hκ nL nR xL xR ρL ρR hF Ω mΩ P _ 𝓕 W VL VR B ζ hh hC
  exact InteractingSLE.Seal.Final.exists_measurable_lifetime_trace_eq_comp_field hκ hF hC

/-- Leo's Theorem 1.3 as the named input of the determination results. -/
theorem theorem13 : InteractingSLE.Exist.Theorem13Statement.{0} := by
  intro a ha nL nR xL xR ρL ρR hF Ω mΩ P _ 𝓕 W VL VR B ζ hE
  exact InteractingSLE.Seal.Final.IsIntegratedSLEEvolution_ae_exists_isGeneratingTrace ha hF hE

/-- A coupled law, with the data of one completed coupling. -/
theorem isCoupledLaw_data {k : ℝ} {w : Word} {μ : Measure (Stage × HField)}
    (hμ : IsCoupledLaw k w μ) :
    ∃ (e : Experiment) (X : e.space → Stage) (h : e.space → HField) (F : Filtration ℝ≥0 e.sigma)
      (B : ℝ≥0 → e.space → ℝ), IsProbabilityMeasure e.law ∧ Measurable X ∧
      IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR e.law F (fun t ω => (X ω).W t)
        (fun i t ω => (X ω).toDrive.left w i t) (fun j t ω => (X ω).toDrive.right w j t) B
        (fun ω => (X ω).life) h ∧
      (∀ᵐ ω ∂e.law, Regular w (X ω)) ∧ μ = e.law.map fun ω => (X ω, h ω) := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, -⟩, hae⟩, -, rfl⟩ := hμ
  refine ⟨e, X, h, F, B, hP, hXm, hC, ?_, rfl⟩
  filter_upwards [hae, hC.1.2.2.2.2] with ω hω hp
  exact ⟨hω.1, hω.2, hp.1, hp.2.1, hp.2.2.1⟩

/-- **The coupled law of an ordered word is unique.** -/
theorem isCoupledLaw_unique {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {μ ν : Measure (Stage × HField)} (hμ : IsCoupledLaw k w μ) (hν : IsCoupledLaw k w ν) :
    μ = ν := by
  obtain ⟨e₁, X₁, h₁, F₁, B₁, hP₁, -, hC₁, hr₁, rfl⟩ := isCoupledLaw_data hμ
  obtain ⟨e₂, X₂, h₂, F₂, B₂, hP₂, -, hC₂, hr₂, rfl⟩ := isCoupledLaw_data hν
  have hdet : InteractingSLE.LP.HasFieldDeterminedHistories.{0} k w.xL w.xR w.ρL w.ρR :=
    InteractingSLE.Exist.Param12.hasFieldDeterminedHistories theorem12 theorem13 hk hw
  obtain ⟨Ψ, hΨ, g₁, g₂⟩ := InteractingSLE.Determination.exists_common_graph hdet hC₁ hC₂
  set G : HField → Stage × HField := fun f => (stageOfPaths w (Ψ f), f) with hG
  have hGm : Measurable G := (measurable_stageOfPaths.comp hΨ).prodMk measurable_id
  have a₁ : (fun ω => (X₁ ω, h₁ ω)) =ᵐ[e₁.law] G ∘ h₁ := by
    filter_upwards [g₁, hr₁] with ω hω hr
    exact Prod.ext (stageOfPaths_eq hr ⟨hω.1, hω.2⟩).symm rfl
  have a₂ : (fun ω => (X₂ ω, h₂ ω)) =ᵐ[e₂.law] G ∘ h₂ := by
    filter_upwards [g₂, hr₂] with ω hω hr
    exact Prod.ext (stageOfPaths_eq hr ⟨hω.1, hω.2⟩).symm rfl
  rw [Measure.map_congr a₁, Measure.map_congr a₂, ← Measure.map_map hGm hC₁.2.1,
    ← Measure.map_map hGm hC₂.2.1, InteractingSLE.Determination.map_field_eq hC₁ hC₂]

theorem existsUnique_isCoupledLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∃! μ, IsCoupledLaw k w μ := by
  obtain ⟨μ, hμ⟩ := exists_isCoupledLaw hk hw
  exact ⟨μ, hμ, fun ν hν => isCoupledLaw_unique hk hw hν hμ⟩

/-- **Clause 1 of node 2.3.** -/
theorem clause1 : ∀ q : ℝ, 0 < q → ∀ w : Word, w.ordered →
    (∃! μ, IsCoupledLaw q w μ) ∧ (∃! ν, IsStageLaw q w ν) :=
  fun _ hq _ hw => ⟨existsUnique_isCoupledLaw hq hw, existsUnique_isStageLaw hq hw⟩

end IGBlueprint.Lib.N2_3
