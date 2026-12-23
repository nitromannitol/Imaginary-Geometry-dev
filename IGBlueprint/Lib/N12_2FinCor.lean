import IGBlueprint.Lib.N12_2FinFwd

/-!
# Node 12.2: the factorization along a chain

`Adm`: the starting level is large enough. `rK`: the kernel of the reference law. `split_int`: 11.4 as an identity of integrals.
`chain_int`: the same along a chain, with weights of the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (CL)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- The starting level is large enough for 11.4. -/
def Adm (S : Sys k p) (D : ℝ) : Prop := S.D₀ ≤ D ∧ p.clearEnds (D - 40 * S.L)

theorem clear_ev (p : Profile) : ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → p.clearEnds D := by
  have h : ∀ s : Side, ∃ B : ℝ, 0 < B ∧ ∀ i, |Real.log ((p.wall s).pos i)| < B := fun s => by
    obtain ⟨B, hB⟩ := (Set.finite_range fun i => |Real.log ((p.wall s).pos i)|).bddAbove
    exact ⟨max B 0 + 1, by positivity, fun i => by
      have := hB ⟨i, rfl⟩
      exact (this.trans (le_max_left _ _)).trans_lt (lt_add_one _)⟩
  choose B h0 h1 using h
  refine ⟨max (B .left) (B .right), fun D hD => ⟨(h0 .left).trans_le ((le_max_left _ _).trans hD), fun s i => ?_⟩⟩
  cases s
  · exact (h1 _ i).trans_le ((le_max_left _ _).trans hD)
  · exact (h1 _ i).trans_le ((le_max_right _ _).trans hD)

theorem adm_ev (S : Sys k p) : ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → Adm S D := by
  obtain ⟨D₁, h⟩ := clear_ev p
  exact ⟨max S.D₀ (D₁ + 40 * S.L), fun D hD => ⟨(le_max_left _ _).trans hD, h _ (by linarith [(le_max_right _ _).trans hD])⟩⟩

/-! ### The kernels of 11.4 -/

/-- The kernel of the reference law. -/
def rK (F : Factors) (hF : F.finite) : Kernel Curve Output :=
  (⟨F.first, hF.1⟩ : Kernel Curve Walks) ⊗ₖ ((⟨F.second, hF.2.1⟩ : Kernel Walks Curve).comap Prod.snd measurable_snd)

/-- The kernel of the ends. -/
def oK (F : Factors) (hF : F.finite) : Kernel (Curve × Ends × Output) Remainders := ⟨_, hF.2.2.1⟩

variable {F : Factors} (hF : F.finite)

instance sf_o : IsSFiniteKernel (oK F hF) := sfin fun _ => hF.2.2.2.2.2 _ _ _

theorem mk_kernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsSFiniteKernel κ] :
    Measurable fun x => (κ x).map (Prod.mk x) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h : ∀ x, (κ x).map (Prod.mk x) B = κ x (Prod.mk x ⁻¹' B) := fun x => Measure.map_apply measurable_prodMk_left hB
  simp only [h]
  exact Kernel.measurable_kernel_prodMk_left hB

instance sf_r : IsSFiniteKernel (rK F hF) := by
  have h1 : IsSFiniteKernel (⟨F.first, hF.1⟩ : Kernel Curve Walks) := sfin hF.2.2.2.1
  have h2 : IsSFiniteKernel (⟨F.second, hF.2.1⟩ : Kernel Walks Curve) := sfin hF.2.2.2.2.1
  unfold rK; infer_instance

theorem rK_eq (X : Curve) : rK F hF X = F.reference X := by
  have h1 : IsSFiniteKernel (⟨F.first, hF.1⟩ : Kernel Curve Walks) := sfin hF.2.2.2.1
  have h2 : IsSFiniteKernel (⟨F.second, hF.2.1⟩ : Kernel Walks Curve) := sfin hF.2.2.2.2.1
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  unfold rK Factors.reference
  rw [Kernel.lintegral_compProd _ _ _ hf]
  exact (lint_joint (K := F.second) (mk_kernel (⟨F.second, hF.2.1⟩ : Kernel Walks Curve)).aemeasurable hf).symm

include hF in
theorem lint_ref' {μ : Measure Curve} {f : Curve × Output → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂joint μ F.reference = ∫⁻ x, ∫⁻ y, f (x, y) ∂F.reference x ∂μ := by
  refine lint_joint ?_ hf
  have := mk_kernel (rK F hF)
  simp only [rK_eq] at this
  exact this.aemeasurable

include hF in
theorem lint_total {X : Curve} {a : Ends} {f : Output × Remainders → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂F.total X a = ∫⁻ z, ∫⁻ r, f (z, r) ∂F.outer X a z ∂F.reference X := by
  refine lint_joint ?_ hf
  have h1 := mk_kernel ((oK F hF).comap (fun z : Output => (X, a, z)) (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  exact h1.aemeasurable

/-! ### The identity -/

variable (S : Sys k p) {C : Copy S.A} (hC : C.compatible) {D : ℝ} (hD : Adm S D)
include hC hD

theorem spl : C.split p k S.L D S.M (S.F C D) := (S.split C hC D hD.1 hD.2).1

theorem ms (out extra : Bool) : MeasurableSet (C.mTest S.L D out extra) := (spl S hC hD).1.1 out extra

theorem ws : MeasurableSet (C.wTest p S.L D) := (spl S hC hD).1.2.1

theorem ff : (S.F C D).finite := (spl S hC hD).2.1

/-- The labels of the outputs. -/
theorem os : MeasurableSet (C.wTest p S.L D ×ˢ C.mTest S.L D true false) := (ws S hC hD).prod (ms S hC hD _ _)

theorem split_int {x : Curve} (hx : x ∈ C.mTest S.L D false false) {f : Output × Remainders → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in C.wTest p S.L D ×ˢ C.mTest S.L D true false, f (C.observe p S.L D z) ∂p.forward k x =
      ∫⁻ z, ∫⁻ r, f (z, r) ∂(S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) z
        ∂(S.F C D).reference (C.middle S.L D false x) := by
  rw [← lint_total (ff S hC hD) hf, ← ((spl S hC hD).2.2 x hx).1, Copy.projected, lintegral_map hf (meas_observe S C D)]

omit hC hD in
theorem ind_prod {A B : Type} (E : Set A) (T : Set B) (g : A × B → ℝ≥0∞) (a : A) (b : B) :
    (E ×ˢ T).indicator g (a, b) = E.indicator (fun a => T.indicator (fun z => g (a, z)) b) a := by
  by_cases h1 : a ∈ E <;> by_cases h2 : b ∈ T
  · rw [indicator_of_mem (show (a, b) ∈ E ×ˢ T from ⟨h1, h2⟩), indicator_of_mem h1, indicator_of_mem h2]
  · rw [indicator_of_notMem (fun h : (a, b) ∈ E ×ˢ T => h2 h.2), indicator_of_mem h1, indicator_of_notMem h2]
  · rw [indicator_of_notMem (fun h : (a, b) ∈ E ×ˢ T => h1 h.1), indicator_of_notMem h1]
  · rw [indicator_of_notMem (fun h : (a, b) ∈ E ×ˢ T => h1 h.1), indicator_of_notMem h1]

/-- **The factorization along a chain.** -/
theorem chain_int (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {P : Measure Chain} (hP : StripChain p k P) {E : Set Pst}
    (hE : MeasurableSet E) (hE' : ∀ y ∈ E, y.1 ∈ C.mTest S.L D false false) {f : Pst × (Output × Remainders) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X in (fun X : Chain => X.past 0) ⁻¹' E, (C.wTest p S.L D ×ˢ C.mTest S.L D true false).indicator (M := ℝ≥0∞)
        (fun z => f (X.past 0, C.observe p S.L D z)) ((X 0).walks p k, X.old 1) ∂P =
      ∫⁻ X in (fun X : Chain => X.past 0) ⁻¹' E, ∫⁻ z, ∫⁻ r, f (X.past 0, (z, r))
        ∂(S.F C D).outer (C.middle S.L D false (X.old 0)) (C.missing S.L D false (X.old 0)) z
        ∂(S.F C D).reference (C.middle S.L D false (X.old 0)) ∂P := by
  obtain ⟨κ, hκ, h1, h2⟩ := fwd_ker hk hp hw hP 0
  have mE : MeasurableSet ((fun X : Chain => X.past 0) ⁻¹' E) := measurable_past 0 hE
  have mT := os S hC hD
  set T : Set Output := C.wTest p S.L D ×ˢ C.mTest S.L D true false
  set g : Pst × Output → ℝ≥0∞ := fun q => f (q.1, C.observe p S.L D q.2) with hg
  have mg : Measurable g := hf.comp (measurable_fst.prodMk ((meas_observe S C D).comp measurable_snd))
  have h3 := h2.test _ (mg.indicator (hE.prod mT))
  rw [← lintegral_indicator mE, ← lintegral_indicator mE]
  refine Eq.trans (lintegral_congr fun X => ?_) (h3.trans (lintegral_congr_ae ?_))
  · exact (ind_prod E T g (X.past 0) ((X 0).walks p k, X.old 1)).symm
  · filter_upwards [h1] with X hκX
    have h4 := fun hX => split_int S hC hD (hE' (X.past 0) hX) (f := fun t => f (X.past 0, t)) (hf.comp measurable_prodMk_left)
    show ∫⁻ z, _ ∂κ (X.old 0) = _
    rw [hκX]
    simp only [ind_prod]
    by_cases hX : X.past 0 ∈ E
    · rw [indicator_of_mem (show X ∈ (fun X : Chain => X.past 0) ⁻¹' E from hX)]
      simp only [indicator_of_mem hX]
      refine Eq.trans ?_ (h4 hX)
      rw [← lintegral_indicator mT]
      rfl
    · rw [indicator_of_notMem (show X ∉ (fun X : Chain => X.past 0) ⁻¹' E from hX)]
      simp only [indicator_of_notMem hX, lintegral_zero]

end IGBlueprint.Lib.N12_2Fin
