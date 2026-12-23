import IGBlueprint.Fields
import IGBlueprint.Lib.N22_1FinGerm
import IGBlueprint.Lib.N30_2CompletedMultiplier
import SupercriticalConformalCovariance.Markov.GeneralExtLaw
import SupercriticalConformalCovariance.Markov.AnchoredProcess
import InteractingSLE.GFF.Markov

/-!
# Node 25.1: one Hilbert space for all windows

All Dirichlet spaces are realized inside the square-integrable functions of one fixed whole-plane
field `gm`. For a window `W`, `rg W` is the closed span of the Dirichlet pairings `gd f` with
`f ∈ C_c^∞(W)`, and `rv W φ` is the Riesz vector in `rg W` of the functional `f ↦ ∫ φ f`. Its
squared norm is the Green covariance of `W`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovGermVer LQGMetric.MarkovGauss LQGMetric.MarkovZB
  LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovNorm LQGMetric.MarkovGerm
  LQGMetric.Blueprint QuantumZipper
  QuantumZipper.K3 SupercriticalConformalCovariance.Markov

/-! ### The fixed model -/

def Ωm : Type := GFFExist.exists_normalizedWPGFF.choose
instance mΩm : MeasurableSpace Ωm := GFFExist.exists_normalizedWPGFF.choose_spec.choose
def Qm : Measure Ωm := GFFExist.exists_normalizedWPGFF.choose_spec.choose_spec.choose
instance : IsProbabilityMeasure Qm :=
  GFFExist.exists_normalizedWPGFF.choose_spec.choose_spec.choose_spec.choose
def gm : Ωm → DistC :=
  GFFExist.exists_normalizedWPGFF.choose_spec.choose_spec.choose_spec.choose_spec.choose
theorem hgm : IsNormalizedWPGFF gm Qm :=
  GFFExist.exists_normalizedWPGFF.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

abbrev HH := Lp ℝ 2 Qm

/-- The Dirichlet pairing with a compactly supported smooth function. -/
def gd : zsSub ((⊤ : Opens ℂ) : Set ℂ) →ₗ[ℝ] HH := cmLin hgm.1 ⊤

/-- `C_c^∞(W)` inside `C_c^∞(ℂ)`. -/
def up {W : Set ℂ} (f : zsSub W) : zsSub ((⊤ : Opens ℂ) : Set ℂ) :=
  ⟨f.1, f.2.1, f.2.2.1, subset_univ _⟩

def rg (W : Opens ℂ) : Submodule ℝ HH := cmRange hgm.1 W

def rv (W : Opens ℂ) (φ : TestC) : HH := extVec hgm.1 W ((W : Set ℂ).indicator φ)

theorem isClosed_rg (W : Opens ℂ) : IsClosed (rg W : Set HH) := isClosed_cmRange hgm.1 W

instance (W : Opens ℂ) : CompleteSpace (rg W) := (isClosed_rg W).completeSpace_coe

theorem cmLin_eq_gd {W : Opens ℂ} (f : zsSub (W : Set ℂ)) : cmLin hgm.1 W f = gd (up f) := rfl

theorem gd_mem {W : Opens ℂ} (f : zsSub (W : Set ℂ)) : gd (up f) ∈ rg W :=
  ⟨gradLin W f, cmIso_gradLin hgm.1 W f⟩

theorem norm_gd_sq (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : ‖gd f‖ ^ 2 = gradEnergy f.1 :=
  norm_cmLin_sq hgm.1 ⊤ f

/-- Elements of `rg W` are limits of Dirichlet pairings. -/
theorem exists_seq_rg {W : Opens ℂ} {v : HH} (hv : v ∈ rg W) :
    ∃ f : ℕ → zsSub (W : Set ℂ), Tendsto (fun n => gd (up (f n))) atTop (𝓝 v) := by
  obtain ⟨u, rfl⟩ := hv
  obtain ⟨g, hg, hgu⟩ := mem_closure_iff_seq_limit.1 (denseRange_gradLin (U := W) u)
  choose f hf using hg
  refine ⟨f, ((((cmIso hgm.1 W).continuous.tendsto u).comp hgu)).congr fun n => ?_⟩
  rw [Function.comp_apply, ← hf n, cmIso_gradLin]
  rfl

theorem rg_le_of_closed {W : Opens ℂ} {S : Submodule ℝ HH} (hS : IsClosed (S : Set HH))
    (h : ∀ f : zsSub (W : Set ℂ), gd (up f) ∈ S) : rg W ≤ S := fun v hv => by
  obtain ⟨f, hf⟩ := exists_seq_rg hv
  exact hS.mem_of_tendsto hf (Eventually.of_forall fun n => h _)

theorem rg_mono {W W' : Opens ℂ} (h : W ≤ W') : rg W ≤ rg W' :=
  rg_le_of_closed (isClosed_rg W') fun f =>
    gd_mem (W := W') ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans h⟩

/-- Two vectors having the same pairings with `gd f` have the same pairings with `rg W`. -/
theorem inner_congr_rg {W : Opens ℂ} {a b : HH}
    (h : ∀ f : zsSub (W : Set ℂ), ⟪a, gd (up f)⟫ = ⟪b, gd (up f)⟫) {v : HH} (hv : v ∈ rg W) :
    ⟪a, v⟫ = ⟪b, v⟫ := by
  obtain ⟨f, hf⟩ := exists_seq_rg hv
  exact tendsto_nhds_unique (tendsto_const_nhds.inner hf)
    ((tendsto_const_nhds.inner hf).congr fun n => (h (f n)).symm)

theorem eq_of_inner_gd {W : Opens ℂ} {a b : HH} (ha : a ∈ rg W) (hb : b ∈ rg W)
    (h : ∀ f : zsSub (W : Set ℂ), ⟪a, gd (up f)⟫ = ⟪b, gd (up f)⟫) : a = b := by
  have h1 := inner_congr_rg h (sub_mem ha hb)
  have h2 : ⟪a - b, a - b⟫ = 0 := by rw [inner_sub_left, h1, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)

theorem rv_mem (W : Opens ℂ) (φ : TestC) : rv W φ ∈ rg W := ⟨_, rfl⟩

theorem inner_rv_gd {W : Opens ℂ} (hW : ZBAdmissible W) (φ : TestC) (f : zsSub (W : Set ℂ)) :
    ⟪rv W φ, gd (up f)⟫ = ∫ x, φ x * f.1 x := by
  by_cases hne : (W : Set ℂ).Nonempty
  · have hpos := exists_pos_energy_zeroSpace_m7d W.isOpen hne
    rw [← cmLin_eq_gd, ← cmIso_gradLin, rv, extVec, LinearIsometry.inner_map_map,
      Submodule.coe_inner]
    exact inner_rieszFun_indicator_gradFeat hgm.1 hW hpos φ f.2
  · have h0 : f = 0 := Subtype.ext (funext fun x => image_eq_zero_of_notMem_tsupport
      fun hx => hne ⟨x, f.2.2.2 hx⟩)
    have h1 : up f = 0 := by rw [h0]; rfl
    rw [h1, map_zero, inner_zero_right, h0]
    simp

theorem inner_rv_rv {W : Opens ℂ} (hW : ZBAdmissible W) (φ ψ : TestC) :
    ⟪rv W φ, rv W ψ⟫ = greenCov (W : Set ℂ) φ ψ := by
  change _ = zeroGFFTestCov (W : Set ℂ) φ ψ
  rw [rv, rv, extVec, extVec, LinearIsometry.inner_map_map, Submodule.coe_inner,
    ← InteractingSLE.GFF.zeroGFFTestCov_indicator W φ.continuous φ.hasCompactSupport
      ψ.continuous ψ.hasCompactSupport]
  exact inner_rieszFun (admissible_indicator_test hgm.1 hW φ) (admissible_indicator_test hgm.1 hW ψ)

theorem norm_rv_sq {W : Opens ℂ} (hW : ZBAdmissible W) (φ : TestC) :
    ‖rv W φ‖ ^ 2 = greenCov (W : Set ℂ) φ φ := by
  rw [← inner_rv_rv hW, real_inner_self_eq_norm_sq]

theorem integrable_test_mul {U : Opens ℂ} (φ : TestOn U) {f : ℂ → ℝ} (hf : Continuous f) :
    Integrable fun x => φ x * f x :=
  (φ.continuous.mul hf).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

theorem rv_add {W : Opens ℂ} (hW : ZBAdmissible W) (φ ψ : TestC) :
    rv W (φ + ψ) = rv W φ + rv W ψ :=
  eq_of_inner_gd (rv_mem _ _) (add_mem (rv_mem _ _) (rv_mem _ _)) fun f => by
    rw [inner_add_left, inner_rv_gd hW, inner_rv_gd hW, inner_rv_gd hW, ← integral_add
      (integrable_test_mul φ f.2.1.continuous) (integrable_test_mul ψ f.2.1.continuous)]
    exact integral_congr_ae (ae_of_all _ fun x => add_mul (φ x) (ψ x) _)

theorem rv_smul {W : Opens ℂ} (hW : ZBAdmissible W) (c : ℝ) (φ : TestC) :
    rv W (c • φ) = c • rv W φ :=
  eq_of_inner_gd (rv_mem _ _) (Submodule.smul_mem _ _ (rv_mem _ _)) fun f => by
    rw [inner_smul_left, inner_rv_gd hW, inner_rv_gd hW, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_assoc c (φ x) _)

theorem rv_congr {W : Opens ℂ} (hW : ZBAdmissible W) {φ ψ : TestC}
    (h : ∀ x ∈ (W : Set ℂ), φ x = ψ x) : rv W φ = rv W ψ :=
  eq_of_inner_gd (rv_mem _ _) (rv_mem _ _) fun f => by
    rw [inner_rv_gd hW, inner_rv_gd hW]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ (W : Set ℂ)
    · simp only [h x hx]
    · simp only [image_eq_zero_of_notMem_tsupport fun hx' => hx (f.2.2.2 hx'), mul_zero]

/-- Riesz vectors in nested windows differ by a projection. -/
theorem inner_rv_of_le {W W' : Opens ℂ} (hWW : W ≤ W') (hW' : ZBAdmissible W') (φ : TestC)
    {v : HH} (hv : v ∈ rg W) : ⟪rv W' φ, v⟫ = ⟪rv W φ, v⟫ :=
  inner_congr_rg (fun f => by
    rw [inner_rv_gd (InteractingSLE.GFF.zbAdmissible_mono hWW hW')]
    exact inner_rv_gd hW' φ ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hWW⟩) hv

theorem starProjection_rv {W W' : Opens ℂ} (hWW : W ≤ W') (hW' : ZBAdmissible W') (φ : TestC) :
    (rg W).starProjection (rv W' φ) = rv W φ := by
  have h1 := (rg W).starProjection_apply_mem (rv W' φ)
  refine eq_of_inner_gd h1 (rv_mem _ _) fun f => ?_
  rw [← inner_rv_of_le hWW hW' φ (gd_mem f), Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (gd_mem f)]

theorem norm_rv_le {W W' : Opens ℂ} (hWW : W ≤ W') (hW' : ZBAdmissible W') (φ : TestC) :
    ‖rv W φ‖ ≤ ‖rv W' φ‖ := by
  rw [← starProjection_rv hWW hW']; exact (rg W).norm_starProjection_apply_le _

theorem norm_rv_sub_sq {W W' : Opens ℂ} (hWW : W ≤ W') (hW' : ZBAdmissible W') (φ : TestC) :
    ‖rv W' φ - rv W φ‖ ^ 2 = ‖rv W' φ‖ ^ 2 - ‖rv W φ‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_rv_of_le hWW hW' φ (rv_mem W φ), real_inner_self_eq_norm_sq]
  ring

/-- Riesz vectors converge along an increasing exhaustion. -/
theorem tendsto_rv {W : ℕ → Opens ℂ} {W' : Opens ℂ} (hmono : Monotone W) (hle : ∀ n, W n ≤ W')
    (hsup : (W' : Set ℂ) ⊆ ⋃ n, (W n : Set ℂ)) (hW' : ZBAdmissible W') (φ : TestC) :
    Tendsto (fun n => rv (W n) φ) atTop (𝓝 (rv W' φ)) := by
  have hm : Monotone fun n => rg (W n) := fun a b hab => rg_mono (hmono hab)
  have hcl : (⨆ n, rg (W n)).topologicalClosure = rg W' := by
    refine le_antisymm (Submodule.topologicalClosure_minimal _
      (iSup_le fun n => rg_mono (hle n)) (isClosed_rg W')) ?_
    refine rg_le_of_closed (Submodule.isClosed_topologicalClosure _) fun f => ?_
    refine Submodule.le_topologicalClosure _ ?_
    obtain ⟨n, hn⟩ := f.2.2.1.isCompact.elim_directed_cover (fun n => (W n : Set ℂ))
      (fun n => (W n).isOpen) (f.2.2.2.trans hsup)
      (Monotone.directed_le fun a b hab => hmono hab)
    exact Submodule.mem_iSup_of_mem n (gd_mem (W := W n) ⟨f.1, f.2.1, f.2.2.1, hn⟩)
  have : (⨆ n, rg (W n)).topologicalClosure.HasOrthogonalProjection := by rw [hcl]; infer_instance
  have h := Submodule.starProjection_tendsto_closure_iSup (fun n => rg (W n)) hm (rv W' φ)
  have e : (⨆ n, rg (W n)).topologicalClosure.starProjection (rv W' φ) = rv W' φ :=
    Submodule.starProjection_eq_self_iff.2 (by rw [hcl]; exact rv_mem _ _)
  rw [e] at h
  exact h.congr fun n => starProjection_rv (hle n) hW' φ

/-- The Riesz vector of the Laplacian test of `f` is the Dirichlet pairing of `f`. -/
theorem rv_lap {W : Opens ℂ} (hW : ZBAdmissible W) (f : zsSub (W : Set ℂ)) :
    rv W (cmTest (zsTest f.2)) = gd (up f) := by
  refine eq_of_inner_gd (rv_mem _ _) (gd_mem f) fun g => ?_
  rw [inner_rv_gd hW, ← cmLin_eq_gd, ← cmLin_eq_gd, ← cmIso_gradLin, ← cmIso_gradLin,
    LinearIsometry.inner_map_map]
  exact (inner_gradLin hgm.1 f g).symm

/-! ### Mean-zero pairings of the plane -/

def pr (χ : TestC0) : HH := (memLp_pair hgm.1 χ).toLp (pairProc gm χ)

theorem pr_mem (χ : TestC0) : pr χ ∈ rg ⊤ := by
  obtain ⟨v, hv⟩ := gaussSpace_le_range_cmIso_top hgm.1 (pair_mem_range_cmIso_top hgm.1)
    (toLp_mem_gaussSpace (memLp_pair hgm.1) χ)
  exact ⟨v, hv⟩

theorem inner_pr_gd (χ : TestC0) (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    ⟪pr χ, gd f⟫ = ∫ x, χ.1 x * f.1 x := by
  rw [real_inner_comm]; exact inner_cmLin_pair hgm.1 ⊤ f χ

theorem norm_pr_sq (χ : TestC0) : ‖pr χ‖ ^ 2 = logCov χ.1 χ.1 := norm_pair_sq hgm.1 χ

theorem inner_pr_of_mem {W : Opens ℂ} (hW : ZBAdmissible W) (χ : TestC0) {v : HH}
    (hv : v ∈ rg W) : ⟪pr χ, v⟫ = ⟪rv W χ.1, v⟫ :=
  inner_congr_rg (fun f => by rw [inner_rv_gd hW, inner_pr_gd]; rfl) hv

theorem pr_lap (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : pr (cmTest0 (zsTest f.2)) = gd f := rfl

end IGBlueprint.Lib.N25_1Fin
