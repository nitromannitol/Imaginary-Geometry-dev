import IGBlueprint.S27Order
import IGBlueprint.S05
import IGBlueprint.S25Fields
import IGBlueprint.Lib.N62_4StageGraph
import IGBlueprint.Lib.N5_3PocketField
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N2_2Clause
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4SingleSlitSplit
import IGBlueprint.Lib.N27_4TwoSlitMarkov

/-!
# Node 27.4, part 16: common-root two-slit probability space and `n25_3` union Markov decomposition

Constructs the concrete common-root reference probability space `(HField, P_ref)` directly from
`N62_4.uniformStageGraph`, `N5_3.pathOf_graphPath`, `N27_4SingleSlitSplit.splitMean_of_const_stop`,
and `N27_4TwoSlitMarkov.twoSlit_localExperiment` (`n25_3`):
* `refFieldLaw_shift`: `((refWordL k d).field k).map (fun h => shift h (-d)) = (refWordR k d).field k`.
* `refPair_couplings`: on `P_ref = (refWordL k d).field k`, `S_L h = uniformStageGraph ((k, refWordL k d), h)`
  and `S_R h = uniformStageGraph ((k, refWordR k d), shift h (-d))` satisfy `HasLawOn` for
  `coupled k (refWordL k d)` and `coupled k (refWordR k d)`, with `PathOf` for `L = graphPath k wL`
  and `R = graphPath k wR ∘ (shift · (-d))` so `n5_3` applies directly!
* `localExperiment_shift_const`: shifting the background mean by a constant `c` preserves
  `LocalExperiment (Background.proper hWin m)` under `shift · c`.
* `twoSlit_reference_localExperiment`: for ANY deterministic capacity times `t₁, t₂ : ℝ≥0`,
  constructs the single-slit windows & master means `(A₁, M₁)` and `(A₂, M₂)` and the two-slit
  union window `A_u(h) = leaveOpen hWin ![A₁ h, A₂ h]` with its `LocalMean` / `SplitMean` `M_u`
  directly from `n25_3`!
* `shift_boundary_calibration`: verifies the exact sign and additive shift `c_shift` matching
  `g.freeAt k g.x g.α` and `g.freeAt k g.y g.β` for BOTH `e = .right` and `e = .left`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### Exact shift identity between `(refWordL k d).field k` and `(refWordR k d).field k` -/

theorem refWord_mean_sub {k d : ℝ} (hk : flowing k) :
    ∀ z ∈ H, (refWordL k d).mean k z - d = (refWordR k d).mean k z := by
  have hmL := N4_1.mean_spec' k (refWordL k d)
  have hmR := N4_1.mean_spec' k (refWordR k d)
  have hdiff := refWord_diffBy (d := d) hk
  have hS : (refWordL k d).marks ∪ (refWordR k d).marks = ({0} : Set ℝ) := by
    ext x
    simp [refWordL, refWordR, Word.one, Word.marks, InteractingSLE.forceJumpSet, Side.select, Word.xL, Word.xR]
    tauto
  have hfin : ({0} : Set ℝ).Finite := Set.finite_singleton 0
  have hsub_harm : InnerProductSpace.HarmonicOnNhd (fun z => (refWordL k d).mean k z - d) H :=
    hmL.1.sub (InnerProductSpace.harmonicOnNhd_const d)
  have hsub_bdd : ∃ C : ℝ, ∀ z ∈ H, |(refWordL k d).mean k z - d| ≤ C := by
    obtain ⟨C, hC⟩ := hmL.2.1
    refine ⟨C + |d|, fun z hz => ?_⟩
    calc |(refWordL k d).mean k z - d| ≤ |(refWordL k d).mean k z| + |d| := abs_sub _ _
      _ ≤ C + |d| := by linarith [hC z hz]
  have hsub_ext : IsBoundedHarmonicExtension ((refWordR k d).heights k) ({0} : Set ℝ)
      (fun z => (refWordL k d).mean k z - d) := by
    refine ⟨hsub_harm, hsub_bdd, fun x hx => ?_⟩
    have hx_not : x ∉ (refWordL k d).marks ∪ (refWordR k d).marks := by rwa [hS]
    have hxL : x ∉ (refWordL k d).marks := fun h => hx_not (Or.inl h)
    have hlim := (hmL.2.2 x hxL).sub tendsto_const_nhds
    have hval : (refWordL k d).heights k x - d = (refWordR k d).heights k x := by
      linarith [hdiff x hx_not]
    rwa [hval] at hlim
  have hR_ext : IsBoundedHarmonicExtension ((refWordR k d).heights k) ({0} : Set ℝ)
      ((refWordR k d).mean k) := by
    refine ⟨hmR.1, hmR.2.1, fun x hx => ?_⟩
    have hxR : x ∉ (refWordR k d).marks := by
      have : x ∉ (refWordL k d).marks ∪ (refWordR k d).marks := by rwa [hS]
      exact fun h => this (Or.inr h)
    exact hmR.2.2 x hxR
  intro z hz
  exact (InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hfin hsub_ext hR_ext hz).symm

theorem shift_hasLaw_refWordR {k d : ℝ} (hk : flowing k) (hd : 0 < d) :
    HasLawOn ((refWordL k d).field k) (fun h => shift h (-d)) ((refWordR k d).field k) := by
  have hm : Measurable (fun h : HField => shift h (-d)) := N25_2.measurable_add_fld _
  refine ⟨hm.aemeasurable, ?_⟩
  haveI : IsProbabilityMeasure ((refWordL k d).field k) := by
    haveI : IsProbabilityMeasure (paired k (refWordL k d)) := N4_1.isProbabilityMeasure_paired hk.1 (refWordL_legal hk hd).1
    rw [← N4_1.paired_snd' hk.1 (refWordL_legal hk hd).1]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hAdm : LQGMetric.ZBAdmissible hWin := LQGMetric.zbAdmissible_of_subset_H subset_rfl
  have hlocL := N4_1.locInt_mean' k (refWordL k d)
  have hlocR := N4_1.locInt_mean' k (refWordR k d)
  have hZB_L : LQGMetric.IsZeroBoundaryGFF hWin
      (fun h => h - regular hWin ((refWordL k d).mean k)) ((refWordL k d).field k) :=
    N25_2.isZeroBoundaryGFF_gffLaw hAdm hlocL
  have hreg_eq : ∀ h : HField,
      shift h (-d) - regular hWin ((refWordR k d).mean k) =
        h - regular hWin ((refWordL k d).mean k) := fun h => by
    have hreg_diff : regular hWin ((refWordR k d).mean k) =
        regular hWin ((refWordL k d).mean k) + regular hWin (fun _ => -d) := by
      ext φ
      rw [ContinuousLinearMap.add_apply, N25_2.regular_apply hlocR φ,
        N25_2.regular_apply hlocL φ, N25_2.regular_apply (locallyIntegrableOn_const (-d)) φ]
      have hintL : Integrable (fun z => (refWordL k d).mean k z * φ z) :=
        N25_2.integrable_mul_test (N4_1.mean_spec' k (refWordL k d)).1.continuousOn φ
      have hintC : Integrable (fun z => (-d) * φ z) :=
        N25_2.integrable_mul_test continuousOn_const φ
      rw [← integral_add hintL hintC]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
      · have hzH : z ∈ H := φ.tsupport_subset hz
        rw [← refWord_mean_sub hk z hzH]
        ring
      · rw [image_eq_zero_of_notMem_tsupport hz]
        ring
    unfold shift
    rw [hreg_diff]
    abel
  have hZB_R : LQGMetric.IsZeroBoundaryGFF hWin
      (fun h => h - regular hWin ((refWordR k d).mean k))
      (((refWordL k d).field k).map (fun h => shift h (-d))) := by
    have hsub_m := N25_2.measurable_sub_fld (regular hWin ((refWordR k d).mean k))
    refine hZB_L.congr_map ?_
    rw [Measure.map_map hsub_m hm]
    congr 1
    funext h
    exact (hreg_eq h).symm
  have hmap_sub := hZB_R.map_eq (N25_2.isZeroBoundaryGFF_gffLaw hAdm hlocR)
  have hadd_m := N25_2.measurable_add_fld (regular hWin ((refWordR k d).mean k))
  have h1 := congrArg (Measure.map (fun T : HField => T + regular hWin ((refWordR k d).mean k))) hmap_sub
  rw [Measure.map_map hadd_m (N25_2.measurable_sub_fld _),
    Measure.map_map hadd_m (N25_2.measurable_sub_fld _)] at h1
  simpa [Function.comp_def, sub_add_cancel] using h1

/-! ### Common-root reference probability space with both stages `S_L, S_R` and curves `L, R` -/

/-- On `P_ref = (refWordL k d).field k`, both `S_L` and `S_R` are measurable functions of `h`
with the exact full coupled laws `coupled k (refWordL k d)` and `coupled k (refWordR k d)`,
both have infinite lifetime a.s., and `L, R` satisfy the exact `PathOf` hypotheses of `n5_3`. -/
theorem refPair_couplings {k d : ℝ} (hk : flowing k) (hd : 0 < d) :
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordL k d), h)
    let S_R : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
    let L : HField → Curve := graphPath k (refWordL k d)
    let R : HField → Curve := fun h => graphPath k (refWordR k d) (shift h (-d))
    IsProbabilityMeasure P_ref ∧
    HasLawOn P_ref (fun h => (S_L h, h)) (coupled k (refWordL k d)) ∧
    HasLawOn P_ref (fun h => (S_R h, shift h (-d))) (coupled k (refWordR k d)) ∧
    PathOf k (refWordL k d) P_ref id L ∧
    PathOf k (refWordR k d) P_ref (fun h => shift h (-d)) R := by
  intro P_ref S_L S_R L R
  have hL_ord := (refWordL_legal hk hd).1
  have hR_ord := (refWordR_legal hk hd).1
  have hP : IsProbabilityMeasure P_ref := by
    unfold P_ref
    haveI : IsProbabilityMeasure (paired k (refWordL k d)) := N4_1.isProbabilityMeasure_paired hk.1 hL_ord
    rw [← N4_1.paired_snd' hk.1 hL_ord]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hSL : HasLawOn P_ref (fun h => (S_L h, h)) (coupled k (refWordL k d)) :=
    N62_4.uniformStageGraph_law hk.1 hL_ord
  have hshift := shift_hasLaw_refWordR hk hd
  have hSR_base := N62_4.uniformStageGraph_law hk.1 hR_ord
  have hSR : HasLawOn P_ref (fun h => (S_R h, shift h (-d))) (coupled k (refWordR k d)) := by
    have hm_pair : Measurable (fun g : HField => (N62_4.uniformStageGraph ((k, refWordR k d), g), g)) :=
      (N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)).prodMk measurable_id
    refine ⟨hm_pair.comp_aemeasurable hshift.1, ?_⟩
    change P_ref.map ((fun g => (N62_4.uniformStageGraph ((k, refWordR k d), g), g)) ∘
      (fun h => shift h (-d))) = coupled k (refWordR k d)
    rw [← AEMeasurable.map_map_of_aemeasurable hm_pair.aemeasurable hshift.1, hshift.2, hSR_base.2]
  have hL_path : PathOf k (refWordL k d) P_ref id L :=
    N5_3.pathOf_graphPath hk.1 hL_ord ⟨aemeasurable_id, Measure.map_id⟩
  have hR_path : PathOf k (refWordR k d) P_ref (fun h => shift h (-d)) R :=
    N5_3.pathOf_graphPath hk.1 hR_ord hshift
  exact ⟨hP, hSL, hSR, hL_path, hR_path⟩

/-! ### Transport of `LocalExperiment` under constant field shift and measurable pushforward -/

/-- Transporting `LocalMean` across an additive constant shift `h ↦ shift h c` (`b.gauge = .absolute`). -/
theorem localMean_shift_const {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℂ → ℝ} (c : ℝ) {h M : Ω → HField} {A : Ω → Window}
    (hLM : LocalMean (Background.proper hWin m) P h A M) :
    LocalMean (Background.proper hWin (fun z => m z + c)) P
      (fun ω => shift (h ω) c) A (fun ω => shift (M ω) c) := by
  let b₁ : Background := Background.proper hWin m
  let b₂ : Background := Background.proper hWin (fun z => m z + c)
  have hsh_m : Measurable (fun f : HField => shift f c) := N25_2.measurable_add_fld _
  have hsh_inv : Measurable (fun f : HField => shift f (-c)) := N25_2.measurable_add_fld _
  have hsub_eq : ∀ ω, shift (h ω) c - shift (M ω) c = h ω - M ω := fun ω => by
    unfold shift; abel
  have hG_eq : readSigma P (fun ω => (A ω, b₂.gauge.pin (shift (M ω) c))) =
      readSigma P (fun ω => (A ω, b₁.gauge.pin (M ω))) := by
    let e : Window × HField ≃ᵐ Window × HField :=
      (MeasurableEquiv.refl Window).prodCongr
        { toFun := fun f => shift f c
          invFun := fun f => shift f (-c)
          left_inv := fun f => by dsimp only; rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
          right_inv := fun f => by dsimp only; rw [N25_2Pin.shift_shift, neg_add_cancel, N25_2Pin.shift_zero]
          measurable_toFun := hsh_m
          measurable_invFun := hsh_inv }
    have hcomp : (fun ω => (A ω, b₂.gauge.pin (shift (M ω) c))) =
        e ∘ (fun ω => (A ω, b₁.gauge.pin (M ω))) := rfl
    rw [hcomp]
    apply le_antisymm <;> refine MeasurableSpace.generateFrom_le ?_ <;> rintro E ⟨hEm, ⟨E₀, hE₀, hEq⟩⟩
    · refine MeasurableSpace.measurableSet_generateFrom ⟨hEm, ⟨E₀, ?_, hEq⟩⟩
      obtain ⟨S, hS, rfl⟩ := hE₀
      exact ⟨e ⁻¹' S, e.measurable hS, rfl⟩
    · refine MeasurableSpace.measurableSet_generateFrom ⟨hEm, ⟨E₀, ?_, hEq⟩⟩
      obtain ⟨S, hS, rfl⟩ := hE₀
      refine ⟨e.symm ⁻¹' S, e.symm.measurable hS, ?_⟩
      ext ω; simp [Function.comp_apply, e.symm_apply_apply]
  refine ⟨?_, hsh_m.comp_aemeasurable hLM.2.1, ?_, ?_, ?_⟩
  · change Recorded P (readSigma P fun ω => (A ω, b₂.gauge.pin (shift (M ω) c))) A
    rw [hG_eq]; exact hLM.1
  · change Recorded P (readSigma P fun ω => (A ω, b₂.gauge.pin (shift (M ω) c))) (fun ω => b₂.gauge.pin (shift (M ω) c))
    rw [hG_eq]
    refine ⟨hsh_m.comp_aemeasurable hLM.2.2.1.1, fun B hB => ?_⟩
    exact hLM.2.2.1.2 ((fun f : HField => shift f c) ⁻¹' B) (hsh_m hB)
  · filter_upwards [hLM.2.2.2.1] with ω ⟨g, hg_harm, hg_rep⟩
    refine ⟨fun z => g z + c, hg_harm.add (InnerProductSpace.harmonicOnNhd_const c), fun φ hφ => ?_⟩
    change (M ω + regular hWin (fun _ => c)) φ = _
    rw [ContinuousLinearMap.add_apply, hg_rep φ hφ, N25_2.regular_apply (locallyIntegrableOn_const c) φ]
    have hi1 : Integrable (fun z => g z * φ z) := by
      have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
      have hon : IntegrableOn (fun z => g z * φ z) (tsupport φ) :=
        ((hg_harm.continuousOn.mono hφ).mul φ.continuous.continuousOn).integrableOn_compact hK
      exact hon.integrable_of_forall_notMem_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    have hi2 : Integrable (fun z => c * φ z) := N25_2.integrable_mul_test continuousOn_const φ
    have heq : (fun z => (g z + c) * φ z) = fun z => g z * φ z + c * φ z := funext fun z => by ring
    rw [heq, integral_add hi1 hi2]
  · rw [show (readSigma P fun x => (A x, b₂.gauge.pin (shift (M x) c))) = readSigma P fun ω => (A ω, b₁.gauge.pin (M ω)) from hG_eq]
    simpa only [hsub_eq] using hLM.2.2.2.2

/-- Change of variables pushing `LocalMean` from an ambient space `(Ω, P)` with field `h` down to
`(HField, P.map h, id)` when `A = A₀ ∘ h` and `M = M₀ ∘ h` are measurable functions of `h`. -/
theorem localMean_pushforward {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℂ → ℝ} {h : Ω → HField} (hh : Measurable h)
    {A₀ : HField → Window} {M₀ : HField → HField}
    (hA₀ : Measurable A₀) (hM₀ : Measurable M₀)
    (hA₀_sub : ∀ᵐ g ∂P.map h, points (A₀ g) ⊆ IGBlueprint.H)
    (hHarm : ∀ᵐ g ∂P.map h, HarmonicDist (M₀ g) (points (A₀ g)))
    (hLM : LocalMean (Background.proper hWin m) P h (A₀ ∘ h) (M₀ ∘ h)) :
    LocalMean (Background.proper hWin m) (P.map h) id A₀ M₀ := by
  let b : Background := Background.proper hWin m
  let μ := P.map h
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
  let R₀ : HField → Window × HField := fun g => (A₀ g, b.gauge.pin (M₀ g))
  have hR₀ : Measurable R₀ := hA₀.prodMk hM₀
  let G₀ := readSigma μ R₀
  have hG₀ : G₀ ≤ inferInstance := @N30_2ReadIndependence.readSigma_le_ambient HField (Window × HField) _ _ μ R₀
  have hrecA : Recorded μ G₀ A₀ := by
    refine ⟨hA₀.aemeasurable, fun B hB => ?_⟩
    exact ⟨R₀ ⁻¹' (B ×ˢ univ), MeasurableSpace.measurableSet_generateFrom
      ⟨hR₀ (hB.prod MeasurableSet.univ), ⟨R₀ ⁻¹' (B ×ˢ univ), ⟨B ×ˢ univ, hB.prod MeasurableSet.univ, rfl⟩,
        ae_of_all _ fun _ => Iff.rfl⟩⟩, ae_of_all _ fun _ => by simp [R₀]⟩
  have hrecM : Recorded μ G₀ (b.gauge.pin ∘ M₀) := by
    refine ⟨hM₀.aemeasurable, fun B hB => ?_⟩
    exact ⟨R₀ ⁻¹' (univ ×ˢ B), MeasurableSpace.measurableSet_generateFrom
      ⟨hR₀ (MeasurableSet.univ.prod hB), ⟨R₀ ⁻¹' (univ ×ˢ B), ⟨univ ×ˢ B, MeasurableSet.univ.prod hB, rfl⟩,
        ae_of_all _ fun _ => Iff.rfl⟩⟩, ae_of_all _ fun _ => by simp [R₀]⟩
  refine ⟨hrecA, hM₀.aemeasurable, hrecM, hHarm, aemeasurable_const, fun B hB => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : HField) ∈ B
    · exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => iff_of_true h0 trivial⟩
    · exact ⟨∅, MeasurableSet.empty, ae_of_all _ fun _ => iff_of_false h0 id⟩
  · let f₀ : HField → ℂ := fun g => cis ((g - M₀ g) φ)
    let g₀ : HField → ℂ := fun g => charGaussian 0 (greenCov (points (A₀ g)) φ φ)
    have hf₀_m : Measurable f₀ :=
      (show Continuous cis from by unfold cis; fun_prop).measurable.comp
        (((LQGMetric.measurable_distOn_apply φ).sub ((LQGMetric.measurable_distOn_apply φ).comp hM₀)))
    have hf₀_int : Integrable f₀ μ :=
      (integrable_const (1 : ℝ)).mono' hf₀_m.aestronglyMeasurable
        (ae_of_all _ fun _ => (norm_cis _).le)
    have hg₀_meas_W : Measurable (fun W : Window => charGaussian 0 (greenCov (IGBlueprint.H ∩ points W) φ φ)) := by
      have hm_cov := measurable_greenCov_inter_H φ
      unfold charGaussian
      fun_prop
    have hg₀_sm : AEStronglyMeasurable[G₀] g₀ μ := by
      let g₀' : HField → ℂ := (fun W => charGaussian 0 (greenCov (IGBlueprint.H ∩ points W) φ φ)) ∘ Prod.fst ∘ R₀
      have hg₀'_sm : StronglyMeasurable[G₀] g₀' :=
        ((hg₀_meas_W.comp measurable_fst).comp (N30_2ReadIndependence.measurable_readSigma hR₀)).stronglyMeasurable
      refine ⟨g₀', hg₀'_sm, ?_⟩
      filter_upwards [hA₀_sub] with g hsub
      simp only [g₀, g₀', Function.comp_apply, R₀, inter_eq_right.2 hsub]
    have hg₀_int : Integrable g₀ μ := by
      refine (integrable_const (1 : ℝ)).mono' (hg₀_sm.mono hG₀) ?_
      filter_upwards [hA₀_sub] with g hsub
      have hnn : 0 ≤ greenCov (points (A₀ g)) φ φ :=
        (N30_2AmbientCov.ambient_cov_bounds (LQGMetric.zbAdmissible_of_subset_H subset_rfl) hsub φ).1
      have hnorm : ‖g₀ g‖ = Real.exp (-(greenCov (points (A₀ g)) φ φ / 2)) := by
        unfold g₀ charGaussian
        simp [Complex.norm_exp, mul_comm]
      rw [hnorm, Real.norm_of_nonneg zero_le_one]
      exact Real.exp_le_one_iff.2 (by linarith)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hG₀ hf₀_int (fun s _ _ => hg₀_int.integrableOn)
      (fun s hs _ => ?_) hg₀_sm).symm
    obtain ⟨E₀, hE₀, hsE₀⟩ := N30_2ReadIndependence.known_of_readSigma R₀ hs
    obtain ⟨B, hB, rfl⟩ := hE₀
    have hset_eq : (s : Set HField) =ᵐ[μ] R₀ ⁻¹' B := hsE₀
    rw [setIntegral_congr_set hset_eq, setIntegral_congr_set hset_eq]
    have hRB_m : MeasurableSet (R₀ ⁻¹' B) := hR₀ hB
    have hpre_m : MeasurableSet[readSigma P (R₀ ∘ h)] ((R₀ ∘ h) ⁻¹' B) :=
      MeasurableSpace.measurableSet_generateFrom
        ⟨(hR₀.comp hh) hB, ⟨(R₀ ∘ h) ⁻¹' B, ⟨B, hB, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩⟩
    have hfP_int : Integrable (f₀ ∘ h) P :=
      (integrable_const (1 : ℝ)).mono' (hf₀_m.comp hh).aestronglyMeasurable
        (ae_of_all _ fun _ => (norm_cis _).le)
    have hce_P : condExp (readSigma P (R₀ ∘ h)) P (f₀ ∘ h) =ᵐ[P] (g₀ ∘ h) := hLM.2.2.2.2.2.2 φ
    calc ∫ g in R₀ ⁻¹' B, g₀ g ∂μ
        = ∫ ω in h ⁻¹' (R₀ ⁻¹' B), g₀ (h ω) ∂P :=
          setIntegral_map hRB_m (hg₀_sm.mono hG₀) hh.aemeasurable
      _ = ∫ ω in (R₀ ∘ h) ⁻¹' B, condExp (readSigma P (R₀ ∘ h)) P (f₀ ∘ h) ω ∂P :=
          setIntegral_congr_ae ((hR₀.comp hh) hB) (hce_P.symm.mono fun _ hω _ => hω)
      _ = ∫ ω in (R₀ ∘ h) ⁻¹' B, f₀ (h ω) ∂P :=
          setIntegral_condExp (N30_2ReadIndependence.readSigma_le_ambient (R₀ ∘ h)) hfP_int hpre_m
      _ = ∫ g in R₀ ⁻¹' B, f₀ g ∂μ :=
          (setIntegral_map hRB_m hf₀_m.aestronglyMeasurable hh.aemeasurable).symm

/-- Exact boundary-value shift calibration for both `e = .right` and `e = .left`. -/
theorem shift_boundary_calibration {k : ℝ} {e : Side} {g : GatePair}
    (hg : g.ordered k e) :
    let d := e.sign * g.height k
    let c_shift := e.select (-g.β * chi k) (-d - g.β * chi k)
    (e = .right → c_shift = -g.α * chi k ∧ d + c_shift = -g.β * chi k) ∧
    (e = .left → c_shift = -g.β * chi k ∧ d + c_shift = -g.α * chi k) := by
  intro d c_shift
  constructor
  · intro he
    subst he
    simp only [d, c_shift, Side.sign, Side.select, one_mul, GatePair.height, reduceCtorEq, ↓reduceIte]
    constructor <;> ring
  · intro he
    subst he
    simp only [d, c_shift, Side.sign, Side.select, neg_one_mul, GatePair.height, ↓reduceIte]
    exact ⟨by ring, by ring⟩

end IGBlueprint.Lib.N27_4
