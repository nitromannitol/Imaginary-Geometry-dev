import IGBlueprint.Lib.N25_1GermLimit
import IGBlueprint.Lib.N22_1ProperRetainedReconstruct
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1FixedSeamKernels
import IGBlueprint.Lib.N22_1ForwardSeamLaw
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N22_1Exhaust
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_1CutBank
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.N29_2AlignedSequence
import IGBlueprint.Lib.N4_6FieldCompose

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N25_1

open QuantumZipper
open N20_0 N21_2 N22_1 N25_2 N25_2Pin N28_3 N29_1

/-! The entrance lift drawn with the absolute law is aligned with its field. Extracted from
`condIndep_single_plane` (N25_1LocalExits), which now calls it. Also used for node 27.1. -/

set_option maxHeartbeats 4000000 in
/-- The sampled entrance ray needs no further integer turn: it is aligned with the lifted field. -/
theorem entrance_aligned_of_absolute_law (p : Seed) (hp : p.good)
    (Q_ent : Measure N21_2.EntranceSample) [IsProbabilityMeasure Q_ent]
    (F : N21_2.EntranceSample → PlaneField) (hF_m : Measurable F)
    (hJoin : Q_ent.map (entranceJoin p) = entrance p)
    (hRed : ∀ᵐ x ∂Q_ent, reduceField p.r (F x) = reduceField p.r x.2)
    (hGiven_full : ∀ τ : PlaneRay → ℝ,
      RecordStop ((ENNReal.ofReal p.r • (Q_ent.prod (Measure.count : Measure ℤ)).map
        (absoluteSampler p F)).map Prod.fst) PlaneRay.absolute τ →
      let J := ENNReal.ofReal p.r • (Q_ent.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
      let H := markedObservation τ
      ∃ K : Kernel MarkedHistory PlaneField, ∃ _ : IsMarkovKernel K, ∃ M : MarkedHistory → PlaneField,
        Measurable M ∧ Given J H Prod.snd K ∧
        (∀ φ : PlaneTest, ∀ᵐ x ∂J, (K (H x)).map (fun g => g φ) = gaussianReal (M (H x) φ)
          (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
        ∀ᵐ x ∂J, x.1.hasBanks p (τ x.1) ∧
          Represents (M (H x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1))) :
    ∀ᵐ y ∂Q_ent, ((entranceJoin p y).1).aligned p (F y) := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  let S_cnt := ENNReal.ofReal p.r • (Q_ent.prod (Measure.count : Measure ℤ))
  let I_abs := absoluteSampler p F
  let J_full := ENNReal.ofReal p.r • (Q_ent.prod (Measure.count : Measure ℤ)).map I_abs
  have hI_m : Measurable I_abs := measurable_absoluteSampler p hF_m
  -- Step 3a: From `ae_entrance_aligned hp` + `hJoin` + `hRed`, for `Q_ent`-a.e. `y`, `∃ j : ℤ, ((e y).addIndex j).aligned p (F y)`.
  have hex_j : ∀ᵐ y ∂Q_ent, ∃ j : ℤ, (((entranceJoin p y).1).addIndex j).aligned p (F y) := by
    have h1 : ∀ᵐ y ∂Q_ent, ∃ j : ℤ, (((entranceJoin p y).1).addIndex j).aligned p ((entranceJoin p y).2.rep) :=
      ae_of_ae_map (measurable_entranceJoin p).aemeasurable (hJoin.symm ▸ ae_entrance_aligned hp)
    have hgen : ∀ᵐ y ∂Q_ent, ((entranceJoin p y).1).generated :=
      ae_of_ae_map (measurable_entranceJoin p).aemeasurable
        (hJoin.symm ▸ ((N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1))
    filter_upwards [h1, hRed, hgen] with y ⟨j, hj⟩ hry hgeny
    have hrep_eq : reduceField p.r (F y) = reduceField p.r ((entranceJoin p y).2.rep) := by
      rw [hry]
      exact (N25_2Pin.rep_spec (V := ⊤) Set.univ_nonempty hr (reduceField p.r y.2)).1.symm
    obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 hrep_eq.symm
    have hf := (N24_5Ray.atTip_of_generated hgeny 0).1
    refine ⟨j + m, ?_⟩
    have hadd := aligned_add_int hf hj m
    change (((entranceJoin p y).1).addIndex (j + m)).aligned p (F y)
    have hmeq : F y = shift (ModField.rep (entranceJoin p y).2) ((m : ℝ) * p.r) := hm
    rwa [hmeq]
  -- Step 3b: Apply `hGiven_full` at `τ := fun _ => (0 : ℝ)` to show `selectedBankRead p n → 0` in probability under `K (H₀ x)`,
  -- hence `j = 0` for `Q_ent`-a.e. `y`.
  have hτ0 : RecordStop (J_full.map Prod.fst) PlaneRay.absolute (fun _ => (0 : ℝ)) := by
    refine ⟨aemeasurable_const, fun t => ?_⟩
    by_cases ht : (0 : ℝ) ≤ t
    · have : {e : PlaneRay | (0 : ℝ) ≤ t} = univ := by ext; simp [ht]
      rw [this]; exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => Iff.rfl⟩
    · have : {e : PlaneRay | (0 : ℝ) ≤ t} = ∅ := by ext; simp [ht]
      rw [this]; exact ⟨∅, @MeasurableSet.empty _ (observed fun ω : PlaneRay => ω.absolute t), ae_of_all _ fun _ => Iff.rfl⟩
  obtain ⟨K₀, hK₀, M₀, hM₀_m, hGK₀, hChar₀, hRep₀⟩ := hGiven_full (fun _ => (0 : ℝ)) hτ0
  letI := hK₀
  -- Build a measurable indicator for `bad := {(r, H) | r.generated ∧ r.normalized ∧ ∃ j : ℤ, j ≠ 0 ∧ (r.addIndex j).aligned p H}`:
  -- use the measurable selector `J_sel` from `N29_2FieldIndex.exists_measurable_alignedIndex_on_generated hp`.
  obtain ⟨J_sel, hJ_sel_m, hJ_sel_eq⟩ := N29_2.exists_measurable_alignedIndex_on_generated hp
  -- Connected-component covariance equality: if `U₁ ≤ U₂` and `points U₂ \ points U₁` is open,
  -- then `zeroGFFTestCov U₂ φ φ = zeroGFFTestCov U₁ φ φ` for `tsupport φ ⊆ points U₁`.
  have hcov_clopen : ∀ {U₁ U₂ : Window}, U₁ ≤ U₂ → IsOpen (points U₂ \ points U₁) →
      ∀ (φ : TestOn U₁), zeroGFFTestCov U₂ (testIncl U₁ U₂ φ) (testIncl U₁ U₂ φ) = zeroGFFTestCov U₁ φ φ := by
    intro U₁ U₂ h12 hdiff φ
    have hdual : ∀ (ρ : ℂ → ℝ), Measurable ρ → (∀ z, 0 ≤ ρ z) → tsupport ρ ⊆ points U₁ →
        dualNormSq U₂ (zeroSpace (U₂ : Set ℂ)) (volume.withDensity (fun z => ENNReal.ofReal (ρ z))) =
        dualNormSq U₁ (zeroSpace (U₁ : Set ℂ)) (volume.withDensity (fun z => ENNReal.ofReal (ρ z))) := fun ρ hρm hρ hρU₁ => by
      refine le_antisymm (iSup₂_le fun g ⟨hg, hEpos⟩ => ?_)
        (iSup₂_le fun g ⟨hg, hEpos⟩ => ?_)
      · -- Split `g` into `g₁ := (points U₁).indicator g ∈ zeroSpace U₁`!
        let g₁ : ℂ → ℝ := (points U₁).indicator g
        have _ := hdiff
        have hg₁_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁ :=
          contDiff_iff_contDiffAt.2 fun z => by
          by_cases hz₁ : z ∈ points U₁
          · refine (hg.1.contDiffAt (x := z)).congr_of_eventuallyEq ?_
            filter_upwards [U₁.isOpen.mem_nhds hz₁] with w hw
            exact indicator_of_mem hw g
          · by_cases hz₂ : z ∈ points U₂
            · refine (contDiffAt_const (c := (0 : ℝ)) :
                ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : ℂ => (0 : ℝ)) z).congr_of_eventuallyEq ?_
              filter_upwards [hdiff.mem_nhds ⟨hz₂, hz₁⟩] with w hw
              exact indicator_of_notMem hw.2 g
            · refine (contDiffAt_const (c := (0 : ℝ)) :
                ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : ℂ => (0 : ℝ)) z).congr_of_eventuallyEq ?_
              have hnot : z ∉ tsupport g := fun h => hz₂ (hg.2.2 h)
              filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with w hw
              have hg0 : g w = 0 := image_eq_zero_of_notMem_tsupport hw
              by_cases hw₁ : w ∈ points U₁ <;> simp [g₁, hw₁, hg0]
        have hts₁ : tsupport g₁ ⊆ tsupport g ∩ points U₁ := by
          have hsub_sup : Function.support g₁ ⊆ tsupport g ∩ points U₁ := fun z hz => by
            by_cases hz₁ : z ∈ points U₁
            · exact ⟨subset_tsupport g (by simpa [g₁, hz₁] using hz), hz₁⟩
            · simp [g₁, hz₁] at hz
          have hclosed : IsClosed (tsupport g ∩ points U₁) := by
            have heq : tsupport g ∩ points U₁ = tsupport g \ (points U₂ \ points U₁) := by
              ext z; constructor
              · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h.2 h2⟩
              · rintro ⟨h1, h2⟩; by_contra hnot; exact h2 ⟨hg.2.2 h1, fun h => hnot ⟨h1, h⟩⟩
            rw [heq]; exact (isClosed_tsupport g).sdiff hdiff
          exact closure_minimal hsub_sup hclosed
        have hg₁_mem : g₁ ∈ zeroSpace (U₁ : Set ℂ) :=
          ⟨hg₁_smooth, hg.2.1.isCompact.of_isClosed_subset (isClosed_tsupport g₁) (hts₁.trans inter_subset_left),
            hts₁.trans inter_subset_right⟩
        have hE₁ : dirichletEnergyOn U₁ g₁ ≤ dirichletEnergyOn U₂ g := by
          unfold dirichletEnergyOn
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← integral_indicator U₁.isOpen.measurableSet, ← integral_indicator U₂.isOpen.measurableSet]
          refine integral_mono_of_nonneg (ae_of_all _ fun z => by by_cases hz : z ∈ (U₁ : Set ℂ) <;> simp [hz, sq_nonneg])
            ((Continuous.integrable_of_hasCompactSupport
              ((hg.1.continuous_fderiv (by simp)).norm.pow 2)
              ((hg.2.1.fderiv ℝ).norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num : ((0 : ℝ) ^ 2) = 0))).indicator U₂.isOpen.measurableSet)
            (ae_of_all _ fun z => ?_)
          by_cases hz₁ : z ∈ points U₁
          · have hz₂ : z ∈ points U₂ := h12 hz₁
            have hfd : fderiv ℝ g₁ z = fderiv ℝ g z :=
              Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (U₁.isOpen.mem_nhds hz₁) fun w hw => indicator_of_mem hw g)
            simp [show z ∈ (U₁ : Set ℂ) from hz₁, show z ∈ (U₂ : Set ℂ) from hz₂, hfd]
          · simp only [indicator_of_notMem (show z ∉ (U₁ : Set ℂ) from hz₁)]
            by_cases hz₂ : z ∈ (U₂ : Set ℂ)
            · simp only [indicator_of_mem hz₂]; exact sq_nonneg _
            · simp only [indicator_of_notMem hz₂]; exact le_rfl
        have hint : (∫ z, g z ∂volume.withDensity (fun z => ENNReal.ofReal (ρ z))) =
            ∫ z, g₁ z ∂volume.withDensity (fun z => ENNReal.ofReal (ρ z)) := by
          rw [integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
            integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          by_cases hz₁ : z ∈ points U₁
          · simp [g₁, hz₁]
          · have hρ0 : ρ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz₁ (hρU₁ h)
            simp [hρ0, indicator_of_notMem hz₁]
        rw [hint]
        by_cases hpos₁ : 0 < dirichletEnergyOn U₁ g₁
        · refine le_iSup₂_of_le g₁ ⟨hg₁_mem, hpos₁⟩ ?_
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) hpos₁ hE₁)
        · have hE0 : dirichletEnergyOn U₁ g₁ = 0 :=
            le_antisymm (not_lt.1 hpos₁) (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
          have hgrad0 : ∀ z ∈ (U₁ : Set ℂ), fderiv ℝ g₁ z = 0 := by
            have hci : Continuous (fun z : ℂ => ‖fderiv ℝ g₁ z‖ ^ 2) := (hg₁_smooth.continuous_fderiv (by simp)).norm.pow 2
            have hint0 : (∫ z in (U₁ : Set ℂ), ‖fderiv ℝ g₁ z‖ ^ 2) = 0 := by
              unfold dirichletEnergyOn at hE0
              have hposc : (0 : ℝ) < (2 * π)⁻¹ := by positivity
              nlinarith
            have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
              (hci.integrable_of_hasCompactSupport ((hg₁_mem.2.1.fderiv ℝ).norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))).integrableOn).1 hint0
            have hzero_open : EqOn (fun z => ‖fderiv ℝ g₁ z‖ ^ 2) 0 (U₁ : Set ℂ) := by
              intro z hz
              by_contra hne
              have hpos_val : 0 < ‖fderiv ℝ g₁ z‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
              have hopen : IsOpen ((U₁ : Set ℂ) ∩ {w | 0 < ‖fderiv ℝ g₁ w‖ ^ 2}) :=
                U₁.isOpen.inter (isOpen_lt continuous_const hci)
              have hvol_pos : 0 < volume ((U₁ : Set ℂ) ∩ {w | 0 < ‖fderiv ℝ g₁ w‖ ^ 2}) :=
                hopen.measure_pos volume ⟨z, hz, hpos_val⟩
              have hnull : volume ((U₁ : Set ℂ) ∩ {w | 0 < ‖fderiv ℝ g₁ w‖ ^ 2}) = 0 := by
                have hae' : volume {w : ℂ | ¬ (w ∈ (U₁ : Set ℂ) → ‖fderiv ℝ g₁ w‖ ^ 2 = 0)} = 0 :=
                  ae_iff.1 ((ae_restrict_iff' U₁.isOpen.measurableSet).1 hae0)
                refine measure_mono_null (s := (U₁ : Set ℂ) ∩ {w | 0 < ‖fderiv ℝ g₁ w‖ ^ 2})
                  (t := {w : ℂ | ¬ (w ∈ (U₁ : Set ℂ) → ‖fderiv ℝ g₁ w‖ ^ 2 = 0)}) ?_ hae'
                intro w hw h
                exact (ne_of_gt (show 0 < ‖fderiv ℝ g₁ w‖ ^ 2 from hw.2)) (h hw.1)
              exact hvol_pos.ne' hnull
            intro z hz; exact norm_eq_zero.1 (sq_eq_zero_iff.1 (hzero_open hz))
          have hgrad0_all : ∀ z, fderiv ℝ g₁ z = 0 := fun z => by
            by_cases hz₁ : z ∈ points U₁
            · exact hgrad0 z hz₁
            · have hnot : z ∉ tsupport g₁ := fun h => hz₁ (hg₁_mem.2.2 h)
              have h0 : fderiv ℝ g₁ z = fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z :=
                Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem ((isClosed_tsupport g₁).isOpen_compl.mem_nhds hnot)
                  fun w hw => image_eq_zero_of_notMem_tsupport hw)
              simpa using h0
          have hg₁0 : g₁ = 0 := by
            obtain ⟨z₀, hz₀⟩ : ∃ z₀, ∀ z, g₁ z = g₁ z₀ := ⟨0, fun z => is_const_of_fderiv_eq_zero (hg₁_smooth.differentiable (by simp)) hgrad0_all z 0⟩
            have hc0 : g₁ z₀ = 0 := by
              obtain ⟨R, hR⟩ := hg₁_mem.2.1.isCompact.isBounded.subset_ball (0 : ℂ)
              have hnot : ((max R 0 + 1 : ℝ) : ℂ) ∉ tsupport g₁ := fun hm => by
                have hlt : ‖((max R 0 + 1 : ℝ) : ℂ)‖ < R := by simpa [mem_ball, dist_zero_right] using hR hm
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right R 0])] at hlt
                linarith [le_max_left R 0]
              rw [← hz₀ ((max R 0 + 1 : ℝ) : ℂ)]; exact image_eq_zero_of_notMem_tsupport hnot
            funext z; rw [hz₀ z, hc0]; rfl
          simp [hg₁0]
      · have hEeq : dirichletEnergyOn U₂ g = dirichletEnergyOn U₁ g := by
          unfold dirichletEnergyOn; congr 1
          rw [← integral_indicator U₂.isOpen.measurableSet, ← integral_indicator U₁.isOpen.measurableSet]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          by_cases hz₁ : z ∈ (U₁ : Set ℂ)
          · simp [hz₁, show z ∈ (U₂ : Set ℂ) from h12 hz₁]
          · have hnot : z ∉ tsupport g := fun h => hz₁ (hg.2.2 h)
            have hfd : fderiv ℝ g z = 0 := by
              have h0 : fderiv ℝ g z = fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z :=
                Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hnot)
                  fun w hw => image_eq_zero_of_notMem_tsupport hw)
              simpa using h0
            by_cases hz₂ : z ∈ (U₂ : Set ℂ) <;> simp [hz₁, hz₂, hfd]
        refine le_iSup₂_of_le g ⟨⟨hg.1, hg.2.1, hg.2.2.trans h12⟩, hEeq.symm ▸ hEpos⟩ ?_
        rw [hEeq]
    unfold zeroGFFTestCov dualCov
    have hpos_supp : tsupport (fun z => max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0) ⊆ points U₁ := by
      rw [coe_testIncl h12]
      exact (closure_minimal (fun z hz => subset_tsupport (φ : ℂ → ℝ) (fun h0 => by simp [h0] at hz)) (isClosed_tsupport _)).trans φ.tsupport_subset
    have hneg_supp : tsupport (fun z => max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0) ⊆ points U₁ := by
      rw [coe_testIncl h12]
      exact (closure_minimal (fun z hz => subset_tsupport (φ : ℂ → ℝ) (fun h0 => by simp [h0] at hz)) (isClosed_tsupport _)).trans φ.tsupport_subset
    have heq_p := hdual (fun z => max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0) (by fun_prop) (fun _ => le_max_right _ _) hpos_supp
    have heq_n := hdual (fun z => max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0) (by fun_prop) (fun _ => le_max_right _ _) hneg_supp
    have heq_a := hdual (fun z => max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0 + max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0)
      (by fun_prop) (fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _))
      ((tsupport_add _ _).trans (union_subset hpos_supp hneg_supp))
    have heq_2p := hdual (fun z => max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0 + max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0)
      (by fun_prop) (fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _))
      ((tsupport_add _ _).trans (union_subset hpos_supp hpos_supp))
    have heq_2n := hdual (fun z => max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0 + max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0)
      (by fun_prop) (fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _))
      ((tsupport_add _ _).trans (union_subset hneg_supp hneg_supp))
    have htm_p : ∀ ψ : ℂ → ℝ, testMeasPos ψ = volume.withDensity (fun z => ENNReal.ofReal (max (ψ z) 0)) := fun ψ => by
      unfold testMeasPos; congr 1; funext z; by_cases hz : 0 ≤ ψ z <;> simp [hz, ENNReal.ofReal_of_nonpos]
    have htm_n : ∀ ψ : ℂ → ℝ, testMeasNeg ψ = volume.withDensity (fun z => ENNReal.ofReal (max (-ψ z) 0)) := fun ψ => by
      unfold testMeasNeg; congr 1; funext z; by_cases hz : 0 ≤ -ψ z <;> simp [hz, ENNReal.ofReal_of_nonpos]
    simp only [coe_testIncl h12, htm_p, htm_n] at heq_p heq_n heq_a heq_2p heq_2n ⊢
    have hadd_d : ∀ f g : ℂ → ℝ, Measurable f → (∀ z, 0 ≤ f z) → (∀ z, 0 ≤ g z) →
        volume.withDensity (fun z => ENNReal.ofReal (f z)) +
        volume.withDensity (fun z => ENNReal.ofReal (g z)) =
        volume.withDensity (fun z => ENNReal.ofReal (f z + g z)) := fun f g hf hf0 hg0 => by
      rw [← withDensity_add_left hf.ennreal_ofReal]
      congr 1; funext z; exact (ENNReal.ofReal_add (hf0 z) (hg0 z)).symm
    have hpos_m : Measurable (fun z => max (φ z) 0) := by fun_prop
    have hneg_m : Measurable (fun z => max (-φ z) 0) := by fun_prop
    simp only [hadd_d (fun z => max (φ z) 0) (fun z => max (-φ z) 0) hpos_m (fun _ => le_max_right _ _) (fun _ => le_max_right _ _),
        hadd_d (fun z => max (-φ z) 0) (fun z => max (φ z) 0) hneg_m (fun _ => le_max_right _ _) (fun _ => le_max_right _ _),
        hadd_d (fun z => max (φ z) 0) (fun z => max (φ z) 0) hpos_m (fun _ => le_max_right _ _) (fun _ => le_max_right _ _),
        hadd_d (fun z => max (-φ z) 0) (fun z => max (-φ z) 0) hneg_m (fun _ => le_max_right _ _) (fun _ => le_max_right _ _),
        add_comm (max (-φ _) 0) (max (φ _) 0),
        heq_p, heq_n, heq_a, heq_2p, heq_2n]
  -- Now use `hGK₀` on the `H₀`-measurable event `A_good := {h | h.2.U 0 = fracTurn (h.2.U 0)}`.
  -- For `Q_ent`-a.e. `y`, `e y = (entranceJoin p y).1` is generated, normalized, `X 0 ∈ Icc 0 fullTurn`,
  -- and under `K₀ (H₀ (e y, F y))`, `selectedBankRead p n (⟨e y, hgen⟩, g) → 0` in probability.
  -- Show `J_full {(r, H) | r.generated ∧ r.normalized ∧ ∃ j : ℤ, j ≠ 0 ∧ Tendsto (fun n => selectedBankRead p n (⟨r, hgen⟩, H)) atTop (𝓝 ((j : ℝ) * p.r))} = 0`.
  let e_of : N21_2.EntranceSample → PlaneRay := fun y => (entranceJoin p y).1
  have he_m : Measurable e_of := measurable_fst.comp (measurable_entranceJoin p)
  have hQ_gen : ∀ᵐ y ∂Q_ent, (e_of y).generated ∧ (e_of y).normalized ∧ (e_of y).X 0 ∈ Icc 0 fullTurn := by
    have h1 : Q_ent.map e_of = p.rayLaw := by
      have := congrArg (Measure.map Prod.fst) hJoin
      rw [Measure.map_map measurable_fst (measurable_entranceJoin p)] at this
      exact this.trans (N24_5.isEntrance hp).1.1
    have h2 := ae_of_ae_map he_m.aemeasurable (h1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1)
    filter_upwards [h2] with y ⟨hg, _, hnorm⟩
    exact ⟨hg, hnorm, ((hg 0).2.2.2 0 le_rfl).1⟩
  -- Define a measurable `B_nz : Set (PlaneRay × PlaneField)` containing all `(r, H)` with `r.generated`, `r.normalized`,
  -- and `limUnder (selectedBankRead p n) ≠ 0` (via `J_sel` on the measurable generated set `G_gen`).
  have hS_ac : Q_ent.map (fun y => (e_of y, F y)) ≪ J_full := by
    intro A hA
    have hpos_r : ENNReal.ofReal p.r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr
    have h0 : ((Q_ent.prod (Measure.count : Measure ℤ)).map I_abs) A = 0 :=
      (mul_eq_zero.1 hA).resolve_left hpos_r
    have hle' : Q_ent.map (fun y => (e_of y, F y)) ≤ (Q_ent.prod (Measure.count : Measure ℤ)).map I_abs :=
      Measure.le_iff.2 fun B hB => by
        rw [Measure.map_apply (he_m.prodMk hF_m) hB, Measure.map_apply hI_m hB]
        have hsub : ((fun y => (e_of y, F y)) ⁻¹' B) ×ˢ ({0} : Set ℤ) ⊆ I_abs ⁻¹' B := by
          rintro ⟨y, k⟩ ⟨hy, hk⟩; simp only [mem_singleton_iff] at hk; subst hk
          simpa [I_abs, absoluteSampler, liftRay, N25_2Pin.shift_zero, e_of] using hy
        calc Q_ent ((fun y => (e_of y, F y)) ⁻¹' B)
            = (Q_ent.prod (Measure.count : Measure ℤ)) (((fun y => (e_of y, F y)) ⁻¹' B) ×ˢ ({0} : Set ℤ)) := by
                rw [Measure.prod_prod]; simp
          _ ≤ (Q_ent.prod (Measure.count : Measure ℤ)) (I_abs ⁻¹' B) := measure_mono hsub
    exact Measure.absolutelyContinuous_of_le hle' h0
  -- Work directly on `Q_ent`: pull `K₀`, `M₀`, `hGK₀`, `hChar₀`, `hRep₀` to `J_full`.
  -- Better: prove for `J_full`-a.e. `x` with `x.1.generated ∧ x.1.normalized ∧ x.1.X 0 ∈ Icc 0 fullTurn`,
  -- under `K₀ (H₀ x)`, `selectedBankRead p n (⟨x.1, _⟩, g) → 0` in probability.
  have hJ_char_all : ∀ᵐ x ∂J_full, ∀ cj : CoordJ,
      (K₀ (markedObservation (fun _ => (0 : ℝ)) x)).map (fun g => g (comb ⊤ cj)) =
        gaussianReal (M₀ (markedObservation (fun _ => (0 : ℝ)) x) (comb ⊤ cj))
          (greenCov (x.1.outside 0) (comb ⊤ cj) (comb ⊤ cj)).toNNReal :=
    ae_all_iff.2 fun cj => hChar₀ (comb ⊤ cj)
  -- Show that for `J_full`-a.e. `x` with `x.1.generated ∧ x.1.normalized ∧ x.1.X 0 ∈ Icc 0 fullTurn`,
  -- `K₀ (markedObservation (fun _ => 0) x) {g | ∃ j : ℤ, j ≠ 0 ∧ Tendsto (fun n => selectedBankRead p n (⟨x.1, hgen⟩, g)) atTop (𝓝 ((j : ℝ) * p.r))} = 0`.
  -- To make the event measurable on `PlaneField`, use `limUnder`: `|limUnder atTop (fun n => selectedBankRead p n (⟨x.1, hgen⟩, g))| ≥ p.r / 2`.
  have hK₀_zero : ∀ᵐ x ∂J_full,
      ∀ (hg : x.1.generated), x.1.normalized → x.1.X 0 ∈ Icc 0 fullTurn →
        K₀ (markedObservation (fun _ => (0 : ℝ)) x)
          {g : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨x.1, hg⟩, g))| ∧
            ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨x.1, hg⟩, g)) atTop (𝓝 L)} = 0 := by
    filter_upwards [hJ_char_all, hRep₀] with x hch ⟨_, hrep⟩ hg hnorm hX0
    let e := x.1
    let μ := K₀ (markedObservation (fun _ => (0 : ℝ)) x)
    let M := M₀ (markedObservation (fun _ => (0 : ℝ)) x)
    -- Step 1: Identify `μ` on ALL `PlaneTest` via `plane_gaussian_law_eq_of_comb`.
    have he0 : e.geometricTo 0 := hg 0
    have hClosed0 := N21_3.isClosed_trace e 0 he0.1 he0.2.2.1
    let V₀ : Window := ⟨e.outside 0, hClosed0.isOpen_compl⟩
    have hV₀_adm : ZBAdmissible V₀ := trace_zbAdmissible_to he0
    obtain ⟨ν, hν, hνG, hμ_eq⟩ := plane_gaussian_law_eq_of_comb (V := V₀) hV₀_adm M hch
    letI := hν
    have hμ_eval : ∀ φ : PlaneTest, μ.map (fun g => g φ) =
        gaussianReal (M φ) (greenCov (e.outside 0) φ φ).toNNReal := fun φ => by
      change (K₀ (markedObservation (fun _ => (0 : ℝ)) x)).map (fun g => g φ) = _
      rw [hμ_eq, Measure.map_map (measurable_distOn_apply φ) (measurable_add_fld M)]
      have heq : (fun g : PlaneField => g φ) ∘ (fun g => g + M) = (fun u : ℝ => u + M φ) ∘ (fun g => g φ) := rfl
      have hG := hνG.gaussian.hasGaussianLaw_eval φ
      have hLaw := hG.map_eq_gaussianReal
      have hm0' := hνG.centered φ
      have hCov := hνG.covariance_eq' φ φ
      have hvar := covariance_self hG.aemeasurable
      simp only [id_eq] at hLaw hm0' hCov hvar
      have hmap_comp : Measure.map ((fun u : ℝ => u + M φ) ∘ fun g : PlaneField => g φ) ν =
          Measure.map (fun u : ℝ => u + M φ) (Measure.map (fun g : PlaneField => g φ) ν) :=
        (Measure.map_map (measurable_id.add_const _) (measurable_distOn_apply φ)).symm
      rw [heq, hmap_comp, hLaw, hm0', ← hvar, hCov, gaussianReal_map_add_const, zero_add]; rfl
    -- Step 2: Express `selectedBankRead p n (⟨e, hg⟩, g)` as `g (Φ n) + c_n`.
    let a_code := N29_2.code (N29_2.openingCodeIndex p.ρ (-e.U 0) (-e.V 0))
    let o := PlaneTurn.before (-e.U 0) (-e.V 0) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)
    have hw_leg : (CircleWord.reciprocal (-e.U 0) (-e.V 0) p.ρ).legal :=
      N29_2.legal_lifted_of_generated hg hp.2 0
    obtain ⟨hv, hu, hI_eq⟩ := N29_2.openingCodeIndex_spec hw_leg
    have hV_eq : e.V 0 = e.U 0 + e.X 0 := rfl
    have hv' : (PlaneTurn.before (-e.U 0) (-(e.U 0 + e.X 0)) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)).valid := by
      dsimp only [a_code]; simpa [hV_eq] using hv
    have hu' : (PlaneTurn.before (-e.U 0) (-(e.U 0 + e.X 0)) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)).unforced := by
      dsimp only [a_code]; simpa [hV_eq] using hu
    obtain ⟨ψ, hψ_pair, hψ_int, C_b, hC_b, hψ_var⟩ :=
      N28_3.exists_arbitrary_bank_disk_tests (p := p) (e.U 0) (e.X 0) (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code) hv'
    -- Push `ψ n` through `f := localCoord (e.inv 0) : punctured → e.exterior 0`.
    have hf_tip := (N24_5Ray.atTip_of_generated hg 0).1
    have hF_conf := N21_3.isConformalBijection_chart hf_tip
    have hExt_eq : e.exterior 0 = localCoord (e.inv 0) '' points punctured := by
      rw [PlaneTurn.points_punctured, ← N21_3.exterior_eq hf_tip]; rfl
    have hExt_open : IsOpen (e.exterior 0) :=
      hf_tip.1.1.2.1.1.preimage OnePoint.continuous_coe
    let ExtWin : Window := ⟨e.exterior 0, hExt_open⟩
    have hExt_le : ExtWin ≤ V₀ := fun z hz =>
      N21_3.exterior_subset_outside hf_tip hz
    have hExt_diff_open : IsOpen (points V₀ \ points ExtWin) := by
      -- `e.exterior 0 = pt ⁻¹' connectedComponentIn (pt '' e.trace 0)ᶜ pole` is a union of connected components of `e.outside 0`.
      rw [isOpen_iff_mem_nhds]
      intro z ⟨hzV, hznE⟩
      -- `connectedComponentIn (points V₀) z` is open in `ℂ` and disjoint from `points ExtWin`.
      have hcc_open : IsOpen (connectedComponentIn (points V₀) z) := V₀.isOpen.connectedComponentIn
      refine Filter.mem_of_superset (hcc_open.mem_nhds (mem_connectedComponentIn hzV)) fun w hw => ⟨connectedComponentIn_subset _ _ hw, fun hwE => hznE ?_⟩
      -- Both `w` and `z` lie in the same connected component of `V₀ = (e.trace 0)ᶜ`, so `pt w` and `pt z` lie in the same
      -- connected component of `(pt '' e.trace 0)ᶜ`, hence `w ∈ e.exterior 0 → z ∈ e.exterior 0`.
      have hconn_pt : IsConnected (pt '' connectedComponentIn (points V₀) z) :=
        (isConnected_connectedComponentIn_iff.2 hzV).image pt OnePoint.continuous_coe.continuousOn
      have hsub_compl : pt '' connectedComponentIn (points V₀) z ⊆ (pt '' e.trace 0)ᶜ := by
        rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        have : u = v := OnePoint.coe_injective huv.symm
        exact connectedComponentIn_subset _ _ hu (this ▸ hv)
      have hsame : connectedComponentIn (pt '' e.trace 0)ᶜ (pt z) = connectedComponentIn (pt '' e.trace 0)ᶜ (pt w) :=
        connectedComponentIn_eq (hconn_pt.isPreconnected.subset_connectedComponentIn ⟨z, mem_connectedComponentIn hzV, rfl⟩ hsub_compl ⟨w, hw, rfl⟩)
      have hw_cc : pt w ∈ connectedComponentIn (pt '' e.trace 0)ᶜ pole := hwE
      have hpole_eq : connectedComponentIn (pt '' e.trace 0)ᶜ pole = connectedComponentIn (pt '' e.trace 0)ᶜ (pt w) :=
        connectedComponentIn_eq hw_cc
      change pt z ∈ connectedComponentIn (pt '' e.trace 0)ᶜ pole
      rw [hpole_eq, ← hsame]
      exact mem_connectedComponentIn (hsub_compl ⟨z, mem_connectedComponentIn hzV, rfl⟩)
    have hbij_ext : SupercriticalConformalCovariance.IsConformalBijection (localCoord (e.inv 0)) punctured ExtWin := by
      refine ⟨by change DifferentiableOn ℂ (localCoord (e.inv 0)) (points punctured); rw [PlaneTurn.points_punctured]; exact hF_conf.1, ?_⟩
      refine ⟨fun w hw => by change localCoord (e.inv 0) w ∈ points ExtWin; rw [show points ExtWin = e.exterior 0 from rfl, hExt_eq]; exact ⟨w, hw, rfl⟩,
        by change InjOn (localCoord (e.inv 0)) (points punctured); rw [PlaneTurn.points_punctured]; exact hF_conf.2.injOn,
        fun u hu => by change u ∈ e.exterior 0 at hu; rw [hExt_eq] at hu; exact hu⟩
    -- Pullback rule for `cutExteriorField p e 0`.
    have hd_chart : DifferentiableOn ℂ (localCoord (e.inv 0)) (points punctured) := by
      rw [PlaneTurn.points_punctured]; exact hF_conf.1
    have hi_chart : InjOn (localCoord (e.inv 0)) (points punctured) := by
      rw [PlaneTurn.points_punctured]; exact hF_conf.2.injOn
    have hm_chart : MapsTo (localCoord (e.inv 0)) (points punctured) (points (⊤ : Window)) := fun _ _ => trivial
    have hc_chart : ContinuousOn (fun z => -e.chartTerm p 0 (localCoord (e.inv 0) z)) (points punctured) :=
      ((PlaneTurn.continuousOn_chartTerm hf_tip p).comp hd_chart.continuousOn
        (fun w hw => hExt_eq ▸ ⟨w, hw, rfl⟩)).neg
    obtain ⟨P_ext, hP_supp, hP_eval, hP_int, hP_jac⟩ :=
      N4_6FieldCompose.pullAdd_rule hd_chart hi_chart hm_chart hc_chart
    -- Note `ψ n` is supported in `punctured` (since `o.f '' hCap (2*o.R) ⊆ punctured`).
    -- `hψ_pair` uses `restrictField punctured K` where `K` is `DiskField`; we can read `cutExteriorField p e 0 g`
    -- directly via `pullAdd_rule` on `o.f`.
    obtain ⟨hd_o, hi_o, hm_o⟩ := PlaneTurn.opening_chart (-e.U 0) (-e.V 0) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)
      hv.2.1 hv.2.2.1
    have hc_o : ContinuousOn (o.correction p.q p.b) (points (hCap (2 * o.R))) :=
      (PlaneTurn.continuousOn_correction (-e.U 0) (-e.V 0) p.ρ _ _ _ hv.2.1 hv.2.2.1 p.q p.b).mono fun w hw => by
        have hlt : ‖w‖ < 2 * o.R := (PlaneTurn.mem_of_points_hCap hw).2
        exact mem_ball_zero_iff.2 (by
          have hR : 0 < o.R := hv.2.1
          have : 2 * o.R < 2 * o.R + o.R := by linarith
          exact hlt.trans_le (by dsimp only [o] at hR ⊢; linarith))
    obtain ⟨P_o, hPo_supp, hPo_eval, hPo_int, _⟩ := N4_6FieldCompose.pullAdd_rule hd_o hi_o hm_o hc_o
    -- For each `n`, let `φ_n := bankTest (hCap (2*o.R)) (bumpIn o.interval) n`, `ψ_p n := P_o (φ_n) : TestOn punctured`,
    -- and `Φ_n := P_ext (ψ_p n) : PlaneTest`.
    let φ_b (n : ℕ) : Test (hCap (2 * o.R)) := bankTest (hCap (2 * o.R)) (bumpIn o.interval) n
    let ψ_p (n : ℕ) : Test punctured := P_o (φ_b n)
    let Φ (n : ℕ) : PlaneTest := P_ext (ψ_p n)
    have hΦ_supp (n : ℕ) : tsupport (Φ n : ℂ → ℝ) ⊆ points ExtWin := by
      intro z hz; change z ∈ e.exterior 0; rw [hExt_eq]; exact hP_supp (ψ_p n) hz
    -- Compare `ψ_p n` with `ψ n : DiskTest`: they agree pointwise on `ℂ`.
    have hψ_p_eq (n : ℕ) : (ψ_p n : ℂ → ℝ) = (ψ n : ℂ → ℝ) := by
      -- Both satisfy `∫ m * ψ = ∫ m (o.f w) * φ_b n w` for all continuous `m`.
      -- evaluate `hψ_pair n` on `regular dWin m`.
      have h1 : ∀ (K : DiskField), K (testIncl punctured dWin (ψ_p n)) = K (ψ n) := fun K => by
        have hA := hψ_pair n K
        have hB := hPo_eval (restrictField punctured K) (φ_b n)
        rw [N25_2.restrictField_eq (show punctured ≤ dWin from interior_mono diff_subset), restrictDist_apply] at hB
        have hB' : pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) (restrictField punctured K) (φ_b n) =
            K (testIncl punctured dWin (ψ_p n)) + ∫ z, o.correction p.q p.b z * φ_b n z := by
          simpa [ψ_p, N25_2.restrictField_eq (show punctured ≤ dWin from interior_mono diff_subset), restrictDist_apply] using hB
        have hA' : K (ψ n) + ∫ z, o.correction p.q p.b z * φ_b n z =
            pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) (restrictField punctured K) (φ_b n) := by
          simpa [o, φ_b, hV_eq] using hA.symm
        linarith
      have htest_eq : testIncl punctured dWin (ψ_p n) = ψ n := by
        by_contra hne
        have hdiff_ne : testIncl punctured dWin (ψ_p n) - ψ n ≠ 0 := sub_ne_zero.2 hne
        obtain ⟨z₀, hz₀⟩ : ∃ z₀, (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) z₀ ≠ 0 := by
          by_contra hall; push_neg at hall; exact hdiff_ne (by ext z; exact hall z)
        have hK0 := h1 (regular dWin (fun z => (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) z))
        have hsub0 : regular dWin (fun z => (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) z)
            (testIncl punctured dWin (ψ_p n) - ψ n) = 0 := by
          rw [map_sub, hK0, sub_self]
        have hreg := N25_2.regular_apply (W := dWin) (f := (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ))
          ((testIncl punctured dWin (ψ_p n) - ψ n).continuous.continuousOn.locallyIntegrableOn dWin.isOpen.measurableSet)
          (testIncl punctured dWin (ψ_p n) - ψ n)
        rw [show (regular dWin fun z => (⇑((testIncl punctured dWin) (ψ_p n)) - ⇑(ψ n)) z) =
          regular dWin (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) from rfl, hreg] at hsub0
        have hcont_sq : Continuous (fun z => (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) z *
            (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) z) := by fun_prop
        have hzero_all := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun z => mul_self_nonneg _)
          (hcont_sq.integrable_of_hasCompactSupport ((testIncl punctured dWin (ψ_p n) - ψ n).hasCompactSupport.mul_right))).1 hsub0
        have hcz := (hcont_sq.ae_eq_iff_eq volume continuous_const).1 hzero_all
        have := congrFun hcz z₀
        exact hz₀ (mul_self_eq_zero.1 this)
      ext z
      rw [← congrFun (coe_testIncl (show punctured ≤ dWin from interior_mono diff_subset) (ψ_p n)) z, htest_eq]
    -- Express `selectedBankRead p n (⟨e, hg⟩, g) = g (Φ n) + c_n`.
    let c_n (n : ℕ) : ℝ :=
      (∫ w, (-e.chartTerm p 0 (localCoord (e.inv 0) w)) * ψ_p n w) +
      (∫ w, o.correction p.q p.b w * φ_b n w) -
      (if o.x < 0 then -lam p.q else lam p.q)
    have hread_eq (n : ℕ) (g : PlaneField) :
        N29_2.selectedBankRead p n (⟨e, hg⟩, g) = g (Φ n) + c_n n := by
      unfold N29_2.selectedBankRead N29_2.fixedBankRead
      have h1 : pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) (cutExteriorField p e 0 g) (φ_b n) =
          cutExteriorField p e 0 g (ψ_p n) + ∫ w, o.correction p.q p.b w * φ_b n w :=
        hPo_eval (cutExteriorField p e 0 g) (φ_b n)
      have h2 : cutExteriorField p e 0 g (ψ_p n) =
          g (Φ n) + ∫ w, (-e.chartTerm p 0 (localCoord (e.inv 0) w)) * ψ_p n w :=
        hP_eval g (ψ_p n)
      have hI_match : bankTest (hCap (2 * N29_2.radius a_code))
          (bumpIn (N29_2.unmarkedAnchorInterval (N29_2.radius a_code) (N29_2.anchor a_code))) n = φ_b n := by
        dsimp only [φ_b, o]; rw [hI_eq]
      change pullAdd (hCap (2 * N29_2.radius a_code)) o.f (o.correction p.q p.b) (cutExteriorField p e 0 g)
          (bankTest (hCap (2 * N29_2.radius a_code))
            (bumpIn (N29_2.unmarkedAnchorInterval (N29_2.radius a_code) (N29_2.anchor a_code))) n) -
          (if N29_2.anchor a_code < 0 then -lam p.q else lam p.q) = _
      rw [hI_match, h1, h2]
      dsimp only [c_n, o]; ring
    -- Compute mean `μ_n = M (Φ n) + c_n n → 0` and variance `v_n = greenCov (e.outside 0) (Φ n) (Φ n) → 0`.
    have hmean_zero : Tendsto (fun n => M (Φ n) + c_n n) atTop (𝓝 0) := by
      have hM_eq_ev : ∀ᶠ n in atTop, M (Φ n) + c_n n =
          ∫ w, (o.a.harmonic p.q p.C (o.f w) + o.correction p.q p.b w - o.word.heights p.q o.x) * φ_b n w := by
        filter_upwards [BankTest.eventually_mass_bankTest hv] with n hmass1
        have hrep_n : M (Φ n) = ∫ z, e.mean p 0 z * Φ n z :=
          hrep (Φ n) ((hΦ_supp n).trans hExt_le)
        have hext_eq : (∫ z, e.mean p 0 z * Φ n z) =
            ∫ w, e.mean p 0 (localCoord (e.inv 0) w) * ψ_p n w := hP_int (e.mean p 0) (ψ_p n)
        have hmean_on : ∀ w ∈ points punctured,
            e.mean p 0 (localCoord (e.inv 0) w) + (-e.chartTerm p 0 (localCoord (e.inv 0) w)) =
            o.a.harmonic p.q p.C w := fun w hw => by
          have hmem : localCoord (e.inv 0) w ∈ e.exterior 0 := hExt_eq ▸ ⟨w, hw, rfl⟩
          rw [PlaneRay.mean, if_pos hmem, PlaneRay.extMean]
          have hj : e.jCoord 0 (localCoord (e.inv 0) w) = w :=
            N21_3.jCoord_chart hf_tip (by simpa [PlaneTurn.points_punctured] using hw)
          rw [hj]
          have heq_h : (e.lifted p.ρ 0).harmonic p.q p.C w = o.a.harmonic p.q p.C w := by
            have hw_eq : o.a = e.lifted p.ρ 0 := by
              simp [o, PlaneTurn.before, PlaneRay.lifted, hV_eq, CircleWord.reciprocal]
            rw [hw_eq]
          linarith
        have hint_a : Integrable (fun w => e.mean p 0 (localCoord (e.inv 0) w) * ψ_p n w) := by
          have hcont_m : ContinuousOn (fun w => e.mean p 0 (localCoord (e.inv 0) w)) (points punctured) := by
            have h1 : ContinuousOn (fun w => o.a.harmonic p.q p.C w + e.chartTerm p 0 (localCoord (e.inv 0) w)) (points punctured) :=
              ((N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn.mono (fun w hw => (by
                have : w ∈ points dWin := interior_mono diff_subset hw
                simpa [dWin, IGBlueprint.D, win, points, isOpen_ball.interior_eq, mem_ball_zero_iff] using this : w ∈ ball 0 1))).add
                ((PlaneTurn.continuousOn_chartTerm hf_tip p).comp hd_chart.continuousOn fun w hw => hExt_eq ▸ ⟨w, hw, rfl⟩)
            refine h1.congr fun w hw => ?_
            have := hmean_on w hw; linarith
          exact N25_2.integrable_mul_test hcont_m (ψ_p n)
        have hint_b : Integrable (fun w => (-e.chartTerm p 0 (localCoord (e.inv 0) w)) * ψ_p n w) :=
          N25_2.integrable_mul_test hc_chart (ψ_p n)
        have hcomb1 : M (Φ n) + ∫ w, (-e.chartTerm p 0 (localCoord (e.inv 0) w)) * ψ_p n w =
            ∫ w, o.a.harmonic p.q p.C w * ψ_p n w := by
          rw [hrep_n, hext_eq, ← integral_add hint_a hint_b]
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          by_cases hw : w ∈ points punctured
          · dsimp only; rw [← add_mul, hmean_on w hw]
          · have h0 : ψ_p n w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw ((ψ_p n).tsupport_subset h)
            simp [h0]
        have hcomb2 : (∫ w, o.a.harmonic p.q p.C w * ψ_p n w) =
            ∫ w, o.a.harmonic p.q p.C (o.f w) * φ_b n w := hPo_int (o.a.harmonic p.q p.C) (φ_b n)
        have hht : o.word.heights p.q o.x = if o.x < 0 then -lam p.q else lam p.q :=
          N29_2.heights_at_unforced hu p.q
        
        have hint1 : Integrable (fun w => o.a.harmonic p.q p.C (o.f w) * φ_b n w) :=
          N25_2.integrable_mul_test (((N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn.mono
            (fun w hw => (by
              have : w ∈ points dWin := interior_mono diff_subset hw
              simpa [dWin, IGBlueprint.D, win, points, isOpen_ball.interior_eq, mem_ball_zero_iff] using this : w ∈ ball 0 1))).comp hd_o.continuousOn hm_o) (φ_b n)
        have hint2 : Integrable (fun w => o.correction p.q p.b w * φ_b n w) :=
          N25_2.integrable_mul_test hc_o (φ_b n)
        have hint3 : Integrable (fun w => o.word.heights p.q o.x * φ_b n w) :=
          (φ_b n).continuous.integrable_of_hasCompactSupport (φ_b n).hasCompactSupport |>.const_mul _
        dsimp only [c_n]
        have hht_int : o.word.heights p.q o.x = ∫ w, o.word.heights p.q o.x * φ_b n w := by
          rw [integral_const_mul, show (∫ w, φ_b n w) = 1 by unfold mass at hmass1; exact hmass1, mul_one]
        rw [← add_sub_assoc, ← add_assoc, hcomb1, hcomb2, ← hht, ← integral_add hint1 hint2]
        conv_lhs => rw [hht_int]
        rw [← integral_sub (f := fun w => o.a.harmonic p.q p.C (o.f w) * φ_b n w + o.correction p.q p.b w * φ_b n w)
          (hint1.add hint2) hint3]
        refine integral_congr_ae (ae_of_all _ fun w => ?_); ring
      have hlim : Tendsto (fun n => ∫ w, (o.a.harmonic p.q p.C (o.f w) + o.correction p.q p.b w - o.word.heights p.q o.x) * φ_b n w) atTop (𝓝 0) := by
        simpa [o, φ_b, hV_eq] using
          N28_3.arbitrary_opening_bank_mean hp (e.U 0) (e.X 0) hX0 (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code) hv' hu'
      exact hlim.congr' (hM_eq_ev.mono fun _ h => h.symm)
    have hvar_zero : Tendsto (fun n => greenCov (e.outside 0) (Φ n) (Φ n)) atTop (𝓝 0) := by
      -- Show `Φ n` is the conformal pushforward of `ψ_p n`, so `greenCov (e.outside 0) (Φ n) (Φ n) = greenCov ExtWin (Φ n) (Φ n) = greenCov punctured (ψ_p n) (ψ_p n) = greenCov dWin (ψ n) (ψ n) ≤ C_b * (1/2)^n → 0`.
      have hΦ_cov (n : ℕ) : greenCov (e.outside 0) (Φ n) (Φ n) = greenCov (points dWin) (ψ n) (ψ n) := by
        let Φ_ext : TestOn ExtWin := ⟨Φ n, (Φ n).contDiff, (Φ n).hasCompactSupport, hΦ_supp n⟩
        have hΦ_push : Φ_ext = SupercriticalConformalCovariance.confPushTest hbij_ext (ψ_p n) := by
          ext z
          by_cases hz : z ∈ points ExtWin
          · change z ∈ e.exterior 0 at hz; rw [hExt_eq] at hz
            obtain ⟨w, hw, rfl⟩ := hz
            have h1 := hP_jac (ψ_p n) w hw
            have h2 : SupercriticalConformalCovariance.confPushTest hbij_ext (ψ_p n) (localCoord (e.inv 0) w) *
                ‖deriv (localCoord (e.inv 0)) w‖ ^ 2 = ψ_p n w := by
              change SmallGammaGeodesics.CC.confPullFun (Function.invFunOn (localCoord (e.inv 0)) (punctured : Set ℂ))
                ExtWin (ψ_p n) (localCoord (e.inv 0) w) * ‖deriv (localCoord (e.inv 0)) w‖ ^ 2 = _
              rw [SmallGammaGeodesics.CC.confPullFun_of_mem (by change localCoord (e.inv 0) w ∈ e.exterior 0; rw [hExt_eq]; exact ⟨w, hw, rfl⟩),
                hbij_ext.2.injOn.leftInvOn_invFunOn hw]
              have hinv := SmallGammaGeodesics.CC.deriv_leftInv_mul punctured.isOpen hbij_ext.1
                hbij_ext.2.injOn hbij_ext.2.injOn.leftInvOn_invFunOn hw
              have hn := congrArg norm hinv
              rw [norm_mul, norm_one] at hn
              have he : ‖deriv (Function.invFunOn (localCoord (e.inv 0)) (punctured : Set ℂ)) (localCoord (e.inv 0) w)‖ ^ 2 *
                  ‖deriv (localCoord (e.inv 0)) w‖ ^ 2 = 1 := by rw [← mul_pow, hn, one_pow]
              change ‖deriv (Function.invFunOn (localCoord (e.inv 0)) (punctured : Set ℂ)) (localCoord (e.inv 0) w)‖ ^ 2 *
                ψ_p n w * ‖deriv (localCoord (e.inv 0)) w‖ ^ 2 = _
              rw [mul_right_comm, he, one_mul]
            exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2
              (QuantumZipper.CA.deriv_ne_zero_of_injOn punctured.isOpen hd_chart hi_chart hw))) (h1.trans h2.symm)
          · change (Φ n : ℂ → ℝ) z = (SupercriticalConformalCovariance.confPushTest hbij_ext (ψ_p n) : ℂ → ℝ) z
            rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hΦ_supp n h)),
              image_eq_zero_of_notMem_tsupport (fun h => hz ((SupercriticalConformalCovariance.confPushTest hbij_ext (ψ_p n)).tsupport_subset h))]
        have h1 : greenCov (e.outside 0) (Φ n) (Φ n) = zeroGFFTestCov V₀ (testIncl ExtWin V₀ Φ_ext) (testIncl ExtWin V₀ Φ_ext) := by
          unfold greenCov; congr 1 <;> exact (coe_testIncl hExt_le Φ_ext).symm
        rw [h1, hcov_clopen hExt_le hExt_diff_open Φ_ext, hΦ_push,
          SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hbij_ext]
        -- Now `zeroGFFTestCov punctured (ψ_p n) (ψ_p n) = zeroGFFTestCov dWin (ψ n) (ψ n)` via `zeroGFFTestCov_sdiff_finset` on `{0}`.
        have hpunc_eq : (punctured : Set ℂ) = (dWin : Set ℂ) \ ({(0 : ℂ)} : Finset ℂ) := by
          change points punctured = _; rw [PlaneTurn.points_punctured]; ext z
          simp [N21_3.puncDisc, dWin, IGBlueprint.D, win, points, isOpen_ball.interior_eq, mem_ball_zero_iff]
        have h2 := zeroGFFTestCov_sdiff_finset dWin.isOpen ({0} : Finset ℂ)
          (ψ n).continuous (ψ n).hasCompactSupport (ψ n).continuous (ψ n).hasCompactSupport
        unfold greenCov
        change zeroGFFTestCov (punctured : Set ℂ) (ψ_p n : ℂ → ℝ) (ψ_p n : ℂ → ℝ) =
          zeroGFFTestCov (dWin : Set ℂ) (ψ n : ℂ → ℝ) (ψ n : ℂ → ℝ)
        rw [← h2, hpunc_eq]
        congr 1 <;> exact hψ_p_eq n
      simp_rw [hΦ_cov]
      refine squeeze_zero' (Eventually.of_forall fun n => LQGMetric.zeroGFFTestCov_self_nonneg (N21_1Pair.diskWin_admissible) (ψ n))
        hψ_var ?_
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul C_b)
    -- Step 3: By Chebyshev on `gaussianReal (M (Φ n) + c_n n) (v_n)`, `μ {g | p.r / 3 ≤ |selectedBankRead p n|} → 0`.
    have hprob_zero : Tendsto (fun n => μ {g : PlaneField | p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)|}) atTop (𝓝 0) := by
      have hev_mean : ∀ᶠ n in atTop, |M (Φ n) + c_n n| ≤ p.r / 6 := by
        have := hmean_zero.abs
        rw [abs_zero] at this
        exact this.eventually (Iic_mem_nhds (by positivity))
      have hle : ∀ᶠ n in atTop,
          μ {g : PlaneField | p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)|} ≤
          ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2) := by
        filter_upwards [hev_mean] with n hmn
        have hsub : {g : PlaneField | p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)|} ⊆
            (fun g => g (Φ n)) ⁻¹' {u : ℝ | p.r / 6 ≤ |u - M (Φ n)|} := fun g hg' => by
          simp only [mem_preimage, mem_setOf_eq] at hg' ⊢
          rw [hread_eq n g] at hg'
          have htri : |g (Φ n) + c_n n| ≤ |g (Φ n) - M (Φ n)| + |M (Φ n) + c_n n| := by
            have heq : g (Φ n) + c_n n = (g (Φ n) - M (Φ n)) + (M (Φ n) + c_n n) := by ring
            rw [heq]; exact abs_add_le _ _
          linarith
        calc μ {g | p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)|}
            ≤ μ ((fun g => g (Φ n)) ⁻¹' {u : ℝ | p.r / 6 ≤ |u - M (Φ n)|}) := measure_mono hsub
          _ = (gaussianReal (M (Φ n)) (greenCov (e.outside 0) (Φ n) (Φ n)).toNNReal)
                {u : ℝ | p.r / 6 ≤ |u - M (Φ n)|} := by
              rw [← hμ_eval (Φ n)]
              exact (Measure.map_apply (measurable_distOn_apply (Φ n))
                (measurableSet_le measurable_const ((measurable_id.sub_const _).abs))).symm
          _ ≤ ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2) := by
              set v := (greenCov (e.outside 0) (Φ n) (Φ n)).toNNReal
              let Φ_V₀ : TestOn V₀ := ⟨Φ n, (Φ n).contDiff, (Φ n).hasCompactSupport, (hΦ_supp n).trans hExt_le⟩
              have hnn : 0 ≤ greenCov (e.outside 0) (Φ n) (Φ n) := by
                have := LQGMetric.zeroGFFTestCov_self_nonneg hV₀_adm Φ_V₀
                exact this
              have hint : Integrable (fun u : ℝ => (u - M (Φ n)) ^ 2) (gaussianReal (M (Φ n)) v) :=
                (memLp_id_gaussianReal 2).sub (memLp_const _) |>.integrable_sq
              have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hint ((p.r / 6) ^ 2)
              have hvar_eq : (∫ u, (u - M (Φ n)) ^ 2 ∂gaussianReal (M (Φ n)) v) = (v : ℝ) := by
                have h1 := variance_id_gaussianReal (μ := M (Φ n)) (v := v)
                rw [variance_eq_integral measurable_id.aemeasurable] at h1
                simp only [id_eq, integral_id_gaussianReal] at h1
                exact h1
              have hsub2 : {u : ℝ | p.r / 6 ≤ |u - M (Φ n)|} ⊆ {u : ℝ | (p.r / 6) ^ 2 ≤ (u - M (Φ n)) ^ 2} :=
                fun u hu => by
                  have := pow_le_pow_left₀ (by positivity : 0 ≤ p.r / 6) hu 2
                  simpa [sq_abs] using this
              calc gaussianReal (M (Φ n)) v {u | p.r / 6 ≤ |u - M (Φ n)|}
                  ≤ gaussianReal (M (Φ n)) v {u | (p.r / 6) ^ 2 ≤ (u - M (Φ n)) ^ 2} := measure_mono hsub2
                _ = ENNReal.ofReal ((gaussianReal (M (Φ n)) v).real {u | (p.r / 6) ^ 2 ≤ (u - M (Φ n)) ^ 2}) := by
                    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
                _ ≤ ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2) := by
                    refine ENNReal.ofReal_le_ofReal ?_
                    rw [le_div_iff₀ (by positivity), mul_comm, ← Real.coe_toNNReal _ hnn]
                    exact hmark.trans_eq hvar_eq
      have h0 : Tendsto (fun n => ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2)) atTop (𝓝 (ENNReal.ofReal 0)) :=
          (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa [zero_div] using hvar_zero.div_const ((p.r / 6) ^ 2))
        simpa using h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ => zero_le) hle
    -- Step 4: Any `g` with `selectedBankRead → L` and `|L| ≥ p.r / 2` eventually has `|selectedBankRead| ≥ p.r / 3`.
    let Bad := {g : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e, hg⟩, g))| ∧
      ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e, hg⟩, g)) atTop (𝓝 L)}
    have hBad_sub : Bad ⊆ ⋃ N : ℕ, ⋂ n ≥ N, {g : PlaneField | p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)|} := by
      intro g ⟨hLge, L, hL⟩
      rw [hL.limUnder_eq] at hLge
      have hev : ∀ᶠ n in atTop, p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)| :=
        (hL.abs).eventually (Ici_mem_nhds (by linarith))
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      exact mem_iUnion.2 ⟨N, mem_iInter₂.2 hN⟩
    have hBad0 : ∀ N : ℕ, μ (⋂ n ≥ N, {g : PlaneField | p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)|}) = 0 := fun N => by
      refine le_antisymm ?_ zero_le
      refine ge_of_tendsto hprob_zero ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact measure_mono (biInter_subset_of_mem hn)
    exact measure_mono_null hBad_sub (measure_iUnion_null hBad0)
  -- Step 3c: Use `ν_ray := condDistrib (encodePlane ∘ e_of) (H₀ ∘ (e_of, F)) Q_ent` to average the
  -- measurable bad-event indicator over `c ~ ν_ray h`. Since `selectedBankRead p n` depends ONLY on
  -- `(decodePlane c).absolute 0 = h.2`, the average is `H₀`-a.e. constant across `c`, measurable on
  -- `MarkedHistory × PlaneField`, and integrates to `0` against `K₀ (H₀ x)`.
  let H₀ : PlaneRay × PlaneField → MarkedHistory := markedObservation (fun _ : PlaneRay => (0 : ℝ))
  have hH₀_m : AEMeasurable H₀ J_full := hGK₀.1
  have hQ_cont : ∀ᵐ y ∂Q_ent, e_of y ∈ N20_0.planeCont :=
    ae_of_all _ fun y => decodePlane_cont (y.1 0).1
  have hH₀_Q_m : Measurable (fun y : N21_2.EntranceSample => H₀ (e_of y, F y)) :=
    measurable_const.prodMk (measurable_absolute_cont he_m (fun y => decodePlane_cont (y.1 0).1) measurable_const)
  -- Pick a measurable good set `G_code ⊆ PlaneCode` of full `Q_ent.map (encodePlane ∘ e_of)`-measure
  -- inside `{c | (decodePlane c).generated ∧ (decodePlane c).normalized ∧ (decodePlane c).X 0 ∈ Icc 0 fullTurn}`.
  have hCode_good : ∀ᵐ c ∂(Q_ent.map (fun y => encodePlane (e_of y))),
      (decodePlane c).generated ∧ (decodePlane c).normalized ∧ (decodePlane c).X 0 ∈ Icc 0 fullTurn := by
    have hm_enc : Measurable (fun y : N21_2.EntranceSample => encodePlane (e_of y)) :=
      measurable_encodePlane.comp he_m
    have hae_Q : ∀ᵐ y ∂Q_ent, (decodePlane (encodePlane (e_of y))).generated ∧
        (decodePlane (encodePlane (e_of y))).normalized ∧
        (decodePlane (encodePlane (e_of y))).X 0 ∈ Icc 0 fullTurn := by
      filter_upwards [hQ_gen, hQ_cont] with y ⟨hg, hn, hX⟩ hc
      rw [decodePlane_encode hc]; exact ⟨hg, hn, hX⟩
    exact N21_2.ae_map_pred_standard hm_enc hae_Q
  obtain ⟨G_code, hG_code_m, hG_code_ae, hG_code_spec⟩ := OnGood.exists_good hCode_good
  -- Measurable bad-event indicator `Ind_bad : PlaneCode × PlaneField → ℝ≥0∞` using `N29_2.measurable_selectedBankRead`.
  let readCode (n : ℕ) (q : PlaneCode × PlaneField) : ℝ :=
    if h : q.1 ∈ G_code then N29_2.selectedBankRead p n (⟨decodePlane q.1, (hG_code_spec q.1 h).1⟩, q.2) else 0
  have hreadCode_m (n : ℕ) : Measurable (readCode n) := by
    let f_sub : G_code × PlaneField → ℝ := fun q =>
      N29_2.selectedBankRead p n (⟨decodePlane q.1.1, (hG_code_spec q.1.1 q.1.2).1⟩, q.2)
    have hf_sub_m : Measurable f_sub :=
      (N29_2.measurable_selectedBankRead p n).comp
        (((measurable_decodePlane.comp measurable_subtype_coe).comp measurable_fst).subtype_mk.prodMk measurable_snd)
    have hG_prod : MeasurableSet (G_code ×ˢ (univ : Set PlaneField)) := hG_code_m.prod MeasurableSet.univ
    have heq : readCode n = fun q => if h : q ∈ G_code ×ˢ (univ : Set PlaneField) then
        f_sub (⟨q.1, h.1⟩, q.2) else 0 := by
      funext ⟨c, g⟩; by_cases hc : c ∈ G_code <;> simp [readCode, f_sub, hc]
    rw [heq]
    have hcomp : Measurable (fun q : (G_code ×ˢ (univ : Set PlaneField) : Set (PlaneCode × PlaneField)) =>
        f_sub (⟨q.1.1, q.2.1⟩, q.1.2)) :=
      hf_sub_m.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_snd.comp measurable_subtype_coe))
    exact hcomp.dite measurable_const hG_prod
  -- Use `B_lim` (Cauchy + `|limUnder| ≥ p.r / 2`), which is Borel and directly equals the set in `hK₀_zero`.
  let B_lim : Set (PlaneCode × PlaneField) :=
    {q : PlaneCode × PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => readCode n q)|} ∩
    ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N, {q : PlaneCode × PlaneField | |readCode m q - readCode n q| ≤ 1 / ((k : ℝ) + 1)}
  have hB_lim_m : MeasurableSet B_lim :=
    (measurableSet_le measurable_const
      (StronglyMeasurable.limUnder fun n => (hreadCode_m n).stronglyMeasurable).measurable.abs).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
        MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
          MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
            measurableSet_le ((hreadCode_m m).sub (hreadCode_m n)).abs measurable_const)
  have hB_lim_iff : ∀ q : PlaneCode × PlaneField,
      q ∈ B_lim ↔ (p.r / 2 ≤ |limUnder atTop (fun n => readCode n q)| ∧
        ∃ L : ℝ, Tendsto (fun n => readCode n q) atTop (𝓝 L)) := fun q => by
    simp only [B_lim, mem_inter_iff, mem_setOf_eq, mem_iInter, mem_iUnion]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hcauchy
      have hc : CauchySeq (fun n => readCode n q) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := hcauchy k
        exact ⟨N, fun m hm n hn => (by simpa [Real.dist_eq] using hN m hm n hn : dist (readCode m q) (readCode n q) ≤ 1 / ((k : ℝ) + 1)).trans_lt hk⟩
      exact cauchySeq_tendsto_of_complete hc
    · rintro ⟨L, hL⟩ k
      have hc := hL.cauchySeq
      rw [Metric.cauchySeq_iff] at hc
      obtain ⟨N, hN⟩ := hc (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun m hm n hn => le_of_lt (by simpa [Real.dist_eq] using hN m hm n hn)⟩
  -- Conditional distribution `ν_ray : Kernel MarkedHistory PlaneCode` of `encodePlane (e_of y)` given `H₀ (e_of y, F y)` under `Q_ent`.
  let ν_ray : Kernel MarkedHistory PlaneCode :=
    condDistrib (encodePlane ∘ e_of) (fun y => H₀ (e_of y, F y)) Q_ent
  have hG_ν : Given Q_ent (fun y => H₀ (e_of y, F y)) (encodePlane ∘ e_of) ν_ray :=
    given_condDistrib hH₀_Q_m.aemeasurable (measurable_encodePlane.comp he_m).aemeasurable
  -- For `Q_ent`-a.e. `y`, for `(ν_ray (H₀ (e_of y, F y)))`-a.e. `c`: `c ∈ G_code` and `(decodePlane c).absolute 0 = (e_of y).absolute 0`.
  have hν_good' : ∀ᵐ y ∂Q_ent, ∀ᵐ c ∂ν_ray (H₀ (e_of y, F y)),
      c ∈ G_code ∧ (decodePlane c).absolute 0 = (e_of y).absolute 0 := by
    have habs_m : Measurable (fun c : PlaneCode => encodePlane ((decodePlane c).absolute 0)) :=
      measurable_encodePlane.comp (measurable_absolute_cont measurable_decodePlane (fun c => decodePlane_cont c) measurable_const)
    let GoodRel' : Set (MarkedHistory × PlaneCode) :=
      {p | p.2 ∈ G_code ∧ encodePlane ((decodePlane p.2).absolute 0) = encodePlane p.1.2}
    have hGoodRel'_m : MeasurableSet GoodRel' :=
      (hG_code_m.preimage measurable_snd).inter
        (measurableSet_eq_fun (habs_m.comp measurable_snd) (measurable_encodePlane.comp (measurable_snd.comp measurable_fst)))
    have hcomp : Q_ent.map (fun y => (H₀ (e_of y, F y), encodePlane (e_of y))) =
        (Q_ent.map (fun y => H₀ (e_of y, F y))) ⊗ₘ ν_ray :=
      (ProbabilityTheory.compProd_map_condDistrib hH₀_Q_m.aemeasurable (measurable_encodePlane.comp he_m).aemeasurable).symm
    have hae_rel' : ∀ᵐ p ∂((Q_ent.map (fun y => H₀ (e_of y, F y))) ⊗ₘ ν_ray), p ∈ GoodRel' := by
      have hm_pair : Measurable (fun y : N21_2.EntranceSample => (H₀ (e_of y, F y), encodePlane (e_of y))) :=
        hH₀_Q_m.prodMk (measurable_encodePlane.comp he_m)
      change ∀ᵐ p ∂((Q_ent.map (fun y => H₀ (e_of y, F y))) ⊗ₘ ν_ray), p ∈ GoodRel'
      rw [show (Q_ent.map (fun y => H₀ (e_of y, F y))) ⊗ₘ ν_ray = Q_ent.map (fun y => (H₀ (e_of y, F y), encodePlane (e_of y))) from hcomp.symm]
      refine (ae_map_iff hm_pair.aemeasurable hGoodRel'_m).2 ?_
      have hG_Q : ∀ᵐ y ∂Q_ent, encodePlane (e_of y) ∈ G_code :=
        ae_of_ae_map (measurable_encodePlane.comp he_m).aemeasurable hG_code_ae
      filter_upwards [hG_Q, hQ_cont] with y hGy hcy
      exact ⟨hGy, by rw [decodePlane_encode hcy]; rfl⟩
    filter_upwards [ae_of_ae_map hH₀_Q_m.aemeasurable (Measure.ae_ae_of_ae_compProd hae_rel'), hQ_cont] with y hy hcy
    have habs_cont : (e_of y).absolute 0 ∈ N20_0.planeCont :=
      ⟨⟨hcy.1.1.comp (continuous_const.min continuous_id), hcy.1.2.comp (continuous_const.min continuous_id)⟩,
        hcy.2.comp (continuous_const.min continuous_id)⟩
    filter_upwards [hy] with c ⟨hcG, hce⟩
    refine ⟨hcG, ?_⟩
    have hc_cont : (decodePlane c).absolute 0 ∈ N20_0.planeCont :=
      ⟨⟨(decodePlane_cont c).1.1.comp (continuous_const.min continuous_id),
        (decodePlane_cont c).1.2.comp (continuous_const.min continuous_id)⟩,
        (decodePlane_cont c).2.comp (continuous_const.min continuous_id)⟩
    have hdec : decodePlane (encodePlane ((decodePlane c).absolute 0)) =
        decodePlane (encodePlane ((e_of y).absolute 0)) := congrArg decodePlane hce
    rwa [decodePlane_encode hc_cont, decodePlane_encode habs_cont] at hdec
  -- Define `Φ_bad : MarkedHistory × PlaneField → ℝ≥0∞` by averaging `B_lim.indicator 1` over `c ~ ν_ray h`.
  let Φ_bad : MarkedHistory × PlaneField → ℝ≥0∞ := fun p =>
    ∫⁻ c, B_lim.indicator (fun _ => (1 : ℝ≥0∞)) (c, p.2) ∂ν_ray p.1
  have hΦ_bad_m : Measurable Φ_bad := by
    let ker' : Kernel (MarkedHistory × PlaneField) PlaneCode := ν_ray.comap Prod.fst measurable_fst
    have harg_m : Measurable (fun q : (MarkedHistory × PlaneField) × PlaneCode =>
        B_lim.indicator (fun _ => (1 : ℝ≥0∞)) (q.2, q.1.2)) :=
      (measurable_const.indicator hB_lim_m).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact Measurable.lintegral_kernel_prod_right' (κ := ker') harg_m
  -- Key invariance: whenever `r₁.generated`, `r₂.generated`, and `r₁.absolute 0 = r₂.absolute 0`,
  -- `selectedBankRead p n (⟨r₁, _⟩, g) = selectedBankRead p n (⟨r₂, _⟩, g)`.
  have hread_abs0 : ∀ {r₁ r₂ : PlaneRay} (hg₁ : r₁.generated) (hg₂ : r₂.generated)
      (habs : r₁.absolute 0 = r₂.absolute 0) (g : PlaneField) (n : ℕ),
      N29_2.selectedBankRead p n (⟨r₁, hg₁⟩, g) = N29_2.selectedBankRead p n (⟨r₂, hg₂⟩, g) := by
    intro r₁ r₂ hg₁ hg₂ habs g n
    have hU : r₁.U 0 = r₂.U 0 := by simpa [PlaneRay.absolute] using congrArg (fun r : PlaneRay => r.U 0) habs
    have hX : r₁.X 0 = r₂.X 0 := by simpa [PlaneRay.absolute] using congrArg (fun r : PlaneRay => r.X 0) habs
    have hV : r₁.V 0 = r₂.V 0 := by unfold PlaneRay.V; rw [hU, hX]
    have htr : r₁.trace 0 = r₂.trace 0 := by
      have := congrArg (fun r : PlaneRay => r.trace 0) habs
      simpa [trace_absolute] using this
    have hinv : r₁.inv 0 = r₂.inv 0 := by unfold PlaneRay.inv; rw [htr]
    have hdom : r₁.domain 0 = r₂.domain 0 := by unfold PlaneRay.domain; rw [htr]
    have hext : r₁.exterior 0 = r₂.exterior 0 := by unfold PlaneRay.exterior; rw [hdom]
    have hj : r₁.jCoord 0 = r₂.jCoord 0 := by unfold PlaneRay.jCoord PlaneRay.j; rw [hinv]
    have hch : r₁.chartTerm p 0 = r₂.chartTerm p 0 := by
      funext z; unfold PlaneRay.chartTerm PlaneRay.extLog; rw [hext, hj]
    dsimp only [N29_2.selectedBankRead, N29_2.fixedBankRead]
    have heq_cut : cutExteriorField p r₁ 0 g = cutExteriorField p r₂ 0 g := by
      unfold cutExteriorField; rw [hinv, hch]
    let evalB (w v : ℝ) (T : Fld punctured) : ℝ :=
      let a := N29_2.code (N29_2.openingCodeIndex p.ρ w v)
      let o := PlaneTurn.before w v p.ρ (N29_2.target a) (N29_2.radius a) (N29_2.anchor a)
      pullAdd (hCap (2 * N29_2.radius a)) o.f (o.correction p.q p.b) T
        (bankTest (hCap (2 * N29_2.radius a)) (bumpIn (N29_2.unmarkedAnchorInterval (N29_2.radius a) (N29_2.anchor a))) n)
        - (if N29_2.anchor a < 0 then -lam p.q else lam p.q)
    have hstep : evalB (-r₁.U 0) (-r₁.V 0) (cutExteriorField p r₁ 0 g) =
        evalB (-r₂.U 0) (-r₂.V 0) (cutExteriorField p r₂ 0 g) := by
      rw [congrArg Neg.neg hU, congrArg Neg.neg hV, heq_cut]
    exact hstep
  -- Hence for `Q_ent`-a.e. `y` and EVERY `g : PlaneField`:
  -- `Φ_bad (H₀ (e_of y, F y), g) = if (p.r / 2 ≤ |limUnder ...| ∧ ∃ L, Tendsto ...) then 1 else 0`.
  have hΦ_eval : ∀ᵐ y ∂Q_ent, ∀ (hg : (e_of y).generated) (g : PlaneField),
      Φ_bad (H₀ (e_of y, F y), g) =
      ({g' : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g'))| ∧
        ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g')) atTop (𝓝 L)}).indicator
        (fun _ => (1 : ℝ≥0∞)) g := by
    filter_upwards [hν_good'] with y hy hg g
    dsimp only [Φ_bad]
    have hae_c : (fun c => B_lim.indicator (fun _ => (1 : ℝ≥0∞)) (c, g)) =ᵐ[ν_ray (H₀ (e_of y, F y))]
        fun _ => ({g' : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g'))| ∧
          ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g')) atTop (𝓝 L)}).indicator
          (fun _ => (1 : ℝ≥0∞)) g := by
      filter_upwards [hy] with c ⟨hcG, hce⟩
      have hseq : (fun n => readCode n (c, g)) = fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g) :=
        funext fun n => by
          simp only [readCode, dif_pos hcG]
          exact hread_abs0 (hG_code_spec c hcG).1 hg hce g n
      have hiff : (c, g) ∈ B_lim ↔ (p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g))| ∧
          ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g)) atTop (𝓝 L)) := by
        rw [hB_lim_iff, hseq]
      by_cases h1 : (c, g) ∈ B_lim
      · have h2 : g ∈ {g' : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g'))| ∧
            ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g')) atTop (𝓝 L)} := hiff.1 h1
        rw [indicator_of_mem h1, indicator_of_mem h2]
      · have h2 : g ∉ {g' : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g'))| ∧
            ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g')) atTop (𝓝 L)} := fun hm => h1 (hiff.2 hm)
        rw [indicator_of_notMem h1, indicator_of_notMem h2]
    rw [lintegral_congr_ae hae_c, lintegral_const, measure_univ, mul_one]
  -- Now restrict `J_full` to `A_supp := {h : MarkedHistory | ∫⁻ g, Φ_bad (h, g) ∂K₀ h = 0}`.
  let A_zero : Set MarkedHistory := {h : MarkedHistory | (∫⁻ g, Φ_bad (h, g) ∂K₀ h) = 0}
  have hA_zero_m : MeasurableSet A_zero :=
    (Measurable.lintegral_kernel_prod_right' hΦ_bad_m) (measurableSet_singleton 0)
  -- Show `Q_ent`-a.e. `y` satisfies `H₀ (e_of y, F y) ∈ A_zero`.
  have hQ_in_A : ∀ᵐ y ∂Q_ent, H₀ (e_of y, F y) ∈ A_zero := by
    have hK₀_Q : ∀ᵐ y ∂Q_ent, ∀ (hg : (e_of y).generated), (e_of y).normalized → (e_of y).X 0 ∈ Icc 0 fullTurn →
        K₀ (H₀ (e_of y, F y))
          {g : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g))| ∧
            ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g)) atTop (𝓝 L)} = 0 :=
      ae_of_ae_map (he_m.prodMk hF_m).aemeasurable (hS_ac.ae_le hK₀_zero)
    filter_upwards [hQ_gen, hΦ_eval, hK₀_Q] with y ⟨hg, hnorm, hX0⟩ hΦy hK0y
    change (∫⁻ g, Φ_bad (H₀ (e_of y, F y), g) ∂K₀ (H₀ (e_of y, F y))) = 0
    have heq_fn : (fun g => Φ_bad (H₀ (e_of y, F y), g)) =
        ({g' : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g'))| ∧
          ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g')) atTop (𝓝 L)}).indicator
          (fun _ => (1 : ℝ≥0∞)) := funext fun g => hΦy hg g
    rw [heq_fn, lintegral_eq_zero_iff' (by
      rw [← heq_fn]; exact (hΦ_bad_m.comp (measurable_const.prodMk measurable_id)).aemeasurable)]
    -- Since `K₀ (H₀ (e_of y, F y))` assigns measure `0` to the indicator set, the indicator is `0` a.e..
    have h0 := hK0y hg hnorm hX0
    filter_upwards [compl_mem_ae_iff.2 h0] with g hg'
    exact indicator_of_notMem hg' _
  -- By `Given J_full H₀ Prod.snd K₀` (`hGK₀`), `∫⁻ x in H₀ ⁻¹' A_zero, Φ_bad (H₀ x, x.2) ∂J_full = 0`.
  have hJ_int0 : (∫⁻ x in H₀ ⁻¹' A_zero, Φ_bad (H₀ x, x.2) ∂J_full) = 0 := by
    have hJ_sf : SigmaFinite (J_full.map H₀) := by
      have hpos_r : ENNReal.ofReal p.r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr
      have hAc0 : (Q_ent.prod (Measure.count : Measure ℤ)).map I_abs ≪ J_full := fun A hA =>
        (mul_eq_zero.1 hA).resolve_left hpos_r
      have hτ0_0 := (recordStop_mono_ac (hAc0.map measurable_fst) hτ0).1
      have hFin₀ := sigmaFinite_markedObservation p hF_m hτ0_0
      have hObs : AEMeasurable H₀ ((Q_ent.prod (Measure.count : Measure ℤ)).map I_abs) :=
        hGK₀.1.mono_ac hAc0
      rw [show J_full = ENNReal.ofReal p.r • (Q_ent.prod (Measure.count : Measure ℤ)).map I_abs from rfl,
        Measure.map_smul _ hObs]
      let ν := ((Q_ent.prod (Measure.count : Measure ℤ)).map I_abs).map H₀
      haveI := hFin₀
      let s := ν.toFiniteSpanningSetsIn
      exact ⟨⟨⟨s.set, fun _ => Set.mem_univ _,
        fun n => by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (s.finite n),
        s.spanning⟩⟩⟩
    have hcomp_eq : ∀ (C : Set (MarkedHistory × PlaneField)), MeasurableSet C →
        J_full {x | (H₀ x, x.2) ∈ C} = ∫⁻ h, K₀ h (Prod.mk h ⁻¹' C) ∂(J_full.map H₀) := fun C hC => by
      let μ := J_full.map H₀
      letI : SigmaFinite μ := hJ_sf
      let s := μ.toFiniteSpanningSetsIn
      have hd_span : ∀ n : ℕ, J_full {x | (H₀ x, x.2) ∈ (disjointed s.set n ×ˢ univ) ∩ C} =
          ∫⁻ h in disjointed s.set n, K₀ h (Prod.mk h ⁻¹' C) ∂μ := fun n => by
        let t := disjointed s.set n
        have ht_m : MeasurableSet t := MeasurableSet.disjointed (fun k => show MeasurableSet (s.set k) from s.set_mem k) n
        have ht_f : μ t < ∞ := (measure_mono (disjointed_subset s.set n)).trans_lt (s.finite n)
        let ν₁ : Measure (MarkedHistory × PlaneField) := (J_full.restrict (H₀ ⁻¹' t)).map (fun x => (H₀ x, x.2))
        let ν₂ : Measure (MarkedHistory × PlaneField) := (μ.restrict t) ⊗ₘ K₀
        haveI : IsFiniteMeasure (μ.restrict t) := ⟨by rw [Measure.restrict_apply_univ]; exact ht_f⟩
        haveI : IsFiniteMeasure ν₁ := ⟨by
          rw [Measure.map_apply_of_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable).restrict MeasurableSet.univ,
            preimage_univ, Measure.restrict_apply_univ, ← Measure.map_apply_of_aemeasurable hGK₀.1 ht_m]
          exact ht_f⟩
        have hν_eq : ν₁ = ν₂ := Measure.ext_prod fun {A B} hA hB => by
          rw [Measure.map_apply_of_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable).restrict (hA.prod hB),
            Measure.restrict_apply₀ (((hGK₀.1.prodMk measurable_snd.aemeasurable).nullMeasurableSet_preimage (hA.prod hB)).mono_ac Measure.restrict_le_self.absolutelyContinuous),
            Measure.compProd_apply_prod hA hB, Measure.restrict_restrict hA]
          have hpre : (fun x : PlaneRay × PlaneField => (H₀ x, x.2)) ⁻¹' (A ×ˢ B) ∩ H₀ ⁻¹' t =
              {x | H₀ x ∈ A ∩ t ∧ x.2 ∈ B} := by ext x; simp [and_assoc, and_comm]
          rw [hpre, hGK₀.2.2.2.2 (A ∩ t) B (hA.inter ht_m) hB]
          symm; dsimp only [μ]
          rw [← lintegral_indicator (hA.inter ht_m) (fun h => K₀ h B),
            lintegral_map' ((Kernel.measurable_coe K₀ hB).indicator (hA.inter ht_m)).aemeasurable hGK₀.1,
            ← lintegral_indicator₀ (hGK₀.1.nullMeasurableSet_preimage (hA.inter ht_m))]
          refine lintegral_congr fun ω => ?_
          by_cases hω : H₀ ω ∈ A ∩ t
          · rw [indicator_of_mem hω, indicator_of_mem (show ω ∈ H₀ ⁻¹' (A ∩ t) from hω)]
          · rw [indicator_of_notMem hω, indicator_of_notMem (show ω ∉ H₀ ⁻¹' (A ∩ t) from hω)]
        have h1 := congrArg (fun m : Measure _ => m C) hν_eq
        rw [Measure.map_apply_of_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable).restrict hC,
          Measure.restrict_apply₀ (((hGK₀.1.prodMk measurable_snd.aemeasurable).nullMeasurableSet_preimage hC).mono_ac Measure.restrict_le_self.absolutelyContinuous),
          Measure.compProd_apply hC] at h1
        convert h1 using 2; ext x; dsimp only [H₀, t]; simp [and_comm]
      have hdisj_l : Pairwise (Function.onFun Disjoint fun n : ℕ => {x : PlaneRay × PlaneField | (H₀ x, x.2) ∈ (disjointed s.set n ×ˢ univ) ∩ C}) :=
        fun m n hmn => Set.disjoint_left.2 fun x (hx1 : (H₀ x, x.2) ∈ (disjointed s.set m ×ˢ univ) ∩ C)
          (hx2 : (H₀ x, x.2) ∈ (disjointed s.set n ×ˢ univ) ∩ C) =>
          Set.disjoint_left.1 (disjoint_disjointed s.set hmn) hx1.1.1 hx2.1.1
      have hun_l : (⋃ n : ℕ, {x : PlaneRay × PlaneField | (H₀ x, x.2) ∈ (disjointed s.set n ×ˢ univ) ∩ C}) =
          {x | (H₀ x, x.2) ∈ C} := by
        ext x; simp only [mem_iUnion, mem_setOf_eq, mem_inter_iff, mem_prod, mem_univ, and_true]
        refine ⟨fun ⟨_, _, h⟩ => h, fun h => ?_⟩
        have hm : H₀ x ∈ ⋃ n, disjointed s.set n := by rw [iUnion_disjointed, s.spanning]; trivial
        obtain ⟨n, hn⟩ := mem_iUnion.1 hm; exact ⟨n, hn, h⟩
      have hnm_l : ∀ n : ℕ, NullMeasurableSet {x : PlaneRay × PlaneField | (H₀ x, x.2) ∈ (disjointed s.set n ×ˢ univ) ∩ C} J_full :=
        fun n => (hGK₀.1.prodMk measurable_snd.aemeasurable).nullMeasurableSet_preimage
          (((MeasurableSet.disjointed (fun k => show MeasurableSet (s.set k) from s.set_mem k) n).prod MeasurableSet.univ).inter hC)
      rw [← hun_l, measure_iUnion₀ (fun m n hmn => (hdisj_l hmn).aedisjoint) hnm_l]
      simp_rw [hd_span]
      rw [← lintegral_iUnion (fun n => MeasurableSet.disjointed (fun k => show MeasurableSet (s.set k) from s.set_mem k) n) (disjoint_disjointed s.set),
        iUnion_disjointed, s.spanning, Measure.restrict_univ]
    have hdis_all : ∀ (ψ : MarkedHistory × PlaneField → ℝ≥0∞), Measurable ψ →
        (∫⁻ x, ψ (H₀ x, x.2) ∂J_full) = ∫⁻ h, (∫⁻ g, ψ (h, g) ∂K₀ h) ∂(J_full.map H₀) := fun ψ hψ => by
      refine Measurable.ennreal_induction (motive := fun ψ =>
          (∫⁻ x, ψ (H₀ x, x.2) ∂J_full) = ∫⁻ h, (∫⁻ g, ψ (h, g) ∂K₀ h) ∂(J_full.map H₀)) ?_ ?_ ?_ hψ
      · intro c C hC
        have h1 : (fun x : PlaneRay × PlaneField => C.indicator (fun _ => c) (H₀ x, x.2)) =
            {x | (H₀ x, x.2) ∈ C}.indicator (fun _ => c) := by funext x; by_cases hx : (H₀ x, x.2) ∈ C <;> simp [hx]
        have h2 : ∀ h : MarkedHistory, (∫⁻ g, C.indicator (fun _ => c) (h, g) ∂K₀ h) = c * K₀ h (Prod.mk h ⁻¹' C) := fun h => by
          have : (fun g => C.indicator (fun _ => c) (h, g)) = (Prod.mk h ⁻¹' C).indicator (fun _ => c) := by
            funext g; by_cases hg : (h, g) ∈ C <;> simp [hg]
          rw [this, lintegral_indicator_const (measurable_prodMk_left hC)]
        rw [h1, show (∫⁻ x, {x | (H₀ x, x.2) ∈ C}.indicator (fun _ => c) x ∂J_full) = c * J_full {x | (H₀ x, x.2) ∈ C} from
          lintegral_indicator_const₀ ((hGK₀.1.prodMk measurable_snd.aemeasurable).nullMeasurableSet_preimage hC) c]
        simp_rw [h2]
        rw [lintegral_const_mul c (Kernel.measurable_kernel_prodMk_left hC), hcomp_eq C hC]
      · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
        rw [show (∫⁻ x, (f₁ + f₂) (H₀ x, x.2) ∂J_full) = ∫⁻ x, f₁ (H₀ x, x.2) + f₂ (H₀ x, x.2) ∂J_full from rfl,
          lintegral_add_left' (f := fun x => f₁ (H₀ x, x.2)) (hf₁.comp_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable)), ih₁, ih₂,
          ← lintegral_add_left (Measurable.lintegral_kernel_prod_right' hf₁)]
        refine lintegral_congr fun h => (lintegral_add_left (hf₁.comp measurable_prodMk_left) _).symm
      · intro fn hfn hmono ih
        rw [show (∫⁻ x, (fun q => ⨆ n, fn n q) (H₀ x, x.2) ∂J_full) = ∫⁻ x, ⨆ n, fn n (H₀ x, x.2) ∂J_full from rfl,
          lintegral_iSup' (f := fun n x => fn n (H₀ x, x.2))
            (fun n => (hfn n).comp_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable))
            (ae_of_all _ fun _ _ _ hmn => hmono hmn _)]
        have hih : (⨆ n, ∫⁻ x, fn n (H₀ x, x.2) ∂J_full) = ⨆ n, ∫⁻ h, (∫⁻ g, fn n (h, g) ∂K₀ h) ∂(J_full.map H₀) :=
          iSup_congr ih
        rw [hih, ← lintegral_iSup (fun n => Measurable.lintegral_kernel_prod_right' (hfn n))
          (fun _ _ hmn h => lintegral_mono fun g => hmono hmn (h, g))]
        refine lintegral_congr fun h => (lintegral_iSup (fun n => (hfn n).comp measurable_prodMk_left)
          (fun _ _ hmn g => hmono hmn (h, g))).symm
    rw [← lintegral_indicator₀ (hGK₀.1.nullMeasurableSet_preimage hA_zero_m)]
    have heq_f : (H₀ ⁻¹' A_zero).indicator (fun x : PlaneRay × PlaneField => Φ_bad (H₀ x, x.2)) =
        fun x => ((A_zero ×ˢ (univ : Set PlaneField)).indicator Φ_bad) (H₀ x, x.2) := by
      funext x; by_cases hx : H₀ x ∈ A_zero
      · exact (indicator_of_mem (show x ∈ H₀ ⁻¹' A_zero from hx) _).trans
          (indicator_of_mem (show (H₀ x, x.2) ∈ A_zero ×ˢ univ from ⟨hx, trivial⟩) _).symm
      · exact (indicator_of_notMem (show x ∉ H₀ ⁻¹' A_zero from hx) _).trans
          (indicator_of_notMem (show (H₀ x, x.2) ∉ A_zero ×ˢ univ from fun hm => hx hm.1) _).symm
    rw [heq_f, hdis_all _ (hΦ_bad_m.indicator (hA_zero_m.prod MeasurableSet.univ))]
    have hzero_integrand : ∀ h : MarkedHistory,
        (∫⁻ g, (A_zero ×ˢ (univ : Set PlaneField)).indicator Φ_bad (h, g) ∂K₀ h) = 0 := fun h => by
      by_cases hh' : h ∈ A_zero
      · simp only [indicator_of_mem (mk_mem_prod hh' (mem_univ _))]; exact hh'
      · simp only [indicator_of_notMem (fun (hmem : (h, _) ∈ A_zero ×ˢ (univ : Set PlaneField)) => hh' hmem.1), lintegral_zero]
    simp_rw [hzero_integrand, lintegral_zero]
  have hJ_ae0 : ∀ᵐ x ∂J_full, H₀ x ∈ A_zero → Φ_bad (H₀ x, x.2) = 0 := by
    have h0 := (lintegral_eq_zero_iff' (hΦ_bad_m.comp_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable)).restrict).1 hJ_int0
    exact (ae_restrict_iff'₀ (hGK₀.1.nullMeasurableSet_preimage hA_zero_m)).1 h0
  have hQ_Φ0 : ∀ᵐ y ∂Q_ent, H₀ (e_of y, F y) ∈ A_zero → Φ_bad (H₀ (e_of y, F y), F y) = 0 :=
    ae_of_ae_map (he_m.prodMk hF_m).aemeasurable (hS_ac.ae_le hJ_ae0)
  -- Combine with `hex_j` (`∃ j : ℤ, ((e_of y).addIndex j).aligned p (F y)`).
  filter_upwards [hex_j, hQ_gen, hΦ_eval, hQ_in_A, hQ_Φ0] with y ⟨j, hj⟩ ⟨hg, _, _⟩ hΦy hAy hΦ0
  have hlim_j : Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, F y)) atTop (𝓝 ((j : ℝ) * p.r)) :=
    N29_2.selectedBankRead_limit_of_aligned hp (⟨e_of y, hg⟩, F y) j hj
  have hj0 : j = 0 := by
    by_contra hjne
    have hge : p.r / 2 ≤ |(j : ℝ) * p.r| := by
      have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hjne
      rw [abs_mul, abs_of_pos hr]
      nlinarith
    have h1 : Φ_bad (H₀ (e_of y, F y), F y) = 1 := by
      rw [hΦy hg (F y)]
      exact indicator_of_mem (show F y ∈ {g' : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g'))| ∧
        ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g')) atTop (𝓝 L)} from
        ⟨by rwa [hlim_j.limUnder_eq], (j : ℝ) * p.r, hlim_j⟩) _
    rw [hΦ0 hAy] at h1
    exact zero_ne_one h1
  subst hj0
  have hzero_add : (e_of y).addIndex 0 = e_of y := by cases e_of y; simp [PlaneRay.addIndex]
  rwa [hzero_add] at hj

end IGBlueprint.Lib.N25_1
