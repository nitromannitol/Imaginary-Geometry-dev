import IGBlueprint.Lib.N21_1SurvivorPath
import IGBlueprint.Lib.N21_1SurvivorIdent
import IGBlueprint.Lib.N21_1SurvivorMeas
import IGBlueprint.Lib.N21_1PartsLive
import IGBlueprint.Lib.N1_1SIto

/-!
# Node 21.1: Itô's formula for the explicit survivor mean

`main` proves `SurvivorMean q b C`: for one test and one time, on the event that the time is before
the lifetime and the test survives, the block-average sums of the tested Poisson factor against the
innovation converge in probability to the initial mean minus the explicit survivor mean.

The limit in probability exists (`exists_radial_predSum_limit`). `ae_limit_eq` identifies it. Along
almost every path in the event and a subsequence of the grids (chosen from the path) the
quadratic variation of the noise is the clock and the block-average sums differ little from the
left-point sums, so the deterministic formula `path_ito` applies.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Survivor

open InteractingSLE.Sec2.Assembly (enc PCode)
open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_1Parts

/-! ### The grids cut at `T` -/

/-- The uniform grid cut at `T`. -/
def cutGrid (T : ℝ≥0) (n i : ℕ) : ℝ := min (grid n i) T

theorem toNNReal_cutGrid (T : ℝ≥0) (n i : ℕ) : (cutGrid T n i).toNNReal = min (gridT n i) T := by
  apply NNReal.eq
  rw [cutGrid, Real.coe_toNNReal _ (le_min (grid_nonneg n i) T.coe_nonneg), NNReal.coe_min]
  rfl

theorem tendsto_mesh : Tendsto mesh atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun _ => one_div _

theorem parts_cutGrid (T : ℝ≥0) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Parts (T:ℝ) (fun k => cutGrid T (f k)) (fun k => (f k+1)^2) where
  mono k i j hij := min_le_min_right _ (grid_mono _ hij)
  zero k := by rw [cutGrid, grid_zero]; exact min_eq_left T.2
  le k i := min_le_right _ _
  last := by
    obtain ⟨m, hm⟩ := exists_nat_ge (T:ℝ)
    filter_upwards [hf.eventually_ge_atTop m] with k hk
    rw [cutGrid, grid_sq]
    have : (m:ℝ) ≤ f k := by exact_mod_cast hk
    exact min_eq_right (by linarith)
  mesh δ hδ := by
    filter_upwards [(tendsto_mesh.comp hf).eventually (ge_mem_nhds hδ)] with k hk i
    refine le_trans ?_ hk
    rw [cutGrid, cutGrid, grid_succ, sub_le_iff_le_add', Function.comp_apply, ← min_add_add_right]
    exact min_le_min le_rfl (le_add_of_nonneg_right (mesh_pos _).le)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b C : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-! ### The truncated coefficients are adapted -/

theorem stronglyMeasurable_diskIntegrand_grid (hc : ∀ ω, Continuous (X ω).W)
    (had : Adapted F (fun t ω => (X ω).past t))
    (hG : MeasurableSet[filt F P 0] {ω | radialValidityEvent a.data.length (X ω)})
    (φ : DiskTest) (n i : ℕ) :
    StronglyMeasurable[filt F P (gridT n i)]
      (fun ω => diskIntegrand a.data.length X φ ω (grid n i)) := by
  let t := gridT n i
  have hY : Measurable[filt F P t] (fun ω => (X ω).past t) :=
    (had t).mono (InteractingSLE.Ito.le_usualAugmentation F P t) le_rfl
  have hg : MeasurableSet[filt F P t] {ω | radialValidityEvent a.data.length (X ω)} :=
    (filt F P).mono bot_le _ hG
  let mT : MeasurableSpace Ω := filt F P t
  have ht : (grid n i).toNNReal = t := by
    apply NNReal.eq; rw [Real.coe_toNNReal _ (grid_nonneg n i)]; rfl
  have he : (fun ω => diskIntegrand a.data.length X φ ω (grid n i)) = fun ω =>
      if radialValidityEvent a.data.length (X ω) ∧ (t:ℝ≥0∞) < ((X ω).past t).2.2 then
        diskTestPoissonRead φ (enc ((X ω).past t).1, t) else 0 := by
    funext ω
    have hcoe : ENNReal.ofReal (grid n i) = (t:ℝ≥0∞) := congrArg _ ht
    have hiff := radial_past_life_lt (r := X ω) (le_refl t)
    unfold diskIntegrand
    simp only [hcoe, ht, hiff, diskTestPoissonRead_past (hc ω) le_rfl φ,
      diskTestPoissonRead_eq (hc ω)]
  rw [he]
  refine Measurable.stronglyMeasurable (Measurable.ite (hg.inter
    (measurableSet_lt measurable_const hY.snd.snd)) ?_ measurable_const)
  exact (measurable_diskTestPoissonRead φ).comp
    ((IGBlueprint.Lib.OneStrong.measurable_enc.comp hY.fst).prodMk measurable_const)

theorem stronglyMeasurable_diffC (hc : ∀ ω, Continuous (X ω).W)
    (had : Adapted F (fun t ω => (X ω).past t))
    (hG : MeasurableSet[filt F P 0] {ω | radialValidityEvent a.data.length (X ω)})
    (φ : DiskTest) (ε : ℝ) (n i : ℕ) :
    StronglyMeasurable[filt F P (gridT n i)]
      (fun ω => diffC ε n (diskIntegrand a.data.length X φ ω) i) := by
  unfold diffC
  by_cases hi : i = 0
  · simp only [hi, ite_true]; exact stronglyMeasurable_const
  · simp only [hi, ite_false]
    exact (continuous_clip ε).comp_stronglyMeasurable
      ((stronglyMeasurable_diskIntegrand_avgB hc had hG φ n i).sub
        (stronglyMeasurable_diskIntegrand_grid hc had hG φ n i))

/-! ### Identification of the stochastic integral -/

theorem ae_limit_eq (hq : 0 < q) (ha : a.ordered) (hs : RadialSDE q (b/Real.sqrt q) a P F X B)
    (hLaw : P.map X = radial q (b/Real.sqrt q) a)
    (hc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
    (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t)) (hB0 : ∀ ω, B 0 ω = 0)
    (T : ℝ≥0) (φ : DiskTest) {I : Ω → ℝ}
    (hI : TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T:ℝ≥0∞) (X ω).life))
      (diskIntegrand a.data.length X φ)) atTop I) :
    ∀ᵐ ω ∂P, (T:ℝ≥0∞) < (X ω).life ∧ tsupport φ ⊆ (X ω).dom T →
      I ω = against (a.harmonic q C) φ - against ((X ω).survivorMean a q b C T) φ := by
  have : IsProbabilityMeasure P := hs.1
  have hg := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  set N := a.data.length with hN
  have hGm : MeasurableSet {ω | radialValidityEvent N (X ω)} :=
    measurableSet_setOfPred.2 ((measurable_radialValidityEvent N).comp hs.2.1)
  have hG0 : MeasurableSet[filt F P 0] {ω | radialValidityEvent N (X ω)} := by
    have hh := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGm.compl
      (ae_iff.1 hg) 0
    simpa using hh.compl
  -- the Brownian motion stopped at `T`
  have hBF := InteractingSLE.Ito.isFilteredBrownianReal_usualAugmentation hs.2.2.1
  have hX := isSqMart_stoppedNoise hBF
    (fun t N hN h0 => InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hN h0 t)
    (G := univ) MeasurableSet.univ (by simp) (fun ω _ => hBc ω)
    (τ := fun _ => (T:ℝ≥0∞)) (isStoppingTime_const _ T)
  have he : InteractingSLE.WholeField.noiseOn B univ = B := by
    funext t ω; simp [InteractingSLE.WholeField.noiseOn]
  rw [he] at hX
  let β (ω : Ω) (u : ℝ) : ℝ := B u.toNNReal ω
  let σ (l : ℕ) : ℝ := min (T:ℝ) (divPt T l.unpair.1 l.unpair.2)
  have hσ0 (l : ℕ) : 0 ≤ σ l := le_min T.2 (by unfold divPt; positivity)
  let G : Set Ω := {ω | ((T:ℝ≥0∞) < (X ω).life ∧ tsupport φ ⊆ (X ω).dom T) ∧
    radialValidityEvent N (X ω) ∧ (X ω).solves q (b/Real.sqrt q) a (B · ω)}
  have hβc (ω : Ω) : ContinuousOn (β ω) (Icc 0 (T:ℝ)) :=
    ((hBc ω).comp continuous_real_toNNReal).continuousOn
  have hread {ω : Ω} (hω : ω ∈ G) {u : ℝ} (hu : u ≤ T) :
      diskIntegrand N X φ ω u = against ((X ω).poisson u.toNNReal) φ := by
    refine diskIntegrand_eq (hc ω).1 hω.2.1 (lt_of_le_of_lt ?_ hω.1.1) φ
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hu
  have hgc {ω : Ω} (hω : ω ∈ G) : ContinuousOn (diskIntegrand N X φ ω) (Icc 0 (T:ℝ)) :=
    (poisson_tested_continuousOn hq (((hc ω).1.comp continuous_real_toNNReal).continuousOn) φ
      hω.1.2).congr fun u hu => hread hω hu.2
  have key := ident (P := P) (G := G) (I := I)
    (R := fun ω => against (a.harmonic q C) φ - against ((X ω).survivorMean a q b C T) φ)
    (L := predSum (stoppedProcess B (fun ω => min (T:ℝ≥0∞) (X ω).life)) (diskIntegrand N X φ))
    (S := fun n ω => ∑ i ∈ Finset.range ((n+1)^2),
      against ((X ω).poisson (cutGrid T n i).toNNReal) φ *
        (B (cutGrid T n (i+1)).toNNReal ω - B (cutGrid T n i).toNNReal ω))
    (Q := fun l n ω => qv (β ω) (cutGrid T n) ((n+1)^2) (σ l)) (σ := σ) hI ?_ ?_ ?_
  · filter_upwards [key, hg, hs.2.2.2.2] with ω h h1 h2 h3
    exact h ⟨h3, h1, h2⟩
  · -- quadratic variation
    intro l
    have h := tendstoInMeasure_qv_grid (P := P) hBF.1.toIsPreBrownianReal hBm (σ l).toNNReal
    rw [Real.coe_toNNReal _ (hσ0 l)] at h
    refine h.congr_left fun n => ae_of_all _ fun ω => Finset.sum_congr rfl fun i _ => ?_
    have e (j : ℕ) : min (gridT n j) (σ l).toNNReal = (min (cutGrid T n j) (σ l)).toNNReal := by
      apply NNReal.eq
      unfold cutGrid
      rw [NNReal.coe_min, Real.coe_toNNReal _ (hσ0 l), Real.coe_toNNReal _
        (le_min (le_min (grid_nonneg n j) T.coe_nonneg) (hσ0 l)), min_assoc,
        min_eq_right (min_le_left (T:ℝ) _)]
      rfl
    rw [e, e]
  · -- block averages
    intro δ hδ η hη
    obtain ⟨ε, hε, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (ε^2 * T / δ^2) ≤ η := by
      have h : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε^2 * T / δ^2)) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε^2 * T / δ^2)) (𝓝 0)
            (𝓝 (ENNReal.ofReal ((0:ℝ)^2 * T / δ^2))) :=
          (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
          ENNReal.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨ε, h1, h2⟩ := ((h.eventually (ge_mem_nhds hη)).and self_mem_nhdsWithin).exists
      exact ⟨ε, h2, h1⟩
    refine ⟨fun n => elemSum (stoppedProcess B fun _ => (T:ℝ≥0∞)) n
      (fun i ω => diffC ε n (diskIntegrand N X φ ω) i), fun n => ?_, fun ω hω => ?_⟩
    · exact (measure_elemSum_ge_le hX (fun i => stronglyMeasurable_diffC (fun ω => (hc ω).1)
        hs.2.2.2.1 hG0 φ ε n i) (fun i ω => abs_diffC_le hε.le n _ i) hδ).trans hεη
    · filter_upwards [eventually_avg_sum T.2 hε hδ (hgc hω) (hβc ω)] with n hn
      have e1 (j : ℕ) : stoppedProcess B (fun _ => (T:ℝ≥0∞)) (gridT n j) ω =
          β ω (min (grid n j) T) :=
        (N1_1.stoppedProcess_coe B (fun _ => T) (gridT n j) ω).trans
          (congrArg (B · ω) (toNNReal_cutGrid T n j).symm)
      have e2 (j : ℕ) : stoppedProcess B (fun ω => min (T:ℝ≥0∞) (X ω).life) (gridT n j) ω =
          β ω (min (grid n j) T) := by
        rw [← e1 j]
        exact congrArg (fun x : ℝ≥0∞ => B ((min ((gridT n j:ℝ≥0):ℝ≥0∞) x : WithTop ℝ≥0).untopA) ω)
          (min_eq_left hω.1.1.le)
      have e3 (i : ℕ) : against ((X ω).poisson (cutGrid T n i).toNNReal) φ =
          diskIntegrand N X φ ω (min (grid n i) T) := (hread hω (min_le_right _ _)).symm
      simp only [predSum, elemSum, coef, e1, e2, e3]
      exact hn
  · -- the path
    intro ω hω f hf hQ
    refine path_ito (B := (B · ω)) hq (hB0 ω) hω.2.2 hω.1.1.le φ hω.1.2 (hβc ω)
      (parts_cutGrid T hf) fun M j hj => ?_
    have h := hQ (Nat.pair M j)
    have e : σ (Nat.pair M j) = divPt T M j := by
      simp only [σ, Nat.unpair_pair]
      exact min_eq_right (divPt_mem T.2 hj).2
    rw [e] at h
    exact h

/-- **Itô's formula for the explicit survivor mean.** -/
theorem main (q b C : ℝ) (hq : 0 < q) : IGBlueprint.Lib.N21_1Parts.SurvivorMean q b C := by
  intro a ha hk φ t
  obtain ⟨P, hP, F, X, hs, hc, hLaw⟩ :=
    exists_radialCode_experiment (μ := b/Real.sqrt q) hq ha hk
  have hLife := IGBlueprint.Lib.OneUnique.measurable_life
  have hg := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  set τ : Radial → ℝ≥0∞ := fun r => min (t:ℝ≥0∞) r.life with hτdef
  have hτm : Measurable τ := measurable_const.min hLife
  have hLs : IsStoppingTime (filt F P) (fun ω => (X ω).life) :=
    fun s => InteractingSLE.Ito.le_usualAugmentation F P s _ (isStoppingTime_radial_life hs.2.2.2.1 s)
  have hτs : IsStoppingTime (filt F P) (τ ∘ X) := (isStoppingTime_const _ t).min hLs
  obtain ⟨I, -, -, hI⟩ := exists_radial_predSum_limit hq ha hs hLaw hc continuous_codeNoise hτs φ
  obtain ⟨j, hj, hjX⟩ := exists_diskPredRead_limit hq hc hs.2.2.2.2 hg hτm
    (ae_of_all _ fun _ => min_le_right _ _) hI
  have hR : TendstoInMeasure (P.map X) (radSum q b a τ φ) atTop j := by
    refine tendstoInMeasure_map_radial hs.2.1 hc hj hτm φ ?_
    refine hI.congr (fun n => ?_) hjX.symm
    filter_upwards [hs.2.2.2.2, hg] with ω hsol hgood
    have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hgood hq hsol
      (τ ∘ X) (min_le_right _ _) φ n
    have he : InteractingSLE.WholeField.noiseOn codeNoise univ = codeNoise := by
      funext t ω; simp [InteractingSLE.WholeField.noiseOn]
    rw [he] at h
    exact h.symm
  have hid : ∀ᵐ r ∂P.map X, (t:ℝ≥0∞) < r.life ∧ tsupport φ ⊆ r.dom t →
      j r = against (a.harmonic q C) φ - against (r.survivorMean a q b C t) φ := by
    refine ae_radial_map hs.2.1 hc ?_
    filter_upwards [ae_limit_eq (C := C) hq ha hs hLaw hc continuous_codeNoise measurable_codeNoise
      codeNoise_zero t φ hI, hjX] with ω h1 h2 h3
    exact h2.trans (h1 h3)
  have hG : NullMeasurableSet {r : Radial | (t:ℝ≥0∞) < r.life ∧ tsupport φ ⊆ r.dom t} (P.map X) :=
    nullMeasurableSet_survive (ae_map_iff (p := fun r => r ∈ RadTransfer.Cont)
      hs.2.1.aemeasurable RadTransfer.measurableSet_cont |>.2 (ae_of_all _ hc)) t φ.hasCompactSupport
  rw [← hLaw]
  have hR' : TendstoInMeasure ((P.map X).restrict
      {r : Radial | (t:ℝ≥0∞) < r.life ∧ tsupport φ ⊆ r.dom t}) (radSum q b a τ φ) atTop j :=
    fun ε hε => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hR ε hε)
      (fun _ => bot_le) fun _ => Measure.restrict_apply_le _ _
  refine hR'.congr (fun n => ?_) ((ae_restrict_iff'₀ hG).2 hid)
  refine (ae_restrict_iff'₀ hG).2 (ae_of_all _ fun r hr => ?_)
  have e : τ r = (t:ℝ≥0∞) := min_eq_left hr.1.le
  unfold radSum predictableSum
  simp only [e]

end IGBlueprint.Lib.N21_1Survivor
