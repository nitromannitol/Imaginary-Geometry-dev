import IGBlueprint.Lib.N21_1DiskPoissonRead
import IGBlueprint.Lib.N21_1DiskCovPositive
import IGBlueprint.Lib.N21_1DiskBracketAt
import IGBlueprint.Lib.N2_2Integrand

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (enc PCode)
open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open IGBlueprint.Lib.N2_2Integrand (filt lintegral_Ioi_le_of_lt)

variable {Ω : Type}

/-- Restrict to the full-measure certified radial paths and cut the
integrand at the actual lifetime. -/
def diskIntegrand (N : ℕ) (X : Ω → Radial) (φ : DiskTest) (ω : Ω) (u : ℝ) : ℝ :=
  if radialValidityEvent N (X ω) ∧ ENNReal.ofReal u<(X ω).life then
    diskTestPoissonRead φ (enc (X ω).W,u.toNNReal) else 0

theorem measurable_diskIntegrand_section (N : ℕ) (X : Ω → Radial) (φ : DiskTest) (ω : Ω) :
    Measurable (diskIntegrand N X φ ω) := by
  unfold diskIntegrand
  exact Measurable.ite ((MeasurableSet.const _).inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
    ((measurable_diskTestPoissonRead φ).comp (measurable_const.prodMk continuous_real_toNNReal.measurable)) measurable_const

/-- On a certified path at a live time the coded integrand is the
frozen tested Poisson factor. -/
theorem diskIntegrand_eq {N : ℕ} {X : Ω → Radial} {ω : Ω} (hc : Continuous (X ω).W)
    (hg : radialValidityEvent N (X ω)) {u : ℝ} (hu : ENNReal.ofReal u<(X ω).life) (φ : DiskTest) :
    diskIntegrand N X φ ω u=against ((X ω).poisson u.toNNReal) φ := by
  rw [diskIntegrand,if_pos ⟨hg,hu⟩,diskTestPoissonRead_eq hc]

/-- At each sample the squared integrand is bounded by the original
disk covariance over the whole half-line, including arbitrary signed
words and arbitrary lifetimes. -/
theorem diskIntegrand_bound (N : ℕ) (X : Ω → Radial) (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (φ : DiskTest) (ω : Ω) :
    ∫⁻ u in Ioi 0,ENNReal.ofReal (diskIntegrand N X φ ω u^2)≤ENNReal.ofReal (greenCov D φ φ) := by
  by_cases hg : radialValidityEvent N (X ω)
  · refine lintegral_Ioi_le_of_lt (measurable_diskIntegrand_section N X φ ω)
      (L := (X ω).life) (fun u _ hu => if_neg (fun h => not_lt.2 hu h.2)) (fun t ht => ?_)
    have hG := radial_tested_green_of_certificate (hc ω) hg t ht φ φ
    have hv := radialValidityEvent_valid (hc ω) hg
    have hpos := disk_greenCov_self_nonneg (radial_residual_open hv ht).1 (sdiff_subset : (X ω).residual t⊆D) φ
    have he (u : ℝ) (hu : u∈Ioc 0 (t:ℝ)) : diskIntegrand N X φ ω u=against ((X ω).poisson u.toNNReal) φ := by
      have hLu : ENNReal.ofReal u≤(t:ℝ≥0∞) := by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hu.2
      exact diskIntegrand_eq (hc ω).1 hg (hLu.trans_lt ht) φ
    have hi : IntegrableOn (fun u : ℝ => (against ((X ω).poisson u.toNNReal) φ)^2) (Ioc 0 (t:ℝ)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)).1 hG.1).congr_fun
        (fun u _ => (sq _).symm) measurableSet_Ioc
    rw [setLIntegral_congr_fun measurableSet_Ioc (fun u hu => by rw [he u hu]),
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun u => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hval := hG.2
    rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hval
    simp_rw [pow_two]
    rw [hval]
    exact sub_le_self _ hpos
  · simp [diskIntegrand,hg]

section Adapted

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- Membership of the cut lifetime can be decided from every later
stopped record. -/
theorem radial_past_life_lt {r : Radial} {u t : ℝ≥0} (hut : u≤t) :
    (u:ℝ≥0∞)<(r.past t).2.2 ↔ (u:ℝ≥0∞)<r.life := by
  unfold Radial.past
  split_ifs with h
  · rfl
  · have ht : (t:ℝ≥0∞)<r.life := not_le.1 h
    exact iff_of_true ENNReal.coe_lt_top ((ENNReal.coe_le_coe.2 hut).trans_lt ht)

/-- Each block-average coefficient is measurable at the right end of
its block. This uses the actual stopped radial record and Borel flow
reads, so no future driver information enters the integrand. -/
theorem stronglyMeasurable_diskIntegrand_avgB (hc : ∀ ω,Continuous (X ω).W)
    (had : Adapted F (fun t ω => (X ω).past t))
    (hG : MeasurableSet[filt F P 0] {ω | radialValidityEvent a.data.length (X ω)})
    (φ : DiskTest) (n i : ℕ) :
    StronglyMeasurable[filt F P (gridT n i)] (fun ω => avgB n (diskIntegrand a.data.length X φ ω) i) := by
  let t := gridT n i
  have hP : Measurable[filt F P t] (fun ω => (X ω).past t) :=
    (had t).mono (InteractingSLE.Ito.le_usualAugmentation F P t) le_rfl
  have hg : MeasurableSet[filt F P t] {ω | radialValidityEvent a.data.length (X ω)} :=
    (filt F P).mono bot_le _ hG
  letI mT : MeasurableSpace Ω := filt F P t
  let Y (ω : Ω) := (X ω).past t
  have hY : Measurable Y := hP
  let K (p : Ω × ℝ) : ℝ := if radialValidityEvent a.data.length (X p.1) ∧ ENNReal.ofReal p.2<(Y p.1).2.2 then
      diskTestPoissonRead φ (enc (Y p.1).1,p.2.toNNReal) else 0
  have hKm : Measurable K := by
    unfold K
    exact Measurable.ite ((measurable_fst hg).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hY.snd.snd.comp measurable_fst)))
      ((measurable_diskTestPoissonRead φ).comp (((IGBlueprint.Lib.OneStrong.measurable_enc.comp hY.fst).comp measurable_fst).prodMk
        (continuous_real_toNNReal.measurable.comp measurable_snd))) measurable_const
  have hle : grid n (i-1)≤grid n i := grid_mono n (Nat.sub_le i 1)
  let I := Ioc (grid n (i-1)) (grid n i)
  have he (ω : Ω) (u : ℝ) (hu : u∈I) : diskIntegrand a.data.length X φ ω u=K (ω,u) := by
    have hu0 : 0≤u := (grid_nonneg n (i-1)).trans hu.1.le
    have hut : u.toNNReal≤t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hiff := radial_past_life_lt (r := X ω) hut
    have hcoe : ENNReal.ofReal u=(u.toNNReal:ℝ≥0∞) := rfl
    unfold diskIntegrand K Y
    simp only [Prod.fst,Prod.snd,hcoe,hiff,diskTestPoissonRead_past (hc ω) hut φ,diskTestPoissonRead_eq (hc ω)]
  have hInt : Measurable fun ω => ∫ u in I,K (ω,u) := by
    have he' : (fun ω => ∫ u in I,K (ω,u))=fun ω => ∫ u,(univ ×ˢ I).indicator K (ω,u) := by
      funext ω
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      exact ae_of_all _ fun u => by simp [Set.indicator_apply,I]
    rw [he']
    exact (hKm.indicator (MeasurableSet.univ.prod measurableSet_Ioc)).stronglyMeasurable.integral_prod_right'.measurable
  have hEq : (fun ω => avgB n (diskIntegrand a.data.length X φ ω) i)=fun ω => (∫ u in I,K (ω,u))/mesh n := by
    funext ω
    unfold avgB
    rw [intervalIntegral.integral_of_le hle]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc (he ω)
  rw [hEq]
  exact (hInt.div_const _).stronglyMeasurable

/-- The radial Poisson integrand satisfies the exact existing
predictable-sum interface in the augmented radial evolution filtration. -/
theorem isIntegrand_radial (hq : 0<q) (ha : a.ordered) (hSDE : RadialSDE q μ a P F X B)
    (hLaw : P.map X=radial q μ a) (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (φ : DiskTest) :
    IsIntegrand (filt F P) (diskIntegrand a.data.length X φ) (greenCov D φ φ) := by
  have hK := disk_greenCov_self_nonneg RadGen.isOpen_D subset_rfl φ
  have hm (ω : Ω) := measurable_diskIntegrand_section a.data.length X φ ω
  have hlb := diskIntegrand_bound a.data.length X hc φ
  have hGm : MeasurableSet {ω | radialValidityEvent a.data.length (X ω)} :=
    measurableSet_setOfPred.2 ((measurable_radialValidityEvent a.data.length).comp hSDE.2.1)
  have hGnull : P {ω | radialValidityEvent a.data.length (X ω)}ᶜ=0 := by
    have hAe := ae_of_ae_map hSDE.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
    exact ae_iff.1 hAe
  have hG : MeasurableSet[filt F P 0] {ω | radialValidityEvent a.data.length (X ω)} := by
    have hh := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGm.compl hGnull 0
    simpa using hh.compl
  refine ⟨fun ω => ?_,fun ω => ?_,fun n i => stronglyMeasurable_diskIntegrand_avgB (fun ω => (hc ω).1) hSDE.2.2.2.1 hG φ n i⟩
  · refine (memLp_two_iff_integrable_sq (hm ω).aestronglyMeasurable).2
      ⟨((hm ω).pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sq_nonneg _)]
    exact (hlb ω).trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => sq_nonneg _) ((hm ω).pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK (hlb ω)

end Adapted
end IGBlueprint.Lib.N21_1Pair
