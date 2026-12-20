import IGBlueprint.Lib.N4_1AmbientEvolutionPoint
import IGBlueprint.Lib.N4_1ProtectedPointAnnounce

/-! Protected point Poisson coefficients are jointly adapted and bounded
using only the driving evolution and its actual protection set. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt N2_2Green N2_2Integrand
open Classical
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {σ : Ω → ℝ≥0} {G : Set Ω}

def ambientProtectedCoeff (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (σ : Ω → ℝ≥0)
    (G : Set Ω) (z : ℂ) (ω : Ω) (u : ℝ) : ℝ :=
  if ω∈G ∧ ENNReal.ofReal u < (σ ω:ℝ≥0∞) then pkW W ζ G u (z,ω) else 0

theorem ambient_protected_coeff_rightCont
    (hGc : ∀ ω∈G, ContinuousOn (W · ω) {t | (t:ℝ≥0∞)<ζ ω})
    (z : ℂ) (ω : Ω) (s : ℝ) :
    ContinuousWithinAt (ambientProtectedCoeff W ζ σ G z ω) (Ici s) s := by
  by_cases hs : ω ∈ G ∧ ENNReal.ofReal s < (σ ω : ℝ≥0∞)
  · have hev : ∀ᶠ v in 𝓝[Ici s] s, ω ∈ G ∧ ENNReal.ofReal v < (σ ω : ℝ≥0∞) :=
      nhdsWithin_le_nhds ((ENNReal.continuous_ofReal.continuousAt.eventually_lt
        (continuousAt_const (y := (σ ω : ℝ≥0∞))) hs.2).mono fun v hv => ⟨hs.1,hv⟩)
    refine (rightCont_pkW hGc (z,ω) s).congr_of_eventuallyEq
      (hev.mono fun v hv => by simp [ambientProtectedCoeff,hv]) (by simp [ambientProtectedCoeff,hs])
  · have h0 (v : ℝ) (hv : s ≤ v) : ambientProtectedCoeff W ζ σ G z ω v = 0 := by
      unfold ambientProtectedCoeff
      rw [if_neg fun h => hs ⟨h.1,(ENNReal.ofReal_le_ofReal hv).trans_lt h.2⟩]
    exact continuousWithinAt_const.congr (fun v hv => h0 v hv) (h0 s le_rfl)

theorem ambient_protected_coeff_nonpos (z : ℂ) (ω : Ω) (u : ℝ) (hu : u≤0) :
    ambientProtectedCoeff W ζ σ G z ω u=ambientProtectedCoeff W ζ σ G z ω 0 := by
  simp only [ambientProtectedCoeff,pkW,ENNReal.ofReal_eq_zero.2 hu,ENNReal.ofReal_zero,
    max_eq_right hu,max_self]

theorem ambient_protected_coeff_slab (hW : AdaptedBefore F ζ W)
    (hGc : ∀ ω∈G, ContinuousOn (W · ω) {t | (t:ℝ≥0∞)<ζ ω})
    (hGm : MeasurableSet[F 0] G) (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (z : ℂ) (t : ℝ≥0) :
    @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => ambientProtectedCoeff W ζ σ G z p.2 (min p.1 (t:ℝ))) := by
  refine @measurable_uncurry_of_rightCont Ω (F t) (fun u ω => ambientProtectedCoeff W ζ σ G z ω (min u (t:ℝ)))
    (fun u => ?_) (fun ω u => ?_)
  · let s := min u (t:ℝ)
    have hs : s ≤ (t:ℝ) := min_le_right _ _
    have hpk : Measurable[F t] (fun ω => pkW W ζ G s (z,ω)) := (measurable_pkW_le hGc hW
      hGm hs).comp (by
        letI : MeasurableSpace Ω := F t
        exact measurable_const.prodMk measurable_id)
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs
    have hcut : MeasurableSet[F t] {ω | ENNReal.ofReal s < (σ ω : ℝ≥0∞)} := by
      have hm := (hσ.measurableSet_gt s.toNNReal)
      have hmeq : {ω | ENNReal.ofReal s < (σ ω : ℝ≥0∞)} =
          {ω | (s.toNNReal : WithTop ℝ≥0) < (σ ω : WithTop ℝ≥0)} := by
        ext ω
        simp only [mem_setOf_eq,WithTop.coe_lt_coe,ENNReal.ofReal,ENNReal.coe_lt_coe]
      rw [hmeq]
      exact (F).mono hst _ hm
    exact Measurable.ite (((F).mono (zero_le : (0:ℝ≥0) ≤ t) _ hGm).inter hcut)
      hpk measurable_const
  · have hrc := ambient_protected_coeff_rightCont (σ:=σ) hGc z ω
    rcases lt_or_ge u (t:ℝ) with hu | hu
    · have hev : ∀ᶠ v in 𝓝[Ici u] u, v < (t:ℝ) :=
        nhdsWithin_le_nhds (eventually_lt_nhds hu)
      exact (hrc u).congr_of_eventuallyEq
        (hev.mono fun v hv => by simp only [min_eq_left hv.le]) (by simp only [min_eq_left hu.le])
    · exact (continuousWithinAt_const (b := ambientProtectedCoeff W ζ σ G z ω (t:ℝ))).congr
        (fun v hv => by simp only [min_eq_right (hu.trans hv)]) (by simp only [min_eq_right hu])

variable {q : ℝ} {nL nR : ℕ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {δ R N : ℝ} {z : ℂ}

set_option maxHeartbeats 600000 in
theorem ambient_protected_coeff_data (hz : z∈H) (hδ : 0<δ)
    (hW : AdaptedBefore F ζ W) (hGm : MeasurableSet[F 0] G)
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (hgood : ∀ ω∈G, IsGoodTest q xL xR ρL ρR W VL VR B ζ (({z}:Set ℂ).indicator (fun _ => (1:ℝ))) σ δ R N ω) :
    let g := ambientProtectedCoeff W ζ σ G z
    IsIntegrand F g ((2/δ)^2*(N.toNNReal:ℝ)) ∧
    (∀ ω b, IntegrableOn (g ω) (Ioc 0 b)) ∧
    ∀ ω∈G, ∀ u, 0≤u → u<(σ ω:ℝ) → g ω u=(2/fwdMap (rpath (W · ω)) u z).im := by
  intro g
  let φ := ({z}:Set ℂ).indicator (fun _ => (1:ℝ))
  have hφ : tsupport φ⊆H := by rw [singleton_point_tsupport]; exact singleton_subset_iff.2 hz
  have hzφ : z∈tsupport φ := by rw [singleton_point_tsupport]; exact mem_singleton z
  have hGc : ∀ ω∈G, ContinuousOn (W · ω) {t | (t:ℝ≥0∞)<ζ ω} := fun ω hω => (hgood ω hω).1.2.2.2.1
  have hpk (ω : Ω) (hω : ω∈G) (u : ℝ) (hu : ENNReal.ofReal u<(σ ω:ℝ≥0∞)) :
      g ω u=kCoef (rpath (W · ω)) (max u 0) z := by
    have h := hgood ω hω
    have hlife := hu.trans h.2.2.1
    simp only [g,ambientProtectedCoeff,pkW,hω,hu,hlife,hz,and_self,ite_true]
    exact N2_2Act.pk_eq_kCoef hφ h hzφ (le_max_right u 0) (max_lt_of_ofReal_lt hu)
  have hb (ω : Ω) (u : ℝ) : |g ω u|≤2/δ := by
    by_cases h : ω∈G ∧ ENNReal.ofReal u<(σ ω:ℝ≥0∞)
    · rw [hpk ω h.1 u h.2]
      exact N2_2Act.abs_kCoef_le hφ (hgood ω h.1) hδ hzφ (le_max_right u 0) (max_lt_of_ofReal_lt h.2).le
    · simp [g,ambientProtectedCoeff,h,div_nonneg zero_le_two hδ.le]
  have hzcut (ω : Ω) (u : ℝ) (hu : (N.toNNReal:ℝ)<u) : g ω u=0 := by
    unfold g ambientProtectedCoeff
    rw [if_neg]
    rintro ⟨hω,hcut⟩
    have hσN : σ ω≤N.toNNReal := NNReal.le_toNNReal_of_coe_le (hgood ω hω).2.2.2.1
    exact (not_lt_of_ge ((NNReal.coe_le_coe.2 hσN).trans hu.le)) ((max_lt_of_ofReal_lt hcut).trans_le' (le_max_left u 0))
  have hm := ambient_protected_coeff_slab hW hGc hGm hσ z
  have hgi := isIntegrand_of_bounded_slab (T:=N.toNNReal) (div_nonneg zero_le_two hδ.le) hb hzcut hm
  refine ⟨hgi,fun ω b => ?_,fun ω hω u hu hlt => ?_⟩
  · letI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) b)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact ((hgi.memLp ω).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable one_le_two
  · rw [hpk ω hω u (ofReal_lt_coe hu hlt),max_eq_left hu]
    rfl

end IGBlueprint.Lib.N4_1
