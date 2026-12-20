import IGBlueprint.Lib.N29_4PlaneIdentity
import IGBlueprint.Lib.N29_4HolomorphicIdentity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- All actual stopped surviving charts satisfy the integrated complex
Loewner equation, on one conull set, in the original capacity measure. -/
theorem green_stopped_loewner {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ) {M : ChordMeans Ω}
    (hc : GreenBrackets P F X M) {S : Ω → Set ℝ≥0} {V : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ}
    {E : ℝ} (hE : 0 ≤ E)
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ Continuous (V x) ∧ |e x| ≤ E ∧
      ∀ t ∈ S x, (X x).formula q w b t (V x t) (e x) (M x t))
    (hVa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => V x t) =ᵐ[P] v)
    {R : ℝ} (hR : 0 < R) (T : ℝ≥0) :
    ∃ τ : Ω → WithTop ℝ≥0, (∀ x, τ x ≤ T) ∧
      (∀ᵐ x ∂P, τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T) ∧
      ∀ᵐ x ∂P, ∀ t : ℝ≥0, ∀ z ∈ (X x).exterior (cutAt τ t x),
        (X x).g (cutAt τ t x) z-z =
          (1/2 : ℂ)*(∫ u in Ioc 0 t, ((X x).g (cutAt τ u x) z-(V x (cutAt τ u x) : ℂ))⁻¹ ∂
            (continuousClock (fun v x => 4*((X x).cap (cutAt τ v x) : ℝ)) x).measure) := by
  obtain ⟨τ,hτT,hτe,hIm⟩ := green_stopped_plane_identity hX hA hq hw b hc hE hs hVa hR T
  refine ⟨τ,hτT,hτe,?_⟩
  let L := 64*(R+1)+8*wordRadius w (R+1)+2
  let U : Set ℂ := {z | L < z.im}
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense U
  haveI := hDc.to_subtype
  have hAll : ∀ᵐ x ∂P, ∀ z : D, ∀ t : ℝ≥0,
      2*((z : U).1.im-((X x).g (cutAt τ t x) (z : U).1).im) =
        ∫ u in Ioc 0 t, mixedCoefficient (X x) (V x) (cutAt τ u x) (z : U).1 ∂
          (continuousClock (fun v x => 4*((X x).cap (cutAt τ v x) : ℝ)) x).measure :=
    ae_all_iff.2 fun z => hIm (z : U).1 (z : U).2
  filter_upwards [hAll,hX,hs,hτe] with x hx ha hS hτx t z hz
  let t₀ := cutAt τ t x
  have ht₀ : t₀ ≤ t := WithTop.coe_le_coe.1 (by rw [coe_cutAt]; exact min_le_left _ _)
  have hcut (u : ℝ≥0) (hu : u ≤ t) : cutAt τ u x = min u t₀ := by
    apply WithTop.coe_injective
    rw [coe_cutAt,WithTop.coe_min,coe_cutAt]
    rw [←min_assoc,min_eq_left (WithTop.coe_le_coe.2 hu)]
  have hExit : (t₀ : ℝ≥0∞) ≤ exitTime (ball 0 R) (X x).η := by
    have hh := coe_cutAt τ t x
    rw [hτx] at hh
    have he : (t₀ : ℝ≥0∞) = min (t : ℝ≥0∞) (min (exitTime (ball 0 R) (X x).η) (T : ℝ≥0∞)) := hh
    exact he.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hK := (hull_bounded_of_before_exit ha hR hExit).trans (closedBall_subset_closedBall (by linarith : R ≤ R+1))
  have hR' : 0 < R+1 := by linarith
  have hL : 8*(R+1)+2 < L := by dsimp [L]; linarith [wordRadius_ge w (R+1)]
  let A := continuousClock (fun v x => 4*((X x).cap (cutAt τ v x) : ℝ)) x
  let ν := A.measure.restrict (Ioc 0 t)
  haveI : IsFiniteMeasure ν := ⟨by
    dsimp [ν]; rw [Measure.restrict_apply_univ,StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have him : ∀ y ∈ D, 2*((y : ℂ).im-((X x).g (min t t₀) y).im) =
      ∫ u, -(((X x).g (min u t₀) y-(V x (min u t₀) : ℂ))⁻¹).im ∂ν := by
    intro y hy
    rw [min_eq_right ht₀]
    have h := hx ⟨y,hy⟩ t
    change 2*((y : ℂ).im-((X x).g t₀ y).im) =
      ∫ u in Ioc 0 t, mixedCoefficient (X x) (V x) (cutAt τ u x) y ∂A.measure at h
    rw [h]
    change (∫ u in Ioc 0 t, mixedCoefficient (X x) (V x) (cutAt τ u x) y ∂A.measure) = _
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := A.measure) measurableSet_Ioc] with u hu
    rw [hcut u hu.2,mixedCoefficient,if_pos]
    exact high_survives_at ha hR' hK (hL.trans y.2) (min_le_right _ _) (mem_closedBall_self zero_le_one)
  have h := imaginary_to_complex_clock ha hS.2.1 hR' hL hK t ν hDd him z hz
  rw [min_eq_right ht₀] at h
  rw [h]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := A.measure) measurableSet_Ioc] with u hu
  rw [hcut u hu.2]

end IGBlueprint.Lib.N29_4
