import IGBlueprint.Lib.N29_4StoppedLoewner
import InteractingSLE.Spec.Ito.GenCvClock

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito
open InteractingSLE.Ito.GenCont

/-- Agreeing continuous clock values on a window give equal restricted
Stieltjes measures on that window. -/
theorem clock_restrict_eq {A B : StieltjesFunction ℝ≥0} {t : ℝ≥0}
    (he : EqOn A B (Icc 0 t)) : A.measure.restrict (Ioc 0 t) = B.measure.restrict (Ioc 0 t) := by
  haveI : IsFiniteMeasure (A.measure.restrict (Ioc 0 t)) := ⟨by
    rw [Measure.restrict_apply_univ,StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.restrict_apply measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
  have hinter : Iic u ∩ Ioc 0 t = Ioc 0 (min u t) := by
    ext v; simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]; tauto
  rw [hinter,StieltjesFunction.measure_Ioc,StieltjesFunction.measure_Ioc,
    he ⟨zero_le,min_le_right _ _⟩,he ⟨le_rfl,zero_le⟩]

/-- The full original-time Loewner equation follows by exhausting the
safe bounded physical windows. -/
theorem green_global_loewner {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ) {M : ChordMeans Ω}
    (hc : GreenBrackets P F X M) {S : Ω → Set ℝ≥0} {V : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ}
    {E : ℝ} (hE : 0 ≤ E)
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ Continuous (V x) ∧ |e x| ≤ E ∧
      ∀ t ∈ S x, (X x).formula q w b t (V x t) (e x) (M x t))
    (hVa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => V x t) =ᵐ[P] v) :
    ∀ᵐ x ∂P, ∀ t : ℝ≥0, ∀ z ∈ (X x).exterior t,
      (X x).g t z-z =
        (1/2 : ℂ)*(∫ u in Ioc 0 t, ((X x).g u z-(V x u : ℂ))⁻¹ ∂
          (continuousClock (fun v x => 4*((X x).cap v : ℝ)) x).measure) := by
  have hex (j : ℕ) := green_stopped_loewner hX hA hq hw b hc hE hs hVa (R := (j : ℝ)+1)
    (by positivity) ((j : ℝ≥0)+1)
  choose τ hτT hτe hτeq using hex
  filter_upwards [hX,ae_all_iff.2 hτe,ae_all_iff.2 hτeq] with x ha hstop heq t z hz
  obtain ⟨R,hR⟩ := (N29_3.isCompact_image ha.1 t).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨j,hj⟩ := exists_nat_gt (max R (t : ℝ))
  have htj : t ≤ (j : ℝ≥0)+1 := by exact_mod_cast ((le_max_right R (t : ℝ)).trans hj.le).trans (by linarith : (j:ℝ) ≤ j+1)
  have htrack : (X x).track t ⊆ ball 0 ((j : ℝ)+1) := hR.trans (closedBall_subset_ball (by linarith [le_max_left R (t : ℝ)]))
  have hExit : (t : ℝ≥0∞) ≤ exitTime (ball 0 ((j : ℝ)+1)) (X x).η := by
    apply le_iInf₂
    intro u hu
    by_contra! hlt
    have hu' : u ≤ t := by exact_mod_cast hlt.le
    exact hu (htrack ⟨u,⟨zero_le,hu'⟩,rfl⟩)
  have hτle : (t : WithTop ℝ≥0) ≤ τ j x := by
    rw [hstop j]
    exact le_min (by exact_mod_cast hExit) (WithTop.coe_le_coe.2 htj)
  have hcut (v : ℝ≥0) (hv : v ≤ t) : cutAt (τ j) v x = v := by
    apply WithTop.coe_injective
    rw [coe_cutAt,min_eq_left ((WithTop.coe_le_coe.2 hv).trans hτle)]
  have h := heq j t z (by rwa [hcut t le_rfl])
  rw [hcut t le_rfl] at h
  let A := fun v x => 4*((X x).cap (cutAt (τ j) v x) : ℝ)
  let B := fun v x => 4*((X x).cap v : ℝ)
  have hcB : Continuous (B · x) := continuous_const.mul (NNReal.continuous_coe.comp (n29_3 (X x) ha).2.2.1)
  have hmB : Monotone (B · x) := fun i j hij => mul_le_mul_of_nonneg_left
    (by exact_mod_cast (n29_3 (X x) ha).2.2.2.1 hij) (by norm_num)
  have hcA : Continuous (A · x) := hcB.comp (cutAt_continuous (τ j) (ne_top_of_le_ne_top WithTop.coe_ne_top (hτT j x)))
  have hmA : Monotone (A · x) := hmB.comp (fun i j hij => WithTop.coe_le_coe.1 (by
    rw [coe_cutAt,coe_cutAt]; exact min_le_min_right _ (WithTop.coe_le_coe.2 hij)))
  have hmeasure : (continuousClock A x).measure.restrict (Ioc 0 t) =
      (continuousClock B x).measure.restrict (Ioc 0 t) := by
    apply clock_restrict_eq
    intro u hu
    rw [continuousClock_apply ⟨hcA,hmA⟩,continuousClock_apply ⟨hcB,hmB⟩]
    dsimp [A,B]; rw [hcut u hu.2]
  rw [h]
  congr 1
  change (∫ u, _ ∂(continuousClock A x).measure.restrict (Ioc 0 t)) =
    ∫ u, _ ∂(continuousClock B x).measure.restrict (Ioc 0 t)
  rw [hmeasure]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (continuousClock B x).measure) measurableSet_Ioc] with u hu
  rw [hcut u hu.2]

end IGBlueprint.Lib.N29_4
