import IGBlueprint.Lib.N4_1ConditionalRecordReaders
import IGBlueprint.Lib.N4_1AmbientTestedPoisson
import IGBlueprint.Lib.N4_1AmbientCoefficientClip

/-! Every tested reference block integral is a Borel function of the
same finite normalized reference driver record. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand N2_2Adapt N2_2Avg

variable {Ω Y : Type} [mΩ : MeasurableSpace Ω] [mY : MeasurableSpace Y] {P : Measure Ω}
    {q : ℝ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {η : Ω → ℝ≥0}
    {Z : Ω → Y} {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)}

def ambientReferenceSum (q : ℝ) (w : Word) (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (φ : HTest) (n : ℕ) : Y → ℝ :=
  predSum (fun t c => recordInnovation q w.xL w.ρL w.xR w.ρR (R c).2 (min t (R c).1.toNNReal))
    (fun c u => -testPk (fun t c => (R c).2 t) (fun c => (R c).1) univ φ c u) n

theorem ambient_reference_sum_measurable (hR : Measurable R) (hRc : ∀ c, Continuous (R c).2)
    (q : ℝ) (w : Word) (φ : HTest) (n : ℕ) :
    Measurable (ambientReferenceSum q w R φ n) := by
  let T (c : Y) := (R c).1.toNNReal
  let W (t : ℝ≥0) (c : Y) := (R c).2 t
  have hT := ENNReal.measurable_toNNReal.comp hR.fst
  have hW (t : ℝ≥0) : Measurable (W t) := (measurable_pi_apply t).comp hR.snd
  have hBjoint : Measurable (fun p : ℝ≥0 × Y => recordInnovation q w.xL w.ρL w.xR w.ρR (W · p.2) p.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun c => continuous_record_innovation q w.xL w.ρL w.xR w.ρR (hRc c))
      (fun t => measurable_record_innovation hW hRc q w.xL w.ρL w.xR w.ρR t)
  have hb (t : ℝ≥0) : Measurable (fun c => recordInnovation q w.xL w.ρL w.xR w.ρR (W · c) (min t (T c))) :=
    hBjoint.comp ((measurable_const.min hT).prodMk measurable_id)
  have hcoeff := measurable_record_poisson hW hRc hR.fst φ.continuous.measurable
  have hI (i : ℕ) : Measurable (fun c => avgB n (fun u => -testPk W (fun c => (R c).1) univ φ c u) i) := by
    unfold avgB
    apply Measurable.div_const
    convert (hcoeff.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (grid n (i-1)) (grid n i)))).measurable using 1
    funext c
    rw [intervalIntegral.integral_of_le (grid_mono n (Nat.sub_le i 1))]
  unfold ambientReferenceSum predSum elemSum coef
  exact Finset.measurable_sum _ fun i _ => (hI i).mul ((hb _).sub (hb _))

theorem ambient_reference_sum_read (hq : 0<q) (hR : Measurable R) (hRc : ∀ c, Continuous (R c).2)
    (hread : ∀ᵐ ω ∂P, R (Z ω)=((η ω:ℝ≥0∞),fun t => (X ω).W (min t (η ω))))
    (hpath : ∀ᵐ ω ∂P, IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W
        (fun i t => (X ω).toDrive.left w i t) (fun i t => (X ω).toDrive.right w i t) (B · ω) (X ω).life ∧
      Continuous (X ω).W ∧ Continuous (B · ω) ∧
      (∀ i, Continuous ((X ω).toDrive.left w i)) ∧ (∀ i, Continuous ((X ω).toDrive.right w i)) ∧
      0<η ω ∧ (η ω:ℝ≥0∞)≤(X ω).life)
    (φ : HTest) (n : ℕ) :
    predSum (stoppedProcess B (stopE η)) (ambientTestedPoisson (drvW X) η φ) n
      =ᵐ[P] ambientReferenceSum q w R φ n ∘ Z := by
  filter_upwards [hread,hpath] with ω hr hh
  obtain ⟨hp,hWc,hBc,hLc,hRcc,hpos,hle⟩ := hh
  have he : EqOn (R (Z ω)).2 (X ω).W (Icc 0 (η ω)) := by
    intro t ht
    simp [hr,min_eq_left ht.2]
  have hB := record_innovation_of_stopped_driver hq hp hWc hBc hLc hRcc hpos hle (hRc (Z ω)) he
  have hB' (t : ℝ≥0) : recordInnovation q w.xL w.ρL w.xR w.ρR (R (Z ω)).2 (min t (R (Z ω)).1.toNNReal)=
      stoppedProcess B (stopE η) t ω := by
    have hcap : (R (Z ω)).1.toNNReal=η ω := by rw [hr]; simp
    rw [hcap]
    change recordInnovation q w.xL w.ρL w.xR w.ρR (R (Z ω)).2 (min t (η ω))=
      B (min (t:WithTop ℝ≥0) (η ω:WithTop ℝ≥0)).untopA ω
    rw [← WithTop.coe_min]
    exact hB ⟨bot_le,min_le_right _ _⟩
  have hc : ∀ᵐ u ∂volume.restrict (Ioi 0), ambientTestedPoisson (drvW X) η φ ω u=
      -testPk (fun t c => (R c).2 t) (fun c => (R c).1) univ φ (Z ω) u := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu
    have hu0 : 0<u := hu
    by_cases hcut : u<(η ω:ℝ)
    · have h := ambient_tested_poisson_read ω φ hle hu0.le hcut
      rw [h,record_poisson_eq hle he ⟨hu0.le,hcut⟩]
      have hcap : (R (Z ω)).1=(η ω:ℝ≥0∞) := congrArg Prod.fst hr
      have hcutE : ENNReal.ofReal u<(η ω:ℝ≥0∞) := ofReal_lt_coe hu0.le hcut
      congr 1
      unfold testPk
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change φ z * pkW (fun t (_ : Unit) => (R (Z ω)).2 t) (fun _ => (η ω:ℝ≥0∞)) univ u (z,()) =
          φ z * pkW (fun t c => (R c).2 t) (fun c => (R c).1) univ u (z,Z ω)
        unfold pkW
        by_cases hz : z∈H
        · rw [if_pos ⟨mem_univ _,hcutE,hz⟩,if_pos ⟨mem_univ _,by change ENNReal.ofReal u<(R (Z ω)).1; rw [hcap]; exact hcutE,hz⟩]
        · rw [if_neg (fun h => hz h.2.2),if_neg (fun h => hz h.2.2)]
    · have hcut' : (η ω:ℝ)≤u := le_of_not_gt hcut
      -- The tested coefficient is also zero exactly at the cut.
      have hη : (η ω:ℝ≥0∞)≤ENNReal.ofReal u := by
        rw [ENNReal.ofReal,ENNReal.coe_le_coe]
        exact NNReal.le_toNNReal_of_coe_le hcut'
      unfold ambientTestedPoisson
      have hzero : ∀ z, ambientProtectedCoeff (drvW X) (fun _ => ⊤) η univ z ω u=0 := by
        intro z
        unfold ambientProtectedCoeff
        rw [if_neg (fun h => (not_lt_of_ge hη) h.2)]
      simp only [hzero,neg_zero,zero_mul,integral_zero]
      rw [testPk_of_le (by rw [hr]; exact hη),neg_zero]
  have hsum := ambient_predSum_congr_ae_time (X:=stoppedProcess B (stopE η))
    (g:=ambientTestedPoisson (drvW X) η φ)
    (h:=fun _ u => -testPk (fun t c => (R c).2 t) (fun c => (R c).1) univ φ (Z ω) u)
    ω hc n
  rw [hsum]
  unfold ambientReferenceSum predSum elemSum
  simp only [Function.comp_apply,coef,hB']

end IGBlueprint.Lib.N4_1
