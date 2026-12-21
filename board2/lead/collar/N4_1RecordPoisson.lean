import IGBlueprint.Lib.N2_2Integrand

/-! The tested Poisson coefficient is Borel in a continuous
stopped driver and its measured capacity horizon. It agrees
with the original experiment at every strictly earlier time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Integrand

theorem measurable_record_poisson {X : Type*} [mX : MeasurableSpace X]
    {W : ℝ≥0 → X → ℝ} (hWm : ∀ t, Measurable (W t)) (hWc : ∀ x, Continuous (W · x))
    {T : X → ℝ≥0∞} (hT : Measurable T) {φ : ℂ → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : X × ℝ => -testPk W T univ φ p.1 p.2) := by
  let F := Filtration.const ℝ≥0 mX le_rfl
  have hW : AdaptedBefore F T W := by
    intro t S hS
    exact (measurableSet_lt measurable_const hT).inter (hWm t hS)
  have hc : ∀ x∈(univ : Set X), ContinuousOn (W · x) {t | (t:ℝ≥0∞)<T x} :=
    fun x _ => (hWc x).continuousOn
  have hm (u : ℝ) : Measurable (pkW W T univ u) :=
    measurable_pkW_le (𝓖 := F) hc hW MeasurableSet.univ (Real.le_coe_toNNReal u)
  have hj : Measurable (fun p : ℝ × (ℂ × X) => pkW W T univ p.1 p.2) :=
    measurable_uncurry_of_rightCont hm (fun p u => rightCont_pkW hc p u)
  have hi : Measurable fun p : (X × ℝ) × ℂ => φ p.2 * pkW W T univ p.1.2 (p.2,p.1.1) :=
    (hφ.comp measurable_snd).mul (hj.comp (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst)))
  exact hi.stronglyMeasurable.integral_prod_right'.measurable.neg

theorem record_poisson_eq {a : Stage} {T : ℝ≥0} {W : ℝ≥0 → ℝ}
    (hT : (T:ℝ≥0∞)≤a.life) (hW : EqOn W a.W (Icc 0 T)) {u : ℝ}
    (hu : u∈Ico 0 (T:ℝ)) (φ : HTest) :
    against (chordPoisson a.toDrive u.toNNReal) φ =
      -testPk (fun t (_ : Unit) => W t) (fun _ => (T:ℝ≥0∞)) univ φ () u := by
  have hlt : ENNReal.ofReal u < (T:ℝ≥0∞) := by
    exact ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe hu.1).2 hu.2)
  have he : EqOn (Ito.rpath W) (Ito.rpath a.W) (Icc 0 (T:ℝ)) :=
    fun s hs => hW ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hs.2⟩
  rw [against_chordPoisson_eq (fun (_ : Unit) => a) univ (show ()∈(univ:Set Unit) from mem_univ _) hu.1 φ]
  congr 1
  unfold testPk
  apply integral_congr_ae
  filter_upwards with z
  unfold pkW drvW drvζ
  by_cases hz : z∈IGBlueprint.H
  · rw [if_pos ⟨mem_univ _,hlt.trans_le hT,hz⟩,if_pos ⟨mem_univ _,hlt,hz⟩,max_eq_left hu.1]
    rw [pk_congr hu.1 hu.2 he]
  · rw [if_neg (fun h => hz h.2.2),if_neg (fun h => hz h.2.2)]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.measurable_record_poisson
#print axioms IGBlueprint.Lib.N4_1.record_poisson_eq
