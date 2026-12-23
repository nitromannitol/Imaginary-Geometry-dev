import IGBlueprint.Lib.N79_1CmnInnPts
import IGBlueprint.Lib.N79_1CmnFld
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.N21_1DiskMarginal
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N21_1PairWindowRestart
import IGBlueprint.Lib.ChartFinC
import IGBlueprint.Lib.N21_2Inward

/-!
# Node 79.1, `InnerEdge`: the disk field at a stopping time (`StopLaw`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.QLines
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1CmnInn

open N79_1Cmn

/-- The disk with its own coordinate. -/
theorem chart_disk : Chart dWin id where
  adm := N21_1Pair.diskWin_admissible
  diff := differentiableOn_id
  inj := injOn_id _
  maps := by rw [N21_1Pair.points_diskWin]; exact mapsTo_id _
  ring := ⟨1 / 2, by norm_num, by norm_num, fun z hz => by
    rw [N21_1Pair.points_diskWin, image_id]
    exact mem_ball_zero_iff.2 hz.2⟩

/-- **Almost surely the field of a word has at the circle the weak boundary values of the word.** -/
theorem word_sees (q C : ℝ) (a : CircleWord) : ∀ᵐ φ ∂gffLaw dWin (a.harmonic q C), Sees φ dWin id (a.harmonic q C) :=
  fieldEdge dWin id _ chart_disk (by rw [N21_1Pair.points_diskWin]; exact N21_1.harmonic_harmonic a q C)

/-- The boundary statement is measurable in the word and the field. -/
theorem sees_meas (q C : ℝ) : MeasurableSet {x : CircleWord × DiskField | Sees x.2 dWin id (x.1.harmonic q C)} := by
  have e : {x : CircleWord × DiskField | Sees x.2 dWin id (x.1.harmonic q C)} = ⋂ (n : ℕ) (b : Bool),
      {x | Tendsto (fun k : ℕ => x.2 (asTest dWin (pull dWin id (ringTest k n b))) -
        ∫ z, x.1.harmonic q C z * pull dWin id (ringTest k n b) z) atTop (𝓝 0)} := by
    ext x; simp only [mem_iInter]; rfl
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun b => ?_
  refine measurableSet_tendsto (𝓝 0) fun k => ?_
  have h1 : Measurable fun x : CircleWord × DiskField => x.2 (asTest dWin (pull dWin id (ringTest k n b))) :=
    (N25_2.measurable_eval _).comp measurable_snd
  have hp : Measurable (pull dWin id (ringTest k n b)) := by
    unfold pull
    refine Measurable.indicator ?_ dWin.isOpen.measurableSet
    simp only [id, deriv_id', norm_one, one_pow, mul_one]
    exact (ringTest_smooth k n b).continuous.measurable
  have h2 : Measurable fun a : CircleWord => ∫ z, a.harmonic q C z * pull dWin id (ringTest k n b) z :=
    ((N21_1Pair.measurable_wordHarmonic q C).mul (hp.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  exact h1.sub (h2.comp measurable_fst)

/-- The radial reference lives for all times; its words stay ordered. -/
theorem ref_live {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked) (hs : I.separated) :
    ∀ᵐ r ∂radial p.q 0 (refWord p I), r.life = ⊤ ∧ ∀ t : ℝ≥0, (r.atCut (refWord p I) t).ordered := by
  have ha := ref_ordered p I hp hI hs (tipRead hI)
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hk : ¬(refWord p I).killed := by
    have hz : ∀ z, -2 < (refWord p I).atGap z := fun z => by
      have e : (refWord p I).atGap z = if (refWord p I).gap (0 : Fin 1) = z then p.ρ else 0 := Fin.sum_univ_one _
      rw [e]; split_ifs
      · exact hρ
      · norm_num
    rintro (h | h) <;> exact absurd h (not_le.2 (hz _))
  have hx : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := ha.2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  have hlife : ∀ᵐ r ∂radial p.q 0 (refWord p I), r.life = ⊤ := by
    let e : Radial ≃ᵐ Radial :=
      { toFun := N20_1R.Sh (-(2 * π))
        invFun := N20_1R.Sh (2 * π)
        left_inv := fun r => by simpa only [neg_neg] using N20_1R.Sh_Sh (-(2 * π)) r
        right_inv := fun r => N20_1R.Sh_Sh (2 * π) r
        measurable_toFun := N20_1R.measurable_Sh _
        measurable_invFun := N20_1R.measurable_Sh _ }
    show ∀ᵐ r ∂radial p.q 0 (CircleWord.reciprocal ((refRay I).w I.time) (refForce I) p.ρ), r.life = ⊤
    rw [N20_0.reciprocal_radial_eq_map p.q p.ρ 0 _ _ hρ hx]
    change ∀ᵐ r ∂(OneRadial p.q p.ρ 0 ((refRay I).w I.time) (refForce I + 2 * π - (refRay I).w I.time)).map e, r.life = ⊤
    rw [e.measurableEmbedding.ae_map_iff]
    exact (ChartInst.ae_valid_radial (μ := 0) hp.1.1 hρ hx).mono fun r h => h.1
  filter_upwards [hlife, N21_1Pair.ae_radial_live_cuts (μ := 0) hp.1.1 ha hk] with r h1 h2
  exact ⟨h1, fun t => h2.2.2 t (by rw [h1]; exact le_top)⟩

/-- **PART 2.** -/
theorem stopLaw : StopLaw := by
  intro p I L τ hp hI hs hL hτ
  have ha := ref_ordered p I hp hI hs (tipRead hI)
  have hprob : IsProbabilityMeasure (L (refWord p I)) := hL.1.2 _ ha
  obtain ⟨hc, -, M, -, hM⟩ := hL.2 (refWord p I) ha
  have hτ' : RecordStop (radial p.q (0 / √p.q) (refWord p I)) Radial.past τ := by rwa [zero_div]
  obtain ⟨-, -, hG⟩ := hM τ hτ'
  have h1 : (L (refWord p I)).map Prod.fst = radial p.q 0 (refWord p I) := by simpa only [zero_div] using hc.1
  have hlive : ∀ᵐ y ∂L (refWord p I), y.1.life = ⊤ ∧ ∀ t : ℝ≥0, (y.1.atCut (refWord p I) t).ordered := by
    have h := ref_live hp hI hs
    rw [← h1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hres : (L (refWord p I)).restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life} = L (refWord p I) :=
    Measure.restrict_eq_self_of_ae_mem (hlive.mono fun y hy => by
      show (τ y.1 : ℝ≥0∞) < y.1.life
      rw [hy.1]; exact ENNReal.coe_lt_top)
  rw [hres] at hG
  have hE : MeasurableSet {x : (ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord) × (Radial × DiskField) |
      Sees x.2.2 dWin id (x.1.2.2.harmonic p.q (refC p))} :=
    (show Measurable fun x : (ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord) × (Radial × DiskField) => (x.1.2.2, x.2.2) from
      (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd)) (sees_meas p.q (refC p))
  have hord : ∀ᵐ x ∂(L (refWord p I)).map (fun x : DiskPair => x.1.record (refWord p I) (τ x.1)), ∀ᵐ y ∂L x.2.2,
      (x, y) ∈ {x : (ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord) × (Radial × DiskField) |
        Sees x.2.2 dWin id (x.1.2.2.harmonic p.q (refC p))} := by
    have hm : MeasurableSet {x : ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord | x.2.2.ordered} :=
      (measurable_snd.comp measurable_snd) N21_2.measurableSet_circleOrdered
    have h2 : ∀ᵐ x ∂(L (refWord p I)).map (fun x : DiskPair => x.1.record (refWord p I) (τ x.1)), x.2.2.ordered :=
      (ae_map_iff hG.1 hm).2 (hlive.mono fun y hy => hy.2 _)
    filter_upwards [h2] with x hx
    obtain ⟨hc', -⟩ := hL.2 x.2.2 hx
    have h3 := word_sees p.q (refC p) x.2.2
    rw [← hc'.2] at h3
    exact ae_of_ae_map (p := fun φ : DiskField => Sees φ dWin id (x.2.2.harmonic p.q (refC p))) measurable_snd.aemeasurable h3
  exact N1_1.ae_of_given hG hE hord

end IGBlueprint.Lib.N79_1CmnInn
