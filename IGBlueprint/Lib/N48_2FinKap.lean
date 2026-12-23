import IGBlueprint.Lib.N48_2FinBdv
import IGBlueprint.Lib.N48_3FinKrm
import IGBlueprint.Lib.N43_5FinAsm
import IGBlueprint.Lib.N39_3FinGss
import IGBlueprint.Lib.N15_6

/-!
# Node 48.2: the law of the field with the four boundary data

`kap K t`: the Gaussian field with the mean `bk`. It is a measurable function of the data. In the order of the statement it is the law of
`twoNewBanks`. `kap_of`: the character of a harmonic mean with the values `twoNewBanks.mean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_3Fin (bk banks_mean)

/-- The data: the two images of the ends, the point of change and the number of turns. -/
abbrev Dt := ℝ × ℝ × ℝ × ℤ

/-- The mean with the data. -/
def bkk (K : ℝ) (t : Dt) : ℂ → ℝ := bk K t.1 t.2.1 t.2.2.1 t.2.2.2

/-- The field with the data. -/
def kap (K : ℝ) (t : Dt) : Measure HField := gffLaw hWin (bkk K t)

theorem bkk_harm (K : ℝ) (t : Dt) : Harmonic H (bkk K t) := by
  intro w hw
  have h1 := fun c : ℝ => N11_1Rep.harm_arg c w hw
  have h2 : ∀ (c : ℝ) {f : ℂ → ℝ}, InnerProductSpace.HarmonicAt f w → InnerProductSpace.HarmonicAt (fun z => c * f z) w :=
    fun c f hf => by simpa [Pi.smul_def, smul_eq_mul] using hf.const_smul (c := c)
  have h3 : InnerProductSpace.HarmonicAt (fun _ : ℂ => -((1 + crit K) * lam K)) w := InnerProductSpace.harmonicAt_const _
  exact h3.add (h2 _ (((h2 _ (h1 _)).add (h2 _ (h1 _))).add (h2 _ (h1 _))))

theorem bkk_loc (K : ℝ) (t : Dt) : LocallyIntegrableOn (bkk K t) (points hWin) := N37_3Cy.locInt_harmH (bkk_harm K t)

theorem kap_prob (K : ℝ) (t : Dt) : IsProbabilityMeasure (kap K t) := N25_2.isProbabilityMeasure_gffLaw N7_1F.hWin_adm (bkk_loc K t)

theorem bkk_meas (K : ℝ) : Measurable fun p : Dt × ℂ => bkk K p.1 p.2 := by
  have hn : Measurable fun p : Dt × ℂ => ((p.1.2.2.2 : ℤ) : ℝ) :=
    (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have ha : ∀ {f : Dt → ℝ}, Measurable f → Measurable fun p : Dt × ℂ => (p.2 - (f p.1 : ℂ)).arg := fun {f} hf =>
    Complex.measurable_arg.comp (measurable_snd.sub (Complex.measurable_ofReal.comp (hf.comp measurable_fst)))
  have a1 := ha (f := fun t => t.1) measurable_fst
  have a2 := ha (f := fun t => t.2.1) (measurable_fst.comp measurable_snd)
  have a3 := ha (f := fun t => t.2.2.1) (measurable_fst.comp (measurable_snd.comp measurable_snd))
  exact ((((((hn.mul_const _).const_add _).mul a2).add (a3.const_mul _)).add (((hn.mul_const _).const_sub _).mul a1)).const_mul _).const_add _

/-- **The law is a measurable function of the data.** -/
theorem kap_meas (K : ℝ) : Measurable (kap K) := by
  have : IsProbabilityMeasure (gffLaw hWin fun _ => (0 : ℝ)) :=
    N25_2.isProbabilityMeasure_gffLaw N7_1F.hWin_adm ((locallyIntegrable_const _).locallyIntegrableOn _)
  have hr : Measurable fun t : Dt => regular hWin (bkk K t) := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    simp only [N25_2.regular_apply (bkk_loc K _)]
    have h1 : StronglyMeasurable fun p : Dt × ℂ => bkk K p.1 p.2 * φ p.2 := ((bkk_meas K).mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    exact h1.integral_prod_right'.measurable
  have hf : Measurable fun p : Dt × HField => p.2 + regular hWin (bkk K p.1) := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add ((LQGMetric.measurable_distOn_apply φ).comp (hr.comp measurable_fst))
  have h1 : Measurable fun t : Dt => (gffLaw hWin fun _ => (0 : ℝ)).map (Prod.mk t) := Measurable.map_prodMk_left
  have h2 : kap K = fun t => ((gffLaw hWin fun _ => (0 : ℝ)).map (Prod.mk t)).map fun p : Dt × HField => p.2 + regular hWin (bkk K p.1) := by
    funext t
    rw [Measure.map_map hf measurable_prodMk_left]
    exact N37_3.gffLaw_eq_map_add (bkk_loc K t)
  rw [h2]
  exact (Measure.measurable_map _ hf).comp h1

theorem kap_eq {K : ℝ} {t : Dt} (h1 : t.1 ≤ t.2.2.1) (h2 : t.2.2.1 ≤ t.2.1) : kap K t = (twoNewBanks K t.1 t.2.1 t.2.2.1 t.2.2.2).law :=
  N15_6.gffLaw_congr fun _ hz => (banks_mean h1 h2 _ hz).symm

/-- The character of a Gaussian field. -/
theorem char_gff {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (φ : HTest) :
    ∫ T, cis (T φ) ∂gffLaw hWin m = charGaussian (∫ z, m z * φ z) (greenCov H φ φ) := by
  rw [N37_3.gffLaw_eq_map_add hm, integral_map (N25_2.measurable_add_fld _).aemeasurable (meas_cis_apply φ).aestronglyMeasurable]
  have h1 := N39_3Fin.char_zero N7_1F.hWin_adm φ
  have e : ∀ T : HField, cis ((T + regular hWin m) φ) = cis (∫ z, m z * φ z) * cis (T φ) := fun T => by
    rw [show (T + regular hWin m) φ = T φ + regular hWin m φ from rfl, N25_2.regular_apply hm]
    simp only [cis]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_const_mul]
  refine (congrArg _ h1).trans ?_
  change _ * charGaussian 0 (greenCov H φ φ) = _
  simp only [charGaussian, cis]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

/-- **The character of a harmonic mean.** -/
theorem kap_of {K : ℝ} {N : HField} (hN : HarmonicDist N H) {t : Dt} (h1 : t.1 ≤ t.2.2.1) (h2 : t.2.2.1 ≤ t.2.1)
    (h : ∀ w ∈ H, hvalue N w = (twoNewBanks K t.1 t.2.1 t.2.2.1 t.2.2.2).mean w) (φ : HTest) :
    ∫ T, cis (T φ) ∂kap K t = charGaussian (N φ) (greenCov H φ φ) := by
  obtain ⟨g, g1, g2⟩ := hN
  rw [kap, char_gff (bkk_loc K t), g2 φ φ.tsupport_subset]
  congr 1
  congr 1
  funext z
  by_cases hz : z ∈ H
  · rw [← N26_2.hvalue_eq (U := hWin) isOpen_H subset_rfl g1 g2 hz, h z hz, banks_mean h1 h2 _ hz]; rfl
  · rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero, mul_zero]

end IGBlueprint.Lib.N48_2Fin
