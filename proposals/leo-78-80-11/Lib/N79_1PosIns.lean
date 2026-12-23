import IGBlueprint.Lib.N79_1PosInsRef
import IGBlueprint.Lib.N79_1PosInsRng
import IGBlueprint.Lib.N79_1PosIdn
import IGBlueprint.Lib.N79_1PosTub
import IGBlueprint.Lib.N79_1ImageAe

/-!
# Step 1a of 79.1, `InsideStep`

`ae_strip'`: transfer of a property from the reference field to the field of the strip, without measurability of the property.
`insideStep_of`: after a common piece which ends in the open strip, the line and the reference path go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N79_1Pos.Fld (wide win_le isOpen_band band_nonempty)
open IGBlueprint.Lib.N79_1PosSta (map_facts E)
open IGBlueprint.Lib.N80_3Fin (RibbonFits)

variable {p : PairParameters} {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} {j : Bool} {T : Tube}

theorem measurable_read (hs : 0 < I.modulus) (hη : 0 < η) (hT : T.fits p I m η j) : Measurable (T.read p (bandWin I m η j)) := by
  have C := (tube_conf hT).2
  have h1 : Measurable (T.read p (wide I m η j)) := N9_5Fin.meas_pull ⟨C.gd, C.gmaps, C.gi, fun d hd => ⟨_, C.bij.mapsTo hd, C.inv.1 hd⟩⟩
    (continuousOn_const.mul (C.acont.comp C.gd.continuousOn C.gmaps))
  have e : T.read p (bandWin I m η j) = fun h => restrictField (bandWin I m η j) (T.read p (wide I m η j) h) :=
    funext fun h => (read_restrict hs hη hT (win_le hη hs) h).symm
  rw [e]
  exact (N25_2.measurable_restrictField (win_le hη hs)).comp h1

/-- **Transfer of almost sure properties**, with no measurability. -/
theorem ae_strip' (hF : FieldStep) (hp : p.good) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) (hη : 0 < η)
    (hR : RibbonFits I m η) (hT : T.fits p I m η j) {P : Fld (bandWin I m η j) → Prop}
    (h : ∀ᵐ x ∂paired p.q T.word, P (T.read p (bandWin I m η j) x.2)) :
    ∀ᵐ h ∂I.gaussian p, P (stripRead p I j (bandWin I m η j) h) := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have := N18_1Fin.isProb_paired hp.1.1 hT.2.2.2.1.1
  have hr : Measurable fun x : Curve × HField => T.read p (bandWin I m η j) x.2 := (measurable_read hM hη hT).comp measurable_snd
  have h1 := IGBlueprint.Lib.N79_1Image.ae_map_of_standard hr.aemeasurable h
  set μ := (paired p.q T.word).map fun x => T.read p (bandWin I m η j) x.2 with hμ
  set N := (toMeasurable μ {k | ¬ P k})ᶜ with hN
  have hNm : MeasurableSet N := (measurableSet_toMeasurable _ _).compl
  have h2 : ∀ᵐ k ∂μ, k ∈ N := by
    rw [ae_iff]
    have e : {k | ¬ k ∈ N} = toMeasurable μ {k | ¬ P k} := by ext k; simp [hN]
    rw [e, measure_toMeasurable]; exact ae_iff.1 h1
  filter_upwards [ae_strip tubeStep hF hp hI hs hm hη hR hT hNm (ae_of_ae_map hr.aemeasurable h2)] with h h3
  by_contra h4
  exact h3 (subset_toMeasurable _ _ h4)

/-- The map to the annulus is injective in the window. -/
theorem win_inj (hI : I.marked) (hη : 0 < η) (hR : RibbonFits I m η) : InjOn (E I) (points (bandWin I m η j)) := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  rw [points_win]
  intro a ha b hb h
  obtain ⟨n, hn⟩ := (map_facts hI).2.1 a ha.1 b hb.1 h
  have e2 : b.im = a.im + n * (2 * π) := by
    rw [hn, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have e3 : b.re = a.re := by
    rw [hn, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have h1 := abs_lt.1 (show |a.im - (mark I j + m j * a.re)| < 3 / 2 * η * I.modulus from ha.2)
  have h2 := abs_lt.1 (show |b.im - (mark I j + m j * b.re)| < 3 / 2 * η * I.modulus from hb.2)
  rw [e3] at h2
  have h3 : 5 * η * I.modulus ≤ fullTurn - 5 * η * I.modulus := hR.2.1.1.trans hR.2.1.2
  have h4 : fullTurn = 2 * π := rfl
  have h5 : 0 < η * I.modulus := mul_pos hη hM
  have hn0 : n = 0 := by
    by_contra hne
    have h6 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h7 : |(n : ℝ) * (2 * π)| < 2 * π := by rw [abs_lt]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h7
    nlinarith [Real.two_pi_pos]
  rw [hn, hn0]; simp

/-- **`InsideStep` from the fields.** -/
theorem insideStep_of (hF : FieldStep) : InsideStep := by
  intro p I m η hp hI hs hm hη hR j T hT F hFc
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨z, hz⟩ := N43_1Fin.exists_dense (wide I m η j) (by rw [points_wide]; exact band_nonempty hM (by linarith))
  have hVs : points (bandWin I m η j) ⊆ I.openStrip := by rw [points_win]; exact fun w hw => hw.1
  -- the path is locally a ray of the strip
  have h1 : ∀ᵐ h ∂I.gaussian p, Inner p I m η j z (stripRead p I j (bandWin I m η j) h) (F (stripRead p I j (bandWin I m η j) h)) := by
    refine ae_strip' hF hp hI hs hm hη hR hT (P := fun k => Inner p I m η j z k (F k)) ?_
    filter_upwards [ae_inner hp hM hη hT hz, hFc.2] with x x1 x2
    rw [x2]; exact x1
  -- rays do not branch
  have h2 : ∀ᵐ h ∂I.gaussian p, ∀ (i : ℕ) (u v u' v' a b δ η₁ ε δ' η' ε' : ℚ),
      let c : ℂ := (u:ℂ) + (v:ℂ) * Complex.I
      let c' : ℂ := (u':ℂ) + (v':ℂ) * Complex.I
      let w : ℂ := (a:ℂ) + (b:ℂ) * Complex.I
      w ∈ ball c (δ:ℝ) → (δ:ℝ) < η₁ → (η₁:ℝ) < ε → 2 * (ε:ℝ) < π → ball c (ε:ℝ) ⊆ I.openStrip →
      z i ∈ ball c' (δ':ℝ) → (δ':ℝ) < η' → (η':ℝ) < ε' → 2 * (ε':ℝ) < π → ball c' (ε':ℝ) ⊆ I.openStrip →
      ApartRays (I.localRay p j (win (ball c δ)) (win (ball c η₁)) (win (ball c ε)) w h)
        (I.localRay p j (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) (z i) h) := by
    simp only [ae_all_iff]
    intro i u v u' v' a b δ η₁ ε δ' η' ε' b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
    exact ae_apart hp hI j b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  filter_upwards [h1, h2] with h h3 h4 A hA t u ht hu hc hst
  have hA' : A.Simple := hA.1
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht, hc.1.2⟩
  have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hu, hc.2.1.2⟩
  set G := F (stripRead p I j (bandWin I m η j) h) with hG
  have hrun : A.run t = G.run u := by
    have := run_common ⟨ht.le, ht'.2.le⟩ ⟨hu.le, hu'.2.le⟩ hc.2.2 (s := 1) ⟨zero_le_one, le_rfl⟩
    simpa using this
  obtain ⟨g0, i, c', δ', η', ε', ⟨u', v', rfl⟩, g2, g3, g4, g5, g6, x, y, g7, g8, g9, g10, g11⟩ := h3 u hu' (hrun ▸ hst)
  obtain ⟨c, w, δ, η₁, ε, a, b, ⟨u₁, v₁, rfl⟩, ⟨a₁, b₁, rfl⟩, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hA.2.2.2.2.1 t ht' hst
  rw [N79_1.points_disc] at k4
  have k5' : ball ((u₁:ℂ) + (v₁:ℂ) * Complex.I) (ε:ℝ) ⊆ I.openStrip := by
    intro v hv
    obtain ⟨v', hv', e⟩ := k5 ⟨v, by rw [N79_1.points_disc]; exact hv, rfl⟩
    rw [← OnePoint.coe_injective e]; exact hv'
  have g6' : ball ((u':ℂ) + (v':ℂ) * Complex.I) (ε':ℝ) ⊆ I.openStrip := (ball_subset_closedBall.trans g6).trans hVs
  rw [disc_strip hp.1 hI j hVs (win_inj hI hη hR) (((ball_subset_ball g4.le).trans ball_subset_closedBall).trans g6)] at g11
  exact further_of_rays hA' g0 ht' hu' hc.2.2 k6.le k7 k8 k9.le g7 g8 g9 g10 k10 g11
    (h4 i u₁ v₁ u' v' a₁ b₁ δ η₁ ε δ' η' ε' k4 (by exact_mod_cast k1) (by exact_mod_cast k2) k3 k5' g2 g3 g4 g5 g6')

end IGBlueprint.Lib.N79_1Pos
