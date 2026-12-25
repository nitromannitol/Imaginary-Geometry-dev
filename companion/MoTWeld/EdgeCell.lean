import MoTWeld.AddContinuous
import MoTWeld.InwardEven
import MoTWeld.SemicircleMeans
import MoT.S03A2
import MoT.S03A3

/-!
# One half-disk at the edge of the strip: the inward averages

`IsCell γ x r h E u`: the field `h` on the half-disk is `E + u`, where `E` is even and has its length read by circles, and `u` is continuous up to the
diameter. Adding a continuous function keeps this form. `cell_avg`: the inward averages of the strip field near `x` are the circle averages of `E`
plus the semicircle means of `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1Fin MoT.Anc MoT.S03A2 MoT.S03A1B
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Edge

/-- The interval of a half-disk. -/
def iv (x r : ℝ) : Set ℝ := Ioo (x - r) (x + r)

/-- The good form of a field on a half-disk. -/
structure IsCell (γ x r : ℝ) (h : Fld (halfBallW x r)) (E : Fld (ballW x r)) (u : ℂ → ℝ) : Prop where
  cont : ContinuousOn u (halfA x r)
  eq : h = restrictField (halfBallW x r) E + regular (halfBallW x r) u
  even : ∀ φ : Test (ballW x r), E (asTest (ballW x r) fun z => φ (star z)) = E φ
  unif : S03A3.UnifTest (ballW x (r / 2)) (restrictField (ballW x (r / 2)) E)
  patch : CirclePatch E (Complex.ofReal '' iv x r)
  event : EdgeEvent γ (iv x r) (restrictField (halfBallW x r) E)
  len : LengthLimit γ (iv x r) E (edgeLen γ (iv x r) (restrictField (halfBallW x r) E))

variable {γ x r : ℝ} {h : Fld (halfBallW x r)} {E : Fld (ballW x r)} {u : ℂ → ℝ} {g : Fld quantumStrip}

theorem half_sub (x r : ℝ) : points (halfBallW x r) ⊆ halfA x r := fun z hz => ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩

theorem half_mono {s : ℝ} (h : s ≤ r) : halfBallW x s ≤ halfBallW x r := inf_le_inf_right _ (Metric.ball_subset_ball h)

theorem mem_iv {y s : ℝ} : y ∈ iv x s ↔ (y : ℂ) ∈ Metric.ball (x : ℂ) s := by
  rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem edge_sub (x r : ℝ) : points (halfBallW x r) ∪ onLine (iv x r) ⊆ halfA x r := by
  refine union_subset (half_sub x r) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨mem_iv.1 ht, by simp⟩

/-- The form is kept by continuous additions. -/
theorem IsCell.add (H : IsCell γ x r h E u) {v : ℂ → ℝ} (hv : ContinuousOn v (halfA x r)) :
    IsCell γ x r (h + regular (halfBallW x r) v) E fun z => u z + v z := by
  refine { H with cont := H.cont.add hv, eq := ?_ }
  refine S03S2.fext fun φ => ?_
  have c1 := H.cont.mono (half_sub x r)
  have c2 := hv.mono (half_sub x r)
  have i : ∀ {w : ℂ → ℝ}, ContinuousOn w (points (halfBallW x r)) → Integrable fun z => w z * φ z := fun hw =>
    (continuous_mul_supp φ.contDiff.continuous (halfBallW x r).isOpen φ.tsupport_subset hw).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  have e := congrArg (fun k : Fld (halfBallW x r) => k φ) H.eq
  change h φ = restrictField (halfBallW x r) E φ + regular (halfBallW x r) u φ at e
  change h φ + regular (halfBallW x r) v φ = restrictField (halfBallW x r) E φ + regular (halfBallW x r) (fun z => u z + v z) φ
  rw [e, MoT.S03A2.reg_apply c1, MoT.S03A2.reg_apply c2, MoT.S03A2.reg_apply (u := fun z => u z + v z) (c1.add c2), add_assoc, ← integral_add (i c1) (i c2)]
  simp only [add_mul]

/-- A continuous function on the plane which is `u` on the smaller closed half-disk. -/
theorem exists_ext (hr : 0 < r) (hu : ContinuousOn u (halfA x r)) :
    ∃ v : ℂ → ℝ, Continuous v ∧ ∀ z ∈ halfA x (r / 2), v z = u z := by
  let S : Set ℂ := Metric.closedBall (x : ℂ) (r / 2) ∩ {z | 0 ≤ z.im}
  have hS : IsClosed S := Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im)
  have hSA : S ⊆ halfA x r := fun z hz => ⟨Metric.closedBall_subset_ball (by linarith) hz.1, hz.2⟩
  obtain ⟨v, hv⟩ := ContinuousMap.exists_restrict_eq hS ⟨S.domRestrict u, (hu.mono hSA).domRestrict⟩
  refine ⟨v, v.continuous, fun z hz => ?_⟩
  exact congrArg (fun k : C(S, ℝ) => k ⟨z, Metric.ball_subset_closedBall hz.1, hz.2⟩) hv

/-- **The inward averages near `x`.** -/
theorem cell_avg (hr : 0 < r) (hr1 : r ≤ 1) (H : IsCell γ x r (restrictField (halfBallW x r) g) E u) {v : ℂ → ℝ} (hv : Continuous v)
    (hvu : ∀ z ∈ halfA x (r / 2), v z = u z) {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ iv x (r / 2)) : ∃ δ ∈ Ioc (0 : ℝ) 1,
      ContinuousOn (fun p : ℝ × ℝ => quantumCircle E (p.1 : ℂ) p.2) (K ×ˢ Ioo 0 δ) ∧
      ∀ y ∈ K, ∀ ε ∈ Ioo 0 δ, InwardConverges g y ε ∧ inwardAverage g y ε = quantumCircle E (y : ℂ) ε + StripSum.sc v y ε := by
  have hs : 0 < r / 2 := half_pos hr
  have hsr : r / 2 ≤ r := by linarith
  have hle : ballW x (r / 2) ≤ ballW x r := Metric.ball_subset_ball hsr
  have hh : halfBallW x (r / 2) ≤ halfBallW x r := half_mono hsr
  have hstrip : halfBallW x r ≤ quantumStrip := EvenField.half_strip hr1
  -- the field without `v`
  have hvc : ContinuousOn v {z : ℂ | 0 ≤ z.im ∧ z.im < π} := hv.continuousOn
  have hnv : ContinuousOn (fun z => -v z) {z : ℂ | 0 ≤ z.im ∧ z.im < π} := hvc.neg
  set g' : Fld quantumStrip := g + regular quantumStrip fun z => -v z with hg'
  have hgg : g' + regular quantumStrip v = g := S03S2.fext fun φ => by
    rw [StripSum.strip_apply hvc, hg', StripSum.strip_apply hnv]
    simp only [neg_mul, integral_neg]; ring
  have hres : restrictField (halfBallW x (r / 2)) g' =
      restrictField (halfBallW x (r / 2)) (restrictField (ballW x (r / 2)) E) := by
    refine S03S2.fext fun φ => ?_
    have e1 := congrArg (fun k : Fld (halfBallW x r) => restrictField (halfBallW x (r / 2)) k φ) H.eq
    simp only [S03S2.rest_rest hh hstrip] at e1
    have hbr : halfBallW x r ≤ ballW x r := inf_le_left
    have hbs : halfBallW x (r / 2) ≤ ballW x (r / 2) := inf_le_left
    rw [S03S2.rest_rest hbs hle, Lib.N2_3R.restrictField_apply (hh.trans hstrip), hg', StripSum.strip_apply hnv,
      ← Lib.N2_3R.restrictField_apply (hh.trans hstrip), e1, Lib.N2_3R.restrictField_apply hh]
    change restrictField (halfBallW x r) E _ + regular (halfBallW x r) u _ + _ = _
    rw [← Lib.N2_3R.restrictField_apply hh, S03S2.rest_rest hh hbr, MoT.S03A2.reg_apply (H.cont.mono (half_sub x r))]
    have e2 : ∫ w, -v w * asTest quantumStrip φ w = -∫ w, u w * asTest (halfBallW x r) φ w := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [S03F1.asTest_apply (hh.trans hstrip), S03F1.asTest_apply hh]
      by_cases hw : w ∈ tsupport φ
      · rw [hvu w (half_sub x _ (φ.tsupport_subset hw))]; ring
      · rw [image_eq_zero_of_notMem_tsupport hw]; ring
    rw [e2]; ring
  have hev : ∀ φ : Test (ballW x (r / 2)), restrictField (ballW x (r / 2)) E (asTest (ballW x (r / 2)) fun z => φ (star z)) =
      restrictField (ballW x (r / 2)) E φ := fun φ => by
    rw [Lib.N2_3R.restrictField_apply hle, Lib.N2_3R.restrictField_apply hle, ← H.even]
    congr 1
    ext z
    rw [S03F1.asTest_apply hle, S03F1.exists_flip S03S2.ball_star le_rfl, S03F1.asTest_apply hle,
      S03F1.exists_flip S03S2.ball_star le_rfl, star_star]
  -- the radii
  have hK' : IsCompact (Complex.ofReal '' K) := hK.image Complex.continuous_ofReal
  have hKs : Complex.ofReal '' K ⊆ points (ballW x (r / 2)) := by
    rintro _ ⟨y, hy, rfl⟩; exact mem_iv.1 (hKI hy)
  have hKr : Complex.ofReal '' K ⊆ Complex.ofReal '' iv x r := image_mono fun y hy => mem_iv.2 (hle (mem_iv.1 (hKI hy)))
  obtain ⟨δ₁, hδ₁, h1⟩ := AllRadii.fit_two (U := ballW x (r / 2)) hK' hKs
  obtain ⟨δ₂, hδ₂, h2, h3⟩ := H.patch _ hKr hK'
  refine ⟨min 1 (min δ₁ δ₂), ⟨by positivity, min_le_left _ _⟩, ?_, fun y hy ε hε => ?_⟩
  · refine h2.comp (f := fun p : ℝ × ℝ => ((p.1 : ℂ), p.2)) (by fun_prop) fun p hp => ⟨mem_image_of_mem _ hp.1, hp.2.1, ?_⟩
    exact hp.2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  · have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hy' := mem_image_of_mem Complex.ofReal hy
    have hb := h1 _ hy' ε (hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hb1 : Metric.closedBall (y : ℂ) ε ⊆ points (ballW x (r / 2)) :=
      (Metric.closedBall_subset_closedBall (by linarith [hε.1])).trans hb
    have hq := (h3 _ hy' ε ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩).2
    -- the even field
    have k1 : ∀ᶠ n : ℕ in atTop, Tendsto (inwardTerm g' y ε n) atTop
        (𝓝 (restrictField (ballW x (r / 2)) E (circleTest (U := ballW x (r / 2)) (y : ℂ) ε n))) := by
      filter_upwards [eventually_ball hε.1 hb1] with n hn
      exact EvenField.inwardEven x (r / 2) _ g' hs (by linarith) hev H.unif hres y ε n hε.1 hn
    have k2 : ∀ᶠ n : ℕ in atTop, inwardInner g' y ε n =
        restrictField (ballW x (r / 2)) E (circleTest (U := ballW x (r / 2)) (y : ℂ) ε n) := by
      filter_upwards [k1] with n hn using scalarLimit_eq hn
    have k3 : Tendsto (inwardInner g' y ε) atTop (𝓝 (quantumCircle E (y : ℂ) ε)) :=
      hq.congr' ((circleTest_window hle E hε.1 hb).symm.trans (k2.mono fun n hn => hn.symm))
    have k4 : inwardAverage g' y ε = quantumCircle E (y : ℂ) ε := scalarLimit_eq k3
    have k5 : InwardConverges g' y ε := by
      refine ⟨?_, by rw [k4]; exact k3⟩
      filter_upwards [k1, k2] with n a b
      rw [b]; exact a
    -- the continuous function
    have k6 := StripSum.strip_add hvc hε1 k5
    rw [hgg, k4] at k6
    exact k6

end MoT.Weld.Edge
