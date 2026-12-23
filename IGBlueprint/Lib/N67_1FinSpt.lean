import IGBlueprint.Lib.N67_1FinDat
import IGBlueprint.Lib.N67_1FinTsp
import IGBlueprint.Lib.N67_1FinUnq
import IGBlueprint.Lib.N59_1FinTrkLin

/-!
# Node 67.1: a common real point of two walks in exchanged planes

`landsX`, `accX`: the way of arrival is the same in both planes. `line_ex`: segments of the real line are exchanged.

-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N33_1Fin (exchange_pt)
open IGBlueprint.Lib.N65_4Fin (Spot turnAngle)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest diskCodeValid ChartCodeGood openingWord)

variable {A B D : Curve} {a b t v x y : ℝ}

theorem ex_ex' (B : Curve) : (B.map exchange).map exchange = B := by
  rw [map_map' ex_cont.continuousOn ex_cont.continuousOn, show exchange ∘ exchange = tr 0 by
    funext x; rw [tr_id]; exact N3_2.exchange_exchange x]
  exact map_id' B

theorem MeetX.symm (h : MeetX A B t v) : MeetX B A v t := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  exact ⟨b, hb, a, ha, by rw [h, ex_ex']⟩

/-- Seen in the first plane. -/
theorem MeetX.meet {κ : ℝ → ℝ} (h : MeetX A B t v) (hκ : Xch B κ) (hB : B.Simple) (hv : v ≤ 1) : Meet A (B.map exchange) t (κ v) := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.le.trans hv⟩
  exact ⟨a, ha, κ b, ⟨(hκ.mem hb1).1, hκ.mono hb1 ⟨hb.1.trans hb.2.le, hv⟩ hb.2⟩, h.trans (hκ.part hB hb.1 hb.2 hv).symm⟩

theorem lands_ex {κ : ℝ → ℝ} (hκ : Xch B κ) (hB : B.Simple) (hv : v ∈ Icc (0 : ℝ) 1) (h : LandsAt (B.map exchange) (κ v)) : LandsAt B v := by
  obtain ⟨a, ha, h1⟩ := (landsAt_iff (ex_simple hB) (hκ.mem hv).2).1 h
  obtain ⟨a', ha', rfl⟩ := Param.surj hκ (t := a) ⟨ha.1, ha.2.le.trans (hκ.mem hv).2⟩
  refine (landsAt_iff hB hv.2).2 ⟨a', ⟨ha'.1, (hκ.mono.lt_iff_lt ha' hv).1 ha.2⟩, fun r hr => ?_⟩
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨ha'.1.trans hr.1.le, hr.2.le.trans hv.2⟩
  have h2 := h1 (κ r) ⟨hκ.mono ha' hr' hr.1, hκ.mono hr' hv hr.2⟩
  rw [hκ.run r hr'] at h2
  have h3 := ex_half h2
  rwa [N3_2.exchange_exchange] at h3

/-- **Landings correspond.** -/
theorem landsX (hA : A.Simple) (hB : B.Simple) (ht : t ≤ 1) (hv : v ∈ Icc (0 : ℝ) 1) (h : MeetX A B t v) (hl : LandsAt A t) : LandsAt B v := by
  obtain ⟨κ, hκ⟩ := exists_xch hB
  exact lands_ex hκ hB hv (lands_of_meet hA (ex_simple hB) ht (hκ.mem hv).2 (h.meet hκ hB hv.2) hl)

theorem meetX_run (h : MeetX A B t v) : A.run t = exchange (B.run v) := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  have h1 := congrArg Curve.finish h
  rw [N47_3Fin.run_part_one] at h1
  exact h1.trans ((map_ends ex_cont.continuousOn).2.trans (by rw [show (B.part b v).run 1 = B.run v from N47_3Fin.run_part_one ..]))

theorem ex_real' (hy : y ≠ 0) (h : exchange (B.run v) = realPt y) : B.run v = realPt (-y⁻¹) := by
  rw [← ex_real hy, ← h, N3_2.exchange_exchange]

/-- **Close common landings** when real points accumulate. -/
theorem accX_common (hA : A.Simple) (hB : B.Simple) (ht : t ≤ 1) (hv : v ∈ Ioc (0 : ℝ) 1) (h : MeetX A B t v) (hy : A.run t = realPt y) (hy0 : y ≠ 0)
    (hl : AccAt A t) : ∀ a₀ < t, ∀ b₀ < v, ∃ u ∈ Ioo a₀ t, ∃ e ∈ Ioo b₀ v, 0 < e ∧ A.part u t = (B.part e v).map exchange ∧ LandsAt A u ∧
      LandsAt B e ∧ ∃ x : ℝ, x ≠ 0 ∧ A.run u = realPt x ∧ B.run e = realPt (-x⁻¹) := by
  intro a₀ ha₀ b₀ hb₀
  obtain ⟨κ, hκ⟩ := exists_xch hB
  have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
  have h1 : ∀ᶠ s in 𝓝 t, A.run s ≠ pt 0 := (N17_2Window.continuous_run A).continuousAt.eventually_ne (by
    rw [hy]; intro h; exact hy0 (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h)))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hb₁ : max b₀ 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, (max_lt hb₀ hv.1).le.trans hv.2⟩
  obtain ⟨u, hu, e', he', -, he0, h3, -, h4, h5, x, hx⟩ := acc_of_meet hA (ex_simple hB) ht (hκ.mem hv1).2 (h.meet hκ hB hv.2) hl (max a₀ (t - δ))
    (max_lt ha₀ (by linarith)) (κ (max b₀ 0)) (hκ.mono hb₁ hv1 (max_lt hb₀ hv.1))
  obtain ⟨e, he, rfl⟩ := Param.surj hκ (t := e') ⟨he0.le, he'.2.le.trans (hκ.mem hv1).2⟩
  have g1 : max b₀ 0 < e := (hκ.mono.lt_iff_lt hb₁ he).1 he'.1
  have g2 : e < v := (hκ.mono.lt_iff_lt he hv1).1 he'.2
  have g3 := (arc_run h3).1
  rw [hκ.run e he] at g3
  have hx0 : x ≠ 0 := fun h0 => h2 u (by
    rw [mem_ball, Real.dist_eq, abs_lt]; have := (le_max_right a₀ (t - δ)).trans_lt hu.1; constructor <;> linarith [hu.2]) (by rw [hx, h0]; rfl)
  exact ⟨u, ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩, e, ⟨(le_max_left _ _).trans_lt g1, g2⟩, (le_max_right _ _).trans_lt g1,
    h3.trans (hκ.part hB he.1 g2 hv.2), h4, lands_ex hκ hB he h5, x, hx0, hx, ex_real' hx0 (g3.symm.trans hx)⟩

theorem accX (hA : A.Simple) (hB : B.Simple) (ht : t ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) (h : MeetX A B t v) (hy : A.run t = realPt y) (hy0 : y ≠ 0)
    (hl : AccAt A t) : AccAt B v := fun b₀ hb₀ => by
  obtain ⟨-, -, e, he, -, -, -, h1, x, -, -, h2⟩ := accX_common hA hB ht.2 hv h hy hy0 hl 0 ht.1 b₀ hb₀
  exact ⟨e, he, h1, _, h2⟩

/-- **Segments of the real line are exchanged.** -/
theorem line_ex (h : x ≠ y) (hp : 0 < x * y) : linePiece y x = (linePiece (-y⁻¹) (-x⁻¹)).map exchange := by
  have hx0 : x ≠ 0 := fun h => by rw [h, zero_mul] at hp; exact lt_irrefl _ hp
  have hy0 : y ≠ 0 := fun h => by rw [h, mul_zero] at hp; exact lt_irrefl _ hp
  have hne : -y⁻¹ ≠ -x⁻¹ := fun e => h (inv_injective (neg_injective e)).symm
  obtain ⟨s1, b1⟩ := line_simple h.symm
  obtain ⟨s2, b2⟩ := line_simple hne
  -- the images of points between `x` and `y`
  have key : ∀ {x y : ℝ}, 0 < x * y → ∀ z ∈ uIcc y x, 0 < z * y ∧ -z⁻¹ ∈ uIcc (-y⁻¹) (-x⁻¹) := by
    intro x y hp z hz
    have hx0 : x ≠ 0 := fun h => by rw [h, zero_mul] at hp; exact lt_irrefl _ hp
    have hy0 : y ≠ 0 := fun h => by rw [h, mul_zero] at hp; exact lt_irrefl _ hp
    rcases hy0.lt_or_gt with h1 | h1
    · have h2 : x < 0 := by nlinarith
      have h3 : z < 0 := hz.2.trans_lt (max_lt h1 h2)
      refine ⟨by nlinarith, ?_⟩
      rcases le_total y x with h4 | h4
      · rw [uIcc_of_le h4] at hz
        have g1 := (inv_le_inv_of_neg h2 h3).2 hz.2
        have g2 := (inv_le_inv_of_neg h3 h1).2 hz.1
        exact Icc_subset_uIcc ⟨by linarith, by linarith⟩
      · rw [uIcc_of_ge h4] at hz
        have g1 := (inv_le_inv_of_neg h1 h3).2 hz.2
        have g2 := (inv_le_inv_of_neg h3 h2).2 hz.1
        exact Icc_subset_uIcc' ⟨by linarith, by linarith⟩
    · have h2 : 0 < x := by nlinarith
      have h3 : 0 < z := (lt_min h1 h2).trans_le hz.1
      refine ⟨by nlinarith, ?_⟩
      rcases le_total y x with h4 | h4
      · rw [uIcc_of_le h4] at hz
        have g1 := (inv_le_inv₀ h2 h3).2 hz.2
        have g2 := (inv_le_inv₀ h3 h1).2 hz.1
        exact Icc_subset_uIcc ⟨by linarith, by linarith⟩
      · rw [uIcc_of_ge h4] at hz
        have g1 := (inv_le_inv₀ h1 h3).2 hz.2
        have g2 := (inv_le_inv₀ h3 h2).2 hz.1
        exact Icc_subset_uIcc' ⟨by linarith, by linarith⟩
  refine N44_1Fin.BacAux.simple_same s1 (ex_simple s2) ?_ ?_
  · rw [ex_trace, N62_7Fin.Slit.line_trace, N62_7Fin.Slit.line_trace, image_image]
    ext p; constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := key hp z hz
      have hz0 : z ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact lt_irrefl _ h1
      refine ⟨_, h2, ?_⟩
      show exchange (realPt _) = _
      rw [ex_real (neg_ne_zero.2 (inv_ne_zero hz0)), neg_inv_inv]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := key (x := -x⁻¹) (y := -y⁻¹) (by rw [neg_mul_neg, ← mul_inv]; exact inv_pos.2 hp) z hz
      have hz0 : z ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact lt_irrefl _ h1
      rw [neg_inv_inv, neg_inv_inv] at h2
      exact ⟨_, h2, (ex_real hz0).symm⟩
  · refine b1.trans (Eq.trans ?_ (map_ends ex_cont.continuousOn).1.symm)
    rw [show (linePiece (-y⁻¹) (-x⁻¹)).run 0 = _ from b2, ex_real (neg_ne_zero.2 (inv_ne_zero hy0)), neg_inv_inv]

end IGBlueprint.Lib.N67_1Fin
