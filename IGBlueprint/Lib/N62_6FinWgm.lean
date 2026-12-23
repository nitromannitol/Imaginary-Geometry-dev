import IGBlueprint.Lib.N62_6FinChe
import IGBlueprint.Lib.N62_6FinFow
import IGBlueprint.Lib.N62_6FinEvt
import IGBlueprint.Lib.N62_6FinArc

/-!
# Node 62.6: the frame map with the corner at infinity

`westT`: the frame map on the sphere, continuous also at the pole, which it carries to the landing point. `westT_facts`: it is continuous and injective outside a disk.
`westT_val`: its values. `adm_all`: the condition `Adm` holds at all points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {h g : HField} {i : Idx} {R' ε : ℝ}

/-- The frame map on the sphere. -/
def westT (a : Arrival) : SphereMap := a.place .right ∘ translate (-a.width) ∘ exchange

/-- The outside of a disk in the closed half-plane, with the pole. -/
def shutP (R' : ℝ) : Set Sph := insert pole (shut (outer R'))

theorem place_shift (a : Arrival) (q : Sph) : a.place .right (translate (-a.width) q) = a.stem.hydroChart (translate (a.port .left) q) := by
  show a.stem.hydroChart (translate (a.port .right) (translate (-a.width) q)) = _
  congr 1
  induction q using OnePoint.rec with
  | infty => rfl
  | coe u =>
    show pt (u + (-a.width : ℂ) + (a.port .right : ℂ)) = pt (u + (a.port .left : ℂ))
    congr 1
    have : (a.port .right : ℂ) = (a.port .left : ℂ) + (a.width : ℂ) := by
      rw [← Complex.ofReal_add]; congr 1
      show a.corners.2 = a.corners.1 + (a.corners.2 - a.corners.1); ring
    rw [this]; ring

theorem westT_pt (a : Arrival) {w : ℂ} (hw : w ≠ 0) : westT a (pt w) = westΨ a (pt w) := by
  show a.place .right (translate (-a.width) (exchange (pt w))) = _
  rw [place_shift, N33_1Fin.exchange_pt hw]
  show a.stem.hydroChart (pt (-w⁻¹ + (a.port .left : ℂ))) = a.stem.hydroChart (pt ((a.port .left : ℂ) - w⁻¹))
  rw [neg_add_eq_sub]

/-- **The frame map is continuous and injective outside a disk, and at the pole.** -/
theorem westT_facts (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G) (hR0 : 0 < R') (h1R : 1 / R' ≤ (⟨k,θ,d,z,h⟩ : Arrival).seam - (⟨k,θ,d,z,h⟩ : Arrival).port .left) :
    let a : Arrival := ⟨k,θ,d,z,h⟩
    ContinuousOn (westT a) (shutP R') ∧ InjOn (westT a) (shutP R') ∧ westT a pole = realPt a.x ∧
      ∀ K ⊆ closure half, (∀ q ∈ K, ∃ u : ℂ, ‖u‖ < 1 / R' ∧ q = pt u) →
        ContinuousOn (a.place .right ∘ translate (-a.width)) K ∧ InjOn (a.place .right ∘ translate (-a.width)) K := by
  intro a
  have S : Slit a.stem a.z a.x a.port a.seam := (hR.known h hh).slit
  obtain ⟨f1, -, f3, f4⟩ := N62_7Fin.place_facts (a := a) S .right
  have hwid : a.width = a.port .right - a.port .left := rfl
  have hup : ∀ q ∈ closure half, translate (-a.width : ℂ) q ∈ closure half := fun q hq => by
    have := trn_up (-a.width) hq
    rwa [Complex.ofReal_neg] at this
  have key : ∀ K ⊆ closure half, (∀ q ∈ K, ∃ u : ℂ, ‖u‖ < 1 / R' ∧ q = pt u) →
      ContinuousOn (a.place .right ∘ translate (-a.width)) K ∧ InjOn (a.place .right ∘ translate (-a.width)) K := fun K hK hKu => by
    refine ⟨f1.comp (N5_2.continuous_translate _).continuousOn fun q hq => hup q (hK hq), ?_⟩
    have hre : ∀ q ∈ K, ∀ y : ℝ, translate (-a.width : ℂ) q = realPt y → |y + a.width| < 1 / R' := fun q hq y e => by
      obtain ⟨u, hu, rfl⟩ := hKu q hq
      have h1 : u + (-a.width : ℂ) = (y:ℂ) := OnePoint.coe_injective e
      have h2 : u = ((y + a.width : ℝ) : ℂ) := by push_cast; rw [← h1]; ring
      rwa [h2, Complex.norm_real, Real.norm_eq_abs] at hu
    have h3 := f4 (translate (-a.width : ℂ) '' K) (by rintro _ ⟨q, hq, rfl⟩; exact hup q (hK hq)) (fun y hy ⟨q, hq, e⟩ => by
      have h1 := (abs_lt.1 (hre q hq y e)).2
      have h2 : (1:ℝ) * (a.seam - a.port .right) ≤ y := hy.1
      linarith) (.inl fun ⟨q, hq, e⟩ => by
      have h1 := (abs_lt.1 (hre q hq 0 (by rw [e]; show pt 0 = pt _; rw [Complex.ofReal_zero]))).2
      have h2 := S.mid.2
      linarith)
    exact h3.comp (N5_2L.translate_injective _).injOn (mapsTo_image _ _)
  have hex : ∀ q ∈ shutP R', exchange q ∈ closure half ∧ ∃ u : ℂ, ‖u‖ < 1 / R' ∧ exchange q = pt u := fun q hq => by
    rcases hq with rfl | ⟨w, ⟨hw1, hw2⟩, rfl⟩
    · rw [N33_1Fin.exchange_pole]
      exact ⟨N10_8Fin.mem_closed.2 (by simp), 0, by rw [norm_zero]; positivity, rfl⟩
    · have h2 : R' < ‖w‖ := hw2
      have hw0 : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at h2; linarith
      refine ⟨N3_2.mapsTo_exchange (N10_8Fin.mem_closed.2 hw1), -w⁻¹, ?_, N33_1Fin.exchange_pt hw0⟩
      rw [norm_neg, norm_inv, one_div]; exact inv_strictAnti₀ hR0 h2
  obtain ⟨g1, g2⟩ := key (exchange '' shutP R') (by rintro _ ⟨q, hq, rfl⟩; exact (hex q hq).1) (by rintro _ ⟨q, hq, rfl⟩; exact (hex q hq).2)
  refine ⟨g1.comp N17_2Rev.continuous_exchange.continuousOn (mapsTo_image _ _), g2.comp N7_1C.exchange_injective.injOn (mapsTo_image _ _), ?_, key⟩
  show a.place .right (translate (-a.width) (exchange pole)) = _
  rw [N33_1Fin.exchange_pole, ← f3]
  show a.place .right (pt (0 + (-a.width : ℂ))) = a.place .right (pt ((-a.width : ℝ) : ℂ))
  rw [zero_add, Complex.ofReal_neg]

/-- The condition `Adm` at all points. -/
theorem adm_all (Fr : Frame k (westΨ ⟨k,θ,d,z,h⟩) (westF p (ρ h)) (westA p (ρ h)) (outer R') .right (invM k g) h) (hR : Read k θ d z G ρ p x t Z) (hh : h ∈ G)
    (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w)
    (hA : Adm Φ p x R' ε (ρ h)) {w : ℂ} (hw : 0 ≤ w.im) (hwR : R' < ‖w‖) : ‖westF p (ρ h) w - x (ρ h)‖ ≤ ε := by
  have S : Slit (⟨k,θ,d,z,h⟩ : Arrival).stem z (⟨k,θ,d,z,h⟩ : Arrival).x (⟨k,θ,d,z,h⟩ : Arrival).port (⟨k,θ,d,z,h⟩ : Arrival).seam := (hR.known h hh).slit
  have hst : (⟨k,θ,d,z,h⟩ : Arrival).stem = (ρ h).1 := congrArg Prod.fst (hR.record h hh)
  rw [hst] at S
  by_contra hn
  push Not at hn
  have hc : ContinuousWithinAt (fun u => ‖westF p (ρ h) u - x (ρ h)‖) ({z | 0 ≤ z.im} ∩ outer R') w := ((Fr.cont w ⟨hw, hwR⟩).sub continuousWithinAt_const).norm
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hc.preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hn))
  obtain ⟨δ', hδ', h2⟩ := Metric.isOpen_iff.1 (outer_open R') w hwR
  have h3 : 0 < min δ δ' / 2 := by have := lt_min hδ hδ'; linarith
  obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show w.re < w.re + min δ δ' / 2 by linarith)
  obtain ⟨b, b1, b2⟩ := exists_rat_btwn (show w.im < w.im + min δ δ' / 2 by linarith)
  set u : ℂ := ((a:ℝ):ℂ) + ((b:ℝ):ℂ) * Complex.I with hu
  have ur : u.re = a := by simp [hu]
  have ui : u.im = b := by simp [hu]
  have hd : dist u w < min δ δ' := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im, ur, ui, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  have hb : 0 ≤ (b:ℝ) := hw.trans b1.le
  have h4 : R' < ‖u‖ := h2 (mem_ball.2 (hd.trans_le (min_le_right _ _)))
  have h5 := hA a b hb h4
  have h6 : ε < ‖westF p (ρ h) u - x (ρ h)‖ := h1 ⟨mem_ball.2 (hd.trans_le (min_le_left _ _)), by show 0 ≤ u.im; rw [ui]; exact hb, h4⟩
  rw [hΦ _ _ _ _ _ S _ (by
    rw [Complex.sub_im, Complex.ofReal_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    rw [← hu, ui]; exact hb)] at h5
  exact absurd h6 (not_lt.2 h5)

end IGBlueprint.Lib.N62_6Fin
