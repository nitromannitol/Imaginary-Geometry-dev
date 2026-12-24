import IGBlueprint.Lib.N79_1PosInsStr
import IGBlueprint.Lib.N79_1PosInsDsk
import IGBlueprint.Lib.N63_1FinFix
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N11_1FinNor

/-!
# `InsideStep`: a chord in a window is locally a disc ray of the field of the window

`Cov`: near each interior time the curve is a piece of a disc ray of the field, in a disc as small as we like. `ae_cover`: this holds for
the image of the reference chord under a chart of the window, for the field of the window which the chart makes. The window is arbitrary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.N28_2Fin (measurable_moveField around_maps)

/-- Near each interior time in the window `W` the curve is a piece of a disc ray of the field `h`. -/
def Cov (q : ℝ) (W : Window) (z : ℕ → ℂ) (h : Fld W) (K : Curve) : Prop :=
  ∀ s₀ ∈ Ioo (0:ℝ) 1, ∀ D : Set ℂ, IsOpen D → D ⊆ points W → ∀ w ∈ D, K.run s₀ = pt w →
    ∃ (i : ℕ) (c : ℂ) (δ η ε : ℚ), ratPoint c ∧ z i ∈ ball c (δ:ℝ) ∧ (δ:ℝ) < η ∧ (η:ℝ) < ε ∧ closedBall c (ε:ℝ) ⊆ D ∧
      ∃ x y : ℝ, 0 ≤ x ∧ x < s₀ ∧ s₀ < y ∧ y ≤ 1 ∧ (K.part x y).subarc (discRay q c (z i) δ η ε h)

theorem exists_disc {D : Set ℂ} (hD : IsOpen D) {w : ℂ} (hw : w ∈ D) :
    ∃ (c : ℂ) (δ η ε : ℚ), ratPoint c ∧ w ∈ ball c (δ:ℝ) ∧ (δ:ℝ) < η ∧ (η:ℝ) < ε ∧ closedBall c (ε:ℝ) ⊆ D := by
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD w hw
  obtain ⟨ε, he0, her⟩ := exists_rat_btwn (show (0:ℝ) < r / 2 by linarith)
  have he0' : (0:ℚ) < ε := by exact_mod_cast he0
  obtain ⟨x, hx⟩ := exists_rat_btwn (show w.re - ε / 6 < w.re by linarith)
  obtain ⟨y, hy⟩ := exists_rat_btwn (show w.im - ε / 6 < w.im by linarith)
  set c : ℂ := (x : ℂ) + (y : ℂ) * Complex.I with hc
  have hre : (w - c).re = w.re - x := by simp [hc]
  have him : (w - c).im = w.im - y := by simp [hc]
  have hd : ‖w - c‖ < ε / 3 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [hre, him, abs_of_pos (by linarith [hx.2]), abs_of_pos (by linarith [hy.2])]
    linarith [hx.1, hy.1]
  refine ⟨c, ε / 3, ε / 2, ε, ⟨x, y, rfl⟩, ?_, ?_, ?_, fun v hv => hrD ?_⟩
  · rw [mem_ball_iff_norm]; push_cast; exact hd
  · push_cast; linarith
  · push_cast; linarith
  · rw [mem_ball_iff_norm]
    rw [mem_closedBall_iff_norm] at hv
    have h1 : ‖v - w‖ ≤ ‖v - c‖ + ‖w - c‖ := by
      rw [show v - w = (v - c) - (w - c) by ring]; exact norm_sub_le _ _
    linarith

/-- A ray read from the field is a sample for each variable with the law of the field. -/
theorem sample_of {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Window} (hW : W ≠ ⊤) {m : ℂ → ℝ} {p : Seed} {z : ℂ} {θ : ℝ}
    {F : Fld W → Ray} (hF : Measurable F) (hs : RaySample (.proper W m) p (gffLaw W m) z θ id F) {h : Ω → Fld W}
    (hh : HasLawOn P h (gffLaw W m)) : RaySample (.proper W m) p P z θ h fun x => F (h x) := by
  have h1 := sample_proper hW hs
  refine ⟨hs.1, hF.comp_aemeasurable hh.1, ?_⟩
  have h2 : HasLawOn P (fun x => (F (h x), moveField (around W z) z (θ * p.σ) (h x)))
      (maximal p (around W z) fun w => m (w + z) + θ * p.σ) := by
    have hm : Measurable fun g : Fld W => (F g, moveField (around W z) z (θ * p.σ) g) :=
      hF.prodMk (measurable_moveField around_maps)
    refine ⟨hm.comp_aemeasurable hh.1, ?_⟩
    rw [← h1.2, ← hh.2]
    exact (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hh.1).symm
  exact (ite_eq_right (show (Background.proper W m).U ≠ ⊤ from hW)).symm ▸ h2

theorem geometry_start {U : Window} {z : ℂ} {γ : Ray} {p : Seed} (hr : Rg p (around U z) γ) (n : ℕ) :
    (Ray.geometry U z γ n).run 0 = pt z := by
  obtain ⟨a1, a2⟩ := trk_level hr z (n := n) le_rfl
  have e1 : Ray.geometry U z γ n = a1.crv := a2
  rw [e1]
  show (Curve.ofRaw a1.raw).start = _
  rw [N4_3Rep.start_ofRaw, ← a1.at_zero]
  unfold ex
  rw [projIcc_left]; rfl

/-- **The deterministic part.** -/
theorem cov_of {k : ℝ} {W : Window} {f : SphereMap} {G : ℂ → ℂ} {arg : ℂ → ℝ} (C : Conf hWin W (localCoord f) G arg)
    (hfc : ContinuousOn f (closure half)) (hfH : ∀ x ∈ H, f (pt x) = pt (localCoord f x)) {a : Stage} (hg : a.generated)
    (hinj : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) {z : ℕ → ℂ} {γ : ℕ → Ray} (hpc : a.interiorPieces f (geometries W z γ))
    (hrg : ∀ i, Rg (.flow k 0 0) (around W (z i)) (γ i)) {h : Fld W}
    (hrd : ∀ (i : ℕ) (c : ℂ) (δ η ε : ℚ), ratPoint c → z i ∈ ball c (δ:ℝ) → (δ:ℝ) < η → (η:ℝ) < ε → closedBall c (ε:ℝ) ⊆ points W →
      Reads W (z i) (γ i) (win (ball c (δ:ℝ))) (discRay k c (z i) δ η ε h)) (hK : (a.path.map f).Simple) :
    Cov k W z h (a.path.map f) := by
  intro s₀ hs D hD hDW w hw e
  obtain ⟨c, δ, η, ε, hc, hwc, h1, h2, h3⟩ := exists_disc hD hw
  have hfi : InjOn f half := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hfH x hx, hfH y hy] at h
    exact congrArg pt (C.bij.injOn hx hy (OnePoint.coe_injective h))
  have hηc : ∀ t, pt (a.η t) ∈ closure half := fun t => N8_4Fin.half_pt.2 (N4_6PathTip.eta_mem_Hbar hg t)
  have hback : ∀ t : ℝ≥0, f (pt (a.η t)) ∈ f '' half → a.η t ∈ H := fun t ht => by
    obtain ⟨x, hx, h4⟩ := N63_1Fin.back_half C hfc hfH (hηc t) ht
    rw [← OnePoint.coe_injective h4]; exact hx
  have hin : (a.path.map f).run s₀ ∈ f '' half := by
    obtain ⟨x, hx, h4⟩ := C.bij.surjOn (hDW hw)
    exact ⟨pt x, ⟨x, hx, rfl⟩, by rw [hfH x hx, h4, e]⟩
  obtain ⟨i, n, x, y, b1, b2, b3, b4, q, q', b5, b6, b7, b8, b9⟩ := loc_path hg hinj hfc hfi hpc hback hK hs hin
    (D := pt '' ball c (δ:ℝ)) (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball) (e ▸ ⟨w, hwc, rfl⟩)
  have hzi : z i ∈ ball c (δ:ℝ) := by
    obtain ⟨v, hv, h4⟩ := b9 ⟨0, ⟨le_rfl, b5.trans b6⟩, geometry_start (hrg i) n⟩
    rw [← OnePoint.coe_injective h4]; exact hv
  refine ⟨i, c, δ, η, ε, hc, hzi, h1, h2, h3, x, y, b1, b2, b3, b4, ?_⟩
  rw [← b8]
  refine piece_disc (hrg i) (hrd i c δ η ε hc hzi h1 h2 (h3.trans hDW)) b5 b6 b7 ?_
  unfold onSphere
  rw [N79_1.points_disc]; exact b9

end IGBlueprint.Lib.N79_1Pos
