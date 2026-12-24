import IGBlueprint.Lib.N14_1FinTrcRomGen
import IGBlueprint.Lib.N14_1FinTrcRinRay

/-!
# Node 14.1, room at a tip: the right curve at `v`

`roomVRS : RoomVRS`. The scene is a rectangle in the logarithmic coordinate around the ray at the angle `θ`; the arc is a vertical segment in front of the tip
and a horizontal segment down to the level `-21 a / 8`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint.Lib.N10_7Fin (eA)
open IGBlueprint.Lib.N14_1FinTrcCor (JArc jarc_seg)
open IGBlueprint.Lib.N14_1FinTrcRin (log_eq)
open QuantumZipper (H)

attribute [-instance] curveTopology

/-- The width of the slab. -/
theorem wide_of {w : ℝ} (h : 2 + 100 * |eA| ≤ w) : 1 < w ∧ eA / (w - 1) ≤ 1 / 100 := by
  have h1 := abs_nonneg eA
  have h2 := le_abs_self eA
  refine ⟨by linarith, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- An open rectangle in the logarithmic coordinate. -/
theorem exp_open {R : Set ℂ} (hR : IsOpen R) (h : ∀ ζ ∈ R, 0 < ζ.im ∧ ζ.im < π) : IsOpen (Complex.exp '' R) :=
  N14_1FinTrcInn.open_image hR Complex.continuous_exp.continuousOn fun z hz w hw e =>
    log_eq (h z hz).1 (h z hz).2 (h w hw).1 (h w hw).2 (congrArg pt e)

theorem exp_H {ζ : ℂ} (h : 0 < ζ.im ∧ ζ.im < π) : Complex.exp ζ ∈ H := by
  show 0 < (Complex.exp ζ).im
  rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)

theorem hzr (h φ : ℝ) : hz .right h φ = Complex.exp ⟨h, φ⟩ := rfl

theorem ray_F (θ : ℝ) (z : ℂ) : (rayBox θ).F z = logPoint ⟨θ / 32 * z.re, θ / 32 * z.im + θ⟩ := by
  show logPoint _ = _; rw [ray_arg]

theorem ray_bF (θ : ℝ) (z : ℂ) : bF (rayBox θ) z = Complex.exp ⟨θ / 32 * z.re, θ / 32 * z.im + θ⟩ := by
  show value _ = _; rw [ray_F]; rfl

theorem roomVRS : RoomVRS := by
  refine ⟨8 + 400 * |eA|, by linarith [abs_nonneg eA], fun a ha θ hθ hθ' e γ _ G _ => ⟨1, one_pos, fun σ _ _ => ?_⟩⟩
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have ha8 : 8 ≤ a := by linarith [abs_nonneg eA]
  have hE : (rayBox θ).valid := rayBox_valid hθ hθ'
  -- the points of the box
  have hbx : ∀ z ∈ EndBox.frame, 7 * θ / 8 ≤ θ / 32 * z.im + θ ∧ θ / 32 * z.im + θ ≤ 9 * θ / 8 ∧ |θ / 32 * z.re| ≤ 5 * θ / 32 := fun z hz => by
    have h1 := abs_le.1 hz.2
    exact ⟨by nlinarith [h1.1], by nlinarith [h1.2], abs_le.2 ⟨by nlinarith [hz.1.1], by nlinarith [hz.1.2]⟩⟩
  set R : Set ℂ := Ioo (-(3 * a)) 0 ×ℂ Ioo (7 * θ / 8) (9 * θ / 8)
  have hRi : ∀ ζ ∈ R, 0 < ζ.im ∧ ζ.im < π := fun ζ hζ => ⟨by linarith [hζ.2.1], by linarith [hζ.2.2]⟩
  have hRo : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨s₁, s1, s2, s3, hcore⟩ := core (α := 1 / 4) (β := 3 / 8) (s₀ := 1 / 2) (bF_cont hE) (bF_inj hE)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ (by norm_num)
  set ℓ : ℝ := θ / 32 * -s₁
  have hθs := mul_pos hθ s1
  have l1 : ℓ < 0 := by show θ / 32 * -s₁ < 0; linarith
  have l2 : -1 < ℓ := by show -1 < θ / 32 * -s₁; nlinarith
  set φ : ℝ := θ / 32 * (1 / 2) + θ
  have hsub : segment ℝ (⟨-s₁, -(1 / 2)⟩ : ℂ) ⟨-s₁, 1 / 2⟩ ⊆ {z | z.re = -s₁ ∧ z.im ∈ Icc (-(1 / 2)) (1 / 2)} := by
    refine Convex.segment_subset ?_ ⟨rfl, by norm_num, by norm_num⟩ ⟨rfl, by norm_num, by norm_num⟩
    have : {z : ℂ | z.re = -s₁ ∧ z.im ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} = {-s₁} ×ℂ Icc (-(1 / 2)) (1 / 2) := rfl
    rw [this]; exact cvx (convex_singleton _) (convex_Icc _ _)
  have hsf : ∀ z ∈ segment ℝ (⟨-s₁, -(1 / 2)⟩ : ℂ) ⟨-s₁, 1 / 2⟩, z ∈ fr := fun z hz => by
    obtain ⟨h1, h2⟩ := hsub hz
    exact ⟨⟨by linarith, by linarith⟩, by linarith [h2.1], by linarith [h2.2]⟩
  have hL : JArc (bF (rayBox θ) '' segment ℝ (⟨-s₁, -(1 / 2)⟩ : ℂ) ⟨-s₁, 1 / 2⟩) (bF (rayBox θ) ⟨-s₁, -(1 / 2)⟩) (hz .right ℓ φ) := by
    have := (jarc_seg (⟨-s₁, -(1 / 2)⟩ : ℂ) ⟨-s₁, 1 / 2⟩).image ((bF_cont hE).mono hsf) ((bF_inj hE).mono hsf)
    rwa [ray_bF θ ⟨-s₁, 1 / 2⟩] at this
  have a1 : bF (rayBox θ) '' segment ℝ (⟨-s₁, -(1 / 2)⟩ : ℂ) ⟨-s₁, 1 / 2⟩ ⊆ Complex.exp '' R := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hsub hz
    rw [ray_bF]
    refine ⟨_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
    · show -(3 * a) < θ / 32 * z.re; rw [h1]; have h4 : θ / 32 * -s₁ = ℓ := rfl; linarith
    · show θ / 32 * z.re < 0; rw [h1]; exact l1
    · show 7 * θ / 8 < θ / 32 * z.im + θ; nlinarith
    · show θ / 32 * z.im + θ < 9 * θ / 8; nlinarith
  have a2 : ∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2), bF (rayBox θ) ⟨-s₁, y⟩ ∈ bF (rayBox θ) '' segment ℝ (⟨-s₁, -(1 / 2)⟩ : ℂ) ⟨-s₁, 1 / 2⟩ := by
    intro y hy
    refine ⟨⟨-s₁, y⟩, ?_, rfl⟩
    rw [segment_eq_image']
    refine ⟨y + 1 / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, Complex.ext ?_ ?_⟩
    · simp
    · simp; ring
  have a3 : ∀ z ∈ bF (rayBox θ) '' segment ℝ (⟨-s₁, -(1 / 2)⟩ : ℂ) ⟨-s₁, 1 / 2⟩, Real.exp ℓ ≤ ‖z‖ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [ray_bF, Complex.norm_exp, Real.exp_le_exp]
    show ℓ ≤ θ / 32 * z.re; rw [(hsub hz).1]
  have a4 : ∀ r ∈ Icc (0 : ℝ) 1, lgs .right ℓ φ (-(21 * a / 8)) φ r ∈ Complex.exp '' R := by
    intro r hr
    refine ⟨⟨ℓ + r * (-(21 * a / 8) - ℓ), φ + r * (φ - φ)⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
    · show -(3 * a) < ℓ + r * (-(21 * a / 8) - ℓ); nlinarith [hr.1, hr.2]
    · show ℓ + r * (-(21 * a / 8) - ℓ) < 0; nlinarith [hr.1, hr.2]
    · show 7 * θ / 8 < φ + r * (φ - φ); rw [sub_self, mul_zero, add_zero]; show _ < θ / 32 * (1 / 2) + θ; linarith
    · show φ + r * (φ - φ) < 9 * θ / 8; rw [sub_self, mul_zero, add_zero]; show θ / 32 * (1 / 2) + θ < _; linarith
  have a5 : ∀ z : ℂ, -(1 / 2) < z.re → z.re < 0 → |z.im| < 3 / 4 → Real.exp (-(19 * a / 8)) ≤ ‖bF (rayBox θ) z‖ := by
    intro z h1 h2 h3
    rw [ray_bF, Complex.norm_exp, Real.exp_le_exp]
    show -(19 * a / 8) ≤ θ / 32 * z.re; nlinarith
  obtain ⟨O, N, A, K, hO, hN, hA⟩ := mkScn (σ := .right) (α := 1 / 4) (β := 3 / 8) (s₀ := 1 / 2) (s₁ := s₁) (h₂ := -(19 * a / 8)) (h₃ := -(21 * a / 8))
    (φ₁ := 3 * θ / 2) (φ₃ := φ) (b := 9 * a / 4) (W := Complex.exp '' R) (bF_cont hE) (bF_inj hE) (bF_up hE)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ ⟨s1, s2⟩ (by norm_num) (exp_open hRo hRi)
    (by rintro _ ⟨ζ, hζ, rfl⟩; exact exp_H (hRi ζ hζ)) hL a1 a2 a3 ⟨by positivity, by show θ / 32 * (1 / 2) + θ < _; linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (wide_of (by linarith)) a4 a5
  obtain ⟨δ, ρ, M, d1, d2, d3, hgot⟩ := hcore _ _ _ _ _ _ _ _ K
  refine room_of (a := a) (S := nearRay θ) ?_ K (by norm_num) hO hN hA d1 d2 d3 hgot
  refine ⟨hE, ?_, ?_, ?_, by linarith, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := interior_subset hp
    obtain ⟨b1, b2, -⟩ := hbx z hz.1
    show (rayBox θ).F z ∈ _
    have h2 := abs_le.1 hz.2.2.2
    rw [ray_F]
    refine ⟨.inr ⟨_, ⟨?_, ?_⟩, rfl⟩, _, ⟨?_, ?_⟩, rfl⟩
    · show θ / 32 * z.re < θ / 64; nlinarith [hz.2.2.1]
    · show |θ / 32 * z.im + θ - θ| < θ / 8; rw [add_sub_cancel_right]; exact abs_lt.2 ⟨by nlinarith [h2.1], by nlinarith [h2.2]⟩
    · show 0 < θ / 32 * z.im + θ; linarith
    · show θ / 32 * z.im + θ < 5 * θ / 4; linarith
  · rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hζ
    refine ⟨.inr ⟨ζ, ⟨by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩, rfl⟩, ⟨ζ, ⟨by linarith, by linarith⟩, rfl⟩, ?_, ?_⟩
    · rintro ⟨w, hw, e⟩
      obtain ⟨b1, b2, -⟩ := hbx w hw.1
      rw [show (rayT a θ).E.F w = _ from ray_F θ w] at e
      have := congrArg Complex.re (log_eq (by show 0 < θ / 32 * w.im + θ; linarith) (by show θ / 32 * w.im + θ < π; linarith) (by linarith) (by linarith) e)
      have h3 : θ / 32 * w.re = ζ.re := this
      have : 0 ≤ θ / 32 * w.re := mul_nonneg (by positivity) hw.2
      linarith
    · rintro (h | ⟨ζ', ⟨h1, h2⟩, e⟩)
      · have := (N14_1FinOvl.high_log _ _).1 (show high (3 * a / 2) (logPoint ζ) from h); linarith
      · have h2 := abs_lt.1 h2
        rw [log_eq (by linarith) (by linarith) (by linarith) (by linarith) e] at h1; linarith
  · rintro p (h | h) hl
    · rcases h with h | ⟨ζ', ⟨h1, h2⟩, rfl⟩
      · exact N10_8Fin.high_not_low (N10_8Fin.high_mono (by linarith) h) hl
      · have := (N14_1FinOvl.low_log _ _).1 hl; linarith
    · obtain ⟨w, hw, rfl⟩ := h
      rw [show (rayT a θ).E.F w = _ from ray_F θ w, N14_1FinOvl.low_log] at hl
      have h3 : θ / 32 * w.re < -(19 * a / 8) := hl
      have := (abs_le.1 (hbx w hw).2.2).1
      nlinarith
  · intro X _ _ hV
    refine disjoint_right.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨b1, b2, b3⟩ := hbx w hw
    rw [show (rayT a θ).E.F w = _ from ray_F θ w]
    exact hV _ (by show 0 ≤ θ / 32 * w.im + θ; linarith) (by show θ / 32 * w.im + θ ≤ _; linarith) (b3.trans (by linarith))
  · rintro X _ _ hV _ ⟨ζ, ⟨⟨c1, c2⟩, c3, c4⟩, rfl⟩
    exact hV ζ (by linarith) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
  · intro X _ _ hV h ψ h1 h2 h3
    have h1 := abs_lt.1 h1
    exact hV ⟨h, ψ⟩ h2 h3.le (abs_le.2 ⟨by show -(3 * a) ≤ h; linarith [h1.1], by show h ≤ 3 * a; linarith [h1.2]⟩)

/-- The statement without the angles. -/
theorem roomV_of {s : Side} {P Q : Tst} {V : Curve → Prop} {a b : ℝ} {S : Region} (h : RomVS s P Q V a b S) : RomV s P Q V a b := by
  obtain ⟨T, δ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨T, δ, h1, h2, h3, fun c hc => by
    obtain ⟨t, ht, a1, a2⟩ := h4 c hc
    exact ⟨t, ht, a1, fun u hu => ⟨(a2 u hu).1, (a2 u hu).2.2⟩⟩, h5⟩

theorem uniR_mono {F G : (a θ : ℝ) → Curve → EndBox → (σ : ℝ) → Prop} (h : ∀ a θ Γ E σ, F a θ Γ E σ → G a θ Γ E σ) (hF : UniR F) : UniR G := by
  obtain ⟨a₀, h1, hF⟩ := hF
  refine ⟨a₀, h1, fun a ha θ h0 h2 e γ hγ E hE => ?_⟩
  obtain ⟨σ₀, h3, hF⟩ := hF a ha θ h0 h2 e γ hγ E hE
  exact ⟨σ₀, h3, fun σ s1 s2 => h _ _ _ _ _ (hF σ s1 s2)⟩

/-- **Room for the right curve at `v`.** -/
theorem roomVR : RoomVR := uniR_mono (fun _ _ _ _ _ => roomV_of) roomVRS

end IGBlueprint.Lib.N14_1FinTrcRom
