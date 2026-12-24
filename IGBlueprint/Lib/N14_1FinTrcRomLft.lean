import IGBlueprint.Lib.N14_1FinTrcRomLfb

/-!
# Node 14.1, room at a tip: the left curve at `v`

`roomVLS : RoomVLS`. The scene is the region close to the exterior part of the model; the arc follows the model down to the level `-9 a / 8`, then a
segment in the logarithmic coordinate goes to the level `-47 a / 32`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrcFwd IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint.Lib.N10_7Fin (eA)
open IGBlueprint.Lib.N14_1FinTrcInn (sector sector_closed)
open IGBlueprint.Lib.N14_1FinTrcCor (JArc)
open QuantumZipper (H)

attribute [-instance] curveTopology

theorem cur_closed {s : Side} {X : Curve} (h : Cur s X) : X.trace ⊆ closure half := by
  cases s
  · exact h.chord.2.2
  · exact h.chord.2.2

variable {a θ σ : ℝ} {G : EndBox} {Γ γ : Curve}

/-- **The situation of the left curve.** -/
theorem lft_sit (ha : 32 < a) (hθ : 0 < θ) (hθ' : θ < π / 8) (hf : Fits a θ G Γ) (hc : Cst σ a Γ G) :
    Sit .left (rayT a θ) (lftT a σ Γ G) (fun _ => True) a (nearMod θ) (-(45 * a / 32)) (-(47 * a / 32)) (π - 3 * θ / 2) (H ∩ DL σ a θ Γ G 0) := by
  have hpi := Real.pi_pos
  have hE := hf.valid
  refine ⟨hE, fun p hp => ⟨.inr hp, ?_⟩, ?_, ?_, by linarith, ?_, ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := tipZone_area G hp
    obtain ⟨ζ, -, e, b1, b2, -⟩ := box_log hf hz
    exact ⟨ζ, ⟨by linarith, b2⟩, e.symm⟩
  · rintro z ⟨hH, hz⟩
    obtain ⟨ζ, e, b1, b2, b3⟩ := DL_log hH hz
    have b3 := abs_lt.1 b3
    refine ⟨hz.1.1, ⟨ζ, ⟨b1, b2⟩, by rw [e]; rfl⟩, fun ⟨w, hw, e'⟩ => hz.1.2.2.2 ⟨w, ⟨hw.1, hw.2⟩, e'⟩, ?_⟩
    rintro (h | h | h)
    · have h : high (3 * a) (pt z) := h
      rw [e] at h
      have := (N14_1FinOvl.high_log _ ζ).1 h; linarith
    · exact hz.1.2.2.1 (subset_closure h)
    · obtain ⟨w, hw, e'⟩ := interior_subset h
      exact hz.1.2.2.2 ⟨w, ⟨hw.1, by show (0 : ℝ) ≤ w.re; linarith [hw.2.1]⟩, e'⟩
  · rintro p (h | h) hl
    · exact hc.rcd p h (N10_8Fin.low_mono (by linarith) hl)
    · exact (hf.low h).2 (N10_8Fin.low_mono (by linarith) hl)
  · intro X hX hP _
    refine disjoint_right.2 ?_
    rintro _ ⟨w, hw, rfl⟩ h
    obtain ⟨ζ, -, e, b1, b2, b3⟩ := box_log hf hw
    have := ray_good hθ hθ' hP (ζ := ζ) (by linarith) b2.le (b3.trans_lt (by linarith)) (e ▸ h)
    linarith
  · rintro X hX hP _ z ⟨hH, hz⟩ h
    obtain ⟨ζ, e, b1, b2, b3⟩ := DL_log hH hz
    have := ray_good hθ hθ' hP (ζ := ζ) (by linarith) b2.le b3 (by rw [e] at h; exact h)
    linarith
  · intro X hX hP _ h φ h1 h2 h3 h4
    have h1 := abs_lt.1 h1
    rw [hzl] at h4
    have : π - φ < 9 * θ / 8 := ray_good hθ hθ' hP (ζ := ⟨h, π - φ⟩) (by show 0 ≤ π - φ; linarith) (by show π - φ ≤ π; linarith)
      (abs_lt.2 ⟨by show _ < h; linarith [h1.1], by show h < _; linarith [h1.2]⟩) h4
    linarith

theorem roomVLS : RoomVLS := by
  refine ⟨33 + 1600 * |eA|, by linarith [abs_nonneg eA], fun a ha θ hθ hθ' e γ hγ G hf => ?_⟩
  have hpi := Real.pi_pos
  have ha' : 33 ≤ a := by linarith [abs_nonneg eA]
  have ha0 : 0 < a := by linarith
  obtain ⟨σ₀, hσ₀, hcst⟩ := lft_cst (by linarith) hθ hθ' e hγ hf
  refine ⟨σ₀, hσ₀, fun σ i0 i1 => ?_⟩
  have hc : Cst σ a (turn e γ) G := ⟨i0, (hcst σ i0 i1).1, (hcst σ i0 i1).2.1, (hcst σ i0 i1).2.2⟩
  have hE := hf.valid
  obtain ⟨s₁, s1, s2, s3, hcore⟩ := core (α := 1 / 4) (β := 3 / 8) (s₀ := 1 / 4) (bF_cont hE) (bF_inj hE)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ (by norm_num)
  obtain ⟨L₀, p, hL, hp, hLW, hseg, hlev⟩ := lft_arc ha0 hθ hθ' hγ hf hc s1 s3
  set Γ := turn e γ
  set W : Set ℂ := H ∩ DL σ a θ Γ G 0
  have hWo : IsOpen W := N1_1.isOpen_H.inter (DL_open hE)
  -- the end of the arc
  obtain ⟨hpH, hpD⟩ := hLW hL.right
  obtain ⟨ζ, ep, b1, b2, b3⟩ := DL_log hpH hpD
  have ere : ζ.re = -(9 * a / 8) := by rw [ep, Complex.norm_exp] at hp; exact Real.exp_injective hp
  set φ : ℝ := π - ζ.im
  have hφ0 : 0 < φ := by show 0 < π - ζ.im; linarith
  have hφ1 : φ < π - 3 * θ / 2 := by show π - ζ.im < _; linarith
  have epz : p = hz .left (-(9 * a / 8)) φ := by
    rw [hzl, ep]; congr 1
    exact Complex.ext ere (by show ζ.im = π - (π - ζ.im); ring)
  rw [epz] at hL
  have a4 : ∀ r ∈ Icc (0 : ℝ) 1, lgs .left (-(9 * a / 8)) φ (-(47 * a / 32)) (π / 4) r ∈ W := by
    intro r hr
    unfold lgs
    set h : ℝ := -(9 * a / 8) + r * (-(47 * a / 32) - -(9 * a / 8))
    set ψ : ℝ := φ + r * (π / 4 - φ)
    have h1 : -(47 * a / 32) ≤ h := by show _ ≤ -(9 * a / 8) + r * _; nlinarith [hr.1, hr.2]
    have h2 : h ≤ -(9 * a / 8) := by show -(9 * a / 8) + r * _ ≤ _; nlinarith [hr.1, hr.2]
    have h3 : 0 < ψ := by show 0 < φ + r * (π / 4 - φ); nlinarith [hr.1, hr.2]
    have h4 : ψ < π - 3 * θ / 2 := by show φ + r * (π / 4 - φ) < _; nlinarith [hr.1, hr.2]
    have hlow : low (-(17 * a / 16)) (pt (hz .left h ψ)) := (hz_low _).2 (by linarith)
    have e1 : pt (hz .left h ψ) = logPoint ⟨h, π - ψ⟩ := by rw [hzl]; rfl
    refine ⟨N17_2Chart.mem_half.1 (hz_half h3 (by linarith)), ⟨.inl (.inl hlow), ?_, hc.off _ (.inr (.inr hlow)), ?_⟩, ?_⟩
    · rw [e1]; exact not_sector (by show 0 ≤ π - ψ; linarith) (by show π - ψ ≤ π; linarith) (by show _ < π - ψ; linarith)
    · rintro ⟨w, hw, e2⟩
      exact (hf.low ⟨w, hw.1, e2⟩).2 (N10_8Fin.low_mono (by linarith) hlow)
    · rw [hz_norm, Real.exp_lt_exp, Real.exp_lt_exp]; exact ⟨by linarith, by linarith⟩
  have a5 : ∀ z : ℂ, -(1 / 4) < z.re → z.re < 0 → |z.im| < 3 / 4 → Real.exp (-(45 * a / 32)) ≤ ‖bF G z‖ := by
    intro z h1 h2 h3
    obtain ⟨ξ, e1, -, -, -, h4⟩ := box_log hf (z := z) ⟨⟨by linarith, by linarith⟩, by linarith⟩
    rw [e1, Complex.norm_exp, Real.exp_le_exp]; linarith [(abs_le.1 h4).1]
  obtain ⟨O, N, A, K, hO, hN, hA⟩ := mkScn (σ := .left) (α := 1 / 4) (β := 3 / 8) (s₀ := 1 / 4) (s₁ := s₁) (h₂ := -(45 * a / 32)) (h₃ := -(47 * a / 32))
    (φ₁ := π - 3 * θ / 2) (φ₃ := π / 4) (b := 11 * a / 8) (W := W) (bF_cont hE) (bF_inj hE) (bF_up hE)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ ⟨s1, s2⟩ (by norm_num) hWo inter_subset_left hL hLW hseg hlev
    ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (wide_of (by linarith)) a4 a5
  obtain ⟨δ, ρ, M, d1, d2, d3, hgot⟩ := hcore _ _ _ _ _ _ _ _ K
  exact room_of (a := a) (S := nearMod θ) (lft_sit (by linarith) hθ hθ' hf hc) K (by norm_num) hO hN hA d1 d2 d3 hgot

/-- **Room for the left curve at `v`.** -/
theorem roomVL : RoomVL := uniR_mono (fun _ _ _ _ _ => roomV_of) roomVLS

end IGBlueprint.Lib.N14_1FinTrcRom
