import IGBlueprint.Lib.N14_1FinTrcRomLfa
import IGBlueprint.Lib.N14_1FinTrcRomArc
import IGBlueprint.Lib.N14_1FinTrcRomRay

/-!
# Node 14.1, room at a tip: the scene of the left curve

`DL`: the points close to the exterior part of the model, off the box beyond a line, off the record and off the sector of the right curves.
`lft_arc`: the arc from the tip along the model down to a level.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrcFwd IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint.Lib.N14_1FinTrcInn (sector sector_closed)
open IGBlueprint.Lib.N14_1FinTrcBox (at' at_of lvl_of)
open IGBlueprint.Lib.N14_1FinTrcCor (JArc)
open QuantumZipper (H)

attribute [-instance] curveTopology

variable {a θ σ β : ℝ} {G : EndBox} {Γ γ : Curve}

theorem hzl (h φ : ℝ) : hz .left h φ = Complex.exp ⟨h, π - φ⟩ := by
  refine Complex.ext ?_ ?_
  · rw [hz_re, Complex.exp_re]; show -1 * _ = Real.exp h * Real.cos (π - φ); rw [Real.cos_pi_sub]; ring
  · rw [hz_im, Complex.exp_im]; show _ = Real.exp h * Real.sin (π - φ); rw [Real.sin_pi_sub]

/-- The region of the scene, off the box beyond the line `re = β`. -/
def DL (σ a θ : ℝ) (Γ : Curve) (G : EndBox) (β : ℝ) : Set ℂ :=
  {z | (pt z ∈ lextS σ a Γ G ∧ pt z ∉ sector (3 * a / 2) (3 * θ / 2) ∧ pt z ∉ closure (nbr σ (G.fromW Γ)) ∧
    pt z ∉ G.F '' {z ∈ EndBox.frame | z ∈ {z : ℂ | β ≤ z.re}}) ∧ Real.exp (-(3 * a / 2)) < ‖z‖ ∧ ‖z‖ < Real.exp (3 * a / 2)}

theorem DL_open (hE : G.valid) : IsOpen (DL σ a θ Γ G β) := by
  have h : IsOpen (lextS σ a Γ G ∩ ((sector (3 * a / 2) (3 * θ / 2))ᶜ ∩ ((closure (nbr σ (G.fromW Γ)))ᶜ ∩
      (G.F '' {z ∈ EndBox.frame | z ∈ {z : ℂ | β ≤ z.re}})ᶜ))) :=
    (isOpen_lextS _ _ _ _).inter ((sector_closed _ _).isOpen_compl.inter (isClosed_closure.isOpen_compl.inter
      (box_closed hE (isClosed_le continuous_const Complex.continuous_re)).isOpen_compl))
  exact (h.preimage OnePoint.continuous_coe).inter ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))

theorem DL_mono {β' : ℝ} (h : β ≤ β') : DL σ a θ Γ G β ⊆ DL σ a θ Γ G β' := fun _ hz =>
  ⟨⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, fun ⟨w, hw, e⟩ => hz.1.2.2.2 ⟨w, ⟨hw.1, h.trans hw.2⟩, e⟩⟩, hz.2⟩

/-- The logarithm of a point of the region. -/
theorem DL_log {z : ℂ} (hH : z ∈ H) (hz : z ∈ DL σ a θ Γ G β) : ∃ ζ : ℂ, z = Complex.exp ζ ∧ 3 * θ / 2 < ζ.im ∧ ζ.im < π ∧ |ζ.re| < 3 * a / 2 := by
  obtain ⟨ζ, h1, h2, e⟩ := half_log.1 (N17_2Chart.mem_half.2 hH)
  have e : z = Complex.exp ζ := OnePoint.coe_injective e
  obtain ⟨⟨-, h3, -⟩, h4, h5⟩ := hz
  rw [e, Complex.norm_exp, Real.exp_lt_exp] at h4 h5
  refine ⟨ζ, e, ?_, h2, abs_lt.2 ⟨h4, h5⟩⟩
  by_contra h
  exact h3 (by rw [e]; exact ⟨ζ, ⟨⟨h4.le, h5.le⟩, h1.le, not_lt.1 h⟩, rfl⟩)

/-- The points of the box. -/
theorem box_log (hf : Fits a θ G Γ) {z : ℂ} (hz : z ∈ EndBox.frame) : ∃ ζ : ℂ, bF G z = Complex.exp ζ ∧ G.F z = logPoint ζ ∧
    7 * θ / 4 < ζ.im ∧ ζ.im < π ∧ |ζ.re| ≤ a / 4 := by
  have hA : G.F z ∈ G.area := ⟨z, hz, rfl⟩
  obtain ⟨ζ, h1, h2, e⟩ := half_log.1 (hf.valid.2.2 hA)
  refine ⟨ζ, by unfold bF; rw [e]; rfl, e, ?_, h2, N14_1FinTrcBox.band_log.1 (e ▸ hf.low hA)⟩
  by_contra h
  exact hf.off ζ h1.le (not_lt.1 h) (e ▸ hA)

theorem not_sector {b φ : ℝ} {ζ : ℂ} (h0 : 0 ≤ ζ.im) (h1 : ζ.im ≤ π) (hφ : φ < ζ.im) : logPoint ζ ∉ sector b φ := by
  rintro ⟨ξ, ⟨-, h2, h3⟩, e⟩
  have := N14_1FinTrcCor.exp_inj h0 h1 h2 (by linarith) (OnePoint.coe_injective e.symm)
  rw [this] at hφ; linarith

/-- The zone at the tip. -/
theorem tip_pt (hE : G.valid) {z : ℂ} (h1 : -(1 / 4) < z.re) (h2 : z.re < 7 / 16) (h3 : |z.im| < 1) : G.F z ∈ tipZone G := by
  set R : Set ℂ := Ioo (-(1 / 4)) (7 / 16) ×ℂ Ioo (-1) 1
  have hR : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRf : R ⊆ fr := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have h4 : IsOpen (pt '' (bF G '' R)) := OnePoint.isOpenMap_coe _
    (N14_1FinTrcInn.open_image hR ((bF_cont hE).mono hRf) ((bF_inj hE).mono hRf))
  have hz : z ∈ R := ⟨⟨h1, h2⟩, abs_lt.1 h3⟩
  refine interior_maximal ?_ h4 ⟨_, ⟨z, hz, rfl⟩, bF_pt hE (fr_frame (hRf hz))⟩
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have := fr_frame (hRf hz)
  exact ⟨z, ⟨this, by linarith [hz.1.1], hz.1.2.le, abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩⟩, (bF_pt hE this).symm⟩

/-- What is used of the number `σ`. -/
structure Cst (σ a : ℝ) (Γ : Curve) (G : EndBox) : Prop where
  pos : 0 < σ
  off : ∀ p, p ∈ (G.toV Γ).trace ∨ p ∈ G.F '' {z ∈ EndBox.frame | -1 / 4 ≤ z.re ∧ z.re ≤ 7 / 16 ∧ |z.im| ≤ 1} ∨ low (-(17 * a / 16)) p →
    p ∉ closure (nbr σ (G.fromW Γ))
  rcd : ∀ p ∈ lrec σ a Γ G, ¬ low (-(33 * a / 32)) p
  top : ∀ p ∈ (G.toV Γ).trace, low (17 * a / 16) p

/-- The points in front of the tip. -/
theorem front (ha : 0 < a) (hθ : 0 < θ) (hf : Fits a θ G Γ) (hc : Cst σ a Γ G) {z : ℂ} (hz : z ∈ fr) (h1 : -(1 / 4) < z.re) (h2 : z.re < 0) (h3 : |z.im| < 1) :
    bF G z ∈ H ∩ DL σ a θ Γ G 0 := by
  have hE := hf.valid
  obtain ⟨ζ, e, e', b1, b2, b3⟩ := box_log hf (fr_frame hz)
  have b3 := abs_le.1 b3
  refine ⟨bF_up hE hz, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [bF_pt hE (fr_frame hz)]; exact .inr (tip_pt hE h1 (by linarith) h3)
  · rw [bF_pt hE (fr_frame hz), e']; exact not_sector (by linarith) b2.le (by linarith)
  · rw [bF_pt hE (fr_frame hz)]
    exact hc.off _ (.inr (.inl ⟨z, ⟨fr_frame hz, by linarith, by linarith, h3.le⟩, rfl⟩))
  · rw [bF_pt hE (fr_frame hz)]
    rintro ⟨w, ⟨hw, hw'⟩, e⟩
    rw [hE.2.1 hw (fr_frame hz) e] at hw'
    exact absurd hw' (not_le.2 h2)
  · rw [e, Complex.norm_exp, Real.exp_lt_exp, Real.exp_lt_exp]; exact ⟨by linarith, by linarith⟩

/-- **The arc of the left curve.** -/
theorem lft_arc (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ < π / 8) {e : End} (hγ : ModelIn a θ γ) (hf : Fits a θ G (turn e γ)) (hc : Cst σ a (turn e γ) G)
    {s₁ : ℝ} (h0 : 0 < s₁) (h1 : s₁ ≤ 1 / 8) : ∃ (L₀ : Set ℂ) (p : ℂ), JArc L₀ (bF G ⟨-s₁, -(1 / 2)⟩) p ∧ ‖p‖ = Real.exp (-(9 * a / 8)) ∧
      L₀ ⊆ H ∩ DL σ a θ (turn e γ) G 0 ∧ (∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2), bF G ⟨-s₁, y⟩ ∈ L₀) ∧ ∀ z ∈ L₀, Real.exp (-(9 * a / 8)) ≤ ‖z‖ := by
  have hE := hf.valid
  have hA := N14_1FinTrc.arm_turn hγ.toModel e
  set Γ := turn e γ
  obtain ⟨c, c0, c2, c00, cc, c02, c21, ec, tv, -, hb⟩ := axis_pt hf hA.simple
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨c00, by linarith⟩
  have hsub : Icc 0 c ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hcI.2
  have hc4 : (⟨-(3 / 16), 0⟩ : ℂ) ∈ EndBox.frame := ⟨⟨by norm_num, by norm_num⟩, by simp⟩
  set lv : ℝ → ℝ := fun t => Real.log ‖at' Γ t‖
  have hlc : ContinuousOn lv (Icc 0 c) := hA.lvl_cont.mono hsub
  have hlvc : -(a / 4) ≤ lv c := by
    obtain ⟨ζ, -, e', -, -, b3⟩ := box_log hf hc4
    show _ ≤ Real.log ‖at' Γ c‖
    rw [lvl_of (ec.trans e')]; exact (abs_le.1 b3).1
  -- the last time at the level `-5 a / 4`
  have hcp : IsCompact (Icc 0 c ∩ lv ⁻¹' Iic (-(5 * a / 4))) := isCompact_Icc.of_isClosed_subset (hlc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨τ, ⟨hτ, hτ'⟩, hmax⟩ := hcp.exists_isGreatest ⟨0, ⟨le_rfl, c00⟩, by
    obtain ⟨ζ, -, -, b, e'⟩ := hA.start
    show Real.log ‖at' Γ 0‖ ≤ _
    rw [lvl_of (show Γ.run 0 = logPoint ζ from e'), b]; linarith⟩
  have hτ' : lv τ ≤ -(5 * a / 4) := hτ'
  have hlow : ∀ r ∈ Icc τ c, -(5 * a / 4) ≤ lv r := by
    intro r hr
    rcases hr.1.eq_or_lt with h | h
    · rw [← h]
      by_contra h2
      obtain ⟨s, hs, es⟩ := intermediate_value_Icc hτ.2 (hlc.mono (Icc_subset_Icc hτ.1 le_rfl)) (show -(5 * a / 4) ∈ Icc (lv τ) (lv c) from ⟨hτ', by linarith⟩)
      have h3 : s ≤ τ := hmax ⟨⟨hτ.1.trans hs.1, hs.2⟩, es.le⟩
      rw [le_antisymm h3 hs.1] at es
      exact h2 es.ge
    · by_contra h2
      exact absurd (hmax ⟨⟨hτ.1.trans hr.1, hr.2⟩, (not_le.1 h2).le⟩) (not_le.2 h)
  have hrI : ∀ r ∈ Icc τ c, r ∈ Icc (0 : ℝ) 1 := fun r hr => hsub ⟨hτ.1.trans hr.1, hr.2⟩
  refine arc_of (F := bF G) (g := at' Γ) (τ := τ) (c := c) (D := DL σ a θ Γ G (-(1 / 8))) (bF_cont hE) (bF_inj hE) (bF_up hE) (hA.at_cont.mono hrI) hτ.2
    ?_ (DL_open hE) ?_ (fun z hz => ⟨hz.2, DL_mono (by norm_num) hz.1⟩) ?_ (fun z hz i1 i2 i3 => front ha hθ hf hc hz i1 i2 i3) ?_ ?_ ?_ h0 h1
  · intro r hr
    obtain ⟨ζ, i1, i2, -, e'⟩ := hA.mem (hrI r hr)
    rw [at_of e', Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi i1 i2)
  · intro r hr
    obtain ⟨ζ, i1, i2, -, e'⟩ := hA.mem (hrI r hr)
    have hl : lv r = ζ.re := lvl_of e'
    have htr : Γ.run r ∈ (G.toV Γ).trace := by rw [tv]; exact ⟨r, ⟨(hrI r hr).1, hr.2.trans cc⟩, rfl⟩
    have hp : pt (at' Γ r) = Γ.run r := by rw [at_of e', e']; rfl
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hp]; exact .inl (.inr ⟨_, htr, by rw [CurveBorel.sdist_self]; exact hc.pos⟩)
    · rw [hp, e']
      refine not_sector i1 i2 ?_
      by_contra h
      exact hA.clear ζ i1 (by linarith [not_lt.1 h]) (e' ▸ ⟨r, hrI r hr, rfl⟩)
    · rw [hp]; exact hc.off _ (.inl htr)
    · rw [hp]
      rintro ⟨w, ⟨hw, hw'⟩, e2⟩
      have := (hb r (hrI r hr) w hw e2.symm).1 hr.2
      have hw' : -(1 / 8) ≤ w.re := hw'
      linarith
    · rw [at_of e', Complex.norm_exp, Real.exp_lt_exp, Real.exp_lt_exp]
      have h2 := hlow r hr
      have h3 := (N14_1FinOvl.low_log _ _).1 (e' ▸ hc.top _ htr)
      exact ⟨by linarith, by linarith⟩
  · intro w hw i1 _ h
    exact h.1.2.2.2 (by rw [bF_pt hE (fr_frame hw)]; exact ⟨w, ⟨fr_frame hw, i1⟩, rfl⟩)
  · show value _ = value _; rw [ec]
  · obtain ⟨ζ, -, -, -, e'⟩ := hA.mem (hrI τ ⟨le_rfl, hτ.2⟩)
    have hl : lv τ = ζ.re := lvl_of e'
    rw [at_of e', Complex.norm_exp, Real.exp_lt_exp]; linarith
  · intro z hz _ _ _
    obtain ⟨ζ, e', -, -, -, b3⟩ := box_log hf (fr_frame hz)
    rw [e', Complex.norm_exp, Real.exp_lt_exp]; linarith [(abs_le.1 b3).1]

end IGBlueprint.Lib.N14_1FinTrcRom
