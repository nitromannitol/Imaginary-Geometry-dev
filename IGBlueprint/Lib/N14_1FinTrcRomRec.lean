import IGBlueprint.Lib.N14_1FinTrcRomDefs
import IGBlueprint.Lib.N14_1FinTrcRomBld
import IGBlueprint.Lib.N14_1FinTrcInn

/-!
# Node 14.1, room at a tip: the two parts of a tame record

The record `y` stops at `v`. After its last visit of the part `3 / 8 < re` of the box it stays in the small box next to `v` (`S₀`); before this
time it does not visit the part `re < 1 / 4` (`K₁`): this is the condition `tameV`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint.Lib.N11_3Fin (frame_compact)
open QuantumZipper (H)

attribute [-instance] curveTopology

/-- The box in the plane. -/
def bF (E : EndBox) (z : ℂ) : ℂ := value (E.F z)

theorem fr_frame : fr ⊆ EndBox.frame := fun _ hz => ⟨⟨by linarith [hz.1.1], hz.1.2.le⟩, abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩⟩

variable {E : EndBox} {Q : Tst} {y : Curve}

theorem bF_pt (hE : E.valid) {z : ℂ} (hz : z ∈ EndBox.frame) : pt (bF E z) = E.F z := pt_val (hE.2.2 ⟨z, hz, rfl⟩)

theorem bF_up (hE : E.valid) : MapsTo (bF E) fr H := fun z hz => by
  have := hE.2.2 ⟨z, fr_frame hz, rfl⟩
  rw [← bF_pt hE (fr_frame hz)] at this
  exact H_iff.2 this

theorem bF_inj (hE : E.valid) : InjOn (bF E) fr := fun z hz w hw e => hE.2.1 (fr_frame hz) (fr_frame hw) (by
  rw [← bF_pt hE (fr_frame hz), ← bF_pt hE (fr_frame hw), e])

theorem bF_contF (hE : E.valid) : ContinuousOn (bF E) EndBox.frame := fun z hz => by
  have h1 : E.F z ≠ pole := fun e => pole_not (e ▸ hE.2.2 ⟨z, hz, rfl⟩)
  exact (N4_5.continuousAt_value h1).comp_continuousWithinAt (hE.1 z hz)

theorem bF_cont (hE : E.valid) : ContinuousOn (bF E) fr := (bF_contF hE).mono fr_frame

/-- Closed parts of the box. -/
theorem box_closed (hE : E.valid) {C : Set ℂ} (hC : IsClosed C) : IsClosed (E.F '' {z ∈ EndBox.frame | z ∈ C}) :=
  ((frame_compact.inter_right hC).image_of_continuousOn (hE.1.mono inter_subset_left)).isClosed

theorem rec_off (h : RecV Q y) {p : Sph} (hp : p ∈ y.trace) : p ∈ Q.R ∨ p ∈ Q.E.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2} := by
  obtain ⟨-, κ, hκ, h1, h2, -⟩ := h
  obtain ⟨r, hr, rfl⟩ := hp
  rcases le_total r κ with h | h
  · exact .inl (h1 r ⟨hr.1, h⟩).1
  · exact .inr (h2 r ⟨h, hr.2⟩)

theorem rec_front (hE : Q.E.valid) (h : RecV Q y) {z : ℂ} (hz : z ∈ fr) (h0 : z.re < 0) (h2 : |z.im| ≤ 2) : Q.E.F z ∉ y.trace := by
  obtain ⟨-, κ, hκ, h1, h3, -⟩ := h
  rintro ⟨r, hr, e⟩
  rcases le_total r κ with h | h
  · exact (h1 r ⟨hr.1, h⟩).2 ⟨z, ⟨fr_frame hz, by linarith, h2⟩, e.symm⟩
  · obtain ⟨w, hw, e'⟩ := h3 r ⟨h, hr.2⟩
    have := hE.2.1 hw.1 (fr_frame hz) (e'.trans e)
    rw [← this] at h0
    linarith [hw.2.2.1]

/-- **The two parts of the record.** -/
theorem rec_split (hE : Q.E.valid) (hs : y.Simple) (h : RecV Q y) : ∃ y₀ ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∃ S₀ K₁ : Set ℂ,
    y.finish = pt (bF Q.E ⟨0, y₀⟩) ∧ pt ⁻¹' y.trace = S₀ ∪ K₁ ∧ IsCompact S₀ ∧ IsClosed K₁ ∧ (S₀ ∩ K₁).Subsingleton ∧
    S₀ ⊆ bF Q.E '' (Icc 0 (3 / 8) ×ℂ Icc (-(1 / 2)) (1 / 2)) ∧ ∀ z ∈ fr, z.re < 1 / 4 → |z.im| < 1 → bF Q.E z ∉ K₁ := by
  obtain ⟨hv, κ, hκ, h1, h2, h3⟩ := h
  have yc := N17_2Window.continuous_run y
  obtain ⟨z₁, hz₁, ez₁⟩ := h2 1 ⟨hκ.2, le_rfl⟩
  have hre1 : z₁.re = 0 := by
    obtain ⟨w, ⟨hw, hw0⟩, e⟩ := hv
    rw [← hE.2.1 hw hz₁.1 (e.trans ez₁.symm)]; exact hw0
  -- the last visit of the part `3 / 8 < re`
  set T : Set ℝ := Icc κ 1 ∩ {r | y.run r ∈ Q.E.F '' {z ∈ EndBox.frame | 3 / 8 < z.re}}
  have hTκ : κ ∈ T := by
    refine ⟨⟨le_rfl, hκ.2⟩, ?_⟩
    obtain ⟨z, hz, e⟩ := h2 κ ⟨le_rfl, hκ.2⟩
    refine ⟨z, ⟨hz.1, ?_⟩, e⟩
    by_contra hn
    exact (h1 κ ⟨hκ.1, le_rfl⟩).2 ⟨z, ⟨hz.1, by linarith, by linarith [hz.2.1]⟩, e⟩
  have hTb : BddAbove T := ⟨1, fun r hr => hr.1.2⟩
  have hcl := csSup_mem_closure ⟨κ, hTκ⟩ hTb
  set t₁ := sSup T
  have hκt : κ ≤ t₁ := le_csSup hTb hTκ
  have ht1 : y.run t₁ ∈ Q.E.F '' {z ∈ EndBox.frame | z ∈ {z : ℂ | 3 / 8 ≤ z.re}} :=
    ((box_closed hE (isClosed_le continuous_const Complex.continuous_re)).preimage yc).closure_subset_iff.2
      (fun r hr => by obtain ⟨z, hz, e⟩ := hr.2; exact ⟨z, ⟨hz.1, hz.2.le⟩, e⟩) hcl
  have ht₁ : t₁ ≤ 1 := csSup_le ⟨κ, hTκ⟩ fun r hr => hr.1.2
  have ht₁' : t₁ < 1 := lt_of_le_of_ne ht₁ fun e => by
    obtain ⟨w, ⟨hw, hw0⟩, e'⟩ := ht1
    rw [e] at e'
    have := hE.2.1 hw hz₁.1 (e'.trans ez₁.symm)
    rw [this] at hw0
    have : 3 / 8 ≤ z₁.re := hw0
    linarith
  have ht0 : 0 ≤ t₁ := hκ.1.trans hκt
  -- after this time
  set C : Set ℂ := Icc 0 (3 / 8) ×ℂ Icc (-(1 / 2)) (1 / 2)
  have hCf : C ⊆ fr := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hCc : IsCompact C := isCompact_Icc.reProdIm isCompact_Icc
  have hC : IsClosed (Q.E.F '' C) := (hCc.image_of_continuousOn (hE.1.mono (hCf.trans fr_frame))).isClosed
  have a1 : ∀ r ∈ Ioc t₁ 1, y.run r ∈ Q.E.F '' C := fun r hr => by
    obtain ⟨z, hz, e⟩ := h2 r ⟨hκt.trans hr.1.le, hr.2⟩
    refine ⟨z, ⟨⟨hz.2.2.1, ?_⟩, abs_le.1 hz.2.1⟩, e⟩
    by_contra hn
    exact absurd (le_csSup hTb ⟨⟨hκt.trans hr.1.le, hr.2⟩, ⟨z, ⟨hz.1, not_le.1 hn⟩, e⟩⟩) (not_le.2 hr.1)
  have a2 : ∀ r ∈ Icc t₁ 1, y.run r ∈ Q.E.F '' C := by
    have := (hC.preimage yc).closure_subset_iff.2 (show Ioc t₁ 1 ⊆ _ from a1)
    rwa [closure_Ioc ht₁'.ne] at this
  -- before this time
  have a3 : ∀ r ∈ Icc 0 t₁, ∀ z ∈ fr, z.re < 1 / 4 → |z.im| < 1 → Q.E.F z ≠ y.run r := fun r hr z hz h4 h5 e => by
    rcases le_total r κ with h6 | h6
    · exact (h1 r ⟨hr.1, h6⟩).2 ⟨z, ⟨fr_frame hz, by linarith, by linarith⟩, e⟩
    rcases hr.2.eq_or_lt with h7 | h7
    · rw [h7] at e
      obtain ⟨w, ⟨hw, hw0⟩, e'⟩ := ht1
      rw [hE.2.1 hw (fr_frame hz) (e'.trans e.symm)] at hw0
      have : 3 / 8 ≤ z.re := hw0
      linarith
    · obtain ⟨r', hr', h8⟩ := exists_lt_of_lt_csSup ⟨κ, hTκ⟩ h7
      exact h3 r r' h6 h8.le hr'.1.2 ⟨z, ⟨fr_frame hz, h4⟩, e⟩ hr'.2
  have hcp : Continuous pt := OnePoint.continuous_coe
  refine ⟨z₁.im, abs_le.1 hz₁.2.1, pt ⁻¹' (y.run '' Icc t₁ 1), pt ⁻¹' (y.run '' Icc 0 t₁), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (⟨0, z₁.im⟩ : ℂ) = z₁ := Complex.ext hre1.symm rfl
    rw [this, bF_pt hE hz₁.1]; exact ez₁.symm
  · rw [← preimage_union, ← image_union, union_comm, Icc_union_Icc_eq_Icc ht0 ht₁]; rfl
  · refine (hCc.image_of_continuousOn ((bF_cont hE).mono hCf)).of_isClosed_subset
      ((isCompact_Icc.image yc).isClosed.preimage hcp) ?_
    rintro w ⟨r, hr, e⟩
    obtain ⟨z, hz, e'⟩ := a2 r hr
    exact ⟨z, hz, OnePoint.coe_injective ((bF_pt hE (fr_frame (hCf hz))).trans (e'.trans e))⟩
  · exact (isCompact_Icc.image yc).isClosed.preimage hcp
  · rintro w ⟨⟨r, hr, e⟩, r', hr', e'⟩ w' ⟨⟨q, hq, f⟩, q', hq', f'⟩
    have b1 := hs ⟨ht0.trans hr.1, hr.2⟩ ⟨hr'.1, hr'.2.trans ht₁⟩ (e.trans e'.symm)
    have b2 := hs ⟨ht0.trans hq.1, hq.2⟩ ⟨hq'.1, hq'.2.trans ht₁⟩ (f.trans f'.symm)
    have b3 : r = t₁ := le_antisymm (b1 ▸ hr'.2) hr.1
    have b4 : q = t₁ := le_antisymm (b2 ▸ hq'.2) hq.1
    exact OnePoint.coe_injective (e.symm.trans ((by rw [b3, b4] : y.run r = y.run q).trans f))
  · rintro w ⟨r, hr, e⟩
    obtain ⟨z, hz, e'⟩ := a2 r hr
    exact ⟨z, hz, OnePoint.coe_injective ((bF_pt hE (fr_frame (hCf hz))).trans (e'.trans e))⟩
  · rintro z hz h4 h5 ⟨r, hr, e⟩
    exact a3 r hr z hz h4 h5 (by rw [← bF_pt hE (fr_frame hz)]; exact e.symm)

end IGBlueprint.Lib.N14_1FinTrcRom
