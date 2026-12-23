import IGBlueprint.Lib.N61_3FinWrd
import IGBlueprint.Lib.N58_1FinSkp
import IGBlueprint.Lib.N51_1FinStp

/-!
# Node 61.3: marks of the radial flow which start off the driver

`Mk W M`: the mark `M` of the driver `W`. `Mk.free`, `Mk.gap_of_free`: while the gap stays in `(0, 2π)` the start is free, and conversely.
`Mk.mono`: marks keep their order. `free_conn`: an arc which is not touched is free as a whole. `far_gap`: if the path does not touch the arc
between two marks before their fusion, the gaps of the two marks stay in `(0, 2π)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Free Flow flow_of_mark gap_sheet flow_of_deriv exists_first)
open IGBlueprint.Lib.N23_1Fin (AllGen shiftW_zero)
open IGBlueprint.Lib.N58_1Fin (start_lt mark_free between_at)

/-- A mark `M` of the driver `W`. -/
structure Mk (W M : Angle) : Prop where
  cont : Continuous M
  nc : ∀ t, noCollisionTime (fun s => M s - W s) t
  eq : ∀ t, M t = M 0 + cotInt (fun s => M s - W s) t
  low : ∀ t, W t ≤ M t
  high : ∀ t, M t ≤ W t + 2 * π

variable {W P Q M M' : Angle}

theorem Mk.flow (h : Mk W M) (hW : Continuous W) (t : ℝ≥0) : Flow (fun r => W r.toNNReal) (fun r => M r.toNNReal) t :=
  flow_of_mark hW h.cont h.nc h.eq t

theorem real_drv (hW : Continuous W) : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal

/-- **While the gap stays in the sheet the start is free.** -/
theorem Mk.free (h : Mk W M) (hA : AllGen W) {t : ℝ≥0} (hg : ∀ s ≤ t, M s - W s ∈ Ioo 0 (2 * π)) : Free W t (M 0) := by
  have h1 := mark_free (s := 0) (v := t) hA h.cont (h.flow hA.cont _) fun s hs => hg s (by simpa using hs.2)
  rwa [shiftW_zero] at h1

/-- **Marks keep their order.** -/
theorem Mk.mono (h : Mk W M) (h' : Mk W M') (hW : Continuous W) (h0 : M 0 ≤ M' 0) (t : ℝ≥0) : M t ≤ M' t := by
  by_contra hn
  have h1 := start_lt t.coe_nonneg (h'.flow hW t) (h.flow hW t) (by simpa using not_le.1 hn)
  simp only [Real.toNNReal_zero] at h1
  linarith

/-- **A free start keeps the gap in the sheet.** -/
theorem Mk.gap_of_free (h : Mk W M) (hA : AllGen W) (h0 : M 0 - W 0 ∈ Ioo 0 (2 * π)) {t : ℝ≥0} (hf : Free W t (M 0)) :
    ∀ s ≤ t, M s - W s ∈ Ioo 0 (2 * π) := by
  obtain ⟨θ, hθ, hd, hs⟩ := N38_3Fin.alive_of_closure hA hf.1 hf.2
  have hw := real_drv hA.cont
  have hc : ContinuousOn θ (Icc 0 (t : ℝ)) := fun r hr => (hd r hr).continuousWithinAt
  have hg := gap_sheet (g := fun r => θ r - W r.toNNReal) (hc.sub hw.continuousOn) (by simpa [hθ] using h0) hs
  have F := flow_of_deriv t.coe_nonneg hw.continuousOn hd hg
  intro s hst
  have hsm : (s : ℝ) ∈ Icc (0 : ℝ) t := ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hst⟩
  have e : θ s = M s := by
    have F' := F.mono hsm
    have G := h.flow hA.cont s
    rcases lt_trichotomy (θ s) (M s) with h1 | h1 | h1
    · have := start_lt s.coe_nonneg F' G (by simpa using h1)
      simp only [Real.toNNReal_zero, hθ] at this
      exact absurd this (lt_irrefl _)
    · exact h1
    · have := start_lt s.coe_nonneg G F' (by simpa using h1)
      simp only [Real.toNNReal_zero, hθ] at this
      exact absurd this (lt_irrefl _)
  have := hg s hsm
  simp only [Real.toNNReal_coe, e] at this
  exact this

/-- A free point has a neighbourhood of free points. -/
theorem near_free_at (hA : AllGen W) {t : ℝ≥0} {a : ℝ} (h : Free W t a) : ∃ δ > 0, ∀ x, |x - a| < δ → Free W t x := by
  have hK : IsCompact (radialTip W '' Icc 0 t) := isCompact_Icc.image hA.tip0
  have ha : cis a ∈ (radialTip W '' Icc 0 t)ᶜ := by rintro ⟨v, hv, he⟩; exact h.1 v hv.2 he
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ ha
  have hc : Continuous cis := by unfold cis; fun_prop
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hc a ρ hρ
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hxb : cis x ∈ Metric.ball (cis a) ρ := hδ' x (by rwa [Real.dist_eq])
  refine ⟨fun s hs he => hball hxb ⟨s, ⟨bot_le, hs⟩, he⟩, ?_⟩
  have hU : radialDomain W t = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := (hA.gen0 t).2.2.2.2.2
  have hNsub : Metric.ball (cis a) ρ ∩ D ⊆ D \ radialTip W '' Icc 0 t := fun z hz => ⟨hz.2, fun h1 => hball hz.1 h1⟩
  have hNc : IsPreconnected (Metric.ball (cis a) ρ ∩ D) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  obtain ⟨z, hzb, hz⟩ := mem_closure_iff.1 h.2 _ Metric.isOpen_ball (Metric.mem_ball_self hρ)
  rw [hU] at hz
  have hzN : z ∈ Metric.ball (cis a) ρ ∩ D := ⟨hzb, (connectedComponentIn_subset _ _ hz).1⟩
  have hsub : Metric.ball (cis a) ρ ∩ D ⊆ radialDomain W t := by
    rw [hU, connectedComponentIn_eq hz]
    exact hNc.subset_connectedComponentIn hzN hNsub
  exact closure_mono hsub (Metric.isOpen_ball.inter_closure ⟨hxb, RadSew.mem_closure_D_cis x⟩)

/-- **An arc which is not touched is free as a whole.** -/
theorem free_conn (hA : AllGen W) {t : ℝ≥0} {α β : ℝ} (hS : ∀ s ≤ t, ∀ x ∈ Icc α β, radialTip W s ≠ cis x) {x y : ℝ}
    (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) (h : Free W t x) : Free W t y := by
  have hc : Continuous cis := by unfold cis; fun_prop
  have hu : IsOpen {x | Free W t x} := by
    refine Metric.isOpen_iff.2 fun a ha => ?_
    obtain ⟨δ, hδ, h1⟩ := near_free_at hA ha
    exact ⟨δ, hδ, fun z hz => h1 z (by rwa [Metric.mem_ball, Real.dist_eq] at hz)⟩
  refine isPreconnected_Icc.subset_of_closure_inter_subset hu ⟨x, hx, h⟩ (fun z hz => ?_) hy
  refine ⟨fun s hs => hS s hs z hz.2, ?_⟩
  have h1 : {x | Free W t x} ⊆ cis ⁻¹' closure (radialDomain W t) := fun a ha => ha.2
  exact closure_minimal h1 (isClosed_closure.preimage hc) hz.1

/-- **The marks of an arc which is not touched stay off the driver up to their fusion.** -/
theorem far_gap (hA : AllGen W) (hP : Mk W P) (hQ : Mk W Q) (h0P : P 0 - W 0 ∈ Ioo 0 (2 * π)) (h0Q : Q 0 - W 0 ∈ Ioo 0 (2 * π))
    (hPQ : P 0 ≤ Q 0) {t : ℝ≥0} (hS : ∀ s ≤ t, ∀ x ∈ Icc (P 0) (Q 0), radialTip W s ≠ cis x)
    (hT : ∀ s ≤ t, ¬(P s - W s = 0 ∧ Q s - W s = 0) ∧ ¬(P s - W s = 2 * π ∧ Q s - W s = 2 * π)) :
    P t - W t ∈ Ioo 0 (2 * π) ∧ Q t - W t ∈ Ioo 0 (2 * π) := by
  have hW := hA.cont
  have hpi := Real.pi_pos
  by_contra hbad
  set B : Set ℝ≥0 := {s | s ≤ t ∧ ¬(P s - W s ∈ Ioo 0 (2 * π) ∧ Q s - W s ∈ Ioo 0 (2 * π))} with hB
  have hcl : IsClosed B := by
    have e : B = Iic t ∩ ((fun s => P s - W s) ⁻¹' Ioo 0 (2 * π) ∩ (fun s => Q s - W s) ⁻¹' Ioo 0 (2 * π))ᶜ := rfl
    rw [e]
    exact isClosed_Iic.inter (((isOpen_Ioo.preimage (hP.cont.sub hW)).inter (isOpen_Ioo.preimage (hQ.cont.sub hW))).isClosed_compl)
  have hm := hcl.csInf_mem ⟨t, le_rfl, hbad⟩ (OrderBot.bddBelow _)
  set σ := sInf B with hσ
  have hlt : ∀ s < σ, P s - W s ∈ Ioo 0 (2 * π) ∧ Q s - W s ∈ Ioo 0 (2 * π) := fun s hs => by
    by_contra h1
    exact absurd (csInf_le (OrderBot.bddBelow _) (show s ∈ B from ⟨hs.le.trans hm.1, h1⟩)) (not_le.2 hs)
  have hS' : ∀ s ≤ σ, ∀ x ∈ Icc (P 0) (Q 0), radialTip W s ≠ cis x := fun s hs => hS s (hs.trans hm.1)
  have memP : P 0 ∈ Icc (P 0) (Q 0) := ⟨le_rfl, hPQ⟩
  have memQ : Q 0 ∈ Icc (P 0) (Q 0) := ⟨hPQ, le_rfl⟩
  have key : ∀ x ∈ Icc (P 0) (Q 0), ¬ Free W σ x := fun x hx h1 =>
    hm.2 ⟨hP.gap_of_free hA h0P (free_conn hA hS' hx memP h1) σ le_rfl, hQ.gap_of_free hA h0Q (free_conn hA hS' hx memQ h1) σ le_rfl⟩
  have nP : P σ - W σ ∉ Ioo 0 (2 * π) := fun h1 => key _ memP (hP.free hA fun s hs => by
    rcases hs.eq_or_lt with rfl | h2
    · exact h1
    · exact (hlt s h2).1)
  have nQ : Q σ - W σ ∉ Ioo 0 (2 * π) := fun h1 => key _ memQ (hQ.free hA fun s hs => by
    rcases hs.eq_or_lt with rfl | h2
    · exact h1
    · exact (hlt s h2).2)
  have hle := hP.mono hQ hW hPQ σ
  have a1 := hP.low σ; have a2 := hP.high σ; have a3 := hQ.low σ; have a4 := hQ.high σ
  have cP : P σ - W σ = 0 ∨ P σ - W σ = 2 * π := by
    by_contra h1; rw [not_or] at h1
    exact nP ⟨lt_of_le_of_ne (by linarith) (Ne.symm h1.1), lt_of_le_of_ne (by linarith) h1.2⟩
  have cQ : Q σ - W σ = 0 ∨ Q σ - W σ = 2 * π := by
    by_contra h1; rw [not_or] at h1
    exact nQ ⟨lt_of_le_of_ne (by linarith) (Ne.symm h1.1), lt_of_le_of_ne (by linarith) h1.2⟩
  obtain ⟨b1, b2⟩ := hT σ hm.1
  rcases cP with cP | cP <;> rcases cQ with cQ | cQ
  · exact b1 ⟨cP, cQ⟩
  · -- a line between the two marks
    have hσ0 := σ.coe_nonneg
    obtain ⟨θ, hθ, ε, hε, hd, hg⟩ := between_at (ξ := W σ + π) hσ0 (real_drv hW) (hP.flow hW σ) (hQ.flow hW σ) (fun r _ => hP.low _)
      (fun r _ => hQ.high _) (by simp only [Real.toNNReal_coe]; linarith) (by simp only [Real.toNNReal_coe]; linarith)
    have hio : ∀ r ∈ Icc (0 : ℝ) σ, θ r - W r.toNNReal ∈ Ioo 0 (2 * π) := fun r hr =>
      ⟨hε.1.trans_le (hg r hr).1, by linarith [(hg r hr).2, hε.1]⟩
    have F := flow_of_deriv hσ0 (real_drv hW).continuousOn hd hio
    have k1 := start_lt hσ0 (hP.flow hW σ) F (by simp only [Real.toNNReal_coe, hθ]; linarith)
    have k2 := start_lt hσ0 F (hQ.flow hW σ) (by simp only [Real.toNNReal_coe, hθ]; linarith)
    simp only [Real.toNNReal_zero] at k1 k2
    exact key (θ 0) ⟨k1.le, k2.le⟩ (N58_1Fin.free_of_mark hA le_rfl hd hio)
  · linarith
  · exact b2 ⟨cP, cQ⟩

/-- **After the fusion no point of the arc is free.** -/
theorem fused_not_free (hA : AllGen W) (hP : Mk W P) (h0P : P 0 - W 0 ∈ Ioo 0 (2 * π)) (hPQ : P 0 ≤ Q 0) {t : ℝ≥0}
    (hS : ∀ s ≤ t, ∀ x ∈ Icc (P 0) (Q 0), radialTip W s ≠ cis x) (h : P t - W t = 0 ∨ P t - W t = 2 * π) {x : ℝ}
    (hx : x ∈ Icc (P 0) (Q 0)) : ¬ Free W t x := fun h1 => by
  have h2 := hP.gap_of_free hA h0P (free_conn hA hS hx ⟨le_rfl, hPQ⟩ h1) t le_rfl
  rcases h with h | h <;> rw [h] at h2
  · exact lt_irrefl _ h2.1
  · exact lt_irrefl _ h2.2

end IGBlueprint.Lib.N61_3Fin
