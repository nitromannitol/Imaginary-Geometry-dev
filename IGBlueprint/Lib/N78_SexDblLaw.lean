import IGBlueprint.Lib.N78_SexDblLft
import IGBlueprint.Lib.N1_1Cond

/-!
# 78.1, `DoublePointStep`: the law of the second path given the first one

`wall_missed`: a point on one wall of the gap, not on the other one, is almost surely missed by the second path (`word_null` in the lens).
`visited_once`: a double point of the first path is visited exactly once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_SexDbl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5Tips

/-- `w` is on exactly one of the translates 0 and 1. -/
def Wall (a : Passage) (w : ℂ) : Prop :=
  (w ∈ range a.pos ∧ w ∉ range (a.translate 1).pos) ∨ (w ∈ range (a.translate 1).pos ∧ w ∉ range a.pos)

/-- As `N77_5Tips.gap_closure`, where `w` is on no other translate at all. -/
theorem gap_closure' {a b : Passage} (ha : N34_3.ProperLine a) (h : Ordered a b) {w : ℂ} (hw : Wall a w) :
    ∃ q ∈ a.gapRegion (a.translate 1), w ∈ closure (connectedComponentIn (a.gapRegion (a.translate 1)) q) := by
  have ha1 := translate_line ha 1
  rcases hw with ⟨hwn, hoff⟩ | ⟨hwn, hoff⟩
  · have hc := below_later ha h zero_le_one (translate_zero a ▸ hwn)
    exact closure_comp (line29 ha) (S := a.above) (S' := a.below) (Or.inl ⟨rfl, rfl⟩)
      (fun y hy => ((sides ha).2.2.2.2 hy).1) (sides ha1).2.1 hwn (mem_below_of_closure ha1 hc hoff)
  · have hc := above_earlier ha h zero_le_one hwn
    rw [translate_zero] at hc
    have := closure_comp (line29 ha1) (S := (a.translate 1).below) (S' := (a.translate 1).above)
      (Or.inr ⟨rfl, rfl⟩) (fun y hy => ((sides ha1).2.2.2.2 hy).2) (sides ha).1 hwn (mem_above_of_closure ha hc hoff)
    rw [inter_comm] at this
    exact this

/-- As `N77_5Tips.lens_pull`, where `w` is on no other translate at all. -/
theorem lens_pull' {a : Passage} (ha : N34_3.ProperLine a) {l : Lens} (hl : l.incident a (a.translate 1)) {w : ℂ}
    (hwcl : w ∈ closure (points l.dom)) (hw : Wall a w) :
    ∃ x : ℝ, x ≠ 0 ∧ ∀ b : Passage, N34_3.ProperLine b → l.crosses b.packedLine →
      w ∈ range b.pos → realPt x ∈ (l.traversal b.packedLine).trace := by
  obtain ⟨⟨-, hmaps, hcont, hbij, -⟩, ⟨q, hq, hdom⟩, hwalls⟩ := hl
  have hroom : packed w ∈ closure l.room := image_closure_subset_closure_image N34_3.continuous_packed (mem_image_of_mem _ hwcl)
  have hex : ∃ u, u ∈ closure half ∧ l.chart u = packed w := hbij.surjOn hroom
  set u := InverseOn l.chart (closure half) (packed w) with hu_def
  have hu : u ∈ closure half ∧ l.chart u = packed w := Classical.epsilon_spec hex
  have hwside : w ∉ a.gapRegion (a.translate 1) := fun h => hw.elim (fun k => above_off ha h.1 k.1) fun k => below_off (translate_line ha 1) h.2 k.1
  have h1 : u ∉ half := by
    intro h
    obtain ⟨y, hy, e⟩ := hmaps h
    rw [hu.2] at e
    rw [hdom] at hy
    exact hwside (N34_3.packed_injective e ▸ connectedComponentIn_subset _ _ hy)
  have hboth : packed w ∈ a.packedLine.trace → packed w ∈ (a.translate 1).packedLine.trace → False := fun h0 h1 =>
    hw.elim (fun k => k.2 (mem_line_of_packed (translate_line ha 1) h1)) fun k => k.2 (mem_line_of_packed ha h0)
  have h2 : u ≠ pt 0 := by
    intro h
    have e : packed w = l.entry := by rw [← hu.2, h]; rfl
    exact hboth (e ▸ hwalls.1.1) (e ▸ hwalls.2.1.1)
  have h3 : u ≠ pole := by
    intro h
    have e : packed w = l.exit := by rw [← hu.2, h]; rfl
    exact hboth (e ▸ hwalls.1.2.1) (e ▸ hwalls.2.1.2.1)
  obtain ⟨x, hx, hux⟩ := closure_half_real hu.1 h1 h2 h3
  refine ⟨x, hx, fun b hb hcross hwb => ?_⟩
  obtain ⟨t, ht⟩ := hwb
  have hmem : packed w ∈ (b.packedLine.between l.entry l.exit).trace := by
    rw [hcross.2.1]
    exact ⟨ht ▸ packed_mem_line hb t, hroom⟩
  have hsub : (b.packedLine.between l.entry l.exit).trace ⊆ l.chart '' closure half := by
    rw [hcross.2.1, hbij.image_eq]
    exact inter_subset_right
  have hinv := inverseOn_continuousOn (isClosed_closure.isCompact) hcont hbij.injOn
  rw [Lens.traversal, trace_map_on _ (hinv.mono hsub), ← hux]
  exact ⟨_, hmem, rfl⟩

variable {p : PairParameters} {A : Curve} {M : Measure Curve}

theorem wall_missed (hp : p.good) [IsProbabilityMeasure M] (h : pairComponents p A M) {w : ℂ} (hw : Wall (heldLift A) w) :
    ∀ᵐ B ∂M, w ∉ range (relativeLift (heldLift A) B).pos := by
  obtain ⟨hcomp, hlaw, -, hae⟩ := h
  obtain ⟨B0, hB0⟩ := hae.exists
  have ha := properLine_of_line hB0.1.1.1
  obtain ⟨q, hq, hwq⟩ := gap_closure' ha (ordered_of hB0.1) hw
  obtain ⟨l, hl, hld⟩ := hcomp _ ⟨q, hq, rfl⟩
  obtain ⟨x, hx, hpull⟩ := lens_pull' ha hl.1 (hld ▸ hwq) hw
  have hnull := word_null p hp hx
  rw [← (hlaw l hl).2] at hnull
  filter_upwards [ae_of_ae_map (hlaw l hl).1 hnull, hae] with B hB hB' hwb
  exact hB (hpull _ (properLine_of_line hB'.1.2.1.1) (hB'.2.1 l hl) hwb)

/-- **A double point of the first path is visited exactly once by the second one.** -/
theorem visited_once (hp : p.good) [IsProbabilityMeasure M] (h : pairComponents p A M) {z : ℂ} (hz : z ≠ 0) {t t' : ℝ} (htt : t < t')
    (hA : A.times (pt z) = {t, t'}) : ∀ᵐ B ∂M, ∃ τ : ℝ, B.times (pt z) = {τ} := by
  have hae := h.2.2.2
  obtain ⟨B0, hB0⟩ := hae.exists
  have hl := hB0.1.1
  have ha := properLine_of_line hl.1
  obtain ⟨τ, hτ, hτz⟩ := clock_lift ha hl.2
  -- the two times on the lift
  obtain ⟨s₁, s₂, hne, hS⟩ : ∃ s₁ s₂ : ℝ, s₁ ≠ s₂ ∧ {s | Complex.exp ((heldLift A).pos s) = z} = {s₁, s₂} := by
    have e := (hτz z hz).symm.trans hA
    obtain ⟨s₁, -, h1⟩ : t ∈ τ '' {s | Complex.exp ((heldLift A).pos s) = z} := by rw [e]; exact Or.inl rfl
    obtain ⟨s₂, -, h2⟩ : t' ∈ τ '' {s | Complex.exp ((heldLift A).pos s) = z} := by rw [e]; exact Or.inr rfl
    refine ⟨s₁, s₂, fun k => htt.ne (by rw [← h1, ← h2, k]), hτ.image_injective ?_⟩
    rw [e, image_pair, h1, h2]
  obtain ⟨w, hw, hon⟩ := two_lifts ha (ordered_of hB0.1) hne hS
  have on0 : ∀ n : ℤ, deck n w ∈ range (heldLift A).pos ↔ (0:ℤ) = n ∨ (0:ℤ) = n + 1 := fun n => by
    have := hon n 0
    rwa [translate_zero] at this
  have m1 := wall_missed hp h (w := deck 1 w) (Or.inr ⟨(hon 1 1).2 (Or.inl rfl), fun k => by have := (on0 1).1 k; omega⟩)
  have m2 := wall_missed hp h (w := deck (-1) w) (Or.inl ⟨(on0 (-1)).2 (Or.inr rfl), fun k => by have := (hon (-1) 1).1 k; omega⟩)
  filter_upwards [m1, m2, hae] with B k1 k2 hB
  have hb := properLine_of_line hB.1.2.1.1
  have ho := ordered_of hB.1
  obtain ⟨σ, -, hσz⟩ := clock_lift hb hB.1.2.1.2
  have hd0 : deck 0 w = w := by simp [deck]
  obtain ⟨s, hs⟩ := pinched ho hb (hd0 ▸ (on0 0).2 (Or.inl rfl)) (hd0 ▸ (hon 0 1).2 (Or.inr rfl))
  refine ⟨σ s, ?_⟩
  rw [hσz z hz]
  have : {s | Complex.exp ((relativeLift (heldLift A) B).pos s) = z} = {s} := by
    ext r
    refine ⟨fun hr => ?_, fun hr => by rw [mem_singleton_iff.1 hr]; show Complex.exp _ = z; rw [hs, hw]⟩
    have hr' : Complex.exp ((relativeLift (heldLift A) B).pos r) = z := hr
    obtain ⟨n, hn⟩ := exp_eq_deck (hr'.trans hw.symm)
    have hmem : deck n w ∈ range (relativeLift (heldLift A) B).pos := ⟨r, hn⟩
    have n0 : n = 0 := by
      rcases lt_trichotomy n 0 with hlt | h0 | hgt
      · have := (on0 n).1 ((far ha ho hmem ((hon n (n+1)).2 (Or.inr rfl))).2 (by omega))
        have : n = -1 := by omega
        exact absurd (this ▸ hmem) k2
      · exact h0
      · have := (hon n 1).1 ((far ha ho hmem ((hon n n).2 (Or.inl rfl))).1 (by omega))
        have : n = 1 := by omega
        exact absurd (this ▸ hmem) k1
    exact hb.inj (by rw [hn, n0, hd0, hs])
  rw [this, image_singleton]

end IGBlueprint.Lib.N78_SexDbl
