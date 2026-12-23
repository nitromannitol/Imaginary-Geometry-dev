import IGBlueprint.Lib.N79_1RulPstMvlEdg
import IGBlueprint.Lib.N79_1RulLauStr
import IGBlueprint.Lib.N79_1RulLauHgt
import IGBlueprint.Lib.N79_1RulCalTop

/-!
# `MoveLevel`: the field along a stopped line

`pick_line`: at a visit of the inner edge a stopped line runs along a line of the edge (`Lau.pick` for `lineBefore`). `ae_seen`: almost every field has on
both sides of each stopped line, at each time, the height of a flow line, with the absolute turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulPstMvl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulPstVal
open IGBlueprint.Lib.N79_1Rul.Rai (look Fit real_mem)
open IGBlueprint.Lib.N79_1Rul.Lau (Seat Hug Run Thin FieldAt run_of ae_hug ae_thin edgeFieldStep)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1RulCal (Hold strand_hold)
open IGBlueprint.Lib.N79_1RulSty (Strand)
open IGBlueprint.Lib.N79_1Cross (ext)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {A : Curve}

/-- **The choice of the line of the edge**, for a stopped line. -/
theorem pick_line {h : Fld I.window} (hG : I.lineBefore p h s A)
    (hL : ∀ D : Seat, D.ok p I s → Hug I (D.line p I s h) D.c D.ε ∧ (D.line p I s h).run 0 = pt ((D.y I s : ℂ) * Complex.I))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hb : A.run t ∈ I.base) : ∃ D : Seat, D.ok p I s ∧ ∃ (u v a b : ℝ) (τ : ℝ → ℝ),
      Run A (D.line p I s h) u v a b τ ∧ t ∈ Ioo u v := by
  obtain ⟨hA, h0, -, -, -, hE⟩ := hG
  obtain ⟨c, ε, y, a, b, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hE t ⟨ht.1.le, ht.2⟩ hb
  have hε : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast k1
  rcases k4 with ⟨g1, -, -⟩ | ⟨g1, g2, x, rfl⟩
  · exact absurd g1 ht.1.ne'
  · have ok : Seat.ok p I s (c, ε, some x) := ⟨hε, k2, k3, k5⟩
    obtain ⟨m1, m2⟩ := hL _ ok
    obtain ⟨p', q', τ, r1, -, -⟩ := run_of hA m1.simple g1.le (g2.trans k6) k7.le k8
    exact ⟨_, ok, a, b, p', q', τ, r1, g2, k6⟩

/-- **The field along a stopped line.** -/
theorem ae_seen (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p)
    (s : Bool) : ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, Strand p I h s A → ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ),
      Shore A (bare I A) e 1 r f → Fit I A e r f T a → Seen p I h r f a (Rai.level p s e) := by
  have key : ∀ᵐ h ∂I.gaussian p, ∀ D : Seat, D.ok p I s → (Hug I (D.line p I s h) D.c D.ε ∧
      (D.line p I s h).run 0 = pt ((D.y I s : ℂ) * Complex.I)) ∧ Thin (D.line p I s h) ∧ FieldAt p I s (D.line p I s h) h := by
    refine ae_all_iff.2 fun D => ?_
    by_cases hD : D.ok p I s
    · have h1 := edgeFieldStep p hp hL I hI hs hm (!s) D (by rw [Bool.not_not]; exact hD)
      rw [Bool.not_not] at h1
      filter_upwards [ae_hug hp hI hD, ae_thin hp hI hD, h1] with h a1 a2 a3 _ using ⟨a1, a2, a3⟩
    · exact Eventually.of_forall fun h h' => absurd h' hD
  filter_upwards [key, strand_hold hp hI s] with h k1 k2 A hA e r f T a b F
  obtain ⟨M, -, gr⟩ := hA.2
  have hold : ∀ t ∈ Ioo (0 : ℝ) 1, ext A t ∈ I.openStrip → Hold p I s A h t 0 := fun t ht h1 => (k2 A hA t ht h1).1
  obtain ⟨t, ht, hf0⟩ := b.2.2.2.2.2.1 0 ⟨by linarith [b.1], b.1.le⟩
  rcases hA.1.2.2.2.1 ⟨t, Ioo_subset_Icc_self ht, rfl⟩ with ⟨w, hw, e1⟩ | h1
  · refine seen_strip hI gr b F fun t' ht' e' => hold t' ht' ?_
    rw [Graph.ext_mid (Ioo_subset_Icc_self ht'), ← e', hf0, ← e1]; exact hw
  · obtain ⟨D, hD, u, v, α, β, τ, hr, htu⟩ := pick_line hA.1 (fun D hD => (k1 D hD).1) ht h1
    obtain ⟨⟨m1, -⟩, m2, m3⟩ := k1 D hD
    exact seen_edge hp hI gr m1 m3 m2 hr hold b F ⟨t, htu, hf0⟩

end IGBlueprint.Lib.N79_1RulPstMvl
