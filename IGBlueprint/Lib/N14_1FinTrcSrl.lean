import IGBlueprint.Lib.N14_1FinTrcSrlGen
import IGBlueprint.Lib.N14_1FinTrcRfi
import IGBlueprint.Lib.N14_1FinTrcBweDefs

/-!
# The backward comparison: surgery on the left curve, gluing of right curves, the right curves of the pictures

**`surgL : SurgL`**, **`glueR : GlueR`**, **`picR : PicR`**, from the general statements of `N14_1FinTrcSrlGen.lean`; and
`shortPic : ShortPic`, the statement of the forward comparison with the corrected `Pic`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [-instance] curveTopology

/-- The numbers of the right test. -/
theorem right_lev {a θ : ℝ} (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < Real.pi / 8) {n : ℕ} (hn : ⌈a⌉₊ + 1 ≤ n) :
    Lev n 1 (fun _ => rayBox θ) (fun _ => rext a θ) fun _ => rrec a θ := by
  have hn1 : 1 ≤ n := by omega
  have hna : a + 1 ≤ n := by
    have h2 : ((⌈a⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith [Nat.le_ceil a]
  refine ⟨fun _ => rayBox_valid h0 h1, fun _ => area_low h0 h1 hn1, fun _ p hp => ?_, fun _ => rext_low ha h1 hn1,
    fun _ p hp => Or.inl (high_mono (by linarith) hp)⟩
  have := rext_low ha h1 (n := 1) le_rfl p hp
  simpa using this

/-- The numbers of the left test. -/
theorem left_lev {a σ : ℝ} (ha : 1 ≤ a) {n : ℕ} {γ : End → Curve} {G : End → EndBox}
    (d : Data a n G fun e => lextS σ a (turn e (γ e)) (G e)) :
    Lev n (5 * a) G (fun e => lextS σ a (turn e (γ e)) (G e)) fun e => lrec σ a (turn e (γ e)) (G e) :=
  ⟨d.valid, d.area, d.low5, d.low, fun _ _ hp => Or.inl (high_mono (by linarith [d.big]) hp)⟩

/-- **Surgery on the left curve.** -/
theorem surgL : SurgL := by
  refine ⟨1, le_rfl, fun a ha θ h0 h1 γ hγ G hG => ?_⟩
  obtain ⟨σ₀, hs, h⟩ := left_data ha h0 h1 hγ hG
  refine ⟨σ₀, hs, fun σ hσ hσ' => ⟨0, ⌈5 * a⌉₊, ENNReal.zero_ne_top, fun n hn x xs xf e => ?_⟩⟩
  have g := surg_gen (left_lev ha (h σ hσ hσ' n hn)) ⟨xs, xf⟩ e
  rw [oth_eq]
  exact ⟨g.1, fun h2 h3 => g.2 h2.1 h3.1⟩

/-- **Gluing of right curves.** -/
theorem glueR : GlueR := by
  intro a θ ha h0 h1
  refine ⟨⌈a⌉₊ + 1, fun n hn y hy y' hy' ry ry' hr => ?_⟩
  obtain ⟨u, c, s, p, same, off, e1, e2⟩ := glue_gen (right_lev ha h0 h1 hn) ry.chord ry'.chord ry.simple ry'.simple
    (fun e => (hy e).1) (fun e => (hy' e).1) hr
  refine ⟨u, fun e => ⟨p e, ?_⟩, ⟨c, s, off _ ry.off ry'.off⟩, e1, e2⟩
  have same : recR θ n u = recR θ n y := same
  rw [same]; exact (hy e).2

/-- **The right curves of the test are right curves of the pictures.** -/
theorem picR : PicR := by
  intro a θ ha h0 h1
  refine ⟨⌈a⌉₊ + 1, fun n hn y hy ry e => ?_⟩
  obtain ⟨c, s, o⟩ := cen_curve ry.chord ry.simple ry.off n e
  exact ⟨⟨c, s, o⟩, (hy e).1, rcd_gen (right_lev ha h0 h1 hn) ⟨ry.chord.1, ry.chord.2.1⟩ (fun e => (hy e).1) e (hy e).2⟩

/-- **The left curves of the test are left curves of the pictures**, for the corrected `Pic`. -/
theorem shortPic : ShortPic := by
  obtain ⟨a₀, b, h⟩ := shortPicS
  refine ⟨a₀, b, fun a ha θ h0 h1 γ hγ G hG => ?_⟩
  obtain ⟨σ₀, hs, h⟩ := h a ha θ h0 h1 γ hγ G hG
  refine ⟨σ₀, hs, fun σ hσ hσ' => ?_⟩
  obtain ⟨M, N, hM, h⟩ := h σ hσ hσ'
  exact ⟨M, N, hM, fun n hn x hx hL e => ⟨(h n hn x hx hL e).lft, (h n hn x hx hL e).pass, (h n hn x hx hL e).rcd⟩⟩

end IGBlueprint.Lib.N14_1FinTrc
