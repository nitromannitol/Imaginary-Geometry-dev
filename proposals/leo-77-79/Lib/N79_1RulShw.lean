import IGBlueprint.Lib.N79_1RulShwCht
import IGBlueprint.Lib.N79_1RulNulBnk
import IGBlueprint.Lib.N79_1RulHldPts
import IGBlueprint.Lib.N79_1RulBasCov
import IGBlueprint.Lib.N79_1CovHlf
import IGBlueprint.Lib.N79_1RulMrk

/-!
# Step 1b of 79.1: `ShowStep` from `CopyMeetStep`

The held line and its next copy are an ordered pair without a common arc (`copy_pair`; the contacts on the inner edge and the marks are proved).
So in every time interval there is a time at which the line is in the open strip and off its next copy. There the gap between the two lines, which
contains no lift, is on the left side of the line, and `upper_chart` gives a chart there. The side is always the left one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulShw

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1RulHld (Arm CopyMeetStep arm_of copy_pair held_graph)
open IGBlueprint.Lib.N79_1RulOrd (Pair full graph_of)
open IGBlueprint.Lib.N79_1Rul (InAll onHeld held receiveStep)
open IGBlueprint.Lib.N79_1Rul.Rai (Bank clear)

variable {I : AnnularCut} {A : Curve} {e Y : ℝ}

/-- **A chart on the left side** at a time at which the line is in the open strip and below its next copy. -/
theorem bank_at (hI : I.marked) (P : Arm A e I.modulus Y) (h : Below (ext A) (deck 1 ∘ ext A)) {τ : ℝ} (h0 : ext A τ ∈ I.openStrip)
    (h1 : ext A τ ∉ range (deck 1 ∘ ext A)) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (hτ : τ ∈ Ioo u v) :
    ∃ (r : ℝ) (f : ℂ → ℂ), Bank I A .left u v r f := by
  have hp1 : ProperLine (deck 1 ∘ ext A) := N29_2.properLine_deck P.proper 1
  obtain ⟨-, hD, -, hcov, -⟩ := hp1.sides
  have h2 : ext A τ ∈ downSet (deck 1 ∘ ext A) := by
    have h3 : ext A τ ∈ upSet (deck 1 ∘ ext A) ∪ downSet (deck 1 ∘ ext A) := by rw [hcov]; exact h1
    exact h3.resolve_left (N29_5Fin.Below.down h P.proper τ)
  obtain ⟨r, Φ, ρ, hr, hc, hi, hd, hm, hreal, hmono⟩ := upper_chart P.proper τ
    (Filter.inter_mem (hD.mem_nhds h2) (N79_1RulNul.isOpen_strip.mem_nhds h0)) (Ioo_mem_nhds hτ.1 hτ.2)
  have mid : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → ext A s = value (A.run s) := fun hs => Arm.ext_mid ⟨hs.1.le, hs.2.le⟩
  have hin : ∀ x ∈ Icc (-r) r, ρ x ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨hu.trans_lt (hreal x hx).1.1, (hreal x hx).1.2.trans_le hv⟩
  have hρ : ∀ x ∈ Icc (-r) r, ∀ s ∈ Ioo (0 : ℝ) 1, Φ (x : ℝ) = value (A.run s) → ρ x = s := fun x hx s hs he =>
    P.proper.inj (by rw [← (hreal x hx).2, he, mid hs])
  refine ⟨r, Φ, hr, hc, hi, hd, fun z hz => ?_, fun x hx => ?_, fun x hx y hy hxy s hs t ht e1 e2 => ?_⟩
  · obtain ⟨⟨h3, h4⟩, h5⟩ := hm hz
    exact (N79_1RulNul.clear_iff hI P).2 ⟨h4, N79_1Rul.Nea.gap_free P.proper h ⟨h5, h3⟩⟩
  · exact ⟨ρ x, (hreal x hx).1, (hreal x hx).2.trans (mid (hin x hx))⟩
  · show s < t
    rw [← hρ x hx s hs e1, ← hρ y hy t ht e2]; exact hmono hx hy hxy

/-- **`ShowStep` from `CopyMeetStep`.** -/
theorem showStep_of (h : CopyMeetStep) : N79_1Rul.Rai.ShowStep := by
  intro p hp hL I hI hs hm second
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hB : N79_1RulHld.CopyBaseStep := N79_1RulBas.copyBaseStep_of N79_1Cov.coverHalf
  filter_upwards [held_graph hI (hL I hI hs) (receiveStep I hI _), ae_restrict_of_ae (h p hp hL I hI hs),
    ae_restrict_of_ae (hB p hp hL I hI hs), ae_restrict_of_ae (N79_1RulMrk.markStep p hp hL I hI hs)] with ω g h1 h2 h3 u v hu huv hv
  obtain ⟨m1, -, m3⟩ := h3 _ _ g
  have hP := copy_pair hp hM g (h1 _ _ g) (h2 _ _ g) m1 m3
  have G := graph_of hM g
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := g
  have P := arm_of hM a1 a2 a3 a4 a5
  change ∃ (e : Side) (r : ℝ) (f : ℂ → ℂ), Bank I (held second (I.experiment p ω)) e u v r f
  set A := held second (I.experiment p ω)
  have e0 : (full p (!second) 0 A).pos = ext A := funext fun t => N79_1RulOrd.deck_zero _
  have hb : Below (ext A) (deck 1 ∘ ext A) := by
    have h4 := hP.lower
    have h5 : Below (full p (!second) 0 A).pos (full p (!second) 1 A).pos := ⟨h4.1, h4.2.1⟩
    rw [e0] at h5; exact h5
  -- a time in the open strip
  obtain ⟨r, hr, hrb⟩ := m3 u v hu huv hv
  have hin : ∀ t ∈ Ioo u v, t ∈ Ico (0 : ℝ) 1 := fun t ht => ⟨hu.trans ht.1.le, ht.2.trans_le hv⟩
  have hpos : 0 < (ext A r).re := by
    refine lt_of_le_of_ne (G.re_mid (hin r hr)).1 fun h4 => hrb ?_
    rw [← G.pt_ext ⟨(hin r hr).1, (hin r hr).2.le⟩]; exact ⟨_, h4.symm, rfl⟩
  have hev : ∀ᶠ t in 𝓝 r, t ∈ Ioo u v ∧ 0 < (ext A t).re :=
    (eventually_mem_set.2 (Ioo_mem_nhds hr.1 hr.2)).and ((Complex.continuous_re.comp P.proper.cont).continuousAt.eventually (lt_mem_nhds hpos))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨τ, hτ, hoff⟩ := exists_apart hP (show r < r + ε / 2 by linarith)
  obtain ⟨h6, h7⟩ := hball (y := τ) (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2])
  rw [e0] at hoff
  obtain ⟨q, f, hf⟩ := bank_at hI P hb ⟨h7, (G.re_mid (hin τ h6)).2⟩ hoff hu hv h6
  exact ⟨.left, q, f, hf⟩

end IGBlueprint.Lib.N79_1RulShw
