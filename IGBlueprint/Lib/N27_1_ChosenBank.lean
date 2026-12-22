import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1_ReceiverStrip
import IGBlueprint.Lib.N27_1_TailSide
import IGBlueprint.Lib.N27_1_StripWindow
import IGBlueprint.Lib.N27_1_FixBank

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem ChosenBank {a : Passage} {T : ℝ} {f : Flattening} {e : Side} {s : ℝ}
    (ha : a.isolatedIn (a.I ∩ Iic T) s)
    (ht : s < T) (hf : f.straight a s)
    {z : ℕ → ℂ} (hs : ∀ᶠ n in atTop, e.sign * (f.F (z n)).im < 0)
    {g : ℕ → ℂ → ℂ}
    (hsh : ∀ V ∈ 𝓝 (a.pos s), ∀ᶠ n in atTop, MapsTo (g n) (closure trialDisk) V)
    (hc : ∀ᶠ n in atTop, ContinuousOn (g n) (closure trialDisk) ∧
      InjOn (g n) (closure trialDisk) ∧ DifferentiableOn ℂ (g n) trialDisk ∧
      g n Complex.I = z n ∧ ∀ w ∈ closure trialDisk, g n w ∈ a.earlier T ↔ w.im = 0) :
    ∀ᶠ n in atTop, Disjoint (g n '' trialDisk) (a.earlier T) ∧
      ∃ L, readyBank a T e (g n) L := by
  obtain ⟨hDo, hDv, hDI, hDc, hDr⟩ := TrialDisk
  obtain ⟨l, r, hsl, h⟩ := ReceiverStrip ha ht hf
  have hW := StripWindow ha ht hf hsl h
  have hc' : ∀ᶠ n in atTop, ContinuousOn (g n) (closure trialDisk) ∧ g n Complex.I = z n ∧
      ∀ w ∈ closure trialDisk, 0 < w.im → g n w ∉ a.earlier T :=
    hc.mono fun n hn => ⟨hn.1, hn.2.2.2.1, fun w hw h0 hmem =>
      h0.ne' ((hn.2.2.2.2 w hw).1 hmem)⟩
  have htail := TailSide ha ht hf hs hDv.closure (subset_closure hDI) hsh hc'
  filter_upwards [hc, htail, hsh _ hW] with n hn hsn hmaps
  obtain ⟨hgc, hgi, hgd, -, hge⟩ := hn
  refine ⟨disjoint_left.2 ?_, FixBank h hf.1 hgc hgi hgd hsn fun x hx => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩ hmem
    have h0 : 0 < w.im := hw.1
    exact h0.ne' ((hge w (subset_closure hw)).1 hmem)
  · have hxK : (x:ℂ) ∈ closure trialDisk := (hDr x).2 hx
    exact hmaps hxK ((hge _ hxK).2 (Complex.ofReal_im x))

end IGBlueprint.Lib.N27_1
