import IGBlueprint.Lib.N8_3S58A
import IGBlueprint.Lib.N8_3S58B
import IGBlueprint.Lib.N8_3S58C

/-!
# Node 8.3, S58: after a later live cut, a return forces the restarted walk near a passive point
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint InteractingSLE IGBlueprint.Lib.StageMarkov
open QuantumZipper (Hbar fwdMapInv)

theorem disk_entry (y : Word) {c : Stage} (hc : c ∈ IGBlueprint.Lib.N4_6Gen.Gen)
    {s q u : ℝ≥0} (hq : (q : ℝ≥0∞) < c.life) (hsq : s ≤ q) (hqu : q ≤ u)
    {A B D : ℝ} (hA : 0 < A) (ha : A ≤ D) (hB : 0 < B) (hD : 4 * B < D)
    (hsmall : ∀ r ≤ s, ‖c.η r‖ ≤ D)
    (hout : ∀ r, s ≤ r → r ≤ q → 4 * B < ‖c.η r‖) (hu : ‖c.η u‖ ≤ B) :
    IGBlueprint.Lib.StrongMarkov.rpathAt y (fun _ => q) c ∈
      nearSet (1440 * D) (passR A c q - c.W q) (passL A c q - c.W q) := by
  obtain ⟨v, hv, hn⟩ := live_return hc hq hqu hB hu
  have hmem := tip_in_restart y hc hv
  have hW : Continuous c.W := hc.1.1.1
  have hW0 : c.W 0 = 0 := hc.1.2.1
  have hg := IGBlueprint.Lib.N4_6Gen.generated_of_mem hc
  have hlt : (v : ℝ≥0∞) < c.life - q := by
    rw [lt_tsub_iff_left, ← ENNReal.coe_add]; exact hv
  have hz : Zhan.shiftTip c.W q v ∈ Hbar :=
    IGBlueprint.Lib.N5_4.shiftTip_mem_Hbar hg hW hW0 hlt
  have himg : extendFrom QuantumZipper.H (c.unzip q) (Zhan.shiftTip c.W q v) = c.η (q + v) :=
    IGBlueprint.Lib.StageMarkov.stage_extendFrom_shiftTip hg hW hW0 hv
  have h6 := stage_bands hc hq hsq hA ha hD hsmall hout
  have h := chart58 hc hq hB (show (0 : ℝ) < 20 * D by linarith) h6 hz (by rw [himg]; exact hn)
  refine ⟨_, hmem, ?_⟩
  rw [show (1440 : ℝ) * D = 72 * (20 * D) by ring]
  exact h

/-- S58 (deterministic). After a later live cut, a return to radius `B` forces the walk restarted
at the cut to come within `C √L` of one of the two passive points. -/
theorem s58 (B b lam A : ℝ) (hB1 : 1 ≤ B) (hb : 0 < b) (hb' : b < 1 / 60) (hlam : 0 < lam)
    (hlam' : lam < 1 / 8) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in atTop, ∀ y : Word, ∀ c ∈ IGBlueprint.Lib.N4_6Gen.Gen,
      ∀ q u : ℝ≥0, c ∈ testSet B b lam A L q → q ≤ u → ‖c.η u‖ ≤ B →
        IGBlueprint.Lib.StrongMarkov.rpathAt y (fun _ => q) c ∈
          nearSet (C * Real.sqrt L) (passR A c q - c.W q) (passL A c q - c.W q)  := by
  refine ⟨1440, by norm_num, ?_⟩
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (max A (5 * B))] with L hL
  intro y c hc q u hcq hqu hu
  obtain ⟨hq, ⟨s, hsq, hs, hfirst, hout⟩, -⟩ := hcq
  have hA' : A ≤ Real.sqrt L := (le_max_left _ _).trans hL
  have h5 : 5 * B ≤ Real.sqrt L := (le_max_right _ _).trans hL
  refine disk_entry y hc hq hsq hqu hA hA' (by linarith) (by linarith) (fun r hr => ?_) hout hu
  rcases hr.lt_or_eq with h | h
  · exact (hfirst r h).le
  · rw [h, hs]

end IGBlueprint.Lib.N8_3
