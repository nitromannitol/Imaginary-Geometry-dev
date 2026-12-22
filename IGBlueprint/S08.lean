import IGBlueprint.S08Data
import IGBlueprint.Updates
import IGBlueprint.Lib.N8_1_n8_1_strict
import IGBlueprint.Lib.N8_2ArcEnd
import IGBlueprint.Lib.N8_3_n8_3_strict
import IGBlueprint.Lib.N8_4UpMatch
import IGBlueprint.Lib.N8_4SmallFirst
import IGBlueprint.Lib.N8_4FarLimit
import IGBlueprint.Lib.N8_4Integrate

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 8.1. Terminal hit labels may require different dilations. The second
clause is in closed Jordan coordinates on the fixed side disk. -/
theorem n8_1 (k : ℝ) (hk : ordinary k) :
    (∀ (w : Word) (v : ℕ → Word), Moving w v → AllowedSplits k w v →
      ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
        JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
        HighProb J (fun n p => Align (ε n) p.1 p.2)) ∧
    (∀ (u : Wall) (v : ℕ → Wall) (s : Side), u.moving v →
      WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map shield)
        ((directWalkLaw k s u).map shield) ∧
      ∀ c, Middle c → u.shieldLimit v k s c) := by
  exact IGBlueprint.Lib.N8_1StageAlign.n8_1_strict k hk

/-- 8.2. No restriction at the near end. -/
theorem n8_2 (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Tendsto b atTop atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M := by
  exact IGBlueprint.Lib.N8_2Arc.n8_2_strict k hk M hm u hu h b hc hb

/-- 8.3. The same sequence of couplings works for every fixed old radius.
Agreement concerns the stopped trace and its capacity driver. Mark locations
are themselves allowed to change. -/
theorem n8_3 (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hw : Moving w v) (hd : ∀ x, ¬ SplitAt w v x) (ht : ∀ s, -2 < w.total s)
    (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (v n) (L n)) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w (fun n => (v n).lastLeft (L n)) J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => p.1.life < ⊤ → Align (ε n) p.1 p.2) ∧
      ∀ B, Beyond w B → HighProb J (fun n p => p.1.life = ⊤ → CommonCut B (L n) p.1 p.2) := by
  exact IGBlueprint.Lib.N8_3.Root.n8_3_strict k hk w v L hw hd ht hL hb

/-- 8.4. No restriction at the far end. -/
theorem n8_4 (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.bottom < 0) (a : ℕ → ℝ)
    (hc : ∀ n, 0 < a n ∧ ∀ i, a n < u.pos i) (ha : Tendsto a atTop (𝓝 0)) :
    u.shieldLimit (fun n => u.changeBottom (a n)) k .left M := by
  exact IGBlueprint.Lib.N8_4.integrateAndMap hk
    (IGBlueprint.Lib.N8_4.upMatch hk (IGBlueprint.Lib.N8_4.smallFirst hk))
    (IGBlueprint.Lib.N8_4.downLimit hk) M hm u hu h a hc ha

end IGBlueprint
