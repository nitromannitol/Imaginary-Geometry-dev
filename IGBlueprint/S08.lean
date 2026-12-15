import IGBlueprint.Updates

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §8. Motion and splitting of vertices. Use coincident marks in the limit
to encode a split with fixed increments summing to the original increment. -/

def position (w : Word) (s : Side) (i : ℕ) := ((w.atSide s).getD i (0,0)).1

def Moving (w : Word) (v : ℕ → Word) : Prop :=
  w.ready ∧ (∀ n, (v n).ready) ∧
  (∀ n s, ((v n).atSide s).map Prod.snd = (w.atSide s).map Prod.snd) ∧
  (∀ n s i, position w s i = 0 ↔ position (v n) s i = 0) ∧
  ∀ s i, Tendsto (fun n => position (v n) s i) atTop (𝓝 (position w s i))

def SplitAt (w : Word) (v : ℕ → Word) (x : ℝ) : Prop :=
  x ≠ 0 ∧ ∃ s i j, position w s i = x ∧ position w s j = x ∧
    ∃ n, position (v n) s i ≠ position (v n) s j

def AllowedSplits (k : ℝ) (w : Word) (v : ℕ → Word) : Prop :=
  ∀ x, SplitAt w v x → ∀ᵐ c ∂chordal k w, x ∉ c.realTrace

def Wall.moving (u : Wall) (v : ℕ → Wall) : Prop :=
  u.valid ∧ (∀ n, (v n).valid ∧ (v n).bottom = u.bottom ∧
    (v n).steps.map Prod.snd = u.steps.map Prod.snd) ∧
  ∀ i : ℕ, Tendsto (fun n => ((v n).steps.getD i (0,0)).1) atTop
    (𝓝 (u.steps.getD i (0,0)).1)

def HighProb {X : Type} [MeasurableSpace X] (P : ℕ → Measure X) (E : ℕ → X → Prop) : Prop :=
  Tendsto (fun n => P n {x | ¬ E n x}) atTop (𝓝 0)

def Align (ε : ℝ) (a b : Stage) : Prop :=
  ∃ d : ℝ≥0, 0 < d ∧ |(d : ℝ) - 1| ≤ ε ∧
    b.life = (d : ℝ≥0∞)^2 * a.life ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life →
      b.η (d^2*t) = (d : ℂ) * a.η t ∧ b.W (d^2*t) = d * a.W t

def JoinedStages (k : ℝ) (w : Word) (v : ℕ → Word) (J : ℕ → Measure (Stage × Stage)) : Prop :=
  ∀ n, Coupling (J n) (stageLaw k w) (stageLaw k (v n))

def Wall.shieldLimit (u : Wall) (v : ℕ → Wall) (k : ℝ) (s : Side) (c : Curve) : Prop :=
  WeakFor Curve.fd atTop (fun n => shieldLaw k s (v n) c) (shieldLaw k s u c)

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
  sorry

/-- 8.2. No restriction at the near end. -/
theorem n8_2 (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Tendsto b atTop atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M := by
  sorry

def Word.lastLeft (w : Word) (L : ℝ) : Word :=
  ⟨w.left ++ [(-L,-2 - w.total .left)], w.right⟩

def Beyond (w : Word) (B : ℝ) : Prop := ∀ x ∈ w.marks, |x| < B

def CommonCut (B L : ℝ) (a b : Stage) : Prop :=
  ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < b.life ∧
    (∀ u, u ≤ t → a.η u = b.η u ∧ a.W u = b.W u) ∧
    (∀ u : ℝ≥0, t ≤ u → B < ‖a.η u‖ ∧ B < ‖b.η u‖) ∧
    (b.life < ⊤ → ∃ x : ℝ, x ≤ -L ∧ b.endPoint = realPt x)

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
  sorry

/-- 8.4. No restriction at the far end. -/
theorem n8_4 (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.bottom < 0) (a : ℕ → ℝ)
    (hc : ∀ n, 0 < a n ∧ ∀ i, a n < u.pos i) (ha : Tendsto a atTop (𝓝 0)) :
    u.shieldLimit (fun n => u.changeBottom (a n)) k .left M := by
  sorry

end IGBlueprint
