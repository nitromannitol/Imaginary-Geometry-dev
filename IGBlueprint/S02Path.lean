import IGBlueprint.Lib.N2_4CDF
import IGBlueprint.Lib.N2_6Close
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N2_5NoDefect
import IGBlueprint.Lib.N2_1
import IGBlueprint.Lib.N2_7Run
import IGBlueprint.Lib.N2_9G
import IGBlueprint.Chordal

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §2. Use the strict-lifetime process in 2.1 and the completed experiment
for questions about landing. The field statements 2.2–3 are in S02Field. -/

def IsDrivingLaw (q : ℝ) (w : Word) (ν : Measure Drive) : Prop :=
  ∃ (e : Experiment) (X : e.space → Drive), ∃ F B,
    Evolves q w e.law F X B ∧ HasLawOn e.law (fun ω => (X ω).killed w) ν

/-- 2.1. Continuation through collisions until the full-group threshold. -/
theorem n2_1 (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.ordered) :
    (∃! ν, IsDrivingLaw q w ν) ∧
    ∀ (e : Experiment) (X : e.space → Drive) F B, Evolves q w e.law F X B →
      AEMeasurable (fun ω => (X ω).killed w) e.law ∧
      (∀ᵐ ω ∂e.law, (X ω).reciprocal w ∧ (X ω).transports w) := by
  refine ⟨?_, fun e X F B hE =>
    ⟨Lib.N2_1.aemeasurable_killed hq hE, Lib.N2_1.ae_reciprocal_transports hE⟩⟩
  obtain ⟨Ω, mΩ, P, X, -, ⟨F, B, hE⟩, -, -⟩ := Lib.StageLaw.exists_frozen_drive hq hw
  refine ⟨P.map (fun ω => (X ω).killed w),
    ⟨⟨Ω, mΩ, P⟩, X, F, B, hE, Lib.N2_1.aemeasurable_killed hq hE, rfl⟩, ?_⟩
  rintro ν ⟨e, Y, G, C, hG, -, rfl⟩
  exact Lib.N2_1.law_eq hq hw hG hE

def landing (s : Side) (i : ℕ) (a : Stage) : ℝ :=
  (a.η (sInf {t | a.toDrive.contact s i t})).re

def PositiveDensity (μ : Measure ℝ) (A : Set ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x ∈ A, 0 < f x) ∧
    μ = weight (volume.restrict A) f

/-- 2.4. First collision, allowing the threshold as the collision time. -/
theorem n2_4 (q ρ x : ℝ) (hq : 0 < q) (hx : 0 < x) :
    let μ := stageLaw q (.one .right x ρ)
    (avoid q ≤ ρ → ∀ᵐ a ∂μ, ¬ ∃ t, a.toDrive.contact .right 0 t) ∧
    (ρ < avoid q → ∀ᵐ a ∂μ, ∃ t, a.toDrive.contact .right 0 t ∧
      a.toDrive.swallows x t ∧ (a.η t).im = 0) ∧
    (ρ ≤ crit q → ∀ᵐ a ∂μ, landing .right 0 a = x) ∧
    (crit q < ρ → ρ < avoid q → PositiveDensity (μ.map (landing .right 0)) (Ioi x)) := by
  refine ⟨Lib.N2_4.conj1 q ρ x hq hx, Lib.N2_4Swallow.conj2 q ρ x hq hx, ?_, ?_⟩
  · intro hc
    exact Lib.N2_4Land.conj3_of_rat_exposed hq hx hc fun _ _ hR =>
      Lib.N2_4.ae_rat_exposed_general hq hc hx hR
  · intro hc ha
    exact Lib.N2_4Law.conj4_of_cdf hq hx hc ha (Lib.N2_4.exposure_cdf hq hx hc ha)

/-- 2.5. The mark may have zero weight. -/
theorem n2_5 (q : ℝ) (w : Word) (s : Side) (x : ℝ) (hq : 0 < q) (hw : w.ordered)
    (hx : x ∈ w.sites s) (hsep : x ∈ s.ray) (hprev : w.nearerLegal s x)
    (hn : crit q < w.cum s |x|) :
    ∀ᵐ a ∂stageLaw q w, ∀ t, a.toDrive.swallows x t → a.η t ≠ (x : ℂ) := by
  exact Lib.N2_5.n2_5_of_noDefect Lib.N2_5.seedNoDefect q w s x hq hw hx hsep hprev hn

/-- 2.6. The positive-time assertion concerns a separated extreme.
An incident extreme is already at the driver at time zero. -/
theorem n2_6 (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.ready)
    (hr : w.total .right < avoid q) (hl : -2 < w.total .left)
    (x : ℝ) (hx : IsGreatest (w.sites .right) x) :
    ∀ᵐ a ∂stageLaw q w, x = 0 ∨ (∃ t, a.toDrive.swallows x t) ∨
      (a.life < ⊤ ∧ a.toDrive.exposed x a.life.toNNReal) := by
  exact Lib.N2_6.n2_6_full q w hq hw hr hl x hx

def lastSwallowed (a : Drive) (w : Word) (s : Side) (x : ℝ) (t : ℝ≥0) : Prop :=
  x ∈ w.sites s ∧ a.swallows x t ∧
  ∀ y ∈ w.sites s, a.swallows y t → |y| ≤ |x|

/-- 2.7. Quantifying over all words includes the insertion of passive marks. -/
theorem n2_7 (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw q w, ∀ (x t), lastSwallowed a.toDrive w .right x t →
      w.nearerLegal .right x → w.cum .right x < avoid q := by
  exact Lib.N2_7.n2_7_of_core q w hq hw
    (Lib.N2_7Life.core_of_runs hq hw (Lib.N2_7Run.core_runs hq hw))

def NewRecord (a : Stage) (s : Side) (t : ℝ≥0) : Prop :=
  (a.η t).im = 0 ∧ (a.η t).re ∈ s.ray ∧
  ∀ u, u < t → (a.η u).im = 0 → s.sign * (a.η u).re < s.sign * (a.η t).re

def SimpleStage (a : Stage) : Prop :=
  InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} ∧
  (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life → (a.η t).im = 0 → ∃ s, NewRecord a s t) ∧
  ∀ s : Side, ∀ x ∈ s.ray, ∀ t, a.toDrive.swallows x t →
    NewRecord a s t ∧ |x| ≤ |(a.η t).re|

/-- 2.8. Include threshold landings in the swallowing assertion. -/
theorem n2_8 (k : ℝ) (w : Word) (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, SimpleStage a := by
  exact Lib.N2_8Four.n2_8_of_transfer k w hk hw (Lib.N2_8Transfer.simpleTransfer hk hw)

/-- 2.9. Erratum to the partial-prefix reading of (2.2). The threshold is
strictly later than this swallowing, even though the first increment is −3. -/
theorem n2_9 :
    ∃ r : ℝ, r ∈ Ioo 0 1 ∧ ∀ ε : ℝ, ε ∈ Ioo 0 (r/4) →
      Positive (stageLaw 6 ⟨[],[(1,-3),(1+ε,3)]⟩)
        {a | ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ a.toDrive.swallows 1 t ∧
          a.toDrive.swallows (1+ε) t ∧ ∀ u, u ≤ t → r < ‖a.η u - 1‖} := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Lib.N2_9.wP_hyps
  exact Lib.N2_9.n2_9_of (Lib.N2_4Swallow.conj2 6 0 1 (by norm_num) one_pos Lib.N2_9.zero_lt_avoid)
    (n2_5 6 Lib.N2_9.wP .right 1 (by norm_num) h1 h2 h3 h4 h5)

end IGBlueprint
