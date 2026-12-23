import IGBlueprint.Lib.N62_8Fin

/-!
# Node 65.4, `RideStep`: the contact rule for all good samples at once

`hold_good`: 62.8 (`N62_8Fin.n62_8_of_stepsE`) for each sample of one full Borel set in place of a held stage. The sample may be chosen after the field. The proof is the one of
62.8; only the step which puts the held stage in the full set is left out. The data are given as in `N65_3Fin.Backed` (`Faced`), with clocks in place of equal curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

/-- The sample as a held stage. -/
def heldOf (w : Word) (X : Stage) (g : HField) : HeldStage := ⟨w, fun _ => 0, g, X⟩

/-- The receiver data in the form of `N65_3Fin.Backed`: a wall function on the base and the clock of the incoming arc. The wall runs to the side `R.s`. -/
structure Faced (k θ : ℝ) {U : Window} (h : Fld U) (w : Word) (X : Stage) (G : HField) (a b : Passage) (R : Receiver) (q x₀ t s : ℝ)
    (ρ σ : ℝ → ℝ) : Prop where
  pos : 0 < R.radius
  low : -2 < q
  read : OpenReading w R.s R.base q
  cont : ContinuousOn R.F R.rim
  inj : InjOn R.F R.rim
  diff : DifferentiableOn ℂ (localCoord R.F) (points R.cap)
  lift : Lift (points R.cap) (localCoord R.F) R.arg
  trans : R.transports k θ h (heldOf w X G)
  base : x₀ ∈ R.base
  wcont : ContinuousOn ρ R.base
  wmono : StrictMonoOn (fun x => R.s.sign * ρ x) R.base
  wall : ∀ x ∈ R.base, ρ x ∈ a.I ∧ R.F (realPt x) = pt (a.pos (ρ x))
  time : t ∈ Ioo (0 : ℝ) 1
  at_ : X.path.run t = realPt x₀
  lt : s ∈ Ico 0 t
  inc : Carried R X.path b s t σ

/-- **The contact rule for all samples of one full set.** -/
theorem hold_good {k : ℝ} (hk : flowing k) : ∃ E : Set (Word × (Stage × HField)), MeasurableSet E ∧
    (∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) ∧ (∀ p ∈ E, p.1.ready ∧ p.2.1.path.trace ⊆ closure half) ∧
    ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ) (h : Ω → Fld B.U) (γ : Ω → ι → Ray),
      SameField B k P z θ h γ → ∀ᵐ x ∂P, ∀ i j, ∀ w X G, (w, (X, G)) ∈ E →
        let a := Passage.ray B.U (z i) (γ x i) k (θ i)
        let b := Passage.ray B.U (z j) (γ x j) k (θ j)
        ∀ R q x₀ t s ρ σ, Faced k (θ j) (h x) w X G a b R q x₀ t s ρ σ → ∃ r ∈ Ioo t 1, ∃ τ, τ t = σ t ∧ Carried R X.path b t r τ := by
  obtain ⟨S, hS, hR, hRd⟩ := rigidStep hk
  obtain ⟨E, hE, hEf, hEg⟩ := stageStepD hk S hS
  refine ⟨E, hE, hEf, fun p hp => ⟨(hEg p hp).ready, (hEg p hp).upper⟩, fun {Ω ι} _ _ B P z θ h γ hf => ?_⟩
  filter_upwards [pairStepE hk B P z θ h γ hf (testOf S) (testStep hk S hS)] with x hP' i j W X G hpE
  have hGC : StageGoodD k S W X G := hEg _ hpE
  have hG := hGC.toStageGood
  intro a b d q x₀ t s ρ σ F
  obtain ⟨pa, pb, hP⟩ := hP' i j
  have hx₀ := F.base
  have ht01 := F.time
  have r1 := F.wcont
  have r2 := F.wmono
  have r3 := F.wall
  have hσ := F.inc
  have hct := hσ.mem t ⟨F.lt.2.le, le_rfl⟩
  have hns := not_sameIn F.cont F.pos F.inj hG.leaves pa pb ht01 hx₀ r1 r2 r3 F.lt hσ
  have hab : a.pos (ρ x₀) = b.pos (σ t) := pt_inj (by rw [← (r3 x₀ hx₀).2, ← F.at_, hct.2.2])
  obtain ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, bA, bC, hat⟩ := hP (ρ x₀) (r3 x₀ hx₀).1 (σ t) hct.2.1 hab hns
  have hpic : Picture k (θ j) (h x) W X G d q A C t x₀ s' t' :=
    { pos := F.pos, read := F.read, cont := F.cont, inj := F.inj, diff := F.diff, lift := F.lift, maps := F.trans.1, field := F.trans.2,
      time := ht01, base := hx₀, at_ := F.at_, wall := wall_push hx₀ r1 r2 r3 tA,
      incoming := in_push F.lt hσ tC, pathA := tA.pb, pathC := tC.pb, fresh := hfr
      offset := by
        rw [← tC.fwd.1]
        show -(θ j) * chi k - ((0 : ℤ) : ℝ) * _ = _
        push_cast; ring }
  obtain ⟨D, hD, hDv⟩ := heightStep hk S (θ j) q t x₀ s' t' (h x) W X G d A C hG hpic hrl bA bC
  have hlam : 0 < lam k := N18_1Fin.lam_pos hk.1
  have hpos : 0 < d.s.opp.sign * D := by rw [hDv]; exact mul_pos hlam (by linarith [F.low])
  have hopp : d.s.opp.opp = d.s := by cases d.s <;> rfl
  have hwt : d.s.opp.sign * D / lam k - 2 = q := by rw [hDv]; field_simp; ring
  obtain ⟨r, hr, τ, hτ, hCr⟩ := mergeStepE hk S (θ j) q t x₀ s' t' (h x) W X G d A C hR hRd hG
    hGC.moves hpic (fun hmk => hGC.passive d.s d.base q F.read x₀ hx₀ hmk t ht01 F.at_) F.low hO (tA.pos ▸ haO) ⟨D, hD⟩
    fun V hV hc N hN => by
      have := hat _ D hD hpos V hV hc N hN
      rwa [hopp, hwt] at this
  subst hτ
  obtain ⟨r', hr', τ', hτ', hCb⟩ := out_push hr hCr tC.symm
  exact ⟨r', hr', τ', hτ', hCb⟩

end IGBlueprint.Lib.N65_4Fin
