import IGBlueprint.Lib.N62_8Fin
import IGBlueprint.Lib.N62_6FinGoo

/-!
# Node 62.6: node 62.8 for all good samples at once

`hold_all`: 62.8 (`N62_8Fin.n62_8_of_stepsE`) for each sample of one full Borel set in place of a held stage, so the sample may be chosen after the
field. The proof is the one of 62.8 without the step which puts the held stage into the full set. (`Lib/N65_4FinIHld.lean` has the same lemma.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

/-- The sample as a held stage. -/
def heldOf (w : Word) (X : Stage) (g : HField) : HeldStage := ⟨w, fun _ => 0, g, X⟩

/-- **The contact rule for all samples of one full set.** -/
theorem hold_all {k : ℝ} (hk : flowing k) : ∃ E : Set (Word × (Stage × HField)), MeasurableSet E ∧
    (∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) ∧ (∃ S, Carrier k S ∧ ∀ p ∈ E, StageGoodD k S p.1 p.2.1 p.2.2) ∧
    ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ) (h : Ω → Fld B.U) (γ : Ω → ι → Ray),
      SameField B k P z θ h γ → ∀ᵐ x ∂P, ∀ i j, ∀ p ∈ E,
        let a := Passage.ray B.U (z i) (γ x i) k (θ i)
        let b := Passage.ray B.U (z j) (γ x j) k (θ j)
        ∀ d : Receiver, ∀ q, -2 < q → d.meets a p.1 q → d.transports k (θ j) (h x) (heldOf p.1 p.2.1 p.2.2) →
          ∀ t ∈ Ioo (0 : ℝ) 1, p.2.1.path.run t ∈ realPt '' d.base → ∀ u ∈ b.I, b.localArc u →
            d.F (p.2.1.path.run t) = pt (b.pos u) → d.continues p.2.1.path b t u := by
  obtain ⟨S, hS, hR, hRd⟩ := rigidStep hk
  obtain ⟨E, hE, hEf, hEg⟩ := stageStepD hk S hS
  refine ⟨E, hE, hEf, ⟨S, hS, hEg⟩, fun {Ω ι} _ _ B P z θ h γ hf => ?_⟩
  filter_upwards [pairStepE hk B P z θ h γ hf (testOf S) (testStep hk S hS)] with x hP'
  rintro i j ⟨W, X, G⟩ hpE a₀ b₀ d q hq hm ht t ht01 hxt
  have hGC : StageGoodD k S W X G := hEg _ hpE
  have hG := hGC.toStageGood
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := hm
  obtain ⟨x₀, hx₀, hx₀'⟩ := hxt
  intro u hu _ hut s hs v hv hvu htr hpc
  obtain ⟨pa, pb, hP⟩ := hP' i j
  set a := Passage.ray B.U (z i) (γ x i) k (θ i) with had
  set b := Passage.ray B.U (z j) (γ x j) k (θ j) with hbd
  obtain ⟨ρ, r1, r2, r3⟩ := exists_wall m0 m2 m3 ht.1 pa m6
  obtain ⟨s₁, hs₁, σ, rfl, hσ⟩ := exists_incoming m0 m2 m3 ht.1 hG.upper hG.inj ht01 hx₀ hx₀'.symm pb hu hv
    hvu hs htr hpc
  have hns := not_sameIn m2 m0 m3 hG.leaves pa pb ht01 hx₀ r1 r2 r3 hs₁ hσ
  have hab : a.pos (ρ x₀) = b.pos (σ t) := pt_inj (by rw [← (r3 x₀ hx₀).2, hx₀', hut])
  obtain ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, bA, bC, hat⟩ :=
    hP (ρ x₀) (r3 x₀ hx₀).1 (σ t) hu hab hns
  have hpic : Picture k (θ j) (h x) W X G d q A C t x₀ s' t' :=
    { pos := m0, read := m1, cont := m2, inj := m3, diff := m4, lift := m5, maps := ht.1, field := ht.2,
      time := ht01, base := hx₀, at_ := hx₀'.symm, wall := wall_push hx₀ r1 r2 r3 tA,
      incoming := in_push hs₁ hσ tC, pathA := tA.pb, pathC := tC.pb, fresh := hfr
      offset := by
        rw [← tC.fwd.1, hbd]
        show -(θ j) * chi k - ((0 : ℤ) : ℝ) * _ = _
        push_cast; ring }
  obtain ⟨D, hD, hDv⟩ := heightStep hk S (θ j) q t x₀ s' t' (h x) W X G d A C hG hpic hrl bA bC
  have hlam : 0 < lam k := N18_1Fin.lam_pos hk.1
  have hpos : 0 < d.s.opp.sign * D := by rw [hDv]; exact mul_pos hlam (by linarith)
  have hopp : d.s.opp.opp = d.s := by cases d.s <;> rfl
  have hwt : d.s.opp.sign * D / lam k - 2 = q := by rw [hDv]; field_simp; ring
  obtain ⟨r, hr, τ, hτ, hCr⟩ := mergeStepE hk S (θ j) q t x₀ s' t' (h x) W X G d A C hR hRd hG
    hGC.moves hpic (fun hmk => hGC.passive d.s d.base q m1 x₀ hx₀ hmk t ht01 hx₀'.symm) hq hO (tA.pos ▸ haO) ⟨D, hD⟩
    fun V hV hc N hN => by
      have := hat _ D hD hpos V hV hc N hN
      rwa [hopp, hwt] at this
  subst hτ
  obtain ⟨r', hr', τ', hτ', hCb⟩ := out_push hr hCr tC.symm
  obtain ⟨c1, c2, c3, c4⟩ := out_of_carried m2 ht.1 pb ht01.1.le hr' hCb
  rw [hτ'] at c2 c4
  exact ⟨r', hr', τ' r', c1, c2, c3, c4⟩

end IGBlueprint.Lib.N62_6Fin
