import IGBlueprint.Lib.N65_3FinFot
import IGBlueprint.Lib.N72_8FinFrhChg

/-!
# Node 72.8, B2: at a backward wall of the weight `k - 4` two rays go on together

`back_good`: `N65_3Fin.back_ray` for all samples of one full Borel set at once, with the conclusion of the contact rule: `a` and `b` have the same angle, so with the gap zero they go
on together. `back_dense`: for the listed rays of a field with the exact law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Ftr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath Co)
open IGBlueprint.Lib.N62_8Fin (Carried)
open IGBlueprint.Lib.N65_3Fin (Backed Pic back_zero)

/-- **At a backward wall of the weight `k - 4` the rays go on together**, for all samples of one full set. -/
theorem back_good {k : ℝ} (hk : flowing k) : ∃ E : Set (Word × (Stage × HField)), MeasurableSet E ∧
    (∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) ∧
    ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ) (h : Ω → Fld B.U) (γ : Ω → ι → Ray),
      SameField B k P z θ h γ → ∀ᵐ x ∂P, ∀ i j, ∀ w X G, (w, (X, G)) ∈ E →
        let a := Passage.ray B.U (z i) (γ x i) k (θ i)
        let b := Passage.ray B.U (z j) (γ x j) k (θ j)
        ∀ (R : Receiver) (τ β : ℝ), Backed k (θ j) (h x) ⟨w, fun _ => 0, G, X⟩ a b R τ β → Co a.pos b.pos τ β := by
  obtain ⟨S, hS, hR, hRd⟩ := N62_8Fin.rigidStep hk
  obtain ⟨E, hE, hEf, hEg⟩ := N62_8Fin.stageStepD hk S hS
  refine ⟨E, hE, hEf, fun {Ω ι} _ _ B P z θ h γ hf => ?_⟩
  filter_upwards [N62_8Fin.pairStepE hk B P z θ h γ hf (N62_8Fin.testOf S) (N62_8Fin.testStep hk S hS)] with x hP i j w X G hpE
  have hG := (hEg _ hpE).toStageGood
  intro a b R τ β ⟨m0, m1, m2, m3, m4, m5, ⟨hF, hfd⟩, x₀, hx₀, ρ, hρ, r1, r2, r3, t, ht, hxt, s, hs, σ, hσt, hσ⟩
  subst hρ hσt
  obtain ⟨pa, pb, hP⟩ := hP i j
  let R' : Receiver := { R with s := R.s.opp }
  have hσ' : Carried R' X.path b s t σ := ⟨hσ.cont, hσ.mono, hσ.mem⟩
  have hns := N62_8Fin.not_sameIn (d := R') m2 m0 m3 hG.leaves pa pb ht hx₀ r1 r2 r3 hs hσ'
  have hct := hσ.mem t ⟨hs.2.le, le_rfl⟩
  have hab : a.pos (ρ x₀) = b.pos (σ t) := N62_8Fin.pt_inj (by rw [← (r3 x₀ hx₀).2, ← hxt, hct.2.2])
  obtain ⟨A, C, s', t', O, -, -, tA, tC, hfr, hrl, bA, bC, -⟩ := hP (ρ x₀) (r3 x₀ hx₀).1 (σ t) hct.2.1 hab hns
  have hpic : Pic k (θ j) (h x) w X G R (k - 4) A C t x₀ s' t' :=
    { pos := m0, read := m1, cont := m2, inj := m3, diff := m4, lift := m5, maps := hF, field := hfd,
      time := ht, base := hx₀, at_ := hxt, wall := N62_8Fin.wall_push (d := R') hx₀ r1 r2 r3 tA,
      incoming := N62_8Fin.in_push hs hσ tC, arcA := hfr.1.1, pathC := tC.pb, fresh := hfr.2.1, meet := hfr.2.2
      offset := by
        rw [← tC.fwd.1]
        show -(θ j) * chi k - ((0 : ℤ) : ℝ) * _ = _
        push_cast; ring }
  have hsg := N28_2Fin.signed_tr tA.symm tC.symm (back_zero hk hG hpic hrl bA bC)
  have hr := N28_2Fin.rule_tr tA.symm tC.symm hrl
  obtain ⟨u, hu, ς, h1, h2⟩ := (N28_2Fin.matchedOut_iff pa pb (r3 x₀ hx₀).1 hct.2.1).1 (((hr.2.1 R.s 0 hsg).2.2.2.1).1 (mul_zero _))
  exact ⟨u, hu, ς, h1, h2.cont, h2.mono, h2.pos⟩

/-- The same for the listed rays of the half-plane, with a list of angles. -/
theorem back_dense {k : ℝ} (hk : flowing k) : ∃ E : Set (Word × (Stage × HField)), MeasurableSet E ∧
    (∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) ∧
    ∀ {b : Steps}, b.valid → ∀ {z : ℕ → ℂ}, denseList hWin z → ∀ {ι : Type} [Countable ι] (θ : ι → ℝ), ∀ᵐ h ∂b.law, ∀ (i j : ℕ) (m n : ι), ∀ w X G, (w, (X, G)) ∈ E →
      ∀ (R : Receiver) (τ β : ℝ), Backed k (θ n) h ⟨w, fun _ => 0, G, X⟩ (Passage.ray hWin (z i) (halfRay k (θ m) b (z i) h) k (θ m))
        (Passage.ray hWin (z j) (halfRay k (θ n) b (z j) h) k (θ n)) R τ β →
          Co (Passage.ray hWin (z i) (halfRay k (θ m) b (z i) h) k (θ m)).pos (Passage.ray hWin (z j) (halfRay k (θ n) b (z j) h) k (θ n)).pos τ β := by
  obtain ⟨E, h1, h2, h3⟩ := back_good hk
  refine ⟨E, h1, h2, fun {b} hb {z} hz {ι} _ θ => ?_⟩
  filter_upwards [h3 (.proper hWin b.mean) b.law (fun i : ℕ × ι => z i.1) (fun i => θ i.2) id (fun h i => halfRay k (θ i.2) b (z i.1) h)
    (Frh.same_back hk hb hz θ measurable_id Measure.map_id)] with h h4 i j m n w X G hE R τ β hB
  exact h4 (i, m) (j, n) w X G hE R τ β hB

end IGBlueprint.Lib.N72_8Fin.Ftr
