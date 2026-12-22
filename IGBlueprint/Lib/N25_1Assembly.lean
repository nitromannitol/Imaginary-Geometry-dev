import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N25_1Locality

/-! Assembly of Node 25.1 from the statement of Node 22.1. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
open LQGMetric

namespace IGBlueprint.Lib.N25_1

/-- Node 25.1 with the statement of Node 22.1 as a hypothesis. The frozen
definitions of the labelled germ and of its mean unfold to this form. -/
theorem n25_1_of_n22_1 {Ω : Type} [MeasurableSpace Ω]
    (b : Background) (k : ℝ) (P : Measure Ω) (n l : ℕ)
    (z : Fin n → ℂ) (θ : Fin n → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Fin n → Ray) (s : Ω → Schedule n l)
    (hf : OrdinaryFamily b k P z θ h γ) (ha : Schedule.adapted b.U z P γ s .all)
    (h22 : N22_1Hyp) (d : Disclosure) :
    let Z := fun x => Schedule.record b.U z (γ x) (s x) d
    let A := fun x => Schedule.outside b.U z (γ x) (s x)
    let P₁ := P.restrict {x | Schedule.positive (s x)}
    let P₀ := P.restrict {x | ¬ Schedule.positive (s x)}
    let G := fun (Q : Measure Ω) => ⨅ m : ℕ, readSigma Q (fun x =>
      (Z x, (⟨gridWin b.U (b.wall (A x)) m,
        b.gauge.localize (gridWin b.U (b.wall (A x)) m) (h x)⟩ : Patch)))
    AEMeasurable Z P ∧ Recovers P Z A ∧
      (∃ M, SplitMean b P₁ (G P₁) h A M ∧
        SplitMean b P₁ (readSigma P₁ (fun x => (Z x, b.gauge.pin (M x)))) h A M) ∧
      (∀ B, Known P₀ (G P₀) B → P₀ B = 0 ∨ P₀ Bᶜ = 0) ∧
      P₀.map h = P₀ univ • b.law := by
  intro Z A P₁ P₀ G
  obtain ⟨hcont, hcons, hExh⟩ := ordinaryFamily_ray_regularity hf h22
  obtain ⟨hk, hfits, hProb, hh, hSam, hInd⟩ := hf
  haveI := hProb
  have hp : (Seed.flow k 0 0).good := by
    refine ⟨hk.1, ?_⟩
    simp [Seed.flow]
    linarith [hk.2]
  have hγ : AEMeasurable γ P := aemeasurable_pi_iff.2 fun i => (hSam i).2.1
  have hcont' : ∀ᵐ x ∂P, ∀ i m, γ x i m ∈ N20_0.planeCont :=
    hcont.mono fun x hx i m => (hx i m).1
  have hZ : AEMeasurable Z P := aemeasurable_schedule_record hγ ha.1 hcont' d
  have hRecA : Recovers P Z A := recovers_outside_of_record hZ hcont hcons fun j => (ha.2 j).1
  refine ⟨hZ, hRecA, ?_, ?_, zero_only_field_law hh ha⟩
  all_goals rcases schedule_dichotomy ha with ⟨s₀, hs₀, hae⟩ | ⟨j₀, r₀, i₀, _, hpos⟩
  · have h1 : P₁ = 0 := (restrict_of_all_seed hs₀ hae).1
    exact ⟨fun _ => 0, splitMean_zero_measure h1 b h A _ _, splitMean_zero_measure h1 b h A _ _⟩
  · have hpos' : ∀ᵐ x ∂P, (s x j₀).atCut ≠ .seed := hpos.mono fun x hx => hx.2.2
    have h1 : P₁ = P := (restrict_of_positive (hpos'.mono fun x hx => ⟨j₀, hx⟩)).1
    rw [h1]
    exact germMean_of_local hfits.1
      (fun htop => ⟨_, N21_2.seed_r_pos hp, hfits.2.2 htop⟩) hh hZ hRecA
      (fun x => outside_le b.U z (γ x) (s x))
      (ae_zbAdmissible_outside hp hfits hSam hcont hcons hpos' (ha.2 j₀).1)
      (ae_wall_nonempty (fun i => (hSam i).1) hcont hcons (ha.2 j₀).1)
      (fun W hWU hne => localOn_window h22 hp hfits hh hSam hInd ha hcont hcons hExh d hWU hne)
  · have h0 : P₀ = P := (restrict_of_all_seed hs₀ hae).2
    rw [h0]
    exact fun B hB => trivial_of_all_seed hfits.1 (fun i => (hSam i).1) hh hs₀ hae d hB
  · have hpos' : ∀ᵐ x ∂P, (s x j₀).atCut ≠ .seed := hpos.mono fun x hx => hx.2.2
    have h0 : P₀ = 0 := (restrict_of_positive (hpos'.mono fun x hx => ⟨j₀, hx⟩)).2
    rw [h0]
    exact fun B _ => Or.inl rfl

end IGBlueprint.Lib.N25_1
