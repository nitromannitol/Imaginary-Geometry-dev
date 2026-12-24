import IGBlueprint.Lib.N78_1FinSlw
import IGBlueprint.Lib.N78_SlnFinExi
import IGBlueprint.Lib.N78_SlnFinOut
import IGBlueprint.Lib.N78_1FinGeo

/-! Node 78.1: `OuterSuffix`, `SecondFromStub`, `stub_lenses`: copies of `N78_SlnFinA` and `N78_SlnFin` over the common words. New: `firstGeometry`. -/

section
set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_SlnFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N77_5Second (gap)

theorem fam_of {s : ℝ} {A B : Curve} (hA : GoodFirst s A) (hB : GoodSecond A B) :
    Fam (heldLift A) (relativeLift (heldLift A) B) (lensIdx A) (lensAt A) := by
  obtain ⟨-, -, hbij, -⟩ := (N77_5Second.triple_of hB.2.1).2.2.2
  refine ⟨fun m hm => (lensAt_spec hm).1.1, fun m hm => (lensAt_spec hm).2.1, fun m hm => (lensAt_spec hm).2.2, fun y hy => ?_⟩
  obtain ⟨l, hl, e⟩ := hA.2.2.2 _ ⟨y, hy, rfl⟩
  have hD : DenseRange planeList := Classical.epsilon_spec (p := fun f : ℕ → ℂ => DenseRange f)
    ⟨_, TopologicalSpace.denseRange_denseSeq ℂ⟩
  have hex : ∃ i, planeList i ∈ l.physical :=
    hD.exists_mem_open (Complex.isOpenMap_exp _ l.dom.isOpen) ⟨_, y, e ▸ mem_connectedComponentIn hy, rfl⟩
  classical
  have hm : Nat.find hex ∈ lensIdx A := ⟨l, hl, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  refine ⟨_, hm, ?_⟩
  have hk := lensAt_spec hm
  obtain ⟨v, hv, ev⟩ := hk.2.1
  obtain ⟨w, hw, ew⟩ := Nat.find_spec hex
  obtain ⟨y', hy', e'⟩ := hk.1.1.2.1
  have hvg : v ∈ gap (heldLift A) ((heldLift A).translate 1) := connectedComponentIn_subset _ _ (e' ▸ hv)
  have hwg : w ∈ gap (heldLift A) ((heldLift A).translate 1) := connectedComponentIn_subset _ _ (e ▸ hw)
  have hvw : v = w := hbij.injOn hvg hwg (ev.trans ew.symm)
  subst hvw
  rw [e'] at hv ⊢
  rw [e] at hw
  exact (connectedComponentIn_eq hv).trans (connectedComponentIn_eq hw).symm

/-- **`OuterSuffix`.** -/
theorem outerSuffix : OuterSuffix := by
  intro s A hA B hB
  obtain ⟨τ, h, -⟩ := cfg_of hA.2.1 hB.2.1 s
  obtain ⟨σ, h0, h1, h2, h3, h4⟩ := suffix (fam_of hA hB) h hB.2.1.2.1
  exact ⟨σ, h0, h1, h2, h3, h4⟩

end IGBlueprint.Lib.N78_SlnFin

end

section
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_SlnFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3

/-- **`SecondFromStub`.** -/
theorem secondFromStub : SecondFromStub := by
  intro s
  obtain ⟨f, hf, hr⟩ := exists_map
  refine ⟨f, hf, fun A hA B hB ζ hζ => ?_⟩
  obtain ⟨τ, h, hS⟩ := cfg_of hA.2.1 hB.2.1 s
  have F := fam_of hA hB
  obtain ⟨σ, s0, s1, s2, s3, s4⟩ := F.exists_sigma h
  have G : Sig (orderedPrefix A s) _ (lensIdx A) (lensAt A) σ := ⟨s0, s1, s2, s3, s4⟩
  obtain ⟨φ, ψ, hc⟩ := N77_5FinFst.Len.exists_clk hB.2.1.2.1
  obtain ⟨c, hrel⟩ := exists_rel F h G hc hS (fun m hm => (facesAreLenses s A hA ⟨B, hB⟩).2 hm)
    (fun m hm => (lensAt_spec hm).1.2) (ζ := ζ) hζ
  have e : stubOuter s (A, B) = (orderedPrefix A s, B.part (φ σ) 1) :=
    congrArg (fun t => (orderedPrefix A s, B.part t 1)) (G.access F h hc)
  rw [e]
  exact hr c _ B hrel

/-- **`stub_lenses`**, from the measurability of the outer data and 77.5 alone. -/
theorem stub_lenses (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (n : ℕ) (hM : OuterMeasurable p P u n) (hG : FirstGeometry P) :
    ∃ h : (Curve × Curve) × (ℕ → Curve) → Curve, Measurable h ∧
      ∀ κ : Kernel Curve Curve, IsMarkovKernel κ → Given P Prod.fst Prod.snd (fun A => κ A) →
        ∀ᵐ A ∂P.map Prod.fst, pairComponents p A (κ A) →
          ∃ (lens : ℕ → Lens) (J J' : Set ℕ) (g : (ℕ → Curve) → Curve),
            (∀ m ∈ J ∪ J', (lens m).incident (heldLift A) ((heldLift A).translate 1) ∧ (lens m).scaled) ∧
            InjOn (fun m => (lens m).dom) (J ∪ J') ∧ Disjoint J J' ∧ (J ∪ J').Nonempty ∧ Measurable g ∧
            ∀ᵐ B ∂κ A,
              (stubOuter (u - (n : ℝ)) (A, B)).2
                  = g (J'.piecewise (fun m => lensPart A (lens m) B) (fun _ => default)) ∧
              ∀ ζ : ℕ → Curve, (∀ m ∈ J, ζ m = lensPart A (lens m) B) →
                B = h (stubOuter (u - (n : ℝ)) (A, B), ζ) :=
  stub_lenses_of_open outerSuffix secondFromStub p P hP u hu n hM hG

end IGBlueprint.Lib.N78_SlnFin

end

section
set_option autoImplicit false
open MeasureTheory
/-- `FirstGeometry` is 77.2. -/
theorem IGBlueprint.E3.firstGeometry (p : IGBlueprint.PairParameters) (P : Measure IGBlueprint.DirectedPair) (hp : p.good)
    (hP : IGBlueprint.OrderedResampling p P) : IGBlueprint.E3.FirstGeometry P :=
  (IGBlueprint.Lib.N77_5Rlv.geometry_ae p hp P hP).mono fun _ h => ⟨h.1, h.2.1⟩
end
