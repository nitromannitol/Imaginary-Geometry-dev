import IGBlueprint.Lib.N34_3_Room
import IGBlueprint.Lib.N34_4TwoWalls
import IGBlueprint.Lib.N34_3Defs
import IGBlueprint.Lib.N34_3_Orient
import IGBlueprint.Lib.N34_3_RoomData
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N34_4DisjointLens

/-! The pocket between the second and the third wall line carries a lens, by the cell theory
for two walls of node 34.4, and it can be calibrated because these two walls are disjoint. So the
room of node 34.3 is wide. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_7

variable {Ω : Type} [MeasurableSpace Ω]

theorem pocket_incident (a0 b a1 : Passage) (hs : StripData a0 b a1)
    (hcon : IsConnected (b.gapRegion a1)) : ∃ l : Lens, l.incident b a1 := by
  have htw : N34_4.TwoWalls b a1 := ⟨hs.2.1, hs.2.2.1, above_bc hs⟩
  have hU : IsComp (b.gapRegion a1) (b.gapRegion a1) := by
    obtain ⟨w, hw⟩ := hcon.nonempty
    exact ⟨w, hw, (hcon.isPreconnected.subset_connectedComponentIn hw subset_rfl).antisymm
      (connectedComponentIn_subset _ _)⟩
  obtain ⟨u₁, u₂, v₁, v₂, e, eU⟩ := N34_4.exc_of_isComp2 htw hU
  obtain ⟨l, hl, -⟩ := N34_4.uniformize2 htw (N34_4.cell_isCell2 e htw)
  exact ⟨l, hl⟩

theorem wideRoom_of_calibration (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    (h29_8 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      let p := Seed.flow k α β
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      let B := fun x => (X x).companion (γ x 1)
      (∀ h, conicPair p P θ h γ →
        Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
        Conditional P A (fun x => (B x,(X x).groundField p (h x))) (LensGraphs p (θ 0) (θ 1))) ∧
      (∀ (U : Window) m (h : Ω → Fld U), properData U m →
        RayFamily (.proper U m) p P (fun _ => 0) θ h γ →
          ∀ᵐ x ∂P, properLensGraph p (θ 0) (θ 1) (h x) (X x) (γ x 1)))
    (h31_6 : ∀ {Ω : Type} [MeasurableSpace Ω] (k θ : ℝ) (P : Measure Ω) (z : ℕ → ℂ)
      (h : Ω → PlaneField) (L R : Ω → ℕ → Ray),
      planeSamples k θ P z h L → planeSamples k (θ+π) P z h R →
      ∀ᵐ x ∂P, ∀ i j, z i ≠ z j → ∃! e, attachesTo k θ z (L x) i j e)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (h32_3 : ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
      (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray), flowing k →
      IsProbabilityMeasure P →
      ordinarySample P (.plane (period k)) k z (π/2) h L →
      ordinarySample P (.plane (period k)) k z (-π/2) h R →
      let H₀ := reduceField (period k) ∘ h
      let c := planeContour k ∘ H₀
      let Z := fun x => ((L x).ground,(L x).companion (R x))
      let H₁ := fun x => (L x).groundField (.flow k 0 0) (h x)
      (∀ᵐ x ∂P, (c x).commonBoundary z (planeBranch z (L x)) (planeBranch z (R x))) ∧
      Recovers P (fun x => (c x).side z .left)
        (fun x => (planeBranch z (L x), planeBranch z (R x))) ∧
      Recovers P H₀ c ∧ Recovers P c H₀ ∧ wallSplit P Z H₁ c z)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hcal : ∀ (a0 b a1 : Passage), StripData a0 b a1 → a0.arg = logSecants univ a0.pos →
      b.arg = logSecants univ b.pos → a1.arg = logSecants univ a1.pos →
      Disjoint (range b.pos) (range a0.pos) → Disjoint (range b.pos) (range a1.pos) →
      (∃ l : Lens, l.incident a0 a1) → ∀ l : Lens, l.incident b a1 →
      ∃ m : Lens, m.incident b a1 ∧ m.calibrated b a1) :
    ∀ᵐ x ∂P, WideRoom k z (wallData L R x) (ordinaryContour k (h x)) := by
  refine wideRoom_of_pocket k P z h L R h28_3 h29_5 h29_7 h29_8 h31_6 h32_2 h32_3 hk hu hp hl hr
    fun a0 b a1 hs h0 h1 h2 hd0 hd1 _ hcb hex => ?_
  obtain ⟨l, hl⟩ := pocket_incident a0 b a1 hs hcb
  exact hcal a0 b a1 hs h0 h1 h2 hd0 hd1 hex l hl

theorem wideRoom (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    (h29_8 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      let p := Seed.flow k α β
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      let B := fun x => (X x).companion (γ x 1)
      (∀ h, conicPair p P θ h γ →
        Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
        Conditional P A (fun x => (B x,(X x).groundField p (h x))) (LensGraphs p (θ 0) (θ 1))) ∧
      (∀ (U : Window) m (h : Ω → Fld U), properData U m →
        RayFamily (.proper U m) p P (fun _ => 0) θ h γ →
          ∀ᵐ x ∂P, properLensGraph p (θ 0) (θ 1) (h x) (X x) (γ x 1)))
    (h31_6 : ∀ {Ω : Type} [MeasurableSpace Ω] (k θ : ℝ) (P : Measure Ω) (z : ℕ → ℂ)
      (h : Ω → PlaneField) (L R : Ω → ℕ → Ray),
      planeSamples k θ P z h L → planeSamples k (θ+π) P z h R →
      ∀ᵐ x ∂P, ∀ i j, z i ≠ z j → ∃! e, attachesTo k θ z (L x) i j e)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (h32_3 : ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
      (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray), flowing k →
      IsProbabilityMeasure P →
      ordinarySample P (.plane (period k)) k z (π/2) h L →
      ordinarySample P (.plane (period k)) k z (-π/2) h R →
      let H₀ := reduceField (period k) ∘ h
      let c := planeContour k ∘ H₀
      let Z := fun x => ((L x).ground,(L x).companion (R x))
      let H₁ := fun x => (L x).groundField (.flow k 0 0) (h x)
      (∀ᵐ x ∂P, (c x).commonBoundary z (planeBranch z (L x)) (planeBranch z (R x))) ∧
      Recovers P (fun x => (c x).side z .left)
        (fun x => (planeBranch z (L x), planeBranch z (R x))) ∧
      Recovers P H₀ c ∧ Recovers P c H₀ ∧ wallSplit P Z H₁ c z)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, WideRoom k z (wallData L R x) (ordinaryContour k (h x)) := by
  refine wideRoom_of_calibration k P z h L R h28_3 h29_5 h29_7 h29_8 h31_6 h32_2 h32_3 hk hu hp
    hl hr fun a0 b a1 hs _ h1 h2 _ hd1 _ l hl => ?_
  obtain ⟨m, hm, hmc, -⟩ := N34_4.disjoint_calibrated b a1 hs.2.1 hs.2.2.1 hd1 h1 h2 l hl
  exact ⟨m, hm, hmc⟩

end IGBlueprint.Lib.N34_3
