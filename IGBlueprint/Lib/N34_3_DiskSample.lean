import IGBlueprint.Lib.N34_3_DiskPocket
import IGBlueprint.Lib.N34_3_RoomData
import IGBlueprint.Lib.N34_3_NoiseDefs

/-! Node 34.3: the geometry of the disk lens at one sample point, with the walls of the
sample. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_7

variable {Ω : Type} [MeasurableSpace Ω]

/-- At almost every sample point with `w` in the right open side, the right disk lens is the
full strip lens read in a chart `g` of the left part of the slit. -/
theorem disk_sample (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H' : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H' γ)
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
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled)
    (w : ℂ) :
    ∀ᵐ x ∂P, w ∈ points ((ordinaryContour k (h x)).openSide z .right) →
      let f := fullLens k (rayA γ x)
      let l := rightLens k z w L R x
      ∃ (G : SphereMap) (g : ℂ → ℂ) (arg : ℂ → ℝ), ContinuousOn G (closure half) ∧
        InjOn G (closure half) ∧ MapsTo G half half ∧ G (pt 0) = pt 0 ∧ G pole = pole ∧
        (∀ u ∈ closure H \ {(0:ℂ)}, G (pt u) = pt (g u)) ∧ MapsTo g H H ∧
        Lift H g arg ∧ (∀ y ∈ Side.left.ray, Tendsto arg (𝓝[H] (y : ℂ)) (𝓝 0)) ∧
        InjOn f.project H ∧ EqOn l.project (f.project ∘ g) H ∧
        EqOn (fun u => (l.liftMap u).im + l.argument u)
          (fun u => (f.liftMap (g u)).im + f.argument (g u) + arg u - fullTurn) H := by
  have hroom := room_data k P z h L R h28_3 h29_5 h29_7 h29_8 S.hk S.hu S.hp S.hl S.hr
  filter_upwards [hroom, S.hae, S.hg, hfull] with x hx hae hg hf hw
  intro f l
  obtain ⟨hs, h0, -, h2, -, -, -, hd0, hd1, hdB, hB, ha, hc0, hc, -, -⟩ := hx
  set a0 := sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1 0 with ha0
  set a1 := sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1 1 with ha1
  set B := sheets (Seed.flow k 0 0) (-π/2) (wallData L R x).2 0 with hB0
  have hfspec : f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled := Classical.epsilon_spec hf
  have hray : rayA γ x = (wallData L R x).1 := hae.1
  have hfb : f.incident a0 a1 ∧ f.calibrated a0 a1 := by
    have := hfspec.1
    rw [hray] at this
    exact this
  have hex : ∃ l : Lens, l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w-z ∈ l.physical := by
    obtain ⟨⟨l', h1, h2⟩, hall⟩ := hg
    have h3 := (hall l' h1).1
    have hwl : w ∈ points (l'.window z) := by
      rw [h3]; exact hw
    obtain ⟨b, hb, hbw⟩ := (interior_subset hwl : w ∈ (fun u => u+z) '' l'.physical)
    exact ⟨l', h1, h2, by rw [← hbw]; simpa using hb⟩
  have hlspec : l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w-z ∈ l.physical :=
    Classical.epsilon_spec hex
  have hlw : l.incident B a0 ∧ l.calibrated B a0 := hlspec.1
  have e1 : a1.pos = fun t => deck 1 (a0.pos t) := hs.2.2.2.1
  have haa : a1.arg = a0.arg := by
    rw [h2, h0, e1, logSecants_deck]
  exact disk_pocket a0 (deckBy 1 B) a1 B a0 hs hd0 hd1 hc0 hc hB ha hdB (fun t => rfl)
    (fun t => congrFun e1 t) rfl rfl rfl haa f hfb.1 hfb.2 l hlw.1 hlw.2

end IGBlueprint.Lib.N34_3
