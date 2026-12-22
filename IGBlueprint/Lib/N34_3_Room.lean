import IGBlueprint.Lib.N34_3Defs
import IGBlueprint.Lib.N34_3_Orient
import IGBlueprint.Lib.N34_3_RoomData
import IGBlueprint.Lib.N34_3_StripChart

/-! Node 34.3, the wide room, assembled from the wall lines, the orientation of the sides and
the strip charts. The one assumption left is a calibrated lens of the pocket between the middle
line and the upper wall. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_7

variable {Ω : Type} [MeasurableSpace Ω]

theorem wideRoom_of_pocket (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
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
    (hpocket : ∀ (a0 b a1 : Passage), StripData a0 b a1 → a0.arg = logSecants univ a0.pos →
      b.arg = logSecants univ b.pos → a1.arg = logSecants univ a1.pos →
      Disjoint (range b.pos) (range a0.pos) → Disjoint (range b.pos) (range a1.pos) →
      IsConnected (a0.gapRegion a1) → IsConnected (b.gapRegion a1) →
      (∃ l : Lens, l.incident a0 a1) → ∃ m : Lens, m.incident b a1 ∧ m.calibrated b a1) :
    ∀ᵐ x ∂P, WideRoom k z (wallData L R x) (ordinaryContour k (h x)) := by
  filter_upwards [Future k P z h L R h32_2 h32_3 hk hu hp hl hr,
    room_data k P z h L R h28_3 h29_5 h29_7 h29_8 hk hu hp hl hr,
    orientation k P z h L R h28_3 h29_5 h29_7 h29_8 h31_6 h32_2
      (fun k P z h L R hf hp hl hr => (h32_3 k P z h L R hf hp hl hr).1) hk hu hp hl hr]
    with x hF hD hO'
  have hO := hO' .right
  obtain ⟨hA, hM, -, hdense⟩ := hF
  obtain ⟨hs, h0, h1, h2, hBI, haI, hex, hd0, hd1, hdB, hB, ha, hc0, hcb, hcB, hinj⟩ := hD
  set p := Seed.flow k 0 0 with hpd
  set a0 := sheets p (π/2) (wallData L R x).1 0 with ha0
  set a1 := sheets p (π/2) (wallData L R x).1 1 with ha1
  set B := sheets p (-π/2) (wallData L R x).2 0 with hBd
  have e1 : (incidentPair k (wallData L R x) .right).1 = B := rfl
  have e2 : (incidentPair k (wallData L R x) .right).2 = a0 := rfl
  rw [e1, e2] at hO
  set V := (ordinaryContour k (h x)).openSide z .right with hVd
  have hchart : ∀ l : Lens, l.incident B a0 →
      l.window z = V ∧ StripChart (l.chartAt z) (onSphere V) (pt z) pole :=
    fun l hl => strip_chart B a0 hB ha hdB hcB hinj z V hO l hl
  have hconn : IsConnected (onSphere V) := by
    rw [← hO]
    exact hcB.image _ (OnePoint.continuous_coe.comp
      (Complex.continuous_exp.add continuous_const)).continuousOn
  obtain ⟨m, hm, hmc⟩ := hpocket a0 (deckBy 1 B) a1 hs h0 h1 h2 hd0 hd1 hc0 hcb hex
  have hbB : ∀ t, B.pos t = deck (-1) ((deckBy 1 B).pos t) := fun t => by
    show B.pos t = deck (-1) (deck 1 (B.pos t))
    exact (deck_neg_deck 1 _).symm
  have haa : ∀ t, a0.pos t = deck (-1) (a1.pos t) := fun t => by
    have e : a1.pos t = deck 1 (a0.pos t) := congrFun hs.2.2.2.1 t
    rw [e]
    exact (deck_neg_deck 1 _).symm
  have hbP : ProperLine (deckBy 1 B) :=
    ProperLine.shift (g := 1) hB (fun t => rfl)
  have haP : ProperLine a1 :=
    ProperLine.shift (g := 1) ha (fun t => congrFun hs.2.2.2.1 t)
  have haarg : a0.arg = a1.arg := by
    rw [h0, h2, show a1.pos = fun t => deck 1 (a0.pos t) from hs.2.2.2.1, logSecants_deck]
  obtain ⟨l0, hl0, hl0c⟩ := shift_calibrated (deckBy 1 B) a1 B a0 (-1) hbP haP hd1 hbB haa
    rfl rfl (by show a0.I = a1.I; rfl) haarg m hm hmc
  obtain ⟨l1, hl1, hl1c, hl1s⟩ := scaled_calibrated B a0 l0 hl0 hl0c
  refine ⟨hA, hM, hconn, hdense, ⟨l1, ⟨hl1, hl1c⟩, hl1s⟩, fun l hl => ?_⟩
  exact hchart l hl.1

end IGBlueprint.Lib.N34_3
