import IGBlueprint.Lib.ConicCanonical
import IGBlueprint.Lib.N34_3_NoiseFullSlit

/-! Node 34.4, `full_measurable`, first clause: for the law of the first ray the gap
is connected and the full slit lens is based and scaled. The Section 29 statement
used here is a hypothesis in its frozen type. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3

/-- The gap of the first ray of a conic pair is connected and carries a scaled lens. -/
theorem full_gap_conic {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (hk : 0 < k) (hu : k ≤ 2)
    (P : Measure Ω) (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hc : conicPair (fp k) P ![π/2,3*π/2] H γ)
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1))) :
    ∀ᵐ x ∂P, IsConnected (gapOf (fp k) (π/2) (rayA γ x)) ∧
      ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled := by
  have hP : IsProbabilityMeasure P := hc.2.1
  obtain ⟨hflow, hchi, hper, -, -, -, -⟩ := Parameters k hk hu
  change ∀ᵐ x ∂P, IsConnected (gapOf (Seed.flow k 0 0) (π/2) ((γ x 0).ground)) ∧
    ∃ f : Lens, f.based (Seed.flow k 0 0) (π/2) ((γ x 0).ground) ∧ f.scaled
  change conicPair (Seed.flow k 0 0) P ![π/2,3*π/2] H γ at hc
  set p := Seed.flow k 0 0 with hpd
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hpq : p.q = k := rfl
  have hq : p.q < 4 := by rw [hpq]; linarith
  have hav : avoid p.q ≤ p.ρ := by
    obtain ⟨-, -, -, -, hav, -, -⟩ := Parameters k hk hu
    have hm2 : (-2 : ℝ) < -k/2 := (Parameters k hk hu).2.2.2.2.2.1
    show avoid k ≤ 2-k+fullTurn*0/lam k
    rw [mul_zero, zero_div, add_zero]; linarith
  set θ : Fin 2 → ℝ := ![π/2, 3*π/2] with hθ
  have hθ0 : θ 0 = π/2 := rfl
  have hθ1 : θ 1 = 3*π/2 := rfl
  have hpr : p.r = fullTurn * chi k := hper
  have hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) := by
    have hσ : p.σ = chi k := rfl
    rw [hθ0, hθ1, hpr, hσ, mul_div_cancel_right₀ _ hchi.ne']
    have := Real.pi_pos
    unfold fullTurn
    exact ⟨by linarith, by linarith⟩
  have h5 := Lib.N29_5.n29_5_link p P θ H γ hgood hq hc hd
  have h7 := (h29_7 p P θ H γ hgood hq hc hd).2.1
  obtain ⟨G, Λ, hGm, hΛ, hG1, hGae⟩ := exists_reader_all hgood hq hav
  have hray : ∀ i : Fin 2, ∀ᵐ x ∂P, ∀ n : ℤ, Ray.addIndex (γ x i) n ∈ G := by
    intro i
    filter_upwards [ae_sample hgood (hc.2.2.2.1 i) hGae] with x ⟨e, he, j, hj⟩ n
    rw [hj, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
    exact he _
  have hlog : ∀ (a : Ray) (n : ℤ) (t : ℝ),
      Ray.logPath ⊤ (Ray.addIndex a n) t = deck n (Ray.logPath ⊤ a t) :=
    fun a n t => N27_1.TurnShift.logPath_addIndex ⊤ a n t
  filter_upwards [hray 0, h5, h7] with x h0G hpart hbank
  set g := (γ x 0).groundIndex with hg
  have hadd0 : Ray.addIndex (γ x 0) 0 = γ x 0 := by
    funext n
    show ((γ x 0) n).addIndex 0 = (γ x 0) n
    unfold PlaneRay.addIndex
    simp
  have hX0G : γ x 0 ∈ G := hadd0 ▸ h0G 0
  have hN0 := (hG1 _ hX0G).1
  have ha0 : ProperLine (sheets p (θ 0) (γ x 0) 0) := properLine_of hN0 0 fun t => rfl
  have ha1 : ProperLine (sheets p (θ 0) (γ x 0) 1) := properLine_of hN0 1 fun t => rfl
  have hdis : Disjoint (range (sheets p (θ 0) (γ x 0) 0).pos)
      (range (sheets p (θ 0) (γ x 0) 1).pos) := by
    rw [disjoint_left]
    rintro w ⟨t, rfl⟩ ⟨s, hs⟩
    rw [sheets_pos, sheets_pos, deck_zero] at hs
    have he := congrArg Complex.exp hs
    rw [exp_deck] at he
    have hst : s = t := hN0.2.2.2.1 he
    rw [hst] at hs
    have : (fullTurn:ℂ) * Complex.I = 0 := by
      simpa [deck] using hs
    have h2 := congrArg Complex.im this
    simp [fullTurn, Real.pi_ne_zero] at h2
  obtain ⟨-, -, -, hbij, hcomp, -, -⟩ := hpart
  set G0 := gapOf p (θ 0) (γ x 0) with hG0
  have hopen : IsOpen G0 := isOpen_gapOf hN0
  have hslit : IsConnected (sheets p (θ 0) (γ x 0) 0).slitRegion := by
    have e : range (sheets p (θ 0) (γ x 0) 0).pos = range (Ray.logPath ⊤ (γ x 0)) := by
      congr 1; funext t; rw [sheets_pos, deck_zero]
    unfold Passage.slitRegion
    rw [e]
    exact slit_connected hN0.1 hN0.2.2.2.1 hN0.2.1 hN0.2.2.1
  have hG0c : IsConnected G0 := connected_of_bijOn_exp hopen hbij hslit
  obtain ⟨z0, hz0⟩ := hG0c.nonempty
  have hIs : IsComp G0 G0 := ⟨z0, hz0, Subset.antisymm
    (hG0c.isPreconnected.subset_connectedComponentIn hz0 Subset.rfl)
    (connectedComponentIn_subset _ _)⟩
  obtain ⟨-, l, hinc, -⟩ := hcomp G0 hIs
  have hpos : ∀ (j : ℤ) (t : ℝ), (sheets p (θ 0) ((γ x 0).ground) j).pos t =
      deck g ((sheets p (θ 0) (γ x 0) j).pos t) := fun j t => by
    have e1 : (γ x 0).ground = Ray.addIndex (γ x 0) g := rfl
    rw [sheets_pos, sheets_pos, e1, hlog]
    unfold deck; ring
  obtain ⟨l', hinc', -⟩ := shift_incident l _ _ (sheets p (θ 0) ((γ x 0).ground) 0)
    (sheets p (θ 0) ((γ x 0).ground) 1) g ha0 ha1 hdis (hpos 0) (hpos 1) hinc
  obtain ⟨j, hbased, -, hscaled⟩ := (hbank l' hinc').1
  have hgap : gapOf p (θ 0) ((γ x 0).ground) = planeAdd g '' G0 :=
    gap_shift (hpos 0) (hpos 1)
  refine ⟨?_, j, hbased, hscaled⟩
  change IsConnected (gapOf p (θ 0) ((γ x 0).ground))
  rw [hgap]
  exact hG0c.image _ (planeAdd g).continuous.continuousOn

/-- The first clause of `full_measurable`, with the connectivity of the gap. -/
theorem full_lens_law {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : ℂ)
    (h : Ω → PlaneField) (L R : Ω → Ray) (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (S : Sample k P z h L R H γ)
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1))) :
    ∀ᵐ a ∂P.map (rayA γ), IsConnected (gapOf (fp k) (π/2) a) ∧
      (fullLens k a).based (fp k) (π/2) a ∧ (fullLens k a).scaled := by
  have hk : 0 < k := S.hk
  have hu : k ≤ 2 := S.hu
  obtain ⟨hflow, -, -, -, -, -, -⟩ := Parameters k hk hu
  have hgood : (fp k).good := PlaneTurn.flow_good hflow
  have hq : (fp k).q < 4 := by change k < 4; linarith
  obtain ⟨Ω', _, P', h', γ', hc', htr⟩ :=
    Lib.ConicCanonical.conicPair_canonical hgood hq S.hc
  refine htr (fun a => IsConnected (gapOf (fp k) (π/2) a) ∧
    (fullLens k a).based (fp k) (π/2) a ∧ (fullLens k a).scaled) ?_
  filter_upwards [full_gap_conic k hk hu P' h' γ' hc' h29_7] with x hx
  exact ⟨hx.1, Classical.epsilon_spec hx.2⟩

end IGBlueprint.Lib.N34_4

end
