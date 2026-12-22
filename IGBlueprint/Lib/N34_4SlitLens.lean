import IGBlueprint.Lib.N34_4WallRead
import IGBlueprint.Lib.N34_3_Separated
/-! Node 34.4, piece slitLens of wallContacts: around a simple first line of a conic pair there
is a based, scaled lens whose two vertices are the ends of the log plane, and the second line
lies in the closure of its domain. The statements of nodes 29.5 and 29.7 are hypotheses in their frozen types. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- A second line in the closure of the gap has its whole trace in the closure of the room. -/
theorem trace_room (p : Seed) (θ θ' : ℝ) (a b : Ray) (j : Lens) (hj : SlitLens p θ a j)
    (hpts : points j.dom = gapOf p θ a) (hB : ProperLine (sheets p θ' b 0))
    (hcl : ∀ t, Ray.logPath ⊤ b t ∈ closure (gapOf p θ a)) :
    (sheets p θ' b 0).packedLine.trace ⊆ closure j.room := by
  obtain ⟨hbased, -, hje, hjx⟩ := hj
  have hv : j.valid := hbased.1.1
  have hend : ∀ z ∈ closure half, j.chart z ∈ closure j.room := fun z hz =>
    hv.2.2.2.1.mapsTo hz
  have hin : ∀ t, (sheets p θ' b 0).pos t ∈ closure (points j.dom) := fun t => by
    rw [sheets_pos, deck_zero, hpts]; exact hcl t
  intro y hy
  rcases packedLine_trace hB hy with h1 | ⟨w, ⟨t, rfl⟩, rfl⟩
  · rcases h1 with rfl | h1
    · rw [← hje]; exact hend _ zero_mem_closure_half
    · rw [mem_singleton_iff.1 h1, ← hjx]; exact hend _ pole_mem_closure_half
  · exact image_closure_subset_closure_image continuous_packed (mem_image_of_mem _ (hin t))

theorem slitLens (p : Seed) (P : Measure Ω) (θ : Fin 2 → ℝ) (h : Ω → PlaneField)
    (γ : Ω → Fin 2 → Ray)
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
    (hp : p.good) (hk : p.q < 4) (hav : avoid p.q ≤ p.ρ) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ x ∂P, let a := (γ x 0).ground
      let b := (γ x 0).companion (γ x 1)
      (∃ j : Lens, SlitLens p (θ 0) a j ∧ points j.dom = gapOf p (θ 0) a) ∧
      (∀ t, Ray.logPath ⊤ b t ∈ closure (gapOf p (θ 0) a)) ∧ NiceRay a ∧ NiceRay b := by
  haveI : IsProbabilityMeasure P := hg.2.1
  obtain ⟨G, Λ, -, -, hG1, hGae⟩ := exists_reader_all hp hk hav
  have hturn : ∀ (e : PlaneRay), (∀ i : ℤ, (e.addIndex i).sequence ∈ G) →
      ∀ i n : ℤ, Ray.addIndex (e.addIndex i).sequence n ∈ G := fun e he i n => by
    rw [PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]; exact he _
  have hlog : ∀ (a : Ray) (n : ℤ) (t : ℝ),
      Ray.logPath ⊤ (Ray.addIndex a n) t = deck n (Ray.logPath ⊤ a t) :=
    fun a n t => N27_1.TurnShift.logPath_addIndex ⊤ a n t
  have hadd0 : ∀ a : Ray, Ray.addIndex a 0 = a := fun a => by
    funext n
    show (a n).addIndex 0 = a n
    unfold PlaneRay.addIndex
    simp
  have hs0 := ae_sample hp (hg.2.2.2.1 0) hGae
  have hs1 := ae_sample hp (hg.2.2.2.1 1) hGae
  have h5 := h29_5 p P θ h γ hp hk hg hd
  have h7 := (h29_7 p P θ h γ hp hk hg hd).2.1
  filter_upwards [hs0, hs1, h5, h7] with x ⟨e0, he0, i0, h0⟩ ⟨e1, he1, i1, h1⟩ hpart hbank
  intro a b
  set g := (γ x 0).groundIndex with hgd
  have ha : a = Ray.addIndex (γ x 0) g := rfl
  have hb : b = Ray.addIndex (γ x 1) g := rfl
  have hX0 : ∀ n : ℤ, Ray.addIndex (γ x 0) n ∈ G := fun n => by
    rw [h0]; exact hturn e0 he0 i0 n
  have hX1 : ∀ n : ℤ, Ray.addIndex (γ x 1) n ∈ G := fun n => by
    rw [h1]; exact hturn e1 he1 i1 n
  have hN0 : NiceRay (γ x 0) := by simpa only [hadd0] using (hG1 _ (hX0 0)).1
  have hN1 : NiceRay (γ x 1) := by simpa only [hadd0] using (hG1 _ (hX1 0)).1
  have hNA : NiceRay a := (hG1 _ (hX0 g)).1
  have hNB : NiceRay b := (hG1 _ (hX1 g)).1
  have hA0 : ProperLine (sheets p (θ 0) a 0) := properLine_of hNA 0 fun t => rfl
  have hA1 : ProperLine (sheets p (θ 0) a 1) := properLine_of hNA 1 fun t => rfl
  have ha0 : ProperLine (sheets p (θ 0) (γ x 0) 0) := properLine_of hN0 0 fun t => rfl
  have ha1 : ProperLine (sheets p (θ 0) (γ x 0) 1) := properLine_of hN0 1 fun t => rfl
  have hb0 : ProperLine (sheets p (θ 1) (γ x 1) 0) := properLine_of hN1 0 fun t => rfl
  have hdisj : ∀ y : Ray, NiceRay y → Disjoint (range (sheets p (θ 0) y 0).pos)
      (range (sheets p (θ 0) y 1).pos) := by
    intro y hy
    rw [disjoint_left]
    rintro w ⟨t, rfl⟩ ⟨s, hs⟩
    rw [sheets_pos, sheets_pos, deck_zero] at hs
    have he := congrArg Complex.exp hs
    rw [exp_deck] at he
    have hst : s = t := hy.2.2.2.1 he
    rw [hst] at hs
    have : (fullTurn:ℂ) * Complex.I = 0 := by
      simpa [deck] using hs
    have h2 := congrArg Complex.im this
    simp [fullTurn, Real.pi_ne_zero] at h2
  have hdis := hdisj _ hN0
  obtain ⟨-, -, -, hbij, hcomp, hcross, -⟩ := hpart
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
  obtain ⟨-, l, hinc, hpts⟩ := hcomp G0 hIs
  obtain ⟨he, hx⟩ := entry_exit ha0 ha1 hdis hinc.1 hinc.2.2
  have hcl : ∀ t, Ray.logPath ⊤ (γ x 1) t ∈ closure G0 := fun t => by
    have hc := (hcross l hinc).2.1
    set q := (sheets p (θ 1) (γ x 1) 0).packedLine with hqd
    have hbet : q.between l.entry l.exit = q := by
      have hs : q.start = pt (-1) := packedLine_start hb0
      have hf : q.finish = pt 1 := packedLine_finish hb0
      rw [he, hx, ← hs, ← hf]
      exact between_ends (packedLine_simple hb0)
    rw [hbet] at hc
    have hmem : packed ((sheets p (θ 1) (γ x 1) 0).pos t) ∈ q.trace := by
      have : packed ((sheets p (θ 1) (γ x 1) 0).pos t) ∈ q.openTrace := by
        rw [hqd, packedLine_openTrace hb0]
        exact ⟨_, ⟨t, rfl⟩, rfl⟩
      exact image_mono Ioo_subset_Icc_self this
    rw [hc] at hmem
    have h2 := hmem.2
    unfold Lens.room at h2
    rw [hpts] at h2
    have h3 := mem_closure_of_packed h2
    rwa [sheets_pos, deck_zero] at h3
  have hpos : ∀ (j : ℤ) (t : ℝ), (sheets p (θ 0) a j).pos t =
      deck g ((sheets p (θ 0) (γ x 0) j).pos t) := fun j t => by
    rw [sheets_pos, sheets_pos, ha, hlog]
    unfold deck; ring
  have hgap : gapOf p (θ 0) a = planeAdd g '' G0 := gap_shift (hpos 0) (hpos 1)
  obtain ⟨l', hinc', hpts'⟩ := shift_incident l _ _ (sheets p (θ 0) a 0)
    (sheets p (θ 0) a 1) g ha0 ha1 hdis (hpos 0) (hpos 1) hinc
  obtain ⟨j, hbased, hdom, hscaled⟩ := (hbank l' hinc').1
  have hjpts : points j.dom = gapOf p (θ 0) a := by
    have hdeck : (planeAdd g : ℂ → ℂ) = deck g := funext fun w => planeAdd_apply g w
    rw [hdom, hpts', hpts, hgap, hdeck]
  have hjinc := hbased.1
  obtain ⟨hje, hjx⟩ := entry_exit hA0 hA1 (hdisj _ hNA) hjinc.1 hjinc.2.2
  refine ⟨⟨j, ⟨hbased, hscaled, hje, hjx⟩, hjpts⟩, fun t => ?_, hNA, hNB⟩
  rw [hgap, ← (planeAdd g).image_closure, hb, hlog]
  exact ⟨_, hcl t, planeAdd_apply _ _⟩

end IGBlueprint.Lib.N34_4
