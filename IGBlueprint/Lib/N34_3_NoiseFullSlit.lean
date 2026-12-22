import IGBlueprint.Lib.N34_3_NoiseDefs
import IGBlueprint.Lib.N34_3_Separated
import IGBlueprint.Lib.N29_5Link

/-! Node 34.3, noise step, card step 1: the complement of the grounded ray carries
a scaled lens. The Section 29 statement used here is a hypothesis in its frozen
type. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

theorem full_slit (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1))) :
    ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled := by
  obtain ⟨hk, hu, hp, hl, hr, hconic, hae, -⟩ := S
  haveI := hp
  obtain ⟨hflow, hchi, hper, -, -, -, -⟩ := Parameters k hk hu
  change ∀ᵐ x ∂P, ∃ f : Lens, f.based (Seed.flow k 0 0) (π/2) ((γ x 0).ground) ∧ f.scaled
  change conicPair (Seed.flow k 0 0) P ![π/2,3*π/2] H γ at hconic
  change ∀ᵐ x ∂P, (γ x 0).ground = (L x).ground ∧
    (γ x 0).companion (γ x 1) = ((L x).companion (R x)).addIndex 1 ∧
    (γ x 0).groundField (Seed.flow k 0 0) (H x) = moveField ⊤ z 0 (wallSection k L h x) at hae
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
  have h5 := Lib.N29_5.n29_5_link p P θ H γ hgood hq hconic hd
  have h7 := (h29_7 p P θ H γ hgood hq hconic hd).2.1
  -- the samples and the reader
  have hsl : RaySample (.plane p.r) p P z (π/2) h L := by rw [hper]; exact hl.2.2
  have hsr : RaySample (.plane p.r) p P z (-π/2) h R := by rw [hper]; exact hr.2.2
  obtain ⟨G, Λ, hGm, hΛ, hG1, hGae⟩ := exists_reader_all hgood hq hav
  have hQ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧
      Function.Injective e.η ∧ (∀ s, e.η s ≠ 0) ∧ ∀ i : ℤ, (e.addIndex i).sequence ∈ G := by
    obtain ⟨F, hF⟩ := N24_5.exists_F hgood
    filter_upwards [hF, N29_1.ae_injective_rayLaw_of_avoid hgood hq hav,
      N29_1.ae_logProps hgood hq, hGae] with e he hi hlog hg
    exact ⟨he.1, he.2.2.2.1, hi, hlog.ne, hg⟩
  have hL := ae_sample hgood hsl hQ
  have hR := ae_sample hgood hsr hQ
  have hturn : ∀ (e : PlaneRay), (∀ i : ℤ, (e.addIndex i).sequence ∈ G) →
      ∀ i n : ℤ, Ray.addIndex (e.addIndex i).sequence n ∈ G := fun e he i n => by
    rw [PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]; exact he _
  have hadd0 : ∀ a : Ray, Ray.addIndex a 0 = a := fun a => by
    funext n
    show (a n).addIndex 0 = a n
    unfold PlaneRay.addIndex
    simp
  have hlog : ∀ (a : Ray) (n : ℤ) (t : ℝ),
      Ray.logPath ⊤ (Ray.addIndex a n) t = deck n (Ray.logPath ⊤ a t) :=
    fun a n t => N27_1.TurnShift.logPath_addIndex ⊤ a n t
  have hbase : ∀ᵐ x ∂P, (∀ n : ℤ, Ray.addIndex (L x) n ∈ G) ∧
      γ x 0 = Ray.addIndex (L x) ((L x).groundIndex - (γ x 0).groundIndex) := by
    filter_upwards [hL, hae] with x ⟨eL, hqL, iL, hLx⟩ hix
    have hAx : (γ x 0).ground = Ray.addIndex (L x) (L x).groundIndex := hix.1
    refine ⟨fun n => hLx ▸ hturn eL hqL.2.2.2.2 iL n, ?_⟩
    have e1 : Ray.addIndex (γ x 0) (γ x 0).groundIndex =
        Ray.addIndex (L x) (L x).groundIndex := hAx
    have e2 := congrArg (fun a => Ray.addIndex a (-(γ x 0).groundIndex)) e1
    simp only [ray_addIndex_addIndex] at e2
    rwa [add_neg_cancel, hadd0, ← sub_eq_add_neg] at e2
  filter_upwards [hbase, h5, h7] with x ⟨hLG, h0x⟩ hpart hbank
  set g := (γ x 0).groundIndex with hg
  have hX0G : γ x 0 ∈ G := by rw [h0x]; exact hLG _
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
  have hpos : ∀ (j : ℤ) (t : ℝ), (sheets p (θ 0) ((γ x 0).ground) j).pos t =
      deck g ((sheets p (θ 0) (γ x 0) j).pos t) := fun j t => by
    have e1 : (γ x 0).ground = Ray.addIndex (γ x 0) g := rfl
    rw [sheets_pos, sheets_pos, e1, hlog]
    unfold deck; ring
  obtain ⟨l', hinc', -⟩ := shift_incident l _ _ (sheets p (θ 0) ((γ x 0).ground) 0)
    (sheets p (θ 0) ((γ x 0).ground) 1) g ha0 ha1 hdis (hpos 0) (hpos 1) hinc
  obtain ⟨j, hbased, -, hscaled⟩ := (hbank l' hinc').1
  exact ⟨j, hbased, hscaled⟩

end IGBlueprint.Lib.N34_3

end
