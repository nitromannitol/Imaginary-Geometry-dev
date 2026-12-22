import IGBlueprint.S29LiftsData
import IGBlueprint.S29ConesData
import IGBlueprint.LensFields
import IGBlueprint.S31NetsData
import IGBlueprint.S31BanksData
import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N34_3_Parameters
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.N34_3_ChordClear
import IGBlueprint.Lib.N34_3_BranchEnds
import IGBlueprint.Lib.N34_3_SepRays
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N29_1RadialInterior

/-! Node 34.3, card 04: the two plane branches of the ordinary pair are simple and
meet only at their common start and at infinity. The Section 29 statements used
here are hypotheses in their frozen types. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

theorem Separated_nested (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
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
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    ∀ᵐ x ∂P, let A := planeBranch z (L x)
      let B := planeBranch z (R x)
      A.Simple ∧ B.Simple ∧ A.trace ∩ B.trace = {pt z,pole} ∧
      A.start = pt z ∧ B.start = pt z ∧ A.finish = pole ∧ B.finish = pole ∧
      NiceRay (L x).ground ∧ NiceRay ((L x).companion (R x)) ∧
      A.trace = insert (pt z) (insert pole
        (range fun t => pt (Complex.exp (Ray.logPath ⊤ (L x).ground t) + z))) ∧
      B.trace = insert (pt z) (insert pole
        (range fun t => pt (Complex.exp (Ray.logPath ⊤ ((L x).companion (R x)) t) + z))) ∧
      ∀ t, Ray.logPath ⊤ (Ray.addIndex ((L x).companion (R x)) 1) t ∈
        gapOf (Seed.flow k 0 0) (π/2) (L x).ground := by
  intro c d
  haveI := hp
  obtain ⟨hflow, hchi, hper, hword, havoid, hm2, -⟩ := Parameters k hk hu
  set p := Seed.flow k 0 0 with hpd
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hpq : p.q = k := rfl
  have hq : p.q < 4 := by rw [hpq]; linarith
  have hav : avoid p.q ≤ p.ρ := by
    show avoid k ≤ 2-k+fullTurn*0/lam k
    rw [mul_zero, zero_div, add_zero]; linarith
  obtain ⟨H, γ, hconic, hid⟩ := Center k P z h L R h28_3 hk hu hp hl hr
  set θ : Fin 2 → ℝ := ![π/2, 3*π/2] with hθ
  have hθ0 : θ 0 = π/2 := rfl
  have hθ1 : θ 1 = 3*π/2 := rfl
  have hpr : p.r = fullTurn * chi k := by
    have := (h28_3 k 0 0 hflow (by linarith)).2.1
    rwa [add_zero] at this
  have hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) := by
    have hσ : p.σ = chi k := rfl
    rw [hθ0, hθ1, hpr, hσ, mul_div_cancel_right₀ _ hchi.ne']
    have := Real.pi_pos
    unfold fullTurn
    exact ⟨by linarith, by linarith⟩
  have h5 := h29_5 p P θ H γ hgood hq hconic hd
  have h7 := (h29_7 p P θ H γ hgood hq hconic hd).2.1
  have h8 : Conditional P (fun x => (γ x 0).ground)
      (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField p (H x)))
      (LensGraphs p (θ 0) (θ 1)) := by
    have h1 : θ 1 < p.r / chi k := by
      rw [hθ1, hpr, mul_div_cancel_right₀ _ hchi.ne']
      have := Real.pi_pos
      unfold fullTurn
      linarith
    exact ((h29_8 k 0 0 P θ γ hflow (by linarith) (by rw [hθ0]; positivity)
      (by rw [hθ0, hθ1]; linarith [Real.pi_pos]) h1).1 H hconic).2
  obtain ⟨K, hG, hK⟩ := h8
  set A : Ω → Ray := fun x => (γ x 0).ground with hA
  set BF : Ω → Ray × PlaneField :=
    fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField p (H x)) with hBF
  haveI : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  haveI : Nonempty (Ray × PlaneField) := ⟨BF (Classical.arbitrary Ω)⟩
  obtain ⟨κ, hκ, hκK, hpair⟩ := N1_1.map_pair_eq_compProd hG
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
      (∀ n : ℤ, Ray.addIndex (R x) n ∈ G) ∧
      A x = Ray.addIndex (L x) (L x).groundIndex ∧
      (BF x).1 = Ray.addIndex (R x) ((L x).groundIndex + 1) ∧
      γ x 0 = Ray.addIndex (L x) ((L x).groundIndex - (γ x 0).groundIndex) ∧
      γ x 1 = Ray.addIndex (R x) ((L x).groundIndex + 1 - (γ x 0).groundIndex) := by
    filter_upwards [hL, hR, hid] with x ⟨eL, hqL, iL, hLx⟩ ⟨eR, hqR, iR, hRx⟩ hix
    have hAx : A x = Ray.addIndex (L x) (L x).groundIndex := hix.1
    have hBx : (BF x).1 = Ray.addIndex (R x) ((L x).groundIndex + 1) := by
      have := hix.2.1
      change (γ x 0).companion (γ x 1) = _
      rw [this]
      exact ray_addIndex_addIndex (R x) _ 1
    refine ⟨fun n => hLx ▸ hturn eL hqL.2.2.2.2 iL n, fun n => hRx ▸ hturn eR hqR.2.2.2.2 iR n,
      hAx, hBx, ?_, ?_⟩
    · have e1 : Ray.addIndex (γ x 0) (γ x 0).groundIndex =
          Ray.addIndex (L x) (L x).groundIndex := hAx
      have e2 := congrArg (fun a => Ray.addIndex a (-(γ x 0).groundIndex)) e1
      simp only [ray_addIndex_addIndex] at e2
      rwa [add_neg_cancel, hadd0, ← sub_eq_add_neg] at e2
    · have e1 : Ray.addIndex (γ x 1) (γ x 0).groundIndex =
          Ray.addIndex (R x) ((L x).groundIndex + 1) := hBx
      have e2 := congrArg (fun a => Ray.addIndex a (-(γ x 0).groundIndex)) e1
      simp only [ray_addIndex_addIndex] at e2
      rwa [add_neg_cancel, hadd0, ← sub_eq_add_neg] at e2
  -- the second line lies in the closed gap of the first
  set W : Set (Ray × (Ray × PlaneField)) :=
    {t | t.1 ∈ G ∧ t.2.1 ∈ G ∧ (t.1, t.2.1) ∈ closeSet Λ} with hW
  have hsnd : Measurable fun t : Ray × (Ray × PlaneField) => (t.1, t.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hWm : MeasurableSet W :=
    (measurable_fst hGm).inter (((measurable_fst.comp measurable_snd) hGm).inter
      (hsnd (measurableSet_closeSet hΛ)))
  set Q : Ray → Prop := fun a => ∃ j : Lens, j.based p (θ 0) a ∧ j.scaled ∧
    points j.dom = gapOf p (θ 0) a ∧
    ∀ w ∈ gapOf p (θ 0) a, ∀ s : ℝ, Complex.exp w ≠ Complex.exp (Ray.logPath ⊤ a s) with hQdef
  have hraw : ∀ᵐ x ∂P, (A x, BF x) ∈ W ∧ Q (A x) := by
    filter_upwards [hbase, h5, h7] with x ⟨hLG, hRG, hAx, hBx, h0x, h1x⟩ hpart hbank
    set g := (γ x 0).groundIndex with hg
    have hX0G : γ x 0 ∈ G := by rw [h0x]; exact hLG _
    have hX1G : γ x 1 ∈ G := by rw [h1x]; exact hRG _
    have hAG : A x ∈ G := by rw [hAx]; exact hLG _
    have hBG : (BF x).1 ∈ G := by rw [hBx]; exact hRG _
    have hN0 := (hG1 _ hX0G).1
    have hN1 := (hG1 _ hX1G).1
    have ha0 : ProperLine (sheets p (θ 0) (γ x 0) 0) := properLine_of hN0 0 fun t => rfl
    have ha1 : ProperLine (sheets p (θ 0) (γ x 0) 1) := properLine_of hN0 1 fun t => rfl
    have hb0 : ProperLine (sheets p (θ 1) (γ x 1) 0) := properLine_of hN1 0 fun t => rfl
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
    have hpos : ∀ (j : ℤ) (t : ℝ), (sheets p (θ 0) (A x) j).pos t =
        deck g ((sheets p (θ 0) (γ x 0) j).pos t) := fun j t => by
      have e1 : A x = Ray.addIndex (γ x 0) g := rfl
      rw [sheets_pos, sheets_pos, e1, hlog]
      unfold deck; ring
    have hgap : gapOf p (θ 0) (A x) = planeAdd g '' G0 := gap_shift (hpos 0) (hpos 1)
    have hNA := (hG1 _ hAG).1
    have hNB := (hG1 _ hBG).1
    constructor
    · refine ⟨hAG, hBG, (closeSet_iff (p := p) (θ := θ 0) hNA hNB (hG1 _ hAG).2
        (hG1 _ hBG).2).2 fun t => ?_⟩
      have e1 : (BF x).1 = Ray.addIndex (γ x 1) g := rfl
      rw [hgap, ← (planeAdd g).image_closure, e1, hlog]
      exact ⟨_, hcl t, planeAdd_apply _ _⟩
    · obtain ⟨l', hinc', hpts'⟩ := shift_incident l _ _ (sheets p (θ 0) (A x) 0)
        (sheets p (θ 0) (A x) 1) g ha0 ha1 hdis (hpos 0) (hpos 1) hinc
      obtain ⟨j, hbased, hdom, hscaled⟩ := (hbank l' hinc').1
      have hdeck : (planeAdd g : ℂ → ℂ) = deck g := funext fun w => planeAdd_apply g w
      refine ⟨j, hbased, hscaled, ?_, ?_⟩
      · rw [hdom, hpts', hpts, hgap, hdeck]
      · intro w hw s heq
        rw [hgap, hdeck] at hw
        obtain ⟨w0, hw0, rfl⟩ := hw
        have e1 : A x = Ray.addIndex (γ x 0) g := rfl
        rw [exp_deck, e1, hlog, exp_deck] at heq
        have := hbij.mapsTo hw0
        exact this (mem_insert_of_mem _ ⟨_, ⟨s, by rw [sheets_pos, deck_zero]⟩, heq.symm⟩)
  have hm : AEMeasurable (fun x => (A x, BF x)) P := hG.1.prodMk hG.2.1
  have hWae : ∀ᵐ a ∂P.map A, ∀ᵐ y ∂κ a, (a, y) ∈ W := by
    refine Measure.ae_ae_of_ae_compProd (p := fun t => t ∈ W) ?_
    rw [← hpair]
    exact (ae_map_iff hm hWm).2 (hraw.mono fun x hx => hx.1)
  -- the two lines are apart, by the conditional law of the second one
  set E : Set (Ray × (Ray × PlaneField)) :=
    {t | t.1 ∈ G ∧ t.2.1 ∈ G ∧ (t.1, t.2.1) ∈ apartSet Λ} with hE
  have hEm : MeasurableSet E :=
    (measurable_fst hGm).inter (((measurable_fst.comp measurable_snd) hGm).inter
      (hsnd (measurableSet_apartSet hΛ)))
  set Bad : Set Ray := {a | κ a (Prod.mk a ⁻¹' Eᶜ) ≠ 0} with hBad
  have hBadm : MeasurableSet Bad :=
    (Kernel.measurable_kernel_prodMk_left hEm.compl) (measurableSet_singleton 0).compl
  have h2m : (-2 : ℝ) < -k/2 := hm2
  have hword' : (Word.adjacent (-k/2) (-k/2)).ordered :=
    (N5_2.ready_of_legal (N6_3FinishMiss.legal_adjacent h2m h2m)).1
  have hnotbad : ∀ᵐ x ∂P, A x ∉ Bad := by
    filter_upwards [hbase, hraw, ae_of_ae_map hG.1 (hK.and hκK), ae_of_ae_map hG.1 hWae]
      with x ⟨hLG, hRG, hAx, hBx, h0x, h1x⟩ ⟨_, hQx⟩ ⟨hgraph, hker⟩ hfib
    have hAG : A x ∈ G := by rw [hAx]; exact hLG _
    have hNA := (hG1 _ hAG).1
    obtain ⟨j, hbased, hscaled, hpts, hslit⟩ := hQx
    have hlaw := hgraph.1 j ⟨hbased, hscaled⟩
    have hdθ : (θ 1 - θ 0) * p.σ = π * chi k := by
      have hσ : p.σ = chi k := rfl
      rw [hθ0, hθ1, hσ]; ring
    rw [hdθ, hword] at hlaw
    have hfst : (K (A x)).map (fun y => j.transit p (θ 1) y.1) =
        chordal k (Word.adjacent (-k/2) (-k/2)) := by
      have h1 := AEMeasurable.map_map_of_aemeasurable (measurable_fst.aemeasurable) hlaw.1
      rw [hlaw.2, hpq, N15_6.paired_fst hk hword'] at h1
      exact h1.symm
    have hclear : ∀ᵐ y ∂K (A x), (j.transit p (θ 1) y.1).Simple ∧
        (j.transit p (θ 1) y.1).start = pt 0 ∧ (j.transit p (θ 1) y.1).finish = pole ∧
        (j.transit p (θ 1) y.1).openTrace ⊆ half := by
      have hc := ChordClear k hk hu
      rw [← hfst] at hc
      exact ae_of_ae_map (measurable_fst.comp_aemeasurable hlaw.1) hc
    have key : ∀ᵐ y ∂κ (A x), (A x, y) ∈ E := by
      rw [hker] at hfib ⊢
      filter_upwards [hfib, hclear] with y hy hc
      obtain ⟨-, hyG, hclose⟩ := hy
      have hNy := (hG1 _ hyG).1
      have hcl := (closeSet_iff (p := p) (θ := θ 0) hNA hNy (hG1 _ hAG).2
        (hG1 _ hyG).2).1 hclose
      have ha0 : ProperLine (sheets p (θ 0) (A x) 0) := properLine_of hNA 0 fun t => rfl
      have ha1 : ProperLine (sheets p (θ 0) (A x) 1) := properLine_of hNA 1 fun t => rfl
      have hb : ProperLine (sheets p (θ 1) y.1 0) := properLine_of hNy 0 fun t => rfl
      have hdis : Disjoint (range (sheets p (θ 0) (A x) 0).pos)
          (range (sheets p (θ 0) (A x) 1).pos) := by
        rw [disjoint_left]
        rintro w ⟨t, rfl⟩ ⟨s, hs⟩
        rw [sheets_pos, sheets_pos, deck_zero] at hs
        have he := congrArg Complex.exp hs
        rw [exp_deck] at he
        have hst : s = t := hNA.2.2.2.1 he
        rw [hst] at hs
        have : (fullTurn:ℂ) * Complex.I = 0 := by
          simpa [deck] using hs
        have h2 := congrArg Complex.im this
        simp [fullTurn, Real.pi_ne_zero] at h2
      have hin := transit_exhausts j (sheets p (θ 0) (A x) 0) (sheets p (θ 0) (A x) 1)
        (sheets p (θ 1) y.1 0) ha0 ha1 hb hdis hbased.1 hpts
        (fun t => by rw [sheets_pos, deck_zero]; exact hcl t) hc.2.1 hc.2.2.1 hc.2.2.2
      refine ⟨hAG, hyG, mem_apartSet_of hNA hNy (hG1 _ hAG).2 (hG1 _ hyG).2 fun s t => ?_⟩
      have h3 := hin t
      rw [sheets_pos, deck_zero] at h3
      exact (hslit _ h3 s).symm
    show ¬ (κ (A x) (Prod.mk (A x) ⁻¹' Eᶜ) ≠ 0)
    rw [not_not]
    exact ae_iff.1 key
  have hEae : ∀ᵐ x ∂P, (A x, BF x) ∈ E := by
    have h1 : ∀ᵐ a ∂P.map A, ∀ᵐ y ∂κ a, (a, y) ∈ E := by
      have h0 : ∀ᵐ a ∂P.map A, a ∉ Bad := (ae_map_iff hG.1 hBadm.compl).2 hnotbad
      filter_upwards [h0] with a ha
      exact ae_iff.2 (not_not.1 ha)
    have h2 : ∀ᵐ t ∂(P.map A) ⊗ₘ κ, t ∈ E := (Measure.ae_compProd_iff hEm).2 h1
    rw [← hpair] at h2
    exact (ae_map_iff hm hEm).1 h2
  filter_upwards [hbase, hL, hR, hEae, hraw] with x ⟨hLG, hRG, hAx, hBx, _, _⟩
    ⟨eL, hqL, iL, hLx⟩ ⟨eR, hqR, iR, hRx⟩ hapart hW0
  have hbrL : planeBranch z (L x) = planeBranch z eL.sequence := by
    rw [hLx, ← PlaneTurn.sequence_addIndex, PlaneTurn.planeBranch_addIndex]
  have hbrR : planeBranch z (R x) = planeBranch z eR.sequence := by
    rw [hRx, ← PlaneTurn.sequence_addIndex, PlaneTurn.planeBranch_addIndex]
  obtain ⟨sL, fL, tL, simpL⟩ := planeBranch_facts hqL.1 hqL.2.1 z
  obtain ⟨sR, fR, tR, simpR⟩ := planeBranch_facts hqR.1 hqR.2.1 z
  have hAG : A x ∈ G := by rw [hAx]; exact hLG _
  have hBG : (BF x).1 ∈ G := by rw [hBx]; exact hRG _
  have hLxG : L x ∈ G := by simpa only [hadd0] using hLG 0
  have hRxG : R x ∈ G := by simpa only [hadd0] using hRG 0
  have hne : ∀ s t : ℝ, eL.η s ≠ eR.η t := fun s t => by
    have h1 := disjoint_of_apartSet (hG1 _ hAG).1 (hG1 _ hBG).1 (hG1 _ hAG).2 (hG1 _ hBG).2
      hapart.2.2 s t
    rw [hAx, hBx, hlog, hlog, exp_deck, exp_deck,
      ← eta_eq_exp (N24_5.continuous_η_of_generated hqL.1) (hG1 _ hLxG).1 iL hLx s,
      ← eta_eq_exp (N24_5.continuous_η_of_generated hqR.1) (hG1 _ hRxG).1 iR hRx t] at h1
    exact h1
  have hNL : NiceRay (L x) := (hG1 _ hLxG).1
  have hNR : NiceRay (R x) := (hG1 _ hRxG).1
  have hNg : NiceRay (L x).ground := (hG1 _ (hLG (L x).groundIndex)).1
  have hNc : NiceRay ((L x).companion (R x)) := (hG1 _ (hRG (L x).groundIndex)).1
  have htrL : (planeBranch z (L x)).trace = insert (pt z) (insert pole
      (range fun t => pt (Complex.exp (Ray.logPath ⊤ (L x).ground t) + z))) := by
    rw [hbrL, tL]
    congr 3
    funext t
    rw [eta_eq_exp (N24_5.continuous_η_of_generated hqL.1) hNL iL hLx t,
      show (L x).ground = Ray.addIndex (L x) (L x).groundIndex from rfl, hlog, exp_deck]
  have htrR : (planeBranch z (R x)).trace = insert (pt z) (insert pole
      (range fun t => pt (Complex.exp (Ray.logPath ⊤ ((L x).companion (R x)) t) + z))) := by
    rw [hbrR, tR]
    congr 3
    funext t
    rw [eta_eq_exp (N24_5.continuous_η_of_generated hqR.1) hNR iR hRx t,
      show (L x).companion (R x) = Ray.addIndex (R x) (L x).groundIndex from rfl, hlog,
      exp_deck]
  have hnest : ∀ t, Ray.logPath ⊤ (Ray.addIndex ((L x).companion (R x)) 1) t ∈
      gapOf (Seed.flow k 0 0) (π/2) (L x).ground := by
    intro t
    have hB1 : Ray.addIndex ((L x).companion (R x)) 1 = (BF x).1 := by
      rw [hBx, show (L x).companion (R x) = Ray.addIndex (R x) (L x).groundIndex from rfl,
        ray_addIndex_addIndex]
    have hA0 : (L x).ground = A x := by rw [hAx]; rfl
    rw [hB1, hA0]
    show Ray.logPath ⊤ (BF x).1 t ∈ gapOf p (θ 0) (A x)
    have hNA := (hG1 _ hAG).1
    have hNB := (hG1 _ hBG).1
    have hcl := (closeSet_iff (p := p) (θ := θ 0) hNA hNB (hG1 _ hAG).2 (hG1 _ hBG).2).1
      hW0.1.2.2 t
    have hoff : ∀ (j : ℤ), Ray.logPath ⊤ (BF x).1 t ∉ range (sheets p (θ 0) (A x) j).pos := by
      rintro j ⟨s, hs⟩
      rw [sheets_pos] at hs
      refine disjoint_of_apartSet hNA hNB (hG1 _ hAG).2 (hG1 _ hBG).2 hapart.2.2 s t ?_
      rw [← hs, exp_deck]
    have hside : ∀ (j : ℤ), ProperLine (sheets p (θ 0) (A x) j) :=
      fun j => properLine_of hNA j fun _ => rfl
    have hline : ∀ j : ℤ, N29_1.ProperLine (sheets p (θ 0) (A x) j).pos :=
      fun j => ⟨(hside j).cont, (hside j).inj, (hside j).bot, (hside j).top⟩
    have hsub : gapOf p (θ 0) (A x) ⊆
        N29_1.upSet (sheets p (θ 0) (A x) 0).pos ∩ N29_1.downSet (sheets p (θ 0) (A x) 1).pos :=
      Subset.rfl
    have h01 := closure_mono hsub hcl
    constructor
    · have h1 := closure_mono inter_subset_left h01
      obtain ⟨-, hd, hdis', hcov, -⟩ := (hline 0).sides
      rcases Classical.em (Ray.logPath ⊤ (BF x).1 t ∈
          N29_1.upSet (sheets p (θ 0) (A x) 0).pos) with h2 | h2
      · exact h2
      have h3 : Ray.logPath ⊤ (BF x).1 t ∈
          N29_1.upSet (sheets p (θ 0) (A x) 0).pos ∪ N29_1.downSet (sheets p (θ 0) (A x) 0).pos :=
        hcov ▸ hoff 0
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h1 _ hd (h3.resolve_left h2)
      exact absurd hw (disjoint_left.1 hdis' hw')
    · have h1 := closure_mono inter_subset_right h01
      obtain ⟨hu, -, hdis', hcov, -⟩ := (hline 1).sides
      rcases Classical.em (Ray.logPath ⊤ (BF x).1 t ∈
          N29_1.downSet (sheets p (θ 0) (A x) 1).pos) with h2 | h2
      · exact h2
      have h3 : Ray.logPath ⊤ (BF x).1 t ∈
          N29_1.upSet (sheets p (θ 0) (A x) 1).pos ∪ N29_1.downSet (sheets p (θ 0) (A x) 1).pos :=
        hcov ▸ hoff 1
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h1 _ hu (h3.resolve_right h2)
      exact absurd hw' (disjoint_left.1 hdis' hw)
  show (planeBranch z (L x)).Simple ∧ (planeBranch z (R x)).Simple ∧ _
  have hmain : (planeBranch z (L x)).Simple ∧ (planeBranch z (R x)).Simple ∧
      (planeBranch z (L x)).trace ∩ (planeBranch z (R x)).trace = {pt z, pole} ∧
      (planeBranch z (L x)).start = pt z ∧ (planeBranch z (R x)).start = pt z ∧
      (planeBranch z (L x)).finish = pole ∧ (planeBranch z (R x)).finish = pole := by
    rw [hbrL, hbrR]
    refine ⟨simpL hqL.2.2.1 hqL.2.2.2.1, simpR hqR.2.2.1 hqR.2.2.2.1, ?_, sL, sR, fL, fR⟩
    rw [tL, tR]
    apply Subset.antisymm
    · rintro w ⟨h1, h2⟩
      rcases h1 with rfl | rfl | ⟨s, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      rcases h2 with h2 | h2 | ⟨t, h2⟩
      · exact Or.inl h2
      · exact Or.inr h2
      · exact absurd (add_right_cancel (OnePoint.coe_injective h2)).symm (hne s t)
    · rintro w (rfl | rfl)
      · exact ⟨mem_insert _ _, mem_insert _ _⟩
      · exact ⟨mem_insert_of_mem _ (mem_insert _ _), mem_insert_of_mem _ (mem_insert _ _)⟩
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hmain
  exact ⟨m1, m2, m3, m4, m5, m6, m7, hNg, hNc, htrL, htrR, hnest⟩

theorem Separated (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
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
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    ∀ᵐ x ∂P, let A := planeBranch z (L x)
      let B := planeBranch z (R x)
      A.Simple ∧ B.Simple ∧ A.trace ∩ B.trace = {pt z,pole} ∧
      A.start = pt z ∧ B.start = pt z ∧ A.finish = pole ∧ B.finish = pole := by
  intro c d
  refine (Separated_nested k P z h L R h28_3 h29_5 h29_7 h29_8 hk hu hp hl hr).mono fun x hx => ?_
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, -⟩ := hx
  exact ⟨m1, m2, m3, m4, m5, m6, m7⟩

end IGBlueprint.Lib.N34_3
