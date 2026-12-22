import IGBlueprint.Lib.N34_3_Assembly
import IGBlueprint.Lib.N34_3_DiskReading
import IGBlueprint.Lib.N34_3_HRec
import IGBlueprint.Lib.N34_4LeftPocket
import IGBlueprint.Lib.N34_4MarkInverse
import IGBlueprint.Lib.N34_4PocketAt
import IGBlueprint.Lib.N34_4PocketChoice

/-! Node 34.3 from a measurable choice of the normalised pocket of a chord.

`disk_reading_of_choice` needs the pockets of the chord chosen so that the left chart is
normalised like a scaled lens. The choice is made from the chord and the preimages under the
full slit lens of the points of `planeList`, both of which are measurable for the law of the
data. `n34_3_of_choice` takes it as the hypothesis `hpc`; `n34_3_closed` discharges it by
`pocket_choice`. The remaining hypotheses are open nodes of the blueprint. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

open private liftMap_diff from IGBlueprint.Lib.N29_8NameUnique

set_option linter.unusedSectionVars false

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N34_4

variable {Ω : Type} [MeasurableSpace Ω]

/-- Every lens based on the first ray has an injective projection, for the law of that ray. -/
theorem ae_full_injective (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
    (L R : Ω → Ray) (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (S : Sample k P z h L R H γ) :
    ∀ᵐ a ∂P.map (rayA γ), ∀ l : Lens, l.based (fp k) (π/2) a →
      InjOn l.project IGBlueprint.H := by
  have hP := S.hp
  obtain ⟨hflow, hchi, hper, -, -, -, -⟩ := Parameters k S.hk S.hu
  have hgood : (fp k).good := PlaneTurn.flow_good hflow
  have hqq : (fp k).q < 4 := by change k < 4; linarith [S.hu]
  have hd : (![π/2, 3*π/2] : Fin 2 → ℝ) 1 - (![π/2, 3*π/2] : Fin 2 → ℝ) 0 ∈
      Ioo 0 ((fp k).r/(fp k).σ) := by
    have hpr : (fp k).r = fullTurn * chi k := hper
    have hσ : (fp k).σ = chi k := rfl
    change 3*π/2 - π/2 ∈ Ioo 0 ((fp k).r/(fp k).σ)
    rw [hpr, hσ, mul_div_cancel_right₀ _ hchi.ne']
    have := Real.pi_pos
    unfold fullTurn
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Ω', _, P', h', γ', hg', htr⟩ := ConicCanonical.conicPair_canonical hgood hqq S.hc
  refine htr (fun a => ∀ l : Lens, l.based (fp k) (π/2) a → InjOn l.project IGBlueprint.H) ?_
  filter_upwards [N29_8.ae_ground_strip (γ := γ') (h := h') hgood hqq hg' hd
    (fun j => N29_8.ae_sequence hgood hqq hg' j)] with x hsx l hb
  have hinc := hb.1
  have hv : l.valid := hinc.1
  obtain ⟨b, hs⟩ := hsx
  have hsub : points l.dom ⊆
      (sheets (fp k) (π/2) (γ' x 0).ground 0).gapRegion
        (sheets (fp k) (π/2) (γ' x 0).ground 1) := by
    obtain ⟨w, -, hw⟩ := hinc.2.1
    rw [hw]
    exact connectedComponentIn_subset _ _
  change N29_5.StripData (sheets (fp k) (π/2) (γ' x 0).ground 0) b
    (sheets (fp k) (π/2) (γ' x 0).ground 1) at hs
  rw [N29_5.gapRegion_eq (N29_5.deckPair_of_strip hs)] at hsub
  obtain ⟨-, hli, hmaps, -⟩ := liftMap_diff hv
  exact (N29_5.exp_injOn_gap (N29_5.deckPair_of_strip hs)).comp hli
    fun w hw => hsub (hmaps hw)

/-- The image of a nonempty open part of the half-plane under an injective lens projection
contains a point of `planeList`. -/
theorem exists_planeList_image {l : Lens} (hl : l.valid)
    (hi : InjOn l.project QuantumZipper.H) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hUH : U ⊆ QuantumZipper.H) : ∃ n, planeList n ∈ l.project '' U := by
  obtain ⟨hd, -, -, -⟩ := liftMap_diff hl
  have hli : InjOn l.liftMap QuantumZipper.H := fun a ha b hb e =>
    hi ha hb (congrArg Complex.exp e)
  have hHo : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have hHc : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
  have han : AnalyticOnNhd ℂ l.liftMap QuantumZipper.H := DifferentiableOn.analyticOnNhd hd hHo
  have hopen : IsOpen (l.liftMap '' U) := by
    rcases han.is_constant_or_isOpen hHc with ⟨c, hc⟩ | ho
    · have h1 : Complex.I ∈ QuantumZipper.H := by
        change 0 < Complex.I.im
        simp
      have h2 : 2 * Complex.I ∈ QuantumZipper.H := by
        change 0 < (2 * Complex.I).im
        simp
      have h3 := hli h1 h2 ((hc _ h1).trans (hc _ h2).symm)
      have h4 := congrArg Complex.im h3
      simp at h4
    · exact ho U hUH hU
  have himg : l.project '' U = Complex.exp '' (l.liftMap '' U) := image_comp _ _ _
  have hop : IsOpen (l.project '' U) := by
    rw [himg]
    exact Complex.isOpenMap_exp _ hopen
  exact N29_7.planeList_dense.exists_mem_open hop (hne.image _)

/-- A measurable choice of the two pockets whose left chart is normalised. -/
theorem disk_choice (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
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
    (hpc : ∀ (s : Side) (μ : Measure ((ℕ → ℂ) × Curve)) [IsFiniteMeasure μ],
      (∀ᵐ y ∂μ, y.2.Simple ∧ halfChord y.2 ∧ ∃ p : Pocket, p.ofChord y.2 ∧ p.side = s) →
      ∃ q : (ℕ → ℂ) × Curve → Pocket, Measurable q ∧ ∀ᵐ y ∂μ, PocketAt s (q y) y.1 y.2) :
    ∃ q : Side → Ray × Curve → Pocket, Selection P k γ q ∧
      ∀ᵐ x ∂P,
        let f := fullLens k (rayA γ x)
        let p := q .left (rayA γ x, chordT k γ x)
        ∃ u ∈ QuantumZipper.H, ‖u‖ = 1 ∧ f.project (localCoord p.chart u) =
          planeList (sInf {i | planeList i ∈ f.project '' points p.dom}) := by
  have hP := S.hp
  obtain ⟨hflow, -, -, -, -, -, -⟩ := Parameters k S.hk S.hu
  have h298 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      ∀ h, conicPair (Seed.flow k α β) P θ h γ →
        Conditional P (fun x => (γ x 0).ground)
          (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField (Seed.flow k α β) (h x)))
          (LensGraphs (Seed.flow k α β) (θ 0) (θ 1)) :=
    fun k α β P θ γ a b c d e h hc => ((h29_8 k α β P θ γ a b c d e).1 h hc).2
  have htm : AEMeasurable (triple k γ H) P := triple_aemeasurable k P H γ hflow S.hc @h298
  obtain ⟨hlens, Φ, hΦ⟩ := full_measurable k P z h L R H γ S @h29_7 @h298
  have hct : ∀ᵐ x ∂P, chordP k γ H Φ x = chordT k γ x := by
    filter_upwards [ae_of_ae_map htm hΦ.2] with x hx
    change (Φ (triple k γ H x)).1 = _
    rw [hx]
    rfl
  have hcp : AEMeasurable (chordP k γ H Φ) P := hΦ.1.fst.comp_aemeasurable htm
  have hcm : AEMeasurable (chordT k γ) P := hcp.congr hct
  have ham : AEMeasurable (rayA γ) P := measurable_fst.comp_aemeasurable htm
  obtain ⟨G, hG, -, hGe⟩ := full_chart k P z h L R H γ S @h29_7
  set G' : Ray → SphereMap := fun a w => if w ∈ closure half then G a w else pt 0 with hG'd
  have hG' : ∀ w, Measurable fun a => G' a w := by
    intro w
    by_cases hw : w ∈ closure half
    · simp only [hG'd, if_pos hw]
      exact hG w hw
    · simp only [hG'd, if_neg hw]
      exact measurable_const
  obtain ⟨Z, hZm, hZ⟩ := lens_inverse (fullLens k) G' hG' planeList
  set Y : Ray → ℕ → ℂ := fun a n => Nat.casesOn n 0 (Z a) with hYd
  have hYm : Measurable Y := by
    refine measurable_pi_iff.2 fun n => ?_
    cases n with
    | zero => exact measurable_const
    | succ n => exact (measurable_pi_apply n).comp hZm
  have hpm : AEMeasurable (fun x => (Y (rayA γ x), chordT k γ x)) P :=
    (hYm.comp_aemeasurable ham).prodMk hcm
  set μ := P.map (fun x => (Y (rayA γ x), chordT k γ x)) with hμd
  have hQ : ∀ s : Side, ∃ Q : (ℕ → ℂ) × Curve → Pocket, Measurable Q ∧
      ∀ᵐ y ∂μ, PocketAt s (Q y) y.1 y.2 := by
    intro s
    refine hpc s μ ?_
    have h1 := chord_pocket_ae k P H γ hflow S.hc @h29_8 (fullLens k) hlens Φ hΦ s
    rw [Measure.map_congr hct] at h1
    have h2 : μ.map Prod.snd = P.map (chordT k γ) :=
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpm
    rw [← h2] at h1
    exact ae_of_ae_map measurable_snd.aemeasurable h1
  choose Q hQm hQ using hQ
  have hx : ∀ᵐ x ∂P, ∀ s,
      PocketAt s (Q s (Y (rayA γ x), chordT k γ x)) (Y (rayA γ x)) (chordT k γ x) := by
    filter_upwards [ae_of_ae_map hpm (hQ .left), ae_of_ae_map hpm (hQ .right)] with x h1 h2 s
    cases s
    · exact h1
    · exact h2
  refine ⟨fun s y => Q s (Y y.1, y.2), ⟨fun s => (hQm s).comp
    ((hYm.comp measurable_fst).prodMk measurable_snd), ?_⟩, ?_⟩
  · filter_upwards [hx] with x hx e
    exact ⟨(hx e).1, (hx e).2.1⟩
  have hinj := ae_full_injective k P z h L R H γ S
  filter_upwards [hx, ae_of_ae_map ham hlens, ae_of_ae_map ham hinj, hGe] with x hx hl hi he
  intro f p
  have hv : f.valid := hl.1.1.1
  have hfi : InjOn f.project QuantumZipper.H := hi f hl.1
  have heq : EqOn (G' (rayA γ x)) f.chart (closure half) := by
    intro w hw
    simp only [hG'd, if_pos hw]
    exact he hw
  have hInv := hZ (rayA γ x) hv hfi heq
  have hat : PocketAt .left p (Y (rayA γ x)) (chordT k γ x) := hx .left
  obtain ⟨w, hw, hdom⟩ := hat.1.2.2.2.1
  have hUH : points p.dom ⊆ QuantumZipper.H := by
    rw [hdom]
    exact (connectedComponentIn_subset _ _).trans diff_subset
  have hUne : (points p.dom).Nonempty := by
    rw [hdom]
    exact ⟨w, mem_connectedComponentIn hw⟩
  have hUo : IsOpen (points p.dom) := p.dom.2
  have hne : {i | planeList i ∈ f.project '' points p.dom}.Nonempty :=
    exists_planeList_image hv hfi hUo hUne hUH
  set n := sInf {i | planeList i ∈ f.project '' points p.dom} with hn
  obtain ⟨v, hvU, hve⟩ : planeList n ∈ f.project '' points p.dom := Nat.sInf_mem hne
  have hmaps : MapsTo f.liftMap QuantumZipper.H (points f.dom) := (liftMap_diff hv).2.2.1
  have hphys : ∀ u ∈ QuantumZipper.H, f.project u ∈ f.physical := fun u hu =>
    ⟨f.liftMap u, hmaps hu, rfl⟩
  have hZn := (hInv n).1 (hve ▸ hphys v (hUH hvU))
  have hZv : Z (rayA γ x) n = v := hfi hZn.1 (hUH hvU) (hZn.2.trans hve.symm)
  have hfirst : ∀ i < n, Y (rayA γ x) (i+1) ∉ points p.dom := by
    intro i hin hmem
    change Z (rayA γ x) i ∈ points p.dom at hmem
    by_cases hc : planeList i ∈ f.physical
    · have h1 := (hInv i).1 hc
      exact Nat.notMem_of_lt_sInf hin ⟨_, hmem, h1.2⟩
    · exact (hInv i).2 hc (hUH hmem)
  obtain ⟨u, hu, hu1, hue⟩ := hat.2.2.2 n (show Z (rayA γ x) n ∈ points p.dom from hZv ▸ hvU)
    hfirst
  refine ⟨u, hu, hu1, ?_⟩
  change f.project (localCoord p.chart u) = planeList n
  rw [hue]
  change f.project (Z (rayA γ x) n) = planeList n
  exact hZn.2

/-- Node 34.3 from a measurable choice of the normalised pocket. -/
theorem n34_3_of_choice (k : ℝ) (P : Measure Ω)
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
    (hpc : ∀ (s : Side) (μ : Measure ((ℕ → ℂ) × Curve)) [IsFiniteMeasure μ],
      (∀ᵐ y ∂μ, y.2.Simple ∧ halfChord y.2 ∧ ∃ p : Pocket, p.ofChord y.2 ∧ p.side = s) →
      ∃ q : (ℕ → ℂ) × Curve → Pocket, Measurable q ∧ ∀ᵐ y ∂μ, PocketAt s (q y) y.1 y.2) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    (∀ᵐ x ∂P, (c x).atMark z ∧ (c x).singleDisk k (d x) z) ∧
    cellLaw P k z d (wallSection k L h) c :=
  n34_3 k P z h L R h28_3 @h29_5 @h29_7 @h29_8 @h31_6 h32_2 @h32_3 hk hu hp hl hr
    fun w _ hs H γ S hfull =>
      disk_reading_of_choice k P z h L R H γ S h28_3 @h29_5 @h29_7 @h29_8 hs hfull w
        (disk_choice k P z h L R H γ S @h29_7 @h29_8 hpc)

/-- Node 34.3, from the statements of the open nodes it rests on. -/
theorem n34_3_closed (k : ℝ) (P : Measure Ω)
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
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    (∀ᵐ x ∂P, (c x).atMark z ∧ (c x).singleDisk k (d x) z) ∧
    cellLaw P k z d (wallSection k L h) c :=
  n34_3_of_choice k P z h L R h28_3 @h29_5 @h29_7 @h29_8 @h31_6 h32_2 @h32_3 hk hu hp hl hr
    fun s μ _ hμ => pocket_choice s μ hμ

end IGBlueprint.Lib.N34_3

end
