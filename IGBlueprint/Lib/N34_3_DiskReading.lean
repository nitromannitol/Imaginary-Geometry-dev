import IGBlueprint.Lib.N34_3_PocketChord
import IGBlueprint.Lib.N34_3_NoiseDefs
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N29_8LensTurn
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N28_4Simple
import IGBlueprint.Lib.N5_3FinArms
import IGBlueprint.Lib.N5_3FinShore
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N34_4SideRead
import IGBlueprint.Lib.N5_3FinField
import IGBlueprint.Lib.N5_3FinTransfer

/-! Node 34.3: the disk lens of the walls is the full slit lens of the first ray composed with
the chart of the left pocket, hence its field is the field of the pocket up to a constant.
The measurable choice of normalized pockets is an assumption. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_1

variable {Ω : Type} [MeasurableSpace Ω]

/-- The pockets of the chord can be chosen so that the disk lens of the walls is the full
slit lens of the first ray composed with the left pocket chart, and the lifted arguments add
up. The choice of the normalized pockets is an assumption here. -/
theorem disk_lens_of_choice (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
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
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) (w : ℂ)
    (hchoice : ∃ q : Side → Ray × Curve → Pocket, Selection P k γ q ∧
      ∀ᵐ x ∂P,
        let f := fullLens k (rayA γ x)
        let p := q .left (rayA γ x, chordT k γ x)
        ∃ u ∈ QuantumZipper.H, ‖u‖ = 1 ∧ f.project (localCoord p.chart u) =
          planeList (sInf {i | planeList i ∈ f.project '' points p.dom})) :
    ∃ q : Side → Ray × Curve → Pocket, Selection P k γ q ∧
      ∀ᵐ x ∂rightEvent k P z h w,
        let f := fullLens k (rayA γ x)
        let p := q .left (rayA γ x, chordT k γ x)
        let l := rightLens k z w L R x
        InjOn f.project QuantumZipper.H ∧
          EqOn l.project (f.project ∘ localCoord p.chart) QuantumZipper.H ∧
          EqOn (fun u => (l.liftMap u).im + l.argument u)
            (fun u => (f.liftMap (localCoord p.chart u)).im +
              f.argument (localCoord p.chart u) + p.arg u - fullTurn) QuantumZipper.H := by
  obtain ⟨q, hq, hnorm⟩ := hchoice
  refine ⟨q, hq, ?_⟩
  have hchord := disk_chord k P z h L R H γ S h28_3 h29_5 h29_7 h29_8 hfull w
  have hY : AEMeasurable (fun x => (ordinaryContour k (h x)).openSide z .right) P := by
    obtain ⟨hZ, g, hg, hge⟩ := hs.1 .right
    exact (hg.comp_aemeasurable hZ).congr hge
  unfold rightEvent
  have hmem : ∀ᵐ x ∂P.restrict {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)},
      w ∈ points ((ordinaryContour k (h x)).openSide z .right) :=
    ae_restrict_mem₀ (hY.nullMeasurable (N34_4.measurableSet_mem_window w))
  filter_upwards [ae_restrict_of_ae hchord, ae_restrict_of_ae hnorm, ae_restrict_of_ae hq.2,
    ae_restrict_of_ae S.hg, hmem] with x hc hn hsel hg hw
  intro f p l
  obtain ⟨p', hs', h0, h1, hof', hhalf, hinj, hproj, harg⟩ := hc hw
  obtain ⟨hof, hside⟩ := hsel .left
  have hgood : N5_3Fin.Good (chordT k γ x) := by
    refine ⟨?_, hhalf⟩
    have := hof'.2.2.2.2.2.2.2.2.1
    rwa [Pocket.arc, h0, h1, N1_1.part_zero_one] at this
  have hdom : p.dom = p'.dom := by
    have hlt : p.first < p.last := hof.2.1
    have ht : (p.first + p.last)/2 ∈ Ioo p.first p.last := by
      constructor <;> linarith
    have h0p : 0 ≤ p.first := hof.1
    have h1p : p.last ≤ 1 := hof.2.2.1
    have ht' : (p.first + p.last)/2 ∈ Ioo p'.first p'.last := by
      rw [h0, h1]
      exact ⟨lt_of_le_of_lt h0p ht.1, lt_of_lt_of_le ht.2 h1p⟩
    exact N5_3Fin.dom_of_overlap hgood hof hside hof' hs' ht ht'
  obtain ⟨a, ha, he⟩ := N5_3Fin.same_disk hgood hof hof' hdom
  have hloc : ∀ u ∈ QuantumZipper.H,
      localCoord p.chart u = localCoord p'.chart ((a:ℂ) * u) := fun u hu =>
    N5_3Fin.local_dilated he hu
  have haH : ∀ u ∈ QuantumZipper.H, (a:ℂ) * u ∈ QuantumZipper.H := fun u hu => by
    change 0 < ((a:ℂ) * u).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos ha hu
  -- the normalization forces the dilation to be trivial
  have ha1 : a = 1 := by
    have hfacts := N4_5J.pocket_facts hof'
    have hlinj : InjOn l.project QuantumZipper.H := by
      intro u hu v hv huv
      rw [hproj hu, hproj hv] at huv
      exact hfacts.2.2.1 hu hv
        (hinj (hfacts.2.1 hu) (hfacts.2.1 hv) huv)
    have hlv : l.valid ∧ l.scaled := by
      have hex : ∃ l : Lens, l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w-z ∈ l.physical := by
        obtain ⟨⟨l', h1', h2'⟩, hall⟩ := hg
        have h3 := (hall l' h1').1
        have hwl : w ∈ points (l'.window z) := by
          rw [h3]; exact hw
        obtain ⟨b, hb, hbw⟩ := (interior_subset hwl : w ∈ (fun u => u+z) '' l'.physical)
        exact ⟨l', h1', h2', by rw [← hbw]; simpa using hb⟩
      have hl : l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w-z ∈ l.physical :=
        Classical.epsilon_spec hex
      exact ⟨hl.1.1.1, hl.2.1⟩
    obtain ⟨u1, hu1, hn1, e1⟩ := hlv.2
    obtain ⟨u2, hu2, hn2, e2⟩ := hn
    have hphys : l.physical = f.project '' points p.dom := by
      have himg : l.physical = l.project '' QuantumZipper.H := by
        unfold Lens.physical Lens.project
        rw [image_comp]
        exact congrArg (Complex.exp '' ·) (lens_half hlv.1).1.image_eq.symm
      refine himg.trans (hproj.image_eq.trans ?_)
      rw [image_comp]
      exact congrArg (f.project '' ·) (hfacts.2.2.2.1.trans (congrArg points hdom.symm))
    rw [hphys] at e1
    change f.project (localCoord p.chart u2) = _ at e2
    rw [hloc u2 hu2, ← Function.comp_apply (f := f.project), ← hproj (haH u2 hu2), ← e1] at e2
    have h := congrArg norm (hlinj (haH u2 hu2) hu1 e2)
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, hn2, hn1, mul_one] at h
  have hloc1 : ∀ u ∈ QuantumZipper.H, localCoord p.chart u = localCoord p'.chart u :=
    fun u hu => by rw [hloc u hu, ha1, Complex.ofReal_one, one_mul]
  have harg1 : ∀ u ∈ QuantumZipper.H, p.arg u = p'.arg u := by
    intro u hu
    have := N5_3Fin.arg_transfer (q := p') (q' := p) (c := chordT k γ x) (d := chordT k γ x)
      hof' hof (by rw [hside, hs']) one_pos one_pos
      (fun ζ hζ => by rw [Complex.ofReal_one, one_mul, one_mul, hloc1 ζ hζ]) hu
    rwa [Complex.ofReal_one, one_mul] at this
  refine ⟨hinj, fun u hu => ?_, fun u hu => ?_⟩
  · rw [Function.comp_apply, hloc1 u hu]
    exact hproj hu
  · change _ = (f.liftMap (localCoord p.chart u)).im + f.argument (localCoord p.chart u)
      + p.arg u - fullTurn
    rw [hloc1 u hu, harg1 u hu]
    exact harg hu

/-- The field of the right disk lens is the field of the left pocket, shifted. -/
theorem disk_reading_of_choice (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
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
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) (w : ℂ)
    (hchoice : ∃ q : Side → Ray × Curve → Pocket, Selection P k γ q ∧
      ∀ᵐ x ∂P,
        let f := fullLens k (rayA γ x)
        let p := q .left (rayA γ x, chordT k γ x)
        ∃ u ∈ QuantumZipper.H, ‖u‖ = 1 ∧ f.project (localCoord p.chart u) =
          planeList (sInf {i | planeList i ∈ f.project '' points p.dom})) :
    ∃ q : Side → Ray × Curve → Pocket, Selection P k γ q ∧
      ∀ᵐ x ∂rightEvent k P z h w,
        (rightLens k z w L R x).unsigned k z (wallSection k L h x) =
          shift (pocketV k γ H q .left x) (π*chi k/2) := by
  obtain ⟨q, hq, hgeo⟩ := disk_lens_of_choice k P z h L R H γ S h28_3 h29_5 h29_7 h29_8 hs hfull w
    hchoice
  refine ⟨q, hq, ?_⟩
  have hfu : ∀ᵐ x ∂P, (fullLens k (rayA γ x)).valid := by
    filter_upwards [hfull] with x hx
    have hs := Classical.epsilon_spec hx
    exact hs.1.1.1
  unfold rightEvent at hgeo ⊢
  filter_upwards [hgeo, ae_restrict_of_ae hfu, ae_restrict_of_ae hq.2,
    ae_restrict_of_ae S.hae] with x hg hv hsel hae
  obtain ⟨hinj, hproj, harg⟩ := hg
  have hfield : fieldS k γ H x = moveField ⊤ z 0 (wallSection k L h x) := by
    unfold fieldS
    exact hae.2.2
  set f := fullLens k (rayA γ x) with hf
  set p := q .left (rayA γ x, chordT k γ x) with hp
  set l := rightLens k z w L R x with hl
  obtain ⟨hof, -⟩ := hsel .left
  rw [← hp] at hof
  obtain ⟨-, -, -, hcomp, hstrip, -, -, -, -, hcal⟩ := hof
  have hsub : points p.dom ⊆ QuantumZipper.H := by
    obtain ⟨v, -, hV⟩ := hcomp
    rw [hV]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hpole : pole ∉ onSphere p.dom := by
    rintro ⟨u, -, hu⟩
    exact OnePoint.coe_ne_infty u hu
  have hconf := N17_2Chart.conformal hpole hstrip
  set φ := localCoord p.chart with hφ
  have hφd : DifferentiableOn ℂ φ QuantumZipper.H := hconf.1
  have hφm : MapsTo φ QuantumZipper.H QuantumZipper.H := fun u hu => by
    obtain ⟨v, hv1, hv2⟩ := hconf.2.1 hu
    exact hsub (OnePoint.coe_injective hv2 ▸ hv1)
  have hφi : InjOn φ QuantumZipper.H := hconf.2.2.1
  have hac : ContinuousOn p.arg QuantumZipper.H := hcal.1.1
  have hFd : DifferentiableOn ℂ f.liftMap QuantumZipper.H := by
    intro u hu
    exact (hv.1.2.2.2.2 u (mem_image_of_mem _ hu)
      (by exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hfd : DifferentiableOn ℂ f.project QuantumZipper.H := hFd.cexp
  have harc : ContinuousOn f.argument QuantumZipper.H := N29_8.continuousOn_argument hv
  have hFim : ContinuousOn (fun u => (f.liftMap u).im) QuantumZipper.H :=
    Complex.continuous_im.comp_continuousOn hFd.continuousOn
  set α : ℂ → ℝ := fun u => 3*π/2*(fp k).σ - ((fp k).A+(fp k).σ)*(f.liftMap u).im -
      (fp k).b*(f.liftMap u).re - (fp k).σ*f.argument u with hα
  have hA : (fp k).A = 0 := N28_4.flow_A ⟨S.hk, S.hu.trans_lt (by norm_num)⟩
  have hb : (fp k).b = 0 := rfl
  have hσ : (fp k).σ = chi k := rfl
  have hαc : ContinuousOn α QuantumZipper.H := by
    simp only [hα, hA, hb, hσ, zero_mul, sub_zero, zero_add]
    exact (continuousOn_const.sub (continuousOn_const.mul hFim)).sub
      (continuousOn_const.mul harc)
  have hβc : ContinuousOn (fun u => -chi k*p.arg u) QuantumZipper.H :=
    continuousOn_const.mul hac
  set s := moveField ⊤ z 0 (wallSection k L h x) with hs
  have h1 : pocketV k γ H q .left x =
      coordField hWin φ p.arg (chi k) (pullAdd hWin f.project α s) := by
    unfold pocketV Pocket.inPocket fieldG fullField Lens.field
    rw [hfield]
  have h2 : coordField hWin φ p.arg (chi k) (pullAdd hWin f.project α s) =
      pullAdd hWin (f.project ∘ φ) (fun u => α (φ u) + -chi k*p.arg u) s :=
    N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) hfd hinj
      (fun _ _ => trivial) hαc hφd hφi hφm hβc s
  have h3 : shift (pullAdd hWin (f.project ∘ φ) (fun u => α (φ u) + -chi k*p.arg u) s)
        (π*chi k/2) =
      pullAdd hWin (f.project ∘ φ)
        (fun u => α (φ u) + -chi k*p.arg u + π*chi k/2) s := by
    have hgd : DifferentiableOn ℂ (f.project ∘ φ) QuantumZipper.H := hfd.comp hφd hφm
    have hgi : InjOn (f.project ∘ φ) QuantumZipper.H := hinj.comp hφi hφm
    have hgm : MapsTo (f.project ∘ φ) (points hWin) (points (⊤ : Window)) := fun _ _ => trivial
    have hbc : ContinuousOn (fun u => α (φ u) + -chi k*p.arg u) QuantumZipper.H :=
      (hαc.comp hφd.continuousOn hφm).add hβc
    rw [← N21_2.pullAdd_shift_window (U := ⊤) (V := hWin) hgd hgi hgm hbc]
    exact N27_1.TotalField.pullAdd_add_regular (U := ⊤) (V := hWin)
      (g := fun _ => π*chi k/2) hgd hgi hgm hbc continuousOn_const
      (locallyIntegrableOn_const _) s
  have h4 : l.unsigned k z (wallSection k L h x) =
      pullAdd hWin (f.project ∘ φ)
        (fun u => α (φ u) + -chi k*p.arg u + π*chi k/2) s := by
    unfold Lens.unsigned Lens.field
    rw [← hs]
    refine N4_6FieldRead.pullAdd_congr_on s hproj fun u hu => ?_
    have h' := harg hu
    change 0*(fp k).σ - ((fp k).A+(fp k).σ)*(l.liftMap u).im -
      (fp k).b*(l.liftMap u).re - (fp k).σ*l.argument u = _
    simp only [hα, hA, hb, hσ]
    simp only [fullTurn] at h'
    linear_combination (-chi k) * h'
  rw [h4, h1, h2, h3]

end IGBlueprint.Lib.N34_3
