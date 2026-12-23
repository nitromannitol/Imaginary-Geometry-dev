import IGBlueprint.S29Cones
import IGBlueprint.S29Banks
import IGBlueprint.S28Graph
import IGBlueprint.S32Contour
import IGBlueprint.S04Path
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.N34_3_NoiseDefs
import IGBlueprint.Lib.N34_3_NoiseGlue
import IGBlueprint.Lib.N34_3_PlainShift
import IGBlueprint.Lib.N34_4SideRead
import IGBlueprint.Lib.N34_4MarkDefs
import IGBlueprint.Lib.N34_4PocketNoise
import IGBlueprint.Lib.N34_4PocketAt
import IGBlueprint.Lib.N34_4PocketChoice
import IGBlueprint.Lib.N34_4LeftPocket
import IGBlueprint.Lib.N34_4MarkInverse
import IGBlueprint.Lib.N34_4MarkSample
import IGBlueprint.Lib.N29_8LensTurn
import IGBlueprint.Lib.N28_4Simple

/-! Node 34.4: the right disk lens reads the wall field as a normalised left pocket of the chord of the
second ray reads the field of the lens at the mark. The pocket is a measurable function of the first ray and
the chord. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- The right disk lens is a left pocket of the chord in the lens at the mark. -/
theorem mark_pocket (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧
      w-z ∈ f.physical)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (hΦ : Read P k (markLens k (w-z)) γ H Φ) :
    ∃ q : Ray × Curve → Pocket, Measurable q ∧
      (∀ᵐ y ∂rayChordLaw P k γ H Φ, (q y).ofChord y.2 ∧ (q y).side = .left) ∧
      ∀ᵐ x ∂rightEvent k P z h w,
        (rightLens k z w L R x).unsigned k z (wallSection k L h x) =
          shift (pocketP k γ H Φ q x) (π*chi k/2) := by
  have htri : AEMeasurable (triple k γ H) P := triple_aemeasurable k P H γ S.hk S.hc
    fun k α β P θ γ hk ha hl ho hr h hc => ((h29_8 k α β P θ γ hk ha hl ho hr).1 h hc).2
  have hray : AEMeasurable (rayA γ) P := measurable_fst.comp_aemeasurable htri
  have hch : AEMeasurable (chordP k γ H Φ) P :=
    (measurable_fst.comp hΦ.1).comp_aemeasurable htri
  have hpair : AEMeasurable (fun x => (rayA γ x, chordP k γ H Φ x)) P := hray.prodMk hch
  haveI := S.hp
  obtain ⟨Z, hZm, hZ⟩ := mark_inverse k P z h L R H γ S h29_7 h29_8 w hw hm
  have hG : Measurable fun y : Ray × Curve => (Z y.1, y.2) :=
    (hZm.comp measurable_fst).prodMk measurable_snd
  have hleft : ∀ᵐ y ∂(rayChordLaw P k γ H Φ).map (fun y : Ray × Curve => (Z y.1, y.2)),
      y.2.Simple ∧ halfChord y.2 ∧ ∃ p : Pocket, p.ofChord y.2 ∧ p.side = .left := by
    have e : ((rayChordLaw P k γ H Φ).map (fun y : Ray × Curve => (Z y.1, y.2))).map Prod.snd =
        P.map (chordP k γ H Φ) := by
      unfold rayChordLaw
      rw [Measure.map_map measurable_snd hG,
        AEMeasurable.map_map_of_aemeasurable (measurable_snd.comp hG).aemeasurable hpair]
      rfl
    have h0 := chord_pocket_ae k P H γ S.hk S.hc h29_8 (markLens k (w-z))
      (hm.mono fun a ha => ⟨(Classical.epsilon_spec ha).1, (Classical.epsilon_spec ha).2.1⟩) Φ hΦ .left
    rw [← e] at h0
    exact ae_of_ae_map measurable_snd.aemeasurable h0
  haveI : IsFiniteMeasure (rayChordLaw P k γ H Φ) := by unfold rayChordLaw; infer_instance
  obtain ⟨q₀, hq₀, hat⟩ := pocket_choice .left _ hleft
  have hlaw : ∀ᵐ y ∂rayChordLaw P k γ H Φ, PocketAt .left (q₀ (Z y.1, y.2)) (Z y.1) y.2 :=
    ae_of_ae_map hG.aemeasurable hat
  refine ⟨fun y => q₀ (Z y.1, y.2), hq₀.comp hG, hlaw.mono fun y hy => ⟨hy.1, hy.2.1⟩, ?_⟩
  set q : Ray × Curve → Pocket := fun y => q₀ (Z y.1, y.2) with hq
  have hsamp : ∀ᵐ x ∂P, PocketAt .left (q (rayA γ x, chordP k γ H Φ x)) (Z (rayA γ x))
      (chordP k γ H Φ x) := ae_of_ae_map hpair hlaw
  have hread : ∀ᵐ x ∂P, Φ (triple k γ H x) = lensRead k (markLens k (w-z)) (triple k γ H x) :=
    ae_of_ae_map htri hΦ.2
  have hfu : ∀ᵐ x ∂P, (markLens k (w-z) (rayA γ x)).valid := by
    filter_upwards [ae_of_ae_map hray hm] with x hx
    have hs := Classical.epsilon_spec hx
    exact hs.1.1.1
  have hgeo := mark_sample k P z h L R H γ S h29_7 h29_8 w hw hm
  unfold rightEvent at hgeo ⊢
  filter_upwards [hgeo, ae_restrict_of_ae hfu, ae_restrict_of_ae hsamp, ae_restrict_of_ae hread,
    ae_restrict_of_ae (ae_of_ae_map hray hZ), ae_restrict_of_ae S.hae] with x hg hv hsel hrd hzx hae
  have hfield : fieldS k γ H x = moveField ⊤ z 0 (wallSection k L h x) := by
    unfold fieldS
    exact hae.2.2
  have hΦc : chordP k γ H Φ x =
      (markLens k (w-z) (rayA γ x)).transit (fp k) (3*π/2) (rayB γ x) := congrArg Prod.fst hrd
  have hΦf : fieldP k γ H Φ x = (markLens k (w-z) (rayA γ x)).field (fp k) (3*π/2)
      (moveField ⊤ z 0 (wallSection k L h x)) := by
    rw [← hfield]
    exact congrArg Prod.snd hrd
  obtain ⟨hinj, hproj, harg⟩ := hg (Z (rayA γ x)) _ hzx
    ((congrArg (PocketAt .left (q (rayA γ x, chordP k γ H Φ x)) (Z (rayA γ x))) hΦc).mp hsel)
  set f := markLens k (w-z) (rayA γ x) with hf
  set p := q (rayA γ x, chordP k γ H Φ x) with hp
  set l := rightLens k z w L R x with hl
  have hof := hsel.1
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
  have hA : (fp k).A = 0 := N28_4.flow_A S.hk
  have hb : (fp k).b = 0 := rfl
  have hσ : (fp k).σ = chi k := rfl
  have hαc : ContinuousOn α QuantumZipper.H := by
    simp only [hα, hA, hb, hσ, zero_mul, sub_zero, zero_add]
    exact (continuousOn_const.sub (continuousOn_const.mul hFim)).sub
      (continuousOn_const.mul harc)
  have hβc : ContinuousOn (fun u => -chi k*p.arg u) QuantumZipper.H :=
    continuousOn_const.mul hac
  set s := moveField ⊤ z 0 (wallSection k L h x) with hs
  have h1 : pocketP k γ H Φ q x =
      coordField hWin φ p.arg (chi k) (pullAdd hWin f.project α s) := by
    unfold pocketP Pocket.inPocket
    rw [← hp, hΦf]
    rfl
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

end IGBlueprint.Lib.N34_4
