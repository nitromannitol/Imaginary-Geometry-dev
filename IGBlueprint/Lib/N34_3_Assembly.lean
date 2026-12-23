import IGBlueprint.ContourCells
import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N34_3_PocketLens
import IGBlueprint.Lib.N34_3_WideRemaining
import IGBlueprint.Lib.N34_3_WideBlock
import IGBlueprint.Lib.N34_3_WideCode
import IGBlueprint.Lib.N34_3_WideOrder
import IGBlueprint.Lib.N34_3_WindowMiss
import IGBlueprint.Lib.N34_3_NoiseGlue
import IGBlueprint.Lib.N34_3_NoiseFullSlit
import IGBlueprint.Lib.N34_3_WallsChord
import IGBlueprint.Lib.N34_3_OffWindow
import IGBlueprint.Lib.N34_3_HRec
import IGBlueprint.Lib.N34_3_PlainShift
import IGBlueprint.Lib.N34_4PocketNoise
import IGBlueprint.Lib.N34_4SidesDom
import IGBlueprint.Lib.N34_4SelectionLaw
import IGBlueprint.Lib.N34_4FullMeasurable

/-! Node 34.3, card 14: the assembly. The noise of the right disk (`noise_given`,
`wideNoise`) and the statement of the node. The reading of the disk field from the
left pocket enters as the hypothesis `hdisk`; the open nodes enter as hypotheses
written out. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N34_4

variable {Ω : Type} [MeasurableSpace Ω]

/-- The left pocket field is independent of the grounded ray, the chord and the
right pocket field. -/
theorem full_pocket_noise (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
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
      ∀ h, conicPair (Seed.flow k α β) P θ h γ →
        Conditional P (fun x => (γ x 0).ground)
          (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField (Seed.flow k α β) (h x)))
          (LensGraphs (Seed.flow k α β) (θ 0) (θ 1)))
    (q : Side → Ray × Curve → Pocket) (hq : Selection P k γ q) :
    Given P (fun x => (rayA γ x, chordT k γ x, pocketV k γ H q .right x))
      (pocketV k γ H q .left) (fun _ => (leftPocketSteps k).law) := by
  have hp : IsProbabilityMeasure P := S.hp
  obtain ⟨hl, Φ, hΦ⟩ := full_measurable k P z h L R H γ S h29_7 h29_8
  have hflow : flowing k := ⟨S.hk, lt_of_le_of_lt S.hu (by norm_num)⟩
  have hT : AEMeasurable (triple k γ H) P := triple_aemeasurable k P H γ hflow S.hc h29_8
  have hC : ∀ᵐ x ∂P, chordP k γ H Φ x = chordT k γ x ∧ fieldP k γ H Φ x = fieldG k γ H x := by
    filter_upwards [ae_of_ae_map hT hΦ.2] with x hx
    exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  have heq : (fun x => (rayA γ x, chordP k γ H Φ x)) =ᵐ[P]
      fun x => (rayA γ x, chordT k γ x) := by
    filter_upwards [hC] with x hx
    rw [hx.1]
  have hm : AEMeasurable (fun x => (rayA γ x, chordT k γ x)) P :=
    ((measurable_fst.comp_aemeasurable hT).prodMk
      ((measurable_fst.comp hΦ.1).comp_aemeasurable hT)).congr heq
  have hlaw : ∀ᵐ y ∂rayChordLaw P k γ H Φ, ∀ e, (q e y).ofChord y.2 ∧ (q e y).side = e := by
    rw [rayChordLaw, Measure.map_congr heq]
    exact selection_law k P γ hp q hq hm
  have hof : ∀ᵐ y ∂rayChordLaw P k γ H Φ, ∀ i : Fin 2,
      (![q .left, q .right] i y).ofChord y.2 := by
    filter_upwards [hlaw] with y hs i
    fin_cases i
    exacts [(hs .left).1, (hs .right).1]
  have hdom : ∀ᵐ y ∂rayChordLaw P k γ H Φ, Function.Injective
      fun i : Fin 2 => (![q .left, q .right] i y).dom := by
    filter_upwards [hlaw] with y hs
    have hne := sides_dom y.2 _ _ (hs .left).1 (hs .right).1 (hs .left).2 (hs .right).2
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hne hij).elim
      | exact (hne hij.symm).elim
  have hside : ∀ᵐ y ∂rayChordLaw P k γ H Φ, (![q .left, q .right] 0 y).side = .left := by
    filter_upwards [hlaw] with y hs
    exact (hs .left).2
  have hN := pocket_noise k P H γ hflow hp S.hc h29_8 (fullLens k) hl Φ hΦ 1
    ![q .left, q .right] (by intro i; fin_cases i; exacts [hq.1 .left, hq.1 .right]) hof hside hdom
  have hG : (fun x => (rayA γ x, chordT k γ x, pocketV k γ H q .right x)) =ᵐ[P]
      (fun y : Ray × Curve × (Fin 1 → HField) => (y.1, y.2.1, y.2.2 0)) ∘
        fun x => (rayA γ x, chordP k γ H Φ x,
          fun i : Fin 1 => pocketP k γ H Φ (![q .left, q .right] i.succ) x) := by
    filter_upwards [hC] with x hx
    change _ = (rayA γ x, chordP k γ H Φ x, pocketP k γ H Φ (q .right) x)
    rw [pocketP, hx.1, hx.2]
    rfl
  have h1 := given_const_comp hN
    (g := fun y : Ray × Curve × (Fin 1 → HField) => (y.1, y.2.1, y.2.2 0))
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))) hG
  have hU : (pocketP k γ H Φ (![q .left, q .right] 0)) =ᵐ[P] pocketV k γ H q .left := by
    filter_upwards [hC] with x hx
    change pocketP k γ H Φ (q .left) x = _
    rw [pocketP, hx.1, hx.2]
    rfl
  obtain ⟨m1, m2, m3, m4, m5⟩ := h1
  refine ⟨m1, m2.congr hU, m3, m4, fun A C hA hC' => ?_⟩
  have hs : {x | (rayA γ x, chordT k γ x, pocketV k γ H q .right x) ∈ A ∧
        pocketV k γ H q .left x ∈ C} =ᵐ[P]
      {x | (rayA γ x, chordT k γ x, pocketV k γ H q .right x) ∈ A ∧
        pocketP k γ H Φ (![q .left, q .right] 0) x ∈ C} := by
    filter_upwards [hU] with x hx
    change (_ ∧ pocketV k γ H q .left x ∈ C) = (_ ∧ pocketP k γ H Φ (![q .left, q .right] 0) x ∈ C)
    rw [hx]
  rw [measure_congr hs, m5 A C hA hC']

/-- The field off the right disk is read from the grounded ray, the chord and the
field of the right pocket. -/
theorem off_reading (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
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
    (q : Side → Ray × Curve → Pocket) (hq : Selection P k γ q) :
    ∃ Φ : Ray × Curve × HField → Patch, Measurable Φ ∧
      ∀ᵐ x ∂rightEvent k P z h w,
        offDisk (rightLens k z w L R x) z (wallSection k L h x) =
          Φ (rayA γ x, chordT k γ x, pocketV k γ H q .right x) := by
  obtain ⟨Φ, hΦ, hT⟩ := off_transport k P z h L R H γ S h29_7
    (fun {Ω} _ k α β P θ γ a b c d e h hc => ((h29_8 (Ω := Ω) k α β P θ γ a b c d e).1 h hc).2)
    w q hq
  have hG := off_window k P z h L R H γ S h28_3 h29_7 h29_8 hs hfull w q hq
  refine ⟨Φ, hΦ, ?_⟩
  filter_upwards [hG, hT] with x h1 h2
  rw [← h2]
  unfold offDisk
  dsimp only
  rw [h1]

/-- The disk field is independent of the walls and the field off the disk. -/
theorem noise_given (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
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
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hdisk : ∀ (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray), Sample k P z h L R H γ →
      (∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) →
      ∃ q : Side → Ray × Curve → Pocket, Selection P k γ q ∧
        ∀ᵐ x ∂rightEvent k P z h w,
          (rightLens k z w L R x).unsigned k z (wallSection k L h x) =
            shift (pocketV k γ H q .left x) (π*chi k/2))
:
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    Given J (fun x => (d x, offDisk (l x) z (wallSection k L h x))) F
      (fun _ => (plainHeights (dual k)).law) := by
  intro c d J l F
  have h298 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      ∀ h, conicPair (Seed.flow k α β) P θ h γ →
        Conditional P (fun x => (γ x 0).ground)
          (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField (Seed.flow k α β) (h x)))
          (LensGraphs (Seed.flow k α β) (θ 0) (θ 1)) :=
    fun {Ω} _ k α β P θ γ a b c d e h hc => ((h29_8 (Ω := Ω) k α β P θ γ a b c d e).1 h hc).2
  obtain ⟨H, γ, hc, hae⟩ := Center k P z h L R h28_3 hk hu hp hl hr
  have S : Sample k P z h L R H γ := ⟨hk, hu, hp, hl, hr, hc, hae, hg⟩
  have hfull := full_slit k P z h L R H γ S h29_7
  obtain ⟨q, hq, hF⟩ := hdisk H γ S hfull
  obtain ⟨Φ, hΦ, hoff⟩ := off_reading k P z h L R H γ S h28_3 h29_7 h29_8 hs hfull w q hq
  have hN := full_pocket_noise k P z h L R H γ S h29_7 h298 q hq
  obtain ⟨δ, hδ, hd⟩ := walls_of_chord k P z h L R H γ S h29_7
  obtain ⟨hΨ, hlaw⟩ := pocket_plain_shift k hk
  obtain ⟨_, fo, hfo, hfoe⟩ := hs.1 .right
  have hW : MeasurableSet {V : Window | w ∈ points V} := measurableSet_mem_window w
  set E : Set (Ray × Curve × HField) := {y | w ∈ points (fo (δ (y.1, y.2.1)))} with hEdef
  have hE : MeasurableSet E :=
    (hfo.comp (hδ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))) hW
  have hev : {x | w ∈ points ((c x).openSide z .right)} =ᵐ[P]
      (fun x => (rayA γ x, chordT k γ x, pocketV k γ H q .right x)) ⁻¹' E := by
    filter_upwards [hfoe, hd] with x h1 h2
    change (w ∈ points ((c x).openSide z .right)) =
      (w ∈ points (fo (δ (rayA γ x, chordT k γ x))))
    rw [← h2, h1]
  have hJ : J ≪ P := Measure.restrict_le_self.absolutelyContinuous
  rw [← hlaw]
  refine given_glue hN hE hev (Φ := fun y => (δ (y.1, y.2.1), Φ y))
    ((hδ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk hΦ)
    hΨ ?_ hF
  filter_upwards [hJ.ae_le hd, hoff] with x h1 h2
  exact Prod.ext h1 h2

/-- `noise_given` with the left side of the contour adjoined to the condition. -/
theorem wideNoise (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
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
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hdisk : ∀ (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray), Sample k P z h L R H γ →
      (∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) →
      ∃ q : Side → Ray × Curve → Pocket, Selection P k γ q ∧
        ∀ᵐ x ∂rightEvent k P z h w,
          (rightLens k z w L R x).unsigned k z (wallSection k L h x) =
            shift (pocketV k γ H q .left x) (π*chi k/2))
:
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    Given J (fun x => (d x,(c x).side z .left,offDisk (l x) z (wallSection k L h x))) F
      (fun _ => (plainHeights (dual k)).law) := by
  intro c d J l F
  have h1 := noise_given k P z h L R h28_3 h29_7 h29_8 hk hu hp hl hr hg hs w hdisk
  obtain ⟨f, hf, hae⟩ := side_read k P z h L R h32_2 hk hu hp hl hr hg hs w
  refine given_const_comp h1 (g := fun q => (q.1, f q, q.2))
    (measurable_fst.prodMk (hf.prodMk measurable_snd)) ?_
  filter_upwards [hae] with x hx
  change (d x, (c x).side z .left, _) = (d x, f _, _)
  exact congrArg (fun a => (d x, a, offDisk (l x) z (wallSection k L h x))) hx

/-- Node 34.3. -/
theorem n34_3 (k : ℝ) (P : Measure Ω)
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
    (hdisk : ∀ (w : ℂ),
      (∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z) →
      wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z →
      ∀ (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray), Sample k P z h L R H γ →
      (∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) →
      ∃ q : Side → Ray × Curve → Pocket, Selection P k γ q ∧
        ∀ᵐ x ∂rightEvent k P z h w,
          (rightLens k z w L R x).unsigned k z (wallSection k L h x) =
            shift (pocketV k γ H q .left x) (π*chi k/2)) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    (∀ᵐ x ∂P, (c x).atMark z ∧ (c x).singleDisk k (d x) z) ∧
    cellLaw P k z d (wallSection k L h) c := by
  have hf : flowing k := ⟨hk,lt_of_le_of_lt hu (by norm_num)⟩
  have hs := (h32_3 k P z h L R hf hp hl hr).2.2.2.2
  have room : ∀ (w : ℂ) (L' R' : Ω → Ray),
      ordinarySample P (.plane (period k)) k w (π/2) h L' →
      ordinarySample P (.plane (period k)) k w (-π/2) h R' →
      ∀ᵐ x ∂P, WideRoom k w (wallData L' R' x) (ordinaryContour k (h x)) :=
    fun w L' R' hl' hr' => wideRoom k P w h L' R' h28_3 h29_5 h29_7 h29_8 h31_6 h32_2 h32_3
      hk hu hp hl' hr'
  have hroom := room z L R hl hr
  have hrem := wideRemaining h28_3 k P z h L R hk hu hp hl hr room
  have hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z := by
    filter_upwards [hroom,hrem] with x hx hn
    exact wideBlock k z (wallData L R x) _ hx hn
  refine ⟨?_,?_⟩
  · filter_upwards [hroom,hg] with x hx hd
    exact ⟨hx.2.1,hd⟩
  · intro w
    have hb := wideCode k P z h L R hk hu hp hl hr hg w
    exact ⟨hb.1,wideOrder k P z h L R hk hu hp hl hr hg hs w hb,
      wideNoise k P z h L R h28_3 h29_7 h29_8 h32_2 hk hu hp hl hr hg hs w (hdisk w hg hs)⟩

end IGBlueprint.Lib.N34_3

end
