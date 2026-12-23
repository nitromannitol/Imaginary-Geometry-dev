import IGBlueprint.Lib.N34_3_OffShift
import IGBlueprint.Lib.N34_3_PocketBack
import IGBlueprint.Lib.N34_4FullMeasurable
import IGBlueprint.Lib.N34_4FullField
import IGBlueprint.Lib.N34_4FullLaw
import IGBlueprint.Lib.N34_4OfChordMeas
import IGBlueprint.Lib.N34_4Clear44
import IGBlueprint.Lib.N29_1TestSupportMeas
import IGBlueprint.Lib.N29_8LensTurn
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N34_3_WallsChord

/-!
# Node 34.3: recovery of the second ray's field on the image of the right pocket

The field of the second ray restricted to the image of the pocket is a measurable function of
the first ray, the chord and the pocket field. This finishes `off_transport`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

open private liftMap_diff from IGBlueprint.Lib.N29_8NameUnique
open private measurable_sphUnpack from IGBlueprint.Lib.N34_3_WallsChord

set_option linter.unusedSectionVars false

noncomputable section

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N34_4

variable {Ω : Type} [MeasurableSpace Ω]

/-- A measurable function on a standard Borel space which is determined by a measurable map
into a countably separated space factors measurably through it. -/
private lemma exists_factor {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] (T : X → Y) (hT : Measurable T) (G : X → Z)
    (hG : Measurable G) (hd : ∀ x x', T x = T x' → G x = G x') :
    ∃ Ψ : Y → Z, Measurable Ψ ∧ ∀ x, G x = Ψ (T x) := by
  have hfm : Measurable (rangeFactorization T) := hT.subtype_mk
  have hfs : Function.Surjective (rangeFactorization T) := rangeFactorization_surjective
  choose s hs using hfs
  haveI : MeasurableSpace.CountablySeparated (range T) :=
    MeasurableSpace.Subtype.countablySeparated
  have hgf : (fun y => G (s y)) ∘ rangeFactorization T = G := by
    funext x
    exact hd _ _ (congrArg Subtype.val (hs (rangeFactorization T x)))
  have hg : Measurable fun y : range T => G (s y) := by
    rw [← hfm.measurable_comp_iff_of_surjective rangeFactorization_surjective, hgf]
    exact hG
  have hg' : Measurable[(inferInstance : MeasurableSpace Y).comap
      (Subtype.val : range T → Y)] fun y : range T => G (s y) := hg
  obtain ⟨Ψ, hΨ, e⟩ := hg'.exists_eq_measurable_comp
  refine ⟨Ψ, hΨ, fun x => ?_⟩
  rw [← congrFun hgf x]
  exact congrFun e (rangeFactorization T x)

/-- The open image of the half plane under a measurable family of univalent maps is a
measurable window. -/
private lemma measurable_win_image {Y : Type} [MeasurableSpace Y] (φ : Y → ℂ → ℂ)
    (hd : ∀ y, DifferentiableOn ℂ (φ y) IGBlueprint.H) (hi : ∀ y, InjOn (φ y) IGBlueprint.H)
    (hm : ∀ z ∈ IGBlueprint.H, Measurable fun y => φ y z) :
    Measurable fun y => win (φ y '' IGBlueprint.H) := by
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have ho : ∀ y, points (win (φ y '' IGBlueprint.H)) = φ y '' IGBlueprint.H := fun y =>
    (isOpen_image_of_injOn44 (hd y) (hi y) hH Subset.rfl).interior_eq
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  set K : ℕ × ℕ → Set ℂ := fun n =>
    closedBall (TopologicalSpace.denseSeq ℂ n.1) (1/((n.2 : ℝ)+1)) with hK
  have key : ∀ S : Set ℂ, U ⊆ S ↔ ∀ n, K n ⊆ U → K n ⊆ S := by
    intro S
    refine ⟨fun h n hn => hn.trans h, fun h w hw => ?_⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU w hw
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    have hr : (0:ℝ) < 1/((j : ℝ)+1) := by positivity
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt w hr
    have hwK : w ∈ K (i, j) := mem_closedBall.2 hi.le
    refine h (i, j) (fun v hv => hεU ?_) hwK
    have h1 : dist v (TopologicalSpace.denseSeq ℂ i) ≤ 1/((j : ℝ)+1) := mem_closedBall.1 hv
    rw [mem_ball]
    calc dist v w ≤ dist v (TopologicalSpace.denseSeq ℂ i) +
          dist w (TopologicalSpace.denseSeq ℂ i) := dist_triangle_right _ _ _
      _ < ε := by linarith
  have e : (fun y => win (φ y '' IGBlueprint.H)) ⁻¹' {V | (U \ points V).Nonempty} =
      (⋂ n, {y | K n ⊆ U → K n ⊆ φ y '' IGBlueprint.H})ᶜ := by
    ext y
    simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, mem_iInter, ho, diff_nonempty, key]
  rw [e]
  refine (MeasurableSet.iInter fun n => ?_).compl
  by_cases hn : K n ⊆ U
  · have h1 := N29_1.measurableSet_image_subset_chartImage (Ω := Y) (K := K n)
      (isCompact_closedBall _ _) (V := hWin) (f := fun _ => id) (g := φ)
      (fun _ => continuousOn_id) (fun _ _ => measurable_const) hd hi hm
    simp only [image_id] at h1
    simp only [hn, true_implies]
    exact h1
  · simp only [hn, false_implies, setOf_true, MeasurableSet.univ]

private def phase (k : ℝ) (l : Lens) : ℂ → ℝ := fun z =>
  3*π/2*(fp k).σ - ((fp k).A+(fp k).σ)*(l.liftMap z).im - (fp k).b*(l.liftMap z).re -
    (fp k).σ*l.argument z

private def total (l : Lens) (p : Pocket) : ℂ → ℂ := l.project ∘ localCoord p.chart

private def window (l : Lens) (p : Pocket) : Window := win (l.project '' points p.dom)

private def patchOf (l : Lens) (p : Pocket) (s : PlaneField) : Patch :=
  ⟨window l p, restrictField (window l p) s⟩

private def back (k : ℝ) (l : Lens) (p : Pocket) (v : HField) : Patch :=
  ⟨window l p, pullAdd (window l p) (Function.invFunOn (total l p) (points hWin))
    (fun w => -(phase k l (localCoord p.chart (Function.invFunOn (total l p) (points hWin) w)) +
      -(chi k)*p.arg (Function.invFunOn (total l p) (points hWin) w))) v⟩

/-- The pocket pullback of the lens field determines the field on the image of the pocket. -/
private lemma patchOf_eq_back (k : ℝ) {l : Lens} {p : Pocket} {c : Curve} (hv : l.valid)
    (hi : InjOn l.project IGBlueprint.H) (hof : p.ofChord c) (s : PlaneField) :
    patchOf l p s = back k l p (p.inPocket k (l.field (fp k) (3*π/2) s)) := by
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨pd, pm, pi, pimg, pa⟩ := N4_5J.pocket_facts hof
  obtain ⟨ld, -, -, -⟩ := liftMap_diff hv
  have hed : DifferentiableOn ℂ l.project IGBlueprint.H := ld.cexp
  have himg : total l p '' IGBlueprint.H = l.project '' points p.dom := by
    rw [total, image_comp]
    exact congrArg _ pimg
  have hopen : IsOpen (total l p '' IGBlueprint.H) :=
    isOpen_image_of_injOn44 (hed.comp pd pm) (hi.comp pi pm) hH Subset.rfl
  have hU : points (window l p) = (l.project ∘ localCoord p.chart) '' points hWin := by
    change interior (l.project '' points p.dom) = total l p '' IGBlueprint.H
    rw [← himg, hopen.interior_eq]
  have hae : ContinuousOn (phase k l) IGBlueprint.H := by
    have hL := ld.continuousOn
    unfold phase
    exact ((continuousOn_const.sub (continuousOn_const.mul
      (Complex.continuous_im.comp_continuousOn hL))).sub (continuousOn_const.mul
      (Complex.continuous_re.comp_continuousOn hL))).sub
      (continuousOn_const.mul (N29_8.continuousOn_argument hv))
  have hpa : ContinuousOn (fun z => -(chi k)*p.arg z) IGBlueprint.H := continuousOn_const.mul pa
  have key := restrictField_eq_of_two_pullbacks (U := window l p) (e := l.project)
    (l := localCoord p.chart) (ae := phase k l) (al := fun z => -(chi k)*p.arg z)
    hed hi hae pd pi hpa pm hU s
  exact congrArg (Patch.mk (window l p)) key

/-- The field of the second ray on the image of the right pocket is a measurable function of
the first ray, the chord and the right pocket field. -/
theorem hrec (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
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
    ∃ Ψ : Ray × Curve × HField → Patch, Measurable Ψ ∧
      ∀ᵐ x ∂P,
        (⟨win ((fullLens k (rayA γ x)).project ''
              points (q .right (rayA γ x, chordT k γ x)).dom),
          restrictField (win ((fullLens k (rayA γ x)).project ''
              points (q .right (rayA γ x, chordT k γ x)).dom)) (fieldS k γ H x)⟩ : Patch) =
          Ψ (rayA γ x, chordT k γ x, pocketV k γ H q .right x) := by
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
  have htm : AEMeasurable (triple k γ H) P := triple_aemeasurable k P H γ hflow S.hc h29_8
  obtain ⟨hlens, Φ, hΦm, hΦe⟩ := full_measurable k P z h L R H γ S h29_7 h29_8
  obtain ⟨Gc, Ψc, hGm, -, hGe⟩ :=
    full_field_law k P z h L R H γ S h29_7 (full_lens_law k P z h L R H γ S h29_7)
  have hinj : ∀ᵐ a ∂P.map (rayA γ), ∀ l : Lens, l.based (fp k) (π/2) a →
      InjOn l.project IGBlueprint.H := by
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
  have hchordm : MeasurableSet {t | (q .right (t.1, (Φ t).1)).ofChord (Φ t).1} :=
    OfChordMeas.measurableSet_ofChord (p := fun t => q .right (t.1, (Φ t).1))
      (c := fun t => (Φ t).1) ((hq.1 .right).comp (measurable_fst.prodMk hΦm.fst)) hΦm.fst
  have hread : ∀ᵐ x ∂P, Φ (triple k γ H x) = lensRead k (fullLens k) (triple k γ H x) :=
    ae_of_ae_map htm hΦe
  have hchord : ∀ᵐ t ∂P.map (triple k γ H), (q .right (t.1, (Φ t).1)).ofChord (Φ t).1 := by
    refine (ae_map_iff htm hchordm).2 ?_
    filter_upwards [hread, hq.2] with x hx hs
    rw [hx]
    exact (hs .right).1
  haveI : StandardBorelSpace goodRays := goodRays_standard
  set ι : goodRays × goodRays × PlaneField → Ray × Ray × PlaneField :=
    Prod.map Subtype.val (Prod.map Subtype.val id) with hιd
  have hι : MeasurableEmbedding ι :=
    (MeasurableEmbedding.subtype_coe goodRays_measurable).prodMap
      ((MeasurableEmbedding.subtype_coe goodRays_measurable).prodMap MeasurableEmbedding.id)
  have hrange : ∀ᵐ t ∂P.map (triple k γ H), t ∈ range ι := by
    refine (ae_map_iff htm hι.measurableSet_range).2 ?_
    filter_upwards [conic_continuous (fp k) P _ H γ hgood hqq S.hc] with x hx
    exact ⟨(⟨rayA γ x, hx.1⟩, ⟨rayB γ x, hx.2⟩, fieldS k γ H x), rfl⟩
  have hfst : (P.map (triple k γ H)).map Prod.fst = P.map (rayA γ) :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable htm
  have hray : ∀ᵐ t ∂P.map (triple k γ H),
      (fullLens k t.1).based (fp k) (π/2) t.1 ∧ InjOn (fullLens k t.1).project IGBlueprint.H ∧
        EqOn (Gc t.1) (fullLens k t.1).chart (closure half) := by
    have h0 : ∀ᵐ a ∂P.map (rayA γ), (fullLens k a).based (fp k) (π/2) a ∧
        InjOn (fullLens k a).project IGBlueprint.H ∧
          EqOn (Gc a) (fullLens k a).chart (closure half) := by
      filter_upwards [hlens, hinj, hGe] with a h1 h2 h3
      exact ⟨h1.1, h2 _ h1.1, h3.1⟩
    rw [← hfst] at h0
    exact ae_of_ae_map measurable_fst.aemeasurable h0
  have hall : ∀ᵐ t ∂P.map (triple k γ H), t ∈ range ι ∧ Φ t = lensRead k (fullLens k) t ∧
      (q .right (t.1, (Φ t).1)).ofChord (Φ t).1 ∧ (fullLens k t.1).based (fp k) (π/2) t.1 ∧
      InjOn (fullLens k t.1).project IGBlueprint.H ∧
      EqOn (Gc t.1) (fullLens k t.1).chart (closure half) := by
    filter_upwards [hrange, hΦe, hchord, hray] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨Z, hsub, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  set M : Set (goodRays × goodRays × PlaneField) := ι ⁻¹' Zᶜ with hMd
  have hMm : MeasurableSet M := hZm.compl.preimage hι.measurable
  haveI : StandardBorelSpace M := hMm.standardBorel
  have hg : ∀ m : M, Φ (ι m.1) = lensRead k (fullLens k) (ι m.1) ∧
      (q .right ((ι m.1).1, (Φ (ι m.1)).1)).ofChord (Φ (ι m.1)).1 ∧
      (fullLens k (ι m.1).1).based (fp k) (π/2) (ι m.1).1 ∧
      InjOn (fullLens k (ι m.1).1).project IGBlueprint.H ∧
      EqOn (Gc (ι m.1).1) (fullLens k (ι m.1).1).chart (closure half) := fun m => by
    by_contra hc
    exact m.2 (hsub fun hh => hc hh.2)
  have htmeas : Measurable fun m : M => ι m.1 := hι.measurable.comp measurable_subtype_coe
  set a : M → Ray := fun m => (ι m.1).1 with had
  set s : M → PlaneField := fun m => (ι m.1).2.2 with hsd
  set c : M → Curve := fun m => (Φ (ι m.1)).1 with hcd
  set g : M → HField := fun m => (Φ (ι m.1)).2 with hgd
  set p : M → Pocket := fun m => q .right (a m, c m) with hpd
  have ha : Measurable a := htmeas.fst
  have hs : Measurable s := htmeas.snd.snd
  have hc : Measurable c := (hΦm.comp htmeas).fst
  have hgm : Measurable g := (hΦm.comp htmeas).snd
  have hpm : Measurable p := (hq.1 .right).comp (ha.prodMk hc)
  have hof : ∀ m, (p m).ofChord (c m) := fun m => (hg m).2.1
  have hv : ∀ m, (fullLens k (a m)).valid := fun m => (hg m).2.2.1.1.1
  have hei : ∀ m, InjOn (fullLens k (a m)).project IGBlueprint.H := fun m => (hg m).2.2.2.1
  obtain ⟨Zr, hZr, hZe⟩ := exists_pocket_reader k c p hpm univ MeasurableSet.univ
    (fun m _ => hof m)
  set v : M → HField := fun m => (p m).inPocket k (g m) with hvd
  have hvm : Measurable v := by
    have e : v = fun m => Zr (g m, m) := funext fun m => hZe m (mem_univ _) (g m)
    rw [e]
    exact hZr.comp (hgm.prodMk measurable_id)
  have hchart : Measurable fun m => (p m).chart := by
    have htup : Measurable fun m => ((p m).side, (p m).first, (p m).last, (p m).dom, (p m).chart,
        (p m).arg, decide (ContinuousOn (p m).chart (closure half) ∧
          ContinuousOn (p m).arg IGBlueprint.H)) :=
      (comap_measurable (fun p : Pocket => (p.side,p.first,p.last,p.dom,p.chart,p.arg,
        decide (ContinuousOn p.chart (closure half) ∧
          ContinuousOn p.arg IGBlueprint.H)))).comp hpm
    exact htup.snd.snd.snd.snd.fst
  have hlcm : ∀ w, Measurable fun m => localCoord (p m).chart w := fun w =>
    N1_1.measurable_value.comp ((measurable_pi_apply (pt w)).comp hchart)
  set E : IGBlueprint.H → M → ℂ := fun w m => Complex.exp (unpack (Gc (a m) (pt w))) with hEd
  have hE : ∀ (m : M) (w : IGBlueprint.H), E w m = (fullLens k (a m)).project w := fun m w => by
    have hw : pt (w : ℂ) ∈ closure half := subset_closure ⟨w, w.2, rfl⟩
    have e := (hg m).2.2.2.2 hw
    exact congrArg (fun x => Complex.exp (unpack x)) e
  have hEm : Measurable (Function.uncurry E) := by
    refine (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun m => ?_)
      (fun w => ?_)).measurable
    · have e : (fun w : IGBlueprint.H => E w m) = fun w : IGBlueprint.H =>
          (fullLens k (a m)).project w := funext fun w => hE m w
      rw [e]
      obtain ⟨ld, -, -, -⟩ := liftMap_diff (hv m)
      exact (show DifferentiableOn ℂ (fullLens k (a m)).project IGBlueprint.H from
        ld.cexp).continuousOn.restrict
    · exact (Complex.measurable_exp.comp (measurable_sphUnpack.comp
        ((hGm (pt w)).comp ha))).stronglyMeasurable
  have hφd : ∀ m, DifferentiableOn ℂ (total (fullLens k (a m)) (p m)) IGBlueprint.H := fun m => by
    obtain ⟨pd, pm, -⟩ := N4_5J.pocket_facts (hof m)
    obtain ⟨ld, -, -, -⟩ := liftMap_diff (hv m)
    exact (show DifferentiableOn ℂ (fullLens k (a m)).project IGBlueprint.H from
      ld.cexp).comp pd pm
  have hφi : ∀ m, InjOn (total (fullLens k (a m)) (p m)) IGBlueprint.H := fun m => by
    obtain ⟨-, pm, pi, -⟩ := N4_5J.pocket_facts (hof m)
    exact (hei m).comp pi pm
  have hφm : ∀ w ∈ IGBlueprint.H, Measurable fun m => total (fullLens k (a m)) (p m) w := by
    intro w hw
    have hm : ∀ m, localCoord (p m).chart w ∈ IGBlueprint.H := fun m =>
      (N4_5J.pocket_facts (hof m)).2.1 hw
    have e : (fun m => total (fullLens k (a m)) (p m) w) =
        fun m => Function.uncurry E (⟨localCoord (p m).chart w, hm m⟩, m) :=
      funext fun m => (hE m ⟨_, hm m⟩).symm
    rw [e]
    exact hEm.comp (((hlcm w).subtype_mk).prodMk measurable_id)
  have hWm : Measurable fun m => window (fullLens k (a m)) (p m) := by
    have e : (fun m => window (fullLens k (a m)) (p m)) =
        fun m => win (total (fullLens k (a m)) (p m) '' IGBlueprint.H) := funext fun m => by
      unfold window total
      rw [image_comp]
      exact congrArg (fun A => win ((fullLens k (a m)).project '' A))
        (N4_5J.pocket_facts (hof m)).2.2.2.1.symm
    rw [e]
    exact measurable_win_image _ hφd hφi hφm
  set F : M → Patch := fun m => patchOf (fullLens k (a m)) (p m) (s m) with hFd
  have hFm : Measurable F := by
    refine N2_3.measurable_patch_iff.2 ⟨hWm, fun ψ => ?_⟩
    have e : (fun m => (F m).read ψ) = fun m =>
        if tsupport ψ ⊆ points (window (fullLens k (a m)) (p m)) then s m (asTest ⊤ ψ) else 0 := by
      funext m
      change (if tsupport ψ ⊆ points (window (fullLens k (a m)) (p m)) then
        restrictField (window (fullLens k (a m)) (p m)) (s m)
          (asTest (window (fullLens k (a m)) (p m)) ψ) else 0) = _
      split_ifs with hψ
      · rw [N2_3R.restrictField_apply le_top]
        exact congrArg (fun f => s m (asTest ⊤ f)) (funext fun w => N2_3.asTest_val ψ hψ w)
      · rfl
    rw [e]
    exact Measurable.ite ((N2_3.measurableSet_subset_window
      ψ.hasCompactSupport.isCompact).preimage hWm)
      ((N2_3R.measurable_fld_iff.1 hs) _) measurable_const
  set T : M → goodRays × Curve × HField := fun m => (m.1.1, c m, v m) with hTd
  have hTm : Measurable T :=
    (measurable_fst.comp measurable_subtype_coe).prodMk (hc.prodMk hvm)
  have hback : ∀ m, F m = back k (fullLens k (a m)) (p m) (v m) := fun m => by
    have eg : g m = (fullLens k (a m)).field (fp k) (3*π/2) (s m) :=
      congrArg Prod.snd (hg m).1
    change patchOf (fullLens k (a m)) (p m) (s m) =
      back k (fullLens k (a m)) (p m) ((p m).inPocket k (g m))
    rw [eg]
    exact patchOf_eq_back k (hv m) (hei m) (hof m) (s m)
  have hdet : ∀ m m', T m = T m' → N2_3.pcode (F m) = N2_3.pcode (F m') := by
    intro m m' he
    have h1 : a m = a m' := congrArg (fun y => (y.1 : Ray)) he
    have h2 : c m = c m' := congrArg (fun y => y.2.1) he
    have h3 : v m = v m' := congrArg (fun y => y.2.2) he
    have h4 : p m = p m' := by simp only [hpd, h1, h2]
    rw [hback m, hback m', h1, h3, h4]
  haveI : Nonempty N2_3.PCode := ⟨N2_3.pcode ⟨⊤, 0⟩⟩
  obtain ⟨Ψ0, hΨ0, e0⟩ := exists_factor T hTm (fun m => N2_3.pcode (F m))
    (N2_3.measurable_pcode.comp hFm) hdet
  have hι2 : MeasurableEmbedding
      (Prod.map Subtype.val id : goodRays × Curve × HField → Ray × Curve × HField) :=
    (MeasurableEmbedding.subtype_coe goodRays_measurable).prodMap MeasurableEmbedding.id
  obtain ⟨Ψ1, hΨ1, e1⟩ := hι2.exists_measurable_extend hΨ0 (fun _ => inferInstance)
  refine ⟨fun y => N2_3.pdec (Ψ1 y), N2_3.measurable_pdec.comp hΨ1, ?_⟩
  filter_upwards [ae_of_ae_map htm (measure_eq_zero_iff_ae_notMem.1 hZ0),
    ae_of_ae_map htm hrange, hread] with x hx hrx hΦx
  obtain ⟨b, hb⟩ := hrx
  have hbM : b ∈ M := by
    change ι b ∈ Zᶜ
    rw [hb]
    exact hx
  set m : M := ⟨b, hbM⟩ with hmd
  have htx : ι m.1 = triple k γ H x := hb
  have ea : a m = rayA γ x := congrArg Prod.fst htx
  have es : s m = fieldS k γ H x := congrArg (fun y => y.2.2) htx
  have ec : c m = chordT k γ x :=
    congrArg Prod.fst ((congrArg Φ htx).trans hΦx)
  have eg : g m = fieldG k γ H x :=
    congrArg Prod.snd ((congrArg Φ htx).trans hΦx)
  have ep : p m = q .right (rayA γ x, chordT k γ x) := by simp only [hpd, ea, ec]
  have ev : v m = pocketV k γ H q .right x := by
    change (p m).inPocket k (g m) = _
    rw [ep, eg]
    rfl
  have h5 : N2_3.pcode (F m) = Ψ1 (rayA γ x, chordT k γ x, pocketV k γ H q .right x) := by
    rw [e0 m, ← e1, ← ea, ← ec, ← ev]
    rfl
  have h6 := congrArg N2_3.pdec h5
  rw [N2_3.pdec_pcode] at h6
  refine Eq.trans ?_ h6
  change _ = patchOf (fullLens k (a m)) (p m) (s m)
  rw [ea, ep, es]
  rfl

/-- The field outside the walls on the image of the right pocket is a measurable function of
the first ray, the chord and the right pocket field. -/
theorem off_transport (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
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
    (w : ℂ) (q : Side → Ray × Curve → Pocket) (hq : Selection P k γ q) :
    ∃ Φ : Ray × Curve × HField → Patch, Measurable Φ ∧
      ∀ᵐ x ∂rightEvent k P z h w,
        (⟨win ((fun w => w + z) '' ((fullLens k (rayA γ x)).project ''
              points (q .right (rayA γ x, chordT k γ x)).dom)),
          restrictField (win ((fun w => w + z) '' ((fullLens k (rayA γ x)).project ''
              points (q .right (rayA γ x, chordT k γ x)).dom)))
            (wallSection k L h x)⟩ : Patch) =
          Φ (rayA γ x, chordT k γ x, pocketV k γ H q .right x) := by
  obtain ⟨Ψ, hΨ, hΨe⟩ := hrec k P z h L R H γ S h29_7 h29_8 q hq
  exact off_transport_of_recovery k P z h L R H γ S w q ⟨Ψ, hΨ, ae_restrict_of_ae hΨe⟩

end IGBlueprint.Lib.N34_3

end
