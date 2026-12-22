import IGBlueprint.S31WindingData
import IGBlueprint.S32ContourData
import IGBlueprint.ContourCells
import IGBlueprint.Lib.N34_3_Separated
import IGBlueprint.Lib.N34_3_Future
import IGBlueprint.Lib.N34_3_Pockets
import IGBlueprint.Lib.N34_3_GapPockets
import IGBlueprint.Lib.N34_3_PlaneShift
import IGBlueprint.Lib.N29_11CommonSeed
import IGBlueprint.Lib.N29_2FamilyFromIndex
import IGBlueprint.Lib.N28_3RestartAlignment

/-! Node 34.3, the wide room: which gap of the wall lines is which side of the contour.
A dense point of one gap has a whole tree of its own, and the port of its branch at the
base point shows on which side of the base point the contour visits it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_1

variable {Ω : Type} [MeasurableSpace Ω]

/-- A dense list of distinct points which starts at `z`. -/
theorem exists_seedList (z : ℂ) : ∃ s : SeedList, s 0 = z ∧ distinctDense s := by
  obtain ⟨e0⟩ : Nonempty (ℕ ≃ ℚ × ℚ) := ⟨(Denumerable.eqv (ℚ × ℚ)).symm⟩
  set e : ℕ ≃ ℚ × ℚ := e0.trans (Equiv.swap (e0 0) 0) with he
  have he0 : e 0 = 0 := by simp [he]
  set f : ℚ × ℚ → ℂ := fun q => z + (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I) with hf
  refine ⟨f ∘ e, ?_, ?_, ?_⟩
  · simp [hf, he0]
  · have h1 : DenseRange (Prod.map (fun a : ℚ => (a : ℝ)) (fun a : ℚ => (a : ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    set g : ℝ × ℝ → ℂ := fun p => z + ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) with hg
    have hgc : Continuous g := by
      rw [hg]
      fun_prop
    have hgs : Function.Surjective g := fun w =>
      ⟨((w - z).re, (w - z).im), by
        refine Complex.ext ?_ ?_ <;> simp [hg]⟩
    have h2 : DenseRange f := hgs.denseRange.comp h1 hgc
    have hfc : Continuous f := by
      have h3 : f = g ∘ Prod.map (fun a : ℚ => (a : ℝ)) (fun a : ℚ => (a : ℝ)) := rfl
      rw [h3]
      exact hgc.comp (Rat.continuous_coe_real.prodMap Rat.continuous_coe_real)
    exact h2.comp e.surjective.denseRange hfc
  · have hfi : Function.Injective f := by
      intro a b h
      have h' := add_left_cancel h
      have h1 := congrArg Complex.re h'
      have h2 := congrArg Complex.im h'
      simp at h1 h2
      exact Prod.ext h1 h2
    exact hfi.comp e.injective

/-- A ray sample at any point and any angle, on a given whole plane field. -/
theorem exists_sample_at {p : Seed} (hp : p.good) {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → PlaneField} (hh : HasLawOn P h (Background.plane p.r).law)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F) (w : ℂ) (θ : ℝ) :
    ∃ Y : Ω → Ray, RaySample (.plane p.r) p P w θ h Y := by
  have hrpos : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨g, hg⟩ : ∃ g : Ω → PlaneField, g = fun x => moveField ⊤ w 0 (h x) := ⟨_, rfl⟩
  have hmv : Measurable (fun H : PlaneField => moveField ⊤ w 0 H) :=
    N25_1.measurable_moveField (U := ⊤) (V := ⊤) w 0 fun _ _ => trivial
  have hgm : AEMeasurable g P := by
    rw [hg]
    exact hmv.comp_aemeasurable hh.1
  obtain ⟨ν, hν⟩ : ∃ ν : Measure PlaneField, ν = P.map g := ⟨_, rfl⟩
  have hgν : HasLawOn P g ν := ⟨hgm, hν.symm⟩
  have hlaw : P.map h = (wpField p.r).map ModField.rep :=
    hh.2.trans (N28_3.plane_background_law hp)
  have hmod : ∀ θ : ℝ, ν.map (fun H => reduceField p.r (shift H (θ * p.σ))) =
      (entrance p).map Prod.snd := by
    intro θ
    have hm : Measurable fun H : PlaneField => reduceField p.r (shift H (θ * p.σ)) :=
      (N21_2.measurable_reduce p.r).comp (N25_2.measurable_add_fld _)
    have hm2 : Measurable fun H : PlaneField =>
        reduceField p.r (shift (moveField ⊤ w 0 H) (θ * p.σ)) := hm.comp hmv
    rw [hν, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hgm,
      show (fun H => reduceField p.r (shift H (θ * p.σ))) ∘ g =
        (fun H => reduceField p.r (shift (moveField ⊤ w 0 H) (θ * p.σ))) ∘ h by
        rw [hg]
        rfl,
      ← AEMeasurable.map_map_of_aemeasurable hm2.aemeasurable hh.1, hlaw,
      Measure.map_map hm2 (N21_2.measurable_rep hrpos), N24_5.map_snd_entrance hp]
    exact map_reduce_shift_move hp w (θ * p.σ)
  have hentrance : ∀ᵐ y ∂entrance p,
      y.1.generated ∧ Continuous y.1.X ∧ ∃ i : ℤ, (y.1.addIndex i).aligned p y.2.rep := by
    have h1 : ∀ᵐ a ∂((entrance p).map Prod.fst), a.generated ∧ Continuous a.X := by
      rw [N24_5.map_fst_entrance hp]
      exact (N24_5.planeLaw_rayLaw hp).2.1.mono fun a ha => ⟨ha.1, ha.2.1⟩
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, N28_3.ae_entrance_aligned hp]
      with y hy hal
    exact ⟨hy.1, hy.2, hal⟩
  obtain ⟨S, -, hSs⟩ := N29_2.exists_plane_samples_of_entrance_index hp hF ν hmod hentrance
  have hs := N29_11.raySample_comp (g := id) (S := S θ) hgν (hSs θ)
  obtain ⟨-, hγ, hrest⟩ := hs
  have hU : (Background.plane p.r).U = ⊤ := rfl
  refine ⟨fun x => S θ (g x), ?_, hγ, ?_⟩
  · change w ∈ (univ : Set ℂ)
    exact mem_univ w
  have hm : ∀ x, moveField ⊤ 0 (θ * p.σ) (g x) = moveField ⊤ w (θ * p.σ) (h x) := by
    intro x
    rw [hg]
    change moveField ⊤ 0 (θ * p.σ) (moveField ⊤ w 0 (h x)) = _
    rw [moveField_zero_eq_shift]
    have h1 := PlaneTurn.moveField_add w 0 (θ * p.σ) (h x)
    rw [zero_add] at h1
    exact h1.symm
  simp only [hU, ite_true, id_eq] at hrest ⊢
  obtain ⟨e', h1, h2⟩ := hrest
  refine ⟨e', ?_, h2.mono fun x hx => ?_⟩
  · have hfun : (fun x => (e' x, reduceField p.r (moveField ⊤ 0 (θ * p.σ) (g x)))) =
        fun x => (e' x, reduceField p.r (moveField ⊤ w (θ * p.σ) (h x))) :=
      funext fun x => Prod.ext rfl (congrArg (reduceField p.r) (hm x))
    exact hfun ▸ h1
  · obtain ⟨i, hi, hγi⟩ := hx
    exact ⟨i, hm x ▸ hi, hγi⟩

/-- Moving both lines by one period leaves the image of their gap unchanged. -/
theorem image_gap_turn {f g : ℝ → ℂ} (hf : N29_1.ProperLine f) (hg : N29_1.ProperLine g) (z : ℂ) :
    (fun w => pt (Complex.exp w + z)) '' (upSet (turnLine f 1) ∩ downSet (turnLine g 1)) =
      (fun w => pt (Complex.exp w + z)) '' (upSet f ∩ downSet g) := by
  set T : ℂ := ((1:ℤ):ℂ) * (fullTurn * Complex.I) with hT
  have hu : ∀ w, w + T ∈ upSet (turnLine f 1) ↔ w ∈ upSet f := fun w => upSet_turn hf 1 w
  have hd : ∀ w, w + T ∈ downSet (turnLine g 1) ↔ w ∈ downSet g := fun w =>
    (sides_translate hg (properLine_turn hg 1) (range_turn g 1) w).2
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩
    have e : w - T + T = w := sub_add_cancel w T
    refine ⟨w - T, ⟨(hu _).1 (e.symm ▸ hw.1), (hd _).1 (e.symm ▸ hw.2)⟩, ?_⟩
    have := exp_turn (w - T) 1
    rw [← hT, e] at this
    simp only [this]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w + T, ⟨(hu _).2 hw.1, (hd _).2 hw.2⟩, ?_⟩
    have := exp_turn w 1
    rw [← hT] at this
    simp only [this]

/-- A point of the past of the contour lies on the closed left side. -/
theorem mem_side_left {c : Contour} (hc : c.proper) (z : ℂ) {t : ℝ} (ht : t ≤ c.through z) :
    pt (c.η t) ∈ (c.side z .left).trace := by
  rw [side_trace hc z .left]
  set s := c.through z - t with hs
  have hs0 : 0 ≤ s := sub_nonneg.2 ht
  have h1 : (0:ℝ) < 1+s := by linarith
  have hlt : s/(1+s) < 1 := (div_lt_one h1).2 (by linarith)
  refine ⟨s/(1+s), ⟨div_nonneg hs0 h1.le, hlt.le⟩, ?_⟩
  have h2 : s/(1+s)/(1 - s/(1+s)) = s := by
    have h3 : 1 - s/(1+s) = 1/(1+s) := by
      field_simp
      ring
    rw [h3]
    field_simp
  change sideRun c z (-1) (s/(1+s)) = pt (c.η t)
  unfold sideRun
  rw [if_pos hlt]
  congr 2
  rw [mul_div_assoc, h2, hs]
  ring

/-- A finite point of the closed left side is visited in the past. -/
theorem of_mem_side_left {c : Contour} (hc : c.proper) (z : ℂ) {v : ℂ}
    (hv : pt v ∈ (c.side z .left).trace) : ∃ t ≤ c.through z, c.η t = v := by
  rw [side_trace hc z .left] at hv
  rcases sideRun_left c z hv with h | ⟨q, ⟨t, ht, rfl⟩, h⟩
  · exact absurd h (OnePoint.coe_ne_infty v)
  · exact ⟨t, ht, OnePoint.coe_injective h⟩

/-- **Orientation.** For each side `e`, the `exp` image, moved to `z`, of the gap between the
two wall lines incident with that side is the side `e` of the contour at `z`. -/
theorem orientation (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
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
      ∀ᵐ x ∂P, (planeContour k (reduceField (period k) (h x))).commonBoundary z
        (planeBranch z (L x)) (planeBranch z (R x)))
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, ∀ e : Side,
      (fun w => pt (Complex.exp w + z)) ''
          ((incidentPair k (wallData L R x) e).1.gapRegion
            (incidentPair k (wallData L R x) e).2)
        = onSphere ((ordinaryContour k (h x)).openSide z e) := by
  haveI := hp
  obtain ⟨hflow, -, hper, -⟩ := Parameters k hk hu
  set p := Seed.flow k 0 0 with hpd
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hperp : p.r = period k := hper
  have hfit : (Background.plane (period k)).fits (.flow k 0 0) := hl.1
  have hhl : HasLawOn P h (Background.plane (period k)).law := hl.2.1
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion p F := (h28_3 k 0 0 hflow (by
    have := N28_4.chi_pos28 hflow
    linarith)).2.2.2.1
  have hsample : ∀ (w : ℂ) (θ : ℝ), ∃ Y : Ω → Ray,
      RaySample (.plane (period k)) p P w θ h Y := by
    intro w θ
    have h1 := exists_sample_at hgood (P := P) (h := h) (by rw [hperp]; exact hhl) hF w θ
    rwa [hperp] at h1
  -- a dense list and a whole tree on the same space
  obtain ⟨zz, hz0, hdd⟩ := exists_seedList z
  choose YL hYL using fun i => hsample (zz i) (π/2)
  choose YR hYR using fun i => hsample (zz i) (-π/2)
  choose YT hYT using fun i => hsample (zz i) (π/2 + π)
  let L' : Ω → ℕ → Ray := fun x i => if i = 0 then L x else YL i x
  let R' : Ω → ℕ → Ray := fun x i => if i = 0 then R x else YR i x
  let R'' : Ω → ℕ → Ray := fun x i => YT i x
  have hL' : ∀ i, RaySample (.plane (period k)) p P (zz i) (π/2) h (fun x => L' x i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [hz0]
      exact hl.2.2
    · have e : (fun x => L' x i) = YL i := funext fun x => if_neg hi
      rw [e]
      exact hYL i
  have hR' : ∀ i, RaySample (.plane (period k)) p P (zz i) (-π/2) h (fun x => R' x i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [hz0]
      exact hr.2.2
    · have e : (fun x => R' x i) = YR i := funext fun x => if_neg hi
      rw [e]
      exact hYR i
  have hsl : planeSamples k (π/2) P zz h L' := ⟨hflow, hfit, hp, hhl, hL'⟩
  have hsr : planeSamples k (-π/2) P zz h R' := ⟨hflow, hfit, hp, hhl, hR'⟩
  have hst : planeSamples k (π/2 + π) P zz h R'' := ⟨hflow, hfit, hp, hhl, hYT⟩
  have hreal := (h32_2 k hflow).1.2 P zz h L' R' ⟨hdd, hsl, hsr⟩
  have hport := h31_6 k (π/2) P zz h L' R'' hsl hst
  have hos : ∀ i, ordinarySample P (.plane (period k)) k (zz i) (π/2) h (fun x => L' x i) :=
    fun i => ⟨hfit, hhl, hL' i⟩
  have hos' : ∀ i, ordinarySample P (.plane (period k)) k (zz i) (-π/2) h (fun x => R' x i) :=
    fun i => ⟨hfit, hhl, hR' i⟩
  have hcb := ae_all_iff.2 fun i =>
    h32_3 k P (zz i) h (fun x => L' x i) (fun x => R' x i) hflow hp (hos i) (hos' i)
  have hsep := ae_all_iff.2 fun i =>
    Separated_nested k P (zz i) h (fun x => L' x i) (fun x => R' x i) h28_3 h29_5 h29_7 h29_8
      hk hu hp (hos i) (hos' i)
  filter_upwards [hreal, hport, hcb, hsep] with x hre hpo hcbx hsx e
  set c := ordinaryContour k (h x) with hc
  have hcc : c = planeContour k (reduceField (period k) (h x)) := rfl
  rw [← hcc] at hre hcbx
  obtain ⟨harea, -, huniq, hmark, -⟩ := hre
  have hL0 : L' x 0 = L x := if_pos rfl
  have hR0 : R' x 0 = R x := if_pos rfl
  have hcb0 := hcbx 0
  have hs0 := hsx 0
  dsimp only at hs0
  simp only [hz0, hL0, hR0] at hcb0 hs0
  set A := planeBranch z (L x) with hA
  set B := planeBranch z (R x) with hB
  obtain ⟨hAs, hBs, hAB, hAst, hBst, hAf, hBf, hNa, hNb, hAt, hBt, hgap⟩ := hs0
  set α : ℝ → ℂ := Ray.logPath ⊤ (L x).ground with hα
  set β0 : ℝ → ℂ := Ray.logPath ⊤ ((L x).companion (R x)) with hβ0
  set β : ℝ → ℂ := turnLine β0 1 with hβ
  have hline : ∀ a : Ray, NiceRay a → N29_1.ProperLine (Ray.logPath ⊤ a) := fun a ha =>
    ⟨ha.1, fun s t hst => ha.2.2.2.1 (congrArg Complex.exp hst), ha.2.1, ha.2.2.1⟩
  have hαl : N29_1.ProperLine α := hline _ hNa
  have hβ0l : N29_1.ProperLine β0 := hline _ hNb
  have hβl : N29_1.ProperLine β := properLine_turn hβ0l 1
  have hdeck : ∀ w : ℂ, deck 1 w = w + ((1:ℤ):ℂ) * (fullTurn * Complex.I) := by
    intro w
    unfold deck
    push_cast
    ring
  have hr0 : (sheets p (π/2) (L x).ground 0).pos = α := by
    funext t
    rw [sheets_pos, deck_zero]
  have hr1 : (sheets p (π/2) (L x).ground 1).pos = turnLine α 1 := by
    funext t
    rw [sheets_pos, hdeck]
    rfl
  have hin : ∀ t, β t ∈ upSet α ∩ downSet (turnLine α 1) := by
    intro t
    have h1 := hgap t
    rw [N27_1.TurnShift.logPath_addIndex, hdeck] at h1
    have h2 : β t ∈ gapOf p (π/2) (L x).ground := h1
    unfold gapOf Passage.gapRegion Passage.above Passage.below at h2
    rw [hr0, hr1] at h2
    exact h2
  have hup : range β ⊆ upSet α := by
    rintro _ ⟨t, rfl⟩
    exact (hin t).1
  have hdn : range β ⊆ downSet (turnLine α 1) := by
    rintro _ ⟨t, rfl⟩
    exact (hin t).2
  have hBt' : B.trace = insert (pt z) (insert pole
      (range fun t => pt (Complex.exp (β t) + z))) := by
    have e : (fun t => pt (Complex.exp (β t) + z)) = fun t => pt (Complex.exp (β0 t) + z) := by
      funext t
      rw [show β t = β0 t + ((1:ℤ):ℂ) * (fullTurn * Complex.I) from rfl, exp_turn]
    rw [e]
    exact hBt
  have hpoleA : pole ∈ A.trace := by
    rw [hAt]
    exact Or.inr (Or.inl rfl)
  -- a point off the two branches
  have hprop : c.proper := harea.1
  have hScl : IsClosed (c.side z .right).trace := by
    rw [side_trace hprop z .right]
    exact (isCompact_Icc.image_of_continuousOn
      (continuousOn_sideRun hprop z (Or.inl rfl))).isClosed
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℂ, pt w₀ ∉ A.trace ∪ B.trace := by
    by_contra hcon
    push Not at hcon
    have h1 : range pt ⊆ frontier (c.side z .right).trace := by
      rintro _ ⟨w, rfl⟩
      rw [hcb0.2.1 .right]
      exact Or.inr (hcon w)
    have h2 := interior_maximal h1 OnePoint.isOpen_range_coe
    rw [interior_frontier hScl] at h2
    exact h2 (mem_range_self (0:ℂ))
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hdis, hun⟩ := two_pockets A B (pt z) hAs hBs hAst hBst hAf hBf
    (OnePoint.coe_ne_infty z) hAB w₀ hw₀
  obtain ⟨hgp, hcl, hcr, -⟩ := gap_pockets hαl hβl hup hdn z A B hAt hBt' hUo hVo hUc hVc hdis hun
  set f : ℂ → Sph := fun w => pt (Complex.exp w + z) with hf
  set Vl := f '' (upSet α ∩ downSet β) with hVl
  set Vr := f '' (upSet β ∩ downSet (turnLine α 1)) with hVr
  have hfacts : IsOpen Vr ∧ IsPreconnected Vl ∧ IsPreconnected Vr ∧
      Vl ∪ Vr = (A.trace ∪ B.trace)ᶜ := by
    rcases hgp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h2 ▸ hVo, h1 ▸ hUc.isPreconnected, h2 ▸ hVc.isPreconnected, by rw [h1, h2, hun]⟩
    · exact ⟨h2 ▸ hUo, h1 ▸ hVc.isPreconnected, h2 ▸ hUc.isPreconnected,
        by rw [h1, h2, union_comm, hun]⟩
  obtain ⟨hVro, hVlc, hVrc, hVun⟩ := hfacts
  -- the two sides
  have hsides : onSphere (c.openSide z .right) = Vr ∧ onSphere (c.openSide z .left) = Vl := by
    rcases side_pockets harea z A B hcb0 hpoleA Vr Vl hVrc hVlc (by rw [union_comm]; exact hVun)
      with h1 | ⟨hR, hLf⟩
    · exact h1
    exfalso
    -- a dense point of the right gap
    have hfc : Continuous fun v : ℂ => (pt v : Sph) := OnePoint.continuous_coe
    obtain ⟨j, hj⟩ : ∃ j, pt (zz j) ∈ Vr := by
      refine hdd.1.exists_mem_open (hVro.preimage hfc) ?_
      obtain ⟨w, hw⟩ := hcr.nonempty
      exact ⟨Complex.exp w + z, mem_image_of_mem f hw⟩
    set w := zz j with hw
    have hwS : pt w ∉ A.trace ∪ B.trace := by
      have h1 : pt w ∈ (A.trace ∪ B.trace)ᶜ := hVun ▸ Or.inr hj
      exact h1
    have hwz : w ≠ z := by
      intro h1
      apply hwS
      rw [h1, hAt]
      exact Or.inl (Or.inl rfl)
    have hsub : ∀ (v : ℂ) (e : Side), pt v ∈ onSphere (c.openSide z e) →
        pt v ∈ (c.side z e).trace := by
      intro v e ⟨q, hq, hqv⟩
      rw [← hqv]
      exact (interior_subset (s := (c.side z e).finiteTrace) hq : q ∈ (c.side z e).finiteTrace)
    -- it is visited before `z`
    have hwl : pt w ∈ (c.side z .left).trace := hsub w .left (hLf ▸ hj)
    obtain ⟨t, ht, htw⟩ := of_mem_side_left hprop z hwl
    have hmw : c.atMark w := hmark j
    have htt : t = c.through w := by
      have h1 : t ∈ c.η ⁻¹' ({w} : Set ℂ) := htw
      rw [hmw] at h1
      exact h1
    have hηz : c.η (c.through z) = z := by
      have h1 : c.through z ∈ c.η ⁻¹' ({z} : Set ℂ) := by
        rw [hcb0.1]
        rfl
      exact h1
    have hlt : c.through w < c.through z := by
      rw [← htt]
      refine lt_of_le_of_ne ht fun h1 => hwz ?_
      rw [← htw, h1, hηz]
    have hord : leftOrder k zz (L' x) j 0 := by
      obtain ⟨-, T, -, -, hT, hTz⟩ := huniq.1
      refine (hT j 0).2 ?_
      have h1 : ∀ i, T i = c.through (zz i) := by
        intro i
        have h2 : T i ∈ c.η ⁻¹' ({zz i} : Set ℂ) := hTz i
        rw [hmark i] at h2
        exact h2
      rw [h1 j, h1 0, hz0]
      exact hlt
    have hj0 : zz j ≠ zz 0 := by
      rw [hz0]
      exact hwz
    have hatt : attachesTo k (π/2) zz (L' x) j 0 (0 : Fin 2) := by
      have h1 : attachesTo k (π/2) zz (L' x) j 0 (port k (π/2) zz (L' x) j 0) :=
        Classical.epsilon_spec (hpo j 0 hj0).exists
      rwa [hord.2] at h1
    unfold attachesTo branches at hatt
    rw [hz0, hL0, ← hpd] at hatt
    set C := planeBranch w (L' x j) with hC
    obtain ⟨l₀, hlc₀, hl0₀, hlC₀, s, hs, t0, τ, -, hτ, hend₀⟩ := hatt
    set n : ℤ := (L x).groundIndex with hn
    set γ0 : ℝ → ℂ := Ray.logPath ⊤ (L x) with hγ0
    set T : ℂ := (n:ℂ) * (fullTurn * Complex.I) with hT
    have hαγ : α = turnLine γ0 n := by
      funext t
      rw [hα]
      change Ray.logPath ⊤ ((L x).addIndex n) t = _
      rw [N27_1.TurnShift.logPath_addIndex]
      unfold deck turnLine
      rw [hγ0]
      ring
    have hγl : N29_1.ProperLine γ0 := by
      have h1 : γ0 = turnLine α (-n) := by
        funext t
        rw [hαγ]
        unfold turnLine
        push_cast
        ring
      rw [h1]
      exact properLine_turn hαl (-n)
    have hr0' : (sheets p (π/2) (L x) 0).pos = γ0 := by
      funext t
      rw [sheets_pos, deck_zero]
    have hup' : ∀ q, q + T ∈ upSet α ↔ q ∈ upSet γ0 := fun q => by
      rw [hαγ]
      exact upSet_turn hγl n q
    set l : ℝ → ℂ := fun v => l₀ v + T with hl
    have hlc : ContinuousOn l (Ico 0 1) := hlc₀.add continuousOn_const
    have hlC : ∀ v ∈ Ico (0:ℝ) 1, pt (Complex.exp (l v) + z) = C.run v := by
      intro v hv
      have h1 := exp_turn (l₀ v) n
      rw [← hT] at h1
      change pt (Complex.exp (l₀ v + T) + z) = _
      rw [h1]
      exact (hlC₀ v hv).1
    have hlcl : ∀ v ∈ Ico (0:ℝ) 1, l v ∈ closure (upSet α) := by
      intro v hv
      have h1 : l₀ v ∈ closure (upSet γ0) := by
        have h2 := (hlC₀ v hv).2.1
        unfold Passage.above at h2
        rw [hr0'] at h2
        exact h2
      have h3 : MapsTo (fun q => q + T) (upSet γ0) (upSet α) := fun q hq => (hup' q).2 hq
      exact h3.closure (continuous_id.add continuous_const) h1
    have hl0 : l 0 ∈ upSet α := by
      refine (hup' _).2 ?_
      unfold Passage.gapRegion Passage.above at hl0₀
      rw [hr0'] at hl0₀
      exact hl0₀.1
    have hend : l s ∈ range α := by
      have h1 := hend₀ s ⟨le_rfl, hs.2⟩
      change l₀ s = (sheets p (π/2) (L x) 0).pos (τ s) at h1
      rw [hr0'] at h1
      refine ⟨τ s, ?_⟩
      rw [hαγ]
      change γ0 (τ s) + T = l₀ s + T
      rw [h1]
    -- the branch of the dense point stays in the past
    have hcbj := hcbx j
    have hCl : C.trace ⊆ (c.side z .left).trace := by
      intro q hq
      have hcl' : IsClosed (c.side w .left).trace := by
        rw [side_trace hprop w .left]
        exact (isCompact_Icc.image_of_continuousOn
          (continuousOn_sideRun hprop w (Or.inr rfl))).isClosed
      have h1 : q ∈ frontier (c.side w .left).trace := by
        rw [hcbj.2.1 .left]
        exact Or.inr (Or.inl hq)
      have h2 : q ∈ (c.side w .left).trace := hcl'.frontier_subset h1
      induction q using OnePoint.rec with
      | infty =>
        have h3 : pole ∈ frontier (c.side z .left).trace := by
          rw [hcb0.2.1 .left]
          exact Or.inl rfl
        have h4 : IsClosed (c.side z .left).trace := by
          rw [side_trace hprop z .left]
          exact (isCompact_Icc.image_of_continuousOn
            (continuousOn_sideRun hprop z (Or.inr rfl))).isClosed
        exact h4.frontier_subset h3
      | coe v =>
        obtain ⟨t1, ht1, htv⟩ := of_mem_side_left hprop w h2
        rw [← htv]
        exact mem_side_left hprop z (ht1.trans hlt.le)
    have hnot : ∀ v ∈ Ico (0:ℝ) 1, l v ∉ upSet α ∩ downSet β := by
      intro v hv hmem
      have hq : f (l v) ∈ Vl := mem_image_of_mem f hmem
      have hqC : f (l v) ∈ C.trace := by
        have h1 : f (l v) = C.run v := hlC v hv
        rw [h1]
        exact ⟨v, Ico_subset_Icc_self hv, rfl⟩
      have h1 : f (l v) ∈ (c.side z .right).trace := hsub _ .right (hR ▸ hq)
      have h2 : f (l v) ∈ insert pole (A.trace ∪ B.trace) := by
        rw [← hcb0.2.2]
        exact ⟨hCl hqC, h1⟩
      have h3 : f (l v) ∈ (A.trace ∪ B.trace)ᶜ := hVun ▸ Or.inl hq
      rcases h2 with h2 | h2
      · exact OnePoint.coe_ne_infty _ h2
      · exact h3 h2
    have hαβ : range α ⊆ downSet β := (lines_order hαl hβl hup).2.2
    obtain ⟨hαu, hαd, hαdis, hαcov, -, -, -, -, -⟩ := hαl.sides'
    obtain ⟨hβu, hβd, hβdis, hβcov, -, -, -, -, -⟩ := hβl.sides'
    have hstrip : ∀ v ∈ Ico (0:ℝ) 1, l v ∈ upSet α ∨ l v ∈ range α := by
      intro v hv
      by_contra hcon
      push Not at hcon
      have h1 : l v ∈ downSet α := by
        have h2 : l v ∈ upSet α ∪ downSet α := hαcov ▸ hcon.2
        exact h2.resolve_left hcon.1
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 (hlcl v hv) _ hαd h1
      exact disjoint_left.1 hαdis hq2 hq1
    have hsplit : ∀ v ∈ Ico (0:ℝ) 1, l v ∈ (downSet β)ᶜ ∨ l v ∈ range α := by
      intro v hv
      rcases hstrip v hv with h1 | h1
      · exact Or.inl fun h2 => hnot v hv ⟨h1, h2⟩
      · exact Or.inr h1
    have h0I : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl, one_pos⟩
    have hsI : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hstart : l 0 ∈ (downSet β)ᶜ := fun h2 => hnot 0 h0I ⟨hl0, h2⟩
    have hcon : IsPreconnected (l '' Ico (0:ℝ) 1) := isPreconnected_Ico.image l hlc
    have hαc : IsClosed (range α) := by
      rw [← isOpen_compl_iff, ← hαcov]
      exact hαu.union hαd
    obtain ⟨q, -, hq1, hq2⟩ := isPreconnected_closed_iff.1 hcon (downSet β)ᶜ (range α)
      hβd.isClosed_compl hαc (by
        rintro _ ⟨v, hv, rfl⟩
        exact hsplit v hv)
      ⟨l 0, mem_image_of_mem l h0I, hstart⟩ ⟨l s, mem_image_of_mem l hsI, hend⟩
    exact hq1 (hαβ hq2)
  have hright : f '' (upSet β0 ∩ downSet α) = Vr := (image_gap_turn hβ0l hαl z).symm
  have hr0B : (sheets p (-π/2) ((L x).companion (R x)) 0).pos = β0 := by
    funext t
    rw [sheets_pos, deck_zero]
  have hr1B : (sheets p (-π/2) ((L x).companion (R x)) 1).pos = β := by
    funext t
    rw [sheets_pos, hdeck]
    rfl
  cases e
  · change f '' ((sheets p (π/2) (L x).ground 0).above ∩
      (sheets p (-π/2) ((L x).companion (R x)) 1).below) = onSphere (c.openSide z .left)
    unfold Passage.above Passage.below
    rw [hr0, hr1B, hsides.2]
    rfl
  · change f '' ((sheets p (-π/2) ((L x).companion (R x)) 0).above ∩
      (sheets p (π/2) (L x).ground 0).below) = onSphere (c.openSide z .right)
    unfold Passage.above Passage.below
    rw [hr0B, hr0, hsides.1]
    exact hright

end IGBlueprint.Lib.N34_3
