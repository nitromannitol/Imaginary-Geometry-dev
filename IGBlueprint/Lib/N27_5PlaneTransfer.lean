import IGBlueprint.Lib.N25_6ProperInterior
import IGBlueprint.Lib.N25_1EntranceAligned
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N22_1LiftGeometry
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.AeFactor

/-! # From the exit law of a disk to plane samples (node 27.5)

A property that holds almost surely under a proper exit law, and that reads the field only on a
smaller window, holds at the stopped absolute ray of every entrance law and hence at the aligned
lift of every plane sample. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N27_5
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 LQGMetric InteractingSLE.GFF

/-- An almost-sure assertion about the ray and a measurable reading of the field passes to the
law of the coded pair. The assertion need not be measurable. -/
theorem ae_map_coded {U A : Window} {P : Measure (ExitPair U)} [IsProbabilityMeasure P]
    (hc : ∀ᵐ x ∂P, x.1 ∈ N20_0.planeCont) {r : Fld U → Fld A} (hr : Measurable r)
    {Ψ : PlaneRay × Fld A → Prop} (h : ∀ᵐ x ∂P, Ψ (x.1, r x.2)) :
    ∀ᵐ y ∂(P.map (fun x => (encodePlane x.1, r x.2))), Ψ (decodePlane y.1, y.2) := by
  letI : StandardBorelSpace (PlaneCode × Fld U) := StandardBorelSpace.prod
  letI : StandardBorelSpace (PlaneCode × Fld A) := StandardBorelSpace.prod
  set E : ExitPair U → PlaneCode × Fld U := fun x => (encodePlane x.1, x.2) with hE
  set D : PlaneCode × Fld U → ExitPair U := fun c => (decodePlane c.1, c.2) with hD
  have hEm : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hDm : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hDE : ∀ᵐ x ∂P, D (E x) = x := hc.mono fun x hx => Prod.ext (decodePlane_encode hx) rfl
  set cut : PlaneCode × Fld U → PlaneCode × Fld A := fun c => (c.1, r c.2) with hcut
  have hcutm : Measurable cut := measurable_fst.prodMk (hr.comp measurable_snd)
  have hQ : ∀ᵐ c ∂P.map E, Ψ (decodePlane (cut c).1, (cut c).2) := by
    set N := toMeasurable P {x | ¬ Ψ (x.1, r x.2)} with hN
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
    have h0 : (P.map E) (D ⁻¹' N) = 0 := by
      rw [Measure.map_apply hEm (hDm hNm)]
      refine measure_mono_null (t := N ∪ {x | D (E x) ≠ x}) (fun x hx => ?_)
        (measure_union_null hN0 (ae_iff.1 hDE))
      by_cases hxe : D (E x) = x
      · left
        change D (E x) ∈ N at hx
        rwa [hxe] at hx
      · exact Or.inr hxe
    rw [ae_iff]
    refine measure_mono_null (fun c hc' => ?_) h0
    change D c ∈ N
    exact subset_toMeasurable _ _ hc'
  haveI : IsProbabilityMeasure (P.map E) :=
    (Measure.isProbabilityMeasure_map_iff hEm.aemeasurable).2 inferInstance
  have h2 := AeFactor.ae_map_of_ae (p := fun y : PlaneCode × Fld A => Ψ (decodePlane y.1, y.2))
    hcutm hQ
  rwa [Measure.map_map hcutm hEm] at h2

/-- The transfer of almost-sure assertions from the proper exit laws to an intensity `J` on
plane rays and plane fields. -/
def ExitTransfer (p : Seed) (J : Measure (PlaneRay × PlaneField)) : Prop :=
  ∀ (U V : Window) (m : ℂ → ℝ), properData U m → exitWindow V U →
    ∀ P : Measure (ExitPair U), ExitPrescription p m V P →
      ∃ A : Window, A ≤ U ∧ closure (points V) ⊆ points A ∧
        ∀ Ψ : PlaneRay × Fld A → Prop, (∀ᵐ x ∂P, Ψ (x.1, restrictDist A x.2)) →
          ∀ᵐ x ∂J, Ψ (x.1.exitRay V, restrictDist A x.2)

theorem exitRay_mem_planeCont {e : PlaneRay} (he : e ∈ N20_0.planeCont) (V : Window) :
    e.exitRay V ∈ N20_0.planeCont := by
  have h : Continuous (min (e.exitTime V)) := continuous_const.min continuous_id
  exact ⟨⟨he.1.1.comp h, he.1.2.comp h⟩, he.2.comp h⟩

/-- **From the entrance law to the samples.** A property holding almost everywhere for every
absolute law of the entrance construction holds at the aligned lift of every plane sample. -/
theorem plane_samples {p : Seed} (hp : p.good) (Qx : PlaneRay × PlaneField → Prop)
    (hQx : ∀ (J : Measure (PlaneRay × PlaneField)), SigmaFinite J →
      ExitTransfer p J → ∀ᵐ z ∂J, Qx z)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {e : Ω → PlaneRay} {H : Ω → PlaneField}
    (hlaw : HasLawOn P (fun x => (e x, reduceField p.r (H x))) (entrance p)) :
    ∀ᵐ ω ∂P, (e ω).generated ∧ e ω ∈ N20_0.planeCont ∧
      ∀ i : ℤ, ((e ω).addIndex i).aligned p (H ω) → Qx ((e ω).addIndex i, H ω) := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨Ω0, mΩ0, W, hW, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ0
  letI := hW
  obtain ⟨Q, hQ, F, hF, hRay, hCuts, hRed, hAnchor, hBanks, hData, L, hL, hRaw⟩ :=
    N22_1.exists_absolute_entrance_raw_data p hp
  letI := hQ
  set T := Q.prod (Measure.count : Measure ℤ) with hT
  set I := N22_1.absoluteSampler p F with hIdef
  set J := ENNReal.ofReal p.r • T.map I with hJdef
  obtain ⟨hJoin, hMarg, hFin, hCan, hGiven⟩ :=
    N22_1.absolute_law_from_entrance_data p hp hh.1 Q F hF hRay hCuts hRed hAnchor hBanks hData
  letI : SigmaFinite J := hFin
  have hI : Measurable I := N22_1.measurable_absoluteSampler p hF
  have hJmap : (ENNReal.ofReal p.r • T).map I = J := Measure.map_smul _ hI.aemeasurable
  have hCont : ∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont := by
    rw [← hJmap]
    exact (ae_map_iff hI.aemeasurable (N20_0.measurableSet_planeCont.preimage measurable_fst)).2
      (ae_of_all _ fun x => N22_1.liftRay_cont (N21_2.decodePlane_cont (x.1.1 0).1) _)
  have hTr : ExitTransfer p J := by
    intro U V m hU hV P' hP'
    letI : IsProbabilityMeasure P' := hP'.1.1
    obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0, subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U ≤ U)
    obtain ⟨S, hS, hMargS, hRet⟩ := N25_6.proper_retained_equiv hh hU hV G hP'
    let clip (x : PlaneRay × PlaneField) := (x.1.exitRay V, x.2)
    have hClip : AEMeasurable clip J :=
      (aemeasurable_exitRay measurable_fst hCont V).prodMk measurable_snd.aemeasurable
    have hClipEq : J.map clip = (ENNReal.ofReal p.r • T).map (clip ∘ I) := by
      rw [← hJmap, AEMeasurable.map_map_of_aemeasurable (hJmap.symm ▸ hClip) hI.aemeasurable]
    obtain ⟨hClipLaw, hClipMarg⟩ := N22_1.absolute_exit_from_law p hp hV hh.1 Q F hF hMarg hCan hGiven
    have hSclip : S = J.map clip := N22_1.absolute_exit_unique hh.1 hp hV hS
      (hClipEq.symm ▸ hClipLaw) hMargS (hClipEq.symm ▸ hClipMarg)
    let ret (x : PlaneRay × PlaneField) := (x.1, restrictDist G.A x.2)
    have hRetm : Measurable ret :=
      measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
    have hac : J.map (fun x => (x.1.exitRay V, restrictDist G.A x.2)) ≪
        P'.map (fun x => (x.1, restrictDist G.A x.2)) := by
      have h1 := hRet.1
      rw [hSclip, AEMeasurable.map_map_of_aemeasurable hRetm.aemeasurable hClip] at h1
      exact h1
    refine ⟨G.A, G.A_U, G.KA, fun Ψ hΨ => ?_⟩
    have hrm : Measurable (fun g : Fld U => restrictDist G.A g) := measurable_restrictDist G.A
    have hrm' : Measurable (fun g : PlaneField => restrictDist G.A g) :=
      measurable_restrictDist G.A
    have hPc : ∀ᵐ x ∂P', x.1 ∈ N20_0.planeCont := N22_1.exit_continuous hP'
    have hcode := ae_map_coded hPc hrm hΨ
    have henc : Measurable (fun y : PlaneRay × Fld G.A => (encodePlane y.1, y.2)) :=
      (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
    have hrP : Measurable (fun x : ExitPair U => (x.1, restrictDist G.A x.2)) :=
      measurable_fst.prodMk (hrm.comp measurable_snd)
    have hrJ : AEMeasurable (fun x : PlaneRay × PlaneField => (x.1.exitRay V, restrictDist G.A x.2)) J :=
      (aemeasurable_exitRay measurable_fst hCont V).prodMk (hrm'.comp measurable_snd).aemeasurable
    have hac2 := hac.map henc
    rw [Measure.map_map henc hrP,
      AEMeasurable.map_map_of_aemeasurable henc.aemeasurable hrJ] at hac2
    have hJcode := hac2.ae_le hcode
    have h3 := ae_of_ae_map (f := fun x : PlaneRay × PlaneField =>
      (encodePlane (x.1.exitRay V), restrictDist G.A x.2))
      (p := fun y => Ψ (decodePlane y.1, y.2))
      (henc.comp_aemeasurable hrJ) hJcode
    filter_upwards [h3, hCont] with x hx hc
    rwa [decodePlane_encode (exitRay_mem_planeCont hc V)] at hx
  have hQJ : ∀ᵐ z ∂J, Qx z := hQx J hFin hTr
  have hAl := N25_1.entrance_aligned_of_absolute_law p hp Q F hF hJoin hRed hGiven
  have hent : ∀ᵐ q ∂entrance p, q.1.generated ∧ q.1 ∈ N20_0.planeCont := by
    have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
      (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
    have hX : ∀ᵐ q ∂entrance p, Continuous q.1.X :=
      ae_of_ae_map measurable_fst.aemeasurable
        (((N24_5.isEntrance hp).1.1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1).mono
          fun _ h => h.2.1)
    filter_upwards [hgen, hX] with q hg hx
    exact ⟨hg, ⟨N24_5.continuous_U_of_generated hg, N24_5.continuous_η_of_generated hg⟩, hx⟩
  set bad := toMeasurable (entrance p) {q | ¬ (q.1.generated ∧ q.1 ∈ N20_0.planeCont)} with hbad
  set G' : Set (PlaneRay × WPField p.r) := badᶜ with hG'
  have hG'm : MeasurableSet G' := (measurableSet_toMeasurable _ _).compl
  have hG'good : ∀ q ∈ G', q.1.generated ∧ q.1 ∈ N20_0.planeCont := by
    intro q hq
    by_contra hc
    exact hq (subset_toMeasurable (entrance p) _ hc)
  have hG'ae : ∀ᵐ q ∂entrance p, q ∈ G' := by
    have h0 : entrance p bad = 0 := by
      rw [hbad, measure_toMeasurable]
      exact ae_iff.1 hent
    rw [ae_iff]
    simpa only [hG', mem_compl_iff, not_not, setOf_mem_eq] using h0
  obtain ⟨J', hJ', hJ'al⟩ := N29_2.exists_measurable_alignedIndex_on_generated hp
  set Jx : PlaneRay × WPField p.r → ℤ := fun q =>
    if h : q ∈ G' then J' (⟨q.1, (hG'good q h).1⟩, q.2.rep) else 0 with hJx
  have hJxm : Measurable Jx := by
    refine Measurable.dite (s := G') (f := fun q : G' => J' (⟨q.1.1, (hG'good q.1 q.2).1⟩, q.1.2.rep))
      (g := fun _ => 0) ?_ measurable_const hG'm
    exact hJ'.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      ((N21_2.measurable_rep hr).comp (measurable_snd.comp measurable_subtype_coe)))
  set Φ : ℤ → PlaneRay × WPField p.r → PlaneRay × PlaneField := fun m q =>
    (N22_1.liftRay (N20_0.planeContinuous q.1) (Jx q + m), shift q.2.rep ((m : ℝ) * p.r)) with hΦ
  have hΦm : ∀ m, Measurable (Φ m) := by
    intro m
    refine Measurable.prodMk ?_ ?_
    · exact N22_1.measurable_liftRay (N20_0.measurable_planeContinuous.comp measurable_fst)
        (fun _ => N20_0.planeContinuous_cont _) (hJxm.add_const m)
    · exact N21_2.measurable_shift_eval.comp
        ((measurable_const (a := (m : ℝ) * p.r)).prodMk
          ((N21_2.measurable_rep hr).comp measurable_snd))
  set D0 := toMeasurable J {x | ¬ Qx x} with hD0
  have hD0m : MeasurableSet D0 := measurableSet_toMeasurable _ _
  have hD00 : J D0 = 0 := by
    rw [hD0, measure_toMeasurable]
    exact ae_iff.1 hQJ
  have hIpre : T (I ⁻¹' D0) = 0 := by
    rw [hJdef, Measure.smul_apply, Measure.map_apply hI hD0m, smul_eq_mul, mul_eq_zero] at hD00
    exact hD00.resolve_left (ENNReal.ofReal_ne_zero_iff.2 hr)
  have hIae : ∀ᵐ y ∂Q, ∀ n : ℤ, I (y, n) ∉ D0 := by
    have h1 := (Measure.measure_prod_null (hI hD0m)).1 hIpre
    filter_upwards [h1] with y hy n hn
    have h2 := Measure.count_eq_zero_iff.1 hy
    have : n ∈ Prod.mk y ⁻¹' (I ⁻¹' D0) := hn
    rw [h2] at this
    exact this
  have hQent : ∀ᵐ q ∂entrance p, ∀ m : ℤ, Φ m q ∉ D0 := by
    have hset : MeasurableSet {q | ∀ m : ℤ, Φ m q ∉ D0} := by
      rw [show {q | ∀ m : ℤ, Φ m q ∉ D0} = ⋂ m : ℤ, (Φ m ⁻¹' D0)ᶜ by ext; simp]
      exact MeasurableSet.iInter fun m => (hΦm m hD0m).compl
    rw [← hJoin, ae_map_iff (N21_2.measurable_entranceJoin p).aemeasurable hset]
    have hG'Q : ∀ᵐ y ∂Q, N21_2.entranceJoin p y ∈ G' :=
      ae_of_ae_map (N21_2.measurable_entranceJoin p).aemeasurable (hJoin.symm ▸ hG'ae)
    filter_upwards [hIae, hAl, hRed, hG'Q] with y hIy hay hry hGy m
    set q := N21_2.entranceJoin p y with hqd
    have hgood := hG'good q hGy
    set n : ℤ := -⌊(F y) (unitTest ⊤) / p.r⌋ with hn
    have hq2 : q.2 = reduceField p.r (F y) := by
      rw [hry]
      rfl
    have hrep : q.2.rep = shift (F y) ((n : ℝ) * p.r) := by
      rw [hq2, N25_2Pin.rep_reduce (V := ⊤) ⟨0, trivial⟩ hr, hn]
      unfold N25_2Pin.canon
      push_cast
      ring_nf
    have halq : (q.1.addIndex n).aligned p q.2.rep := by
      rw [hrep]
      have hf := (N24_5Ray.atTip_of_generated hgood.1 0).1
      have h0 : (q.1.addIndex 0).aligned p (F y) := by
        rw [N27_1.planeRay_addIndex_zero]
        exact hay
      have := N29_1.aligned_add_int (p := p) hf h0 n
      rwa [zero_add] at this
    have hJq : Jx q = n := by
      simp only [hJx, dif_pos hGy]
      exact hJ'al (⟨q.1, _⟩, q.2.rep) n halq
    have hΦI : Φ m q = I (y, n + m) := by
      have h1 : N20_0.planeContinuous q.1 = q.1 := if_pos hgood.2
      have h2 : shift q.2.rep ((m : ℝ) * p.r) = shift (F y) (((n + m : ℤ) : ℝ) * p.r) := by
        rw [hrep, N25_2Pin.shift_shift]
        congr 1
        push_cast
        ring
      show (N22_1.liftRay (N20_0.planeContinuous q.1) (Jx q + m), shift q.2.rep ((m : ℝ) * p.r))
        = (N22_1.liftRay q.1 (n + m), shift (F y) (((n + m : ℤ) : ℝ) * p.r))
      rw [h1, hJq, h2]
    rw [hΦI]
    exact hIy (n + m)
  have hPent : ∀ᵐ ω ∂P, ∀ m : ℤ, Φ m (e ω, reduceField p.r (H ω)) ∉ D0 :=
    ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hQent)
  have hPG : ∀ᵐ ω ∂P, (e ω, reduceField p.r (H ω)) ∈ G' :=
    ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hG'ae)
  filter_upwards [hPent, hPG] with ω hω hGω
  have hgood := hG'good _ hGω
  refine ⟨hgood.1, hgood.2, fun i hi => ?_⟩
  set q : PlaneRay × WPField p.r := (e ω, reduceField p.r (H ω)) with hqd
  set n : ℤ := -⌊(H ω) (unitTest ⊤) / p.r⌋ with hn
  have hrep : q.2.rep = shift (H ω) ((n : ℝ) * p.r) := by
    show (reduceField p.r (H ω)).rep = _
    rw [N25_2Pin.rep_reduce (V := ⊤) ⟨0, trivial⟩ hr, hn]
    unfold N25_2Pin.canon
    push_cast
    ring_nf
  have halq : (q.1.addIndex (i + n)).aligned p q.2.rep := by
    rw [hrep]
    have hf := (N24_5Ray.atTip_of_generated hgood.1 0).1
    exact N29_1.aligned_add_int (p := p) hf hi n
  have hJq : Jx q = i + n := by
    simp only [hJx, dif_pos hGω]
    exact hJ'al (⟨q.1, _⟩, q.2.rep) (i + n) halq
  have hΦq : Φ (-n) q = ((e ω).addIndex i, H ω) := by
    have h1 : N20_0.planeContinuous q.1 = q.1 := if_pos hgood.2
    have h2 : shift q.2.rep (((-n : ℤ) : ℝ) * p.r) = H ω := by
      rw [hrep, N25_2Pin.shift_shift]
      convert N25_2Pin.shift_zero (H ω) using 2
      push_cast
      ring
    show (N22_1.liftRay (N20_0.planeContinuous q.1) (Jx q + -n),
      shift q.2.rep (((-n : ℤ) : ℝ) * p.r)) = _
    rw [h1, hJq, h2, add_neg_cancel_right]
    rfl
  have h := hω (-n)
  rw [hΦq] at h
  by_contra hc
  exact h (subset_toMeasurable _ _ hc)

end IGBlueprint.Lib.N27_5
