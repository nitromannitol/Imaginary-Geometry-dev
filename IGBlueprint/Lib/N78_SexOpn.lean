import IGBlueprint.Lib.N78_SexFinDefs
import IGBlueprint.Lib.N78_SexOpnFrc
import IGBlueprint.Lib.N78_SexOpnTrf
import IGBlueprint.Lib.N78_SexOpnIso
import IGBlueprint.Lib.N81_2FinTrmA
import IGBlueprint.Lib.N77_5RayOuter

/-!
# 78.1, `OpenPointStep`

The point where the banks of the stub meet is the point of the last repeat before the time of the stub, or `0` if there is none
(`force_read`, `banksAt`). It is a universally measurable function of the first path (`aem_last`), and the path visits it exactly two times
(`visits_two`, with `ae_not_back` for the path and for its reversal). The law of the pair is read from node 77.1, whose words are a hypothesis.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_SexOpn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_5RayMeas IGBlueprint.Lib.N78_SexFin IGBlueprint.Lib.N78_CrossPath

/-- If the ray has no repeat, both banks start at the origin. -/
theorem inv_of_full {e : PlaneRay} (hg : e.generated) {s : ℝ} (h : ∀ side, e.outerArc s side = e.prefixTo s) :
    e.inv s (cpt (e.v s)) = pt 0 := by
  have h1 := start_prefix hg s
  rw [← h Side.left, N29_6Fin.outerArc_eq, IGBlueprint.P34.start_ofFun (N29_6Fin.continuous_face hg s _).continuousOn, N29_6Fin.face_zero] at h1
  exact h1

/-- The change of the times between a path and its reversal. -/
theorem exists_flip {A : Curve} {e e' : PlaneRay} {κ κ' : ℝ → ℝ} (hκ : Kap e κ) (hκ' : Kap e' κ') (he : e.path = A)
    (he' : e'.path = invertedReverse A) : ∃ φ : ℝ → ℝ, StrictAnti φ ∧ Function.Surjective φ ∧
      ∀ t, pt (e'.η (φ t)) = invert (pt (e.η t)) := by
  subst he
  have hne : e.path.start ≠ e.path.finish := by
    change e.path.run 0 ≠ e.path.run 1
    rw [hκ.run0, hκ.run1]; exact OnePoint.coe_ne_infty _
  obtain ⟨E, hE⟩ := invertedReverse_run hne
  let y : ℝ → unitInterval := fun t => ⟨1 - κ t, by linarith [(hκ.mem t).2], by linarith [(hκ.mem t).1]⟩
  have hy : StrictAnti y := fun a b hab => Subtype.mk_lt_mk.2 (by linarith [hκ.mono hab])
  have hE0 : E 0 = 0 := E.map_bot
  have hE1 : E 1 = 1 := E.map_top
  have hin (t : ℝ) : ((E (y t) : unitInterval) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · have : E 0 < E (y t) := E.lt_iff_lt.2 (Subtype.mk_lt_mk.2 (by linarith [(hκ.mem t).2]))
      rw [hE0] at this; exact this
    · have : E (y t) < E 1 := E.lt_iff_lt.2 (Subtype.mk_lt_mk.2 (by linarith [(hκ.mem t).1]))
      rw [hE1] at this; exact this
  choose φ hφ using fun t => hκ'.onto _ (hin t)
  refine ⟨φ, fun a b hab => hκ'.mono.lt_iff_lt.1 ?_, fun r => ?_, fun t => ?_⟩
  · rw [hφ, hφ]; exact E.lt_iff_lt.2 (hy hab)
  · set z : unitInterval := ⟨κ' r, (hκ'.mem r).1.le, (hκ'.mem r).2.le⟩ with hz
    have hz0 : (0 : unitInterval) < z := (hκ'.mem r).1
    have hz1 : z < (1 : unitInterval) := (hκ'.mem r).2
    have h0 : (0 : unitInterval) < E.symm z := by
      rw [← E.lt_iff_lt, hE0, E.apply_symm_apply]; exact hz0
    have h1 : E.symm z < (1 : unitInterval) := by
      rw [← E.lt_iff_lt, hE1, E.apply_symm_apply]; exact hz1
    have h0' : (0 : ℝ) < E.symm z := h0
    have h1' : (E.symm z : ℝ) < 1 := h1
    obtain ⟨t, ht⟩ := hκ.onto (1 - (E.symm z : ℝ)) ⟨by linarith, by linarith⟩
    refine ⟨t, hκ'.mono.injective ?_⟩
    have : y t = E.symm z := Subtype.ext (by change 1 - κ t = _; rw [ht]; ring)
    rw [hφ, this, E.apply_symm_apply]
  · have h1 := hE (y t)
    rw [← hφ t, ← he', hκ'.run] at h1
    rw [h1]
    change invert (e.path.run (1 - (1 - κ t))) = _
    rw [sub_sub_cancel, hκ.run]

/-- **One path.** The point of the last repeat before `s` is visited exactly two times, and there the banks of the stub meet. -/
theorem open_point {A : Curve} (hA : Lined A) (hA' : Lined (invertedReverse A)) {s : ℝ} (hs : singleTip A s)
    (h1 : rayη A ∉ Back (lastRep s) s) (h2 : ∀ q t : ℚ, rayη (invertedReverse A) ∉ Back (firstRep q t) t) :
    Double A (pt (lastRep s (rayη A))) ∧ ∀ I : AnnularCut, CutOf I A s → startPt I true = pt (lastRep s (rayη A)) := by
  obtain ⟨g, c, κ, hc, hg, ht, hp, hb, hκ, hcap, hf⟩ := ray_of_lined hA
  obtain ⟨g', c', κ', -, hg', ht', hp', -, hκ', -, hf'⟩ := ray_of_lined hA'
  have hη : ⇑(rayη A) = (coordinateRay A).η := by have := rayη_path hg ht; rwa [hp] at this
  have hη' : ⇑(rayη (invertedReverse A)) = (coordinateRay (invertedReverse A)).η := by
    have := rayη_path hg' ht'; rwa [hp'] at this
  set e := coordinateRay A with he
  have hrun (t : ℝ) : A.run (κ t) = pt (e.η t) := by have := hκ.run t; rwa [hp] at this
  have hne (t : ℝ) : e.η t ≠ 0 := by rw [hf]; exact Complex.exp_ne_zero _
  -- the tip is visited once
  have honce : ∀ u, e.η u = e.η s → u = s := fun u hu => by
    have h3 : κ u ∈ A.times (pt (e.η s)) := ⟨⟨(hκ.mem u).1.le, (hκ.mem u).2.le⟩, by rw [hrun, hu]⟩
    have h4 : A.times (pt (e.η s)) = {e.capTime A s} := hs
    rw [h4, hcap] at h3
    exact hκ.mono.injective h3
  have hfresh : e.η s ∉ e.η '' Iio s := fun ⟨u, hu, h⟩ => (mem_Iio.1 hu).ne (honce u h)
  have hbank := hb s hs
  have hforce (I : AnnularCut) (hI : CutOf I A s) : startPt I true = e.inv s (cpt (e.v s)) := by
    have h3 := force_read (I := I) hI.marked hI.marks (e := e) hg (by rw [hI.stub, hI.time]; rfl) (by rw [hI.time]; exact hbank)
      (hne _) (by rw [hI.time]; exact hfresh)
    rw [hI.time] at h3
    exact h3
  rcases hbank.2 with ⟨hR, hfull⟩ | ⟨v, u, side, hv, hu, hi, -, -⟩
  · have h0 : lastRep s (rayη A) = 0 := by
      have : ¬ (win (Iio s) (rayη A)).Nonempty := by
        rintro ⟨x, hx, hr⟩
        rw [hη] at hr
        exact (hR ▸ (⟨hx, hr⟩ : x ∈ {v | v < s ∧ ∃ u < v, e.η u = e.η v}) : x ∈ (∅ : Set ℝ))
      exact ite_eq_right fun h => this h.1
    rw [h0]
    exact ⟨Or.inl rfl, fun I hI => (hforce I hI).trans (inv_of_full hg hfull)⟩
  · have hv' : IsGreatest (win (Iio s) (rayη A)) v := by rw [hη]; exact hv
    have hu' : IsGreatest {r | r < v ∧ rayη A r = rayη A v} u := by rw [hη]; exact hu
    have hl : lastRep s (rayη A) = e.η v := by rw [lastRep_eq hv', hη]
    obtain ⟨φ, hφ, hon, hflip⟩ := exists_flip hκ hκ' hp hp'
    have hr (a b : ℝ) : rayη (invertedReverse A) (φ a) = rayη (invertedReverse A) (φ b) ↔ rayη A a = rayη A b := by
      rw [hη, hη']
      constructor
      · intro h
        have h3 : invert (pt (e.η a)) = invert (pt (e.η b)) := by rw [← hflip, ← hflip, h]
        exact OnePoint.coe_injective ((Function.LeftInverse.injective invert_invert) h3)
      · intro h
        exact OnePoint.coe_injective ((hflip a).trans ((congrArg (fun z => invert (pt z)) h).trans (hflip b).symm))
    have htwo : ∀ w, e.η w = e.η v → w = u ∨ w = v := fun w hw =>
      visits_two hc (by rw [hη]; exact hf) (by rw [hη]; exact ht) hφ hon hr
        (fun a => by rw [hη', hf']; exact Complex.exp_ne_zero _) hv' hu' h1 h2 (by rw [hη]; exact hw)
    rw [hl]
    refine ⟨Or.inr ⟨_, hne v, rfl, κ u, κ v, hκ.mono hu.1.1, ?_⟩, fun I hI => ?_⟩
    · ext x
      constructor
      · rintro ⟨hx, hxv⟩
        have hx0 : x ≠ 0 := by
          rintro rfl
          have := hκ.run0
          rw [hp, hxv] at this
          exact hne v (OnePoint.coe_injective this)
        have hx1 : x ≠ 1 := by
          rintro rfl
          have := hκ.run1
          rw [hp, hxv] at this
          exact OnePoint.coe_ne_infty _ this
        obtain ⟨w, rfl⟩ := hκ.onto x ⟨lt_of_le_of_ne hx.1 hx0.symm, lt_of_le_of_ne hx.2 hx1⟩
        rw [hrun] at hxv
        rcases htwo w (OnePoint.coe_injective hxv) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨(hκ.mem u).1.le, (hκ.mem u).2.le⟩, by rw [hrun, hu.1.2]⟩
        · exact ⟨⟨(hκ.mem _).1.le, (hκ.mem _).2.le⟩, hrun _⟩
    · rw [hforce I hI, hi, hu.1.2]

/-- **`OpenPointStep`**, from the words of node 77.1. -/
theorem openPointStep_of (h771 : ∀ p : PairParameters, p.good → ProbKernelOn univ (canonicalPair p) ∧
    ∀ P : Measure DirectedPair, OrderedResampling p P ↔
      ∃! η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p)) : OpenPointStep := by
  intro p P hp hP s
  have hP' : OrderedResampling' p P := hP
  have hProb := hP'.1
  have hrev : OrderedResampling p.swap (P.map directedReverse) := resampling_rev hp hP'
  refine ⟨fun A => pt (lastRep s (rayη A)), ?_, ?_⟩
  · have h1 : AEMeasurable (lastRep s) ((P.map Prod.fst).map rayη) := aem_last s
    exact OnePoint.continuous_coe.measurable.comp_aemeasurable (h1.comp_measurable measurable_rayη)
  have hL : ∀ᵐ x ∂P, Lined x.1 := ae_of_ae_map measurable_fst.aemeasurable (N78_TipSingle.ae_lined hP')
  have hL' : ∀ᵐ x ∂P, Lined (invertedReverse x.1) := by
    have h1 := ae_of_ae_map measurable_fst.aemeasurable (N78_TipSingle.ae_lined (P := P.map directedReverse) hrev)
    exact ae_of_ae_map meas_dir.aemeasurable h1
  have h1 : ∀ᵐ x ∂P, rayη x.1 ∈ (Back (lastRep s) s)ᶜ :=
    ae_ray_fst hp hP (h771 p hp) (fun μ _ => (null_back (aem_last s) s).compl) fun σ hσ hq =>
      ae_not_back σ hσ hq s (fun x hx => hx) sSup fun μ _ => aem_last s
  have h2 : ∀ᵐ x ∂P, ∀ q t : ℚ, rayη (invertedReverse x.1) ∈ (Back (firstRep q t) t)ᶜ :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun t =>
      ae_ray_rev hp hP h771 (fun μ _ => (null_back (aem_first q t) t).compl) fun σ hσ hq =>
        ae_not_back σ hσ hq t (fun x hx => hx.2) sInf fun μ _ => aem_first q t
  filter_upwards [hL, hL', N78_TipSingle.ae_singleTip_fst hp hP (h771 p hp) s, h1, h2] with x a1 a2 a3 a4 a5
  exact open_point a1 a2 a3 a4 a5

end IGBlueprint.Lib.N78_SexOpn
