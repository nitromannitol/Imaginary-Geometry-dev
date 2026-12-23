import IGBlueprint.Lib.N78_SexOpgPai
import IGBlueprint.Lib.N78_SexOpn

/-!
# 78.1, `OpenPointStep` without 77.1

`openPointStep_generic`: at a capacity `s` where the tip of the first path is visited once, the point where the banks of the stub meet is a measurable
function of the first path, which visits it exactly two times. The conclusion has the words of `N78_SexFin.OpenPointStep`. Nothing is assumed about the
law of the pair beyond `OrderedResampling`: `N78_SexOpg.not_after`, for the pair and for its reversal, replaces the law of one ray.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_SexOpg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_5RayMeas IGBlueprint.Lib.N78_SexFin IGBlueprint.Lib.N78_CrossPath
open IGBlueprint.Lib.N78_SexOpn

variable {g : ℝ → ℂ} {c : ℝ ≃o ℝ} {s u v : ℝ}

/-- **Exactly two visits**: `N78_SexOpn.visits_two` where only visits after the time `t`, not at `t`, are excluded. Here `fr` is the reversed path and `φ` the change of the times. -/
theorem visits_two_of {f fr : C(ℝ, ℂ)} (hg : Cuts g) (hf : ∀ t, f t = Complex.exp (g (c t))) (ht : Tendsto f atTop (Bornology.cobounded ℂ))
    {φ : ℝ → ℝ} (hφ : StrictAnti φ) (hon : Function.Surjective φ) (hr : ∀ a b, fr (φ a) = fr (φ b) ↔ f a = f b) (hr0 : ∀ a, fr a ≠ 0)
    (hv : IsGreatest (N78_SexOpn.win (Iio s) f) v) (hu : IsGreatest {r | r < v ∧ f r = f v} u)
    (hs : ∀ w ≥ s, f w ≠ f v)
    (h2 : ∀ q t : ℚ, firstRep q t fr ≠ 0 → ∀ w > (t : ℝ), fr w ≠ firstRep q t fr) {w : ℝ} (hw : f w = f v) : w = u ∨ w = v := by
  by_contra! hno
  rcases lt_or_gt_of_ne hno.1 with h | h
  · obtain ⟨u', hu', hiso⟩ := no_later_contact hg hf ht hv hu hs
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (hφ h)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (hφ hu')
    have hle : IsLeast (N78_SexOpn.win (Ioo (q : ℝ) t) fr) (φ u) := by
      refine ⟨⟨⟨hq2, ht1⟩, φ v, hφ hu.1.1, (hr v u).2 hu.1.2.symm⟩, ?_⟩
      rintro x ⟨hx, x₀, hx0, he⟩
      by_contra! hlt
      obtain ⟨y, rfl⟩ := hon x
      obtain ⟨y', rfl⟩ := hon x₀
      exact hiso y ⟨hφ.lt_iff_gt.1 hlt, hφ.lt_iff_gt.1 (hq1.trans hx.1)⟩ y' (hφ.lt_iff_gt.1 hx0) ((hr _ _).1 he)
    refine h2 q t (by rw [firstRep_eq hle]; exact hr0 _) (φ w) ht2 ?_
    rw [firstRep_eq hle]
    exact (hr w u).2 (hw.trans hu.1.2.symm)
  · rcases lt_or_gt_of_ne hno.2 with h' | h'
    · exact absurd (hu.2 ⟨h', hw⟩) (not_le.2 h)
    · rcases lt_or_ge w s with h3 | h3
      · exact absurd (hv.2 ⟨h3, v, h', hw.symm⟩) (not_le.2 h')
      · exact hs w h3 hw

/-- **One path** (`N78_SexOpn.open_point`, with only the visits after `s` and `t` excluded). The point of the last repeat before `s` is visited exactly two times, and there the banks of the stub meet. -/
theorem open_point_of {A : Curve} (hA : Lined A) (hA' : Lined (invertedReverse A)) {s : ℝ} (hs : singleTip A s)
    (h1 : lastRep s (rayη A) ≠ 0 → ∀ w > s, rayη A w ≠ lastRep s (rayη A))
    (h2 : ∀ q t : ℚ, firstRep q t (rayη (invertedReverse A)) ≠ 0 →
      ∀ w > (t : ℝ), rayη (invertedReverse A) w ≠ firstRep q t (rayη (invertedReverse A))) :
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
      have : ¬ (N78_SexOpn.win (Iio s) (rayη A)).Nonempty := by
        rintro ⟨x, hx, hr⟩
        rw [hη] at hr
        exact (hR ▸ (⟨hx, hr⟩ : x ∈ {v | v < s ∧ ∃ u < v, e.η u = e.η v}) : x ∈ (∅ : Set ℝ))
      exact ite_eq_right fun h => this h.1
    rw [h0]
    exact ⟨Or.inl rfl, fun I hI => (hforce I hI).trans (inv_of_full hg hfull)⟩
  · have hv' : IsGreatest (N78_SexOpn.win (Iio s) (rayη A)) v := by rw [hη]; exact hv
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
    have hs' : ∀ w ≥ s, rayη A w ≠ rayη A v := fun w hw k => by
      rcases (ge_iff_le.1 hw).lt_or_eq with h3 | rfl
      · exact h1 (by rw [hl]; exact hne v) w h3 (by rw [k, lastRep_eq hv'])
      · rw [hη] at k; exact (honce v k.symm).not_lt hv.1.1
    have htwo : ∀ w, e.η w = e.η v → w = u ∨ w = v := fun w hw =>
      visits_two_of hc (by rw [hη]; exact hf) (by rw [hη]; exact ht) hφ hon hr
        (fun a => by rw [hη', hf']; exact Complex.exp_ne_zero _) hv' hu' hs' h2 (by rw [hη]; exact hw)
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

/-- **No visit after `t` of a picked point.** -/
theorem pick_not_after {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {J : Set ℝ} (t : ℝ)
    (hJ : ∀ x ∈ J, x < t) (T : Set ℝ → ℝ) (hΦ : ∀ μ : Measure C(ℝ, ℂ), IsFiniteMeasure μ → AEMeasurable (pick J t T) μ) :
    ∀ᵐ x ∂P, pick J t T (rayη x.1) ≠ 0 → ∀ u > t, rayη x.1 u ≠ pick J t T (rayη x.1) :=
  not_after hp hP t hΦ (fun f => pick_stop hJ T f) fun f => pick_old t T f

/-- **`OpenPointStep` at one capacity**, without node 77.1. -/
theorem openPointStep_generic {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) (s : ℝ)
    (hs : ∀ᵐ x ∂P, singleTip x.1 s) : ∃ Z : Curve → Sph, AEMeasurable Z (P.map Prod.fst) ∧
      ∀ᵐ x ∂P, Double x.1 (Z x.1) ∧ ∀ I : AnnularCut, CutOf I x.1 s → startPt I true = Z x.1 := by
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
  have h1 := pick_not_after hp hP s (J := Iio s) (fun x hx => hx) sSup fun μ _ => aem_last s
  have h2 : ∀ᵐ x ∂P, ∀ q t : ℚ, firstRep q t (rayη (invertedReverse x.1)) ≠ 0 →
      ∀ w > (t : ℝ), rayη (invertedReverse x.1) w ≠ firstRep q t (rayη (invertedReverse x.1)) :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun t => ae_of_ae_map meas_dir.aemeasurable
      (pick_not_after (good_swap hp) hrev (t : ℝ) (J := Ioo (q : ℝ) t) (fun x hx => hx.2) sInf fun μ _ => aem_first q t)
  filter_upwards [hL, hL', hs, h1, h2] with x a1 a2 a3 a4 a5
  exact open_point_of a1 a2 a3 a4 a5

end IGBlueprint.Lib.N78_SexOpg
