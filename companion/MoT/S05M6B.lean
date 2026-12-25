import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.S76WeldingData
import MoT.S03F1A
import MoT.SrfBase

/-!
# 5.M6, part B: joint measurability of the pullback, fixed and random windows

A random window is exhausted by finite unions of rational disks (`oWin s`), of which there are countably
many. On the event that a given one is used, the windows are fixed, and the library fact
`N29_2.measurable_pullAdd_chartFamily` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M6

open IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N21_2Fin

variable {Ω : Type} [MeasurableSpace Ω]

theorem measurable_deriv {V : Window} {F : Ω → ℂ → ℂ} (hd : ∀ ω, DifferentiableOn ℂ (F ω) (points V))
    (hF : ∀ z ∈ points V, Measurable fun ω => F ω z) {z : ℂ} (hz : z ∈ points V) :
    Measurable fun ω => deriv (F ω) z := by
  have hb : ∀ w, Measurable fun ω => (points V).indicator (F ω) w := fun w => by
    by_cases hw : w ∈ points V
    · simpa only [indicator_of_mem hw] using hF w hw
    · simpa only [indicator_of_notMem hw] using measurable_const
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun ω =>
    (n : ℂ) * ((points V).indicator (F ω) (z + (n : ℂ)⁻¹) - (points V).indicator (F ω) z))
    (fun n => measurable_const.mul ((hb _).sub (hb _))) (tendsto_pi_nhds.2 fun ω => ?_)
  have h1 : HasDerivAt ((points V).indicator (F ω)) (deriv (F ω) z) z :=
    (((hd ω).differentiableAt (V.isOpen.mem_nhds hz)).hasDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (V.isOpen.mem_nhds hz) fun w hw => indicator_of_mem hw _)
  have hn : Tendsto (fun n : ℕ => ‖(n : ℂ)‖) atTop atTop := by
    simpa only [Complex.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [smul_eq_mul] using h1.hasFDerivAt.lim (1 : ℂ) hn

/-- Fixed windows. -/
theorem meas_family (γ : ℝ) {U V : Window} {F : Ω → ℂ → ℂ}
    (hc : ∀ ω, Conf (F ω) V U) (hF : ∀ z ∈ points V, Measurable fun ω => F ω z) :
    Measurable fun q : Fld U × Ω => chg γ V (F q.2) q.1 :=
  Lib.N29_2.measurable_pullAdd_chartFamily F (fun ω => corr γ (F ω)) (fun ω => (hc ω).diff)
    (fun ω => (hc ω).inj) (fun ω => (hc ω).maps) hF (fun ω => (hc ω).corr_cont γ) fun _ hz =>
    measurable_const.mul (Real.measurable_log.comp (measurable_deriv (fun ω => (hc ω).diff) hF hz).norm)

/-- A function is measurable if it is so on each event of a countable cover. -/
theorem meas_cover {ι β : Type*} [Countable ι] [MeasurableSpace β] {f : Ω → β} {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (hc : ∀ ω, ∃ i, ω ∈ A i)
    (hf : ∀ i, Measurable fun ω : A i => f ω) : Measurable f := by
  intro s hs
  have e : f ⁻¹' s = ⋃ i, (Subtype.val '' ((fun ω : A i => f ω) ⁻¹' s)) := by
    ext ω
    simp only [mem_iUnion, mem_image, mem_preimage, Subtype.exists, exists_and_left, exists_prop,
      exists_eq_right_right]
    exact ⟨fun h => ⟨h, hc ω⟩, fun h => h.1⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => (hA i).subtype_image (hf i hs)

/-- Rational approximation of a compact set in an open set. -/
theorem exists_two {V : Window} {C : Set ℂ} (hC : IsCompact C) (hCV : C ⊆ points V) :
    ∃ t s : Finset ℕ, C ⊆ kSet t ∧ kSet t ⊆ oSet s ∧ kSet s ⊆ points V := by
  obtain ⟨n, hn⟩ := exists_sn hC hCV
  obtain ⟨m, hm⟩ := exists_sn (isCompact_kSet (sn V n)) (kSet_sn_subset V n)
  exact ⟨sn V n, sn V m, hn.trans (oSet_subset_kSet _), hm, kSet_sn_subset V m⟩

theorem meas_supp {U : Window} {T : Ω → Test U} (hT : ∀ z, Measurable fun ω => T ω z) {K : Set ℂ}
    (hK : IsClosed K) : MeasurableSet {ω | tsupport (T ω : ℂ → ℝ) ⊆ K} := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℂ
  have hset : {ω | tsupport (T ω : ℂ → ℝ) ⊆ K} = ⋂ n : ℕ, {ω | d n ∉ K → T ω (d n) = 0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hv n hn => image_eq_zero_of_notMem_tsupport fun h => hn (hv h), fun hz => ?_⟩
    refine closure_minimal (fun z hz' => ?_) hK
    by_contra hn
    have ho : IsOpen (Kᶜ ∩ (T ω : ℂ → ℝ) ⁻¹' {0}ᶜ) :=
      hK.isOpen_compl.inter (isClosed_singleton.isOpen_compl.preimage (T ω).continuous)
    obtain ⟨n, hnK, hnφ⟩ := hd.exists_mem_open ho ⟨z, hn, hz'⟩
    exact hnφ (hz n hnK)
  rw [hset]
  refine MeasurableSet.iInter fun n => ?_
  by_cases hn : d n ∈ K
  · simp [hn]
  · simpa [hn] using measurableSet_eq_fun (hT (d n)) measurable_const

/-- The restriction of a random patch to a fixed finite union of disks. -/
theorem meas_pr {q : Ω → Patch} (hq : Measurable q) (s : Finset ℕ) :
    Measurable fun ω => pr (q ω).dom (q ω).h s :=
  (measurable_pi_apply s).comp (measurable_snd.comp (measurable_pcode.comp hq))

theorem pr_eval {V : Window} (h : Fld V) {s : Finset ℕ} (hs : kSet s ⊆ points V) {φ : Test V}
    {ψ : Test (oWin s)} (e : ∀ z, φ z = ψ z) : pr V h s ψ = h φ := by
  rw [pr, ite_eq_left hs, Lib.N2_3R.restrictField_apply ((oSet_subset_kSet s).trans hs)]
  congr 1
  ext z
  rw [asTest_val ψ (ψ.tsupport_subset.trans ((oSet_subset_kSet s).trans hs)), e z]

/-- A random field on a random window may be read by a random test. -/
theorem meas_eval {q : Ω → Patch} (hq : Measurable q) {T : Ω → PlaneTest}
    (hT : ∀ z, Measurable fun ω => T ω z) (hs : ∀ ω, tsupport (T ω) ⊆ points (q ω).dom) :
    Measurable fun ω => (q ω).h (asTest (q ω).dom (T ω)) := by
  let A : Finset ℕ × Finset ℕ → Set Ω := fun i =>
    {ω | tsupport (T ω) ⊆ kSet i.1} ∩ {ω | kSet i.1 ⊆ oSet i.2 ∧ kSet i.2 ⊆ points (q ω).dom}
  have hA : ∀ i, MeasurableSet (A i) := fun i =>
    (meas_supp hT (isCompact_kSet i.1).isClosed).inter ((MeasurableSet.const _).inter
      ((measurable_patch_dom.comp hq) (measurableSet_subset_window (isCompact_kSet i.2))))
  refine meas_cover hA (fun ω => ?_) fun i => ?_
  · obtain ⟨t, s, h1, h2, h3⟩ := exists_two (T ω).hasCompactSupport.isCompact (hs ω)
    exact ⟨(t, s), h1, h2, h3⟩
  · have h1 : ∀ ω : A i, tsupport (T ω) ⊆ points (oWin i.2) := fun ω => ω.2.1.trans ω.2.2.1
    have h2 := (Lib.N29_2.measurable_pairing_of_testEval (U := oWin i.2)
      (fun ω : A i => asTest (oWin i.2) (T ω)) fun z => by
        simp only [asTest_val _ (h1 _)]
        exact (hT z).comp measurable_subtype_coe).comp
      (((meas_pr hq i.2).comp measurable_subtype_coe).prodMk measurable_id)
    have e : (fun ω : A i => (q ω).h (asTest (q ω).dom (T ω))) =
        fun ω : A i => pr (q ω).dom (q ω).h i.2 (asTest (oWin i.2) (T ω)) := by
      funext ω
      exact (pr_eval _ ω.2.2.2 fun z => by rw [asTest_val _ (hs _), asTest_val _ (h1 _)]).symm
    rw [e]; exact h2

/-- The pullback on a random window, read on a smaller window `oWin s` whose image lies in `oWin t`. -/
theorem chg_small (γ : ℝ) {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (h : Fld U) {s t : Finset ℕ}
    (hs : kSet s ⊆ points V) (ht : kSet t ⊆ points U) (hst : MapsTo f (points (oWin s)) (points (oWin t)))
    {φ : Test V} {ψ : Test (oWin s)} (e : ∀ z, φ z = ψ z) :
    chg γ V f h φ = chg γ (oWin s) f (pr U h t) ψ := by
  have hsV : points (oWin s) ⊆ points V := (oSet_subset_kSet s).trans hs
  have hg : Conf f (oWin s) (oWin t) := ⟨hf.diff.mono hsV, hf.inj.mono hsV, hst⟩
  obtain ⟨χ, hχ, -⟩ := exists_push hg.diff hg.inj hg.maps ψ
  obtain ⟨χ', hχ', -⟩ := exists_push hf.diff hf.inj hf.maps φ
  have h1 : IsPush f V φ χ := by
    refine ⟨fun y hy => hχ.off y fun h => hy (image_mono hsV h), fun z hz => ?_⟩
    by_cases hz' : z ∈ points (oWin s)
    · rw [hχ.val z hz', e z]
    · have h0 : φ z = 0 := by rw [e z]; exact S03F1.test_off ψ hz'
      rw [h0, hχ.off (f z) fun ⟨w, hw, hw'⟩ => hz' (hf.inj (hsV hw) hz hw' ▸ hw), zero_mul]
  have h2 := h1.unique hf.diff hf.inj hχ'
  unfold chg
  rw [hχ'.apply hf.diff hf.inj hf.maps (hf.corr_cont γ), hχ.apply hg.diff hg.inj hg.maps (hg.corr_cont γ),
    pr_eval h ht fun z => (congrFun h2 z).symm]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [e z])

/-- Random windows. -/
theorem meas_patch (γ : ℝ) {p : Ω → Patch} {V : Ω → Window} {F : Ω → ℂ → ℂ}
    (hp : Measurable p) (hV : Measurable V) (hc : ∀ ω, Conf (F ω) (V ω) (p ω).dom)
    (hF : ∀ z, Measurable fun ω => (points (V ω)).indicator (F ω) z) :
    Measurable fun ω => (⟨V ω, chg γ (V ω) (F ω) (p ω).h⟩ : Patch) := by
  refine measurable_patch_iff.2 ⟨hV, fun φ => ?_⟩
  have hd : ∀ s : Finset ℕ, ∃ D ⊆ kSet s, D.Countable ∧ kSet s ⊆ closure D := fun s =>
    (TopologicalSpace.IsSeparable.of_separableSpace (kSet s)).exists_countable_dense_subset
  choose D hDs hDc hD using hd
  let S : Set Ω := {ω | tsupport φ ⊆ points (V ω)}
  have hS : MeasurableSet S := hV (measurableSet_subset_window φ.hasCompactSupport.isCompact)
  let A : Option (Finset ℕ × Finset ℕ × Finset ℕ) → Set Ω := fun i => i.elim Sᶜ fun i =>
    {ω | tsupport φ ⊆ oSet i.1 ∧ kSet i.1 ⊆ points (V ω)} ∩
      ({ω | kSet i.2.1 ⊆ oSet i.2.2 ∧ kSet i.2.2 ⊆ points (p ω).dom} ∩
        ⋂ z ∈ D i.1, {ω | (points (V ω)).indicator (F ω) z ∈ kSet i.2.1})
  have hA : ∀ i, MeasurableSet (A i) := by
    rintro (_ | i)
    · exact hS.compl
    · exact ((MeasurableSet.const _).inter (hV (measurableSet_subset_window (isCompact_kSet _)))).inter
        (((MeasurableSet.const _).inter
          ((measurable_patch_dom.comp hp) (measurableSet_subset_window (isCompact_kSet _)))).inter
          (MeasurableSet.biInter (hDc _) fun z _ => hF z (isCompact_kSet _).isClosed.measurableSet))
  refine meas_cover hA (fun ω => ?_) ?_
  · by_cases hω : ω ∈ S
    · obtain ⟨n, hn⟩ := exists_sn φ.hasCompactSupport.isCompact hω
      have h1 := kSet_sn_subset (V ω) n
      obtain ⟨t, t', h2, h3, h4⟩ := exists_two
        ((isCompact_kSet (sn (V ω) n)).image_of_continuousOn ((hc ω).diff.continuousOn.mono h1))
        ((hc ω).maps.mono_left h1).image_subset
      refine ⟨some (sn (V ω) n, t, t'), ⟨hn, h1⟩, ⟨h3, h4⟩, mem_iInter₂.2 fun z hz => ?_⟩
      show (points (V ω)).indicator (F ω) z ∈ kSet t
      rw [indicator_of_mem (h1 (hDs _ hz))]
      exact h2 (mem_image_of_mem _ (hDs _ hz))
    · exact ⟨none, hω⟩
  · rintro (_ | i)
    · have e : (fun ω : A none => (⟨V ω, chg γ (V ω) (F ω) (p ω).h⟩ : Patch).read φ) = fun _ => 0 := by
        funext ω
        exact ite_eq_right ω.2
      rw [e]; exact measurable_const
    · have hsV : ∀ ω : A (some i), kSet i.1 ⊆ points (V ω) := fun ω => ω.2.1.2
      have hm : ∀ ω : A (some i), MapsTo (F ω) (points (oWin i.1)) (points (oWin i.2.2)) := by
        intro ω z hz
        refine ω.2.2.1.1 ?_
        have h1 : MapsTo (F ω) (D i.1) (kSet i.2.1) := fun w hw => by
          have := mem_iInter₂.1 ω.2.2.2 w hw
          simpa only [mem_ofPred_eq, indicator_of_mem (hsV ω (hDs _ hw))] using this
        have h2 : closure (D i.1) ⊆ kSet i.1 := closure_minimal (hDs _) (isCompact_kSet _).isClosed
        have h3 := h1.closure_of_continuousOn ((hc ω).diff.continuousOn.mono (h2.trans (hsV ω)))
        rw [(isCompact_kSet i.2.1).isClosed.closure_eq] at h3
        exact h3 (hD _ (oSet_subset_kSet _ hz))
      have hco : ∀ ω : A (some i), Conf (F ω) (oWin i.1) (oWin i.2.2) := fun ω =>
        ⟨(hc ω).diff.mono ((oSet_subset_kSet _).trans (hsV ω)),
          (hc ω).inj.mono ((oSet_subset_kSet _).trans (hsV ω)), hm ω⟩
      have h1 := (meas_family γ (F := fun ω : A (some i) => F ω) hco fun z hz => by
        have h2 := (hF z).comp (measurable_subtype_coe (p := (· ∈ A (some i))))
        refine (congrArg Measurable (funext fun ω => ?_)).mp h2
        exact indicator_of_mem (hsV ω (oSet_subset_kSet _ hz)) _).comp
        (((meas_pr hp i.2.2).comp measurable_subtype_coe).prodMk measurable_id)
      have h3 := (LQGMetric.measurable_distOn_apply (asTest (oWin i.1) φ)).comp h1
      refine (congrArg Measurable (funext fun ω => ?_)).mp h3
      have h4 : tsupport φ ⊆ points (V ω) := (ω.2.1.1.trans (oSet_subset_kSet _)).trans (hsV ω)
      show chg γ (oWin i.1) (F ω) (pr (p ω).dom (p ω).h i.2.2) (asTest (oWin i.1) φ) = Patch.read _ φ
      refine Eq.trans ?_ (ite_eq_left h4).symm
      exact (chg_small γ (hc ω) (p ω).h (hsV ω) ω.2.2.1.2 (hm ω) fun z => by
        rw [asTest_val φ h4, asTest_val (U := oWin i.1) φ ω.2.1.1]).symm

end MoT.S05M6
