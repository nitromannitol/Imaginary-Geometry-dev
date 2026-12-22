import IGBlueprint.Lib.N25_6LandKer
import IGBlueprint.Lib.N27_5FinOwn

/-!
# Node 27.6: the conditional law of the maximal ray given its past, for every good seed

`rec_lawG`: one Markov kernel serves all windows of the exhaustion; given almost every past which is
still inside the window `n₀` it satisfies `RLawG`. These are `N25_6Land.level_law` and
`N25_6Land.rec_law` with any good seed below 4 and any proper data; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm Leaves)
open IGBlueprint.Lib.N21_2Fin (GivenL)
open IGBlueprint.Lib.N24_3Fin (hull_trace)
open IGBlueprint.Lib.N27_1Fin (given_congr given_pull given_unique past_absolute fibre_record trace_absolute)
open IGBlueprint.Lib.N25_6Land (exit_of_absolute stop_sub pr measurable_pr recM)
open IGBlueprint.Lib.N27_5Fin (own_law')

/-- The conditional law `κ` of the exit rays and the field given the ray `e` up to the time `s`. -/
structure RLawG (p : Seed) (U : Window) (m : ℂ → ℝ) (κ : Measure (MaxPair U)) (n₀ : ℕ) (s : ℝ) (e : PlaneRay) : Prop where
  prob : IsProbabilityMeasure κ
  geo : ∃ T, s ≤ T ∧ e.geometricTo T
  sub : e.trace s ⊆ points U
  X : e.X s ∈ Ioo 0 (2 * π)
  fine : ∀ᵐ x ∂κ, Fine U x.1 ∧ (x.1 n₀).absolute s = e.absolute s ∧
    s < Ray.endTime U x.1 n₀
  tests : ∀ i ≥ n₀, ∀ (o : Opening) (N : Nest), o.a = e.lifted p.ρ s → o.usable N →
    o.word.ready → o.unforced → MapsTo (localCoord (e.inv s) ∘ o.f) (closure (points N.outer.inside))
      (points (exhauster U i)) →
    o.tested N p.q (κ.map fun x => o.fromExit N p s (x.1 i, x.2))
  field : ∃ M : Fld U, e.grounded p m s M ∧
    ∀ (W : Window) (g : ℂ → ℝ), points W = points U \ e.trace s →
      LocallyIntegrableOn g (points W) →
      (∀ φ : Test U, tsupport φ ⊆ points W → M φ = ∫ z, g z * φ z) →
      κ.map (fun x' => restrictField W x'.2) = gffLaw W g

/-- What is used of the exit law at one level. -/
theorem level_lawG {p : Seed} (hp : p.good) {U V O : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U)
    (h0 : (0 : ℂ) ∈ points O) (hOV : points O ⊆ points V) (s : ℝ) :
    let J := exitJoint p m V U
    (∀ᵐ x ∂J, Adm p V x.1 ∧ (s ≤ x.1.exitTime V → x.1.X s ∈ Ioo 0 (2 * π))) ∧
    ∃ K, Given J (recT O s) id K ∧
      (∀ᵐ x ∂J, ∀ (o : Opening) (N : Nest), o.a = (recT O s x).2.lifted p.ρ (recT O s x).1 →
          o.usable N → o.unforced →
          MapsTo (localCoord ((recT O s x).2.inv (recT O s x).1) ∘ o.f) (closure (points N.outer.inside)) (points V) →
          o.tested N p.q ((K (recT O s x)).map (o.fromExit N p (recT O s x).1))) ∧
      ∀ᵐ x ∂J, ∃ M : Fld U, x.1.grounded p m (capT O s x.1) M ∧
        ∀ (W : Window) (g : ℂ → ℝ), points W = points U \ x.1.trace (capT O s x.1) →
          LocallyIntegrableOn g (points W) →
          (∀ φ : Test U, tsupport φ ⊆ points W → M φ = ∫ z, g z * φ z) →
          (K (recT O s x)).map (fun x' => restrictField W x'.2) = gffLaw W g := by
  intro J
  have hQ := N22_1Fin.uniqueExit _ hp _ _ hU V hV
  obtain ⟨hprob, hJ, -, hadm, -⟩ := own_law' hp hU hV s
  have hstop : exitStop V J (capT O s) := stop_sub (hadm.mono fun x h => h.1) h0 hOV s
  obtain ⟨K, hK, hR⟩ := (N25_6Fin.interiorTests N22_1Fin.n22_1_of hp.1).2 U V _ hU hV _ hp rfl _ hstop
  refine ⟨hadm, K, hK, ?_, ?_⟩
  · have hm : AEMeasurable (recT (U := U) O s) J :=
      N22_1Fin.aemeasurable_record (N22_1Fin.ae_good hJ) hstop.1.1
    exact ae_of_ae_map hm hR
  · obtain ⟨M, hM, hG⟩ := hJ.2.2 _ hstop
    have hne : Nonempty (ExitPair U) := nonempty_of_isProbabilityMeasure J
    have h1 := N27_1Fin.cond_law hU.1.2 hK (h := Prod.snd) (M := M) measurable_snd
      (A := fun x => points U \ x.1.trace (capT O s x.1))
      (by
        filter_upwards [hadm, hstop.2] with x hx hx2
        exact ⟨U.isOpen.sdiff (hull_trace hx.1.2.1.1 hx2).comp.isClosed, sdiff_subset⟩) hG
    filter_upwards [h1, hM] with x a1 a2
    exact ⟨M x, a2, fun W g hW hg hMg => a1 W g hW hg hMg⟩

/-- **The conditional law given the past.** -/
theorem rec_lawG {p : Seed} (hp : p.good) (hq : p.q < 4) {V : Window} {m : ℂ → ℝ} (hU : properData V m) (n₀ : ℕ) (s : ℝ) :
    let P := maximal p V m
    IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, Fine V x.1 ∧ ∀ n, x.1 n ∈ Good) ∧
      AEMeasurable (recM (V := V) n₀ s) P ∧
      ∃ κ : Kernel (ℝ × PlaneRay) (MaxPair V), IsMarkovKernel κ ∧ GivenL P (recM n₀ s) id κ ∧
        ∀ᵐ x ∂P, s < Ray.endTime V x.1 n₀ → RLawG p V m (κ (recM n₀ s x)) n₀ s (x.1 n₀) := by
  intro P
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU
  have hPp : IsProbabilityMeasure P := hE.max.1
  have hPi : ∀ i, P.map (pr i) = exitJoint p m (exhauster V i) V := fun i =>
    (hE.max.2.2 i).2
  have hfine : ∀ᵐ x ∂P, Fine V x.1 ∧ ∀ n, x.1 n ∈ N22_1Fin.Good := by
    have h4 : ∀ᵐ y ∂P, ∀ n, (y.1 n).ordinaryTo (Ray.endTime V y.1 n) := ae_all_iff.2 fun n => by
      have h5 := (N23_1Fin.n23_1 p hp (hq.trans_le (by norm_num))).2.1 _ (exhauster V n) _ hU (hE.ex.1 n).1
      rw [← hPi n] at h5
      exact ae_of_ae_map (measurable_pr n).aemeasurable h5
    have h6 : ∀ᵐ y ∂P, ∀ n, y.1 n ∈ N22_1Fin.Good := ae_all_iff.2 fun n => by
      have h5 := N22_1Fin.ae_good (hE.pres _ (hE.ex.1 n).1)
      rw [← hPi n] at h5
      exact ae_of_ae_map (measurable_pr n).aemeasurable h5
    have h7 : HasLawOn P (fun x : MaxPair V => (x.1, x.2)) (maximal p V m) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    filter_upwards [N25_1Fin.rg_proper hE h7, h4, h6] with x x1 x2 x3
    exact ⟨⟨walks_of_rg x1, x2, x1.ex.2⟩, x3⟩
  have hF : AEMeasurable (recM (V := V) n₀ s) P := by
    have h1 := (own_law' hp hU (hE.ex.1 n₀).1 s).2.2.2.2.1
    rw [← hPi n₀] at h1
    exact h1.comp_measurable (measurable_pr n₀)
  refine ⟨hPp, hfine, hF, ?_⟩
  have hstd : StdAe P := N26_1Fin.stdAe_max (hfine.mono fun x hx => hx.2)
  have hne : Nonempty (MaxPair V) := nonempty_of_isProbabilityMeasure P
  obtain ⟨κ, hκ, hg⟩ := N25_6Fin.exists_kernel hstd hF
  refine ⟨κ, hκ, hg, ?_⟩
  have h0 : ∀ i, (0 : ℂ) ∈ points (exhauster V i) := fun i => (hE.ex.1 i).1.1
  have hlev : ∀ i ≥ n₀, points (exhauster V n₀) ⊆ points (exhauster V i) := fun i hi =>
    N22_1Fin.exhausts_mono hE.ex hi
  have hL := fun i (hi : i ≥ n₀) => level_lawG hp hU (hE.ex.1 i).1 (h0 n₀) (hlev i hi) s
  choose hL1 K hK hK1 hK2 using hL
  have hstdi : ∀ i, StdAe (P.map (pr i)) := fun i => by
    rw [hPi i]; exact N22_1Fin.stdAe_pair (N22_1Fin.ae_good (hE.pres _ (hE.ex.1 i).1))
  have hadm : ∀ᵐ x ∂P, ∀ i, i ≥ n₀ → Adm p (exhauster V i) (x.1 i) ∧
      (s ≤ (x.1 i).exitTime (exhauster V i) → (x.1 i).X s ∈ Ioo 0 (2 * π)) := ae_all_iff.2 fun i => by
    by_cases hi : i ≥ n₀
    · have := hL1 i hi
      rw [← hPi i] at this
      filter_upwards [ae_of_ae_map (measurable_pr i).aemeasurable this] with x hx _ using hx
    · exact ae_of_all _ fun x h => absurd h hi
  -- the pasts agree
  have hsame : ∀ᵐ x ∂P, ∀ i ≥ n₀, recT (exhauster V n₀) s (pr i x) = recM n₀ s x := by
    filter_upwards [hfine, hadm] with x hx hx1 i hi
    have h1 : (x.1 n₀).absolute (Ray.endTime V x.1 n₀) = (x.1 i).absolute (Ray.endTime V x.1 n₀) :=
      past_absolute hx.1.walks hi le_rfl
    have h2 : (x.1 i).exitTime (exhauster V n₀) = (x.1 n₀).exitTime (exhauster V n₀) :=
      exit_of_absolute (hx1 n₀ le_rfl).1.leaves ((hx1 i hi).1.leaves_sub (h0 n₀) (hlev i hi)) h1
    show (min s ((x.1 i).exitTime _), (x.1 i).absolute (min s ((x.1 i).exitTime _))) =
      (min s ((x.1 n₀).exitTime _), (x.1 n₀).absolute (min s ((x.1 n₀).exitTime _)))
    rw [h2]
    exact Prod.ext rfl (past_absolute hx.1.walks hi (min_le_right _ _)).symm
  have hker : ∀ᵐ x ∂P, ∀ i, ∀ hi : i ≥ n₀, K i hi (recM n₀ s x) = (κ (recM n₀ s x)).map (pr i) :=
    ae_all_iff.2 fun i => by
      by_cases hi : i ≥ n₀
      · have h1 := hK i hi
        rw [← hPi i] at h1
        have h2 := given_congr (F' := recM (V := V) n₀ s) (given_pull (measurable_pr i) h1) (by
          filter_upwards [hsame] with x hx using hx i hi)
        have h3 := N29_2.given_comp_output hg.given (measurable_pr i)
        filter_upwards [given_unique h2 h3 (hstdi i)] with x hx _
        exact hx
      · exact ae_of_all _ fun x h => absurd h hi
  have hrec : ∀ᵐ x ∂P, ∀ᵐ x' ∂κ (recM n₀ s x), recM n₀ s x' = recM n₀ s x := fibre_record hF hg (stdAe_rec (by
    refine (ae_map_iff hF (measurable_snd N22_1Fin.measurableSet_good)).2 ?_
    filter_upwards [hfine] with x hx
    exact N22_1Fin.good_absolute (hx.2 n₀) _))
  have hfib := ae_of_ae_map hF (N25_6Fin.fibre' hg (hfine.and hadm))
  have htest : ∀ᵐ x ∂P, ∀ i, ∀ hi : i ≥ n₀, ∀ (o : Opening) (N : Nest),
      o.a = (recM n₀ s x).2.lifted p.ρ (recM n₀ s x).1 → o.usable N → o.unforced →
      MapsTo (localCoord ((recM n₀ s x).2.inv (recM n₀ s x).1) ∘ o.f) (closure (points N.outer.inside))
        (points (exhauster V i)) →
      o.tested N p.q ((K i hi (recM n₀ s x)).map (o.fromExit N p (recM n₀ s x).1)) :=
    ae_all_iff.2 fun i => by
    by_cases hi : i ≥ n₀
    · have h1 := hK1 i hi
      rw [← hPi i] at h1
      filter_upwards [ae_of_ae_map (measurable_pr i).aemeasurable h1, hsame] with x hx hx1 _
      rw [hx1 i hi] at hx
      exact hx
    · exact ae_of_all _ fun x h => absurd h hi
  have hfld := hK2 n₀ le_rfl
  rw [← hPi n₀] at hfld
  have hfld' := ae_of_ae_map (measurable_pr n₀).aemeasurable hfld
  filter_upwards [hfine, hadm, hker, hrec, hfib, htest, hfld'] with x x1 x2 x3 x4 x5 x6 x7 hlt
  have hcap : capT (exhauster V n₀) s (x.1 n₀) = s := min_eq_left hlt.le
  have hrx : recM n₀ s x = (s, (x.1 n₀).absolute s) := by
    show (capT (exhauster V n₀) s (x.1 n₀), (x.1 n₀).absolute (capT (exhauster V n₀) s (x.1 n₀))) = _
    rw [hcap]
  have hinv : ((x.1 n₀).absolute s).inv s = (x.1 n₀).inv s := by
    unfold PlaneRay.inv; rw [trace_absolute]
  have hlif : ((x.1 n₀).absolute s).lifted p.ρ s = (x.1 n₀).lifted p.ρ s := by
    show CircleWord.reciprocal (-(x.1 n₀).U (min s s)) (-((x.1 n₀).U (min s s) + (x.1 n₀).X (min s s))) _ = _
    rw [min_self]; rfl
  have hsub : (x.1 n₀).trace s ⊆ points V := by
    rintro w (rfl | ⟨u, hu, rfl⟩)
    · exact hU.2.2.1
    · exact x1.1.walks.inside n₀ u ((mem_Iic.1 hu).trans hlt.le)
  have hpk : IsProbabilityMeasure (κ (recM n₀ s x)) := inferInstance
  refine ⟨hpk, ⟨_, hlt.le, x1.1.walks.geo n₀⟩, hsub, (x2 n₀ le_rfl).2 hlt.le, ?_, ?_, ?_⟩
  · filter_upwards [x4, x5] with x' a1 a2
    rw [hrx] at a1
    -- the time and the ray before it
    have b1 : capT (exhauster V n₀) s (x'.1 n₀) = s := congrArg Prod.fst a1
    have b2 : (x'.1 n₀).absolute (capT (exhauster V n₀) s (x'.1 n₀)) = (x.1 n₀).absolute s := congrArg Prod.snd a1
    rw [b1] at b2
    refine ⟨a2.1.1, b2, lt_of_le_of_ne (min_eq_left_iff.1 b1) fun h => ?_⟩
    have h1 : (x'.1 n₀).η s = (x.1 n₀).η s := by
      have := congrArg (fun a : PlaneRay => a.η s) b2
      change (x'.1 n₀).η (min s s) = (x.1 n₀).η (min s s) at this
      rwa [min_self] at this
    have h2 : (x.1 n₀).η s ∈ points (exhauster V n₀) := (x2 n₀ le_rfl).1.leaves.2 s hlt
    have h3 : (x'.1 n₀).η s ∉ points (exhauster V n₀) := by
      have h4 := (a2.2 n₀ le_rfl).1.leaves.1
      rwa [show (x'.1 n₀).exitTime (exhauster V n₀) = s from h.symm] at h4
    exact h3 (h1 ▸ h2)
  · intro i hi o N ho hu hr hunf hmap
    have h1 := x6 i hi o N (by rw [hrx]; show _ = ((x.1 n₀).absolute s).lifted _ s; rw [hlif]; exact ho) hu hunf
      (by rw [hrx]; show MapsTo (localCoord (((x.1 n₀).absolute s).inv s) ∘ _) _ _; rw [hinv]; exact hmap)
    rw [x3 i hi] at h1
    have hs1 : (recM n₀ s x).1 = s := by rw [hrx]
    rw [hs1] at h1
    have hae : AEMeasurable (o.fromExit N p s) ((κ (recM n₀ s x)).map (pr i)) := by
      by_contra hcon
      have : IsProbabilityMeasure ((κ (recM n₀ s x)).map (pr i)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pr i).aemeasurable).2 inferInstance
      have h2 := h1.1
      simp only [Measure.map_of_not_aemeasurable_of_ne_zero hcon (IsProbabilityMeasure.ne_zero _)] at h2
      exact N27_1Fin.experiment_no_atom hp.1 hu.2.1 hr _ h2.2
    rw [AEMeasurable.map_map_of_aemeasurable hae (measurable_pr i).aemeasurable] at h1
    exact h1
  · obtain ⟨M, hM, hlaw⟩ := x7
    rw [show capT (exhauster V n₀) s (pr n₀ x).1 = s from hcap] at hM hlaw
    refine ⟨M, hM, fun W g hW hg hMg => ?_⟩
    have h1 := hlaw W g hW hg hMg
    have hWV : W ≤ V := by
      show points W ⊆ points V
      rw [hW]; exact sdiff_subset
    rw [show K n₀ le_rfl (recT (exhauster V n₀) s (pr n₀ x)) = _ from x3 n₀ le_rfl] at h1
    exact (Measure.map_map (g := fun x' : ExitPair V => restrictField W x'.2)
      ((N2_3R.measurable_restrictField hWV).comp measurable_snd) (measurable_pr n₀)).symm.trans h1

end IGBlueprint.Lib.N27_6Fin
