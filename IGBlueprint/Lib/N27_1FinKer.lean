import IGBlueprint.Lib.N27_1FinWst
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N25_6FinInt
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N28_1FinPolar
import IGBlueprint.Lib.N24_3FinVary
import IGBlueprint.Lib.N23_1Final
import IGBlueprint.Lib.GivenOutput

/-!
# Node 27.1: the conditional law of the rays and the field given an early record

`rec_law`: for the maximal ray of the wall trial, the regular conditional law given the ray up to a
fixed early time satisfies `RecLaw` for almost every record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N22_1Fin (StdAe)

local notation "V₀" => around hWin Complex.I

/-- The early time: then the ray is still in the disk of radius `1/2`. -/
def t₀ : ℝ := Real.log (1 / 12)

theorem exp_t₀ : Real.exp t₀ = 1 / 12 := Real.exp_log (by norm_num)

theorem early {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {s : ℝ} (hs : s ≤ T) (hst : s ≤ t₀) :
    e.η s ∈ closedBall (0 : ℂ) (1 / 2) := by
  rw [mem_closedBall_zero_iff]
  refine (eta_le hg hs).trans ?_
  have := Real.exp_le_exp.2 hst
  rw [exp_t₀] at this
  linarith

theorem good_flow {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := by
  refine ⟨hk.1, ?_⟩
  show -2 < 2 - k + fullTurn * 0 / lam k
  have := hk.2; have h2 := hk.1
  simp; linarith

/-- The first window which contains the early part. -/
theorem exists_level₀ : ∃ n₀, closedBall (0 : ℂ) (1 / 2) ⊆ points (exhauster V₀ n₀) :=
  N26_3Fin.exists_cover exh_V₀ (isCompact_closedBall _ _) fun w hw => by
    rw [mem_V₀]
    have := (abs_le.1 ((Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.1 hw))).1
    linarith

theorem known_const {Ω : Type} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (q : Prop) :
    Known P m {_x | q} := by
  by_cases h : q
  · exact ⟨univ, @MeasurableSet.univ _ m, ae_of_all _ fun x => by simp [h]⟩
  · exact ⟨∅, @MeasurableSet.empty _ m, ae_of_all _ fun x => by simp [h]⟩

theorem record_const {Ω H ι : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace ι] [LE ι]
    (P : Measure Ω) (past : Ω → ι → H) (t : ι) : RecordStop P past fun _ => t :=
  ⟨aemeasurable_const, fun _ => known_const _ P _⟩

/-- The record at the early time. -/
def Rec₀ (e : PlaneRay) : ℝ × PlaneRay := (t₀, e.absolute t₀)

theorem stdAe_rec {Q : Measure (ℝ × PlaneRay)} (h : ∀ᵐ z ∂Q, z.2 ∈ N22_1Fin.Good) : StdAe Q := by
  have h1 : ∀ᵐ e ∂Q.map Prod.snd, e ∈ N22_1Fin.Good :=
    (ae_map_iff measurable_snd.aemeasurable N22_1Fin.measurableSet_good).2 h
  obtain ⟨S, _, _, c, d, hc, hd, hdc⟩ := N22_1Fin.stdAe_ray h1
  refine ⟨ℝ × S, inferInstance, inferInstance, fun z => (z.1, c z.2), fun z => (z.1, d z.2),
    measurable_fst.prodMk (hc.comp measurable_snd), measurable_fst.prodMk (hd.comp measurable_snd), ?_⟩
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hdc] with z hz
  exact Prod.ext rfl hz

section Law

variable {k μ : ℝ}

/-- What is used of the exit law at one level. -/
theorem level_law (hk : flowing k) {V : Window} (hV : exitWindow V V₀)
    (hVb : closedBall (0 : ℂ) (1 / 2) ⊆ points V) :
    (∀ᵐ x ∂exitJoint (Seed.flow k 0 0) (fun _ => μ) V V₀,
      (∃ T, t₀ < T ∧ x.1.geometricTo T) ∧ t₀ < x.1.exitTime V ∧ x.1.trace t₀ ⊆ closedBall 0 (1 / 2) ∧
        x.1.X t₀ ∈ Ioo 0 (2 * π)) ∧
    ∃ K, Given (exitJoint (Seed.flow k 0 0) (fun _ => μ) V V₀) (fun x => Rec₀ x.1) id K ∧
      (∀ᵐ x ∂exitJoint (Seed.flow k 0 0) (fun _ => μ) V V₀,
        ∀ (o : Opening) (N : Nest), o.a = (x.1.absolute t₀).lifted (Seed.flow k 0 0).ρ t₀ →
          o.usable N → o.unforced →
          MapsTo (localCoord ((x.1.absolute t₀).inv t₀) ∘ o.f) (closure (points N.outer.inside)) (points V) →
          o.tested N k ((K (Rec₀ x.1)).map (o.fromExit N (Seed.flow k 0 0) t₀))) ∧
      ∀ᵐ x ∂exitJoint (Seed.flow k 0 0) (fun _ => μ) V V₀, ∃ M : Fld V₀, x.1.grounded (Seed.flow k 0 0) (fun _ => μ) t₀ M ∧
        ∀ (W : Window) (g : ℂ → ℝ), points W = points V₀ \ x.1.trace t₀ → LocallyIntegrableOn g (points W) →
          (∀ φ : Test V₀, tsupport φ ⊆ points W → M φ = ∫ z, g z * φ z) →
          (K (Rec₀ x.1)).map (fun x' => restrictField W x'.2) = gffLaw W g := by
  have hp := good_flow hk
  have hU := prop_V₀ μ
  have hQ := N22_1Fin.uniqueExit _ hp _ _ hU V hV
  obtain ⟨hJ, -⟩ := N29_6Fin.exit_ac hp hU hV hQ
  set J := exitJoint (Seed.flow k 0 0) (fun _ => μ) V V₀ with hJd
  have hprob : IsProbabilityMeasure J := hJ.1.1
  -- the early part of the ray
  have hA : ∀ᵐ x ∂J, (∃ T, t₀ < T ∧ x.1.geometricTo T) ∧ t₀ < x.1.exitTime V ∧
      x.1.trace t₀ ⊆ closedBall 0 (1 / 2) := by
    filter_upwards [N22_1Fin.ae_adm hJ] with x hx
    have hg := hx.2.1.1
    have hlt : t₀ < x.1.exitTime V := by
      by_contra h
      exact hx.1.1 (hVb (early hg le_rfl (not_lt.1 h)))
    refine ⟨⟨_, hlt, hg⟩, hlt, ?_⟩
    rintro z (rfl | ⟨s, hs, rfl⟩)
    · exact mem_closedBall_self (by norm_num)
    · exact early hg ((mem_Iic.1 hs).trans hlt.le) hs
  have hX : ∀ᵐ x ∂J, t₀ ≤ x.1.exitTime V → x.1.X t₀ ∈ Ioo 0 (2 * π) := by
    refine N29_6Fin.transfer hp hU hV hQ (P := fun e => t₀ ≤ e.exitTime V → e.X t₀ ∈ Ioo 0 (2 * π)) ?_ ?_
    · intro e he
      have h1 : (N26_1Fin.bare V e).exitTime V = e.exitTime V := N26_1Fin.bare_exit he
      rw [h1]
      refine imp_congr_right fun ht => ?_
      have h2 : (N26_1Fin.bare V e).X t₀ = e.X t₀ := by
        show e.X (min (e.exitTime V) t₀) = _
        rw [min_eq_right ht]
      rw [h2]
    · exact (N28_1Fin.ae_interior hp.1 hp.2 (N21_2Fin.planeLaw hp) t₀).mono fun e he _ => he
  refine ⟨by filter_upwards [hA, hX] with x h1 h2 using ⟨h1.1, h1.2.1, h1.2.2, h2 h1.2.1.le⟩, ?_⟩
  have hstop : exitStop V J fun _ => t₀ := ⟨record_const _ _ _, hA.mono fun x hx => hx.2.1.le⟩
  obtain ⟨K, hK, hR⟩ := (N25_6Fin.interiorTests N22_1Fin.n22_1_of hk.1).2 V₀ V _ hU hV _ hp rfl _ hstop
  refine ⟨K, hK, ?_, ?_⟩
  · have hm : AEMeasurable (fun x : ExitPair V₀ => Rec₀ x.1) J := 
      N22_1Fin.aemeasurable_record (N22_1Fin.ae_good hJ) aemeasurable_const
    exact ae_of_ae_map hm hR
  · obtain ⟨M, hM, hG⟩ := hJ.2.2 _ hstop
    have hne : Nonempty (ExitPair V₀) := nonempty_of_isProbabilityMeasure J
    have h1 := cond_law adm_V₀ hK (h := Prod.snd) (M := M) measurable_snd (A := fun x => points V₀ \ x.1.trace t₀)
      (by
        filter_upwards [hA] with x hx
        obtain ⟨T, hT, hg⟩ := hx.1
        exact ⟨(V₀).isOpen.sdiff (hull_trace hg hT.le).comp.isClosed, sdiff_subset⟩) hG
    filter_upwards [h1, hM] with x a1 a2
    exact ⟨M x, a2, fun W g hW hg hMg => a1 W g hW hg hMg⟩

/-- The projection to one level. -/
def pr (i : ℕ) (x : MaxPair V₀) : ExitPair V₀ := (x.1 i, x.2)

theorem measurable_pr (i : ℕ) : Measurable (pr i) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd

/-- **The conditional law given the early record.** -/
theorem rec_law (hk : flowing k) {n₀ : ℕ} (hn₀ : closedBall (0 : ℂ) (1 / 2) ⊆ points (exhauster V₀ n₀)) :
    let P := maximal (Seed.flow k 0 0) V₀ fun _ => μ
    IsProbabilityMeasure P ∧ P.map (pr n₀) = exitJoint (Seed.flow k 0 0) (fun _ => μ) (exhauster V₀ n₀) V₀ ∧
      (∀ᵐ x ∂P, Fine V₀ x.1 ∧ ∀ n, x.1 n ∈ N22_1Fin.Good) ∧
      ∃ κ : Kernel (ℝ × PlaneRay) (MaxPair V₀), IsMarkovKernel κ ∧ GivenL P (fun x => Rec₀ (x.1 n₀)) id κ ∧
        ∀ᵐ x ∂P, RecLaw k μ (κ (Rec₀ (x.1 n₀))) n₀ t₀ (x.1 n₀) := by
  intro P
  have hp := good_flow hk
  have hU := prop_V₀ μ
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU
  have hPp : IsProbabilityMeasure P := hE.max.1
  have hPi : ∀ i, P.map (pr i) = exitJoint (Seed.flow k 0 0) (fun _ => μ) (exhauster V₀ i) V₀ := fun i =>
    (hE.max.2.2 i).2
  -- the rays are fine
  have hfine : ∀ᵐ x ∂P, Fine V₀ x.1 ∧ ∀ n, x.1 n ∈ N22_1Fin.Good := by
    have h4 : ∀ᵐ y ∂P, ∀ n, (y.1 n).ordinaryTo (Ray.endTime V₀ y.1 n) := ae_all_iff.2 fun n => by
      have h5 := (N23_1Fin.n23_1 (Seed.flow k 0 0) hp (hk.2.trans_le (by norm_num))).2.1 _ (exhauster V₀ n) _ hU (hE.ex.1 n).1
      rw [← hPi n] at h5
      exact ae_of_ae_map (measurable_pr n).aemeasurable h5
    have h6 : ∀ᵐ y ∂P, ∀ n, y.1 n ∈ N22_1Fin.Good := ae_all_iff.2 fun n => by
      have h5 := N22_1Fin.ae_good (hE.pres _ (hE.ex.1 n).1)
      rw [← hPi n] at h5
      exact ae_of_ae_map (measurable_pr n).aemeasurable h5
    have h7 : HasLawOn P (fun x : MaxPair V₀ => (x.1, x.2)) (maximal (Seed.flow k 0 0) V₀ fun _ => μ) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    filter_upwards [N25_1Fin.rg_proper hE h7, h4, h6] with x x1 x2 x3
    exact ⟨⟨walks_of_rg x1, x2, x1.ex.2⟩, x3⟩
  refine ⟨hPp, hPi n₀, hfine, ?_⟩
  have hstd : StdAe P := N26_1Fin.stdAe_max (hfine.mono fun x hx => hx.2)
  have hne : Nonempty (MaxPair V₀) := nonempty_of_isProbabilityMeasure P
  have hF : AEMeasurable (fun x : MaxPair V₀ => Rec₀ (x.1 n₀)) P := by
    have h1 := N22_1Fin.aemeasurable_record (N22_1Fin.ae_good (hE.pres _ (hE.ex.1 n₀).1)) (τ := fun _ => t₀) aemeasurable_const
    rw [← hPi n₀] at h1
    exact h1.comp_measurable (measurable_pr n₀)
  obtain ⟨κ, hκ, hg⟩ := N25_6Fin.exists_kernel hstd hF
  refine ⟨κ, hκ, hg, ?_⟩
  have hlev : ∀ i ≥ n₀, closedBall (0 : ℂ) (1 / 2) ⊆ points (exhauster V₀ i) := fun i hi =>
    hn₀.trans (N22_1Fin.exhausts_mono hE.ex hi)
  have hL := fun i (hi : i ≥ n₀) => level_law (μ := μ) hk (hE.ex.1 i).1 (hlev i hi)
  choose hL1 K hK hK1 hK2 using hL
  have hstdi : ∀ i, StdAe (P.map (pr i)) := fun i => by
    rw [hPi i]; exact N22_1Fin.stdAe_pair (N22_1Fin.ae_good (hE.pres _ (hE.ex.1 i).1))
  -- the early time comes before the first exit
  have hbase := hL1 n₀ le_rfl
  rw [← hPi n₀] at hbase
  have hbase' := ae_of_ae_map (measurable_pr n₀).aemeasurable hbase
  -- the kernels of the levels are the projections
  have hker : ∀ᵐ x ∂P, ∀ i, ∀ hi : i ≥ n₀, K i hi (Rec₀ (x.1 n₀)) = (κ (Rec₀ (x.1 n₀))).map (pr i) :=
    ae_all_iff.2 fun i => by
      by_cases hi : i ≥ n₀
      · have h1 := hK i hi
        rw [← hPi i] at h1
        have h2 := given_congr (F' := fun x : MaxPair V₀ => Rec₀ (x.1 n₀)) (given_pull (measurable_pr i) h1) (by
          filter_upwards [hfine, hbase'] with x hx hx'
          show Rec₀ (x.1 i) = Rec₀ (x.1 n₀)
          unfold Rec₀
          rw [past_absolute hx.1.walks hi hx'.2.1.le])
        have h3 := N29_2.given_comp_output hg.given (measurable_pr i)
        filter_upwards [given_unique h2 h3 (hstdi i)] with x hx _
        exact hx
      · exact ae_of_all _ fun x h => absurd h hi
  have hrec : ∀ᵐ x ∂P, ∀ᵐ x' ∂κ (Rec₀ (x.1 n₀)), Rec₀ (x'.1 n₀) = Rec₀ (x.1 n₀) := fibre_record hF hg (stdAe_rec (by
    refine (ae_map_iff hF (measurable_snd N22_1Fin.measurableSet_good)).2 ?_
    filter_upwards [hfine] with x hx
    exact N22_1Fin.good_absolute (hx.2 n₀) t₀))
  have hfib := ae_of_ae_map hF (N25_6Fin.fibre' hg (hfine.and hbase'))
  have htest : ∀ᵐ x ∂P, ∀ i, ∀ hi : i ≥ n₀, ∀ (o : Opening) (N : Nest),
      o.a = ((x.1 n₀).absolute t₀).lifted (Seed.flow k 0 0).ρ t₀ → o.usable N → o.unforced →
      MapsTo (localCoord (((x.1 n₀).absolute t₀).inv t₀) ∘ o.f) (closure (points N.outer.inside)) (points (exhauster V₀ i)) →
      o.tested N k ((K i hi (Rec₀ (x.1 n₀))).map (o.fromExit N (Seed.flow k 0 0) t₀)) := ae_all_iff.2 fun i => by
    by_cases hi : i ≥ n₀
    · have h1 := hK1 i hi
      rw [← hPi i] at h1
      filter_upwards [ae_of_ae_map (measurable_pr i).aemeasurable h1, hfine, hbase'] with x hx hx1 hx2 _
      have h2 := past_absolute hx1.1.walks hi hx2.2.1.le
      have h3 : Rec₀ ((pr i x).1) = Rec₀ (x.1 n₀) := by
        show (t₀, (x.1 i).absolute t₀) = (t₀, (x.1 n₀).absolute t₀)
        rw [h2]
      rw [h3] at hx
      rw [h2]
      exact hx
    · exact ae_of_all _ fun x h => absurd h hi
  have hfld := hK2 n₀ le_rfl
  rw [← hPi n₀] at hfld
  have hfld' := ae_of_ae_map (measurable_pr n₀).aemeasurable hfld
  filter_upwards [hfine, hbase', hker, hrec, hfib, htest, hfld'] with x x1 x2 x3 x4 x5 x6 x7
  obtain ⟨⟨T, hT, hgeo⟩, hlt, hsm, hX⟩ := x2
  have hinv : ((x.1 n₀).absolute t₀).inv t₀ = (x.1 n₀).inv t₀ := by
    unfold PlaneRay.inv; rw [trace_absolute]
  have hlif : ((x.1 n₀).absolute t₀).lifted (Seed.flow k 0 0).ρ t₀ = (x.1 n₀).lifted (Seed.flow k 0 0).ρ t₀ := by
    show CircleWord.reciprocal (-(x.1 n₀).U (min t₀ t₀)) (-((x.1 n₀).U (min t₀ t₀) + (x.1 n₀).X (min t₀ t₀))) _ = _
    rw [min_self]; rfl
  refine ⟨inferInstance, ⟨T, hT.le, hgeo⟩, hsm, hX, ?_, ?_, ?_⟩
  · filter_upwards [x4, x5] with x' a1 a2
    exact ⟨a2.1.1, congrArg Prod.snd a1, a2.2.2.1⟩
  · intro i hi o N ho hu hr hunf hmap
    have h1 := x6 i hi o N (by rw [hlif]; exact ho) hu hunf (by rw [hinv]; exact hmap)
    rw [x3 i hi] at h1
    have hae : AEMeasurable (o.fromExit N (Seed.flow k 0 0) t₀) ((κ (Rec₀ (x.1 n₀))).map (pr i)) := by
      by_contra hcon
      have : IsProbabilityMeasure ((κ (Rec₀ (x.1 n₀))).map (pr i)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pr i).aemeasurable).2 inferInstance
      have h2 := h1.1
      simp only [Measure.map_of_not_aemeasurable_of_ne_zero hcon (IsProbabilityMeasure.ne_zero _)] at h2
      exact experiment_no_atom hk.1 hu.2.1 hr _ h2.2
    rw [AEMeasurable.map_map_of_aemeasurable hae (measurable_pr i).aemeasurable] at h1
    exact h1
  · obtain ⟨M, hM, hlaw⟩ := x7
    have hKU : (x.1 n₀).trace t₀ ⊆ points V₀ := fun z hz =>
      (hE.ex.1 n₀).1.2.2.2 (subset_closure (hn₀ (hsm hz)))
    obtain ⟨g, hgh, hgM, hgb⟩ := exists_mean_bdry hgeo hT.le points_V₀ adm_V₀ hKU (harm_const _ μ) hM
    refine ⟨g, hgh, fun C => hgb C, fun A hA => ?_⟩
    have h1 := hlaw A g hA (by
      rw [hA]
      have hcg : ContinuousOn g (points V₀ \ (x.1 n₀).trace t₀) := fun z hz =>
        (hgh z hz).1.continuousAt.continuousWithinAt
      exact ContinuousOn.locallyIntegrableOn hcg
        ((V₀).isOpen.sdiff (hull_trace hgeo hT.le).comp.isClosed).measurableSet) (by rw [hA]; exact hgM)
    have hAV : A ≤ V₀ := by
      show points A ⊆ points V₀
      rw [hA]; exact sdiff_subset
    rw [show K n₀ le_rfl (Rec₀ (pr n₀ x).1) = _ from x3 n₀ le_rfl] at h1
    exact (Measure.map_map (g := fun x' : ExitPair V₀ => restrictField A x'.2)
      ((N2_3R.measurable_restrictField hAV).comp measurable_snd) (measurable_pr n₀)).symm.trans h1

end Law

end IGBlueprint.Lib.N27_1Fin
