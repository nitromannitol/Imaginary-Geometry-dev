import IGBlueprint.Lib.PrintedP1ExhaustDefs
import IGBlueprint.Lib.PrintedP1Closed
import IGBlueprint.Lib.PrintedP1SameStep
import IGBlueprint.Lib.N22_1FinMax
import IGBlueprint.S22

/-!
# The whole path up to the boundary: proofs

Both statements come from the two statements for one window. A coupling of the whole path is read
window by window: the path stopped at the exit of an earlier window is a function of the path stopped
at the exit of a later one, so the laws of the finitely many normalised pieces are read from the law
of one of them. At a time before the boundary the description of the field is taken from the first
window which the path has not left.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
noncomputable section

namespace IGBlueprint.PrintedIV.Exhaust
open IGBlueprint IGBlueprint.PrintedIV IGBlueprint.Lib.N22_1 IGBlueprint.Lib.N22_1Fin

variable {U : Window}

/-! ## Reading an earlier window from a later one -/

theorem noLift_absolute (e : PlaneRay) {s t : ℝ} (h : s ≤ t) :
    (e.absolute t).noLift s = e.noLift s := by
  have hs : min t s = s := min_eq_right h
  have h1 : ∀ u, min t (min u s) = min u s := fun u => min_eq_right ((min_le_right _ _).trans h)
  have h2 : ∀ u, min t (min s u) = min s u := fun u => min_eq_right ((min_le_left _ _).trans h)
  simp only [PlaneRay.noLift, PlaneRay.absolute, PlaneRay.mk.injEq]
  refine ⟨funext fun u => ?_, funext fun u => ?_, funext fun u => ?_⟩ <;> simp [hs, h1, h2]

theorem good_noLift {e : PlaneRay} (h : e ∈ Good) (t : ℝ) : e.noLift t ∈ Good :=
  ⟨continuous_const.add ((h.1.comp (continuous_id.min continuous_const)).sub continuous_const),
    h.2.1.comp (continuous_const.min continuous_id),
    h.2.2.comp (continuous_const.min continuous_id)⟩

theorem read_earlier {p : Seed} {W : ℕ → Window} (hW : Exhausts U W) {e : Ray}
    (hc : Ray.consistent W e) (ha : ∀ i, Adm p (W i) (e i)) {i n : ℕ} (hin : i ≤ n) :
    e i = (e n).absolute ((e i).exitTime (W i)) ∧ (e i).exitTime (W i) = (e n).exitTime (W i) ∧
      (e i).exitTime (W i) ≤ (e n).exitTime (W n) := by
  have h0 := (hW.1 i).1.1
  have hsub : points (W i) ⊆ points (W n) := exhausts_mono hW hin
  have h := consistent_read hW hc ha hin
  have ht : (e i).exitTime (W i) = (e n).exitTime (W i) := by
    rw [← h]
    exact (ha n).exitTime_restrict h0 hsub
  refine ⟨?_, ht, ?_⟩
  · rw [ht]; exact h.symm
  · rw [ht]; exact (ha n).le_exit h0 hsub

theorem read_normalised {p : Seed} {W : ℕ → Window} (hW : Exhausts U W) {e : Ray}
    (hc : Ray.consistent W e) (ha : ∀ i, Adm p (W i) (e i)) {i n : ℕ} (hin : i ≤ n) :
    ((e n).noLift ((e n).exitTime (W n))).noLift
        (((e n).noLift ((e n).exitTime (W n))).exitTime (W i)) =
      (e i).noLift ((e i).exitTime (W i)) := by
  obtain ⟨h1, h2, h3⟩ := read_earlier hW hc ha hin
  have h0 := (hW.1 i).1.1
  have hsub : points (W i) ⊆ points (W n) := exhausts_mono hW hin
  have hT : ((e n).noLift ((e n).exitTime (W n))).exitTime (W i) = (e i).exitTime (W i) := by
    rw [h2]
    change ((e n).absolute ((e n).exitTime (W n))).exitTime (W i) = (e n).exitTime (W i)
    exact exitTime_congr (SamePast.absolute (e n) ((e n).exitTime (W n)))
      ((ha n).leaves_sub h0 hsub) (by rw [← h2]; exact h3)
  rw [hT, IGBlueprint.PrintedIV.Same.noLift_noLift_le _ h3,
    ← noLift_absolute (e n) (le_refl ((e i).exitTime (W i)))]
  exact congrArg (fun z => PlaneRay.noLift z ((e i).exitTime (W i))) h1.symm

/-! ## Existence and uniqueness of the law of the whole path -/

theorem exists_maximal (p : Seed) (hp : p.good) (U : Window) (m : ℂ → ℝ) (hU : properData U m)
    (W : ℕ → Window) (hW : Exhausts U W) : ∃ J : Measure (MaxPair U), PrintedMaximal p m W J := by
  obtain ⟨J, hJ, -⟩ := (IGBlueprint.n22_1 p U m hp hU).2.2.1 W hW
  refine ⟨J, hJ.1, hJ.2.1, fun i => ?_⟩
  rw [(hJ.2.2 i).2]
  exact printed_domain.1 p hp U m hU (W i) (hW.1 i).1

theorem measurable_piece (i : ℕ) :
    Measurable (fun x : MaxPair U => ((x.1 i, x.2) : ExitPair U)) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd

theorem maximal_adm {p : Seed} {m : ℂ → ℝ} {W : ℕ → Window} {K : Measure (MaxPair U)}
    (hK : PrintedMaximal p m W K) : ∀ᵐ x ∂K, ∀ i, Adm p (W i) (x.1 i) :=
  ae_all_iff.2 fun i => ae_of_ae_map (measurable_piece i).aemeasurable (hK.2.2 i).2.1

theorem maximal_unique (p : Seed) (hp : p.good) (U : Window) (m : ℂ → ℝ) (hU : properData U m)
    (W : ℕ → Window) (hW : Exhausts U W) (J J' : Measure (MaxPair U))
    (hJ : PrintedMaximal p m W J) (hJ' : PrintedMaximal p m W J') :
    let q := fun x : MaxPair U => ((fun i => (x.1 i).noLift ((x.1 i).exitTime (W i))), x.2)
    AEMeasurable q J ∧ AEMeasurable q J' ∧ J.map q = J'.map q := by
  intro q
  haveI := hJ.1
  haveI := hJ'.1
  let a : ℕ → MaxPair U → PlaneRay := fun i x => (x.1 i).noLift ((x.1 i).exitTime (W i))
  have hmarg : ∀ i, AEMeasurable (fun x => ((a i x, x.2) : ExitPair U)) J ∧
      AEMeasurable (fun x => ((a i x, x.2) : ExitPair U)) J' ∧
      J.map (fun x => ((a i x, x.2) : ExitPair U)) = J'.map (fun x => (a i x, x.2)) := by
    intro i
    obtain ⟨h1, h2, h3⟩ :=
      printed_domain.2 p hp U m hU (W i) (hW.1 i).1 _ _ (hJ.2.2 i) (hJ'.2.2 i)
    refine ⟨h1.comp_measurable (measurable_piece i), h2.comp_measurable (measurable_piece i), ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable h1 (measurable_piece i).aemeasurable,
      AEMeasurable.map_map_of_aemeasurable h2 (measurable_piece i).aemeasurable] at h3
    exact h3
  have hfin : ∀ I : Finset ℕ, J.map (fun x (i : I) => ((a i x, x.2) : ExitPair U)) =
      J'.map (fun x (i : I) => (a i x, x.2)) := by
    intro I
    let n := I.sup id
    let Q : MaxPair U → PairCode U := fun x => pairCode (a n x, x.2)
    have hQ : AEMeasurable Q J := measurable_pairCode.comp_aemeasurable (hmarg n).1
    have hQ' : AEMeasurable Q J' := measurable_pairCode.comp_aemeasurable (hmarg n).2.1
    let lam := J.map Q
    have hlam : J'.map Q = lam := by
      show J'.map (pairCode ∘ fun x => ((a n x, x.2) : ExitPair U)) =
        J.map (pairCode ∘ fun x => (a n x, x.2))
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_pairCode.aemeasurable (hmarg n).2.1,
        ← AEMeasurable.map_map_of_aemeasurable measurable_pairCode.aemeasurable (hmarg n).1,
        (hmarg n).2.2]
    let R : PairCode U → PlaneRay := fun s => rayDecode s.1
    have hR : Measurable R := measurable_rayDecode.comp measurable_fst
    have hRc : ∀ᵐ s ∂lam, R s ∈ IGBlueprint.Lib.N20_0.planeCont := Eventually.of_forall fun s =>
      ⟨⟨(rayDecode_good s.1).1, (rayDecode_good s.1).2.1⟩, (rayDecode_good s.1).2.2⟩
    have hg : ∀ i, AEMeasurable (fun s => (R s).noLift ((R s).exitTime (W i))) lam := fun i =>
      IGBlueprint.Lib.N22_1.aemeasurable_noLift hR hRc
        (IGBlueprint.Lib.N22_1.aemeasurable_exitTime hR hRc (W i))
    let Φ : PairCode U → (I → ExitPair U) := fun s i => ((hg i).mk _ s, s.2)
    have hΦ : Measurable Φ := measurable_pi_iff.2 fun i =>
      ((hg i).measurable_mk).prodMk measurable_snd
    have key : ∀ (K : Measure (MaxPair U)), PrintedMaximal p m W K → AEMeasurable Q K →
        K.map Q = lam → K.map (fun x (i : I) => ((a i x, x.2) : ExitPair U)) = lam.map Φ := by
      intro K hK hQK hmapK
      rw [← hmapK, AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hQK]
      refine Measure.map_congr ?_
      have hae : ∀ᵐ x ∂K, ∀ i : I,
          (R (Q x)).noLift ((R (Q x)).exitTime (W i)) = (hg i).mk _ (Q x) := by
        refine ae_all_iff.2 fun i => ?_
        exact ae_of_ae_map (p := fun s => (R s).noLift ((R s).exitTime (W i)) = (hg i).mk _ s) hQK
          (by rw [hmapK]; exact (hg i).ae_eq_mk)
      filter_upwards [maximal_adm hK, hK.2.1, hae] with x hx hcons hx'
      funext i
      have hin : (i : ℕ) ≤ n := Finset.le_sup (f := id) i.2
      refine Prod.ext ?_ rfl
      show a i x = (hg i).mk _ (Q x)
      rw [← hx' i]
      have hR' : R (Q x) = a n x := rayDecode_rayCode (good_noLift (hx n).good _)
      rw [hR']
      exact (read_normalised hW hcons hx hin).symm
    exact (key J hJ hQ rfl).trans (key J' hJ' hQ' hlam).symm
  let Y : MaxPair U → ℕ → ExitPair U := fun x i => (a i x, x.2)
  have hY : AEMeasurable Y J := AEMeasurable.of_eval fun i => (hmarg i).1
  have hY' : AEMeasurable Y J' := AEMeasurable.of_eval fun i => (hmarg i).2.1
  have hYm : J.map Y = J'.map Y := by
    refine IsProjectiveLimit.unique
      (P := fun I : Finset ℕ => J.map (fun x (i : I) => Y x i)) ?_ ?_
    · exact isProjectiveLimit_map hY
    · intro I
      rw [isProjectiveLimit_map hY' I]
      exact (hfin I).symm
  have hq : q = gather ∘ Y := rfl
  refine ⟨measurable_gather.comp_aemeasurable hY, measurable_gather.comp_aemeasurable hY', ?_⟩
  rw [hq, ← AEMeasurable.map_map_of_aemeasurable measurable_gather.aemeasurable hY,
    ← AEMeasurable.map_map_of_aemeasurable measurable_gather.aemeasurable hY', hYm]

/-- There is such a coupling, and two of them give the same law to the normalised path and the
field. -/
theorem printed_maximal : PrintedMaximalStmt := by
  intro p hp U m hU W hW
  exact ⟨exists_maximal p hp U m hU W hW,
    fun J J' hJ hJ' => maximal_unique p hp U m hU W hW J J' hJ hJ'⟩

/-! ## Staying inside a window -/

/-- The path stays a positive distance inside `V`. -/
def Stays (V : Window) : Set PlaneRay :=
  {e | ∃ n : ℕ, ∀ r : ℚ, 1 / ((n : ℝ) + 1) ≤ Metric.infDist (e.η r) (points V)ᶜ}

theorem measurable_eta_at (t : ℝ) : Measurable fun e : PlaneRay => e.η t := by
  have h : Measurable fun a : PlaneRay =>
      (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
    comap_measurable _
  exact (measurable_pi_apply t).comp h.snd.snd.fst

theorem measurableSet_stays (V : Window) : MeasurableSet (Stays V) := by
  have : Stays V = ⋃ n : ℕ, ⋂ r : ℚ,
      {e : PlaneRay | 1 / ((n : ℝ) + 1) ≤ Metric.infDist (e.η r) (points V)ᶜ} := by
    ext e; simp [Stays]
  rw [this]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun r =>
    measurableSet_le measurable_const
      ((Metric.continuous_infDist_pt _).measurable.comp (measurable_eta_at r))

theorem stays_iff {V : Window} {y e : PlaneRay} {s : ℝ} (h0 : (0 : ℂ) ∈ points V)
    (hVc : (points V)ᶜ.Nonempty) (hη : Continuous y.η) (ht : Tendsto y.η atBot (𝓝 0))
    (hout : y.η (y.exitTime V) ∉ points V) (hin : ∀ u < y.exitTime V, y.η u ∈ points V)
    (he : ∀ u, e.η u = y.η (min s u)) : e ∈ Stays V ↔ s < y.exitTime V := by
  have hcl : IsClosed (points V)ᶜ := V.isOpen.isClosed_compl
  have hcont : Continuous fun u => Metric.infDist (y.η u) (points V)ᶜ :=
    (Metric.continuous_infDist_pt _).comp hη
  have hpos : ∀ z ∈ points V, 0 < Metric.infDist z (points V)ᶜ := fun z hz =>
    (hcl.notMem_iff_infDist_pos hVc).1 (fun h => h hz)
  constructor
  · rintro ⟨n, hn⟩
    by_contra hle
    rw [not_lt] at hle
    have hc : Continuous fun u => Metric.infDist (y.η (min s u)) (points V)ᶜ :=
      hcont.comp (continuous_const.min continuous_id)
    have hall : ∀ u : ℝ, 1 / ((n : ℝ) + 1) ≤ Metric.infDist (y.η (min s u)) (points V)ᶜ := by
      intro u
      refine Rat.denseRange_cast.induction_on
        (p := fun u : ℝ => 1 / ((n : ℝ) + 1) ≤ Metric.infDist (y.η (min s u)) (points V)ᶜ) u
        (isClosed_le continuous_const hc) fun r => ?_
      rw [← he]; exact hn r
    have h1 := hall (y.exitTime V)
    have h3 : y.η (y.exitTime V) ∈ (points V)ᶜ := hout
    rw [min_eq_right hle, Metric.infDist_zero_of_mem h3] at h1
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · intro hs
    have hmem : ∀ u ≤ s, y.η u ∈ points V := fun u hu => hin u (hu.trans_lt hs)
    have hr := hpos 0 h0
    obtain ⟨S, hS⟩ := eventually_atBot.1
      (Metric.tendsto_nhds.1 ht (Metric.infDist (0 : ℂ) (points V)ᶜ / 2) (half_pos hr))
    have hfar : ∀ u ≤ S,
        Metric.infDist (0 : ℂ) (points V)ᶜ / 2 ≤ Metric.infDist (y.η u) (points V)ᶜ := by
      intro u hu
      have h1 := Metric.infDist_le_infDist_add_dist (x := (0 : ℂ)) (y := y.η u) (s := (points V)ᶜ)
      have h2 := hS u hu
      rw [dist_comm] at h2
      linarith
    obtain ⟨u0, hu0, hmin⟩ := (isCompact_Icc (a := min S s) (b := s)).exists_isMinOn
      (nonempty_Icc.2 (min_le_right _ _)) hcont.continuousOn
    have hδ := hpos _ (hmem u0 hu0.2)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (half_pos hr) hδ)
    refine ⟨n, fun q => ?_⟩
    rw [he]
    rcases le_total (min s (q : ℝ)) S with h | h
    · exact hn.le.trans ((min_le_left _ _).trans (hfar _ h))
    · exact hn.le.trans ((min_le_right _ _).trans
        (hmin ⟨(min_le_left _ _).trans h, min_le_left _ _⟩))

/-! ## Gluing conditional expectations -/

theorem condExp_glue {Ω Z : Type} {mΩ : MeasurableSpace Ω} [MeasurableSpace Z] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Fi : ℕ → Ω → Z) (E : ℕ → Set Z)
    (hE : ∀ i, MeasurableSet (E i)) (hd : ∀ i j z, z ∈ E i → z ∈ E j → i = j)
    (F : Ω → Z) (hF : Measurable F) (k : Ω → ℕ)
    (hk : ∀ᵐ x ∂μ, F x = Fi (k x) x ∧ ∀ i, (Fi i x ∈ E i ↔ k x = i))
    (f : Ω → ℂ) (hf : Integrable f μ)
    (ψ : ℕ → Z → ℂ) (hψ : ∀ i, Measurable (ψ i)) (hψ1 : ∀ i, ∀ᵐ x ∂μ, ‖ψ i (Fi i x)‖ ≤ 1)
    (hint : ∀ i C, MeasurableSet C →
      ∫ x in Fi i ⁻¹' C, ψ i (Fi i x) ∂μ = ∫ x in Fi i ⁻¹' C, f x ∂μ)
    (g : Ω → ℂ) (hg : ∀ᵐ x ∂μ, g x = ψ (k x) (Fi (k x) x)) :
    g =ᵐ[μ] μ[f | readSigma μ F] := by
  have hp : ∀ z : Z, ∃ n, z ∈ E n ∨ ((∀ i, z ∉ E i) ∧ n = 0) := fun z => by
    by_cases h : ∃ i, z ∈ E i
    · obtain ⟨i, hi⟩ := h; exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr ⟨fun i hi => h ⟨i, hi⟩, rfl⟩⟩
  let κ : Z → ℕ := fun z => Nat.find (hp z)
  have hκm : Measurable κ := measurable_find hp fun n => by
    have : {z : Z | z ∈ E n ∨ ((∀ i, z ∉ E i) ∧ n = 0)} =
        E n ∪ ((⋂ i, (E i)ᶜ) ∩ {_z | n = 0}) := by
      ext z; simp
    rw [this]
    exact (hE n).union ((MeasurableSet.iInter fun i => (hE i).compl).inter (MeasurableSet.const _))
  have hκ : ∀ z i, z ∈ E i → κ z = i := fun z i hi => by
    rcases Nat.find_spec (hp z) with h | h
    · exact hd _ _ z h hi
    · exact (h.1 i hi).elim
  let Ψ : Z → ℂ := fun z => ψ (κ z) z
  have hΨ : Measurable Ψ :=
    (measurable_from_prod_countable_left (f := fun q : Z × ℕ => ψ q.2 q.1) (fun n => hψ n)).comp
      (measurable_id.prodMk hκm)
  have hmem : ∀ᵐ x ∂μ, F x ∈ E (k x) := hk.mono fun x hx => by
    rw [hx.1]; exact (hx.2 (k x)).2 rfl
  have hΨF : ∀ᵐ x ∂μ, Ψ (F x) = g x ∧ ‖Ψ (F x)‖ ≤ 1 := by
    filter_upwards [hk, hmem, hg, ae_all_iff.2 hψ1] with x hx hm hgx h1
    have e : Ψ (F x) = ψ (k x) (Fi (k x) x) := by
      show ψ (κ (F x)) (F x) = _
      rw [hκ _ _ hm, hx.1]
    exact ⟨e.trans hgx.symm, e ▸ h1 (k x)⟩
  have hint1 : Integrable (fun x => Ψ (F x)) μ :=
    Integrable.of_bound (hΨ.comp hF).aestronglyMeasurable 1 (hΨF.mono fun _ h => h.2)
  refine (show (fun x => Ψ (F x)) =ᵐ[μ] g from hΨF.mono fun _ h => h.1).symm.trans ?_
  have hFr : Measurable[readSigma μ F] F := fun C hC =>
    mem_readSigma.2 ⟨hF hC, C, hC, Eventually.of_forall fun _ => Iff.rfl⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (IGBlueprint.Lib.N21_3.readSigma_le μ F) hf
    (fun s _ _ => hint1.integrableOn) (fun s hs _ => ?_)
    (hΨ.comp hFr).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨-, C, hC, hsC⟩ := mem_readSigma.1 hs
  have hs' : s =ᵐ[μ] F ⁻¹' C := eventuallyEq_set.2 hsC
  rw [setIntegral_congr_set hs', setIntegral_congr_set hs']
  let S : ℕ → Set Ω := fun i => F ⁻¹' (C ∩ E i)
  have hSm : ∀ i, MeasurableSet (S i) := fun i => hF (hC.inter (hE i))
  have hSd : Pairwise (Function.onFun Disjoint S) := fun i j hij =>
    Set.disjoint_left.2 fun x hi hj => hij (hd i j (F x) hi.2 hj.2)
  have hU : F ⁻¹' C =ᵐ[μ] ⋃ i, S i := by
    refine eventuallyEq_set.2 (hmem.mono fun x hx => ?_)
    refine ⟨fun h => mem_iUnion.2 ⟨k x, h, hx⟩, fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hi.1
  rw [setIntegral_congr_set hU, setIntegral_congr_set hU,
    integral_iUnion hSm hSd hint1.integrableOn, integral_iUnion hSm hSd hf.integrableOn]
  refine tsum_congr fun i => ?_
  have hS : S i =ᵐ[μ] Fi i ⁻¹' (C ∩ E i) := by
    refine eventuallyEq_set.2 ((hk.and hmem).mono fun x hx => ?_)
    obtain ⟨hx, hm⟩ := hx
    show F x ∈ C ∩ E i ↔ Fi i x ∈ C ∩ E i
    have key : F x ∈ E i ∨ Fi i x ∈ E i → F x = Fi i x := by
      rintro (h | h)
      · have h1 : k x = i := hd _ _ (F x) hm h
        rw [hx.1, h1]
      · rw [hx.1, (hx.2 i).1 h]
    constructor
    · intro h; rw [← key (Or.inl h.2)]; exact h
    · intro h; rw [key (Or.inr h.2)]; exact h
  have haeΨ : ∀ᵐ x ∂μ, x ∈ S i → Ψ (F x) = ψ i (Fi i x) := by
    filter_upwards [hk, hmem] with x hx hm hxS
    have h1 : k x = i := hd _ _ (F x) hm hxS.2
    show ψ (κ (F x)) (F x) = _
    rw [hκ _ _ hxS.2, hx.1, h1]
  calc ∫ x in S i, Ψ (F x) ∂μ = ∫ x in S i, ψ i (Fi i x) ∂μ := setIntegral_congr_ae (hSm i) haeΨ
    _ = ∫ x in Fi i ⁻¹' (C ∩ E i), ψ i (Fi i x) ∂μ := setIntegral_congr_set hS
    _ = ∫ x in Fi i ⁻¹' (C ∩ E i), f x ∂μ := hint i _ (hC.inter (hE i))
    _ = ∫ x in S i, f x ∂μ := (setIntegral_congr_set hS).symm

/-! ## The description of the field at a time before the boundary -/

theorem ae_le_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {φ : α → β} (hφ : Measurable φ) {f g : β → ℝ} (hf : AEMeasurable f (μ.map φ))
    (hg : AEMeasurable g (μ.map φ)) (h : ∀ᵐ x ∂μ, f (φ x) ≤ g (φ x)) :
    ∀ᵐ y ∂μ.map φ, f y ≤ g y := by
  have h' : ∀ᵐ y ∂μ.map φ, hf.mk f y ≤ hg.mk g y := by
    rw [ae_map_iff hφ.aemeasurable (measurableSet_le hf.measurable_mk hg.measurable_mk)]
    filter_upwards [h, ae_of_ae_map hφ.aemeasurable hf.ae_eq_mk,
      ae_of_ae_map hφ.aemeasurable hg.ae_eq_mk] with x h1 h2 h3
    rwa [← h2, ← h3]
  filter_upwards [h', hf.ae_eq_mk, hg.ae_eq_mk] with y h1 h2 h3
  rwa [h2, h3]

set_option maxHeartbeats 600000 in
theorem printed_stop : PrintedStopStmt := by
  intro p hp U m hU W hW J hJ σ hσ
  haveI := hJ.1
  have hadm := maximal_adm hJ
  choose τ hτrec hτeq using hσ.1
  let Ji : ℕ → Measure (ExitPair U) := fun i => J.map (fun x => ((x.1 i, x.2) : ExitPair U))
  have hJi : ∀ i, IsProbabilityMeasure (Ji i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (measurable_piece i).aemeasurable).2 inferInstance
  have hxm : ∀ i, Measurable (fun x : MaxPair U => x.1 i) := fun i =>
    (measurable_pi_apply i).comp measurable_fst
  have hfst : ∀ i, (Ji i).map Prod.fst = J.map (fun x => x.1 i) := fun i => by
    show (J.map _).map Prod.fst = _
    rw [Measure.map_map measurable_fst (measurable_piece i)]; rfl
  have hlift : ∀ i, ∃ N : ExitPair U → ℤ, LiftAt p m (Ji i) (τ i) N := by
    intro i
    haveI := hJi i
    refine lift_law p hp U m hU (W i) (hW.1 i).1 (Ji i) (hJ.2.2 i) (τ i)
      (by rw [hfst]; exact hτrec i) ?_
    have hgoodi : ∀ᵐ y ∂Ji i, y.1 ∈ Good :=
      (hJ.2.2 i).2.1.mono fun y h => (show Adm p (W i) y.1 from h).good
    have hgoodf : ∀ᵐ e ∂(Ji i).map Prod.fst, e ∈ Good := ae_map_fst hgoodi hgoodi
    have hle : ∀ᵐ e ∂J.map (fun x => x.1 i), τ i e ≤ e.exitTime (W i) :=
      ae_le_map (hxm i) (hτrec i).1
        (by rw [← hfst]; exact IGBlueprint.Lib.N22_1Fin.aemeasurable_exitTime hgoodf (W i))
        ((hτeq i).mono fun x hx => hx.trans_le (min_le_right _ _))
    rw [← hfst] at hle
    exact ae_of_ae_map measurable_fst.aemeasurable hle
  choose N hN using hlift
  let Fi0 : ℕ → ExitPair U → ℝ × PlaneRay := fun i y =>
    (τ i y.1, liftRay (y.1.noLift (τ i y.1)) (N i y))
  have hF0 : ∀ i, AEMeasurable (Fi0 i) (Ji i) := fun i => (hN i).1
  have hM0 : ∀ i, ∃ M : ExitPair U → Fld U,
      (∀ᵐ y ∂Ji i, (Fi0 i y).2.grounded p m (τ i y.1) (M y)) ∧
      GreenGiven (Ji i) (readSigma (Ji i) (Fi0 i)) Prod.snd M
        (fun y => points U \ y.1.trace (τ i y.1)) := fun i => (hN i).2
  choose M0 hgr hG using hM0
  have hMm0 : ∀ i, AEMeasurable (M0 i) (Ji i) := fun i => (hG i).1
  let Φ : ℕ → ExitPair U → ℝ × PlaneRay := fun i => (hF0 i).mk (Fi0 i)
  have hΦ : ∀ i, Measurable (Φ i) := fun i => (hF0 i).measurable_mk
  let Fm : ℕ → MaxPair U → ℝ × PlaneRay := fun i x => Φ i (x.1 i, x.2)
  let Mm : ℕ → MaxPair U → Fld U := fun i x => (hMm0 i).mk (M0 i) (x.1 i, x.2)
  have hFm : ∀ i, Measurable (Fm i) := fun i => (hΦ i).comp (measurable_piece i)
  have hMm : ∀ i, Measurable (Mm i) := fun i => (hMm0 i).measurable_mk.comp (measurable_piece i)
  have hFae : ∀ᵐ x ∂J, ∀ i, Fm i x = Fi0 i (x.1 i, x.2) := ae_all_iff.2 fun i =>
    (ae_of_ae_map (measurable_piece i).aemeasurable (hF0 i).ae_eq_mk).mono fun x hx => hx.symm
  have hMae : ∀ᵐ x ∂J, ∀ i, Mm i x = M0 i (x.1 i, x.2) := ae_all_iff.2 fun i =>
    (ae_of_ae_map (measurable_piece i).aemeasurable (hMm0 i).ae_eq_mk).mono fun x hx => hx.symm
  let D : ℕ → Set (ℝ × PlaneRay) := fun i => Prod.snd ⁻¹' Stays (W i)
  let E : ℕ → Set (ℝ × PlaneRay) := fun i => D i ∩ ⋂ j ∈ Finset.range i, (D j)ᶜ
  have hD : ∀ i, MeasurableSet (D i) := fun i => measurable_snd (measurableSet_stays (W i))
  have hE : ∀ i, MeasurableSet (E i) := fun i => (hD i).inter
    ((Finset.range i).measurableSet_biInter fun j _ => (hD j).compl)
  have hEmem : ∀ i z, z ∈ E i ↔ z ∈ D i ∧ ∀ j < i, z ∉ D j := fun i z => by
    simp [E]
  have hEd : ∀ i j z, z ∈ E i → z ∈ E j → i = j := fun i j z hi hj => by
    rw [hEmem] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact ((hj.2 i h) hi.1).elim
    · exact h
    · exact ((hi.2 j h) hj.1).elim
  let k : MaxPair U → ℕ := fun x =>
    if h : ∃ i, σ x.1 < (x.1 i).exitTime (W i) then Nat.find h else 0
  have hfacts : ∀ᵐ x ∂J, (∀ i, (Fm i x ∈ E i ↔ k x = i)) ∧
      σ x.1 < (x.1 (k x)).exitTime (W (k x)) ∧
      (∀ i, σ x.1 < (x.1 i).exitTime (W i) → k x ≤ i ∧
        (x.1 (k x)).noLift (σ x.1) = (x.1 i).noLift (σ x.1)) := by
    filter_upwards [hadm, hJ.2.1, hσ.2, ae_all_iff.2 hτeq, hFae] with x ha hc hex hτx hFx
    have hk : k x = Nat.find hex := dif_pos hex
    have hks : σ x.1 < (x.1 (k x)).exitTime (W (k x)) := by rw [hk]; exact Nat.find_spec hex
    have hD' : ∀ i j, j ≤ i → (Fm i x ∈ D j ↔ σ x.1 < (x.1 j).exitTime (W j)) := by
      intro i j hji
      obtain ⟨-, h2, h3⟩ := read_earlier hW hc ha hji
      have h0 := (hW.1 j).1.1
      have hsub : points (W j) ⊆ points (W i) := exhausts_mono hW hji
      have hl := (ha i).leaves_sub h0 hsub
      have hne : (points (W j))ᶜ.Nonempty := by
        rw [nonempty_compl]
        intro h
        have hcpt := (hW.1 j).1.2.2.1
        rw [h, closure_univ] at hcpt
        exact noncompact_univ ℂ hcpt
      have hs : Fm i x ∈ D j ↔ τ i (x.1 i) < (x.1 i).exitTime (W j) := by
        rw [hFx i]
        exact stays_iff h0 hne (ha i).continuous_η (ha i).tendsto hl.1 hl.2 (fun u => rfl)
      rw [hs, hτx i, ← h2]
      constructor
      · intro h
        rcases min_lt_iff.1 h with h | h
        · exact h
        · exact absurd h (not_lt.2 h3)
      · exact fun h => (min_le_left _ _).trans_lt h
    refine ⟨fun i => ?_, hks, fun i hi => ?_⟩
    · rw [hEmem, hk, Nat.find_eq_iff hex, hD' i i le_rfl]
      exact and_congr_right fun _ => forall₂_congr fun j hj => not_congr (hD' i j hj.le)
    · have hki : k x ≤ i := by rw [hk]; exact Nat.find_min' hex hi
      refine ⟨hki, ?_⟩
      obtain ⟨h1, -, -⟩ := read_earlier hW hc ha hki
      calc (x.1 (k x)).noLift (σ x.1)
          = ((x.1 i).absolute ((x.1 (k x)).exitTime (W (k x)))).noLift (σ x.1) :=
            congrArg (fun z => PlaneRay.noLift z (σ x.1)) h1
        _ = (x.1 i).noLift (σ x.1) := noLift_absolute _ hks.le
  -- the first window which the path has not left, chosen measurably
  have hpk : ∀ x : MaxPair U, ∃ n, Fm n x ∈ E n ∨ ((∀ i, Fm i x ∉ E i) ∧ n = 0) := fun x => by
    by_cases h : ∃ i, Fm i x ∈ E i
    · obtain ⟨i, hi⟩ := h; exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr ⟨fun i hi => h ⟨i, hi⟩, rfl⟩⟩
  let kk : MaxPair U → ℕ := fun x => Nat.find (hpk x)
  have hkk : Measurable kk := measurable_find hpk fun n => by
    have : {x : MaxPair U | Fm n x ∈ E n ∨ ((∀ i, Fm i x ∉ E i) ∧ n = 0)} =
        Fm n ⁻¹' E n ∪ ((⋂ i, (Fm i ⁻¹' E i)ᶜ) ∩ {_x | n = 0}) := by
      ext x; simp
    rw [this]
    exact (hFm n (hE n)).union
      ((MeasurableSet.iInter fun i => (hFm i (hE i)).compl).inter (MeasurableSet.const _))
  let F : MaxPair U → ℝ × PlaneRay := fun x => Fm (kk x) x
  let M : MaxPair U → Fld U := fun x => Mm (kk x) x
  have hF : Measurable F :=
    (measurable_from_prod_countable_left (f := fun q : MaxPair U × ℕ => Fm q.2 q.1)
      (fun n => hFm n)).comp (measurable_id.prodMk hkk)
  have hM : Measurable M :=
    (measurable_from_prod_countable_left (f := fun q : MaxPair U × ℕ => Mm q.2 q.1)
      (fun n => hMm n)).comp (measurable_id.prodMk hkk)
  have hkkk : ∀ᵐ x ∂J, kk x = k x := by
    filter_upwards [hfacts] with x hx
    have h1 : Fm (k x) x ∈ E (k x) := (hx.1 (k x)).2 rfl
    rcases Nat.find_spec (hpk x) with h | h
    · exact ((hx.1 _).1 h).symm
    · exact (h.1 _ h1).elim
  have hFk : ∀ᵐ x ∂J, F x = Fm (k x) x ∧ M x = Mm (k x) x := hkkk.mono fun x hx =>
    ⟨by show Fm (kk x) x = _; rw [hx], by show Mm (kk x) x = _; rw [hx]⟩
  -- the values at the chosen window
  have hval : ∀ᵐ x ∂J, F x = (σ x.1, liftRay ((x.1 (k x)).noLift (σ x.1))
        (N (k x) (x.1 (k x), x.2))) ∧ τ (k x) (x.1 (k x)) = σ x.1 := by
    filter_upwards [hfacts, hFk, hFae, ae_all_iff.2 hτeq] with x hx hk hFx hτx
    have ht : τ (k x) (x.1 (k x)) = σ x.1 := (hτx (k x)).trans (min_eq_left hx.2.1.le)
    refine ⟨?_, ht⟩
    rw [hk.1, hFx (k x)]
    show (τ (k x) (x.1 (k x)), _) = _
    rw [ht]
  refine ⟨F, M, hF.aemeasurable, ?_, hM.aemeasurable, ?_, ?_⟩
  · have hgr' : ∀ᵐ x ∂J, ∀ i, (Fi0 i (x.1 i, x.2)).2.grounded p m (τ i (x.1 i))
        (M0 i (x.1 i, x.2)) :=
      ae_all_iff.2 fun i => ae_of_ae_map (measurable_piece i).aemeasurable (hgr i)
    filter_upwards [hfacts, hval, hFk, hMae, hgr', hFae] with x hx hv hk hMx hg hFx
    refine ⟨by rw [hv.1], fun i hi => ?_, ?_⟩
    · refine ⟨N (k x) (x.1 (k x), x.2), ?_⟩
      rw [hv.1, ← (hx.2.2 i hi).2]
    · have h := hg (k x)
      rw [← hFx (k x), ← hk.1, ← hMx (k x), ← hk.2, hv.2] at h
      exact h
  · intro B hB
    have hC : ∀ i, ∃ C : Set (ℝ × PlaneRay), MeasurableSet C ∧
        ∀ᵐ y ∂Ji i, y ∈ M0 i ⁻¹' B ↔ Fi0 i y ∈ C := fun i => by
      obtain ⟨S, hS, hSe⟩ := (hG i).2.1 B hB
      obtain ⟨-, C, hC, hSC⟩ := mem_readSigma.1 hS
      refine ⟨C, hC, ?_⟩
      filter_upwards [hSe, hSC] with y h1 h2
      exact h1.trans h2
    choose C hCm hCe using hC
    let C' : Set (ℝ × PlaneRay) := ⋃ i, C i ∩ E i
    have hC' : MeasurableSet C' := MeasurableSet.iUnion fun i => (hCm i).inter (hE i)
    refine ⟨F ⁻¹' C', mem_readSigma.2 ⟨hF hC', C', hC', Eventually.of_forall fun _ => Iff.rfl⟩,
      ?_⟩
    have hCe' : ∀ᵐ x ∂J, ∀ i, (x.1 i, x.2) ∈ M0 i ⁻¹' B ↔ Fi0 i (x.1 i, x.2) ∈ C i :=
      ae_all_iff.2 fun i => ae_of_ae_map (measurable_piece i).aemeasurable (hCe i)
    filter_upwards [hfacts, hFk, hMae, hFae, hCe'] with x hx hk hMx hFx hce
    have hm : F x ∈ E (k x) := by rw [hk.1]; exact (hx.1 (k x)).2 rfl
    have h1 : M x ∈ B ↔ F x ∈ C (k x) := by
      rw [hk.2, hk.1, hMx (k x), hFx (k x)]
      exact hce (k x)
    show M x ∈ B ↔ F x ∈ C'
    rw [h1]
    refine ⟨fun h => mem_iUnion.2 ⟨k x, h, hm⟩, fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [hEd _ _ _ hm hi.2]
    exact hi.1
  · intro φ
    have hfm : Measurable (fun x : MaxPair U => cis (x.2 φ)) :=
      continuous_cis'.measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)
    have hf : Integrable (fun x : MaxPair U => cis (x.2 φ)) J :=
      Integrable.of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall fun x => (norm_cis1 _).le)
    let f0 : ExitPair U → ℂ := fun y => cis (y.2 φ)
    have hf0m : Measurable f0 :=
      continuous_cis'.measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)
    let c : ℕ → ExitPair U → ℂ := fun i y =>
      charGaussian (M0 i y φ) (greenCov (points U \ y.1.trace (τ i y.1)) φ φ)
    have hψ : ∀ i, ∃ ψ : ℝ × PlaneRay → ℂ, Measurable ψ ∧
        (∀ᵐ y ∂Ji i, ψ (Φ i y) = c i y) ∧ (∀ᵐ y ∂Ji i, ‖ψ (Φ i y)‖ ≤ 1) ∧
        ∀ C, MeasurableSet C → ∫ y in Φ i ⁻¹' C, ψ (Φ i y) ∂Ji i = ∫ y in Φ i ⁻¹' C, f0 y ∂Ji i := by
      intro i
      haveI := hJi i
      have hf0 : Integrable f0 (Ji i) :=
        Integrable.of_bound hf0m.aestronglyMeasurable 1
          (Eventually.of_forall fun y => (norm_cis1 _).le)
      have hm : MeasurableSpace.comap (Φ i) inferInstance ≤
          (inferInstance : MeasurableSpace (ExitPair U)) := (hΦ i).comap_le
      have h1 : (Ji i)[f0 | readSigma (Ji i) (Fi0 i)] =ᵐ[Ji i] c i := (hG i).2.2 φ
      have h2 : (Ji i)[f0 | readSigma (Ji i) (Φ i)] =ᵐ[Ji i]
          (Ji i)[f0 | MeasurableSpace.comap (Φ i) inferInstance] := by
        refine IGBlueprint.PrintedIV.Member.condExp_eq_of_ae_sets ?_ (IGBlueprint.Lib.N21_3.readSigma_le _ _) (fun s hs => ?_) hf0
        · rintro s ⟨C, hC, rfl⟩
          exact mem_readSigma.2 ⟨hΦ i hC, C, hC, Eventually.of_forall fun _ => Iff.rfl⟩
        · obtain ⟨-, C, hC, h⟩ := mem_readSigma.1 hs
          exact ⟨Φ i ⁻¹' C, ⟨C, hC, rfl⟩, eventuallyEq_set.2 h⟩
      rw [readSigma_congr (hF0 i).ae_eq_mk] at h1
      have h3 := h2.symm.trans h1
      have hsm : StronglyMeasurable[MeasurableSpace.comap (Φ i) inferInstance]
          ((Ji i)[f0 | MeasurableSpace.comap (Φ i) inferInstance]) := stronglyMeasurable_condExp
      obtain ⟨ψ, hψm, hψe⟩ := hsm.measurable.exists_eq_measurable_comp
      have hψy : ∀ y, ψ (Φ i y) = ((Ji i)[f0 | MeasurableSpace.comap (Φ i) inferInstance]) y :=
        fun y => (congrFun hψe y).symm
      refine ⟨ψ, hψm, h3.mono fun y hy => (hψy y).trans hy, ?_, fun C hC => ?_⟩
      · have hn : (fun y => ‖f0 y‖) = fun _ => (1 : ℝ) := funext fun y => norm_cis1 _
        filter_upwards [norm_condExp_le (m := MeasurableSpace.comap (Φ i) inferInstance)
          (μ := Ji i) f0] with y hy
        rw [hn, condExp_const hm] at hy
        rw [hψy]; exact hy
      · simp only [hψy]
        exact setIntegral_condExp hm hf0 ⟨C, hC, rfl⟩
    choose ψ hψm hψc hψ1 hψi using hψ
    refine (condExp_glue J Fm E hE hEd F hF k
      (by filter_upwards [hfacts, hFk] with x hx hk; exact ⟨hk.1, hx.1⟩)
      _ hf ψ hψm (fun i => ae_of_ae_map (measurable_piece i).aemeasurable (hψ1 i))
      (fun i C hC => ?_) _ ?_).symm
    · have hs : MeasurableSet (Φ i ⁻¹' C) := hΦ i hC
      have h := hψi i C hC
      have e1 := setIntegral_map (μ := J) (g := fun x : MaxPair U => ((x.1 i, x.2) : ExitPair U))
        (f := fun y => ψ i (Φ i y)) hs ((hψm i).comp (hΦ i)).aestronglyMeasurable
        (measurable_piece i).aemeasurable
      have e2 := setIntegral_map (μ := J) (g := fun x : MaxPair U => ((x.1 i, x.2) : ExitPair U))
        (f := f0) hs hf0m.aestronglyMeasurable (measurable_piece i).aemeasurable
      exact e1.symm.trans (h.trans e2)
    · have hψc' : ∀ᵐ x ∂J, ∀ i, ψ i (Φ i (x.1 i, x.2)) = c i (x.1 i, x.2) :=
        ae_all_iff.2 fun i => ae_of_ae_map (measurable_piece i).aemeasurable (hψc i)
      filter_upwards [hval, hFk, hMae, hψc'] with x hv hk hMx hψx
      have htr : (F x).2.trace (σ x.1) = (x.1 (k x)).trace (τ (k x) (x.1 (k x))) := by
        rw [hv.1, hv.2]
        unfold PlaneRay.trace
        congr 1
        refine Set.image_congr fun u hu => ?_
        show (x.1 (k x)).η (min (σ x.1) u) = (x.1 (k x)).η u
        rw [min_eq_right (mem_Iic.1 hu)]
      show charGaussian (M x φ) (greenCov (points U \ (F x).2.trace (σ x.1)) φ φ) =
        ψ (k x) (Φ (k x) (x.1 (k x), x.2))
      rw [hψx (k x), htr, hk.2, hMx (k x)]

end IGBlueprint.PrintedIV.Exhaust
