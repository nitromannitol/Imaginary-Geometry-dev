import IGBlueprint.Lib.N27_3_Flat
import IGBlueprint.Lib.N27_1_FamilyLog
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N27_1_ArcSample
import IGBlueprint.Lib.N22_1StopPull
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1PosteriorRead
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1_ReadLogStage
import IGBlueprint.Lib.N30_1SelectedCut

/-! Node 27.3: the countable cover by compactly stopped traces of the
receiver. A label is two rational times and one stage. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib

/-- The closed set read from a record at stage `m`. -/
def recordTrace (z : ℂ) (m : ℕ) (y : ℝ × Ray) : Set ℂ :=
  closure ((fun s => (N20_0.planeContinuous (y.2 m)).η s + z) '' Iic y.1)

theorem measurable_recordEta (m : ℕ) {s : ℝ × Ray → ℝ} (hs : Measurable s) :
    Measurable (fun y : ℝ × Ray => (N20_0.planeContinuous (y.2 m)).η (s y)) :=
  (N20_0.measurable_planeEval (R := fun y : ℝ × Ray => N20_0.planeContinuous (y.2 m))
    (N20_0.measurable_planeContinuous.comp ((measurable_pi_apply m).comp measurable_snd))
    (fun y => N20_0.planeContinuous_cont _) hs).2.2

theorem recordTrace_hits (z : ℂ) (m : ℕ) (A : Set ℂ) (hA : IsCompact A) :
    MeasurableSet {y : ℝ × Ray | A ⊆ (recordTrace z m y)ᶜ} := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  set f : ℝ × Ray → ℝ → ℂ := fun y s => (N20_0.planeContinuous (y.2 m)).η s + z with hf
  have hfc (y : ℝ × Ray) : Continuous (f y) :=
    (N20_0.planeContinuous_cont (y.2 m)).1.2.add continuous_const
  have hg (y : ℝ × Ray) : Continuous (fun s => infDist (f y s) A) :=
    (continuous_infDist_pt A).comp (hfc y)
  have key (y : ℝ × Ray) : A ⊆ (recordTrace z m y)ᶜ ↔
      ∃ k : ℕ, 1 / ((k : ℝ) + 1) ≤ infDist (f y y.1) A ∧
        ∀ q : ℚ, (q : ℝ) < y.1 → 1 / ((k : ℝ) + 1) ≤ infDist (f y q) A := by
    constructor
    · intro h
      have hS : (f y '' Iic y.1).Nonempty := nonempty_Iic.image _
      have hpos : ∀ a ∈ A, 0 < infDist a (closure (f y '' Iic y.1)) := fun a ha =>
        (isClosed_closure.notMem_iff_infDist_pos hS.closure).1 (h ha)
      obtain ⟨a0, ha0, hmin⟩ := hA.exists_isMinOn hne
        (continuous_infDist_pt (closure (f y '' Iic y.1))).continuousOn
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hpos a0 ha0)
      have hw (s : ℝ) (hs : s ≤ y.1) : 1 / ((k : ℝ) + 1) ≤ infDist (f y s) A := by
        refine (le_infDist hne).2 fun a ha => hk.le.trans ((hmin ha).trans ?_)
        rw [dist_comm]
        exact infDist_le_dist_of_mem (subset_closure ⟨s, hs, rfl⟩)
      exact ⟨k, hw _ le_rfl, fun q hq => hw _ hq.le⟩
    · rintro ⟨k, h1, h2⟩ a ha hc
      have hall : ∀ s ≤ y.1, 1 / ((k : ℝ) + 1) ≤ infDist (f y s) A := by
        intro s hs
        rcases hs.lt_or_eq with hs | rfl
        · have hcl : IsClosed {t | 1 / ((k : ℝ) + 1) ≤ infDist (f y t) A} :=
            isClosed_le continuous_const (hg y)
          have hsub : Iio y.1 ⊆ closure (Iio y.1 ∩ range ((↑) : ℚ → ℝ)) :=
            (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Iio
          exact hcl.closure_subset_iff.2 (by
            rintro _ ⟨ht, q, rfl⟩
            exact h2 q ht) (hsub hs)
        · exact h1
      have hcl : IsClosed {w : ℂ | 1 / ((k : ℝ) + 1) ≤ infDist w A} :=
        isClosed_le continuous_const (continuous_infDist_pt A)
      have h3 : 1 / ((k : ℝ) + 1) ≤ infDist a A := hcl.closure_subset_iff.2
        (by rintro _ ⟨s, hs, rfl⟩; exact hall s hs) hc
      rw [infDist_zero_of_mem ha] at h3
      exact absurd h3 (not_le.2 (by positivity))
  have hm1 (s : ℝ × Ray → ℝ) (hs : Measurable s) :
      Measurable (fun y : ℝ × Ray => infDist (f y (s y)) A) :=
    (continuous_infDist_pt A).measurable.comp
      ((measurable_recordEta m hs).add measurable_const)
  have he : {y : ℝ × Ray | A ⊆ (recordTrace z m y)ᶜ} =
      ⋃ k : ℕ, {y | 1 / ((k : ℝ) + 1) ≤ infDist (f y y.1) A} ∩
        ⋂ q : ℚ, ({y : ℝ × Ray | y.1 ≤ q} ∪ {y | 1 / ((k : ℝ) + 1) ≤ infDist (f y q) A}) := by
    ext y
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union]
    rw [key y]
    refine exists_congr fun k => and_congr_right fun _ => forall_congr' fun q => ?_
    rw [imp_iff_not_or, not_lt]
  rw [he]
  refine MeasurableSet.iUnion fun k => (measurableSet_le measurable_const
    (hm1 _ measurable_fst)).inter (MeasurableSet.iInter fun q => ?_)
  exact (measurableSet_le measurable_fst measurable_const).union
    (measurableSet_le measurable_const (hm1 _ measurable_const))

theorem hitPast_addIndex {V : Window} (e : PlaneRay) (i : ℤ) :
    e.addIndex i ∈ N22_1.hitPast V ↔ e ∈ N22_1.hitPast V := by
  constructor
  · rintro ⟨h, ht⟩
    refine ⟨⟨?_, h.2.1, h.2.2⟩, ht⟩
    have h1 : Continuous (fun s => e.U s + i * fullTurn) := h.1
    exact (h1.sub (continuous_const (y := (i : ℝ) * fullTurn))).congr fun s =>
      add_sub_cancel_right _ _
  · rintro ⟨h, ht⟩
    exact ⟨⟨h.1.add continuous_const, h.2.1, h.2.2⟩, ht⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- The compactly stopped receiver traces cover every fresh interval. -/
theorem cover {b : Background} {k θ : ℝ} {P : Measure Ω} {z : ℕ → ℂ}
    {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) :
    ∃ (T : ℕ → Ω → ℝ) (s : ℕ → ℝ) (K : ℕ → ℝ × Ray → Set ℂ) (p : ℕ → ℝ × Ray → ℂ),
    let R := fun j => Ray.markedRecord (around b.U (z 0)) (fun x => γ x 0) (T j)
    (∀ j, Ray.individual (around b.U (z 0)) P (fun x => γ x 0) (T j)) ∧
    (∀ j, AEMeasurable (R j) P) ∧ (∀ j x, IsClosed (K j x)) ∧
    (∀ j A, IsCompact A → MeasurableSet {x | A ⊆ (K j x)ᶜ}) ∧ (∀ j, Measurable (p j)) ∧
    ∀ᵐ x ∂P, let a := Passage.ray b.U (z 0) (γ x 0) k θ;
      ∀ r u v, r < u → u < v → (r < v ∧ Icc r v ⊆ a.I ∧ ∀ y ∈ Icc r v, a.fresh y) →
        ∀ O ∈ 𝓝 (a.pos r), ∃ j,
          K j (R j x) = a.earlier (T j x) ∧ p j (R j x) = a.pos (s j) ∧
          s j ∈ Ioo r u ∧ s j < T j x ∧ v ≤ T j x ∧
          a.isolatedIn (a.I ∩ Iic (T j x)) (s j) ∧
          a.pos (s j) ∈ points b.U ∧ a.pos (s j) ≠ z 0 ∧ O ∈ 𝓝 (a.pos (s j)) ∧
          (∃ F : Flattening, F.straight a (s j)) ∧
          a.earlier v ⊆ insert (z 0) (a.pos '' (a.I ∩ Iic v)) := by
  set V : Window := around b.U (z 0) with hV
  let e : ℕ ≃ ℚ × ℚ × ℕ := (Denumerable.eqv (ℚ × ℚ × ℕ)).symm
  let T : ℕ → Ω → ℝ := fun j x =>
    min ((e j).2.1 : ℝ) (Ray.endTime V (γ x 0) (e j).2.2)
  have hγ : AEMeasurable (fun x => γ x 0) P := (hf.2.2.2.2.1 0).2.1
  obtain ⟨hreg, hcons, hExh⟩ := N27_1.LabelRegular hf 0
  have hlog := N27_1.FamilyLog hf
  -- measurable versions of the stages
  have hstage (n : ℕ) : ∃ G : Ω → PlaneRay, Measurable G ∧ (fun x => γ x 0 n) =ᵐ[P] G ∧
      ∀ᵐ x ∂P, G x ∈ N20_0.planeCont := by
    have hn : AEMeasurable (fun x => γ x 0 n) P :=
      (measurable_pi_apply n).comp_aemeasurable hγ
    refine ⟨hn.mk _, hn.measurable_mk, hn.ae_eq_mk, ?_⟩
    filter_upwards [hn.ae_eq_mk, hreg] with x hx hr
    rw [← hx]
    exact (hr n).1
  have hend (n : ℕ) : AEMeasurable (fun x => Ray.endTime V (γ x 0) n) P := by
    obtain ⟨G, hG, hae, hc⟩ := hstage n
    refine (N22_1.aemeasurable_exitTime hG hc (exhauster V n)).congr ?_
    filter_upwards [hae] with x hx
    show (G x).exitTime _ = (γ x 0 n).exitTime _
    rw [← hx]
  have hT (j : ℕ) : AEMeasurable (T j) P := aemeasurable_const.min (hend _)
  have habs (n : ℕ) {t : Ω → ℝ} (ht : AEMeasurable t P) :
      AEMeasurable (fun x => (γ x 0 n).absolute (t x)) P := by
    obtain ⟨G, hG, hae, hc⟩ := hstage n
    refine (N22_1.aemeasurable_absolute hG hc ht).congr ?_
    filter_upwards [hae] with x hx
    rw [← hx]
  have hind (t : Ω → ℝ) (ht : AEMeasurable t P) : AEMeasurable (fun x =>
      if V = ⊤ then (γ x 0 0).index (min (t x) (Ray.endTime V (γ x 0) 0)) else 0) P := by
    by_cases htop : V = ⊤
    · simp only [if_pos htop]
      obtain ⟨G, hG, hae, hc⟩ := hstage 0
      refine (N22_1.aemeasurable_index hG hc (ht.min (hend 0))).congr ?_
      filter_upwards [hae] with x hx
      rw [← hx]
    · simp only [if_neg htop]
      exact aemeasurable_const
  have hR (j : ℕ) : AEMeasurable (Ray.markedRecord V (fun x => γ x 0) (T j)) P := by
    refine (hT j).prodMk (aemeasurable_pi_iff.2 fun i => ?_)
    exact N26_1.measurable_addIndex.comp_aemeasurable
      ((habs i (hT j)).prodMk (hind _ (hT j)).neg)
  refine ⟨T, fun j => ((e j).1 : ℝ), fun j => recordTrace (z 0) (e j).2.2,
    fun j y => (N20_0.planeContinuous (y.2 (e j).2.2)).η ((e j).1 : ℝ) + z 0, ?_⟩
  refine ⟨fun j => ⟨⟨hT j, fun t => ?_⟩, ?_⟩, hR, fun j x => isClosed_closure,
    fun j A hA => recordTrace_hits _ _ A hA,
    fun j => (measurable_recordEta _ measurable_const).add measurable_const, ?_⟩
  · by_cases hq : ((e j).2.1 : ℝ) ≤ t
    · refine ⟨univ, MeasurableSet.univ, ae_of_all _ fun x => ?_⟩
      exact iff_of_true ((min_le_left _ _).trans hq) (mem_univ _)
    refine ⟨(fun x => Ray.history V (γ x 0) t (e j).2.2) ⁻¹' N22_1.hitPast (exhauster V (e j).2.2),
      MeasurableSpace.measurableSet_comap.2 ⟨(fun H : Ray => H (e j).2.2) ⁻¹' N22_1.hitPast
        (exhauster V (e j).2.2), measurable_pi_apply (e j).2.2
          (N22_1.measurableSet_hitPast _), rfl⟩, ?_⟩
    filter_upwards [hreg, hcons] with x hr hc
    set n := (e j).2.2
    have hst := (hc n).1
    have h1 : T j x ≤ t ↔ Ray.endTime V (γ x 0) n ≤ t := by
      simp only [T, min_le_iff, hq, false_or, n]
    show T j x ≤ t ↔ (Ray.history V (γ x 0) t n) ∈ N22_1.hitPast (exhauster V n)
    refine h1.trans (Iff.symm ?_)
    refine (hitPast_addIndex _ _).trans ?_
    exact N22_1.hitPast_absolute_iff (hr n).1 hst.1 hst.2.1
  · exact ae_of_all _ fun x => ⟨(e j).2.2, min_le_right _ _⟩
  filter_upwards [hreg, hcons, hlog] with x hr hc hl
  intro a r u v hru huv hfresh O hO
  obtain ⟨hrv, hsub, hfr⟩ := hfresh
  have hsample := N27_1.ArcSample (hl 0) k θ
  obtain ⟨⟨hIo, -, hIic, hac, hlim, hne⟩, hpos⟩ := hsample
  change IsOpen a.I at hIo
  change ∀ t ∈ a.I, Iic t ⊆ a.I at hIic
  change ContinuousOn a.pos a.I at hac
  change Tendsto a.pos atBot (𝓝 (z 0)) at hlim
  change ∀ t ∈ a.I, a.pos t ≠ z 0 ∧ a.localArc t at hne
  change ∀ t ∈ a.I, a.pos t = Ray.atPoint b.U (z 0) (γ x 0) t at hpos
  -- the stage containing `v`
  have hvI : v ∈ a.I := hsub ⟨hrv.le, le_rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, v < Ray.endTime V (γ x 0) n := by
    obtain ⟨n, hn⟩ : Ray.live V (γ x 0) v := hvI
    exact ⟨n + 1, hn.trans_lt (N27_1.StageOrder hExh hc hr n).1⟩
  have hIicv : Iic v ⊆ a.I := hIic v hvI
  -- the seed time
  have hrI : r ∈ a.I := hsub ⟨le_rfl, hrv.le⟩
  have hca : ContinuousAt a.pos r := hac.continuousAt (hIo.mem_nhds hrI)
  have hW : a.pos ⁻¹' interior O ∈ 𝓝 r :=
    hca.preimage_mem_nhds (interior_mem_nhds.2 hO)
  obtain ⟨l, w, ⟨hlr, hrw⟩, hlw⟩ := mem_nhds_iff_exists_Ioo_subset.1 hW
  obtain ⟨q, hrq, hq⟩ := exists_rat_btwn (lt_min hru hrw)
  have hqu : (q : ℝ) < u := hq.trans_le (min_le_left _ _)
  have hqv : (q : ℝ) < v := hqu.trans huv
  have hqI : (q : ℝ) ∈ a.I := hIicv hqv.le
  have hqfr : a.fresh q := hfr q ⟨hrq.le, hqv.le⟩
  have hqO : O ∈ 𝓝 (a.pos q) :=
    mem_interior_iff_mem_nhds.1 (hlw ⟨hlr.trans hrq, hq.trans_le (min_le_right _ _)⟩)
  -- no return to the seed point up to `v`
  have hnoret (t : ℝ) (hqt : (q : ℝ) < t) (htv : t ≤ v) : a.pos t ≠ a.pos q := by
    intro heq
    have htfr := hfr t ⟨(hrq.trans hqt).le, htv⟩
    refine htfr.2.2 (Ioi (q : ℝ)) (Ioi_mem_nhds hqt) (subset_closure ?_)
    exact ⟨q, ⟨⟨hqI, hqt.le⟩, lt_irrefl (q : ℝ)⟩, heq.symm⟩
  -- a later cut keeps the seed isolated
  obtain ⟨q1, hvq1, hq1n, hq1far⟩ : ∃ q1 : ℚ, v < q1 ∧ (q1 : ℝ) < Ray.endTime V (γ x 0) n ∧
      ∀ t ∈ Icc v (q1 : ℝ), t ∈ a.I ∧ a.pos t ≠ a.pos q := by
    have h1 : ∀ᶠ t in 𝓝 v, t ∈ a.I ∧ a.pos t ≠ a.pos q := by
      refine Filter.Eventually.and (show ∀ᶠ t in 𝓝 v, t ∈ a.I from hIo.mem_nhds hvI) ?_
      exact (hac.continuousAt (hIo.mem_nhds hvI)).eventually_ne (hnoret v hqv le_rfl)
    obtain ⟨l', w', ⟨hl', hw'⟩, hlw'⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
    obtain ⟨q1, h2, h3⟩ := exists_rat_btwn (lt_min hn hw')
    exact ⟨q1, h2, h3.trans_le (min_le_left _ _), fun t ht => hlw'
      ⟨hl'.trans_le ht.1, ht.2.trans_lt (h3.trans_le (min_le_right _ _))⟩⟩
  set j := e.symm (q, q1, n) with hj
  have hej : e j = (q, q1, n) := e.apply_symm_apply _
  have hTj : T j x = q1 := by
    simp only [T, hej]
    exact min_eq_left hq1n.le
  have hIicq1 : Iic (q1 : ℝ) ⊆ a.I := hIic _ (hq1far q1 ⟨hvq1.le, le_rfl⟩).1
  have hIq1 : a.I ∩ Iic (q1 : ℝ) = Iic (q1 : ℝ) := inter_eq_right.2 hIicq1
  -- positions read from the stage
  have hread (t : ℝ) (ht : t ≤ q1) : a.pos t = (γ x 0 n).η t + z 0 := by
    have htn : t ≤ Ray.endTime V (γ x 0) n := ht.trans hq1n.le
    rw [hpos t (hIicq1 ht)]
    have hrd := (N27_1.ReadLogStage (fun m => N27_1.StageOrder hExh hc hr m) (n := n) (t := t) htn).2
    show (Ray.atClock (around b.U (z 0)) (γ x 0) t).η t + z 0 = _
    rw [← hV, hrd]
    show (γ x 0 n).η (min t t) + z 0 = _
    rw [min_self]
  have hplane (t : ℝ) : N20_0.planeContinuous (Ray.history V (γ x 0) t n) =
      Ray.history V (γ x 0) t n := by
    have hmin : Continuous (min t) := continuous_const.min continuous_id
    refine if_pos ?_
    exact ⟨⟨((hr n).1.1.1.comp hmin).add continuous_const, (hr n).1.1.2.comp hmin⟩,
      (hr n).1.2.comp hmin⟩
  have hhist (t s : ℝ) (hs : s ≤ t) :
      (N20_0.planeContinuous (Ray.history V (γ x 0) t n)).η s = (γ x 0 n).η s := by
    rw [hplane]
    show (γ x 0 n).η (min t s) = _
    rw [min_eq_right hs]
  have hqq1 : (q : ℝ) ≤ q1 := (hqv.trans hvq1).le
  refine ⟨j, ?_, ?_, ?_⟩
  · show closure _ = closure (a.pos '' (a.I ∩ Iic (T j x)))
    simp only [Ray.markedRecord, hej, hTj, hIq1]
    congr 1
    refine image_congr fun t ht => ?_
    rw [hhist _ t ht, hread t ht]
  · show (N20_0.planeContinuous (Ray.history V (γ x 0) (T j x) (e j).2.2)).η ((e j).1 : ℝ) + z 0 =
      a.pos ((e j).1 : ℝ)
    simp only [hej, hTj]
    rw [hhist _ _ hqq1, hread _ hqq1]
  simp only [hej, hTj]
  refine ⟨⟨hrq, hqu⟩, hqv.trans hvq1, hvq1.le, ?_, ?_, (hne _ hqI).1, hqO,
    exists_straight (hne _ hqI).2, ?_⟩
  · -- isolation up to the later cut
    rw [hIq1]
    refine ⟨(hne _ hqI).2, hqq1, fun N hN hcl => ?_⟩
    have hsplit : a.pos '' (Iic (q1 : ℝ) \ N) ⊆
        a.pos '' ((a.I ∩ Iic (q : ℝ)) \ N) ∪ a.pos '' (Icc (q : ℝ) v \ interior N) ∪
          a.pos '' Icc v (q1 : ℝ) := by
      rintro _ ⟨t, ⟨ht, htN⟩, rfl⟩
      rcases le_total t (q : ℝ) with h1 | h1
      · exact Or.inl (Or.inl ⟨t, ⟨⟨hIicq1 ht, h1⟩, htN⟩, rfl⟩)
      rcases le_total t v with h2 | h2
      · exact Or.inl (Or.inr ⟨t, ⟨⟨h1, h2⟩, fun h => htN (interior_subset h)⟩, rfl⟩)
      exact Or.inr ⟨t, ⟨h2, ht⟩, rfl⟩
    have hK1 : IsCompact (a.pos '' (Icc (q : ℝ) v \ interior N)) :=
      (isCompact_Icc.diff isOpen_interior).image_of_continuousOn
        (hac.mono (diff_subset.trans (Icc_subset_Iic_self.trans hIicv)))
    have hK2 : IsCompact (a.pos '' Icc v (q1 : ℝ)) :=
      isCompact_Icc.image_of_continuousOn (hac.mono (Icc_subset_Iic_self.trans hIicq1))
    have h1 := closure_mono hsplit hcl
    rw [closure_union, closure_union, hK1.isClosed.closure_eq, hK2.isClosed.closure_eq] at h1
    rcases h1 with (h1 | ⟨t, ht, heq⟩) | ⟨t, ht, heq⟩
    · exact hqfr.2.2 N hN h1
    · refine hnoret t (lt_of_le_of_ne ht.1.1 fun hc => ?_) ht.1.2 heq
      exact ht.2 (hc ▸ mem_interior_iff_mem_nhds.2 hN)
    · exact (hq1far t ht).2 heq
  · -- the seed point is in the window
    rw [hread _ hqq1]
    have hst := (hc n).1
    have h1 : (γ x 0 n).η q ∈ points (exhauster V n) :=
      hst.2.1 _ (hqv.trans hn)
    have h2 : points (exhauster V n) ⊆ points V := by
      conv_rhs => rw [← hExh.2]
      exact subset_iUnion (fun i => points (exhauster V i)) n
    exact N30_1SelectedCut.mem_around_iff.1 (h2 h1)
  · -- the earlier set up to `v`
    have hcomp : IsCompact (insert (z 0) (a.pos '' Iic v)) := by
      rw [isCompact_iff_finite_subcover]
      intro ι U hU hcov
      obtain ⟨i0, hi0⟩ := mem_iUnion.1 (hcov (mem_insert (z 0) _))
      have hev : ∀ᶠ s in atBot, a.pos s ∈ U i0 := hlim ((hU i0).mem_nhds hi0)
      obtain ⟨s0, hs0⟩ := eventually_atBot.1 hev
      have hK : IsCompact (a.pos '' Icc s0 v) :=
        isCompact_Icc.image_of_continuousOn (hac.mono (Icc_subset_Iic_self.trans hIicv))
      obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hU
        ((image_mono Icc_subset_Iic_self).trans ((subset_insert _ _).trans hcov))
      refine ⟨insert i0 F, ?_⟩
      rintro w (rfl | ⟨s, hs, rfl⟩)
      · exact mem_biUnion (Finset.mem_insert_self _ _) hi0
      · rcases le_total s s0 with hss | hss
        · exact mem_biUnion (Finset.mem_insert_self _ _) (hs0 s hss)
        · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (hF ⟨s, ⟨hss, hs⟩, rfl⟩)
          exact mem_biUnion (Finset.mem_insert_of_mem hi) hwi
    show closure (a.pos '' (a.I ∩ Iic v)) ⊆ _
    rw [inter_eq_right.2 hIicv]
    exact closure_minimal (subset_insert _ _) hcomp.isClosed

end IGBlueprint.Lib.N27_3
