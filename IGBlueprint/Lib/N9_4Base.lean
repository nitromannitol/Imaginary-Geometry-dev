import IGBlueprint.Lib.N9_4Defs
import IGBlueprint.S07
import IGBlueprint.Lib.N6_2Germ
import IGBlueprint.Lib.N5_2PocketLanding
import IGBlueprint.Lib.N15_2Fill
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N2_7Life
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N8_2Mirror
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N5_1Full

/-! The base case of node 9.4: two walls with no one-sided weight. The only
case not supplied by an earlier node is that both terminal totals are at most
`-2`; it is the named piece `TwoEnds`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_4

/-- The chordal curve of `w` almost surely touches a ray or misses the pole. -/
def Miss (k : ℝ) (w : Word) : Prop :=
  ∀ᵐ c ∂chordal k w, ¬ (c.finish = pole ∧ ∀ s : Side, Disjoint c.trace s.physicalRay)

/-- Both terminal totals at or below the continuation threshold. -/
def BothThreshold (k : ℝ) : Prop :=
  ∀ w : Word, w.ready → (∀ s, avoid k ≤ w.cum s 0) → (∀ s, w.total s ≤ -2) → Miss k w

theorem ae_gen {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw k w, a.generated ∧ Continuous a.W ∧ a.W 0 = 0 := by
  have hgen_c := N4_6Gen.ae_gen_of_coupled
    (Classical.epsilon_spec (n2_3.1 k hk w hw).1.exists)
  have hfst := N15_6.coupled_fst hk hw
  have h1 : ∀ᵐ a ∂(coupled k w).map Prod.fst, a ∈ N4_6Gen.Gen :=
    (ae_map_iff measurable_fst.aemeasurable N4_6Gen.measurableSet_gen).2 hgen_c
  rw [hfst] at h1
  exact h1.mono fun a ha => ⟨N4_6Gen.generated_of_mem ha, ha.1.1.1, ha.1.2.1⟩

/-- Stage-level criterion for `Miss`. -/
theorem miss_of_stage {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    (h : ∀ᵐ a ∂stageLaw k w, a ∈ PathMeasurable.good →
      ¬ (a.path.finish = pole ∧ ∀ s : Side, Disjoint a.path.trace s.physicalRay)) :
    Miss k w := by
  have hgood : ∀ᵐ a ∂stageLaw k w, a ∈ PathMeasurable.good :=
    (ae_gen hk hw).mono fun a ha => PathMeasurable.good_of_generated ha.1
  have hm : MeasurableSet {c : Curve |
      ¬ (c.finish = pole ∧ ∀ s : Side, Disjoint c.trace s.physicalRay)} := by
    have := (N7_4.measurableSet_avoids (twoWalls (.constant 0) (.constant 0))).compl
    convert this using 1
    ext c
    simp [Profile.avoids, Profile.required, twoWalls]
  refine (ae_map_iff (PathMeasurable.aemeasurable_path hk hw) hm).2 ?_
  filter_upwards [h, hgood] with a ha hg using ha hg

theorem finish_ne_of_life {a : Stage} (ha : a ∈ PathMeasurable.good) (hf : a.life < ⊤) :
    a.path.finish ≠ pole := by
  rw [N5_2.finish_stage ha hf]
  exact OnePoint.coe_ne_infty _

/-- An unready word is killed at time zero. -/
theorem miss_of_not_ready {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (hn : ¬ w.ready) :
    Miss k w := by
  refine miss_of_stage hk hw ?_
  have hlife : ∀ᵐ a ∂stageLaw k w, a.life < ⊤ := by
    obtain ⟨e, X, hR, hLaw⟩ := N2_6.isStageLaw_stageLaw hk hw
    rw [← hLaw.2]
    apply (ae_map_iff hR.1.aemeasurable
      (measurableSet_lt N2_7Life.measurable_life measurable_const)).2
    obtain ⟨-, ⟨F, B, hP, hE⟩, -⟩ := hR
    filter_upwards [hE.2.2.2.2] with ω hp
    refine lt_of_le_of_lt (not_lt.1 fun h0 => hn ?_) ENNReal.zero_lt_top
    obtain ⟨hw0, hl, hr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnot, -⟩ := id hp
    refine ⟨hw, ?_⟩
    have h := hnot 0 h0
    simp only [hw0, hl, hr] at h
    exact h
  filter_upwards [hlife] with a ha hg h
  exact finish_ne_of_life hg ha h.1

theorem miss_of_initial {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (s : Side)
    (h : w.cum s 0 < avoid k) : Miss k w := by
  filter_upwards [N6_2Germ.n6_2_full k w s hk hw h] with c hc hav
  obtain ⟨t, ht, htr⟩ := hc 1 one_pos
  refine Set.disjoint_left.1 (hav.2 s) ⟨t, ⟨ht.1.le, ?_⟩, rfl⟩ htr
  exact ht.2.le.trans (min_le_left _ _)

theorem meets_of_swallows {a : Stage} (hg : a.generated) (hs : SimpleStage a) {x : ℝ}
    {s : Side} (hx : x ∈ s.ray) {t : ℝ≥0} (h : a.toDrive.swallows x t) :
    ¬ Disjoint a.path.trace s.physicalRay := by
  obtain ⟨⟨h0, hre, -⟩, -⟩ := hs.2.2 s x hx t h
  have hz : a.η t = ((a.η t).re : ℂ) := Complex.ext (by simp) (by simp [h0])
  refine Set.not_disjoint_iff.2 ⟨pt (a.η t), ?_, ⟨(a.η t).re, hre, ?_⟩⟩
  · rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)]
    exact N15_2Fill.mem_trace_of_eta hg rfl
  · exact congrArg pt hz.symm

theorem cum_eq_total_of_zero (w : Word) (s : Side) (h : ∀ x ∈ w.sites s, x = 0) :
    w.cum s 0 = w.total s := by
  unfold Word.cum Word.total
  refine Finset.sum_congr rfl fun i _ => if_pos ?_
  have h0 : ((w.atSide s).get i).1 = 0 := h _ ⟨((w.atSide s).get i).2, List.get_mem _ _⟩
  rw [h0, abs_zero]

/-- Terminal deficiency on the right with the left total above the threshold. -/
theorem miss_right {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    (h0 : avoid k ≤ w.cum .right 0) (hr : w.total .right < avoid k)
    (hl : -2 < w.total .left) : Miss k w := by
  have hfin : (w.sites .right).Finite := by
    refine ((w.atSide .right).map Prod.fst).toFinset.finite_toSet.subset ?_
    rintro x ⟨b, hb⟩
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨(x, b), hb, rfl⟩)
  have hne : (w.sites .right).Nonempty := by
    by_contra hempty
    have h := cum_eq_total_of_zero w .right fun x hx => (hempty ⟨x, hx⟩).elim
    linarith
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image (w.sites .right) id hfin hne
  have hgreat : IsGreatest (w.sites .right) x := ⟨hx, fun y hy => hmax y hy⟩
  have hnonneg : ∀ y ∈ w.sites .right, 0 ≤ y := by
    intro y hy
    obtain ⟨j, rfl⟩ := N2_7Life.mem_sites_right.1 hy
    exact hw.1.2.2.2 j
  have hx0 : 0 < x := by
    refine lt_of_le_of_ne (hnonneg x hx) fun h => ?_
    have h' := cum_eq_total_of_zero w .right fun y hy =>
      le_antisymm (h ▸ hgreat.2 hy) (hnonneg y hy)
    linarith
  refine miss_of_stage hk.1 hw.1 ?_
  filter_upwards [n2_6 k w hk.1 hw hr hl x hgreat, n2_8 k w hk hw, ae_gen hk.1 hw.1]
    with a ha hs hg hgood hav
  rcases ha with h | ⟨t, ht⟩ | ⟨hlife, -⟩
  · exact hx0.ne' h
  · have hxr : x ∈ Side.right.ray := by simpa [Side.ray, Side.sign] using hx0
    exact meets_of_swallows hg.1 hs hxr ht (hav.2 .right)
  · exact finish_ne_of_life hgood hlife hav.1

theorem miss_swap {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (h : Miss k w.swap) :
    Miss k w := by
  unfold Miss at h ⊢
  rw [N15_3.chordal_swap hk hw, ← N1_1.map_eq_cmap' N1_1.iso_mirror] at h
  have hm : Measurable (fun c : Curve => c.map mirror) :=
    (N17_2Chart.continuous_mapCurve N1_1.iso_mirror.continuous).measurable
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with c hc hav
  apply hc
  have hrun : ∀ t, (c.map mirror).run t = mirror (c.run t) := by
    intro t
    rw [N1_1.map_eq_cmap N1_1.iso_mirror]
    exact N1_3.run_cmap N1_1.iso_mirror c t
  refine ⟨?_, fun s => Set.disjoint_left.2 ?_⟩
  · have h1 : c.run 1 = pole := hav.1
    show (c.map mirror).run 1 = pole
    rw [hrun, h1]
    rfl
  · rintro z ⟨t, ht, rfl⟩ ⟨x, hx, hxe⟩
    rw [hrun] at hxe
    have h2 : c.run t = realPt (-x) := by
      have h3 := congrArg mirror hxe
      rw [N1_1.mirror_mirror, N5_4.mirror_realPt] at h3
      exact h3.symm
    refine Set.disjoint_left.1 (hav.2 s.opp) ⟨t, ht, rfl⟩ ⟨-x, ?_, h2.symm⟩
    cases s <;> simpa [Side.ray, Side.sign, Side.opp] using hx

theorem miss_terminal {k : ℝ} (hk : ordinary k) (hboth : BothThreshold k) {w : Word}
    (hw : w.ready) (h0 : ∀ s, avoid k ≤ w.cum s 0) (s : Side) (hs : w.total s < avoid k) :
    Miss k w := by
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have hsw : w.swap.ready := N5_4.swap_ready w hw
  have hR : w.total .right < avoid k → -2 < w.total .left → Miss k w :=
    fun hr hl => miss_right hk hw (h0 .right) hr hl
  have hL : w.total .left < avoid k → -2 < w.total .right → Miss k w := by
    intro hl hr
    refine miss_swap hk.1 hw.1 (miss_right hk hsw ?_ ?_ ?_)
    · rw [N15_3.cum_swap_right]; exact h0 .left
    · rw [N8_2Mirror.total_swap]; exact hl
    · rw [N8_2Mirror.total_swap]; exact hr
  by_cases hr : -2 < w.total .right <;> by_cases hl : -2 < w.total .left
  · cases s
    · exact hL hs hr
    · exact hR hs hl
  · exact hL ((not_lt.1 hl).trans_lt hav) hr
  · exact hR ((not_lt.1 hr).trans_lt hav) hl
  · refine hboth w hw h0 fun d => ?_
    cases d
    · exact not_lt.1 hl
    · exact not_lt.1 hr

theorem miss_of_not_endsOK {k : ℝ} (hk : ordinary k) (hboth : BothThreshold k) (p : Profile)
    (hp : p.valid) (hn : p.one = none) (he : ¬ p.endsOK) : Miss k (p.actual k) := by
  have hreq : ∀ s, p.required s := fun s => Or.inl hn
  have hord : (p.actual k).ordered := N7_2Algebra.Profile.actual_ordered hp k
  have hcum : ∀ s, (p.actual k).cum s 0 = avoid k + (p.wall s).bottom := by
    intro s
    have h0 : (p.wall s).val 0 = (p.wall s).bottom :=
      N7_2Algebra.Wall.val_of_lt_pos fun i => (hp.1 s).2 i
    rw [IGBlueprint.Profile.actual, N7_2Algebra.Profile.wordFor_cum hp k id s le_rfl,
      if_pos (hreq s), h0, id_eq]
  have htot : ∀ s, (p.actual k).total s = avoid k + (p.wall s).top := by
    intro s
    rw [IGBlueprint.Profile.actual, N7_2Algebra.Profile.wordFor_total hp k id s, if_pos (hreq s), id_eq]
  by_cases hr : (p.actual k).ready
  swap
  · exact miss_of_not_ready hk.1 hord hr
  by_cases hb : ∃ s, (p.wall s).bottom < 0
  · obtain ⟨s, hs⟩ := hb
    exact miss_of_initial hk hr s (by rw [hcum]; linarith)
  have hb' : ∀ s, 0 ≤ (p.wall s).bottom := fun s => not_lt.1 fun h => hb ⟨s, h⟩
  have ht : ∃ s, (p.wall s).top < 0 := by
    by_contra h
    exact he fun s _ => ⟨hb' s, not_lt.1 fun h' => h ⟨s, h'⟩⟩
  obtain ⟨s, hs⟩ := ht
  exact miss_terminal hk hboth hr (fun d => by rw [hcum]; linarith [hb' d]) s
    (by rw [htot]; linarith)

theorem mass_eq_zero_of_miss {k : ℝ} (p : Profile) (hn : p.one = none)
    (h : Miss k (p.actual k)) : p.mass k = 0 := by
  unfold Profile.mass Profile.restricted
  rw [Measure.restrict_apply_univ]
  refine measure_mono_null (fun c hc => ?_) (ae_iff.1 h)
  exact not_not.2 ⟨hc.1, fun s => hc.2 s (Or.inl hn)⟩

theorem normalize_smul {X : Type} [MeasurableSpace X] (μ : Measure X) {a : ℝ≥0} (ha : 0 < a) :
    normalize (a • μ) = normalize μ := by
  have h0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha.ne'
  have ht : (a : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  unfold normalize
  have h1 : (a • μ) univ = (a : ℝ≥0∞) * μ univ := rfl
  have h2 : a • μ = (a : ℝ≥0∞) • μ := rfl
  rw [h1, h2, smul_smul, ENNReal.mul_inv (Or.inl h0) (Or.inl ht), mul_comm, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- Both terminal totals at most `-2`: a flow line with finite extreme marks on
both sides either swallows one of them or dies. -/
def TwoEnds : Prop :=
  ∀ (q : ℝ) (w : Word), 0 < q → w.ready → w.total .right ≤ -2 → w.total .left ≤ -2 →
    ∀ x y : ℝ, IsGreatest (w.sites .right) x → IsLeast (w.sites .left) y →
      ∀ᵐ a ∂stageLaw q w, x = 0 ∨ y = 0 ∨ (∃ t, a.toDrive.swallows x t) ∨
        (∃ t, a.toDrive.swallows y t) ∨ a.life < ⊤

theorem sites_finite (w : Word) (s : Side) : (w.sites s).Finite := by
  refine ((w.atSide s).map Prod.fst).toFinset.finite_toSet.subset ?_
  rintro x ⟨b, hb⟩
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨(x, b), hb, rfl⟩)

theorem sites_nonempty {k : ℝ} {w : Word} {s : Side} (h0 : avoid k ≤ w.cum s 0)
    (hs : w.total s < avoid k) : (w.sites s).Nonempty := by
  by_contra hempty
  have h := cum_eq_total_of_zero w s fun x hx => (hempty ⟨x, hx⟩).elim
  linarith

theorem miss_both {k : ℝ} (hk : ordinary k) (h2 : TwoEnds) : BothThreshold k := by
  intro w hw h0 ht
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have hlt : ∀ s, w.total s < avoid k := fun s => (ht s).trans_lt hav
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image (w.sites .right) id (sites_finite w .right)
    (sites_nonempty (h0 .right) (hlt .right))
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image (w.sites .left) id (sites_finite w .left)
    (sites_nonempty (h0 .left) (hlt .left))
  have hgreat : IsGreatest (w.sites .right) x := ⟨hx, fun z hz => hmax z hz⟩
  have hleast : IsLeast (w.sites .left) y := ⟨hy, fun z hz => hmin z hz⟩
  have hR : ∀ z ∈ w.sites .right, 0 ≤ z := by
    intro z hz
    obtain ⟨j, rfl⟩ := N2_7Life.mem_sites_right.1 hz
    exact hw.1.2.2.2 j
  have hL : ∀ z ∈ w.sites .left, z ≤ 0 := by
    intro z hz
    obtain ⟨j, rfl⟩ := N5_1Full.mem_sites_left.1 hz
    exact hw.1.2.1 j
  have hx0 : 0 < x := by
    refine lt_of_le_of_ne (hR x hx) fun h => ?_
    have h' := cum_eq_total_of_zero w .right fun z hz =>
      le_antisymm (h ▸ hgreat.2 hz) (hR z hz)
    linarith [h0 .right, hlt .right]
  have hy0 : y < 0 := by
    refine lt_of_le_of_ne (hL y hy) fun h => ?_
    have h' := cum_eq_total_of_zero w .left fun z hz =>
      le_antisymm (hL z hz) (h ▸ hleast.2 hz)
    linarith [h0 .left, hlt .left]
  refine miss_of_stage hk.1 hw.1 ?_
  filter_upwards [h2 k w hk.1 hw (ht .right) (ht .left) x y hgreat hleast, n2_8 k w hk hw,
    ae_gen hk.1 hw.1] with a ha hs hg hgood hav
  rcases ha with h | h | ⟨t, h⟩ | ⟨t, h⟩ | h
  · exact hx0.ne' h
  · exact hy0.ne h
  · have hxr : x ∈ Side.right.ray := by simpa [Side.ray, Side.sign] using hx0
    exact meets_of_swallows hg.1 hs hxr h (hav.2 .right)
  · have hyl : y ∈ Side.left.ray := by simpa [Side.ray, Side.sign] using hy0
    exact meets_of_swallows hg.1 hs hyl h (hav.2 .left)
  · exact finish_ne_of_life hgood h hav.1

theorem base_of_both {k : ℝ} (hk : ordinary k) (hboth : BothThreshold k) : Base k := by
  intro p hp hn
  have h72 := n7_2 k p hk hp
  have hiff : 0 < p.mass k ↔ p.endsOK := by
    refine ⟨fun h => ?_, fun he => (h72.2.2.2.2 he).2.1⟩
    by_contra he
    rw [mass_eq_zero_of_miss p hn (miss_of_not_endsOK hk hboth p hp hn he)] at h
    exact lt_irrefl _ h
  have hQ : p.endsOK → p.ordinaryLaw k = p.Q k := by
    intro he
    obtain ⟨a, ha, h⟩ := (h72.2.2.2.2 he).2.2
    unfold Profile.ordinaryLaw Profile.Q
    rw [h, normalize_smul _ ha]
  refine ⟨⟨hiff, fun h => hQ (hiff.1 h), fun h1 => ?_⟩, fun he => ?_⟩
  · have he : p.endsOK := hiff.1 (by rw [h1]; exact one_pos)
    have hr := N7_2Algebra.Profile.actual_ready_of_endsOK hp he hk.1
    have hprob : IsProbabilityMeasure (chordal k (p.actual k)) := by
      obtain ⟨e, X, hR, hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hr.1
      have : IsProbabilityMeasure e.law := by
        obtain ⟨_, ⟨_, _, hE⟩, _⟩ := hR
        exact hE.1
      have : IsProbabilityMeasure (stageLaw k (p.actual k)) := by
        rw [← hLaw.2]
        exact (Measure.isProbabilityMeasure_map_iff hLaw.1).2 inferInstance
      exact (Measure.isProbabilityMeasure_map_iff
        (PathMeasurable.aemeasurable_path hk.1 hr.1)).2 this
    have hres : p.restricted k = chordal k (p.actual k) := by
      unfold Profile.restricted
      refine Measure.restrict_eq_self_of_ae_mem ?_
      have hm := N7_4.measurableSet_avoids p
      have h2 : chordal k (p.actual k) {c | p.avoids c} = 1 := by
        unfold Profile.mass Profile.restricted at h1
        rwa [Measure.restrict_apply_univ] at h1
      exact (mem_ae_iff_prob_eq_one hm).2 h2
    rw [← hQ he]
    unfold Profile.ordinaryLaw
    rw [hres]
    unfold normalize
    rw [measure_univ, inv_one, one_smul]
  · obtain ⟨hfin, -, -⟩ := h72.2.2.2.2 he
    have hpos := h72.2.2.1
    haveI := h72.1
    have hdens : ∀ᵐ c ∂p.reference k, 0 < p.density k c :=
      h72.2.1.mono fun c hc => hc.2
    have hint : Integrable (p.density k) (p.reference k) := by
      refine ⟨(N7_2Pocket.aemeasurable_density hk hp).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (hdens.mono fun _ h => h.le)]
      have h : p.weighted k univ = ∫⁻ c, ENNReal.ofReal (p.density k c) ∂p.reference k := by
        unfold Profile.weighted weight
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rwa [h] at hfin
    have hipos : 0 < ∫ c, p.density k c ∂p.reference k := by
      rw [integral_pos_iff_support_of_nonneg_ae (hdens.mono fun _ h => h.le) hint]
      have h : Function.support (p.density k) =ᵐ[p.reference k] univ :=
        eventuallyEq_set.2 (hdens.mono fun c hc => by simp [hc.ne'])
      rw [measure_congr h, measure_univ]
      exact one_pos
    have hprob : IsProbabilityMeasure (p.Q k) := by
      refine ⟨?_⟩
      unfold Profile.Q normalize
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
    have h74 := n7_4 k p hk hp he
    rw [hQ he] at h74
    obtain ⟨J, hJ, hmap, hK, -, hred⟩ := h74.2.1
    exact ⟨⟨⟨hint, hdens.mono fun _ h => h.le, hipos, rfl⟩, hprob⟩, h74.2.2,
      J, hJ, hmap, hK, hred⟩

theorem base_of_twoEnds {k : ℝ} (hk : ordinary k) (h2 : TwoEnds) : Base k :=
  base_of_both hk (miss_both hk h2)

end IGBlueprint.Lib.N9_4
