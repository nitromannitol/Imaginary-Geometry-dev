import IGBlueprint.Lib.S2_N11_4Frames
import IGBlueprint.Lib.N42_2_Avoid
import IGBlueprint.Lib.CurveBorel

/-!
# Node 11.4: the measurable data of the alternative chord

The alternative chord is a function of the key. `exists_borel_chart` asks that the set cut out be
closed and meet open sets measurably; the marks of the alternative chord are preimages of fixed
points under its chart, and have to be measurable too.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4

theorem measurableSet_trace_meets {V : Set Sph} (hV : IsOpen V) :
    MeasurableSet {c : Curve | (c.trace ∩ V).Nonempty} := by
  have e : {c : Curve | (c.trace ∩ V).Nonempty} = {c : Curve | c.trace ⊆ Vᶜ}ᶜ := by
    ext c
    simp only [mem_compl_iff, mem_ofPred_eq, subset_compl_iff_disjoint_right,
      not_disjoint_iff_nonempty_inter]
  rw [e]
  exact (Lib.N42_2.measurableSet_trace_closed hV.isClosed_compl).compl

/-- The set cut out for the key: the fixed part `C` and the flanks, moved by `h`. -/
def keyCut (C : Set Sph) (h : Sph ≃ₜ Sph) (k : Key) : Set Sph := C ∪ ⋃ s, h '' (k.1 s).trace

theorem isClosed_keyCut {C : Set Sph} (hC : IsClosed C) (h : Sph ≃ₜ Sph) (k : Key) :
    IsClosed (keyCut C h k) := by
  have : Finite Side :=
    Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  exact hC.union (isClosed_iUnion_of_finite fun s =>
    h.isClosedMap _ (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)).isClosed)

theorem measurableSet_keyCut_meets (C : Set Sph) (h : Sph ≃ₜ Sph) {V : Set Sph} (hV : IsOpen V) :
    MeasurableSet {k : Key | (keyCut C h k ∩ V).Nonempty} := by
  have : Countable Side :=
    Function.Surjective.countable
      (f := fun b : Bool => if b then Side.left else Side.right) fun s => by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  have e : {k : Key | (keyCut C h k ∩ V).Nonempty} =
      {_k : Key | (C ∩ V).Nonempty} ∪ ⋃ s, (fun k : Key => k.1 s) ⁻¹'
        {c : Curve | (c.trace ∩ h ⁻¹' V).Nonempty} := by
    ext k
    simp only [keyCut, union_inter_distrib_right, iUnion_inter, union_nonempty, nonempty_iUnion,
      mem_union, mem_iUnion, mem_preimage, mem_ofPred_eq, image_inter_preimage, image_nonempty,
      ← image_inter_preimage]
  rw [e]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun s => ?_)
  exact (measurableSet_trace_meets (hV.preimage h.continuous)).preimage
    ((measurable_pi_apply s).comp measurable_fst)

/-- **The preimage of a fixed point is a measurable function of the chart.** -/
theorem exists_measurable_preimage {Z : Type*} [MeasurableSpace Z] (Φ : Z → SphereMap)
    (hm : ∀ x, Measurable fun z => Φ z x) {S : Set Sph} (hS : IsClosed S) (hne : S.Nonempty)
    (q : Sph) : ∃ y : Z → Sph, Measurable y ∧ ∀ z, ContinuousOn (Φ z) S → InjOn (Φ z) S →
      q ∈ Φ z '' S → y z ∈ S ∧ Φ z (y z) = q := by
  classical
  have : BorelSpace Sph := ⟨rfl⟩
  letI : MetricSpace Sph := CurveBorel.sphMetric
  have hSc : IsCompact S := hS.isCompact
  have : Nonempty S := hne.to_subtype
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  set d : ℕ → Sph := fun n => (TopologicalSpace.denseSeq S n : Sph) with hd
  have hdS : ∀ n, d n ∈ S := fun n => (TopologicalSpace.denseSeq S n).2
  set g : ℕ → Z → ℝ := fun i z => dist (Φ z (d i)) q with hg
  have hgm : ∀ i, Measurable (g i) := fun i => (hm (d i)).dist measurable_const
  set m : Z → ℝ := fun z => ⨅ i, g i z with hmm
  have hmmeas : Measurable m := Measurable.iInf hgm
  have hbdd : ∀ z, BddBelow (range fun i => g i z) := fun z =>
    ⟨0, forall_mem_range.2 fun i => dist_nonneg⟩
  have hex : ∀ (n : ℕ) z, ∃ i, g i z < m z + 1 / (n + 1) := fun n z =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  set y : ℕ → Z → Sph := fun n z => d (Nat.find (hex n z)) with hy
  have hym : ∀ n, Measurable (y n) := fun n =>
    (measurable_from_top (f := d)).comp (measurable_find (hex n) fun i =>
      measurableSet_lt (hgm i) (hmmeas.add_const _))
  set C : Set Z := {z | ∃ c, Tendsto (fun n => y n z) atTop (𝓝 c)} with hC
  have hCm : MeasurableSet C := measurableSet_exists_tendsto hym
  set Y : Z → Sph := fun z => if h : z ∈ C then h.choose else d 0 with hY
  have hYm : Measurable Y := by
    refine measurable_of_tendsto_metrizable (f := fun n => C.piecewise (y n) fun _ => d 0)
      (fun n => (hym n).piecewise hCm measurable_const) (tendsto_pi_nhds.2 fun z => ?_)
    by_cases h : z ∈ C
    · simp only [piecewise_eq_of_mem _ _ _ h, hY, dite_eq_left h]
      exact h.choose_spec
    · simp only [piecewise_eq_of_notMem _ _ _ h, hY, dite_eq_right h]
      exact tendsto_const_nhds
  refine ⟨Y, hYm, fun z hcont hinj ⟨x, hxS, hx⟩ => ?_⟩
  have hsmall : ∀ ε > 0, ∃ i, g i z < ε := fun ε hε => by
    have h1 : ContinuousOn (fun v => dist (Φ z v) q) S := continuous_dist.comp_continuousOn (hcont.prodMk continuousOn_const)
    have h2 : Continuous fun v : S => dist (Φ z v) q := h1.domRestrict
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq S).exists_mem_open
      (isOpen_lt h2 continuous_const) (s := {v : S | dist (Φ z v) q < ε})
      ⟨⟨x, hxS⟩, show dist (Φ z x) q < ε by rw [hx, dist_self]; exact hε⟩
    exact ⟨i, hi⟩
  have hm0 : m z ≤ 0 := le_of_forall_pos_lt_add fun ε hε => by
    obtain ⟨i, hi⟩ := hsmall ε hε
    rw [zero_add]
    exact (ciInf_le (hbdd z) i).trans_lt hi
  have hlim : Tendsto (fun n => y n z) atTop (𝓝 x) := by
    refine tendsto_nhds.2 fun U hU hxU => ?_
    have hK : IsCompact (S \ U) := hSc.diff hU
    have hev : ∀ᶠ n : ℕ in atTop, ∀ v ∈ S \ U, 1 / ((n : ℝ) + 1) < dist (Φ z v) q := by
      rcases (S \ U).eq_empty_or_nonempty with h0 | h0
      · exact Eventually.of_forall fun n v hv => by rw [h0] at hv; exact hv.elim
      obtain ⟨v0, hv0, hmin⟩ := hK.exists_isMinOn h0
        (continuous_dist.comp_continuousOn ((ContinuousOn.mono hcont sdiff_subset).prodMk (continuousOn_const (c := q))))
      have hpos : 0 < dist (Φ z v0) q := by
        refine dist_pos.2 fun e => hv0.2 ?_
        rwa [hinj hv0.1 hxS (e.trans hx.symm)]
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos)).mono
        fun n hn v hv => hn.trans_le (isMinOn_iff.1 hmin v hv)
    refine hev.mono fun n hn => ?_
    by_contra hnu
    have h1 := Nat.find_spec (hex n z)
    have h2 := hn (y n z) ⟨hdS _, hnu⟩
    exact lt_irrefl _ (h2.trans (h1.trans_le (by linarith)))
  have hzC : z ∈ C := ⟨x, hlim⟩
  have hYz : Y z = x := by
    rw [hY]
    simp only [dite_eq_left hzC]
    exact tendsto_nhds_unique hzC.choose_spec hlim
  rw [hYz]
  exact ⟨hxS, hx⟩

end Lib.N11_4F
end IGBlueprint
