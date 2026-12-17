import IGBlueprint.Lib.N15_3Sole
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N17_2Window

/-!
# Node 15.3: the chord meets the target only at its end, and the visit

* `poleEnd_ofRaw`: a curve read from a raw curve that meets `pole` only at time `1` does the same
  in its constant-clock representative.
* `Apole`: a measurable set of curves (rational times, distances to `pole`) on which `PoleEnd`
  holds, and which contains every curve with `PoleEnd` (`poleEnd_of_mem`, `mem_of_poleEnd`).
* `ae_poleEnd`: a chord of an ordered word that ends at `pole` almost surely meets `pole` only at
  its end.
* `visit_of`: the visit clause of 15.3 from the two remaining chord facts (the tip of the first
  visit on the boundary of the unbounded component, and the single visit), with `soleAt_through`.
* `n15_3_of`: the conclusion of node 15.3 from those two facts.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_3P

open IGBlueprint

/-- The curve meets `pole` at no time before its end. -/
def PoleEnd (c : Curve) : Prop := ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole

/-- **Meeting `pole` only at the end passes to the representative.** -/
theorem poleEnd_ofRaw {p : RawCurve} (h0 : p 0 ≠ pole) (h1 : p 1 = pole)
    (hp : ∀ t : unitInterval, (t : ℝ) < 1 → p t ≠ pole) : PoleEnd (Curve.ofRaw p) := by
  intro t ht hpt
  have hL : 0 < Curve.clock p 1 :=
    N6_3.clock_pos_of_ne (u := 1) (by rw [h1]; exact fun h => h0 h.symm)
  have htI : t ∈ unitInterval := Ico_subset_Icc_self ht
  obtain ⟨s, hs⟩ := N4_3Rep.Phi_surj p hL ⟨t, htI⟩
  have e : (Curve.ofRaw p).run t = p s :=
    (N1_2.run_eq_rep (Curve.ofRaw p) ⟨t, htI⟩).trans (by rw [← hs, N1_1.rep_ofRaw_Phi hL])
  have hps : p s = pole := by rw [← e]; exact hpt
  by_cases hs1 : (s : ℝ) < 1
  · exact hp s hs1 hps
  · have hs1' : s = 1 := Subtype.ext (le_antisymm s.2.2 (not_lt.1 hs1))
    rw [hs1', N4_3Rep.Phi_one p hL] at hs
    have : (1 : ℝ) = t := congrArg Subtype.val hs
    exact absurd this.symm (ne_of_lt ht.2)

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- The rational times of the `n`-th prefix end at `bN n < 1`. -/
def bN (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

theorem bN_pos (n : ℕ) : 0 < bN n := by
  unfold bN
  have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  linarith

theorem bN_lt_one (n : ℕ) : bN n < 1 := by
  unfold bN
  have : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

/-- Curves that stay a positive distance from `pole` on every prefix, read at rational times. -/
def Apole : Set Curve :=
  ⋂ n : ℕ, ⋃ m : ℕ, ⋂ q : ℚ,
    {c : Curve | (q : ℝ) ∈ Icc 0 (bN n) → 1 / ((m : ℝ) + 1) ≤ dist (c.run q) pole}

theorem measurableSet_Apole : MeasurableSet Apole := by
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ) ∈ Icc 0 (bN n)
  · have e : {c : Curve | (q : ℝ) ∈ Icc 0 (bN n) → 1 / ((m : ℝ) + 1) ≤ dist (c.run q) pole} =
        (fun c : Curve => c.run q) ⁻¹' {p : Sph | 1 / ((m : ℝ) + 1) ≤ dist p pole} := by
      ext c
      simp only [hq, true_implies, mem_preimage, mem_setOf_eq]
    rw [e]
    exact N1_1.measurable_run _
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  · have e : {c : Curve | (q : ℝ) ∈ Icc 0 (bN n) → 1 / ((m : ℝ) + 1) ≤ dist (c.run q) pole} =
        univ := by
      ext c
      simp only [hq, false_implies, setOf_true, mem_univ]
    rw [e]
    exact MeasurableSet.univ

theorem poleEnd_of_mem {c : Curve} (hc : c ∈ Apole) : PoleEnd c := by
  intro t ht hpt
  obtain ⟨n, hn⟩ : ∃ n : ℕ, t ≤ bN n := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht.2)
    refine ⟨n, ?_⟩
    unfold bN
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  obtain ⟨m, hm⟩ := mem_iUnion.1 (mem_iInter.1 hc n)
  have hb := bN_pos n
  set S := {s : ℝ | 1 / ((m : ℝ) + 1) ≤ dist (c.run s) pole} with hSdef
  have hS : IsClosed S :=
    isClosed_le continuous_const ((N17_2Window.continuous_run c).dist continuous_const)
  have hsub : Ioo 0 (bN n) ∩ range ((↑) : ℚ → ℝ) ⊆ S := by
    rintro _ ⟨hs, q, rfl⟩
    have hq := mem_iInter.1 hm q
    exact hq ⟨hs.1.le, hs.2.le⟩
  have htS : t ∈ S := by
    have h1 : Icc 0 (bN n) ⊆ closure (Ioo 0 (bN n) ∩ range ((↑) : ℚ → ℝ)) := by
      rw [← closure_Ioo hb.ne]
      exact closure_minimal ((Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo)
        isClosed_closure
    exact closure_minimal hsub hS (h1 ⟨ht.1, hn⟩)
  have h0 : dist (c.run t) pole = 0 := by rw [hpt, dist_self]
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have htS' : 1 / ((m : ℝ) + 1) ≤ dist (c.run t) pole := htS
  linarith

theorem mem_of_poleEnd {c : Curve} (hc : PoleEnd c) : c ∈ Apole := by
  refine mem_iInter.2 fun n => mem_iUnion.2 ?_
  have hK : IsCompact (c.run '' Icc 0 (bN n)) :=
    isCompact_Icc.image (N17_2Window.continuous_run c)
  have hne : (c.run '' Icc 0 (bN n)).Nonempty := ⟨_, 0, ⟨le_rfl, (bN_pos n).le⟩, rfl⟩
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne (continuous_id.dist continuous_const).continuousOn
  obtain ⟨s, hs, rfl⟩ := hp
  have hpos : 0 < dist (c.run s) pole :=
    dist_pos.2 (hc s ⟨hs.1, lt_of_le_of_lt hs.2 (bN_lt_one n)⟩)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
  exact ⟨m, mem_iInter.2 fun q hq => hm.le.trans (isMinOn_iff.1 hmin _ ⟨q, hq, rfl⟩)⟩

end

/-- The path of a generated stage meets `pole` only at its end, when it ends there. -/
theorem poleEnd_raw {a : Stage} (hg : a.generated)
    (hf : (Curve.ofRaw (PathMeasurable.raw a)).finish = pole) :
    PoleEnd (Curve.ofRaw (PathMeasurable.raw a)) := by
  have hgood := PathMeasurable.good_of_generated hg
  refine poleEnd_ofRaw ?_ ?_ ?_
  · rw [PathMeasurable.raw_apply, if_pos hgood,
      N6_2.fromTime_of_lt (show ((0 : unitInterval) : ℝ) < 1 by norm_num)]
    exact OnePoint.coe_ne_infty _
  · rwa [N4_3Rep.finish_ofRaw] at hf
  · intro t ht
    rw [PathMeasurable.raw_apply, if_pos hgood, N6_2.fromTime_of_lt ht]
    exact OnePoint.coe_ne_infty _

/-- **A chord ending at `pole` meets it only at its end**, almost surely. -/
theorem ae_poleEnd {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) : ∀ᵐ c ∂chordal K w, PoleEnd c := by
  obtain ⟨e, X, hR, -, -⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have hch := N6_3.chordal_eq_raw hK hw hR
  obtain ⟨hXm, -, hae⟩ := hR
  have hmeas : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [hch] at hc ⊢
  have hc' := (ae_map_iff hmeas.aemeasurable N15_3.measurableSet_finish_pole).1 hc
  refine ((ae_map_iff hmeas.aemeasurable measurableSet_Apole).2 ?_).mono
    fun c hc => poleEnd_of_mem hc
  filter_upwards [hc', hae] with ω hf hfg
  exact mem_of_poleEnd (poleEnd_raw hfg.2 hf)

/-! ### The visit clause -/

theorem firstTime_lt_one {c : Curve} {x : ℝ} (hfin : c.finish = pole)
    (hvis : ∃ t ∈ unitInterval, c.run t = realPt x) : c.firstTime {realPt x} < 1 := by
  obtain ⟨t, ht, hct⟩ := hvis
  have ht1 : t ≠ 1 := fun h => by
    rw [h] at hct
    exact OnePoint.coe_ne_infty _ (hct.symm.trans hfin)
  have hle : c.firstTime {realPt x} ≤ t := by
    refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨ht, hct⟩)
    rintro _ (rfl | ⟨h, -⟩)
    · exact zero_le_one
    · exact h.1
  exact lt_of_le_of_lt hle (lt_of_le_of_ne ht.2 ht1)

theorem ne_zero_of_ray {s : Side} {x : ℝ} (hx : x ∈ s.ray) : x ≠ 0 := by
  rintro rfl
  cases s <;> simp [Side.ray, Side.sign] at hx

/-- **The visit clause of 15.3** from the two remaining chord facts: the tip of the first visit
lies on the boundary of every unbounded component (`h3`), and the visit is single (`h4`). -/
theorem visit_of {K : ℝ} (hK : narrow K) {w : Word} (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {s : Side} {J : Set ℝ} (hs : J ⊆ s.ray)
    (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (h3 : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w,
        ∀ U, IsComp (half \ (c.through {realPt x}).trace) U → pole ∈ closure U →
          realPt x ∈ closure U)
    (h4 : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) := by
  intro I hIJ hIo hIc hIm x hx hcum
  have hK0 : 0 < K := by linarith [hK.1]
  have hx0 : x ≠ 0 := ne_zero_of_ray (hs (hIJ hx))
  filter_upwards [h3 I hIJ hIo hIc hIm x hx hcum, h4 I hIJ hIo hIc hIm x hx hcum,
    N15_1.ae_start_ready hK0 hw, ae_poleEnd hK0 hw.1 hc, hc, hf] with c h3c h4c hst hpe hfin hJ
  have hvis : ∃ t ∈ unitInterval, c.run t = realPt x := by
    obtain ⟨t, ht, e⟩ := hJ (hIJ hx)
    exact ⟨t, ht, e⟩
  have hlt := firstTime_lt_one hfin hvis
  refine ⟨h4c, N15_3Acc.soleAt_through hx0 hst hvis (fun t ht => ?_) h3c⟩
  exact hpe t ⟨ht.1, lt_of_le_of_lt ht.2 hlt⟩

/-- **Node 15.3 from the two remaining chord facts.** -/
theorem n15_3_of (K : ℝ) (hK : narrow K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (h3 : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w,
        ∀ U, IsComp (half \ (c.through {realPt x}).trace) U → pole ∈ closure U →
          realPt x ∈ closure U)
    (h4 : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) :=
  N15_3.assemble K hK w hw hc s J hs hf (fun c z => N15_3Acc.SoleAt (c.through {z}).trace z)
    (fun I hIJ hIo _ hIm x hx _ => N15_3.upper (by linarith [hK.1]) hw.1 hc s hIo
      (hIJ.trans hs) hIm (hf.mono fun c h => hIJ.trans h) hx)
    (visit_of hK hw hc hs hf h3 h4)

end IGBlueprint.Lib.N15_3P
