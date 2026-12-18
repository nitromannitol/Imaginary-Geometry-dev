import IGBlueprint.Lib.N21_1PairCodeIntegrals
import IGBlueprint.Lib.N21_1PairCutWord
import IGBlueprint.Lib.GapContraction

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr exists_dyad_btwn)

/-- The order of the frozen cut word is exactly the order of its
original gap labels, and its force angles are still in one full turn. -/
theorem ordered_cut_iff (a : CircleWord) (r : Radial) (t : ℝ≥0) :
    (r.atCut a t).ordered ↔ Monotone (fun i : a.Idx => r.gap a i t) ∧
      ∀ i : a.Idx, r.gap a i t ∈ Icc 0 (2*π) := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_,fun i => ?_⟩
    · have hh : cutLabel r a t i ≤ cutLabel r a t j := by exact hij
      simpa only [cutLabel_gap] using h.1 hh
    · simpa only [cutLabel_gap] using h.2 (cutLabel r a t i)
  · rintro ⟨hm,hb⟩
    refine ⟨?_,?_⟩
    · intro i j hij
      obtain ⟨i',rfl⟩ := (cutLabel r a t).surjective i
      obtain ⟨j',rfl⟩ := (cutLabel r a t).surjective j
      simpa only [cutLabel_gap] using hm (show i' ≤ j' from hij)
    · intro i
      obtain ⟨i',rfl⟩ := (cutLabel r a t).surjective i
      simpa only [cutLabel_gap] using hb i'

/-- The integrated equations and order at one finite time, read from
the continuous decoded paths. -/
def codeAt (q μ : ℝ) (a : CircleWord) (c : RadialExperimentCode) (t : ℝ≥0) : Prop :=
    let r := decodeRadial c.2
    let B := decodeAngle c.1
    (r.atCut a t).ordered ∧
    (∀ i, noCollisionTime (r.gap a i) t ∧ r.V i.val t=a.v i+cotInt (r.gap a i) t) ∧
    r.W t=a.w+Real.sqrt q*B t+q*μ*t-(∑ i : a.Idx, a.ρ i*cotInt (r.gap a i) t)/2

set_option maxHeartbeats 500000 in
theorem measurable_codeAt (q μ : ℝ) (a : CircleWord) {T : RadialExperimentCode → ℝ≥0} (hT : Measurable T) :
    Measurable (fun c => codeAt q μ a c (T c)) := by
  have hg (i : a.Idx) : Measurable (fun p : RadialExperimentCode × ℝ≥0 => (decodeRadial p.1.2).gap a i p.2) :=
    (measurable_decodeRadial_gap a i).comp (measurable_fst.snd.prodMk measurable_snd)
  have hgT (i : a.Idx) := (hg i).comp (measurable_id.prodMk hT)
  have hV (i : a.Idx) := (measurable_decodeRadial_V i.val).comp (measurable_snd.prodMk hT)
  have hW := measurable_decodeRadial_W.comp (measurable_snd.prodMk hT)
  have hB := measurable_decodeAngle_eval.comp (measurable_fst.prodMk hT)
  have hi (i : a.Idx) := measurable_cotInt_at (g := fun c : RadialExperimentCode => (decodeRadial c.2).gap a i) (hg i) hT
  have hOrd : Measurable (fun c : RadialExperimentCode => ((decodeRadial c.2).atCut a (T c)).ordered) := by
    simp_rw [ordered_cut_iff,Monotone]
    refine (Measurable.forall fun i => Measurable.forall fun j => measurable_const.imp
      (measurableSet_setOfPred.1 (measurableSet_le (hgT i) (hgT j)))).and ?_
    exact Measurable.forall fun i => (measurableSet_setOfPred.1 ((hgT i) measurableSet_Icc))
  exact hOrd.and ((Measurable.forall fun i => (measurable_noCollisionTime_at (g := fun c : RadialExperimentCode => (decodeRadial c.2).gap a i) (hg i) hT).and
    (measurableSet_setOfPred.1 (measurableSet_eq_fun (hV i) (measurable_const.add (hi i))))).and
      (measurableSet_setOfPred.1 (measurableSet_eq_fun hW
        (((measurable_const.add (measurable_const.mul hB)).add
          (measurable_const.mul (NNReal.continuous_coe.measurable.comp hT))).sub
          ((Finset.measurable_sum _ fun i _ => measurable_const.mul (hi i)).div_const 2)))))

set_option maxHeartbeats 800000 in
/-- The integrated equations at every dyadic time before killing, plus
the terminal equation at finite lifetime, imply the equations at every
time through that lifetime. The reciprocal integrability at the endpoint
is used when the endpoint is finite. -/
theorem codeAt_all_of_dyad {q μ : ℝ} {a : CircleWord} {c : RadialExperimentCode}
    (h : ∀ j k, (dyad j k:ℝ≥0∞) < c.2.2.2 → codeAt q μ a c (dyad j k))
    (hend : c.2.2.2 ≠ ⊤ → codeAt q μ a c c.2.2.2.toNNReal) :
    ∀ t : ℝ≥0, (t:ℝ≥0∞) ≤ c.2.2.2 → codeAt q μ a c t := by
  intro t ht
  by_cases he : (t:ℝ≥0∞)=c.2.2.2
  · have hn : c.2.2.2 ≠ ⊤ := he ▸ ENNReal.coe_ne_top
    have hh : c.2.2.2.toNNReal=t := by rw [← he,ENNReal.toNNReal_coe]
    simpa only [hh] using hend hn
  have hlt := lt_of_le_of_ne ht he
  obtain ⟨j,k,htd,hd⟩ := exists_dyad_btwn hlt
  let D := dyad j k
  let r := decodeRadial c.2
  let B := decodeAngle c.1
  have hr := decodeRadial_continuous c.2
  have hB := continuous_decodeAngle c.1
  have hg (i : a.Idx) : Continuous (r.gap a i) := ((hr.2 i.val).add continuous_const).sub hr.1
  have hD := h j k hd
  have hNo (i : a.Idx) := (hD.2.1 i).1
  have hs : uIcc (0:ℝ) (t:ℝ) ⊆ uIcc 0 (D:ℝ) := by
    rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2),uIcc_of_le (show 0 ≤ (D:ℝ) from D.2)]
    exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 htd.le)
  have hnt (i : a.Idx) : noCollisionTime (r.gap a i) t := by
    exact ⟨ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 htd.le)) le_rfl) (hNo i).1,
      (hNo i).2.1.mono_set hs,(hNo i).2.2.mono_set hs⟩
  have hIc (i : a.Idx) : ContinuousOn (cotInt (r.gap a i)) (Icc 0 D) := by
    have hi := GapContraction.intervalIntegrable_cot (hg i) (hNo i)
    have hII := (intervalIntegrable_iff_integrableOn_Icc_of_le (show 0 ≤ (D:ℝ) from D.2)).1 hi
    rw [← uIcc_of_le (show 0 ≤ (D:ℝ) from D.2)] at hII
    have hh := intervalIntegral.continuousOn_primitive_interval hII
    rw [uIcc_of_le (show 0 ≤ (D:ℝ) from D.2)] at hh
    exact hh.comp (NNReal.continuous_coe.continuousOn) (fun x hx => ⟨x.2,NNReal.coe_le_coe.2 hx.2⟩)
  have hfloor (n : ℕ) := h n (flr n t) ((ENNReal.coe_le_coe.2 (dyad_flr_le n t)).trans_lt hlt)
  have hmem (n : ℕ) : dyad n (flr n t) ∈ Icc (0:ℝ≥0) D := ⟨zero_le,(dyad_flr_le n t).trans htd.le⟩
  have hlim (f : ℝ≥0 → ℝ) (hf : ContinuousOn f (Icc 0 D)) :
      Tendsto (fun n => f (dyad n (flr n t))) atTop (𝓝 (f t)) :=
    (hf t ⟨zero_le,htd.le⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_dyad_flr t) (Eventually.of_forall hmem))
  have hOrd (n : ℕ) := (ordered_cut_iff a r (dyad n (flr n t))).1 (hfloor n).1
  have hord : (r.atCut a t).ordered := (ordered_cut_iff a r t).2
    ⟨fun i j hij => le_of_tendsto_of_tendsto' (hlim _ (hg i).continuousOn) (hlim _ (hg j).continuousOn) (fun n => (hOrd n).1 hij),
      fun i => isClosed_Icc.mem_of_tendsto (hlim _ (hg i).continuousOn) (Eventually.of_forall fun n => (hOrd n).2 i)⟩
  have heq (f g : ℝ≥0 → ℝ) (hf : ContinuousOn f (Icc 0 D)) (hg' : ContinuousOn g (Icc 0 D))
      (he : ∀ n, f (dyad n (flr n t))=g (dyad n (flr n t))) : f t=g t :=
    tendsto_nhds_unique (hlim f hf) ((hlim g hg').congr (fun n => (he n).symm))
  refine ⟨hord,fun i => ⟨hnt i,?_⟩,?_⟩
  · exact heq _ _ (hr.2 i.val).continuousOn (continuousOn_const.add (hIc i)) (fun n => ((hfloor n).2.1 i).2)
  · have hcont : ContinuousOn (fun s => a.w+Real.sqrt q*B s+q*μ*s-(∑ i : a.Idx, a.ρ i*cotInt (r.gap a i) s)/2) (Icc 0 D) := by
      refine ((continuousOn_const.add (continuousOn_const.mul hB.continuousOn)).add
        (continuousOn_const.mul NNReal.continuous_coe.continuousOn)).sub ?_
      exact (continuousOn_finset_sum _ fun i _ => continuousOn_const.mul (hIc i)).div_const 2
    exact heq _ _ hr.1.continuousOn hcont (fun n => (hfloor n).2.2)

end IGBlueprint.Lib.N21_1Pair
