import IGBlueprint.Lib.N27_4_VTSets
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish

/-! The tests read through countably many evaluations, as a measurable set of visible fields, and the
decoding of a field which passes them (Node 27.4, cards 135-137). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 135, the code -/

abbrev VTCode := (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ) × ℝ × ℝ × ℝ × ℝ

def vtCode (q : ℕ → ↥(halfDisk 3)) (r : ℕ → VTTime) (d : VTData) : VTCode :=
  (fun i => vtF d (q i), fun i => vtA d (r i), fun i => vtB d (r i),
    vtS d, vtU d, vtT d, vtL d)

def vtOK (e : Side) : Set VTData :=
  {d | vtChart d ∧ vtShore e d ∧ vtNear e d ∧ vtStop d}

theorem vtCode_continuous (q : ℕ → ↥(halfDisk 3)) (r : ℕ → VTTime) : Continuous (vtCode q r) := by
  have h1 : Continuous fun d : VTData => fun i => vtF d (q i) := continuous_pi fun i =>
    vt_cont continuous_id continuous_const fun _ => subset_closure (q i).2
  have h2 : Continuous fun d : VTData => fun i => vtA d (r i) := continuous_pi fun i =>
    vt_contA.comp (continuous_id.prodMk continuous_const)
  have h3 : Continuous fun d : VTData => fun i => vtB d (r i) := continuous_pi fun i =>
    vt_contB.comp (continuous_id.prodMk continuous_const)
  exact h1.prodMk (h2.prodMk (h3.prodMk (vt_contS.prodMk (vt_contU.prodMk
    (vt_contT.prodMk vt_contL)))))

theorem vtCode_injective (q : ℕ → ↥(halfDisk 3)) (r : ℕ → VTTime)
    (hq : DenseRange q) (hr : DenseRange r) : Function.Injective (vtCode q r) := by
  intro d d' h
  have h1 : ∀ i, vtF d (q i) = vtF d' (q i) := fun i => congrFun (congrArg Prod.fst h) i
  have h2 : ∀ i, vtA d (r i) = vtA d' (r i) := fun i =>
    congrFun (congrArg (fun c : VTCode => c.2.1) h) i
  have h3 : ∀ i, vtB d (r i) = vtB d' (r i) := fun i =>
    congrFun (congrArg (fun c : VTCode => c.2.2.1) h) i
  have h4 : d.2.2.2 = d'.2.2.2 := congrArg (fun c : VTCode => c.2.2.2) h
  have hF : d.1 = d'.1 := by
    have hsub : halfDisk 3 ⊆ closure (halfDisk 3) := subset_closure
    have hd : DenseRange (inclusion hsub ∘ q) :=
      ((denseRange_inclusion_iff hsub).2 Subset.rfl).comp hq (continuous_inclusion hsub)
    refine DFunLike.coe_injective
      (hd.equalizer d.1.continuous d'.1.continuous (funext fun i => ?_))
    have e : ∀ c : VTData, vtF c (q i) = c.1 (inclusion hsub (q i)) := fun c =>
      dif_pos (hsub (q i).2)
    exact (e d).symm.trans ((h1 i).trans (e d'))
  have hA : d.2.1 = d'.2.1 := by
    refine DFunLike.coe_injective
      (hr.equalizer d.2.1.continuous d'.2.1.continuous (funext fun i => ?_))
    have e : ∀ c : VTData, vtA c (r i) = c.2.1 (r i) := fun c => by
      unfold vtA
      rw [projIcc_val]
    exact (e d).symm.trans ((h2 i).trans (e d'))
  have hB : d.2.2.1 = d'.2.2.1 := by
    refine DFunLike.coe_injective
      (hr.equalizer d.2.2.1.continuous d'.2.2.1.continuous (funext fun i => ?_))
    have e : ∀ c : VTData, vtB c (r i) = c.2.2.1 (r i) := fun c => by
      unfold vtB
      rw [projIcc_val]
    exact (e d).symm.trans ((h3 i).trans (e d'))
  exact Prod.ext hF (Prod.ext hA (Prod.ext hB h4))

/-- Continuous functions on a compact space with a countable base form a Polish space. -/
theorem polishSpace_vtMap (X : Type) [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : PolishSpace C(X, ℂ) := by
  have h1 : SecondCountableTopology C(X, ℂ) := inferInstance
  have h2 : TopologicalSpace.IsCompletelyMetrizableSpace C(X, ℂ) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  exact inferInstance

instance : PolishSpace VTData := by
  have h1 : PolishSpace C(VTCap, ℂ) := polishSpace_vtMap VTCap
  have h2 : PolishSpace C(VTTime, ℂ) := polishSpace_vtMap VTTime
  exact inferInstance

theorem vtCode_measurable (q : ℕ → ↥(halfDisk 3)) (r : ℕ → VTTime)
    (hq : DenseRange q) (hr : DenseRange r) (e : Side) :
    MeasurableSet (vtCode q r '' vtOK e) := by
  have hm : MeasurableSet (vtOK e) := measurableSet_vtChart.inter
    ((measurableSet_vtShore e).inter ((measurableSet_vtNear e).inter measurableSet_vtStop))
  exact hm.image_of_continuousOn_injOn (vtCode_continuous q r).continuousOn
    (vtCode_injective q r hq hr).injOn

/-! ### 136, the visible event -/

def vtObs {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    (q : ℕ → ↥(halfDisk 3)) (r : ℕ → VTTime)
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) : VTCode :=
  (fun i => localRec_F Ψ j w (q i), fun i => value ((Ψ w).1.run (r i)),
    fun i => value ((Ψ w).2.run (r i)), localRec_sRec Ψ j w, localRec_uEx Ψ j w,
    localRec_tRec Ψ j w, localRec_tFin Ψ j w)

def vtEvent {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    (q : ℕ → ↥(halfDisk 3)) (r : ℕ → VTTime) (e : Side)
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) : Set (Fld p.obsWin) :=
  vtObs q r Ψ j ⁻¹' (vtCode q r '' vtOK e)

theorem measurableSet_vtEvent {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    (q : ℕ → ↥(halfDisk 3)) (r : ℕ → VTTime)
    (hq : DenseRange q) (hr : DenseRange r) (e : Side)
    {Ψ : Fld p.obsWin → Curve × Curve} (hm : Measurable Ψ) (j : LocalRecSpec p) :
    MeasurableSet (vtEvent q r e Ψ j) := by
  obtain ⟨ht, hs, hu⟩ := measurable_localRec_times Ψ hm j
  have hmaps := measurable_localRec_maps Ψ hm j
  have h1 : Measurable fun w => fun i => localRec_F Ψ j w (q i) :=
    measurable_pi_iff.2 fun i => hmaps.2.2.2.2.2.2.1 (q i)
  have h2 : Measurable fun w => fun i => value ((Ψ w).1.run (r i)) :=
    measurable_pi_iff.2 fun i =>
      N1_1.measurable_value.comp ((N1_1.measurable_run (r i)).comp (measurable_fst.comp hm))
  have h3 : Measurable fun w => fun i => value ((Ψ w).2.run (r i)) :=
    measurable_pi_iff.2 fun i =>
      N1_1.measurable_value.comp ((N1_1.measurable_run (r i)).comp (measurable_snd.comp hm))
  have h4 : Measurable (localRec_tFin Ψ j) := hmaps.2.2.2.2.2.2.2.2
  have h : Measurable (vtObs q r Ψ j) :=
    h1.prodMk (h2.prodMk (h3.prodMk (hs.prodMk (hu.prodMk (ht.prodMk h4)))))
  exact h (vtCode_measurable q r hq hr e)

/-! ### 137, decoding -/

def vtAgrees {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) (d : VTData) : Prop :=
  EqOn (vtF d) (localRec_Fext Ψ j w) (closure (halfDisk 2)) ∧
  EqOn (vtA d) (fun u => value ((Ψ w).1.run u)) (Icc 0 1) ∧
  EqOn (vtB d) (fun u => value ((Ψ w).2.run u)) (Icc 0 1) ∧
  vtS d = localRec_sRec Ψ j w ∧ vtU d = localRec_uEx Ψ j w ∧
  vtT d = localRec_tRec Ψ j w ∧ vtL d = localRec_tFin Ψ j w

theorem vt_decode {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col} {e : Side}
    (q : ℕ → ↥(halfDisk 3)) (r : ℕ → VTTime)
    (hq : DenseRange q) (hr : DenseRange r) {Ψ : Fld p.obsWin → Curve × Curve}
    {j : LocalRecSpec p} {w : Fld p.obsWin} (hw : w ∈ localRec_Bobs Ψ e j)
    (ha : ContinuousOn (fun u => value ((Ψ w).1.run u)) (Icc 0 1))
    (hb : ContinuousOn (fun u => value ((Ψ w).2.run u)) (Icc 0 1))
    (hv : w ∈ vtEvent q r e Ψ j) :
    ∃ d ∈ vtOK e, vtAgrees Ψ j w d := by
  obtain ⟨d, hd, hcode⟩ := hv
  have h1 : ∀ i, vtF d (q i) = localRec_F Ψ j w (q i) := fun i =>
    congrFun (congrArg Prod.fst hcode) i
  have h2 : ∀ i, vtA d (r i) = value ((Ψ w).1.run (r i)) := fun i =>
    congrFun (congrArg (fun c : VTCode => c.2.1) hcode) i
  have h3 : ∀ i, vtB d (r i) = value ((Ψ w).2.run (r i)) := fun i =>
    congrFun (congrArg (fun c : VTCode => c.2.2.1) hcode) i
  have hs : vtS d = localRec_sRec Ψ j w := congrArg (fun c : VTCode => c.2.2.2.1) hcode
  have hu : vtU d = localRec_uEx Ψ j w := congrArg (fun c : VTCode => c.2.2.2.2.1) hcode
  have ht : vtT d = localRec_tRec Ψ j w := congrArg (fun c : VTCode => c.2.2.2.2.2.1) hcode
  have hl : vtL d = localRec_tFin Ψ j w := congrArg (fun c : VTCode => c.2.2.2.2.2.2) hcode
  refine ⟨d, hd, ?_, ?_, ?_, hs, hu, ht, hl⟩
  · -- the cap, first inside and then on its boundary
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hpre, -⟩ := hw
    have hconf := localRec_F_conformal_of_preconnected Ψ j hpre
    have hF : ContinuousOn (localRec_F Ψ j w) H := hconf.2.2.2.2.1.continuousOn
    have hin : EqOn (vtF d) (localRec_F Ψ j w) (halfDisk 3) := by
      have hc1 : Continuous fun z : ↥(halfDisk 3) => vtF d z :=
        vt_cont continuous_const continuous_subtype_val fun z => subset_closure z.2
      have hc2 : Continuous fun z : ↥(halfDisk 3) => localRec_F Ψ j w z :=
        continuousOn_iff_continuous_domRestrict.1 (hF.mono inter_subset_left)
      have h5 := hq.equalizer hc1 hc2 (funext fun i => h1 i)
      exact fun z hz => congrFun h5 ⟨z, hz⟩
    intro z hz
    obtain ⟨him, hn⟩ := vt_of_mem_closure two_pos hz
    have hball : ball (0 : ℂ) 3 ∈ 𝓝 z :=
      isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith))
    by_cases hzH : z ∈ H
    · have h6 : localRec_Fext Ψ j w z = localRec_F Ψ j w z := if_pos hzH
      rw [h6]
      exact hin ⟨hzH, mem_of_mem_nhds hball⟩
    · have h6 : localRec_Fext Ψ j w z = limUnder (𝓝[H] z) (localRec_F Ψ j w) := if_neg hzH
      rw [h6]
      haveI := N27_4CapBoundary.neBot_nhdsWithin_H him
      have hmem : halfDisk 3 ∈ 𝓝[H] z :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hball)
      have hz3 : z ∈ closure (halfDisk 3) := vtCap_subset two_pos (by norm_num) hz
      have h7 : Tendsto (vtF d) (𝓝[H] z) (𝓝 (vtF d z)) :=
        (vtF_continuousOn d z hz3).tendsto.mono_left
          (nhdsWithin_le_iff.2 (mem_of_superset hmem subset_closure))
      have h8 : vtF d =ᶠ[𝓝[H] z] localRec_F Ψ j w := mem_of_superset hmem hin
      exact (h7.congr' h8).limUnder_eq.symm
  · have h5 := hr.equalizer d.2.1.continuous (continuousOn_iff_continuous_domRestrict.1 ha)
      (funext fun i => by
        have h6 := h2 i
        unfold vtA at h6
        rw [projIcc_val] at h6
        exact h6)
    intro u hu'
    have h6 := congrFun h5 ⟨u, hu'⟩
    unfold vtA
    rw [projIcc_of_mem zero_le_one hu']
    exact h6
  · have h5 := hr.equalizer d.2.2.1.continuous (continuousOn_iff_continuous_domRestrict.1 hb)
      (funext fun i => by
        have h6 := h3 i
        unfold vtB at h6
        rw [projIcc_val] at h6
        exact h6)
    intro u hu'
    have h6 := congrFun h5 ⟨u, hu'⟩
    unfold vtB
    rw [projIcc_of_mem zero_le_one hu']
    exact h6

end IGBlueprint.Lib.N27_4
