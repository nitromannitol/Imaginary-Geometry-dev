import IGBlueprint.Lib.N3_2IntermediateTraceLaw
import IGBlueprint.Lib.N3_2IntermediateSimpleGlobal

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper

/-- A countable compact-window test of the strict positive imaginary
part of a continuous trace at every positive finite time. -/
def InteriorTipTest (η : ℝ≥0→ℂ) : Prop :=
  ∀ n : ℕ,∃ m : ℕ,∀ r : ℚ,
    (r:ℝ).toNNReal∈Icc (1/((n:ℝ≥0)+1)) ((n:ℝ≥0)+1) →
      1/((m:ℝ)+1)≤(η (r:ℝ).toNNReal).im

theorem interiorTipTest_iff {η : ℝ≥0→ℂ} (hc : Continuous η) :
    InteriorTipTest η ↔ ∀ t : ℝ≥0,0<t→η t∈H := by
  have hDense : DenseRange (fun q : ℚ=>(q:ℝ).toNNReal) :=
    Real.surjective_toNNReal.denseRange.comp Rat.denseRange_cast Real.continuous_toNNReal
  constructor
  · intro h t ht
    obtain ⟨n,hn⟩ := exists_nat_gt (max (t:ℝ) (1/(t:ℝ)))
    have ht' : 0<(t:ℝ) := by exact_mod_cast ht
    have hnt : 1/(t:ℝ)<(n:ℝ)+1 := (le_max_right _ _).trans_lt (hn.trans (lt_add_one _))
    have htn : t<(n:ℝ≥0)+1 := by exact_mod_cast (le_max_left (t:ℝ) (1/(t:ℝ))).trans_lt (hn.trans (lt_add_one _))
    have hnt' : 1/((n:ℝ≥0)+1)<t := by
      apply (div_lt_iff₀ (show 0<(n:ℝ≥0)+1 by positivity)).2
      exact_mod_cast (by nlinarith only [(div_lt_iff₀ ht').1 hnt] : (1:ℝ)<(t:ℝ)*((n:ℝ)+1))
    obtain ⟨m,hm⟩ := h n
    change 0<(η t).im
    by_contra! hIm
    let K := Ioo (1/((n:ℝ≥0)+1)) ((n:ℝ≥0)+1)∩{s | (η s).im<1/((m:ℝ)+1)}
    have hK : IsOpen K := isOpen_Ioo.inter
      (isOpen_lt (Complex.continuous_im.comp hc) continuous_const)
    have htK : t∈K := ⟨⟨hnt',htn⟩,hIm.trans_lt (by positivity)⟩
    obtain ⟨r,hr⟩ := hDense.exists_mem_open hK ⟨t,htK⟩
    exact hr.2.not_ge (hm r (Ioo_subset_Icc_self hr.1))
  · intro h n
    have hlow : 0<(1/((n:ℝ≥0)+1)) := by positivity
    have hn : 1/((n:ℝ≥0)+1)≤(n:ℝ≥0)+1 := by
      apply (div_le_iff₀ (show 0<(n:ℝ≥0)+1 by positivity)).2
      nlinarith [show 0≤(n:ℝ≥0) from bot_le]
    obtain ⟨a,ha,ham⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hn) (Complex.continuous_im.comp hc).continuousOn
    have hfa : 0<(η a).im := h a (hlow.trans_le ha.1)
    obtain ⟨m,hm⟩ := exists_nat_gt (1/(η a).im)
    refine ⟨m,fun r hr=>?_⟩
    have hm' : 1/((m:ℝ)+1)≤(η a).im := by
      apply (div_le_iff₀ (show 0<(m:ℝ)+1 by positivity)).2
      nlinarith only [(div_lt_iff₀ hfa).1 hm,hfa]
    exact hm'.trans (ham hr)

/-- Borel event on the exact global solution relation: all finite
generating traces exist and canonical tip imaginary parts have the
strict positive compact-window test. -/
def GapInteriorTrace (k ρ d : ℝ) (z : GapRecord) : Prop :=
  GapGlobalRelation k ρ d z ∧ (∀ n : ℕ,∃ η,IsGeneratingTrace (gapDriver z) (n:ℝ≥0) η) ∧
    InteriorTipTest (fun t=>LP.traceAt t (gapDriver z))

theorem measurableSet_gapInteriorTrace {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d) :
    MeasurableSet {z : GapRecord | GapInteriorTrace k ρ d z} := by
  let G : Set GapRecord := {z | GapGlobalRelation k ρ d z}
  have hG : MeasurableSet G := measurableSet_gapGlobalRelation hd
  have he := MeasurableEmbedding.subtype_coe hG
  let W (t : ℝ≥0) (z : G) := gapDriver z.1 t
  have hWm (t : ℝ≥0) : Measurable (W t) := (measurable_gapDriver t).comp measurable_subtype_coe
  have hWc (z : G) : Continuous (W · z) := continuous_gapDriver hk hk4 hρ z.2
  have hW0 (z : G) : W 0 z=0 := by simp [W,gapDriver,z.2.2.1]
  have hGen (n : ℕ) := Restart.RetLeaf.measurableSet_exists_isGeneratingTrace hWm hWc hW0 (n:ℝ≥0)
  have hTip (t : ℝ≥0) : Measurable (fun z : G=>LP.traceAt t (W · z)) :=
    (LP.measurable_traceAt t).comp (measurable_pi_iff.2 hWm)
  have hInterior : MeasurableSet {z : G | InteriorTipTest (fun t=>LP.traceAt t (W · z))} := by
    unfold InteriorTipTest
    rw [setOf_forall]
    exact MeasurableSet.iInter fun n=>by
      rw [setOf_exists]
      exact MeasurableSet.iUnion fun m=>by
        rw [setOf_forall]
        exact MeasurableSet.iInter fun r=>by
          by_cases hr : (r:ℝ).toNNReal∈Icc (1/((n:ℝ≥0)+1)) ((n:ℝ≥0)+1)
          · simpa [hr] using (measurableSet_le measurable_const (Complex.continuous_im.measurable.comp (hTip (r:ℝ).toNNReal)) :
              MeasurableSet {z : G | 1/((m:ℝ)+1)≤(LP.traceAt (r:ℝ).toNNReal (W · z)).im})
          · simp [hr]
  have hSub : MeasurableSet ({z : G | ∀ n : ℕ,∃ η,IsGeneratingTrace (W · z) (n:ℝ≥0) η}∩
      {z : G | InteriorTipTest (fun t=>LP.traceAt t (W · z))}) :=
    (by rw [setOf_forall];exact MeasurableSet.iInter hGen).inter hInterior
  have hImg := he.measurableSet_image.2 hSub
  convert hImg using 1
  ext z
  simp only [mem_image,mem_inter_iff,mem_setOf_eq,GapInteriorTrace]
  constructor
  · rintro ⟨hz,hgen,hint⟩
    exact ⟨⟨z,hz⟩,⟨hgen,hint⟩,rfl⟩
  · rintro ⟨q,⟨hgen,hint⟩,rfl⟩
    exact ⟨q.2,hgen,hint⟩

/-- On the exact Borel good event the universal canonical trace is
globally generating, never visits the boundary at positive finite
time, and is unbounded. -/
theorem gapInteriorTrace_has_trace {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {z : GapRecord} (hz : GapInteriorTrace k ρ d z) :
    IsGeneratingTrace (gapDriver z) ⊤ (fun t=>LP.traceAt t (gapDriver z)) ∧
      (∀ t : ℝ≥0,0<t→LP.traceAt t (gapDriver z)∈H) ∧
      ∀ R : ℝ,∃ t : ℝ≥0,R<‖LP.traceAt t (gapDriver z)‖ := by
  have hWc := continuous_gapDriver hk hk4 hρ hz.1
  have hW0 : gapDriver z 0=0 := by simp [gapDriver,hz.1.2.1]
  have hGen := trace_of_unbounded_local_horizons hWc hW0 (fun t=>by
    obtain ⟨n,hn⟩ := exists_nat_gt (t:ℝ)
    obtain ⟨η,hη⟩ := hz.2.1 n
    exact ⟨(n:ℝ≥0),by exact_mod_cast hn,η,hη⟩)
  exact ⟨hGen,interiorTipTest_iff (continuousOn_univ.1 (hGen.2.1.mono fun _ _=>le_top)) |>.1 hz.2.2,
    global_generating_trace_unbounded hWc hW0 hGen⟩

end IGBlueprint.Lib.N3_2
