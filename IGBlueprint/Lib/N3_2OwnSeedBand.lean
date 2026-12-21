import IGBlueprint.Lib.N3_2ActualExtendedCorrection
import InteractingSLE.Spec.ZhanGT4.DualSeedPathCut
import InteractingSLE.Spec.ZhanGT4.A1CommonStoch

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4

/-- The positive own seed-gap band is constructed from the actual
capped continuous force and driver processes. Its stopping times
exhaust the whole protected interval after every positive restart. -/
theorem exists_actual_own_seed_bands {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0→Ω→ℝ}
    (hW : IsStronglyProgressive 𝓕 W) (hV : IsStronglyProgressive 𝓕 V)
    {T : Ω→ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω=>(T ω:WithTop ℝ≥0))
    (hWc : ∀ ω,ContinuousOn (W · ω) (Icc 0 (T ω)))
    (hVc : ∀ ω,ContinuousOn (V · ω) (Icc 0 (T ω)))
    (hne : ∀ ω t,0<t→t≤T ω→V t ω≠W t ω)
    {ε R : ℝ≥0} (hε : 0<ε) (hTR : ∀ ω,T ω≤ε+R) :
    ∃ E : ℕ→Set Ω,∃ S : ℕ→Ω→ℝ≥0,
      (∀ k,MeasurableSet[𝓕 ε] (E k)) ∧
      (∀ k,IsStoppingTime 𝓕 fun ω=>(onEvS (E k) ε (S k) ω:WithTop ℝ≥0)) ∧
      (∀ k ω,ω∈E k→ε≤S k ω ∧ S k ω≤T ω) ∧
      (∀ k ω,ω∈E k→∀ t∈Icc (ε:ℝ) (S k ω),
          1/((k:ℝ)+1)≤|V t.toNNReal ω-W t.toNNReal ω| ∧
          |V t.toNNReal ω-W t.toNNReal ω|≤(k:ℝ)+1) ∧
      (∀ ω,ε≤T ω→∀ᶠ k in atTop,ω∈E k ∧ S k ω=T ω) := by
  let Y (i : Unit) (t : ℝ≥0) (ω : Ω) := V (min t (T ω)) ω-W (min t (T ω)) ω
  have hYc (i : Unit) (ω : Ω) : Continuous (Y i · ω) := by
    have hmap : MapsTo (fun t : ℝ≥0=>min t (T ω)) univ (Icc 0 (T ω)) :=
      fun t _=>⟨zero_le _,min_le_right _ _⟩
    exact (continuousOn_univ.1 ((hVc ω).comp (continuous_id.min continuous_const).continuousOn hmap)).sub
      (continuousOn_univ.1 ((hWc ω).comp (continuous_id.min continuous_const).continuousOn hmap))
  have hYm (i : Unit) (t : ℝ≥0) : Measurable[𝓕 t] (Y i t) :=
    ((hV.stronglyAdapted_stoppedProcess hT t).measurable).sub
      ((hW.stronglyAdapted_stoppedProcess hT t).measurable)
  let E (k : ℕ) := bandEv Y (1/((k:ℝ)+1)) ((k:ℝ)+1) ε T
  let S (k : ℕ) := bandExit Y (1/((k:ℝ)+1)) ((k:ℝ)+1) ε R T
  have hE (k : ℕ) : MeasurableSet[𝓕 ε] (E k) := measurableSet_bandEv hYm hT
  have hS (k : ℕ) : IsStoppingTime 𝓕 fun ω=>(S k ω:WithTop ℝ≥0) :=
    isStoppingTime_bandExit hYc hYm hT
  have hES (k : ℕ) (ω : Ω) (hω : ω∈E k) : ε≤S k ω ∧ S k ω≤T ω :=
    ⟨le_bandExit _,bandExit_le hω.1⟩
  refine ⟨E,S,hE,?_,hES,?_,?_⟩
  · intro k
    exact isStoppingTime_onEvS (hS k) (fun ω=>le_bandExit _) (hE k)
  · intro k ω hω t ht
    have h := bounds_of_mem_Icc_bandExit (R:=R) hYc hω ht ()
    have htT : t.toNNReal≤T ω := Real.toNNReal_le_iff_le_coe.2
      (ht.2.trans (NNReal.coe_le_coe.2 (hES k ω hω).2))
    simpa [Y,min_eq_left htT] using h
  · intro ω hεT
    exact eventually_bandEv_bandExit_eq hYc hεT (hTR ω)
      (fun i t ht htT=>by dsimp [Y];rw [min_eq_left htT];exact sub_ne_zero.2 (hne ω t (hε.trans_le ht) htT))

end IGBlueprint.Lib.N3_2
