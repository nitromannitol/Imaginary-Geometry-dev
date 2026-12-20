import IGBlueprint.Lib.N21_1PairNoncriticalChain
import IGBlueprint.Lib.N21_1PairCriticalChainVariation
import IGBlueprint.Lib.N21_1PairRestartAtStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair.BoundedRadialSegment

open IGBlueprint.Lib.StrongW

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}
  {z : Ω → RawState a} {H : ℝ≥0}

local notation "Seg" => BoundedRadialSegment P F q μ a B z H

def chainClock (f : ℕ → Seg) (ω : Ω) : ℝ≥0 := sSup (range fun n => (f n).τ ω)

theorem chainClock_bdd (f : ℕ → Seg) (ω : Ω) :
    BddAbove (range fun n => (f n).τ ω) := by
  refine ⟨H,fun t ht => ?_⟩
  obtain ⟨n,hn⟩ := ht
  rw [← hn]
  exact (f n).cap ω

theorem chainClock_le (f : ℕ → Seg) (ω : Ω) : chainClock f ω ≤ H := by
  apply csSup_le (range_nonempty _)
  intro t ht
  obtain ⟨n,hn⟩ := ht
  rw [← hn]
  exact (f n).cap ω

theorem chainClock_ge (f : ℕ → Seg) (n : ℕ) (ω : Ω) :
    (f n).τ ω ≤ chainClock f ω := le_csSup (chainClock_bdd f ω) (mem_range_self n)

theorem isStoppingTime_chainClock (f : ℕ → Seg) :
    IsStoppingTime F (fun ω => (chainClock f ω : WithTop ℝ≥0)) := by
  intro t
  have he : {ω | (chainClock f ω : WithTop ℝ≥0) ≤ t}=
      ⋂ n : ℕ,{ω | ((f n).τ ω : WithTop ℝ≥0) ≤ t} := by
    ext ω
    simp only [mem_setOf_eq,mem_iInter,WithTop.coe_le_coe]
    refine ⟨fun h n => (chainClock_ge f n ω).trans h,fun h => ?_⟩
    apply csSup_le (range_nonempty _)
    intro u hu
    obtain ⟨n,hn⟩ := hu
    rw [← hn]
    exact h n
  rw [he]
  exact MeasurableSet.iInter fun n => (f n).stop t

/-- All samplewise compatible stopping prefixes possess a continuous
closed terminal path at the supremum clock, outside one null set. -/
theorem ae_chain_closed (hq : 0 < q)
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB₀ : ∀ ω,B 0 ω=0) (f : ℕ → Seg) (hf : Monotone f) :
    ∀ᵐ ω ∂P, (0 < chainClock f ω) ∧ Monotone (fun n => (f n).τ ω) ∧
      ∃ X : Radial, X.frozen a ∧ X.life=⊤ ∧
        RawThrough q μ a (B · ω) (z ω) X (chainClock f ω) ∧
        (∀ n t,t ≤ (f n).τ ω → X.W t=((f n).X ω).W t ∧ ∀ i,X.V i t=((f n).X ω).V i t) ∧
        (∀ t≥chainClock f ω,X.W t=X.W (chainClock f ω) ∧ ∀ i,X.V i t=X.V i (chainClock f ω)) := by
  have hcoh := ae_chain_coherent hf
  have hbound : ∀ᵐ ω ∂P, a.total = -2 → ∃ K : ℝ,∀ n i,
    (∫ r in (0:ℝ)..(f n).τ ω,|Real.cot (((f n).X ω).gap a i r.toNNReal/2)|) ≤ K := by
    by_cases h : a.total = -2
    · exact (critical_chain_abs_cot_bound hq h hB hBc hB₀ f hf).mono fun _ hh _ => hh
    · exact ae_of_all _ fun _ h' => (h h').elim
  filter_upwards [ae_all_iff.2 (fun n => (f n).through),hcoh,hbound] with ω hp hc hb
  let D : DetPrefixChain q μ a (B · ω) (z ω) H :=
    ⟨fun n => (f n).X ω,fun n => (f n).τ ω,fun n => (f n).frozen_X ω,fun n => (f n).cap ω,
      (hp 0).1,fun n => (hp n).2,fun n m hnm => (hc n m hnm).1,
      fun n m hnm => (hc n m hnm).2⟩
  refine ⟨D.clock_pos,D.mono,?_⟩
  have hb' (i : a.Idx) : ∃ C : ℝ,∀ t < D.clock,
      (∫ r in (0:ℝ)..t,|Real.cot (D.openPath.gap a i r.toNNReal/2)|) ≤ C := by
    by_cases h : a.total = -2
    · obtain ⟨K,hK⟩ := hb h
      exact ⟨K,fun t ht => D.openPath_abs_bound i (fun n => hK n i) ht⟩
    · exact D.openPath_noncritical_abs_bound (hBc ω) h i
  exact D.exists_closed_of_open_bound (hBc ω) hb'

/-- The continuous terminal paths of a coherent chain are measurable
and adapted, because their stopped coordinates are limits of the
adapted stopped coordinates of the finite segments. -/
theorem exists_chain_upper (hq : 0 < q)
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB₀ : ∀ ω,B 0 ω=0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    (f : ℕ → Seg) (hf : Monotone f) :
    ∃ Y : Seg, (∀ n,f n ≤ Y) ∧ Y.τ=chainClock f := by
  obtain ⟨N,hNm,hN0,hgood⟩ := exists_null_exception (ae_chain_closed hq hB hBc hB₀ f hf)
  have hNae : ∀ᵐ ω ∂P, ω∉N := ae_iff.2 (by simpa using hN0)
  let X (ω : Ω) := if h : ω∉N then Classical.choose (hgood ω h).2.2 else rawStatePath a (0,fun _ => 0)
  have hX (ω : Ω) (hω : ω∉N) : (X ω).frozen a ∧ (X ω).life=⊤ ∧
      RawThrough q μ a (B · ω) (z ω) (X ω) (chainClock f ω) ∧
      (∀ n t,t ≤ (f n).τ ω → (X ω).W t=((f n).X ω).W t ∧ ∀ i,(X ω).V i t=((f n).X ω).V i t) ∧
      (∀ t≥chainClock f ω,(X ω).W t=(X ω).W (chainClock f ω) ∧ ∀ i,(X ω).V i t=(X ω).V i (chainClock f ω)) := by
    simp only [X,dif_pos hω]
    exact Classical.choose_spec (hgood ω hω).2.2
  have hXf (ω : Ω) : (X ω).frozen a := by
    by_cases hω : ω∉N
    · exact (hX ω hω).1
    · simpa only [X,dif_neg hω] using rawStatePath_frozen a (0,fun _ => 0)
  have hLife (ω : Ω) : (X ω).life=⊤ := by
    by_cases hω : ω∉N
    · exact (hX ω hω).2.1
    · simp only [X,dif_neg hω,rawStatePath]
  have hτlim (ω : Ω) (hω : ω∉N) :
      Tendsto (fun n => (f n).τ ω) atTop (𝓝 (chainClock f ω)) :=
    tendsto_atTop_ciSup (hgood ω hω).2.1 (chainClock_bdd f ω)
  have hWlim (t : ℝ≥0) (ω : Ω) (hω : ω∉N) :
      Tendsto (fun n => ((f n).X ω).W (min t ((f n).τ ω))) atTop (𝓝 ((X ω).W t)) := by
    have he (n : ℕ) : ((f n).X ω).W (min t ((f n).τ ω))=(X ω).W (min t ((f n).τ ω)) :=
      ((hX ω hω).2.2.2.1 n _ (min_le_right _ _)).1.symm
    have hct : Continuous (fun u : ℝ≥0 => min t u) := continuous_const.min continuous_id
    have hlim := ((hXf ω).1.comp hct).continuousAt.tendsto.comp (hτlim ω hω)
    have hstop : (X ω).W (min t (chainClock f ω))=(X ω).W t := by
      by_cases ht : t ≤ chainClock f ω
      · rw [min_eq_left ht]
      · rw [min_eq_right (le_of_not_ge ht)]
        exact ((hX ω hω).2.2.2.2 t (le_of_not_ge ht)).1.symm
    change Tendsto (fun n => (X ω).W (min t ((f n).τ ω))) atTop
      (𝓝 ((X ω).W (min t (chainClock f ω)))) at hlim
    rw [hstop] at hlim
    exact hlim.congr (fun n => (he n).symm)
  have hVlim (i : ℕ) (t : ℝ≥0) (ω : Ω) (hω : ω∉N) :
      Tendsto (fun n => ((f n).X ω).V i (min t ((f n).τ ω))) atTop (𝓝 ((X ω).V i t)) := by
    have he (n : ℕ) : ((f n).X ω).V i (min t ((f n).τ ω))=(X ω).V i (min t ((f n).τ ω)) :=
      ((hX ω hω).2.2.2.1 n _ (min_le_right _ _)).2 i |>.symm
    have hct : Continuous (fun u : ℝ≥0 => min t u) := continuous_const.min continuous_id
    have hlim := (((hXf ω).2.1 i).comp hct).continuousAt.tendsto.comp (hτlim ω hω)
    have hstop : (X ω).V i (min t (chainClock f ω))=(X ω).V i t := by
      by_cases ht : t ≤ chainClock f ω
      · rw [min_eq_left ht]
      · rw [min_eq_right (le_of_not_ge ht)]
        exact ((hX ω hω).2.2.2.2 t (le_of_not_ge ht)).2 i |>.symm
    change Tendsto (fun n => (X ω).V i (min t ((f n).τ ω))) atTop
      (𝓝 ((X ω).V i (min t (chainClock f ω)))) at hlim
    rw [hstop] at hlim
    exact hlim.congr (fun n => (he n).symm)
  have hNm0 := hnull N hNm hN0
  have hWm (t : ℝ≥0) : Measurable[F t] (fun ω => (X ω).W t) := by
    let U (n : ℕ) (ω : Ω) := if ω∈N then 0 else ((f n).X ω).W (min t ((f n).τ ω))
    have hUm (n : ℕ) : Measurable[F t] (U n) := by
      have hh := adapted_stop (fun u => ((radial_adapted_coordinates (f n).adapted_X).1 u).stronglyMeasurable)
        (fun ω => ((f n).frozen_X ω).1) (f n).stop
      exact Measurable.ite ((F.mono (show 0 ≤ t from bot_le)) _ hNm0) measurable_const (hh t).measurable
    letI : MeasurableSpace Ω := F t
    apply measurable_of_tendsto_metrizable hUm
    apply tendsto_pi_nhds.2
    intro ω
    by_cases hω : ω∈N
    · simp only [U,hω,if_true,X,not_true_eq_false,dif_neg,rawStatePath]
      exact tendsto_const_nhds
    · simpa only [U,hω,if_false] using hWlim t ω hω
  have hVm (i : ℕ) (t : ℝ≥0) : Measurable[F t] (fun ω => (X ω).V i t) := by
    let U (n : ℕ) (ω : Ω) := if ω∈N then 0 else ((f n).X ω).V i (min t ((f n).τ ω))
    have hUm (n : ℕ) : Measurable[F t] (U n) := by
      have hh := adapted_stop (fun u => ((radial_adapted_coordinates (f n).adapted_X).2 i u).stronglyMeasurable)
        (fun ω => ((f n).frozen_X ω).2.1 i) (f n).stop
      exact Measurable.ite ((F.mono (show 0 ≤ t from bot_le)) _ hNm0) measurable_const (hh t).measurable
    letI : MeasurableSpace Ω := F t
    apply measurable_of_tendsto_metrizable hUm
    apply tendsto_pi_nhds.2
    intro ω
    by_cases hω : ω∈N
    · have hx : (X ω).V i t=0 := by simp [X,hω,rawStatePath]
      rw [hx]
      simp only [U,hω,if_true]
      exact tendsto_const_nhds
    · simpa only [U,hω,if_false] using hVlim i t ω hω
  let Y : Seg :=
    ⟨X,chainClock f,measurable_radial_of_frozen_coordinates
        (fun t => (hWm t).mono (F.le t) le_rfl) (fun i t => (hVm i t).mono (F.le t) le_rfl)
        (by simpa only [hLife] using (measurable_const : Measurable (fun _ : Ω => (⊤:ℝ≥0∞))))
        (fun ω => ⟨(hXf ω).1,(hXf ω).2.1⟩),
      adapted_radial_of_coordinates hWm hVm (fun t => by simp only [hLife]; simp),
      hXf,isStoppingTime_chainClock f,chainClock_le f,
      hNae.mono fun ω hw => ⟨(hgood ω hw).1,(hX ω hw).2.2.1⟩⟩
  refine ⟨Y,fun n => ?_,rfl⟩
  filter_upwards [hNae] with ω hw
  refine ⟨chainClock_ge f n ω,fun t ht => ?_⟩
  have hh := (hX ω hw).2.2.2.1 n t ht
  exact ⟨hh.1.symm,fun i => (hh.2 i).symm⟩

end IGBlueprint.Lib.N21_1Pair.BoundedRadialSegment
