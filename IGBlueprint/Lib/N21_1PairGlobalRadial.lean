import IGBlueprint.Lib.N21_1PairGrowingSegments
import InteractingSLE.Spec.Ito.FiltrationBasic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW QuantumZipper.StrongMarkov

theorem measurable_seenClock {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    Measurable[F t] (fun ω => if T ω ≤ t then (T ω:ℝ≥0∞) else ⊤) := by
  have hm : Measurable[F t] (fun ω => min (T ω) t) := by
    apply measurable_of_Iic
    intro s
    by_cases hs : t ≤ s
    · have he : (fun ω => min (T ω) t) ⁻¹' Iic s = univ :=
        eq_univ_of_forall fun ω => (min_le_right _ _).trans hs
      rw [he]
      exact MeasurableSet.univ
    · have he : (fun ω => min (T ω) t) ⁻¹' Iic s = {ω | (T ω : WithTop ℝ≥0) ≤ s} := by
        ext ω
        change min (T ω) t ≤ s ↔ (T ω : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)
        rw [WithTop.coe_le_coe,min_le_iff]
        simp only [hs,or_false]
      rw [he]
      exact (F.mono (le_of_not_ge hs)) _ (hT s)
  have he : (fun ω => if T ω ≤ t then (T ω:ℝ≥0∞) else ⊤)=
      fun ω => if T ω ≤ t then (min (T ω) t:ℝ≥0∞) else ⊤ := by
    funext ω
    by_cases h : T ω ≤ t <;> simp [h,min_eq_left]
  rw [he]
  exact Measurable.ite (by simpa only [WithTop.coe_le_coe] using hT t)
    (measurable_coe_nnreal_ennreal.comp hm) measurable_const

theorem seen_iSup_clock (T : ℕ → ℝ≥0) (t : ℝ≥0) :
    (if (⨆ n,(T n:ℝ≥0∞)) ≤ (t:ℝ≥0∞) then (⨆ n,(T n:ℝ≥0∞)) else ⊤)=
      ⨆ n,if T n ≤ t then (T n:ℝ≥0∞) else ⊤ := by
  by_cases h : (⨆ n,(T n:ℝ≥0∞)) ≤ (t:ℝ≥0∞)
  · have hn (n : ℕ) : T n ≤ t := ENNReal.coe_le_coe.1 ((le_iSup (fun n => (T n:ℝ≥0∞)) n).trans h)
    simp only [h,ite_true,hn]
  · have hn : ∃ n,¬T n ≤ t := by
      by_contra hh
      push_neg at hh
      exact h (iSup_le fun n => ENNReal.coe_le_coe.2 (hh n))
    obtain ⟨n,hn⟩ := hn
    rw [if_neg h]
    apply le_antisymm ?_ le_top
    calc
      ⊤ = (if T n ≤ t then (T n:ℝ≥0∞) else ⊤) := (if_neg hn).symm
      _ ≤ _ := le_iSup (fun n => if T n ≤ t then (T n:ℝ≥0∞) else ⊤) n

/-- A single adapted solution on the entire lifetime follows from
the compatible maximal segments on successive bounded horizons. -/
theorem exists_radialSDE_live {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
    {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (haK : ¬a.killed)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω,B 0 ω=0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S) :
    ∃ X : Ω → Radial, RadialSDE q μ a P F X B := by
  obtain ⟨f,hreach,hstep⟩ := exists_growing_radial_segments (μ := μ) hq ha haK hB hBc hB₀ hnull
  let L (ω : Ω) : ℝ≥0∞ := ⨆ n : ℕ,((f n).τ ω:ℝ≥0∞)
  have hfinal : ∀ᵐ ω ∂P, ∃ R : Radial, R.solves q μ a (B · ω) ∧ R.life=L ω ∧
      (∀ t,Tendsto (fun n => ((f n).X ω).W (min t ((f n).τ ω))) atTop (𝓝 (R.W t))) ∧
      (∀ i t,Tendsto (fun n => ((f n).X ω).V i (min t ((f n).τ ω))) atTop (𝓝 (R.V i t))) := by
    filter_upwards [ae_all_iff.2 hreach,ae_all_iff.2 hstep,
      ae_all_iff.2 (fun n => (f n).through)] with ω hr hs ht
    have hcoh (n m : ℕ) (hnm : n ≤ m) :
        (f n).τ ω ≤ (f m).τ ω ∧ ∀ t ≤ (f n).τ ω,
          ((f n).X ω).W t=((f m).X ω).W t ∧ ∀ i,((f n).X ω).V i t=((f m).X ω).V i t := by
      induction m,hnm using Nat.le_induction with
      | base => exact ⟨le_rfl,fun t _ => ⟨rfl,fun _ => rfl⟩⟩
      | succ m hnm ih =>
        refine ⟨ih.1.trans (hs m).1,fun t hnt => ?_⟩
        have hnm' := ih.2 t hnt
        have hstep' := (hs m).2 t (hnt.trans ih.1)
        exact ⟨hnm'.1.trans hstep'.1,fun i => (hnm'.2 i).trans (hstep'.2 i)⟩
    let D : DetGlobalChain q μ a (B · ω) :=
      ⟨fun n => (f n).X ω,fun n => (f n).τ ω,fun n => (f n).frozen_X ω,
        fun n => (ht n).2,hr,fun n m h => (hcoh n m h).1,fun n m h => (hcoh n m h).2⟩
    exact D.exists_final_radial
  obtain ⟨N,hNm,hN0,hgood⟩ := exists_null_exception hfinal
  have hNae : ∀ᵐ ω ∂P, ω∉N := ae_iff.2 (by simpa using hN0)
  let X (ω : Ω) := if h : ω∉N then Classical.choose (hgood ω h) else rawStatePath a (0,fun _ => 0)
  have hX (ω : Ω) (hω : ω∉N) : (X ω).solves q μ a (B · ω) ∧ (X ω).life=L ω ∧
      (∀ t,Tendsto (fun n => ((f n).X ω).W (min t ((f n).τ ω))) atTop (𝓝 ((X ω).W t))) ∧
      (∀ i t,Tendsto (fun n => ((f n).X ω).V i (min t ((f n).τ ω))) atTop (𝓝 ((X ω).V i t))) := by
    simp only [X,dif_pos hω]
    exact Classical.choose_spec (hgood ω hω)
  have hXf (ω : Ω) : (X ω).frozen a := by
    by_cases hω : ω∉N
    · exact (hX ω hω).1.1
    · simpa only [X,dif_neg hω] using rawStatePath_frozen a (0,fun _ => 0)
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
    · simp only [U,hω,ite_true,X,not_true_eq_false,dif_neg,rawStatePath]
      exact tendsto_const_nhds
    · simpa only [U,hω,ite_false] using (hX ω hω).2.2.1 t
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
      simp only [U,hω,ite_true]
      exact tendsto_const_nhds
    · simpa only [U,hω,ite_false] using (hX ω hω).2.2.2 i t
  have hLife : (fun ω => (X ω).life)=fun ω => if ω∈N then ⊤ else L ω := by
    funext ω
    by_cases hω : ω∈N
    · simp [X,hω,rawStatePath]
    · simpa only [hω,ite_false] using (hX ω hω).2.1
  have hLm : Measurable (fun ω => (X ω).life) := by
    rw [hLife]
    exact Measurable.ite hNm measurable_const (Measurable.iSup fun n =>
      measurable_coe_nnreal_ennreal.comp (measurable_of_isStoppingTime (f n).stop))
  have hLa (t : ℝ≥0) : Measurable[F t] (fun ω => if (X ω).life ≤ (t:ℝ≥0∞) then (X ω).life else ⊤) := by
    have he : (fun ω => if (X ω).life ≤ (t:ℝ≥0∞) then (X ω).life else ⊤)=
        fun ω => if ω∈N then ⊤ else ⨆ n,if (f n).τ ω ≤ t then ((f n).τ ω:ℝ≥0∞) else ⊤ := by
      funext ω
      by_cases hω : ω∈N
      · simp [X,hω,rawStatePath]
      · have hl := (hX ω hω).2.1
        rw [hl]
        simp only [hω,ite_false,L]
        exact seen_iSup_clock (fun n => (f n).τ ω) t
    rw [he]
    exact Measurable.ite ((F.mono (show 0 ≤ t from bot_le)) _ hNm0) measurable_const
      (Measurable.iSup fun n => measurable_seenClock (f n).stop t)
  refine ⟨X,inferInstance,measurable_radial_of_frozen_coordinates
    (fun t => (hWm t).mono (F.le t) le_rfl) (fun i t => (hVm i t).mono (F.le t) le_rfl)
    hLm (fun ω => ⟨(hXf ω).1,(hXf ω).2.1⟩),hB,adapted_radial_of_coordinates hWm hVm hLa,
    hNae.mono fun ω hw => (hX ω hw).1⟩

/-- The exact radial law exists for every ordered finite labelled word
and every positive diffusivity, with any angular drift. -/
theorem exists_radialLaw_all {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) :
    ∃ ν,RadialLaw q μ a ν := by
  by_cases hk : a.killed
  · exact ⟨_,killedRadial_law ha hk⟩
  obtain ⟨Ω,mΩ,P,hP,B,hB,hBm,hBc,hB0⟩ := IGBlueprint.Lib.OneUnique.exists_goodBM
  letI : IsProbabilityMeasure P := hP
  let F := InteractingSLE.Bessel.natFilt hBm
  have hf : IsFilteredBrownianReal F B P := InteractingSLE.OneForce.isFilteredBrownianReal_natFilt hB hBm
  let G := InteractingSLE.usualAugmentation F P
  letI : G.IsRightContinuous := InteractingSLE.Ito.isRightContinuous_usualAugmentation F P
  have hg : IsFilteredBrownianReal G B P := InteractingSLE.Ito.isFilteredBrownianReal_usualAugmentation hf
  obtain ⟨X,hX⟩ := exists_radialSDE_live (μ := μ) hq ha hk hg hBc hB0
    (fun N hNm hN0 => InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hNm hN0 0)
  exact ⟨P.map X,⟨Ω,mΩ,P⟩,G,X,B,hX,hX.2.1.aemeasurable,rfl⟩

theorem existsUnique_radialLaw_all {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) :
    ∃! ν,RadialLaw q μ a ν :=
  existsUnique_radialLaw_of_exists hq (exists_radialLaw_all hq ha)

end IGBlueprint.Lib.N21_1Pair
