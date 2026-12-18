import IGBlueprint.Lib.N21_1PairPrefixPaste
import InteractingSLE.Spec.Sec5.MarkovStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Restart QuantumZipper.StrongMarkov

theorem rawState_at_stop_measurable {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0)))
    (hXa : Adapted F (fun t ω => (X ω).past t)) {a : CircleWord}
    (hXf : ∀ ω, (X ω).frozen a) :
    Measurable[restartFiltration F T hT 0] (fun ω => radialRawState a (X ω) (T ω)) := by
  obtain ⟨hW,hV⟩ := radial_adapted_coordinates hXa
  have hWp : IsStronglyProgressive F (fun t ω => (X ω).W t) :=
    isStronglyProgressive_of_rightContinuous (fun t => (hW t).stronglyMeasurable)
      (fun ω _ => (hXf ω).1.continuousWithinAt)
  have hVp (i : ℕ) : IsStronglyProgressive F (fun t ω => (X ω).V i t) :=
    isStronglyProgressive_of_rightContinuous (fun t => (hV i t).stronglyMeasurable)
      (fun ω _ => ((hXf ω).2.1 i).continuousWithinAt)
  letI : MeasurableSpace Ω := restartFiltration F T hT 0
  exact (measurable_restart_eval_zero hWp hT 0).prodMk
    (Measurable.of_eval fun i => measurable_restart_eval_zero (hVp i.val) hT 0)

/-- A full-measure assertion can be enforced away from one measurable
null set, with that set available at the initial observation. -/
theorem exists_null_exception {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Ω → Prop}
    (hp : ∀ᵐ ω ∂P, p ω) :
    ∃ N : Set Ω, MeasurableSet N ∧ P N=0 ∧ ∀ ω ∉ N, p ω := by
  obtain ⟨N,hsub,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  exact ⟨N,hNm,hN0,fun ω hω => by
    by_contra hbad
    exact hω (hsub hbad)⟩

/-- A live strictly positive stopping prefix can be extended by a
strictly positive amount, preserving every original angular coordinate
through the old stopping time. -/
theorem exists_radial_prefix_extension {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
    {q μ : ℝ} (hq : 0<q) (a : CircleWord) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    {z : Ω → RawState a} {X : Ω → Radial} {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0)))
    (hXa : Adapted F (fun t ω => (X ω).past t)) (hXf : ∀ ω, (X ω).frozen a)
    (hX : ∀ᵐ ω ∂P, 0 < T ω ∧ RawPrefix q μ a (B · ω) (z ω) (X ω) (T ω)) :
    ∃ Y : Ω → Radial, Measurable Y ∧ Adapted F (fun t ω => (Y ω).past t) ∧
      (∀ ω, (Y ω).frozen a ∧ (Y ω).life=⊤) ∧
      ∃ S : Ω → ℝ≥0, IsStoppingTime F (fun ω => (S ω : WithTop ℝ≥0)) ∧
        (∀ ω, T ω≤S ω ∧ ∀ t≤T ω, (Y ω).W t=(X ω).W t ∧ ∀ i, (Y ω).V i t=(X ω).V i t) ∧
        ∀ᵐ ω ∂P, T ω < S ω ∧ S ω≤T ω+1 ∧ RawPrefix q μ a (B · ω) (z ω) (Y ω) (S ω) := by
  let G := restartFiltration F T hT
  let v (ω : Ω) := radialRawState a (X ω) (T ω)
  have hvm : Measurable[G 0] v := rawState_at_stop_measurable hT hXa hXf
  obtain ⟨N,hNm,hN0,hgood⟩ := exists_null_exception hX
  have hNae : ∀ᵐ ω ∂P, ω∉N := ae_iff.2 (by simpa using hN0)
  obtain ⟨ω₀,hω₀⟩ := hNae.exists
  let s (ω : Ω) := if ω∈N then ω₀ else ω
  let v' (ω : Ω) := v (s ω)
  have hs (ω : Ω) : s ω∉N := by
    by_cases h : ω∈N <;> simp [s,h,hω₀]
  have hv'm : Measurable[G 0] v' := by
    have he : v' = fun ω => if ω∈N then v ω₀ else v ω := by
      funext ω
      by_cases h : ω∈N <;> simp [v',s,h]
    rw [he]
    exact Measurable.ite (null_restart hT hnull N hNm hN0) measurable_const hvm
  have hOrderRange (ω : Ω) : Monotone (rawStateGap a (v' ω)) ∧
      ∀ i, rawStateGap a (v' ω) i∈Icc 0 (2*π) := by
    have ho := ((hgood (s ω) (hs ω)).2 (T (s ω)) le_rfl).1
    rw [ordered_cut_iff] at ho
    exact ho
  have hLive (ω : Ω) : ¬(rawStateWord a (v' ω)).killed := by
    change ¬(rawStateWord a (radialRawState a (X (s ω)) (T (s ω)))).killed
    rw [rawStateWord_radialRawState]
    exact ((hgood (s ω) (hs ω)).2 (T (s ω)) le_rfl).2.1
  have hOpp (ω : Ω) : ¬((∃ i : a.Idx,rawStateGap a (v' ω) i=0) ∧
      (∃ i : a.Idx,rawStateGap a (v' ω) i=2*π)) :=
    (hgood (s ω) (hs ω)).2.no_opposite (hXf (s ω)) (hgood (s ω) (hs ω)).1
  have hB' := filteredBrownian_restart hB hBc hT
  have hB'c (ω : Ω) : Continuous (smShift B T · ω) :=
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  obtain ⟨Z,hZm,hZa,hZf,τ,hτ,hZ⟩ := exists_radial_random_restart (μ := μ) hq a hB' hB'c
    (fun ω => by simp [smShift]) (null_restart hT hnull) hv'm
    (fun ω => (hOrderRange ω).1) (fun ω => (hOrderRange ω).2) hLive hOpp
  have hZgood : ∀ᵐ ω ∂P, ω∉N ∧ RawWindow q μ a (smShift B T · ω) (v ω) (Z ω) (τ ω) := by
    filter_upwards [hNae,hZ] with ω hω hz
    refine ⟨hω,?_⟩
    simpa only [v',s,hω,if_false] using hz
  obtain ⟨M,hMm,hM0,hgood'⟩ := exists_null_exception hZgood
  let Z' (ω : Ω) := if ω∈M then rawStatePath a (v ω) else Z ω
  have hZ'f (ω : Ω) : (Z' ω).frozen a := by
    by_cases h : ω∈M
    · simpa only [Z',h,if_true] using rawStatePath_frozen a (v ω)
    · simpa only [Z',h,if_false] using hZf ω
  have hmatch (ω : Ω) : radialRawState a (Z' ω) 0=v ω := by
    by_cases h : ω∈M
    · simp only [Z',h,if_true]
      refine Prod.ext ?_ ?_
      · rfl
      · funext i
        simp [radialRawState,rawStatePath,i.isLt]
    · simp only [Z',h,if_false]
      exact (hgood' ω h).2.prefix.initial (by simp [smShift])
  have hW (ω : Ω) : (Z' ω).W 0=(X ω).W (T ω) := congrArg Prod.fst (hmatch ω)
  have hV (ω : Ω) (i : ℕ) : (Z' ω).V i 0=(X ω).V i (T ω) := by
    by_cases hi : i<a.data.length
    · exact congrArg (fun p : RawState a => p.2 ⟨i,hi⟩) (hmatch ω)
    · rw [(hZ'f ω).2.2.1 i (not_lt.1 hi),(hXf ω).2.2.1 i (not_lt.1 hi)]
  obtain ⟨hZw,hZv⟩ := radial_adapted_coordinates hZa
  have hMmG (t : ℝ≥0) : MeasurableSet[G t] M := (G.mono (show 0≤t from bot_le)) _
    (null_restart hT hnull M hMm hM0)
  have hZ'w (t : ℝ≥0) : Measurable[G t] (fun ω => (Z' ω).W t) := by
    change Measurable[G t] (fun ω => (if ω∈M then rawStatePath a (v ω) else Z ω).W t)
    have hm : Measurable[G t] (fun ω => (v ω).1) := (hvm.fst).mono (G.mono (show 0≤t from bot_le)) le_rfl
    have he : (fun ω => (if ω∈M then rawStatePath a (v ω) else Z ω).W t)=
        fun ω => if ω∈M then (v ω).1 else (Z ω).W t := by
      funext ω
      by_cases h : ω∈M <;> simp [h,rawStatePath]
    rw [he]
    exact Measurable.ite (hMmG t) hm (hZw t)
  have hZ'v (i : ℕ) (t : ℝ≥0) : Measurable[G t] (fun ω => (Z' ω).V i t) := by
    have hm : Measurable[G t] (fun ω => (rawStatePath a (v ω)).V i t) := by
      by_cases hi : i<a.data.length
      · simp only [rawStatePath,dif_pos hi]
        exact ((measurable_pi_apply (⟨i,hi⟩ : a.Idx)).comp hvm.snd).mono (G.mono (show 0≤t from bot_le)) le_rfl
      · simp only [rawStatePath,dif_neg hi]; exact measurable_const
    have he : (fun ω => (Z' ω).V i t)=fun ω => if ω∈M then (rawStatePath a (v ω)).V i t else (Z ω).V i t := by
      funext ω
      by_cases h : ω∈M <;> simp [Z',h]
    rw [he]
    exact Measurable.ite (hMmG t) hm (hZv i t)
  let Y (ω : Ω) := pasteRadial (T ω) (X ω) (Z' ω)
  let S (ω : Ω) := T ω+τ ω
  have hS : IsStoppingTime F (fun ω => (S ω : WithTop ℝ≥0)) := by
    exact Sec5.Markov.isStoppingTime_restartTime hT
      (fun A hA hA0 t => (F.mono (show 0≤t from bot_le)) _ (hnull A hA hA0)) hτ
      (ae_of_all _ fun _ => WithTop.coe_ne_top)
  have hYf (ω : Ω) : (Y ω).frozen a := pasteRadial_frozen (hXf ω) (hZ'f ω) (hW ω) (hV ω)
  obtain ⟨hXw,hXv⟩ := radial_adapted_coordinates hXa
  have hYw (t : ℝ≥0) : Measurable[F t] (fun ω => (Y ω).W t) :=
    measurable_paste_restart hT hXw hZ'w (fun ω => (hZ'f ω).1) t
  have hYv (i : ℕ) (t : ℝ≥0) : Measurable[F t] (fun ω => (Y ω).V i t) :=
    measurable_paste_restart hT (hXv i) (hZ'v i) (fun ω => (hZ'f ω).2.1 i) t
  refine ⟨Y,measurable_radial_of_frozen_coordinates
    (fun t => (hYw t).mono (F.le t) le_rfl) (fun i t => (hYv i t).mono (F.le t) le_rfl)
    measurable_const (fun ω => ⟨(hYf ω).1,(hYf ω).2.1⟩),
    adapted_radial_of_coordinates hYw hYv (fun t => by change Measurable[F t] (fun _ : Ω => if (⊤:ℝ≥0∞)≤(t:ℝ≥0∞) then ⊤ else ⊤); simp),
    fun ω => ⟨hYf ω,rfl⟩,S,hS,fun ω => ⟨le_self_add,fun t ht => pasteRadial_left (hW ω) (hV ω) t ht⟩,?_⟩
  have hMae : ∀ᵐ ω ∂P, ω∉M := ae_iff.2 (by simpa using hM0)
  filter_upwards [hX,hMae] with ω hx hω
  have hz := (hgood' ω hω).2
  refine ⟨lt_add_of_pos_right _ hz.1,add_le_add le_rfl hz.2.1,?_⟩
  have he : Z' ω=Z ω := if_neg hω
  change RawPrefix q μ a (B · ω) (z ω) (pasteRadial (T ω) (X ω) (Z' ω)) (T ω+τ ω)
  rw [he]
  exact rawPrefix_paste (hXf ω) (hZf ω) hx.2 hz.prefix

end IGBlueprint.Lib.N21_1Pair
