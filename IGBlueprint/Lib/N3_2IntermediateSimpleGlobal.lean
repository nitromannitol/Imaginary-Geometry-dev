import IGBlueprint.Lib.N3_2ZhanTraceGlue
import IGBlueprint.Lib.N3_2IntermediateSimpleCollar

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Sec2

/-- The actual global intermediate process has a generating trace on
every finite interval of its infinite lifetime. The collars exhaust
pathwise because the intermark gap is continuous and positive, including
the initial time, and the removable correction allows a zero first seed. -/
theorem intermediate_global_has_simple_trace {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k ρ d : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d)
    {W B : ℝ≥0  →  Ω  →  ℝ} {V : Fin 2  →  ℝ≥0  →  Ω  →  ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P)
    (hWm : ∀ t, Measurable[𝓕 t] (W t)) (hVm : ∀ i t, Measurable[𝓕 t] (V i t))
    (hp : ∀ᵐ ω ∂P, Continuous (W · ω) ∧ (∀ i,Continuous (V i · ω)) ∧
      W 0 ω=0 ∧ V 0 0 ω=0 ∧ V 1 0 ω=d ∧
      (∀ t,0<t  →  W t ω<V 0 t ω ∧ V 0 t ω<V 1 t ω) ∧
      (∀ t,IntervalIntegrable (fun s : ℝ => (V 0 s.toNNReal ω-W s.toNNReal ω)⁻¹) volume 0 t) ∧
      (∀ t,W t ω=Real.sqrt k*B t ω+∫ s in (0:ℝ)..t,
        intermediateJ k ρ (V 0 s.toNNReal ω-W s.toNNReal ω) (V 1 s.toNNReal ω-W s.toNNReal ω)) ∧
      (∀ t,V 0 t ω=∫ s in (0:ℝ)..t,2/(V 0 s.toNNReal ω-W s.toNNReal ω))) :
    ∀ᵐ ω ∂P,IsGeneratingTrace (W · ω) ⊤ (fun t=>LP.traceAt t (W · ω)) ∧
      Function.Injective (fun t=>LP.traceAt t (W · ω)) ∧
      ∀ t : ℝ≥0,0<t→LP.traceAt t (W · ω)∈QuantumZipper.H := by
  classical
  let G := usualAugmentation 𝓕 P
  have hBG := Ito.isFilteredBrownianReal_usualAugmentation hB
  let N := toMeasurable P {ω | ¬ (Continuous (W · ω) ∧ ∀ i,Continuous (V i · ω))}
  have hN0 : P N=0 := by
    rw [N,measure_toMeasurable]
    exact measure_eq_zero_iff_ae_notMem.mpr (hp.mono fun ω h=>by simp [h.1,h.2.1])
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN (t : ℝ≥0) : MeasurableSet[G t] N := Ito.measurableSet_usualAugmentation_of_null hNm hN0 t
  have hGood (ω : Ω) (hω : ω∉N) : Continuous (W · ω) ∧ ∀ i,Continuous (V i · ω) := by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  let X (t : ℝ≥0) (ω : Ω) := if ω∈N then 0 else V 0 t ω-W t ω
  let D (t : ℝ≥0) (ω : Ω) := if ω∈N then d else V 1 t ω-V 0 t ω
  have hXc (ω : Ω) : Continuous (X · ω) := by
    by_cases hω : ω∈N
    · simp [X,hω,continuous_const]
    · simp only [X,hω,if_false]
      exact ((hGood ω hω).2 0).sub (hGood ω hω).1
  have hDc (ω : Ω) : Continuous (D · ω) := by
    by_cases hω : ω∈N
    · simp [D,hω,continuous_const]
    · simp only [D,hω,if_false]
      exact ((hGood ω hω).2 1).sub ((hGood ω hω).2 0)
  have hWG (t : ℝ≥0) : Measurable[G t] (W t) := (hWm t).mono (Ito.le_usualAugmentation 𝓕 P t) le_rfl
  have hVG (i : Fin 2) (t : ℝ≥0) : Measurable[G t] (V i t) := (hVm i t).mono (Ito.le_usualAugmentation 𝓕 P t) le_rfl
  have hXm (t : ℝ≥0) : Measurable[G t] (X t) := measurable_const.ite (hN t) ((hVG 0 t).sub (hWG t))
  have hDm (t : ℝ≥0) : Measurable[G t] (D t) := measurable_const.ite (hN t) ((hVG 1 t).sub (hVG 0 t))
  let M (n : ℕ) : ℝ := n+1
  let ε (n : ℕ) : ℝ := 1/M n
  let Y (n : ℕ) : Fin 3  →  ℝ≥0  →  Ω  →  ℝ :=
    ![D,(fun t ω=>M n-X t ω),(fun t ω=>M n-D t ω)]
  have hYc (n : ℕ) (i : Fin 3) (ω : Ω) : Continuous (Y n i · ω) := by
    fin_cases i
    · exact hDc ω
    · exact continuous_const.sub (hXc ω)
    · exact continuous_const.sub (hDc ω)
  have hYm (n : ℕ) (i : Fin 3) (t : ℝ≥0) : Measurable[G t] (Y n i t) := by
    fin_cases i
    · exact hDm t
    · exact measurable_const.sub (hXm t)
    · exact measurable_const.sub (hDm t)
  let τ (n : ℕ) (ω : Ω) := min ((n+1:ℝ≥0):ℝ≥0∞) (Assembly2.hitTime (Y n) (ε n) ω)
  have hτ (n : ℕ) (s : ℝ≥0) : MeasurableSet[G s] {ω | τ n ω≤s} := by
    have hh := Assembly2.measurableSet_hitTime_le (𝓕:=G) (hYm n) (hYc n) (δ:=ε n) s
    by_cases h : ((n+1:ℝ≥0):ℝ≥0∞)≤s
    · simpa [τ,h] using (MeasurableSet.univ : MeasurableSet[G s] (univ:Set Ω))
    · simpa [τ,h] using hh
  have hτT (n : ℕ) (ω : Ω) : τ n ω≤((n+1:ℝ≥0):ℝ≥0∞) := min_le_left _ _
  have hε (n : ℕ) : 0<ε n := by dsimp [ε,M]; positivity
  have hM (n : ℕ) : ε n≤M n := by
    dsimp [ε,M]
    apply div_le_iff₀ (by positivity) |>.2
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hcoll (n : ℕ) : ∀ᵐ ω ∂P,∀ t : ℝ≥0,(t:ℝ≥0∞)<τ n ω  →
      V 0 t ω-W t ω∈Icc (0:ℝ) (M n) ∧ V 1 t ω-V 0 t ω∈Icc (ε n) (M n) := by
    filter_upwards [hp,measure_eq_zero_iff_ae_notMem.mp hN0] with ω h hω t ht
    have hh := lt_of_lt_of_le ht (min_le_right _ _)
    have hY := Assembly2.lt_of_lt_hitTime hh
    have h1 : ε n<D t ω := hY 0
    have h2 : ε n<M n-X t ω := hY 1
    have h3 : ε n<M n-D t ω := hY 2
    have hx : 0≤V 0 t ω-W t ω := by
      rcases eq_zero_or_pos t with he|hp
      · rw [he,h.2.2.1,h.2.2.2.1,sub_self]
      · exact sub_nonneg.mpr (h.2.2.2.2.2.2.1 t hp).1.le
    simp only [D,X,hω,if_false] at h1 h2 h3
    exact ⟨⟨hx,by linarith [hε n]⟩,⟨h1.le,by linarith [hε n]⟩⟩
  have htr (n : ℕ) := intermediate_simple_trace_before_collar hk hk4 hρ hd (hε n) (hM n) hBG hWG hVG hp
    (hτ n) (hτT n) (hcoll n)
  filter_upwards [hp,measure_eq_zero_iff_ae_notMem.mp hN0,ae_all_iff.2 htr] with ω h hω htr
  have hLocal (t : ℝ≥0) : ∃ T : ℝ≥0∞,(t:ℝ≥0∞)<T ∧ ∃ η : ℝ≥0→ℂ,
      IsGeneratingTrace (W · ω) T η ∧ Function.Injective η ∧ ∀ s : ℝ≥0,0<s→η s∈QuantumZipper.H := by
    obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (f:=fun t=>D t ω)
      (show (Icc (0:ℝ≥0) t).Nonempty from ⟨0,le_rfl,zero_le⟩) (hDc ω).continuousOn
    obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn (f:=fun t=>D t ω)
      (show (Icc (0:ℝ≥0) t).Nonempty from ⟨0,le_rfl,zero_le⟩) (hDc ω).continuousOn
    obtain ⟨c,hc,hmax'⟩ := isCompact_Icc.exists_isMaxOn (f:=fun t=>X t ω)
      (show (Icc (0:ℝ≥0) t).Nonempty from ⟨0,le_rfl,zero_le⟩) (hXc ω).continuousOn
    have ha0 : 0<D a ω := by
      simp only [D,hω,if_false]
      rcases eq_zero_or_pos a with he|hp
      · rw [he,h.2.2.2.1,h.2.2.2.2.1,sub_zero]; exact hd
      · exact sub_pos.mpr (h.2.2.2.2.2.2.1 a hp).2
    obtain ⟨n,hn⟩ := exists_nat_gt (max (t:ℝ) (max (1/(D a ω)) (max (D b ω+1) (X c ω+1))))
    have hn1 : (t:ℝ)<n := (le_max_left _ _).trans_lt hn
    have hn2 : 1/D a ω<(n:ℝ) := (le_max_left _ _).trans ((le_max_right _ _)).trans_lt hn
    have hn3 : D b ω+1<(n:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)) |>.trans_lt hn
    have hn4 : X c ω+1<(n:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)) |>.trans_lt hn
    have hnε : ε n<D a ω := by
      dsimp [ε,M]
      apply (div_lt_iff₀ (by positivity)).2
      have H := (div_lt_iff₀ ha0).1 hn2
      nlinarith
    have hε1 : ε n≤1 := by
      dsimp [ε,M]
      apply (div_le_iff₀ (by positivity)).2
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hhit : (t:ℝ≥0∞)<Assembly2.hitTime (Y n) (ε n) ω := by
      apply lt_of_not_ge
      intro hh
      obtain ⟨s,hs,i,hi⟩ := (Assembly2.hitTime_le_iff (hYc n · ω)).1 hh
      have hsI : s∈Icc (0:ℝ≥0) t := ⟨zero_le,hs⟩
      fin_cases i
      · exact (not_le_of_gt (hnε.trans_le (hmin hsI))) hi
      · change M n-X s ω≤ε n at hi
        have H := hmax' hsI
        dsimp [M] at hi
        linarith
      · change M n-D s ω≤ε n at hi
        have H := hmax hsI
        dsimp [M] at hi
        linarith
    have hT : (t:ℝ≥0∞)<((n+1:ℝ≥0):ℝ≥0∞) := by exact_mod_cast hn1.trans (lt_add_one (n:ℝ))
    exact ⟨τ n ω,lt_min hT hhit,htr n⟩
  refine ⟨trace_of_unbounded_local_horizons h.1 h.2.2.1
      (fun t=>by obtain ⟨T,hT,η,hη,-⟩:=hLocal t;exact ⟨T,hT,η,hη⟩),?_,?_⟩
  · intro s t he
    obtain ⟨T,hT,η,hη,hinj,_⟩ := hLocal (max s t)
    have hs : (s:ℝ≥0∞)<T := (ENNReal.coe_le_coe.2 (le_max_left _ _)).trans_lt hT
    have ht : (t:ℝ≥0∞)<T := (ENNReal.coe_le_coe.2 (le_max_right _ _)).trans_lt hT
    exact hinj ((LP.traceAt_eq_of_isGeneratingTrace hη h.1.continuousOn h.2.2.1 hs).symm.trans
      (he.trans (LP.traceAt_eq_of_isGeneratingTrace hη h.1.continuousOn h.2.2.1 ht)))
  · intro t ht
    obtain ⟨T,hT,η,hη,_,hH⟩ := hLocal t
    rw [LP.traceAt_eq_of_isGeneratingTrace hη h.1.continuousOn h.2.2.1 hT]
    exact hH t ht

end IGBlueprint.Lib.N3_2
