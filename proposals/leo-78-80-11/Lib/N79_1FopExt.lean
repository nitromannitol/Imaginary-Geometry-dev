import IGBlueprint.Lib.N21_1PairGlobalRadial

/-!
# Node 79.1, `PathMoveStep`: a solution which extends a given segment

`exists_growing_from`: compatible maximal segments on the horizons `n + 1` which extend a given bounded segment.
`exists_radialSDE_from`: a solution on the whole lifetime which agrees with a given bounded segment up to its clock.
(The proofs are those of `exists_growing_radial_segments` and `exists_radialSDE_live`, with another start.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fop

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.StrongW QuantumZipper.StrongMarkov

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
  {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ} {z : Ω → RawState a} {H K : ℝ≥0}

/-- A segment stopped at an earlier horizon. -/
def cutSeg (X : BoundedRadialSegment P F q μ a B z H) (hK : 0 < K) : BoundedRadialSegment P F q μ a B z K :=
  ⟨X.X, fun ω => min (X.τ ω) K, X.measurable_X, X.adapted_X, X.frozen_X, X.stop.min_const K, fun ω => min_le_right _ _, by
    filter_upwards [X.through] with ω h
    exact ⟨lt_min h.1 hK, fun t ht => ⟨(h.2 t (ht.trans (min_le_left _ _))).1,
      fun hlt => (h.2 t (ht.trans (min_le_left _ _))).2.1 (hlt.trans_le (min_le_left _ _)), (h.2 t (ht.trans (min_le_left _ _))).2.2⟩⟩⟩

theorem exists_growing_from [F.IsRightContinuous] (hq : 0 < q) (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S)
    (X₀ : BoundedRadialSegment P F q μ a B (fun _ => wordRawStart a) H) :
    ∃ f : ∀ n : ℕ, BoundedRadialSegment P F q μ a B (fun _ => wordRawStart a) ((n : ℝ≥0) + 1),
      (∀ n, ∀ᵐ ω ∂P, (f n).τ ω = (n : ℝ≥0) + 1 ∨ (((f n).X ω).atCut a ((f n).τ ω)).killed) ∧
      (∀ n, ∀ᵐ ω ∂P, (f n).τ ω ≤ (f (n + 1)).τ ω ∧ ∀ t ≤ (f n).τ ω,
        ((f n).X ω).W t = ((f (n + 1)).X ω).W t ∧ ∀ i, ((f n).X ω).V i t = ((f (n + 1)).X ω).V i t) ∧
      ∃ M, ∀ᵐ ω ∂P, X₀.τ ω ≤ (f M).τ ω ∧ ∀ t ≤ X₀.τ ω,
        (X₀.X ω).W t = ((f M).X ω).W t ∧ ∀ i, (X₀.X ω).V i t = ((f M).X ω).V i t := by
  obtain ⟨M, hM⟩ := exists_nat_ge H
  let Seg (n : ℕ) := BoundedRadialSegment P F q μ a B (fun _ => wordRawStart a) (((M + n : ℕ) : ℝ≥0) + 1)
  have hM0 : H ≤ ((M + 0 : ℕ) : ℝ≥0) + 1 := by simpa using hM.trans le_self_add
  obtain ⟨Y₀, hY, hY₀⟩ := BoundedRadialSegment.exists_maximal_segment hq hB hBc hB₀ hnull (X₀.widen hM0)
  have hwiden (n : ℕ) : ((M + n : ℕ) : ℝ≥0) + 1 ≤ ((M + (n + 1) : ℕ) : ℝ≥0) + 1 := by
    norm_cast
    omega
  have he (n : ℕ) (Y : Seg n) : ∃ Z : Seg (n + 1), Y.widen (hwiden n) ≤ Z ∧
      ∀ᵐ ω ∂P, Z.τ ω = ((M + (n + 1) : ℕ) : ℝ≥0) + 1 ∨ ((Z.X ω).atCut a (Z.τ ω)).killed :=
    BoundedRadialSegment.exists_maximal_segment hq hB hBc hB₀ hnull (Y.widen (hwiden n))
  choose next hnext hreach using he
  let g : ∀ n : ℕ, Seg n := Nat.rec Y₀ (fun n Y => next n Y)
  have hgr (n : ℕ) : ∀ᵐ ω ∂P, (g n).τ ω = ((M + n : ℕ) : ℝ≥0) + 1 ∨ (((g n).X ω).atCut a ((g n).τ ω)).killed := by
    cases n with
    | zero => exact hY₀
    | succ n => exact hreach n (g n)
  have hgs (n : ℕ) : ∀ᵐ ω ∂P, (g n).τ ω ≤ (g (n + 1)).τ ω ∧ ∀ t ≤ (g n).τ ω,
      ((g n).X ω).W t = ((g (n + 1)).X ω).W t ∧ ∀ i, ((g n).X ω).V i t = ((g (n + 1)).X ω).V i t := hnext n (g n)
  have hg0 (n : ℕ) : ∀ᵐ ω ∂P, X₀.τ ω ≤ (g n).τ ω ∧ ∀ t ≤ X₀.τ ω,
      (X₀.X ω).W t = ((g n).X ω).W t ∧ ∀ i, (X₀.X ω).V i t = ((g n).X ω).V i t := by
    induction n with
    | zero => exact hY
    | succ n ih =>
      filter_upwards [ih, hgs n] with ω h1 h2
      refine ⟨h1.1.trans h2.1, fun t ht => ?_⟩
      have h3 := h1.2 t ht
      have h4 := h2.2 t (ht.trans h1.1)
      exact ⟨h3.1.trans h4.1, fun i => (h3.2 i).trans (h4.2 i)⟩
  refine ⟨fun n => cutSeg (g n) (by positivity), fun n => ?_, fun n => ?_, M, ?_⟩
  · filter_upwards [hgr n] with ω h
    change min ((g n).τ ω) ((n : ℝ≥0) + 1) = (n : ℝ≥0) + 1 ∨ (((g n).X ω).atCut a (min ((g n).τ ω) ((n : ℝ≥0) + 1))).killed
    rcases le_total ((n : ℝ≥0) + 1) ((g n).τ ω) with h1 | h1
    · exact Or.inl (min_eq_right h1)
    · rw [min_eq_left h1]
      rcases h with h | h
      · refine Or.inl (le_antisymm h1 ?_)
        rw [h]
        push_cast
        exact add_le_add_left (le_add_of_nonneg_left (zero_le (a := (M : ℝ≥0)))) 1
      · exact Or.inr h
  · filter_upwards [hgs n] with ω h
    refine ⟨min_le_min h.1 (by push_cast; exact le_self_add), fun t ht => h.2 t (ht.trans (min_le_left _ _))⟩
  · filter_upwards [hg0 M] with ω h
    exact ⟨le_min h.1 ((X₀.cap ω).trans (hM.trans le_self_add)), h.2⟩

/-- **A solution which extends a given segment.** -/
theorem exists_radialSDE_from [F.IsRightContinuous] (hq : 0 < q) (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S)
    (X₀ : BoundedRadialSegment P F q μ a B (fun _ => wordRawStart a) H) :
    ∃ X : Ω → Radial, RadialSDE q μ a P F X B ∧ (∀ ω, (X ω).frozen a) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ X₀.τ ω, (X₀.X ω).W t = (X ω).W t ∧ ∀ i, (X₀.X ω).V i t = (X ω).V i t := by
  obtain ⟨f, hreach, hstep, M, hM⟩ := exists_growing_from hq hB hBc hB₀ hnull X₀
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
  refine ⟨X,⟨inferInstance,measurable_radial_of_frozen_coordinates
    (fun t => (hWm t).mono (F.le t) le_rfl) (fun i t => (hVm i t).mono (F.le t) le_rfl)
    hLm (fun ω => ⟨(hXf ω).1,(hXf ω).2.1⟩),hB,adapted_radial_of_coordinates hWm hVm hLa,
    hNae.mono fun ω hw => (hX ω hw).1⟩, hXf, ?_⟩
  filter_upwards [hNae, hM, ae_all_iff.2 hstep] with ω hω h0 hs t ht
  have hc (n : ℕ) (hn : M ≤ n) : (f M).τ ω ≤ (f n).τ ω ∧ ((f M).X ω).W t = ((f n).X ω).W t ∧ ∀ i, ((f M).X ω).V i t = ((f n).X ω).V i t := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨le_rfl, rfl, fun _ => rfl⟩
    | succ n hn ih =>
      have h1 := (hs n).2 t (ht.trans (h0.1.trans ih.1))
      exact ⟨ih.1.trans (hs n).1, ih.2.1.trans h1.1, fun i => (ih.2.2 i).trans (h1.2 i)⟩
  have h1 := h0.2 t ht
  have hle (n : ℕ) (hn : M ≤ n) : min t ((f n).τ ω) = t := min_eq_left (ht.trans (h0.1.trans (hc n hn).1))
  refine ⟨h1.1.trans ?_, fun i => (h1.2 i).trans ?_⟩
  · refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ((hX ω hω).2.2.1 t)
    filter_upwards [eventually_ge_atTop M] with n hn
    rw [hle n hn]
    exact (hc n hn).2.1
  · refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ((hX ω hω).2.2.2 i t)
    filter_upwards [eventually_ge_atTop M] with n hn
    rw [hle n hn]
    exact (hc n hn).2.2 i

/-- A solution with regular paths on the whole space. -/
theorem exists_radialSDE_frozen [F.IsRightContinuous] (hq : 0 < q) (ha : a.ordered) (haK : ¬a.killed) (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S) :
    ∃ X : Ω → Radial, RadialSDE q μ a P F X B ∧ ∀ ω, (X ω).frozen a := by
  obtain ⟨f, -, -⟩ := exists_growing_radial_segments (μ := μ) hq ha haK hB hBc hB₀ hnull
  obtain ⟨X, h1, h2, -⟩ := exists_radialSDE_from hq hB hBc hB₀ hnull (f 0)
  exact ⟨X, h1, h2⟩

#print axioms exists_radialSDE_from

end IGBlueprint.Lib.N79_1Fop
