import IGBlueprint.Lib.N5_2T
import InteractingSLE.Spec.Sec2.CriticalLifetime
import InteractingSLE.Spec.Supplement.GW0

/-!
# Node 5.2, step (F1): legal flow lines have infinite lifetime

IG.tex 1988-1989 ("take a legal completion"). A finite lifetime `ζ` of an integrated evolution ends
at the continuation threshold: if `ζ = 0` the seed satisfies the threshold condition, and if
`0 < ζ < ∞` the state has a limit at `ζ⁻` satisfying it (Leo's `ae_tendsto_threshold`, IG I,
Aux. lemma 3). For a flow-line word the positions are strictly ordered (Leo's `GW0.flowLineXL_lt`,
`GW0.flowLineXR_lt`). The force points that coincide with the driver at the limit form an initial
segment, so the weight there is a cumulative sum of the word, which is `> −2` when the word is legal
(`no_threshold_flow`). Hence a legal flow line has `ζ = ⊤` almost surely (`ae_life_top`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint

/-- **A sum over an initial segment is a cumulative sum.** -/
theorem sum_gt_of_downset {n : ℕ} (x ρ v : Fin n → ℝ) (w₀ : ℝ)
    (hx : ∀ i j, |x i| ≤ |x j| ↔ i ≤ j) (hS : ∀ i j, i ≤ j → v j = w₀ → v i = w₀)
    (hleg : ∀ r, 0 ≤ r → -2 < ∑ i, if |x i| ≤ r then ρ i else 0) :
    -2 < ∑ i ∈ Finset.univ.filter (fun i => v i = w₀), ρ i := by
  by_cases hne : (Finset.univ.filter (fun i => v i = w₀)).Nonempty
  · set j := (Finset.univ.filter (fun i => v i = w₀)).max' hne with hjdef
    have hj : v j = w₀ := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    have e : Finset.univ.filter (fun i => v i = w₀) =
        Finset.univ.filter (fun i => |x i| ≤ |x j|) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hx]
      constructor
      · intro hi
        exact Finset.le_max' _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      · intro hi
        exact hS i j hi hj
    rw [e, Finset.sum_filter]
    exact hleg _ (abs_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    norm_num

/-- The left cumulative sums of `b.word k x θ` in Leo's indexing. -/
theorem cum_left_word (b : Steps) (k x θ r : ℝ) :
    (b.word k x θ).cum .left r = ∑ j, if |InteractingSLE.flowLineXL b.value b.changes x j| ≤ r
      then InteractingSLE.flowLineRhoL k b.value b.changes x θ j else 0 := by
  show (∑ i : Fin (b.word k x θ).left.length, if |((b.word k x θ).left.get i).1| ≤ r then
    ((b.word k x θ).left.get i).2 else 0) = _
  rw [← Equiv.sum_comp (finCongr (word_left_length b k x θ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (b.word k x θ).left.get i =
      (InteractingSLE.flowLineXL b.value b.changes x (Fin.cast (word_left_length b k x θ) i),
        InteractingSLE.flowLineRhoL k b.value b.changes x θ
          (Fin.cast (word_left_length b k x θ) i)) :=
    get_ofFn' (fun j => (InteractingSLE.flowLineXL b.value b.changes x j,
      InteractingSLE.flowLineRhoL k b.value b.changes x θ j)) i
  rw [e]
  rfl

/-- The right cumulative sums of `b.word k x θ` in Leo's indexing. -/
theorem cum_right_word (b : Steps) (k x θ r : ℝ) :
    (b.word k x θ).cum .right r = ∑ j, if |InteractingSLE.flowLineXR b.value b.changes x j| ≤ r
      then InteractingSLE.flowLineRhoR k b.value b.changes x θ j else 0 := by
  show (∑ i : Fin (b.word k x θ).right.length, if |((b.word k x θ).right.get i).1| ≤ r then
    ((b.word k x θ).right.get i).2 else 0) = _
  rw [← Equiv.sum_comp (finCongr (word_right_length b k x θ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (b.word k x θ).right.get i =
      (InteractingSLE.flowLineXR b.value b.changes x (Fin.cast (word_right_length b k x θ) i),
        InteractingSLE.flowLineRhoR k b.value b.changes x θ
          (Fin.cast (word_right_length b k x θ) i)) :=
    get_ofFn' (fun j => (InteractingSLE.flowLineXR b.value b.changes x j,
      InteractingSLE.flowLineRhoR k b.value b.changes x θ j)) i
  rw [e]
  rfl

theorem flowLineXL_nonpos {b : Steps} {k x θ : ℝ} (hw : (b.word k x θ).ordered)
    (j : Fin (InteractingSLE.flowLineNL b.value b.changes x)) :
    InteractingSLE.flowLineXL b.value b.changes x j ≤ 0 := by
  have e : (b.word k x θ).xL (Fin.cast (word_left_length b k x θ).symm j) =
      InteractingSLE.flowLineXL b.value b.changes x j :=
    (congrFun (word_xL b k x θ) _).trans rfl
  rw [← e]
  exact hw.2.1 _

theorem flowLineXR_nonneg {b : Steps} {k x θ : ℝ} (hw : (b.word k x θ).ordered)
    (j : Fin (InteractingSLE.flowLineNR b.value b.changes x)) :
    0 ≤ InteractingSLE.flowLineXR b.value b.changes x j := by
  have e : (b.word k x θ).xR (Fin.cast (word_right_length b k x θ).symm j) =
      InteractingSLE.flowLineXR b.value b.changes x j :=
    (congrFun (word_xR b k x θ) _).trans rfl
  rw [← e]
  exact hw.2.2.2 _

/-- **No continuation threshold for a legal flow-line word**, at any state with the driver between
the left and the right force points in their order. -/
theorem no_threshold_flow {b : Steps} {k x θ : ℝ} (hleg : (b.word k x θ).legal) (w₀ : ℝ)
    (vL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ)
    (vR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ)
    (hL : ∀ i, vL i ≤ w₀) (hLa : Antitone vL) (hR : ∀ i, w₀ ≤ vR i) (hRm : Monotone vR) :
    ¬ InteractingSLE.ForceWord.ThresholdCondition
      (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
      (InteractingSLE.flowLineRhoR k b.value b.changes x θ) w₀ vL vR := by
  rintro (h | h)
  · refine absurd h (not_le.2 (sum_gt_of_downset (InteractingSLE.flowLineXL b.value b.changes x)
      _ vL w₀ (fun i j => ?_) (fun i j hij hj => ?_) (fun r hr => ?_)))
    · rw [abs_of_nonpos (flowLineXL_nonpos hleg.1 i), abs_of_nonpos (flowLineXL_nonpos hleg.1 j),
        neg_le_neg_iff]
      constructor
      · intro hle
        by_contra hc
        have := InteractingSLE.Theorem14.GW0.flowLineXL_lt b.value b.changes x (not_le.1 hc)
        linarith
      · intro hle
        rcases hle.lt_or_eq with hlt | rfl
        · exact (InteractingSLE.Theorem14.GW0.flowLineXL_lt b.value b.changes x hlt).le
        · exact le_rfl
    · exact le_antisymm (hL i) (hj ▸ hLa hij)
    · rw [← cum_left_word]
      exact hleg.2 .left r hr
  · refine absurd h (not_le.2 (sum_gt_of_downset (InteractingSLE.flowLineXR b.value b.changes x)
      _ vR w₀ (fun i j => ?_) (fun i j hij hj => ?_) (fun r hr => ?_)))
    · rw [abs_of_nonneg (flowLineXR_nonneg hleg.1 i), abs_of_nonneg (flowLineXR_nonneg hleg.1 j)]
      constructor
      · intro hle
        by_contra hc
        have := InteractingSLE.Theorem14.GW0.flowLineXR_lt b.value b.changes x (not_le.1 hc)
        linarith
      · intro hle
        rcases hle.lt_or_eq with hlt | rfl
        · exact (InteractingSLE.Theorem14.GW0.flowLineXR_lt b.value b.changes x hlt).le
        · exact le_rfl
    · exact le_antisymm (hj ▸ hRm hij) (hR i)
    · rw [← cum_right_word]
      exact hleg.2 .right r hr

/-- **(F1) A legal flow line has infinite lifetime.** -/
theorem ae_life_top {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps} {x θ : ℝ}
    (hleg : (b.word k x θ).legal) {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, ζ ω = ⊤ := by
  obtain ⟨h', F, W, VL, VR, B, -, hC, -⟩ := hF
  have hE := hC.1
  filter_upwards [hE.ae_tendsto_threshold hk, hE.2.2.2.2] with ω hT hp
  by_contra hne
  rcases eq_or_ne (ζ ω) 0 with h0 | h0
  · refine no_threshold_flow hleg 0 _ _ (fun i => flowLineXL_nonpos hleg.1 i)
      (fun i j hij => ?_) (fun i => flowLineXR_nonneg hleg.1 i) (fun i j hij => ?_)
      (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0)
    · exact (StrictAnti.antitone fun _ _ h =>
        InteractingSLE.Theorem14.GW0.flowLineXL_lt b.value b.changes x h) hij
    · exact (StrictMono.monotone fun _ _ h =>
        InteractingSLE.Theorem14.GW0.flowLineXR_lt b.value b.changes x h) hij
  · obtain ⟨T, hT'⟩ : ∃ T : ℝ≥0, (T : ℝ≥0∞) = ζ ω :=
      ⟨(ζ ω).toNNReal, ENNReal.coe_toNNReal hne⟩
    have hTpos : 0 < T := pos_iff_ne_zero.2 fun h => h0 (by rw [← hT', h, ENNReal.coe_zero])
    obtain ⟨w₀, vL₀, vR₀, hlim, hth⟩ := hT T hTpos hT'
    haveI : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hTpos⟩
    have hbefore : ∀ᶠ t in 𝓝[<] T, ((t : ℝ≥0) : ℝ≥0∞) < ζ ω := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← hT']
      exact ENNReal.coe_lt_coe.2 ht
    have hW : Tendsto (fun t => W t ω) (𝓝[<] T) (𝓝 w₀) := hlim.fst_nhds
    have hVL : ∀ i, Tendsto (fun t => VL i t ω) (𝓝[<] T) (𝓝 (vL₀ i)) := fun i =>
      tendsto_pi_nhds.1 hlim.snd_nhds.fst_nhds i
    have hVR : ∀ i, Tendsto (fun t => VR i t ω) (𝓝[<] T) (𝓝 (vR₀ i)) := fun i =>
      tendsto_pi_nhds.1 hlim.snd_nhds.snd_nhds i
    refine no_threshold_flow hleg w₀ vL₀ vR₀ (fun i => ?_) (fun i j hij => ?_) (fun i => ?_)
      (fun i j hij => ?_) hth
    · exact le_of_tendsto_of_tendsto (hVL i) hW
        (hbefore.mono fun t ht => hp.2.2.2.2.2.2.2.1 t ht i)
    · exact le_of_tendsto_of_tendsto (hVL j) (hVL i)
        (hbefore.mono fun t ht => hp.2.2.2.2.2.2.1 t ht hij)
    · exact le_of_tendsto_of_tendsto hW (hVR i)
        (hbefore.mono fun t ht => hp.2.2.2.2.2.2.2.2.1 t ht i)
    · exact le_of_tendsto_of_tendsto (hVR i) (hVR j)
        (hbefore.mono fun t ht => hp.2.2.2.2.2.2.2.2.2.1 t ht hij)

/-- **Clause-1 data for two legal roots**: the dichotomy of `ae_noMeeting_or_merge'` with infinite
lifetimes. -/
theorem ae_noMeeting_or_merge_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k u v θ : ℝ}
    (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hu : (b.word k u θ).legal) (hv : (b.word k v θ).legal)
    {A B : Ω → Curve} (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B) :
    ∃ (η₁ η₂ : Ω → ℝ≥0 → ℂ) (ζ₁ ζ₂ : Ω → ℝ≥0∞),
      InteractingSLE.IsFlowLine k b.value b.changes u θ P h η₁ ζ₁ ∧
      InteractingSLE.IsFlowLine k b.value b.changes v θ P h η₂ ζ₂ ∧
      ∀ᵐ ω ∂P, ζ₁ ω = ⊤ ∧ ζ₂ ω = ⊤ ∧
        A ω = completedTrace (η₁ ω) (ζ₁ ω) ∧ B ω = completedTrace (η₂ ω) (ζ₂ ω) ∧
        Regular (η₁ ω) (ζ₁ ω) ∧ Regular (η₂ ω) (ζ₂ ω) ∧
        (NoMeeting (A ω) (B ω) ∨ ∃ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ω ∧ (t : ℝ≥0∞) ≤ ζ₂ ω ∧
          η₁ ω s = η₂ ω t ∧
          InteractingSLE.AgreeAsCurvesAfter (η₁ ω) (ζ₁ ω) s (η₂ ω) (ζ₂ ω) t) := by
  obtain ⟨η₁, η₂, ζ₁, ζ₂, h₁, h₂, hae⟩ := ae_noMeeting_or_merge' hk hb hh hu.1 hv.1 hA hB
  refine ⟨η₁, η₂, ζ₁, ζ₂, h₁, h₂, ?_⟩
  filter_upwards [hae, ae_life_top hk.1 hu h₁, ae_life_top hk.1 hv h₂] with ω h z1 z2
  exact ⟨z1, z2, h⟩


end IGBlueprint.Lib.N5_2
