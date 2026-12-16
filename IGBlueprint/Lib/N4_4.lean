import IGBlueprint.Lib.N2_5NoDefect
import IGBlueprint.Lib.N2_8Four
import InteractingSLE.Spec.Supplement.G12Low

/-!
# Node 4.4: first swallowing without a legality condition on the nearer cumulatives

Node 4.4 is node 2.5 without the hypothesis that every nearer cumulative exceeds `-2`.

* No nearer mark on the side of `x`: the uncovered case of node 2.5
  (`IGBlueprint.Lib.N2_5.ae_ne_of_runs_uncovered_good`) never used that hypothesis.
* A nearer mark, weight strictly before `x` above `-2`: Lemma G12 of Leo's library
  (`InteractingSLE.Supp7.G12.ae_trace_ne_of_rightCovered2`, any `κ > 0`).
* A nearer mark, weight strictly before `x` at most `-2`: Leo's
  `InteractingSLE.Supp7.G12Low.ae_trace_ne_right_low_mark` (the contact-free approach,
  Aux. lemma 132). It is stated for `κ < 4`, and `κ < 4` enters its proof only through the
  injectivity input `Theorem15.aux25Statement`; `low_mark_le` repeats the proof with `κ ≤ 4`,
  taking injectivity from `IGBlueprint.Lib.N2_8Four.aux25_le`.

In every case the trace does not visit `x` up to the lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_4

open InteractingSLE InteractingSLE.Supp7 InteractingSLE.Supp7.G12Low
open InteractingSLE.Supp7.G12 (rhoY)

section Evolution

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {κ : ℝ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞}

/-- `InteractingSLE.Supp7.G12Low.ae_trace_ne_right_low_mark` with `κ ≤ 4`. -/
theorem low_mark_le [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hord : IsOrderedForceWord xL xR) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) {k j₀ : Fin nR}
    (hkjx : xR k < xR j₀) (hnext : ∀ j, xR j < xR j₀ → xR j ≤ xR k)
    (hS' : ∑ i ∈ univ.filter (fun i => xR i < xR j₀), ρR i ≤ -2)
    (hS : κ / 2 - 4 < ∑ i ∈ univ.filter (fun i => xR i ≤ xR j₀), ρR i) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t ≠ xR j₀ := by
  set S := ∑ i ∈ univ.filter (fun i => xR i < xR j₀), ρR i with hSdef
  have hy : 0 < xR j₀ := lt_of_le_of_lt (hord.2.2.2 k) hkjx
  have hkj : k ≤ j₀ := not_lt.1 fun hjk => absurd hkjx (not_lt.2 (hord.2.2.1 hjk.le))
  have hbp : 0 < lowBp κ S (rhoY xR ρR j₀) := by
    have := sum_le_eq_sum_lt_add_rhoY (xR := xR) (ρR := ρR) j₀
    simp only [lowBp]
    linarith
  rcases (hord.2.2.2 k).lt_or_eq with hxk | hxk0
  swap
  · have hseed : ForceWord.ThresholdCondition ρL ρR 0 xL xR := by
      right
      have e : univ.filter (fun i => xR i = 0) = univ.filter (fun i => xR i < xR j₀) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi; rw [hi]; exact hy
        · intro hi; exact le_antisymm (hxk0 ▸ hnext i hi) (hord.2.2.2 i)
      rw [e]
      exact hS'
    filter_upwards [hE.2.2.2.2, hη] with ω hp hηω t ht
    have hζ : ζ ω = 0 := by
      by_contra hne
      have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := by
        rw [ENNReal.coe_zero]; exact pos_iff_ne_zero.2 hne
      have := hp.isForcePath.not_threshold h0
      have hw : W 0 ω = 0 := hp.isForcePath.w_zero
      have hL : (fun i => VL i 0 ω) = xL := funext hp.isForcePath.vL_zero
      have hR : (fun i => VR i 0 ω) = xR := funext hp.isForcePath.vR_zero
      simp only [hw, hL, hR] at this
      exact this hseed
    rw [hζ, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at ht
    rw [ht, hηω.1]
    exact_mod_cast hy.ne
  have hinj := N2_8Four.aux25_le hκ hκ4 hE
  have hlim := hE.ae_tendsto_threshold hκ
  have hbud := ae_lowBudget_bounded (S := S) hκ hord hE hkj hkjx hxk hS' hbp
  filter_upwards [hinj, hlim, hE.2.2.2.2, hη, hbud] with ω h1 h2 h3 h4 h5
  intro t₁ ht₁ he₁
  have hF := h3.isForcePath
  set Sv : Set ℝ≥0 := {t | (t : ℝ≥0∞) ≤ ζ ω} ∩ η ω ⁻¹' {(xR j₀ : ℂ)} with hSv
  have hζc : IsClosed {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} :=
    isClosed_le ENNReal.continuous_coe continuous_const
  have hSc : IsClosed Sv := h4.2.1.preimage_isClosed_of_isClosed hζc isClosed_singleton
  have hSne : Sv.Nonempty := ⟨t₁, ht₁, he₁⟩
  set t₀ := sInf Sv with ht₀def
  have ht₀S : t₀ ∈ Sv := hSc.csInf_mem hSne (OrderBot.bddBelow Sv)
  have ht₀ζ : (t₀ : ℝ≥0∞) ≤ ζ ω := ht₀S.1
  have hvis₀ : η ω t₀ = xR j₀ := ht₀S.2
  have hfirst : ∀ s < t₀, η ω s ≠ xR j₀ := fun s hs he =>
    absurd (csInf_le (OrderBot.bddBelow Sv) ⟨(ENNReal.coe_le_coe.2 hs.le).trans ht₀ζ, he⟩)
      (not_le.2 hs)
  have hltζ : ∀ s : ℝ≥0, s < t₀ → (s : ℝ≥0∞) < ζ ω := fun s hs =>
    (ENNReal.coe_lt_coe.2 hs).trans_le ht₀ζ
  obtain ⟨hupos, hopos⟩ := gap_pos_of_first_visit hF hord h4 hkjx hnext hS' ht₀ζ hvis₀ hfirst
  obtain ⟨q, hq0, hqt₀, C, hpic⟩ := lowPic_of_first_visit hκ hF hord h4 (h1 _ h4)
    (fun T hT hζ => let ⟨w₀, vL₀, vR₀, hl, _⟩ := h2 T hT hζ; ⟨w₀, vL₀, vR₀, hl⟩) hkjx hnext rfl
    hS' ht₀ζ hvis₀ hfirst
  obtain ⟨K, hK⟩ := h5 q C t₀ hpic
  set q' : ℝ≥0 := (q : ℝ).toNNReal with hq'def
  have hq'N : (q' : ℝ) = q := Real.coe_toNNReal _ hq0.le
  have hq't₀ : q' < t₀ := by rw [← NNReal.coe_lt_coe, hq'N]; exact hqt₀
  have hK0 : 0 ≤ K := by
    have := hK q' le_rfl hq't₀
    rwa [intervalIntegral.integral_same] at this
  have hlifeq : G11.IsMarkLife (W · ω) (VR j₀ · ω) (ζ ω) q' :=
    ⟨hltζ q' hq't₀, fun u hu => hupos u (lt_of_le_of_lt hu hq't₀)⟩
  have hiq := intervalIntegrable_pairBudget hF (k := k) (j₀ := j₀) (hltζ q' hq't₀)
    (fun r hr => hopos r (lt_of_le_of_lt hr hq't₀)) (fun r hr => hupos r (lt_of_le_of_lt hr hq't₀))
  set Bq := ∫ x in (0 : ℝ)..q', G12.pairBudget (W · ω) (VR k · ω) (VR j₀ · ω) x
  refine absurd hvis₀ (G12.trace_ne_of_budget_lt hF hkj (hord.2.2.2 k) hkjx h4 ht₀ζ (C := Bq + K)
    fun s hs hst₀ => ?_)
  rcases le_total s q' with hsq | hqs
  · have := intervalIntegral.integral_mono_interval (μ := volume) le_rfl s.coe_nonneg
      (by exact_mod_cast hsq) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx =>
        G12.pairBudget_nonneg hF hkj hlifeq ⟨hx.1.le, hx.2⟩)) hiq
    linarith
  · have his := intervalIntegrable_pairBudget hF (k := k) (j₀ := j₀) (hltζ s hst₀)
      (fun r hr => hopos r (lt_of_le_of_lt hr hst₀)) (fun r hr => hupos r (lt_of_le_of_lt hr hst₀))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hiq (hiq.symm.trans his)
    have hKs := hK s hqs hst₀
    have e : ∫ x in (q' : ℝ)..s, lowBudget W VR k j₀ ω x =
        ∫ x in (q' : ℝ)..s, G12.pairBudget (W · ω) (VR k · ω) (VR j₀ · ω) x := rfl
    rw [e] at hKs
    linarith

/-- **Lemma G12 at a right mark with a nearer right mark** (`0 < κ ≤ 4`), whatever the weight
strictly before it. -/
theorem ae_right_mark [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hord : IsOrderedForceWord xL xR) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) {j₀ : Fin nR}
    (hex : ∃ j, xR j < xR j₀) (hS : κ / 2 - 4 < ∑ i ∈ univ.filter (fun i => xR i ≤ xR j₀), ρR i) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t ≠ xR j₀ := by
  obtain ⟨j₁, hj₁⟩ := hex
  have hy : 0 < xR j₀ := lt_of_le_of_lt (hord.2.2.2 j₁) hj₁
  by_cases hS' : -2 < ∑ i ∈ univ.filter (fun i => xR i < xR j₀), ρR i
  · exact G12.ae_trace_ne_of_rightCovered2 hκ hord hE hη hy hS ⟨⟨j₁, hj₁⟩, hS'⟩
  · have hne : (univ.filter (fun j => xR j < xR j₀)).Nonempty :=
      ⟨j₁, Finset.mem_filter.2 ⟨mem_univ _, hj₁⟩⟩
    set k := (univ.filter (fun j => xR j < xR j₀)).max' hne with hkdef
    have hk : xR k < xR j₀ := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    have hnext : ∀ j, xR j < xR j₀ → xR j ≤ xR k := fun j hj =>
      hord.2.2.1 (Finset.le_max' _ j (Finset.mem_filter.2 ⟨mem_univ _, hj⟩))
    exact low_mark_le hκ hκ4 hord hE hη hk hnext (le_of_not_gt hS') hS

/-- **Lemma G12 at a left mark with a nearer left mark** (`0 < κ ≤ 4`), by reflection. -/
theorem ae_left_mark [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hord : IsOrderedForceWord xL xR) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) {j₀ : Fin nL}
    (hex : ∃ j, xL j₀ < xL j) (hS : κ / 2 - 4 < ∑ i ∈ univ.filter (fun i => xL j₀ ≤ xL i), ρL i) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t ≠ xL j₀ := by
  have hE' := hE.reflect
  have hη' : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => (-W) t ω) (ζ ω)
      (fun t => LP.reflectC (η ω t)) := by
    filter_upwards [hη] with ω h
    exact LP.isGeneratingTrace_reflect h
  obtain ⟨j₁, hj₁⟩ := hex
  have hf2 : univ.filter (fun k => (-xL) k ≤ (-xL) j₀) = univ.filter (fun k => xL j₀ ≤ xL k) :=
    Finset.filter_congr fun k _ => by simp
  have h := ae_right_mark (xR := -xL) (j₀ := j₀) hκ hκ4 (G12.isOrderedForceWord_reflect hord) hE'
    hη' ⟨j₁, by simpa using hj₁⟩ (by rw [hf2]; exact hS)
  filter_upwards [h] with ω hω t ht heq
  apply hω t ht
  rw [heq]
  simp [LP.reflectC]

end Evolution

/-! ### Runs -/

/-- Node 4.4 on a run, when a mark of the same side lies strictly nearer than `x`. -/
theorem ae_ne_of_runs_covered {k : ℝ} {w : Word} {s : Side} {x : ℝ} (hk : ordinary k)
    (hw : w.ordered) (hx : x ∈ w.sites s) (hsep : x ∈ s.ray)
    (hcov : ∃ y ∈ w.sites s, |y| < |x|) (hn : crit k < w.cum s |x|) {e : Experiment}
    {X : e.space → Stage} (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x : ℂ) := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
  haveI := hP
  have hc : crit k = k / 2 - 4 := rfl
  have hη : ∀ᵐ ω ∂e.law, IsGeneratingTrace (fun t => (X ω).W t) (X ω).life (X ω).η := by
    filter_upwards [hae] with ω hω using hω.2.1
  cases s with
  | right =>
    have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hsep
    have hxa : |x| = x := abs_of_pos hx0
    have hpos : ∀ i, 0 ≤ w.xR i := hw.2.2.2
    have hcum : ∀ r, w.cum .right r =
        ∑ i : Fin w.right.length, if |w.xR i| ≤ r then w.ρR i else 0 := fun r => rfl
    have hS : k / 2 - 4 < ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ x), w.ρR i := by
      rw [Finset.sum_filter, ← hc]
      convert hn using 1
      rw [hcum, hxa]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [abs_of_nonneg (hpos i)]
    have hex : ∃ j, w.xR j < x := by
      obtain ⟨y, ⟨b, hyb⟩, hy⟩ := hcov
      have hyb' : (y, b) ∈ w.right := hyb
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 hyb'
      have hxj : w.xR j = y := by
        show (w.right.get j).1 = y
        rw [hj]
      refine ⟨j, ?_⟩
      have := hpos j
      rw [hxj] at this ⊢
      rw [abs_of_nonneg this, hxa] at hy
      exact hy
    obtain ⟨b, hb⟩ := hx
    have hb' : (x, b) ∈ w.right := hb
    obtain ⟨j₀, hj⟩ := List.mem_iff_get.1 hb'
    have hj₀ : w.xR j₀ = x := by
      show (w.right.get j₀).1 = x
      rw [hj]
    subst hj₀
    exact ae_right_mark (η := fun ω => (X ω).η) hk.1 hk.2 hw hE hη hex hS
  | left =>
    have hx0 : x < 0 := by simpa [Side.ray, Side.sign] using hsep
    have hxa : |x| = -x := abs_of_neg hx0
    have hneg : ∀ i, w.xL i ≤ 0 := hw.2.1
    have hcum : ∀ r, w.cum .left r =
        ∑ i : Fin w.left.length, if |w.xL i| ≤ r then w.ρL i else 0 := fun r => rfl
    have hS : k / 2 - 4 < ∑ i ∈ Finset.univ.filter (fun i => x ≤ w.xL i), w.ρL i := by
      rw [Finset.sum_filter, ← hc]
      convert hn using 1
      rw [hcum, hxa]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [abs_of_nonpos (hneg i)]
      constructor <;> intro h <;> linarith
    have hex : ∃ j, x < w.xL j := by
      obtain ⟨y, ⟨b, hyb⟩, hy⟩ := hcov
      have hyb' : (y, b) ∈ w.left := hyb
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 hyb'
      have hxj : w.xL j = y := by
        show (w.left.get j).1 = y
        rw [hj]
      refine ⟨j, ?_⟩
      have := hneg j
      rw [hxj] at this ⊢
      rw [abs_of_nonpos this, hxa] at hy
      linarith
    obtain ⟨b, hb⟩ := hx
    have hb' : (x, b) ∈ w.left := hb
    obtain ⟨j₀, hj⟩ := List.mem_iff_get.1 hb'
    have hj₀ : w.xL j₀ = x := by
      show (w.left.get j₀).1 = x
      rw [hj]
    subst hj₀
    exact ae_left_mark (η := fun ω => (X ω).η) hk.1 hk.2 hw hE hη hex hS

/-- **Node 4.4** (the statement of `n4_4` in S04Path.lean). -/
theorem n4_4 (k : ℝ) (w : Word) (s : Side) (x : ℝ) (hk : ordinary k)
    (hw : w.ready) (hx : x ∈ w.sites s) (hs : x ∈ s.ray) (hc : crit k < w.cum s |x|) :
    ∀ᵐ a ∂stageLaw k w, ∀ t, a.toDrive.swallows x t → a.η t ≠ (x : ℂ) := by
  have hμ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hk.1 hw.1)
  have hruns : ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
      ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x : ℂ) := by
    intro e X hR
    by_cases hcov : ∃ y ∈ w.sites s, |y| < |x|
    · exact ae_ne_of_runs_covered hk hw.1 hx hs hcov hc hR
    · exact N2_5.ae_ne_of_runs_uncovered_good N2_5.seedNoDefect hk.1 hw.1 hs hcov hc hR
  filter_upwards [N2_5.ae_of_runs hμ x hruns] with a ha t ht
  exact ha t ht.2.1


end IGBlueprint.Lib.N4_4
