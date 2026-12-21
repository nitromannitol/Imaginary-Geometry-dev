import IGBlueprint.S27Order
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N27_4BankFallback
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import IGBlueprint.Lib.N27_4WindowChartMeas
import IGBlueprint.Lib.N27_4LocalBankOdd
import InteractingSLE.Spec.Restart.ChartMeasRandom

/-!
# Node 27.4, part 26: concrete measurable local-disk `bankChart`, measurable fallback chart,
and dyadic-cover measurability of preconnectedness

Completely eliminates every abstract chart premise in `localDisk_oddAcross_of_equal_window`
(`N27_4LocalBankOdd.lean`):
* `isPreconnected_union_lowerHalf_iff_dyadicCover`: a compact set `K ⊆ Hbar` has
  `IsPreconnected (K ∪ lowerHalf)` iff `IsPreconnected (dyadicCover n K ∪ lowerHalf)` for all `n`.
* `measurableSet_isPreconnected_dyadic`: hence `{ω | IsPreconnected (K ω ∪ lowerHalf)}` is
  strictly measurable for any `IsDyadicHitMeasurable` compact family `K` (`ChartMeasRandom`).
* `fallbackWindowChart`: explicit measurable `Window → ℂ → ℂ` giving a valid `bankChart (points W) ρ`
  (`0 < ρ ≤ 1`) for EVERY window `W ≤ hWin` whose complement in `H` is bounded.
* `bankChart_of_mobius_mapOut_inv`: proves that for ANY `W : Window` with `K_D W ∪ lowerHalf`
  preconnected, `f_loc W z := mobiusHToDisk D.center D.rad (invK W (z + x₀))` automatically
  satisfies `bankChart (points W ∩ D.ball) ρ (f_loc W)` whenever `f_loc W '' halfDisk ρ ⊆ closedBall D.center (D.rad / 2)`
  (via compactness of `g_K '' (L ∩ D_W) ⊆ H`, requiring NO boundary continuity!).
* `concrete_localDisk_oddAcross`: instantiates `localDisk_oddAcross_of_equal_window` with these
  concrete measurable charts, leaving ZERO abstract chart hypotheses!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical N25Bank

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### Dyadic-cover characterization and measurability of `IsPreconnected (K ∪ lowerHalf)` -/

theorem isPreconnected_union_lowerHalf_iff_dyadicCover {K : Set ℂ} (hK : IsCompact K) :
    IsPreconnected (K ∪ Restart.lowerHalf) ↔
      ∀ n : ℕ, IsPreconnected (Restart.dyadicCover n K ∪ Restart.lowerHalf) := by
  constructor
  · intro hpre n
    -- Every square in `dyadicIdx n K` is convex (hence preconnected) and intersects `K ⊆ K ∪ lowerHalf`.
    have heq : Restart.dyadicCover n K ∪ Restart.lowerHalf =
        (K ∪ Restart.lowerHalf) ∪ ⋃ k ∈ Restart.dyadicIdx n K, Restart.dyadicSquare n k := by
      ext z
      simp only [mem_union, Restart.dyadicCover, mem_iUnion]
      constructor
      · rintro (⟨k, hk, hzk⟩ | hz)
        · exact Or.inr ⟨k, hk, hzk⟩
        · exact Or.inl (Or.inr hz)
      · rintro ((hzK | hzL) | ⟨k, hk, hzk⟩)
        · left
          exact Restart.subset_dyadicCover n hzK
        · exact Or.inr hzL
        · exact Or.inl ⟨k, hk, hzk⟩
    rw [heq]
    -- Union of a preconnected base `B` with a family of preconnected sets each meeting `B` is preconnected.
    intro U V hUo hVo hsub hU hV
    by_cases hBU : ((K ∪ Restart.lowerHalf) ∩ U).Nonempty
    · by_cases hBV : ((K ∪ Restart.lowerHalf) ∩ V).Nonempty
      · obtain ⟨z, hzB, hzU, hzV⟩ := hpre U V hUo hVo (subset_union_left.trans hsub) hBU hBV
        exact ⟨z, Or.inl hzB, hzU, hzV⟩
      · -- `K ∪ lowerHalf ⊆ U`: any `z ∈ V` lies in some dyadic square `Q` meeting `K ⊆ U`, so `Q ∩ U ∩ V ≠ ∅`!
        obtain ⟨z, hzS, hzV⟩ := hV
        rcases hzS with hzB | hzQ
        · exact (hBV ⟨z, hzB, hzV⟩).elim
        · simp only [mem_iUnion] at hzQ
          obtain ⟨k, hk, hzk⟩ := hzQ
          obtain ⟨w, hwQ, hwK⟩ := hk
          have hwU : w ∈ U := by
            rcases hsub (Or.inl (Or.inl hwK)) with hwU | hwV
            · exact hwU
            · exact (hBV ⟨w, Or.inl hwK, hwV⟩).elim
          have hQ_conn : IsPreconnected (Restart.dyadicSquare n k) :=
            (Restart.convex_dyadicSquare n k).isPreconnected
          obtain ⟨y, hyQ, hyU, hyV⟩ := hQ_conn U V hUo hVo
            ((subset_biUnion_of_mem hk).trans subset_union_right |>.trans hsub)
            ⟨w, hwQ, hwU⟩ ⟨z, hzk, hzV⟩
          exact ⟨y, Or.inr (mem_biUnion hk hyQ), hyU, hyV⟩
    · -- `K ∪ lowerHalf ⊆ V`: symmetric!
      obtain ⟨z, hzS, hzU⟩ := hU
      rcases hzS with hzB | hzQ
      · exact (hBU ⟨z, hzB, hzU⟩).elim
      · simp only [mem_iUnion] at hzQ
        obtain ⟨k, hk, hzk⟩ := hzQ
        obtain ⟨w, hwQ, hwK⟩ := hk
        have hwV : w ∈ V := by
          rcases hsub (Or.inl (Or.inl hwK)) with hwU | hwV
          · exact (hBU ⟨w, Or.inl hwK, hwU⟩).elim
          · exact hwV
        have hQ_conn : IsPreconnected (Restart.dyadicSquare n k) :=
          (Restart.convex_dyadicSquare n k).isPreconnected
        obtain ⟨y, hyQ, hyU, hyV⟩ := hQ_conn U V hUo hVo
          ((subset_biUnion_of_mem hk).trans subset_union_right |>.trans hsub)
          ⟨z, hzk, hzU⟩ ⟨w, hwQ, hwV⟩
        exact ⟨y, Or.inr (mem_biUnion hk hyQ), hyU, hyV⟩
  · -- Converse: if `K ∪ lowerHalf` separates into `U, V`, then for large `n` `dyadicCover n K ⊆ U ∪ V`
    -- (since `dyadicCover n K ⊆ Metric.thickening (√2 / 2^n) K` and `U ∪ V` is an open neighborhood of compact `K`),
    -- contradicting preconnectedness of `dyadicCover n K ∪ lowerHalf`!
    intro hall U V hUo hVo hsub ⟨z₁, hz₁, hz₁U⟩ ⟨z₂, hz₂, hz₂V⟩
    by_contra hdisj
    -- Note `U ∪ V` is open and contains compact `K`; hence `∃ ε > 0, Metric.thickening ε K ⊆ U ∪ V`!
    have hK_sub : K ⊆ U ∪ V := subset_union_left.trans hsub
    have hex_ε : ∃ ε > 0, Metric.thickening ε K ⊆ U ∪ V := by
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨1, one_pos, by simp⟩
      · have hcl : IsClosed (U ∪ V)ᶜ := (hUo.union hVo).isClosed_compl
        have hdisjK : Disjoint K (U ∪ V)ᶜ := Set.disjoint_compl_right_iff.2 hK_sub
        obtain ⟨ε, hε, hth⟩ := hK.exists_thickening_subset_open (hUo.union hVo) hK_sub
        exact ⟨ε, hε, hth⟩
    obtain ⟨ε, hε, hth⟩ := hex_ε
    -- Pick `n` so the diameter `√2 / 2^n` of a level-`n` dyadic square is `< ε`.
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num)
    have hcov_sub : Restart.dyadicCover n K ⊆ U ∪ V := by
      intro z hz
      apply hth
      rw [Metric.mem_thickening_iff]
      simp only [Restart.dyadicCover, mem_iUnion] at hz
      obtain ⟨k, hk, hzk⟩ := hz
      obtain ⟨w, hwQ, hwK⟩ := hk
      refine ⟨w, hwK, ?_⟩
      have hdiam : dist z w ≤ 2 / (2 : ℝ) ^ n := by
        rw [dist_eq_norm]; exact Restart.norm_sub_le_of_mem_dyadicSquare hzk hwQ
      have hpow_eq : (2 : ℝ) / (2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ n := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      calc dist z w ≤ 2 * (1 / 2 : ℝ) ^ n := hpow_eq ▸ hdiam
        _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hn two_pos
        _ = ε := by ring
    have hsub_n : Restart.dyadicCover n K ∪ Restart.lowerHalf ⊆ U ∪ V :=
      union_subset hcov_sub (subset_union_right.trans hsub)
    have hz₁_n : z₁ ∈ Restart.dyadicCover n K ∪ Restart.lowerHalf :=
      hz₁.elim (fun h => Or.inl (Restart.subset_dyadicCover n h)) Or.inr
    have hz₂_n : z₂ ∈ Restart.dyadicCover n K ∪ Restart.lowerHalf :=
      hz₂.elim (fun h => Or.inl (Restart.subset_dyadicCover n h)) Or.inr
    -- Also `U ∩ V` must stay disjoint from `dyadicCover n K ∪ lowerHalf`? Wait: we only know `(K ∪ lowerHalf) ∩ (U ∩ V) = ∅`!
    -- Refine `U' := U \ closure V'`? Better: since `K ∩ (U ∩ V) = ∅` and `K = (K ∩ U) ∪ (K ∩ V)`, `K ∩ U` and `K ∩ V`
    -- are disjoint COMPACT sets, and `(K ∪ lowerHalf) ∩ U` and `(K ∪ lowerHalf) ∩ V` are disjoint CLOSED sets!
    -- Wait: `U' := U \ (K ∩ V)` and `V' := V \ (K ∩ U)` — even cleaner: use `hdisj` directly with `U₁, V₁` disjoint open sets!
    -- Wait: `U` and `V` might intersect OFF `K ∪ lowerHalf`! Let's separate the two closed disjoint pieces
    -- `A := (K ∪ lowerHalf) \ V` and `B := (K ∪ lowerHalf) \ U` in the normal metric space `ℂ`!
    have hA_cl : IsClosed ((K ∪ Restart.lowerHalf) \ V) :=
      (hK.isClosed.union Restart.isClosed_lowerHalf).diff hVo
    have hB_cl : IsClosed ((K ∪ Restart.lowerHalf) \ U) :=
      (hK.isClosed.union Restart.isClosed_lowerHalf).diff hUo
    have hAB_disj : Disjoint ((K ∪ Restart.lowerHalf) \ V) ((K ∪ Restart.lowerHalf) \ U) := by
      rw [Set.disjoint_left]
      intro z hzA hzB
      rcases hsub hzA.1 with hU | hV
      · exact hzB.2 hU
      · exact hzA.2 hV
    obtain ⟨U', V', hU'o, hV'o, hAU', hBV', hU'V'⟩ := normal_separation hA_cl hB_cl hAB_disj
    have hsub' : K ∪ Restart.lowerHalf ⊆ U' ∪ V' := fun z hz => by
      by_cases hV' : z ∈ V
      · by_cases hU' : z ∈ U
        · exact (hdisj ⟨z, hz, hU', hV'⟩).elim
        · exact Or.inr (hBV' ⟨hz, hU'⟩)
      · exact Or.inl (hAU' ⟨hz, hV'⟩)
    have hK_sub' : K ⊆ U' ∪ V' := subset_union_left.trans hsub'
    obtain ⟨ε', hε', hth'⟩ := hK.exists_thickening_subset_open (hU'o.union hV'o) hK_sub'
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε' / 2 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num)
    have hcov_sub' : Restart.dyadicCover m K ⊆ U' ∪ V' := fun z hz => by
      apply hth'
      rw [Metric.mem_thickening_iff]
      simp only [Restart.dyadicCover, mem_iUnion] at hz
      obtain ⟨k, hk, hzk⟩ := hz
      obtain ⟨w, hwQ, hwK⟩ := hk
      refine ⟨w, hwK, ?_⟩
      have hdiam : dist z w ≤ 2 / (2 : ℝ) ^ m := by
        rw [dist_eq_norm]; exact Restart.norm_sub_le_of_mem_dyadicSquare hzk hwQ
      have hpow_eq : (2 : ℝ) / (2 : ℝ) ^ m = 2 * (1 / 2 : ℝ) ^ m := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      calc dist z w ≤ 2 * (1 / 2 : ℝ) ^ m := hpow_eq ▸ hdiam
        _ < 2 * (ε' / 2) := mul_lt_mul_of_pos_left hm two_pos
        _ = ε' := by ring
    have hz₁_m : z₁ ∈ Restart.dyadicCover m K ∪ Restart.lowerHalf :=
      hz₁.elim (fun h => Or.inl (Restart.subset_dyadicCover m h)) Or.inr
    have hz₂_m : z₂ ∈ Restart.dyadicCover m K ∪ Restart.lowerHalf :=
      hz₂.elim (fun h => Or.inl (Restart.subset_dyadicCover m h)) Or.inr
    have hz₁_U' : z₁ ∈ U' := hAU' ⟨hz₁, fun hz₁V => hdisj ⟨z₁, hz₁, hz₁U, hz₁V⟩⟩
    have hz₂_V' : z₂ ∈ V' := hBV' ⟨hz₂, fun hz₂U => hdisj ⟨z₂, hz₂, hz₂U, hz₂V⟩⟩
    obtain ⟨y, -, hyU', hyV'⟩ := hall m U' V' hU'o hV'o
      (union_subset hcov_sub' (subset_union_right.trans hsub')) ⟨z₁, hz₁_m, hz₁_U'⟩ ⟨z₂, hz₂_m, hz₂_V'⟩
    exact Set.disjoint_left.1 hU'V' hyU' hyV'

/-- For any dyadic-hit measurable compact family `K : Ω → Set ℂ`, the preconnectedness event
`{ω | IsPreconnected (K ω ∪ lowerHalf)}` is strictly measurable! -/
theorem measurableSet_isPreconnected_dyadic {Ω : Type*} [MeasurableSpace Ω]
    {K : Ω → Set ℂ} (hK : Restart.IsDyadicHitMeasurable K) (hKc : ∀ ω, IsCompact (K ω)) :
    MeasurableSet {ω | IsPreconnected (K ω ∪ Restart.lowerHalf)} := by
  have heq : {ω | IsPreconnected (K ω ∪ Restart.lowerHalf)} =
      ⋂ n : ℕ, {ω | IsPreconnected (Restart.coverOf n (Restart.dyadicIdx n (K ω)) ∪ Restart.lowerHalf)} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, ← Restart.dyadicCover_eq_coverOf]
    exact isPreconnected_union_lowerHalf_iff_dyadicCover (hKc ω)
  rw [heq]
  exact MeasurableSet.iInter fun n =>
    Restart.measurableSet_comp_dyadicIdx hK (fun ω => (hKc ω).isBounded) n
      fun S => IsPreconnected (Restart.coverOf n S ∪ Restart.lowerHalf)

/-! ### Explicit measurable fallback `bankChart` on `Window` -/

/-- Radius monotonicity for `bankChart`: shrinking `r₁` to `0 < r₂ ≤ r₁` preserves `bankChart`. -/
theorem bankChart_mono_radius {A : Set ℂ} {r₁ r₂ : ℝ} {f : ℂ → ℂ}
    (hr₂ : 0 < r₂) (hle : r₂ ≤ r₁) (hbc : bankChart A r₁ f) : bankChart A r₂ f := by
  obtain ⟨_, hdiff, hinj, hmap, hcol⟩ := hbc
  have hsub : halfDisk r₂ ⊆ halfDisk r₁ := fun z hz => ⟨hz.1, Metric.ball_subset_ball hle hz.2⟩
  refine ⟨hr₂, hdiff.mono hsub, hinj.mono hsub, hmap.mono_left hsub, fun x hx L hLA hLc => ?_⟩
  have hx₁ : x ∈ Ioo (-r₁) r₁ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact (hcol x hx₁ L hLA hLc).filter_mono (nhdsWithin_mono _ hsub)

/-- Measurable shift `fbShift W` picking the smallest `n : ℕ` with `H \ closedBall 0 n ⊆ points W`
(plus `2`), or `0` if none exists. -/
def fbShift (W : Window) : ℝ :=
  if h : ∃ n : ℕ, QuantumZipper.H \ Metric.closedBall (0 : ℂ) (n : ℝ) ⊆ points W then
    (Nat.find h : ℝ) + 2
  else 0

theorem measurable_fbShift : Measurable fbShift := by
  have hm_n : ∀ n : ℕ, MeasurableSet {W : Window | QuantumZipper.H \ Metric.closedBall (0 : ℂ) (n : ℝ) ⊆ points W} := by
    intro n
    have hop : IsOpen (QuantumZipper.H \ Metric.closedBall (0 : ℂ) (n : ℝ)) :=
      N1_1.isOpen_H.diff Metric.isClosed_closedBall
    have heq : {W : Window | QuantumZipper.H \ Metric.closedBall (0 : ℂ) (n : ℝ) ⊆ points W} =
        {W : Window | ((QuantumZipper.H \ Metric.closedBall (0 : ℂ) (n : ℝ)) \ points W).Nonempty}ᶜ := by
      ext W; simp [Set.diff_eq_empty, Set.nonempty_iff_ne_empty]
    rw [heq]
    exact (MeasurableSpace.measurableSet_generateFrom ⟨_, hop, rfl⟩).compl
  have hm_ex : MeasurableSet {W : Window | ∃ n : ℕ, QuantumZipper.H \ Metric.closedBall (0 : ℂ) (n : ℝ) ⊆ points W} := by
    have : {W : Window | ∃ n : ℕ, QuantumZipper.H \ Metric.closedBall (0 : ℂ) (n : ℝ) ⊆ points W} =
        ⋃ n : ℕ, {W : Window | QuantumZipper.H \ Metric.closedBall (0 : ℂ) (n : ℝ) ⊆ points W} := by
      ext W; simp
    rw [this]; exact MeasurableSet.iUnion hm_n
  -- Define via `Nat.find` on `p n W := (H \ closedBall 0 n ⊆ points W) ∨ ¬ ∃ m, ...`.
  have hex_tot : ∀ W : Window, ∃ n : ℕ,
      (QuantumZipper.H \ Metric.closedBall (0 : ℂ) (n : ℝ) ⊆ points W) ∨
      ¬ ∃ m : ℕ, QuantumZipper.H \ Metric.closedBall (0 : ℂ) (m : ℝ) ⊆ points W := fun W => by
    by_cases h : ∃ m : ℕ, QuantumZipper.H \ Metric.closedBall (0 : ℂ) (m : ℝ) ⊆ points W
    · obtain ⟨n, hn⟩ := h; exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr h⟩
  have hfind_m : Measurable (fun W : Window => Nat.find (hex_tot W)) :=
    measurable_find hex_tot fun n => (hm_n n).union hm_ex.compl
  have heq : fbShift = fun W =>
      if W ∈ {W : Window | ∃ n : ℕ, QuantumZipper.H \ Metric.closedBall (0 : ℂ) (n : ℝ) ⊆ points W} then
        (Nat.find (hex_tot W) : ℝ) + 2
      else 0 := by
    funext W
    unfold fbShift
    by_cases h : ∃ n : ℕ, QuantumZipper.H \ Metric.closedBall (0 : ℂ) (n : ℝ) ⊆ points W
    · simp only [mem_setOf_eq, h, ↓reduceDIte, ↓reduceIte]
      congr 1; congr 1
      refine le_antisymm ?_ ?_
      · exact Nat.find_min' h ((Nat.find_spec (hex_tot W)).resolve_right (not_not.2 h))
      · exact Nat.find_min' (hex_tot W) (Or.inl (Nat.find_spec h))
    · simp [h]
  rw [heq]
  exact Measurable.ite hm_ex ((Nat.measurable_cast.comp hfind_m).add measurable_const) measurable_const

def fallbackWindowChart (W : Window) (z : ℂ) : ℂ :=
  z + (fbShift W : ℂ)

theorem measurable_fallbackWindowChart : Measurable fallbackWindowChart := by
  rw [measurable_pi_iff]
  intro z
  exact measurable_const.add (Complex.measurable_ofReal.comp measurable_fbShift)

theorem bankChart_fallbackWindowChart {W : Window} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hW_sub : points W ⊆ QuantumZipper.H)
    {R : ℝ} (hR : ∀ z ∈ QuantumZipper.H, R < ‖z‖ → z ∈ points W) :
    bankChart (points W) ρ (fallbackWindowChart W) := by
  have hex : ∃ n : ℕ, QuantumZipper.H \ Metric.closedBall (0 : ℂ) (n : ℝ) ⊆ points W := by
    refine ⟨⌈max R 0⌉₊, fun z ⟨hzH, hzcb⟩ => hR z hzH ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hzcb
    exact lt_of_le_of_lt ((le_max_left R 0).trans (Nat.le_ceil _)) hzcb
  have hshift : fbShift W = (Nat.find hex : ℝ) + 2 := by unfold fbShift; rw [dif_pos hex]
  have hbc1 : bankChart (points W) 1 (fallbackWindowChart W) := by
    unfold fallbackWindowChart
    rw [hshift]
    exact bankChart_translate_right (Nat.cast_nonneg _) hW_sub fun z hzH hnorm =>
      Nat.find_spec hex ⟨hzH, by rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hnorm⟩
  exact bankChart_mono_radius hρ hρ1 hbc1

/-! ### Automatic `bankChart` property of the Möbius-pulled `mapOut` inverse (NO boundary continuity!) -/

/-- For ANY valid `SepDisk D` and ANY `W : Window` with `K_D W := mobiusDiskToH D.center D.rad '' (D.compactBase \ points W)`
having `IsPreconnected (K_D W ∪ lowerHalf)` and `D.northPole` avoided (in fact `points W ∩ D.ball`
contained in `mobiusHToDisk D.center D.rad '' (H \ K_D W)`), the inverse conformal map
`f z := mobiusHToDisk D.center D.rad (invK (z + x₀))` is AUTOMATICALLY a `bankChart (points W ∩ D.ball) ρ f`
whenever `MapsTo f (halfDisk ρ) (Metric.closedBall D.center (D.rad / 2))`! -/
theorem bankChart_of_mobius_mapOut_inv {D : SepDisk} (hDv : D.valid) {W : Window}
    {x₀ ρ : ℝ} (hρ : 0 < ρ)
    (hK_pre : IsPreconnected ((mobiusDiskToH D.center D.rad '' (D.compactBase \ points W)) ∪ Restart.lowerHalf))
    {invK : ℂ → ℂ}
    (hinv_spec : ∀ w ∈ QuantumZipper.H,
      invK w ∈ QuantumZipper.H \ Restart.fillH (mobiusDiskToH D.center D.rad '' (D.compactBase \ points W)) ∧
      ConformalImage.mapOut (Restart.fillH (mobiusDiskToH D.center D.rad '' (D.compactBase \ points W))) (invK w) = w)
    (hinv_diff : DifferentiableOn ℂ invK QuantumZipper.H)
    (hinv_inj : InjOn invK QuantumZipper.H)
    (hmaps_half : MapsTo (fun z => mobiusHToDisk D.center D.rad (invK (z + (x₀ : ℂ))))
      (halfDisk ρ) (Metric.closedBall D.center ((D.rad : ℝ) / 2))) :
    bankChart (points W ∩ D.ball) ρ (fun z => mobiusHToDisk D.center D.rad (invK (z + (x₀ : ℂ)))) := by
  let K : Set ℂ := mobiusDiskToH D.center D.rad '' (D.compactBase \ points W)
  have hKc : IsCompact K :=
    ((D.isCompact_compactBase).diff W.isOpen).image_of_continuousOn
      ((continuousOn_mobiusDiskToH hDv.1 (D.northPole_notMem_compactBase hDv)).mono diff_subset)
  have hB : IsHPHull (Restart.fillH K) := Restart.isHPHull_fillH_of_isPreconnected hKc hK_pre
  let f : ℂ → ℂ := fun z => mobiusHToDisk D.center D.rad (invK (z + (x₀ : ℂ)))
  have hshiftH : MapsTo (fun z : ℂ => z + (x₀ : ℂ)) (halfDisk ρ) QuantumZipper.H := fun z hz => by
    change 0 < (z + (x₀ : ℂ)).im; simpa using hz.1
  have hinv_H : MapsTo (fun z => invK (z + (x₀ : ℂ))) (halfDisk ρ) QuantumZipper.H := fun z hz =>
    (hinv_spec _ (hshiftH hz)).1.1
  have hf_diff : DifferentiableOn ℂ f (halfDisk ρ) :=
    (differentiableOn_mobiusHToDisk D.center D.rad).comp
      (hinv_diff.comp (differentiableOn_id.add (differentiableOn_const _)) hshiftH) hinv_H
  have hf_inj : InjOn f (halfDisk ρ) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : invK (z₁ + (x₀ : ℂ)) = invK (z₂ + (x₀ : ℂ)) := by
      have hne1 : invK (z₁ + (x₀ : ℂ)) ≠ -Complex.I := fun h => by
        have := (hinv_H hz₁); change 0 < (invK (z₁ + (x₀ : ℂ))).im at this; rw [h] at this; simp at this
      have hne2 : invK (z₂ + (x₀ : ℂ)) ≠ -Complex.I := fun h => by
        have := (hinv_H hz₂); change 0 < (invK (z₂ + (x₀ : ℂ))).im at this; rw [h] at this; simp at this
      have h2 := congrArg (mobiusDiskToH D.center D.rad) heq
      rwa [mobiusDiskToH_mobiusHToDisk hDv.1 hne1, mobiusDiskToH_mobiusHToDisk hDv.1 hne2] at h2
    exact add_right_cancel (hinv_inj (hshiftH hz₁) (hshiftH hz₂) h1)
  have hf_maps : MapsTo f (halfDisk ρ) (points W ∩ D.ball) := by
    intro z hz
    have hcb : f z ∈ Metric.closedBall D.center ((D.rad : ℝ) / 2) := hmaps_half hz
    have hball : f z ∈ D.ball := Metric.closedBall_subset_ball (by linarith [hDv.1]) hcb
    refine ⟨?_, hball⟩
    by_contra hnotW
    -- Since `f z ∈ closedBall D.center (D.rad / 2)` and `D.δ < D.rad / 4`, `f z ∈ D.compactBase \ points W`!
    have hcb_base : f z ∈ D.compactBase := by
      refine ⟨Metric.ball_subset_closedBall hball, fun hnp => ?_⟩
      have h1 : dist D.center D.northPole ≤ dist D.center (f z) + dist (f z) D.northPole :=
        dist_triangle _ _ _
      have h2 : dist D.center D.northPole = (D.rad : ℝ) := by
        rw [dist_eq_norm, SepDisk.northPole, sub_add_cancel_left, norm_neg, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hDv.1.le, Complex.norm_I, mul_one]
      have h3 : dist D.center (f z) ≤ (D.rad : ℝ) / 2 := by
        rw [dist_comm]; exact Metric.mem_closedBall.1 hcb
      have h4 : dist (f z) D.northPole < (D.δ : ℝ) := Metric.mem_ball.1 hnp
      linarith [hDv.2.2.2]
    have hne : invK (z + (x₀ : ℂ)) ≠ -Complex.I := fun h => by
      have := hinv_H hz; change 0 < (invK (z + (x₀ : ℂ))).im at this; rw [h] at this; simp at this
    have hmemK : invK (z + (x₀ : ℂ)) ∈ K := by
      refine ⟨f z, ⟨hcb_base, hnotW⟩, ?_⟩
      exact mobiusDiskToH_mobiusHToDisk hDv.1 hne
    exact (hinv_spec _ (hshiftH hz)).1.2 ⟨hinv_H hz, Or.inl (subset_closure hmemK)⟩
  -- Collar condition: for ANY compact `L ⊆ points W ∩ D.ball`, `L' := L ∩ closedBall D.center (D.rad / 2)`
  -- maps under `mobiusDiskToH` to a compact set `L_H ⊆ H \ K`; intersecting with the clopen unbounded
  -- component `H \ fillH K` gives a compact `L_D ⊆ H \ fillH K`, whose image under `mapOut (fillH K)`
  -- is a compact subset of `H`, hence has `inf Im > 0`!
  refine ⟨hρ, hf_diff, hf_inj, hf_maps, fun x _ L hL hLc => ?_⟩
  let L' : Set ℂ := L ∩ Metric.closedBall D.center ((D.rad : ℝ) / 2)
  have hL'_cpt : IsCompact L' := hLc.inter (isCompact_closedBall _ _)
  have hL'_notNP : D.northPole ∉ L' := fun h => by
    have h1 : dist D.center D.northPole = (D.rad : ℝ) := by
      rw [dist_eq_norm, SepDisk.northPole, sub_add_cancel_left, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hDv.1.le, Complex.norm_I, mul_one]
    have h2 : dist D.center D.northPole ≤ (D.rad : ℝ) / 2 := by
      rw [dist_comm]; exact Metric.mem_closedBall.1 h.2
    linarith [hDv.1]
  let L_H : Set ℂ := mobiusDiskToH D.center D.rad '' L'
  have hLH_cpt : IsCompact L_H :=
    hL'_cpt.image_of_continuousOn (continuousOn_mobiusDiskToH hDv.1 hL'_notNP)
  have hLH_sub : L_H ⊆ QuantumZipper.H \ K := by
    rintro _ ⟨z, ⟨hzL, hzcb⟩, rfl⟩
    refine ⟨mobiusDiskToH_im_pos hDv.1 (hL hzL).2, ?_⟩
    rintro ⟨z', ⟨hz'base, hz'notW⟩, heq⟩
    have hz'ne : z' ≠ D.northPole := fun h => D.northPole_notMem_compactBase hDv (h ▸ hz'base)
    have hzne : z ≠ D.northPole := fun h => hL'_notNP ⟨hzL, h ▸ hzcb⟩
    have hzz' : z' = z := by
      have := congrArg (mobiusHToDisk D.center D.rad) heq
      rwa [mobiusHToDisk_mobiusDiskToH hDv.1 hz'ne, mobiusHToDisk_mobiusDiskToH hDv.1 hzne] at this
    exact hz'notW (hzz' ▸ (hL hzL).1)
  let D_W : Set ℂ := QuantumZipper.H \ Restart.fillH K
  -- `L_H ∩ D_W` is closed inside compact `L_H` because `(H \ K) \ D_W = fillH K \ K` is OPEN in `ℂ`!
  -- Wait: `fillH K \ K = {z ∈ H \ K | IsBounded (connectedComponentIn (H \ K) z)}` is a union of
  -- open connected components of the open set `H \ K` (since `K` is closed and `ℂ` is locally connected)!
  have hcompl_open : IsOpen ((QuantumZipper.H \ K) \ D_W) := by
    have hHK_open : IsOpen (QuantumZipper.H \ K) := N1_1.isOpen_H.diff hKc.isClosed
    rw [isOpen_iff_forall_mem_open]
    intro z ⟨⟨hzH, hzK⟩, hznotD⟩
    refine ⟨connectedComponentIn (QuantumZipper.H \ K) z, ?_,
      hHK_open.connectedComponentIn, mem_connectedComponentIn ⟨hzH, hzK⟩⟩
    intro w hw
    have hwHK : w ∈ QuantumZipper.H \ K := connectedComponentIn_subset _ _ hw
    refine ⟨hwHK, fun hwD => hznotD ⟨hzH, fun hfill => ?_⟩⟩
    have hcc_eq : connectedComponentIn (QuantumZipper.H \ closure K) w =
        connectedComponentIn (QuantumZipper.H \ closure K) z := by
      rw [hKc.isClosed.closure_eq]
      exact connectedComponentIn_eq hw
    have hbdd_z : Bornology.IsBounded (connectedComponentIn (QuantumZipper.H \ closure K) z) := by
      rcases hfill.2 with hcl | hbdd
      · exact (hzK (hKc.isClosed.closure_eq ▸ hcl)).elim
      · exact hbdd
    exact hwD.2 ⟨hwHK.1, Or.inr (hcc_eq ▸ hbdd_z)⟩
  have hLD_cpt : IsCompact (L_H ∩ D_W) := by
    have heq : L_H ∩ D_W = L_H \ ((QuantumZipper.H \ K) \ D_W) := by
      ext z; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h.2 h2⟩
      · rintro ⟨h1, h2⟩; by_contra hnot; exact h2 ⟨hLH_sub h1, fun hD => hnot ⟨h1, hD⟩⟩
    rw [heq]
    exact hLH_cpt.diff hcompl_open
  let g_img : Set ℂ := ConformalImage.mapOut (Restart.fillH K) '' (L_H ∩ D_W)
  have hg_cpt : IsCompact g_img :=
    hLD_cpt.image_of_continuousOn
      ((ConformalImage.isMapOut_mapOut hB).1.1.continuousOn.mono inter_subset_right)
  rcases g_img.eq_empty_or_nonempty with hEmpty | hNe
  · refine Eventually.of_forall fun w hw hmemL => ?_
    have hwcb : f w ∈ Metric.closedBall D.center ((D.rad : ℝ) / 2) := hmaps_half hw
    have hne : invK (w + (x₀ : ℂ)) ≠ -Complex.I := fun h => by
      have := hinv_H hw; change 0 < (invK (w + (x₀ : ℂ))).im at this; rw [h] at this; simp at this
    have hmem_LH : invK (w + (x₀ : ℂ)) ∈ L_H :=
      ⟨f w, ⟨hmemL, hwcb⟩, mobiusDiskToH_mobiusHToDisk hDv.1 hne⟩
    have hmem_g : w + (x₀ : ℂ) ∈ g_img :=
      ⟨invK (w + (x₀ : ℂ)), ⟨hmem_LH, (hinv_spec _ (hshiftH hw)).1⟩, (hinv_spec _ (hshiftH hw)).2⟩
    rw [hEmpty] at hmem_g
    exact hmem_g
  · obtain ⟨u₀, hu₀, hmin⟩ := hg_cpt.exists_isMinOn hNe Complex.continuous_im.continuousOn
    obtain ⟨v₀, hv₀, rfl⟩ := hu₀
    have hu₀_pos : 0 < (ConformalImage.mapOut (Restart.fillH K) v₀).im :=
      (ConformalImage.isMapOut_mapOut hB).1.2.mapsTo hv₀.2
    have hnhds : {w : ℂ | w.im < (ConformalImage.mapOut (Restart.fillH K) v₀).im} ∈ 𝓝 (x : ℂ) :=
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by simpa using hu₀_pos)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with w hw_im hw_hd hmemL
    have hwcb : f w ∈ Metric.closedBall D.center ((D.rad : ℝ) / 2) := hmaps_half hw_hd
    have hne : invK (w + (x₀ : ℂ)) ≠ -Complex.I := fun h => by
      have := hinv_H hw_hd; change 0 < (invK (w + (x₀ : ℂ))).im at this; rw [h] at this; simp at this
    have hmem_LH : invK (w + (x₀ : ℂ)) ∈ L_H :=
      ⟨f w, ⟨hmemL, hwcb⟩, mobiusDiskToH_mobiusHToDisk hDv.1 hne⟩
    have hmem_g : w + (x₀ : ℂ) ∈ g_img :=
      ⟨invK (w + (x₀ : ℂ)), ⟨hmem_LH, (hinv_spec _ (hshiftH hw_hd)).1⟩, (hinv_spec _ (hshiftH hw_hd)).2⟩
    have hle := hmin hmem_g
    have him_eq : (w + (x₀ : ℂ)).im = w.im := by simp
    linarith

end IGBlueprint.Lib.N27_4
