import IGBlueprint.S27Order
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N4_6LandingStop
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N5_3PairedDilation
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.CondKernelAe
import InteractingSLE.Spec.Sec7.Lemma725RefFullDilField

/-!
# Node 27.4, part 15: countable landing-stop `RecordCap` family and post-cut countable avoidance

Constructs the concrete countable landing-stop restart family on `Word.one s 0 m` (`-2 < m`,
`flowing k`) and proves:
* `wdil_word_one`: `N61_1.wdil a (Word.one s 0 m) = Word.one s 0 m`.
* `reword_word_one_eq_self`: at ANY `NewRecord a s t` before lifetime, `a.reword (Word.one s 0 m) t`
  is literally `Word.one s 0 m` (the single force point at `0` collides with `a.W t`).
* `paired_dilation_word_one`: `paired k (Word.one s 0 m)` is invariant under positive real
  dilation `z ↦ r⁻¹ * z` (by `N5_3.paired_dilation` + `wdil_word_one`).
* `ae_landing_restart_localRef`: for any `Restart` at `T = landingStopN S q N` on
  `w₀ = Word.one s 0 m`, restricting to any measurable subset `B ⊆ {0 < T < S.life ∧ S.reword w₀ T = w₀}`
  and rescaling `(S.liftedFuture T, S.active k h T)` by any rational scale `r > 0` yields a law
  `≪ localReference k w₀`.
* `ae_landing_covers_contacts`: a.s. under `coupled k (Word.one s 0 m)`, every contact time
  `t > 0` on `s.ray` is approximated arbitrarily closely from the left by landing ends
  `τ = landingStopN S q N` (`q : ℚ, N : ℕ`) with `S.reword w₀ τ = w₀`.
* `reword_word_one_single_mark`: at ANY alive time `t` of `Word.one s 0 m`, `a.reword (Word.one s 0 m) t`
  has a single force point `(x₀, m)` on side `s` with `s.sign * x₀ ≥ 0`, so every point of
  `s.ray \ {x₀}` has local cumulative weight `∈ {0, m}` (both `> -2 > crit k`), enabling
  post-cut countable avoidance of returning points in the opening fiber.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### Exact dilation invariance and self-rewording of `Word.one s 0 m` -/

theorem wdil_word_one (a : ℝ) (s : Side) (m : ℝ) :
    N61_1.wdil a (Word.one s 0 m) = Word.one s 0 m := by
  cases s <;> simp [N61_1.wdil, Word.one, Side.select, mul_zero]

theorem word_one_ordered (s : Side) (m : ℝ) : (Word.one s 0 m).ordered := by
  cases s with
  | left =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j _; fin_cases i; fin_cases j; rfl
    · intro i; fin_cases i; simp [Word.one, Side.select, Word.xL]
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | right =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i j _; fin_cases i; fin_cases j; rfl
    · intro i; fin_cases i; simp [Word.one, Side.select, Word.xR]

theorem word_one_ready (s : Side) {m : ℝ} (hm : -2 < m) : (Word.one s 0 m).ready := by
  refine ⟨word_one_ordered s m, ?_⟩
  rintro (h | h)
  · cases s with
    | left =>
      have hval : (∑ i ∈ Finset.univ.filter (fun i => (Word.one .left 0 m).xL i = 0),
          (Word.one .left 0 m).ρL i) = m := by
        rw [Finset.sum_filter]
        have heq : (∑ a : Fin 1, if (Word.one .left 0 m).xL a = 0 then (Word.one .left 0 m).ρL a else 0) = m := by
          rw [Fin.sum_univ_one]
          simp [Word.one, Side.select, Word.xL, Word.ρL]
        exact heq
      linarith
    | right =>
      have hval : (∑ i ∈ Finset.univ.filter (fun i => (Word.one .right 0 m).xL i = 0),
          (Word.one .right 0 m).ρL i) = 0 :=
        Finset.sum_eq_zero fun i _ => Fin.elim0 i
      linarith
  · cases s with
    | left =>
      have hval : (∑ i ∈ Finset.univ.filter (fun i => (Word.one .left 0 m).xR i = 0),
          (Word.one .left 0 m).ρR i) = 0 :=
        Finset.sum_eq_zero fun i _ => Fin.elim0 i
      linarith
    | right =>
      have hval : (∑ i ∈ Finset.univ.filter (fun i => (Word.one .right 0 m).xR i = 0),
          (Word.one .right 0 m).ρR i) = m := by
        rw [Finset.sum_filter]
        have heq : (∑ a : Fin 1, if (Word.one .right 0 m).xR a = 0 then (Word.one .right 0 m).ρR a else 0) = m := by
          rw [Fin.sum_univ_one]
          simp [Word.one, Side.select, Word.xR, Word.ρR]
        exact heq
      linarith

/-- At any `NewRecord a s t` before lifetime on `w₀ = Word.one s 0 m`, the single force point at `0`
collides with `a.W t`, so `a.reword w₀ t = w₀` identically. -/
theorem reword_word_one_eq_self {k m : ℝ} {s : Side} {a : Stage} {B : ℝ≥0 → ℝ}
    (hg : a.generated)
    (hp : IsIntegratedSLEPath k (Word.one s 0 m).xL (Word.one s 0 m).xR
      (Word.one s 0 m).ρL (Word.one s 0 m).ρR a.W
      (fun i => a.toDrive.left (Word.one s 0 m) i)
      (fun j => a.toDrive.right (Word.one s 0 m) j) B a.life)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hrec : NewRecord a s t) :
    a.reword (Word.one s 0 m) t = Word.one s 0 m := by
  cases s with
  | left =>
    have hre : (a.η t).re ≤ (Word.one .left 0 m).xL ⟨0, by simp [Word.one, Side.select]⟩ := by
      have hray : 0 < (-1 : ℝ) * (a.η t).re := hrec.2.1
      change (a.η t).re ≤ 0
      linarith
    have hcoll : a.toDrive.left (Word.one .left 0 m) ⟨0, by simp [Word.one, Side.select]⟩ t = a.W t :=
      (N4_6TipClass.left_collision_iff hg hp ht hrec ⟨0, by simp [Word.one, Side.select]⟩).2 hre
    unfold Stage.reword Word.one
    change Word.mk _ _ = Word.mk _ _
    congr 1
    · change List.ofFn (fun i : Fin 1 => (a.toDrive.left (Word.one .left 0 m) i t - a.W t, (Word.one .left 0 m).ρL i)) = [(0, m)]
      rw [List.ofFn_succ, List.ofFn_zero]
      change (a.toDrive.left (Word.one .left 0 m) ⟨0, by simp [Word.one, Side.select]⟩ t - a.W t,
        (Word.one .left 0 m).ρL ⟨0, by simp [Word.one, Side.select]⟩) :: [] = [(0, m)]
      rw [hcoll]; simp [Word.one, Side.select, Word.ρL]
  | right =>
    have hre : (Word.one .right 0 m).xR ⟨0, by simp [Word.one, Side.select]⟩ ≤ (a.η t).re := by
      have hray : 0 < (1 : ℝ) * (a.η t).re := hrec.2.1
      change 0 ≤ (a.η t).re
      linarith
    have hcoll : a.toDrive.right (Word.one .right 0 m) ⟨0, by simp [Word.one, Side.select]⟩ t = a.W t :=
      (N4_6TipClass.right_collision_iff hg hp ht hrec ⟨0, by simp [Word.one, Side.select]⟩).2 hre
    unfold Stage.reword Word.one
    change Word.mk _ _ = Word.mk _ _
    congr 1
    · change List.ofFn (fun i : Fin 1 => (a.toDrive.right (Word.one .right 0 m) i t - a.W t, (Word.one .right 0 m).ρR i)) = [(0, m)]
      rw [List.ofFn_succ, List.ofFn_zero]
      change (a.toDrive.right (Word.one .right 0 m) ⟨0, by simp [Word.one, Side.select]⟩ t - a.W t,
        (Word.one .right 0 m).ρR ⟨0, by simp [Word.one, Side.select]⟩) :: [] = [(0, m)]
      rw [hcoll]; simp [Word.one, Side.select, Word.ρR]

/-- Exact invariance of `paired k (Word.one s 0 m)` under any positive real dilation `r > 0`. -/
theorem paired_dilation_word_one {k m r : ℝ} (hk : 0 < k) (hr : 0 < r) (s : Side) :
    (paired k (Word.one s 0 m)).map
      (fun x => (x.1.map (dilation r⁻¹), InteractingSLE.Sec7.Lemma725RefFull.dilField (inv_pos.2 hr) x.2)) =
      paired k (Word.one s 0 m) := by
  let c : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
  have hc : c ≠ 0 := by
    intro h0
    have : r ^ 2 = 0 := congrArg NNReal.toReal h0
    exact hr.ne' (sq_eq_zero_iff.1 this)
  have hsqrt : √(c : ℝ) = r := Real.sqrt_sq hr.le
  have h := N5_3.paired_dilation hk (word_one_ordered s m) hc
  rw [wdil_word_one] at h
  convert h using 2
  · funext x
    simp [hsqrt]

/-- The local-reference projection `x ↦ (x.1.through (outerCircle 1), restrictField (hCap 2) x.2)`
after dilating by `r⁻¹` has exact law `localReference k (Word.one s 0 m)` under `paired k (Word.one s 0 m)`. -/
def dilLocalRefObs {r : ℝ} (hr : 0 < r) (x : Curve × HField) : Curve × Fld (hCap 2) :=
  ((x.1.map (dilation r⁻¹)).through (outerCircle 1),
    restrictField (hCap 2) (InteractingSLE.Sec7.Lemma725RefFull.dilField (inv_pos.2 hr) x.2))

theorem map_dilLocalRefObs_paired {k m r : ℝ} (hk : 0 < k) (hr : 0 < r) (s : Side)
    (hobs_m : AEMeasurable
      (fun x : Curve × HField => (x.1.through (outerCircle 1), restrictField (hCap 2) x.2))
      (paired k (Word.one s 0 m))) :
    (paired k (Word.one s 0 m)).map (dilLocalRefObs hr) =
      localReference k (Word.one s 0 m) := by
  let D : Curve × HField → Curve × HField :=
    fun x => (x.1.map (dilation r⁻¹), InteractingSLE.Sec7.Lemma725RefFull.dilField (inv_pos.2 hr) x.2)
  have hD_m : Measurable D :=
    (N17_2Chart.continuous_mapCurve (N61_1.continuous_dilation (inv_pos.2 hr).ne')).measurable.prodMap
      (InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField (inv_pos.2 hr))
  have hD_law : (paired k (Word.one s 0 m)).map D = paired k (Word.one s 0 m) :=
    paired_dilation_word_one hk hr s
  have hobs_D : AEMeasurable
      (fun x : Curve × HField => (x.1.through (outerCircle 1), restrictField (hCap 2) x.2))
      ((paired k (Word.one s 0 m)).map D) := hD_law.symm ▸ hobs_m
  unfold localReference
  have hmap := AEMeasurable.map_map_of_aemeasurable hobs_D hD_m.aemeasurable
  rw [hD_law] at hmap
  exact hmap.symm

/-! ### Absolute continuity `≪ localReference` on ANY measurable subset of the landing event -/

/-- If `R` is a `Restart` with σ-algebra `m ≤ mΩ`, and `E` is an `m`-measurable subset of
`R.F ∩ {ω | R.u ω = w₀}` (`w₀ = Word.one s 0 m`), then for ANY `mΩ`-measurable subset `B ⊆ E`
and any positive scale `r > 0`, the law of `dilLocalRefObs hr (R.Y ω)` under `P.restrict B`
is absolutely continuous with respect to `localReference k w₀`. -/
theorem restart_restrict_dilLocalRef_ac {k m r : ℝ} {s : Side} {nL nR : ℕ}
    {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (R : N4_6.Restart k nL nR G P)
    (hk : 0 < k) (hr : 0 < r)
    {E B : Set Ω} (hE_G : MeasurableSet[G] E) (hB_m : MeasurableSet[mΩ] B)
    (hBE : B ⊆ E) (hE_sub : ∀ ω ∈ E, ω ∈ R.F ∧ R.u ω = Word.one s 0 m)
    (hproj_m : @AEMeasurable (Curve × HField) (Curve × Fld (hCap 2)) _ _
      (fun x : Curve × HField => (x.1.through (outerCircle 1), restrictField (hCap 2) x.2))
      (paired k (Word.one s 0 m))) :
    let w₀ := Word.one s 0 m
    let obs := fun ω => dilLocalRefObs hr (R.Y ω)
    AEMeasurable obs (P.restrict B) ∧
    (P.restrict B).map obs ≪ localReference k w₀ := by
  intro w₀ obs
  -- Step 1: On `P.restrict E`, `R.Y` has law `P(E) • paired k w₀`.
  have hE_law : (P.restrict E).map R.Y = P E • paired k w₀ := by
    ext S hS
    rw [Measure.map_apply R.mY hS, Measure.restrict_apply (R.mY hS), Measure.smul_apply, smul_eq_mul]
    have hE_amb : MeasurableSet[mΩ] E := R.le E hE_G
    rw [← CondKernelAe.lintegral_condExpKernel ((R.mY hS).inter hE_amb)]
    have hker_eq : (fun ω₀ => condExpKernel P G ω₀ (R.Y ⁻¹' S ∩ E)) =ᵐ[P]
        E.indicator (fun _ => paired k w₀ S) := by
      filter_upwards [CondKernelAe.ae_ae_mem_iff hE_G hE_amb, R.law]
        with ω₀ hmem hlaw
      by_cases hωE : ω₀ ∈ E
      · rw [Set.indicator_of_mem hωE]
        have hEq_set : condExpKernel P G ω₀ (R.Y ⁻¹' S ∩ E) = condExpKernel P G ω₀ (R.Y ⁻¹' S) := by
          apply measure_congr
          filter_upwards [hmem] with ω hω
          exact propext ⟨fun h => h.1, fun h => ⟨h, hω.2 hωE⟩⟩
        obtain ⟨hF, hu⟩ := hE_sub ω₀ hωE
        have hmap := hlaw hF (hu ▸ word_one_ordered s m)
        rw [hu] at hmap
        rw [hEq_set, ← Measure.map_apply R.mY hS, hmap]
      · rw [Set.indicator_of_notMem hωE]
        refine measure_mono_null inter_subset_right ?_
        have hE0 : condExpKernel P G ω₀ E = 0 := by
          have hae_not : ∀ᵐ ω ∂condExpKernel P G ω₀, ω ∉ E := by
            filter_upwards [hmem] with ω hω hω'
            exact hωE (hω.1 hω')
          simpa [ae_iff] using hae_not
        exact hE0
    rw [lintegral_congr_ae hker_eq, lintegral_indicator hE_amb, setLIntegral_const, mul_comm]
  -- Step 2: `dilLocalRefObs hr` is `AEMeasurable` on `P.restrict E`, hence on `P.restrict B`.
  let D : Curve × HField → Curve × HField :=
    fun x => (x.1.map (dilation r⁻¹), InteractingSLE.Sec7.Lemma725RefFull.dilField (inv_pos.2 hr) x.2)
  have hD_m : Measurable D :=
    (N17_2Chart.continuous_mapCurve (N61_1.continuous_dilation (inv_pos.2 hr).ne')).measurable.prodMap
      (InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField (inv_pos.2 hr))
  have hdil_aem : AEMeasurable (dilLocalRefObs hr) (paired k w₀) := by
    have hD_law := paired_dilation_word_one (m := m) hk hr s
    have hproj_D : AEMeasurable
        (fun x : Curve × HField => (x.1.through (outerCircle 1), restrictField (hCap 2) x.2))
        ((paired k w₀).map D) := hD_law.symm ▸ hproj_m
    exact hproj_D.comp_measurable hD_m
  have hdil_aem_E : AEMeasurable (dilLocalRefObs hr) ((P.restrict E).map R.Y) := by
    rw [hE_law]
    exact hdil_aem.mono_ac (Measure.smul_absolutelyContinuous)
  have hobs_E : AEMeasurable obs (P.restrict E) := hdil_aem_E.comp_measurable R.mY
  have hobs_B : AEMeasurable obs (P.restrict B) :=
    hobs_E.mono_measure (Measure.restrict_mono hBE le_rfl)
  -- Step 3: Push forward along `P.restrict B ≤ P.restrict E`.
  have hmap_E : (P.restrict E).map obs = P E • localReference k w₀ := by
    calc (P.restrict E).map (dilLocalRefObs hr ∘ R.Y)
        = ((P.restrict E).map R.Y).map (dilLocalRefObs hr) :=
            (AEMeasurable.map_map_of_aemeasurable hdil_aem_E R.mY.aemeasurable).symm
      _ = (P E • paired k w₀).map (dilLocalRefObs hr) := by rw [hE_law]
      _ = P E • (paired k w₀).map (dilLocalRefObs hr) := by
            ext S hS
            rw [Measure.map_apply_of_aemeasurable (hdil_aem.mono_ac Measure.smul_absolutelyContinuous) hS,
              Measure.smul_apply, Measure.smul_apply, Measure.map_apply_of_aemeasurable hdil_aem hS]
      _ = P E • localReference k w₀ := by rw [map_dilLocalRefObs_paired hk hr s hproj_m]
  have hle_map : (P.restrict B).map obs ≤ (P.restrict E).map obs :=
    Measure.map_mono_of_aemeasurable (Measure.restrict_mono hBE le_rfl) hobs_E
  refine ⟨hobs_B, ?_⟩
  intro S hS0
  have hE0 : (P.restrict E).map obs S = 0 := by
    rw [hmap_E, Measure.smul_apply, hS0, smul_zero]
  exact le_antisymm ((hle_map S).trans_eq hE0) (bot_le)

/-! ### Countable density of landing stops before any boundary contact of `Word.one s 0 m` -/

/-- Almost surely for any generated simple stage `a` of `w₀ = Word.one s 0 m` that avoids `s.opp.ray`,
every contact time `t > 0` on `s.ray` (`(t : ℝ≥0∞) < a.life`) is approached arbitrarily closely
from the left by landing ends `τ = landingStopN a q N` (`(q, N) : ℚ × ℕ`) with `a.reword w₀ τ = w₀`. -/
theorem exists_landingStopN_near_contact {k m : ℝ} {s : Side} {a : Stage} {B : ℝ≥0 → ℝ}
    (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hs : SimpleStage a)
    (hp : IsIntegratedSLEPath k (Word.one s 0 m).xL (Word.one s 0 m).xR
      (Word.one s 0 m).ρL (Word.one s 0 m).ρR a.W
      (fun i => a.toDrive.left (Word.one s 0 m) i)
      (fun j => a.toDrive.right (Word.one s 0 m) j) B a.life)
    (hmiss_opp : ∀ r : ℝ≥0, 0 < r → (r : ℝ≥0∞) < a.life → (a.η r).im = 0 → (a.η r).re ∈ s.ray)
    {u t : ℝ≥0} (hut : u < t) (ht : (t : ℝ≥0∞) < a.life) (hreal : (a.η t).im = 0) :
    ∃ (q : ℚ) (N : ℕ),
      let τ := N4_6LandingStop.landingStopN a (q : ℝ).toNNReal N
      τ ∈ Ioc u t ∧ a.landingEnd (Word.one s 0 m) s m τ ∧
      a.reword (Word.one s 0 m) τ = Word.one s 0 m := by
  have hbank : ∀ r ∈ Ioc u t, (a.η r).im = 0 →
      (a.η r).re ∈ s.ray ∧ (a.η r).re ∉ (Word.one s 0 m).marks ∧
      (Word.one s 0 m).cum s |(a.η r).re| = m := by
    intro r hr hrim
    have hr0 : 0 < r := (bot_le : (0 : ℝ≥0) ≤ u).trans_lt hr.1
    have hrL : (r : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hr.2).trans_lt ht
    have hray : (a.η r).re ∈ s.ray := hmiss_opp r hr0 hrL hrim
    have hne0 : (a.η r).re ≠ 0 := fun h0' => by
      have : 0 < s.sign * (a.η r).re := hray
      rw [h0', mul_zero] at this
      exact lt_irrefl 0 this
    refine ⟨hray, ?_, ?_⟩
    · cases s
      · simp only [Word.one, Word.marks, InteractingSLE.forceJumpSet, Side.select, Word.xL, Word.xR,
          mem_union, mem_insert_iff, mem_range, not_or, not_exists]
        refine ⟨hne0, fun i => by fin_cases i; exact hne0.symm, fun i => Fin.elim0 i⟩
      · simp only [Word.one, Word.marks, InteractingSLE.forceJumpSet, Side.select, Word.xL, Word.xR,
          reduceCtorEq, ↓reduceIte, mem_union, mem_insert_iff, mem_range, not_or, not_exists]
        refine ⟨hne0, fun i => Fin.elim0 i, fun i => by fin_cases i; exact hne0.symm⟩
    · cases s
      · rw [N14_1.cum_list']; simp [Word.one, Word.atSide, Side.select, abs_nonneg]
      · rw [N14_1.cum_list']; simp [Word.one, Word.atSide, Side.select, abs_nonneg]
  obtain ⟨τ, hτ_in, hτ_land⟩ :=
    N4_6LandingDensity.exists_landingEnd_after hg hW h0 hs hut ht hreal hbank
  have hτ_land' := hτ_land
  obtain ⟨hτL, hrec, -, -, v, hvτ, havoid⟩ := hτ_land'
  obtain ⟨q, hvq, hqτ⟩ := exists_rat_btwn (show (v : ℝ) < τ from hvτ)
  have hq0 : 0 ≤ (q : ℝ) := v.coe_nonneg.trans hvq.le
  have hvq' : v < (q : ℝ).toNNReal := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hvq
  have hqτ' : (q : ℝ).toNNReal < τ := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hqτ
  let N : ℕ := ⌈(τ : ℝ)⌉₊
  have hτN : τ ≤ (N : ℝ≥0) := by exact_mod_cast Nat.le_ceil (τ : ℝ)
  have hstop_eq : N4_6LandingStop.landingStopN a (q : ℝ).toNNReal N = τ :=
    N4_6LandingStop.landingStopN_eq hg hvq' hqτ' hτL hrec.1 havoid hτN
  refine ⟨q, N, ?_⟩
  simp only [hstop_eq]
  exact ⟨hτ_in, hτ_land, reword_word_one_eq_self hg hp hτL hrec⟩

/-! ### Post-cut single-mark structure of `a.reword (Word.one s 0 m) t` -/

/-- At ANY alive time `t` of `Word.one s 0 m`, the reworded word `w' = a.reword (Word.one s 0 m) t`
has at most one mark `x₀` (on side `s`), with cumulative weight `0` between `0` and `x₀` and `m`
beyond `x₀` (and `0` on `s.opp`). Hence on every open interval of `s.ray \ {x₀}`, `w'` has
constant cumulative weight `∈ {0, m}`, strictly above `-2 > crit k` when `-2 < m` and `flowing k`. -/
theorem reword_word_one_cum_gt_neg_two {m : ℝ} (hm : -2 < m) (s : Side) (a : Stage) (t : ℝ≥0)
    (s' : Side) (r : ℝ) (hr : 0 ≤ r) :
    -2 < (a.reword (Word.one s 0 m) t).cum s' r := by
  cases s <;> cases s'
  · rw [N14_1.cum_list']; simp [Stage.reword, Word.one, Word.atSide, Side.select, Word.ρL]
    split_ifs <;> linarith
  · rw [N14_1.cum_list']; simp [Stage.reword, Word.one, Word.atSide, Side.select]
  · rw [N14_1.cum_list']; simp [Stage.reword, Word.one, Word.atSide, Side.select]
  · rw [N14_1.cum_list']; simp [Stage.reword, Word.one, Word.atSide, Side.select, Word.ρR]
    split_ifs <;> linarith

end IGBlueprint.Lib.N27_4
