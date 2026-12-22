import IGBlueprint.Lib.N10_7Girs
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N4_6PrefixStop
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N9_4Base
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N37_3Gm
import InteractingSLE.Spec.Supplement.LPTrace

/-! The first exit of a stage from a disk, as a stopping time of its past, and the unzipping map
there as a functional of that past. First step of the return estimate of node 10.7. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7

open IGBlueprint QuantumZipper IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.StageMarkov
open IGBlueprint.Lib.N4_6ClosedHit (closedHit closedHit_valid)

/-- The stop at the first exit from the disk of radius `r`. -/
def retStop (r : ℝ) : PrefixStop := closedHit (farSet107 r)

theorem retStop_valid (r : ℝ) : (retStop r).Valid := closedHit_valid (isClosed_farSet107 r)

theorem gen_retGood {a : Stage} (ha : a ∈ N4_6Gen.Gen) :
    a.generated ∧ Continuous a.W ∧ a.W 0 = 0 :=
  ⟨N4_6Gen.generated_of_mem ha, ha.1.1.1, ha.1.2.1⟩

theorem mem_retHit {a : Stage} (ha : a ∈ N4_6Gen.Gen) (r : ℝ) (t : ℝ≥0) :
    a ∈ aliveHit (retStop r) t ↔ (t : ℝ≥0∞) < a.life ∧ ∃ v ≤ t, r ≤ ‖a.η v‖ := by
  obtain ⟨hg, hW, h0⟩ := gen_retGood ha
  rw [mem_aliveHit hg hW h0]
  refine and_congr_right fun _ => ?_
  show ¬ Disjoint (a.segment t).trace (farSet107 r) ↔ _
  rw [trace_segment_generated hg, not_disjoint_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, h⟩
    exact ⟨v, hv.2, (pt_mem_farSet107 _ _).1 h⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨pt (a.η v), ⟨_, ⟨v, ⟨zero_le, hv⟩, rfl⟩, rfl⟩, (pt_mem_farSet107 _ _).2 h⟩

/-- **The first exit time.** If the trace leaves the open disk of radius `r` while alive, the
infimum of the rational alive hits is the first time it does. -/
theorem retHitE_eq {a : Stage} (ha : a ∈ N4_6Gen.Gen) {r : ℝ} (hr : 0 < r) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < a.life) (hsr : r ≤ ‖a.η s‖) :
    ∃ τ : ℝ≥0, aliveHitE (retStop r) a = τ ∧ 0 < τ ∧ τ ≤ s ∧ ‖a.η τ‖ = r ∧
      (∀ v ≤ τ, ‖a.η v‖ ≤ r) ∧ ∀ v, r ≤ ‖a.η v‖ → τ ≤ v := by
  obtain ⟨hg, hW, h0⟩ := gen_retGood ha
  have hη : Continuous a.η := IGBlueprint.Lib.N4_3Start.eta_continuous hg
  set S : Set ℝ≥0 := {v | r ≤ ‖a.η v‖} with hS
  have hSc : IsClosed S := isClosed_le continuous_const hη.norm
  have hSb : BddBelow S := OrderBot.bddBelow _
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem ⟨s, hsr⟩ hSb
  have hτmin : ∀ v, r ≤ ‖a.η v‖ → τ ≤ v := fun v hv => csInf_le hSb hv
  have hτs : τ ≤ s := hτmin s hsr
  have hη0 : a.η 0 = 0 := hg.1.1
  have hτ0 : 0 < τ := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have h1 : r ≤ ‖a.η τ‖ := hτS
    rw [h, hη0, norm_zero] at h1
    exact absurd h1 (not_le.2 hr)
  have hbefore : ∀ v < τ, ‖a.η v‖ < r := fun v hv =>
    lt_of_not_ge fun h => (hτmin v h).not_gt hv
  have hle : ∀ v ≤ τ, ‖a.η v‖ ≤ r := by
    have hsub : closure (Iio τ) ⊆ {v | ‖a.η v‖ ≤ r} :=
      (isClosed_le hη.norm continuous_const).closure_subset_iff.2 fun v hv => (hbefore v hv).le
    intro v hv
    rw [closure_Iio' (⟨0, hτ0⟩ : (Iio τ).Nonempty)] at hsub
    exact hsub hv
  have hτL : (τ : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hτs).trans_lt hs
  refine ⟨τ, le_antisymm ?_ ?_, hτ0, hτs, le_antisymm (hle τ le_rfl) hτS, hle, hτmin⟩
  · by_contra hn
    have hm : (τ : ℝ≥0∞) < min a.life (aliveHitE (retStop r) a) := lt_min hτL (lt_of_not_ge hn)
    obtain ⟨q, hq0, hqt, hqM⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hm
    have hqt' := ENNReal.coe_lt_coe.1 hqt
    have hqpos : (0 : ℚ) < q := by
      have hq' : (0 : ℝ) < (q : ℝ) := Real.toNNReal_pos.1 (zero_le.trans_lt hqt')
      exact_mod_cast hq'
    have hD : a ∈ aliveHit (retStop r) (q : ℝ).toNNReal :=
      (mem_retHit ha r _).2 ⟨hqM.trans_le (min_le_left _ _), τ, hqt'.le, hτS⟩
    have h := iInf_le (fun q : {q : ℚ // 0 < q} => if a ∈ aliveHit (retStop r) (q : ℝ).toNNReal
      then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) ⟨q, hqpos⟩
    rw [if_pos hD] at h
    exact (hqM.trans_le (min_le_right _ _)).not_ge h
  · refine le_iInf fun q => ?_
    split_ifs with hq
    · obtain ⟨-, v, hv, hvr⟩ := (mem_retHit ha r _).1 hq
      exact ENNReal.coe_le_coe.2 ((hτmin v hvr).trans hv)
    · exact le_top

theorem exit_of_retHitE {a : Stage} (ha : a ∈ N4_6Gen.Gen) {r : ℝ}
    (h : aliveHitE (retStop r) a ≠ ⊤) : ∃ s : ℝ≥0, (s : ℝ≥0∞) < a.life ∧ r ≤ ‖a.η s‖ := by
  by_contra hn
  refine h (iInf_eq_top.2 fun q => if_neg fun hq => hn ?_)
  obtain ⟨hL, v, hv, hvr⟩ := (mem_retHit ha r _).1 hq
  exact ⟨v, (ENNReal.coe_le_coe.2 hv).trans_lt hL, hvr⟩

/-- The exit time is at most `u`, as an event of the past at `u`. -/
def retH (r : ℝ) (u : ℝ≥0) : Set Stage :=
  aliveHit (retStop r) u ∪
    ⋃ q : {q : ℚ // (q : ℝ).toNNReal ≤ u ∧ 0 < q}, aliveHit (retStop r) (q.1 : ℝ).toNNReal

theorem retHitE_le_iff {a : Stage} (ha : a ∈ N4_6Gen.Gen) {r : ℝ} (hr : 0 < r) (u : ℝ≥0) :
    aliveHitE (retStop r) a ≤ u ↔ a ∈ retH r u := by
  constructor
  · intro h
    obtain ⟨s, hs, hsr⟩ := exit_of_retHitE ha (ne_top_of_le_ne_top ENNReal.coe_ne_top h)
    obtain ⟨τ, hτ, -, hτs, hτr, -, -⟩ := retHitE_eq ha hr hs hsr
    rw [hτ, ENNReal.coe_le_coe] at h
    have hτL : (τ : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hτs).trans_lt hs
    by_cases hu : (u : ℝ≥0∞) < a.life
    · exact Or.inl ((mem_retHit ha r u).2 ⟨hu, τ, h, hτr.ge⟩)
    · have hm : (τ : ℝ≥0∞) < min a.life ((u : ℝ≥0∞) + 0) ∨ a.life ≤ u :=
        Or.inr (not_lt.1 hu)
      have hLu : a.life ≤ u := not_lt.1 hu
      obtain ⟨q, hq0, hqt, hqL⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hτL
      have hqt' := ENNReal.coe_lt_coe.1 hqt
      have hqpos : (0 : ℚ) < q := by
        have hq' : (0 : ℝ) < (q : ℝ) := Real.toNNReal_pos.1 (zero_le.trans_lt hqt')
        exact_mod_cast hq'
      have hqu : (q : ℝ).toNNReal ≤ u := ENNReal.coe_le_coe.1 (hqL.le.trans hLu)
      exact Or.inr (mem_iUnion.2 ⟨⟨q, hqu, hqpos⟩,
        (mem_retHit ha r _).2 ⟨hqL, τ, hqt'.le, hτr.ge⟩⟩)
  · have key : ∀ t ≤ u, a ∈ aliveHit (retStop r) t → aliveHitE (retStop r) a ≤ u := by
      intro t ht h
      obtain ⟨hL, v, hv, hvr⟩ := (mem_retHit ha r _).1 h
      have hvL : (v : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hv).trans_lt hL
      obtain ⟨τ, hτ, -, hτv, -⟩ := retHitE_eq ha hr hvL hvr
      rw [hτ, ENNReal.coe_le_coe]
      exact hτv.trans (hv.trans ht)
    rintro (h | h)
    · exact key u le_rfl h
    · obtain ⟨q, hq⟩ := mem_iUnion.1 h
      exact key _ q.2.1 hq

/-! ### The past -/

theorem pastσ_mono107 (w : Word) {s t : ℝ≥0} (h : s ≤ t) : N6_3.pastσ w s ≤ N6_3.pastσ w t := by
  unfold N6_3.pastσ InteractingSLE.killedDrivingSigma
  refine MeasurableSpace.generateFrom_mono ?_
  rintro E ⟨r, hr, A, hA, e⟩
  exact ⟨r, hr.trans h, A, hA, e⟩

theorem past_alive (w : Word) (t : ℝ≥0) :
    MeasurableSet[N6_3.pastσ w t] {a : Stage | (t : ℝ≥0∞) < a.life} := by
  have hh : MeasurableSet[N6_3.pastσ w t] {a : Stage | (t : ℝ≥0∞) < a.life ∧
      (a.W t, fun i => a.toDrive.left w i t, fun j => a.toDrive.right w j t) ∈
        (univ : Set (ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)))} := by
    unfold N6_3.pastσ InteractingSLE.killedDrivingSigma
    exact MeasurableSpace.measurableSet_generateFrom ⟨t, le_rfl, univ, MeasurableSet.univ, rfl⟩
  simpa using hh

theorem past_retH (w : Word) (r : ℝ) (u : ℝ≥0) : MeasurableSet[N6_3.pastσ w u] (retH r u) := by
  have h : ∀ s ≤ u, MeasurableSet[N6_3.pastσ w u] (aliveHit (retStop r) s) := fun s hs =>
    pastσ_mono107 w hs _ (past_aliveHit (retStop_valid r) w s)
  exact (h u le_rfl).union (MeasurableSet.iUnion fun q => h _ q.2.1)

/-- The exit time, capped at `N`. -/
def retT (r : ℝ) (N : ℝ≥0) : Stage → ℝ≥0 := aliveHitN (retStop r) N

theorem measurable_retT (r : ℝ) (N : ℝ≥0) : Measurable (retT r N) :=
  measurable_aliveHitN (retStop_valid r) N

/-- The event `retT ≤ u` of the past at `u`. -/
def retD (r : ℝ) (N u : ℝ≥0) : Set Stage := if N ≤ u then univ else retH r u

theorem past_retD (w : Word) (r : ℝ) (N u : ℝ≥0) :
    MeasurableSet[N6_3.pastσ w u] (retD r N u) := by
  unfold retD
  split_ifs
  · exact @MeasurableSet.univ Stage (N6_3.pastσ w u)
  · exact past_retH w r u

theorem retT_le_iff {a : Stage} (ha : a ∈ N4_6Gen.Gen) {r : ℝ} (hr : 0 < r) (N u : ℝ≥0) :
    retT r N a ≤ u ↔ a ∈ retD r N u := by
  rw [← ENNReal.coe_le_coe, retT, coe_aliveHitN, min_le_iff, ENNReal.coe_le_coe]
  unfold retD
  split_ifs with h
  · exact iff_of_true (Or.inr h) (mem_univ _)
  · rw [← retHitE_le_iff ha hr u]
    exact or_iff_left h

/-- The stages which leave the disk before time `N`, while alive. -/
def retB (r : ℝ) (N : ℝ≥0) : Set Stage :=
  {a | a ∈ N4_6Gen.Gen ∧ 0 < retT r N a ∧ (retT r N a : ℝ≥0∞) < a.life ∧
    aliveHitE (retStop r) a ≤ N}

theorem measurableSet_retB (r : ℝ) (N : ℝ≥0) : MeasurableSet (retB r N) := by
  have hT := measurable_retT r N
  have hlt : MeasurableSet {a : Stage | (retT r N a : ℝ≥0∞) < a.life} := by
    have e : {a : Stage | (retT r N a : ℝ≥0∞) < a.life} =
        ⋃ q : ℚ, {a | retT r N a < (q : ℝ).toNNReal} ∩
          {a | (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life} := by
      ext a
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h
        obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
        exact ⟨q, ENNReal.coe_lt_coe.1 h1, h2⟩
      · rintro ⟨q, h1, h2⟩
        exact (ENNReal.coe_lt_coe.2 h1).trans h2
    rw [e]
    exact MeasurableSet.iUnion fun q => (measurableSet_lt hT measurable_const).inter
      (N6_3.past_le Word.bare _ _ (past_alive Word.bare _))
  exact N4_6Gen.measurableSet_gen.inter ((measurableSet_lt measurable_const hT).inter
    (hlt.inter (measurableSet_le (measurable_aliveHitE (retStop_valid r)) measurable_const)))

/-! ### The unzipping map as a functional of the past -/

/-- The unzipping map at a random time, for a random driver which is measurable at each time. -/
theorem measurable_unzip_of {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℝ≥0 → ℝ}
    (hc : ∀ g, Continuous (W g)) (h0 : ∀ g, W g 0 = 0) (hm : ∀ v, Measurable fun g => W g v)
    {σ : Ω → ℝ≥0} (hσ : Measurable σ) {z : ℂ} (hz : 0 < z.im) :
    Measurable fun g => fwdMapInv (fun x : ℝ => W g x.toNNReal) (σ g) z := by
  set V : Ω → ℝ → ℝ := fun g x => W g x.toNNReal with hV
  have hVc : ∀ g, Continuous (V g) := fun g => (hc g).comp continuous_real_toNNReal
  have hV0 : ∀ g, V g 0 = 0 := fun g => by simp [hV, h0 g]
  have hfix : ∀ t : ℝ≥0, Measurable fun g => fwdMapInv (V g) t z := by
    intro t
    have ht : (0 : ℝ) ≤ t := t.2
    let Φ : C(Icc (0 : ℝ) t, ℝ) → ℂ := fun f =>
      revMap (fun r => f (projIcc (0 : ℝ) (t : ℝ) ht r)) t z
    let p : Ω → C(Icc (0 : ℝ) t, ℝ) := fun g =>
      ⟨fun x => V g (t - x.1) - V g t,
        ((hVc g).comp (continuous_const.sub continuous_subtype_val)).sub continuous_const⟩
    have hp : Measurable p := ContinuousMap.measurable_iff_eval.2 fun x => (hm _).sub (hm _)
    have hcontf : ∀ f : C(Icc (0 : ℝ) t, ℝ),
        Continuous fun r => f (projIcc (0 : ℝ) (t : ℝ) ht r) := fun f =>
      f.continuous.comp continuous_projIcc
    have hΦ : Continuous Φ := by
      have hL : LipschitzWith ⟨Real.exp (2 * t / z.im ^ 2), by positivity⟩ Φ := by
        refine LipschitzWith.of_dist_le_mul fun f f' => ?_
        rw [dist_eq_norm]
        have := ReverseFlow.norm_revMap_sub_revMap_le _ _ (hcontf f) (hcontf f') z hz ht
          (ε := dist f f') (fun r _ => by
            rw [← Real.dist_eq]
            exact ContinuousMap.dist_apply_le_dist _)
        show ‖Φ f - Φ f'‖ ≤ Real.exp (2 * t / z.im ^ 2) * dist f f'
        linarith
      exact hL.continuous
    have heq : (fun g => fwdMapInv (V g) t z) = Φ ∘ p := by
      funext g
      rw [UnzipInvariance.fwdMapInv_eq_revMap_timeRev _ (hVc g) (hV0 g) ht hz]
      apply ReverseFlow.revMap_congr_drive
      intro r hr
      show V g (t - r) - V g t = V g (t - (projIcc (0 : ℝ) (t : ℝ) ht r : ℝ)) - V g t
      rw [projIcc_of_mem ht hr]
    rw [heq]
    exact hΦ.measurable.comp hp
  set u : ℝ≥0 → Ω → ℂ := fun t g => fwdMapInv (V g) t z with hu
  have huc : ∀ g, Continuous fun t => u t g := fun g =>
    FieldLawler.continuous_fwdMapInv_nnreal (hVc g) (hV0 g) hz
  have hum : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable (ι := ℝ≥0) (β := ℂ) (α := Ω) huc hfix
  exact (hum.comp (hσ.prodMk measurable_id) :)

/-- The values of the unzipping map at the exit time, at the points `q n`. -/
def retY (r : ℝ) (N : ℝ≥0) (q : ℕ → ℂ) (a : Stage) : ℕ → ℂ :=
  fun n => if a ∈ N4_6Gen.Gen then a.unzip (retT r N a) (q n) else 0

theorem measurable_retY (r : ℝ) (N : ℝ≥0) {q : ℕ → ℂ} (hq : ∀ n, 0 < (q n).im) :
    Measurable (retY r N q) := by
  refine measurable_pi_iff.2 fun n => ?_
  have h : Measurable fun g : N4_6Gen.Gen => (g : Stage).unzip (retT r N g) (q n) :=
    N37_3Gm.measurable_unzip (G := fun g : N4_6Gen.Gen => (g : Stage)) measurable_subtype_coe
      (fun g => (gen_retGood g.2).2.1) (fun g => (gen_retGood g.2).2.2)
      ((measurable_retT r N).comp measurable_subtype_coe) (hq n)
  exact Measurable.dite (s := N4_6Gen.Gen) h
    (measurable_const : Measurable fun _ : ((N4_6Gen.Gen)ᶜ : Set Stage) => (0 : ℂ))
    N4_6Gen.measurableSet_gen

/-- **The unzipping map at the exit time is a functional of the past.** -/
theorem retY_past (w : Word) {r : ℝ} (hr : 0 < r) (N : ℝ≥0) {q : ℕ → ℂ} (hq : ∀ n, 0 < (q n).im)
    {A : Set (ℕ → ℂ)} (hA : MeasurableSet A) (t : ℝ≥0) :
    ∃ D, MeasurableSet[N6_3.pastσ w t] D ∧ ∀ a ∈ N4_6Gen.Gen,
      (a ∈ retB r N ∧ retY r N q a ∈ A ∧ retT r N a ≤ t ↔ a ∈ D) := by
  -- the event at a time at which the stage is alive
  have key : ∀ s : ℝ≥0, ∃ D, MeasurableSet[N6_3.pastσ w s] D ∧ ∀ a ∈ N4_6Gen.Gen,
      ((s : ℝ≥0∞) < a.life ∧ retT r N a ≤ s ∧ a ∈ retB r N ∧ retY r N q a ∈ A ↔ a ∈ D) := by
    intro s
    set Ω := {a : Stage // a ∈ N4_6Gen.Gen ∧ (s : ℝ≥0∞) < a.life ∧ a ∈ retD r N s}
    let m : MeasurableSpace Ω := MeasurableSpace.comap Subtype.val (N6_3.pastσ w s)
    have hval : ∀ {E : Set Stage}, MeasurableSet[N6_3.pastσ w s] E →
        MeasurableSet[m] (Subtype.val ⁻¹' E : Set Ω) := fun {E} hE => ⟨E, hE, rfl⟩
    let W : Ω → ℝ≥0 → ℝ := fun g v => g.1.W (min v s)
    have hWc : ∀ g, Continuous (W g) := fun g =>
      (gen_retGood g.2.1).2.1.comp (continuous_id.min continuous_const)
    have hW0 : ∀ g, W g 0 = 0 := fun g => by
      show g.1.W (min 0 s) = 0
      rw [min_eq_left zero_le]
      exact (gen_retGood g.2.1).2.2
    have hWm : ∀ v, Measurable[m] fun g => W g v := by
      intro v B hB
      have hv : min v s ≤ s := min_le_right _ _
      have hE : MeasurableSet[N6_3.pastσ w s] {a : Stage | ((min v s : ℝ≥0) : ℝ≥0∞) < a.life ∧
          (a.W (min v s), fun i => a.toDrive.left w i (min v s),
            fun j => a.toDrive.right w j (min v s)) ∈
            B ×ˢ (univ : Set ((Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)))} := by
        unfold N6_3.pastσ InteractingSLE.killedDrivingSigma
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨min v s, hv, _, hB.prod MeasurableSet.univ, rfl⟩
      have e : (fun g => W g v) ⁻¹' B = (Subtype.val ⁻¹'
          {a : Stage | ((min v s : ℝ≥0) : ℝ≥0∞) < a.life ∧
          (a.W (min v s), fun i => a.toDrive.left w i (min v s),
            fun j => a.toDrive.right w j (min v s)) ∈
            B ×ˢ (univ : Set ((Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)))} : Set Ω) := by
        ext g
        have hg : ((min v s : ℝ≥0) : ℝ≥0∞) < g.1.life :=
          (ENNReal.coe_le_coe.2 hv).trans_lt g.2.2.1
        simp only [mem_preimage, mem_setOf_eq, mem_prod, mem_univ, and_true]
        exact (and_iff_right hg).symm
      rw [e]
      exact hval hE
    let σ : Ω → ℝ≥0 := fun g => min (retT r N g.1) s
    have hσm : Measurable[m] σ := by
      letI : MeasurableSpace Ω := m
      refine measurable_of_Iic fun u => ?_
      by_cases hu : s ≤ u
      · have e : σ ⁻¹' Iic u = univ :=
          eq_univ_of_forall fun g => (min_le_right _ _).trans hu
        rw [e]
        exact @MeasurableSet.univ Ω m
      · have e : σ ⁻¹' Iic u = (Subtype.val ⁻¹' retD r N u : Set Ω) := by
          ext g
          show min (retT r N g.1) s ≤ u ↔ g.1 ∈ retD r N u
          rw [min_le_iff, or_iff_left hu, retT_le_iff g.2.1 hr]
        rw [e]
        exact hval (pastσ_mono107 w (le_of_not_ge hu) _ (past_retD w r N u))
    have hYm : Measurable[m] fun g : Ω => fun n => retY r N q g.1 n := by
      refine @measurable_pi_iff Ω ℕ (fun _ => ℂ) m _ _ |>.2 fun n => ?_
      have h := @measurable_unzip_of Ω m W hWc hW0 hWm σ hσm (q n) (hq n)
      refine (congrArg (Measurable[m]) (funext fun g => ?_)).mp h
      have hTs : retT r N g.1 ≤ s := (retT_le_iff g.2.1 hr N s).2 g.2.2.2
      have hσg : σ g = retT r N g.1 := min_eq_left hTs
      rw [retY, if_pos g.2.1, hσg]
      refine InteractingSLE.LP.fwdMapInv_eq_of_eqOn_Icc ((hWc g).comp continuous_real_toNNReal)
        ((gen_retGood g.2.1).2.1.comp continuous_real_toNNReal) (by simpa using hW0 g)
        (by simpa using (gen_retGood g.2.1).2.2) (NNReal.coe_nonneg _) (fun x hx => ?_) (hq n)
      show g.1.W (min x.toNNReal s) = g.1.W x.toNNReal
      rw [min_eq_left]
      exact (Real.toNNReal_le_iff_le_coe.2 hx.2).trans hTs
    obtain ⟨E, hE, hEe⟩ := hYm hA
    let H' : Set Stage := if N ≤ s then retH r N else univ
    have hH' : MeasurableSet[N6_3.pastσ w s] H' := by
      by_cases h : N ≤ s
      · simp only [H', if_pos h]
        exact pastσ_mono107 w h _ (past_retH w r N)
      · simp only [H', if_neg h]
        exact @MeasurableSet.univ Stage (N6_3.pastσ w s)
    refine ⟨({a : Stage | (s : ℝ≥0∞) < a.life} ∩ retD r N s) ∩ (H' ∩ E),
      ((past_alive w s).inter (past_retD w r N s)).inter (hH'.inter hE), fun a ha => ?_⟩
    have hY : ∀ (h : (s : ℝ≥0∞) < a.life) (h' : a ∈ retD r N s),
        (retY r N q a ∈ A ↔ a ∈ E) := fun h h' => by
      have := Set.ext_iff.1 hEe (⟨a, ha, h, h'⟩ : Ω)
      exact this.symm
    have hN : retT r N a ≤ s → (aliveHitE (retStop r) a ≤ N ↔ a ∈ H') := by
      intro hTs
      by_cases h : N ≤ s
      · simp only [H', if_pos h]
        exact retHitE_le_iff ha hr N
      · simp only [H', if_neg h, mem_univ, iff_true]
        have h1 := (retT_le_iff ha hr N s).1 hTs
        rw [retD, if_neg h, ← retHitE_le_iff ha hr] at h1
        exact h1.trans (ENNReal.coe_le_coe.2 (le_of_not_ge h))
    constructor
    · rintro ⟨hL, hTs, hB, hYA⟩
      have hD := (retT_le_iff ha hr N s).1 hTs
      exact ⟨⟨hL, hD⟩, (hN hTs).1 hB.2.2.2, (hY hL hD).1 hYA⟩
    · rintro ⟨⟨hL, hD⟩, hH, hEa⟩
      have hTs := (retT_le_iff ha hr N s).2 hD
      have hEN := (hN hTs).2 hH
      refine ⟨hL, hTs, ⟨ha, ?_, (ENNReal.coe_le_coe.2 hTs).trans_lt hL, hEN⟩, (hY hL hD).2 hEa⟩
      obtain ⟨b, hb, hbr⟩ := exit_of_retHitE ha (ne_top_of_le_ne_top ENNReal.coe_ne_top hEN)
      obtain ⟨τ, hτ, hτ0, -⟩ := retHitE_eq ha hr hb hbr
      have hT : retT r N a = τ := by
        rw [← ENNReal.coe_inj, retT, coe_aliveHitN, min_eq_left hEN, hτ]
      rw [hT]
      exact hτ0
  -- cover the times by countably many alive times
  let ix : Option {p : ℚ // (p : ℝ).toNNReal ≤ t} → ℝ≥0 :=
    fun o => o.elim t fun p => (p.1 : ℝ).toNNReal
  have hix : ∀ o, ix o ≤ t := by
    rintro (_ | p)
    · exact le_rfl
    · exact p.2
  choose D hD hDe using key
  refine ⟨⋃ o, D (ix o), MeasurableSet.iUnion fun o => pastσ_mono107 w (hix o) _ (hD _),
    fun a ha => ?_⟩
  rw [mem_iUnion]
  constructor
  · rintro ⟨hB, hYA, hTt⟩
    by_cases hL : (t : ℝ≥0∞) < a.life
    · exact ⟨none, (hDe t a ha).1 ⟨hL, hTt, hB, hYA⟩⟩
    · obtain ⟨p, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hB.2.2.1
      have hpt : (p : ℝ).toNNReal ≤ t := ENNReal.coe_le_coe.1 (h2.le.trans (not_lt.1 hL))
      exact ⟨some ⟨p, hpt⟩,
        (hDe _ a ha).1 ⟨h2, (ENNReal.coe_lt_coe.1 h1).le, hB, hYA⟩⟩
  · rintro ⟨o, ho⟩
    obtain ⟨-, hTs, hB, hYA⟩ := (hDe _ a ha).2 ho
    exact ⟨hB, hYA, hTs.trans (hix o)⟩

/-- **The restart at the first exit from a disk**, jointly with the unzipping map there. -/
theorem ret_restart {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {r : ℝ} (hr : 0 < r)
    (N : ℝ≥0) {q : ℕ → ℂ} (hq : ∀ n, 0 < (q n).im) {D : Set ((ℕ → ℂ) × Curve)}
    (hD : MeasurableSet D) :
    stageLaw k w {a | a ∈ retB r N ∧ (retY r N q a, rpathAt w (retT r N) a) ∈ D} =
      ∫⁻ a in retB r N, chordal k (a.reword w (retT r N a)) (Prod.mk (retY r N q a) ⁻¹' D)
        ∂stageLaw k w := by
  have hgen : ∀ᵐ a ∂stageLaw k w, a ∈ N4_6Gen.Gen := N8_2Arc.ae_gen_stageLaw hk hw
  refine stage_strong_markov_joint hk hw (measurable_retT r N) (fun t => ?_)
    (measurableSet_retB r N) (fun a ha => ⟨ha.2.1, ha.2.2.1⟩) (measurable_retY r N hq)
    (fun A₂ hA₂ t => ?_) hD
  · exact ⟨retD r N t, past_retD w r N t, hgen.mono fun a ha => retT_le_iff ha hr N t⟩
  · obtain ⟨E, hE, hEe⟩ := retY_past w hr N hq hA₂ t
    exact ⟨E, hE, hgen.mono hEe⟩

end IGBlueprint.Lib.N10_7
