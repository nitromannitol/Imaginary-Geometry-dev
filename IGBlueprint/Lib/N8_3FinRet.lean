import IGBlueprint.Lib.N8_3FinStatic
import IGBlueprint.Lib.N8_3FinRst

/-!
# Node 8.3: the restarted path does not approach the two groups

`return_small`: at a deterministic time `t` at which the images of all right marks are within `A` of
each other, the images of all left marks but the last are within `A` of each other, and both groups
are at distance at least `K` from the driver, the restarted path comes within `Δ` of one of the
groups with probability at most `ε`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint IGBlueprint.Lib.StageMarkov InteractingSLE.LawUnique IGBlueprint.Lib.N61_1

/-- The chords that come to distance less than `r` of the real point `x`, in the closed upper
half-plane. -/
def Hit (x r : ℝ) : Set Curve := {c | ∃ z ∈ c.finiteTrace, 0 ≤ z.im ∧ ‖z - (x : ℂ)‖ < r}

theorem measurableSet_hit (r : ℝ) : MeasurableSet {p : ℝ × Curve | p.2 ∈ Hit p.1 r} := by
  set F : ℚ → ℚ → Set Sph := fun a δ => pt '' (Metric.closedBall ((a : ℝ) : ℂ) δ ∩ {z | 0 ≤ z.im})
    with hF
  have hFc : ∀ a δ, IsClosed (F a δ) := fun a δ => by
    refine IsCompact.isClosed (IsCompact.image ?_ OnePoint.continuous_coe)
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have e : {p : ℝ × Curve | p.2 ∈ Hit p.1 r} = ⋃ a : ℚ, ⋃ δ : ℚ,
      {y : ℝ | |y - a| + δ < r} ×ˢ (N6_3Fin.Miss (F a δ))ᶜ := by
    ext ⟨y, c⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_compl_iff]
    constructor
    · rintro ⟨z, hz, hz0, hzy⟩
      set η := (r - ‖z - (y : ℂ)‖) / 4 with hη
      have hη0 : 0 < η := by rw [hη]; linarith
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show y - η < y + η by linarith)
      obtain ⟨δ, hδ1, hδ2⟩ := exists_rat_btwn
        (show ‖z - (y : ℂ)‖ + η < ‖z - (y : ℂ)‖ + 2 * η by linarith)
      have h1 : |y - a| < η := by rw [abs_lt]; constructor <;> linarith
      refine ⟨a, δ, by linarith, Set.not_disjoint_iff.2 ⟨pt z, hz, z, ⟨?_, hz0⟩, rfl⟩⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h2 : ‖((y : ℂ) - ((a : ℝ) : ℂ))‖ = |y - a| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc ‖z - ((a : ℝ) : ℂ)‖ = ‖(z - (y : ℂ)) + ((y : ℂ) - ((a : ℝ) : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (y : ℂ)‖ + |y - a| := (norm_add_le _ _).trans (by rw [h2])
        _ ≤ δ := by linarith
    · rintro ⟨a, δ, h1, h2⟩
      obtain ⟨_, hz, z, ⟨hz1, hz2⟩, rfl⟩ := Set.not_disjoint_iff.1 h2
      refine ⟨z, hz, hz2, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hz1
      have h3 : ‖(((a : ℝ) : ℂ) - (y : ℂ))‖ = |y - a| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      calc ‖z - (y : ℂ)‖ = ‖(z - ((a : ℝ) : ℂ)) + (((a : ℝ) : ℂ) - (y : ℂ))‖ := by ring_nf
        _ ≤ ‖z - ((a : ℝ) : ℂ)‖ + |y - a| := (norm_add_le _ _).trans (by rw [h3])
        _ < r := by linarith
  rw [e]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun δ => MeasurableSet.prod ?_
    (N6_3Fin.measurableSet_miss (hFc a δ)).compl
  exact measurableSet_lt ((measurable_id.sub_const _).abs.add_const _) measurable_const

/-! ### The good positions -/

section Pos

variable {w : Word}

theorem cum_wd_left (s : St w.left.length w.right.length) (r : ℝ) :
    (wd w s).cum .left r = ∑ i, if |s.1 i| ≤ r then w.ρL i else 0 := by
  rw [N6_3.cum_eq']
  show ((List.ofFn fun i => (s.1 i, w.ρL i)).map _).sum = _
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem cum_wd_right (s : St w.left.length w.right.length) (r : ℝ) :
    (wd w s).cum .right r = ∑ j, if |s.2 j| ≤ r then w.ρR j else 0 := by
  rw [N6_3.cum_eq']
  show ((List.ofFn fun j => (s.2 j, w.ρR j)).map _).sum = _
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem marks_wd {s : St w.left.length w.right.length} {x : ℝ} (hx : x ∈ (wd w s).marks) :
    x = 0 ∨ (∃ i, s.1 i = x) ∨ ∃ j, s.2 j = x := by
  rcases hx with h | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact .inl h
  · exact .inr (.inl ⟨_, (xL_wd i).symm⟩)
  · exact .inr (.inr ⟨_, (xR_wd i).symm⟩)

/-- The good positions: both groups are narrow and far, and the last left mark is further. -/
def SG (K A : ℝ) (i₀ l : Fin w.left.length) (j₀ : Fin w.right.length) :
    Set (St w.left.length w.right.length) :=
  {s | K ≤ -s.1 i₀ ∧ K ≤ s.2 j₀ ∧ 2 * -s.1 i₀ ≤ -s.1 l ∧ (∀ j, s.2 j ≤ s.2 j₀ + A) ∧
    ∀ i, i ≠ l → s.1 i₀ - A ≤ s.1 i}

theorem measurableSet_SG (K A : ℝ) (i₀ l : Fin w.left.length) (j₀ : Fin w.right.length) :
    MeasurableSet (SG K A i₀ l j₀) := by
  have h1 : ∀ i, Measurable fun s : St w.left.length w.right.length => s.1 i := fun i =>
    (measurable_pi_apply i).comp measurable_fst
  have h2 : ∀ j, Measurable fun s : St w.left.length w.right.length => s.2 j := fun j =>
    (measurable_pi_apply j).comp measurable_snd
  refine (measurableSet_le measurable_const (h1 _).neg).inter
    ((measurableSet_le measurable_const (h2 _)).inter
      ((measurableSet_le ((h1 _).neg.const_mul 2) (h1 _).neg).inter (MeasurableSet.inter ?_ ?_)))
  · have e : {s : St w.left.length w.right.length | ∀ j, s.2 j ≤ s.2 j₀ + A} =
        ⋂ j, {s | s.2 j ≤ s.2 j₀ + A} := by ext s; simp
    refine (congrArg MeasurableSet e).mpr ?_
    exact MeasurableSet.iInter fun j => measurableSet_le (h2 _) ((h2 _).add_const _)
  · have e : {s : St w.left.length w.right.length | ∀ i, i ≠ l → s.1 i₀ - A ≤ s.1 i} =
        ⋂ i, {s | i ≠ l → s.1 i₀ - A ≤ s.1 i} := by ext s; simp
    refine (congrArg MeasurableSet e).mpr ?_
    exact MeasurableSet.iInter fun i =>
      (MeasurableSet.const _).imp (measurableSet_le ((h1 _).sub_const _) (h1 _))

theorem groups_wd {K A tL tR : ℝ} {i₀ l : Fin w.left.length} {j₀ : Fin w.right.length}
    (hi : ∀ i, i₀ ≤ i) (hj : ∀ j, j₀ ≤ j) (hl : w.ρL l = -2 - tL) (hL : ∑ i, w.ρL i = -2)
    (hR : ∑ j, w.ρR j = tR) {s : St w.left.length w.right.length} (hs : s ∈ GoodStart)
    (hS : s ∈ SG K A i₀ l j₀) (hAK : A ≤ K) :
    Groups (wd w s) (-s.1 i₀) (-s.1 l) (s.2 j₀) A tL tR := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hs
  obtain ⟨g1, g2, g3, g4, g5⟩ := hS
  have hs1 : ∀ i, s.1 i ≤ s.1 i₀ := fun i => h1 (hi i)
  have hs2 : ∀ j, s.2 j₀ ≤ s.2 j := fun j => h3 (hj j)
  have ha1 : ∀ i, |s.1 i| = -s.1 i := fun i => abs_of_nonpos (h2 i)
  have ha2 : ∀ j, |s.2 j| = s.2 j := fun j => abs_of_nonneg (h4 j)
  refine ⟨fun x hx => ?_, fun r _ hr => ?_, fun r hr => ?_, fun r _ hr => ?_, fun r hr hr' => ?_,
    fun r hr => ?_⟩
  · rcases marks_wd hx with h | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact .inl h
    · by_cases hil : i = l
      · subst hil
        exact .inr (.inr (.inr (by linarith)))
      · refine .inr (.inr (.inl ⟨?_, ?_⟩))
        · linarith [g5 i hil]
        · linarith [hs1 i]
    · exact .inr (.inl ⟨hs2 j, g4 j⟩)
  · rw [cum_wd_right]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
    rw [ha2]
    linarith [hs2 j]
  · rw [cum_wd_right, ← hR]
    refine Finset.sum_congr rfl fun j _ => ite_eq_left ?_
    rw [ha2]
    linarith [g4 j]
  · rw [cum_wd_left]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
    rw [ha1]
    linarith [hs1 i]
  · rw [cum_wd_left]
    have e : ∀ i, (if |s.1 i| ≤ r then w.ρL i else 0) = w.ρL i - if i = l then w.ρL l else 0 := by
      intro i
      by_cases hil : i = l
      · subst hil
        rw [ite_eq_right (by rw [ha1]; linarith), ite_eq_left rfl, sub_self]
      · rw [ite_eq_left (by rw [ha1]; linarith [g5 i hil]), ite_eq_right hil, sub_zero]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, hL, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ l), hl]
    ring
  · rw [cum_wd_left, ← hL]
    refine Finset.sum_congr rfl fun i _ => ite_eq_left ?_
    rw [ha1]
    by_cases hil : i = l
    · subst hil
      exact hr
    · have h5 := g5 i hil
      linarith

end Pos

/-- **The restarted path does not approach the two groups.** -/
theorem return_small {k tL tR : ℝ} (hk : ordinary k) (hL : -2 < tL) (hR : -2 < tR) (N : ℕ) (B : ℝ)
    {A Δ : ℝ} (hA0 : 0 ≤ A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (w : Word) (i₀ l : Fin w.left.length) (j₀ : Fin w.right.length),
      w.ready → w.limited N B → (∀ i, i₀ ≤ i) → (∀ j, j₀ ≤ j) → w.ρL l = -2 - tL →
      ∑ i, w.ρL i = -2 → ∑ j, w.ρR j = tR → ∀ t : ℝ≥0, 0 < t →
      stageLaw k w {a | (t : ℝ≥0∞) < a.life ∧ stSt w t a ∈ SG K A i₀ l j₀ ∧
        rpath w t a ∈ Hit ((stSt w t a).2 j₀) Δ ∪ Hit ((stSt w t a).1 i₀) Δ} ≤ ε := by
  obtain ⟨K₀, hK₀, hcap⟩ := cap_static hk hL hR N B (Δ := Δ) hA0 hε
  refine ⟨max K₀ A, lt_max_of_lt_left hK₀, fun w i₀ l j₀ hw hlim hi hj hl hsL hsR t ht => ?_⟩
  have hK : 0 < max K₀ A := lt_max_of_lt_left hK₀
  set E : Set (PSt w t × Curve) := {x | pos (kv w t x.1) ∈ SG (max K₀ A) A i₀ l j₀ ∧
    x.2 ∈ Hit ((pos (kv w t x.1)).2 j₀) Δ ∪ Hit ((pos (kv w t x.1)).1 i₀) Δ} with hE
  have hpm : Measurable fun x : PSt w t => pos (kv w t x) := measurable_pos.comp (measurable_kv w t)
  have hEm : MeasurableSet E := by
    have h1 : Measurable fun x : PSt w t × Curve => ((pos (kv w t x.1)).1 i₀, x.2) :=
      (((measurable_pi_apply i₀).comp measurable_fst).comp (hpm.comp measurable_fst)).prodMk
        measurable_snd
    have h2 : Measurable fun x : PSt w t × Curve => ((pos (kv w t x.1)).2 j₀, x.2) :=
      (((measurable_pi_apply j₀).comp measurable_snd).comp (hpm.comp measurable_fst)).prodMk
        measurable_snd
    exact ((hpm.comp measurable_fst) (measurableSet_SG _ _ _ _ _)).inter
      ((h2 (measurableSet_hit Δ)).union (h1 (measurableSet_hit Δ)))
  have hM := markov_joint hk.1 hw.1 ht hEm
  have hsub : {a : Stage | (t : ℝ≥0∞) < a.life ∧ stSt w t a ∈ SG (max K₀ A) A i₀ l j₀ ∧
      rpath w t a ∈ Hit ((stSt w t a).2 j₀) Δ ∪ Hit ((stSt w t a).1 i₀) Δ} ⊆
      {a : Stage | (t : ℝ≥0∞) < a.life ∧ (toP w t a, rpath w t a) ∈ E} := by
    rintro a ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    show pos (kv w t a) ∈ _ ∧ rpath w t a ∈ Hit ((pos (kv w t a)).2 j₀) Δ ∪
      Hit ((pos (kv w t a)).1 i₀) Δ
    rw [pos_kv w t h1]
    exact h2
  refine (measure_mono hsub).trans ?_
  have := StageLaw.isProbabilityMeasure_stageLaw hk.1 hw.1
  have hSm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
    measurableSet_lt measurable_const PathMeasurable.measurable_life
  rw [hM]
  calc ∫⁻ a in {a : Stage | (t : ℝ≥0∞) < a.life},
        chordal k (a.reword w t) (Prod.mk (toP w t a) ⁻¹' E) ∂stageLaw k w
      ≤ ∫⁻ _ in {a : Stage | (t : ℝ≥0∞) < a.life}, ε ∂stageLaw k w := by
        refine lintegral_mono_ae ((ae_restrict_iff' hSm).2 ?_)
        filter_upwards [ae_good hk.1 hw.1 ht, N15_1M.ae_ready_reword hk.1 hw.1 t] with a h1 h2 h3
        by_cases hS : stSt w t a ∈ SG (max K₀ A) A i₀ l j₀
        · have hG := groups_wd (tL := tL) (tR := tR) hi hj hl hsL hsR (h1 h3) hS (le_max_right _ _)
          have hlim' : (a.reword w t).limited N B := by
            refine ⟨?_, ?_⟩
            · show (wd w (stSt w t a)).left.length + (wd w (stSt w t a)).right.length ≤ N
              rw [length_left_wd, length_right_wd]
              exact hlim.1
            · rintro (_ | _) m hm
              · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 (show m ∈ List.ofFn fun i =>
                  ((stSt w t a).1 i, w.ρL i) from hm)
                exact hlim.2 .left (w.left.get i) (List.get_mem w.left i)
              · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 (show m ∈ List.ofFn fun i =>
                  ((stSt w t a).2 i, w.ρR i) from hm)
                exact hlim.2 .right (w.right.get i) (List.get_mem w.right i)
          refine (measure_mono fun c hc => ?_).trans (hcap (a.reword w t) _ _ _ (h2 h3) hlim' hG
            ((le_max_left _ _).trans hS.1) ((le_max_left _ _).trans hS.2.1) hS.2.2.1)
          have hc' : pos (kv w t a) ∈ _ ∧ c ∈ Hit ((pos (kv w t a)).2 j₀) Δ ∪
            Hit ((pos (kv w t a)).1 i₀) Δ := hc
          rw [pos_kv w t h3] at hc'
          rcases hc'.2 with ⟨z, hz, hz0, hzd⟩ | ⟨z, hz, hz0, hzd⟩
          · exact ⟨z, hz, hz0, .inl hzd.le⟩
          · refine ⟨z, hz, hz0, .inr ?_⟩
            rw [neg_neg]
            exact hzd.le
        · refine (measure_mono (t := ∅) fun c hc => hS ?_).trans (by simp)
          have hc' : pos (kv w t a) ∈ SG (max K₀ A) A i₀ l j₀ := hc.1
          rwa [pos_kv w t h3] at hc'
    _ ≤ ε := by
        rw [setLIntegral_const]
        exact (mul_le_mul_right prob_le_one _).trans (by rw [mul_one])

end IGBlueprint.Lib.N8_3Fin
