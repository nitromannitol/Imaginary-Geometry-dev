import IGBlueprint.Lib.N41_1FinDefs
import IGBlueprint.Lib.N28_1FinStop
import IGBlueprint.Lib.N28_1FinCol
import IGBlueprint.Lib.N24_5H

/-!
# Node 41.1: collisions with a prescribed end (`HitStep`, `StopStep`)

Below the collision threshold the one-force radial gap reaches both ends almost surely, because its delay has a bounded mean
(`LevelBounds`, node 20.0). The restart of the plane ray at every integer gives the late collisions, and the first of them after an
integer is seen by the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N41_1Fin
open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N28_1Fin (clamp continuous_clamp clamp_mem clamp_of_mem inn inn_V ae_inn_mem measurable_oneGap Hist)

/-- A continuous function takes a value on a compact interval if and only if rational samples come close to it. -/
theorem sample_iff {g : ℝ → ℝ} {m t b : ℝ} (hmt : m ≤ t) (hg : ContinuousOn g (Icc m t)) :
    (∀ k : ℕ, ∃ u : ℚ, |g (clamp m t u) - b| < 1 / ((k : ℝ) + 1)) ↔ ∃ v ∈ Icc m t, g v = b := by
  have hf : ContinuousOn (fun v => |g v - b|) (Icc m t) := (hg.sub continuousOn_const).abs
  constructor
  · intro h
    obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hmt) hf
    refine ⟨z, hz, sub_eq_zero.1 (abs_eq_zero.1 ?_)⟩
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (abs_nonneg (g z - b)) (Ne.symm hne))
    obtain ⟨u, hu⟩ := h k
    exact absurd (hmin (clamp_mem hmt u)) (not_le.2 (hu.trans hk))
  · rintro ⟨v, hv, hb⟩ k
    have hc : Continuous fun x => |g (clamp m t x) - b| := continuousOn_univ.1
      (hf.comp (continuous_clamp m t).continuousOn fun x _ => clamp_mem hmt x)
    have hO : IsOpen {x : ℝ | |g (clamp m t x) - b| < 1 / ((k : ℝ) + 1)} := isOpen_lt hc continuous_const
    have hv' : v ∈ {x : ℝ | |g (clamp m t x) - b| < 1 / ((k : ℝ) + 1)} := by
      change |g (clamp m t v) - b| < _
      rw [clamp_of_mem hv, hb, sub_self, abs_zero]
      positivity
    obtain ⟨u, hu⟩ := Rat.denseRange_cast.exists_mem_open hO ⟨v, hv'⟩
    exact ⟨u, hu⟩

/-- The radial gap reaches `b`. -/
def Reach (b : ℝ) : Set Radial :=
  {r | ∃ N : ℕ, ∀ k : ℕ, ∃ u : ℚ, |r.oneGap (clamp 0 N u).toNNReal - b| < 1 / ((k : ℝ) + 1)}

theorem measurableSet_reach (b : ℝ) : MeasurableSet (Reach b) := by
  have he : Reach b = ⋃ N : ℕ, ⋂ k : ℕ, ⋃ u : ℚ,
      {r : Radial | |r.oneGap (clamp 0 N u).toNNReal - b| < 1 / ((k : ℝ) + 1)} := by
    ext r
    simp only [Reach, mem_ofPred_eq, mem_iUnion, mem_iInter]
  rw [he]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun u =>
    measurableSet_lt ((measurable_oneGap _).sub_const b).abs measurable_const

theorem mem_reach {r : Radial} (hG : Continuous r.oneGap) {b : ℝ} : r ∈ Reach b ↔ ∃ t, r.oneGap t = b := by
  have key (N : ℕ) := sample_iff (g := fun v => r.oneGap v.toNNReal) (b := b) (N.cast_nonneg : (0 : ℝ) ≤ N)
    (hG.comp continuous_real_toNNReal).continuousOn
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨v, -, hv⟩ := (key N).1 hN
    exact ⟨_, hv⟩
  · rintro ⟨t, ht⟩
    obtain ⟨N, hN⟩ := exists_nat_ge t
    refine ⟨N, (key N).2 ⟨t, ⟨t.coe_nonneg, by exact_mod_cast hN⟩, ?_⟩⟩
    rwa [Real.toNNReal_coe]

theorem ae_reach {q ρ μ w x b : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hr : ρ < avoid q) (hx : x ∈ Icc (0 : ℝ) (2 * π))
    (hb : b ∈ Icc (0 : ℝ) (2 * π)) : ∀ᵐ r ∂OneRadial q ρ μ w x, r ∈ Reach b := by
  obtain ⟨-, -, ⟨-, hL⟩, -⟩ := RMk.n20_0_head q ρ μ hq hρ
  obtain ⟨M, hM, hint⟩ := hL hr
  have hreg := N20_1.ae_force_regularity (μ := μ) (w := w) hq hρ hx
  by_contra hn
  have hS := (measurableSet_reach b).compl
  have hpos : OneRadial q ρ μ w x (Reach b)ᶜ ≠ 0 := fun h => hn (measure_eq_zero_iff_ae_notMem.1 h |>.mono
    fun r hr => not_not.1 hr)
  have h1 : ⊤ * OneRadial q ρ μ w x (Reach b)ᶜ ≤ ∫⁻ r, delay r.oneGap b ∂OneRadial q ρ μ w x := by
    rw [← setLIntegral_const]
    refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral (Reach b)ᶜ _)
    filter_upwards [ae_restrict_of_ae hreg, ae_restrict_mem hS] with r hr hrS
    have he : {t : ℝ≥0∞ | ∃ u, r.oneGap u = b ∧ (u : ℝ≥0∞) = t} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro t ⟨u, hu, -⟩
      exact hrS ((mem_reach hr.2.1).2 ⟨u, hu⟩)
    unfold delay
    rw [he, sInf_empty]
  rw [ENNReal.top_mul hpos] at h1
  exact absurd (h1.trans (hint x hx w b hb)) (not_le.2 hM)

theorem select_mem (s : Side) : s.select fullTurn 0 ∈ Icc (0 : ℝ) (2 * π) := by
  have : 0 < 2 * π := by positivity
  cases s <;> simp [Side.select, fullTurn, this.le]

theorem hitStep : HitStep := by
  intro p hp hr
  have hP := N24_5.planeLaw_rayLaw hp
  have h1 : ∀ s : Side, ∀ᵐ e ∂p.rayLaw, ∀ c : ℚ, inn e (c : ℝ) ∈ Reach (2 * π - s.select fullTurn 0) := fun s =>
    ae_inn_mem hp.2 hP (measurableSet_reach _) fun w x hx => ae_reach hp.1 hp.2 hr hx (by
      have := select_mem s; constructor <;> linarith [this.1, this.2])
  filter_upwards [h1 .left, h1 .right, hP.2.1] with e hl hrr hc s n
  have hG : Continuous (inn e ((n : ℚ) : ℝ)).oneGap := by
    have he : (inn e ((n : ℚ) : ℝ)).oneGap = fun t : ℝ≥0 => 2 * π - e.X (((n : ℚ) : ℝ) + t) := funext fun t => inn_V e _ t
    rw [he]
    exact continuous_const.sub (hc.2.1.comp (continuous_const.add NNReal.continuous_coe))
  have hs : inn e ((n : ℚ) : ℝ) ∈ Reach (2 * π - s.select fullTurn 0) := by
    cases s
    · exact hl n
    · exact hrr n
  obtain ⟨t, ht⟩ := (mem_reach hG).1 hs
  have h2 : (inn e ((n : ℚ) : ℝ)).oneGap t = 2 * π - e.X (((n : ℚ) : ℝ) + t) := inn_V e _ t
  rw [h2, Rat.cast_natCast] at ht
  exact ⟨n + t, by linarith [t.coe_nonneg], by linarith⟩

theorem isLeast_first {e : PlaneRay} (hc : Continuous e.X) {s : Side} {n : ℕ} (h : (e.collisionTimes s n).Nonempty) :
    IsLeast (e.collisionTimes s n) (e.firstCollision s n) := by
  have hcl : IsClosed (e.collisionTimes s n) :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_eq hc continuous_const)
  have hbd : BddBelow (e.collisionTimes s n) := ⟨n, fun _ h => h.1⟩
  exact ⟨hcl.csInf_mem h hbd, fun t ht => csInf_le hbd ht⟩

/-- The recorded gap comes close to `b` between `m` and `t`. -/
def Seen (b m t : ℝ) : Set Hist :=
  {y | ∀ k : ℕ, ∃ u : ℚ, |(y (clamp m t u)).2.1 - b| < 1 / ((k : ℝ) + 1)}

theorem measurableSet_seen (b m t : ℝ) : MeasurableSet (Seen b m t) := by
  have he : Seen b m t = ⋂ k : ℕ, ⋃ u : ℚ, {y : Hist | |(y (clamp m t u)).2.1 - b| < 1 / ((k : ℝ) + 1)} := by
    ext r
    simp only [Seen, mem_ofPred_eq, mem_iUnion, mem_iInter]
  rw [he]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun u => measurableSet_lt ?_ measurable_const
  exact ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply (clamp m t u)))).sub_const b).abs

theorem past_mem_seen {e : PlaneRay} (hc : Continuous e.X) {b m t : ℝ} (hmt : m ≤ t) :
    e.past t ∈ Seen b m t ↔ ∃ v ∈ Icc m t, e.X v = b := by
  rw [← sample_iff hmt hc.continuousOn]
  refine forall_congr' fun k => exists_congr fun u => ?_
  have h : (e.past t (clamp m t u)).2.1 = e.X (clamp m t u) := by
    simp only [PlaneRay.past]
    rw [min_eq_left (clamp_mem hmt _).2]
  rw [h]

theorem stopStep : StopStep := by
  intro p hp hr s n
  have hP := N24_5.planeLaw_rayLaw hp
  refine N28_1Fin.recordStop_of_known fun t => ?_
  rcases lt_or_ge t (n : ℝ) with h | h
  · refine N21_3.known_congr N28_1Fin.known_empty ?_
    filter_upwards [hitStep p hp hr, hP.2.1] with e h1 h2
    simp only [mem_empty_iff_false, iff_false, not_le]
    exact h.trans_le (isLeast_first h2.2.1 (h1 s n)).1.1
  · refine N21_3.known_congr (N28_1Fin.known_past (measurableSet_seen (s.select fullTurn 0) n t) t) ?_
    filter_upwards [hitStep p hp hr, hP.2.1] with e h1 h2
    have hl := isLeast_first h2.2.1 (h1 s n)
    change e.firstCollision s n ≤ t ↔ e.past t ∈ Seen (s.select fullTurn 0) n t
    rw [past_mem_seen h2.2.1 h]
    exact ⟨fun h3 => ⟨_, ⟨hl.1.1, h3⟩, hl.1.2⟩, fun ⟨v, hv, h3⟩ => (hl.2 ⟨hv.1, h3⟩).trans hv.2⟩

end IGBlueprint.Lib.N41_1Fin
