import IGBlueprint.Lib.WindSwapBase
import IGBlueprint.Lib.N14_1GraphAgreement
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.DefectA06Cut
import IGBlueprint.Lib.N31_6

/-!
# Node 7.3: joins of simple curves

The trace of a join, a join of two simple curves that meet only at the joint, and the join of a
constant curve with a simple curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open WindSwap (pj)

attribute [local instance] CurveBorel.sphMetric

theorem pj_apply {a b : Curve} (hab : a.finish = b.start) (u : unitInterval) :
    pj hab u = if (u : ℝ) ≤ 1 / 2 then a.run (2 * u) else b.run (2 * u - 1) := rfl

theorem trace_join {a b : Curve} (hab : a.finish = b.start) :
    (a.join b).trace = a.trace ∪ b.trace := by
  rw [WindSwap.join_eq hab, N19_2.trace_ofRaw]
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    rw [pj_apply]
    split_ifs with h
    · exact Or.inl ⟨2 * u, ⟨by linarith [u.2.1], by linarith⟩, rfl⟩
    · exact Or.inr ⟨2 * u - 1, ⟨by linarith, by linarith [u.2.2]⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [pj_apply]
      have h : t / 2 ≤ 1 / 2 := by linarith [ht.2]
      simp only [h, ite_true]
      congr 1
      ring
    · rcases ht.1.eq_or_lt with h0 | h0
      · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
        rw [pj_apply]
        simp only [le_refl, ite_true]
        rw [← h0]
        norm_num
        exact hab
      · refine ⟨⟨(t + 1) / 2, by linarith, by linarith [ht.2]⟩, ?_⟩
        rw [pj_apply]
        have h : ¬ (t + 1) / 2 ≤ 1 / 2 := by linarith
        simp only [h, ite_false]
        congr 1
        ring

theorem simple_join {a b : Curve} (hab : a.finish = b.start) (ha : a.Simple) (hb : b.Simple)
    (hd : ∀ p ∈ a.trace, p ∈ b.trace → p = b.start) : (a.join b).Simple := by
  rw [WindSwap.join_eq hab]
  refine N4_5B.simple_ofRaw fun u v huv => ?_
  have hmix : ∀ u v : unitInterval, (u : ℝ) ≤ 1 / 2 → ¬ (v : ℝ) ≤ 1 / 2 →
      a.run (2 * u) = b.run (2 * v - 1) → False := by
    intro u v hu hv h
    have h1 : (2 * v - 1 : ℝ) ∈ unitInterval := ⟨by linarith, by linarith [v.2.2]⟩
    have h2 := hd _ ⟨2 * u, ⟨by linarith [u.2.1], by linarith⟩, rfl⟩ (h ▸ ⟨_, h1, rfl⟩)
    rw [h] at h2
    have h3 := hb h1 ⟨le_rfl, zero_le_one⟩ h2
    linarith
  rw [pj_apply, pj_apply] at huv
  split_ifs at huv with h1 h2 h2
  · have := ha ⟨by linarith [u.2.1], by linarith⟩ ⟨by linarith [v.2.1], by linarith⟩ huv
    exact Subtype.ext (by linarith)
  · exact (hmix u v h1 h2 huv).elim
  · exact (hmix v u h2 h1 huv.symm).elim
  · have := hb ⟨by linarith, by linarith [u.2.2]⟩ ⟨by linarith, by linarith [v.2.2]⟩ huv
    exact Subtype.ext (by linarith)

theorem dist_part (c : Curve) {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun n => dist (c.part a₀ b₀) (c.part (a n) (b n))) atTop (𝓝 0) := by
  have hc : Continuous fun p : (ℝ × ℝ) × unitInterval => c.run (p.1.1 + (p.1.2 - p.1.1) * p.2) :=
    (N17_2Window.continuous_run c).comp (by fun_prop)
  let F : C(ℝ × ℝ, RawCurve) := ContinuousMap.curry ⟨_, hc⟩
  have hF : ∀ x y, N17_2Glue.partRaw c x y = F (x, y) := fun x y => by
    ext u
    rw [N17_2Glue.partRaw_apply]
    rfl
  have h1 : Tendsto (fun n => dist (F (a₀, b₀)) (F (a n, b n))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := F (a₀, b₀))).dist
      ((F.continuous.tendsto (a₀, b₀)).comp (ha.prodMk_nhds hb))
    rwa [dist_self] at h
  have h2 := h1.const_mul (Real.pi / 2)
  rw [mul_zero] at h2
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h2
  rw [N17_2Glue.part_eq, N17_2Glue.part_eq, CurveBorel.dist_ofRaw, hF, hF]
  exact CurveBorel.matchCost_le_dist _ _

theorem part_same (c : Curve) (a : ℝ) : c.part a a = Curve.const (c.run a) := by
  rw [N17_2Glue.part_eq, CurveMeas.const_eq]
  congr 1
  ext u
  rw [N17_2Glue.partRaw_apply]
  simp

theorem const_join {c : Curve} (hc : c.Simple) : (Curve.const c.start).join c = c := by
  set b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1 + 1) with hbdef
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine h.congr fun n => ?_
    push_cast
    rfl
  have h1 := dist_part c (tendsto_const_nhds (x := (0 : ℝ))) hb
  have h2 := dist_part c hb (tendsto_const_nhds (x := (1 : ℝ)))
  rw [part_same] at h1
  rw [N1_1.part_zero_one] at h2
  have hs : (Curve.const c.start).finish = c.start := by
    have h : (Curve.const c.start).run 1 ∈ (Curve.const c.start).trace :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [DefectA06.trace_const] at h
    exact h
  have h3 : ∀ n : ℕ, (c.part 0 (b n)).join (c.part (b n) 1) = c := fun n => by
    have hn : 0 < b n := by positivity
    have hn1 : b n < 1 := by
      simp only [hbdef]
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [N14_1.join_prefix_tail hc hn hn1 le_rfl]
    exact N1_1.part_zero_one c
  have h4 := h1.max h2
  rw [max_self] at h4
  refine dist_le_zero.1 (ge_of_tendsto' h4 fun n => ?_)
  have h5 := CurveMeas.dist_join_le hs (show (c.part 0 (b n)).finish = (c.part (b n) 1).start by
    rw [N31_6.finish_part, N31_6.start_part])
  rwa [h3 n] at h5

end IGBlueprint.Lib.N7_3Fin
