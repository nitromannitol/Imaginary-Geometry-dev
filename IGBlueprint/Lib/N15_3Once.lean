import IGBlueprint.Lib.N15_3Side
import IGBlueprint.Lib.N15_3Tip

/-!
# Node 15.3: one visit of the path from one visit time of the trace

The path of a generated stage of infinite lifetime runs through `η (u / (1 - u))` at raw time
`u < 1` and ends at the target. Its curve is read through the clock `Phi` of the raw path. So if
`η` reaches `x` at the single time `t₀`, the raw path reaches `realPt x` only at
`t₀ / (1 + t₀)`, and the curve visits it once (`visits_one_of_unique`).

This reduces the access correspondence `N15_3H.SingleReturn` to `FirstReturn`, a statement on
the trace and the restarted path only: a restarted path that never returns to its start forbids a
later visit of `x`.

* **`n15_3_of_firstReturn`**: the frozen conclusion of node 15.3 from Lemma bandcontacts and
  `FirstReturn`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_3O

open IGBlueprint IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N15_3R IGBlueprint.Lib.N15_3H

/-- The raw path of a generated stage of infinite lifetime at a real point. -/
theorem raw_realPt {a : Stage} (hg : a.generated) (hl : a.life = ⊤) {x : ℝ} {u : unitInterval}
    (h : PathMeasurable.raw a u = realPt x) :
    (u : ℝ) < 1 ∧ a.η ((u : ℝ) / (1 - u)).toNNReal = (x : ℂ) := by
  rw [PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated hg)] at h
  unfold Stage.fromTime at h
  split_ifs at h with h1
  · exact ⟨h1, OnePoint.coe_injective h⟩
  · simp [Stage.endPoint, hl, pole, realPt, pt] at h

/-- **One visit time of the trace gives one visit of the path.** -/
theorem visits_one_of_unique {a : Stage} (hg : a.generated) (hl : a.life = ⊤) {x : ℝ}
    {t0 : ℝ≥0} (ht0 : a.η t0 = (x : ℂ)) (huniq : ∀ s, a.η s = (x : ℂ) → s = t0) :
    (Curve.ofRaw (PathMeasurable.raw a)).visits (realPt x) = 1 := by
  set p := PathMeasurable.raw a with hpdef
  have hgood := PathMeasurable.good_of_generated hg
  have ht0' : (0 : ℝ) ≤ t0 := t0.2
  have hlt : (t0 : ℝ) / (1 + t0) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  set u0 : unitInterval := ⟨(t0 : ℝ) / (1 + t0), by positivity, hlt.le⟩ with hu0def
  have hq : (t0 : ℝ) / (1 + t0) / (1 - (t0 : ℝ) / (1 + t0)) = t0 := by
    field_simp
    ring
  have hpu0 : p u0 = realPt x := by
    rw [hpdef, PathMeasurable.raw_apply, if_pos hgood]
    show (if (t0 : ℝ) / (1 + t0) < 1 then
      pt (a.η ((t0 : ℝ) / (1 + t0) / (1 - (t0 : ℝ) / (1 + t0))).toNNReal) else a.endPoint) = _
    rw [if_pos hlt, hq, Real.toNNReal_coe, ht0]
    rfl
  have hp1 : p 1 = pole := by
    rw [hpdef, PathMeasurable.raw_apply, if_pos hgood]
    show (if ((1 : unitInterval) : ℝ) < 1 then _ else a.endPoint) = pole
    rw [if_neg (by simp)]
    simp [Stage.endPoint, hl]
  have hp0 : p 0 ≠ pole := by
    rw [hpdef, PathMeasurable.raw_apply, if_pos hgood]
    show (if ((0 : unitInterval) : ℝ) < 1 then pt _ else a.endPoint) ≠ pole
    rw [if_pos (by simp)]
    exact OnePoint.coe_ne_infty _
  have hL : 0 < Curve.clock p 1 :=
    N6_3.clock_pos_of_ne (u := 1) (by rw [hp1]; exact fun h => hp0 h.symm)
  have huraw : ∀ s : unitInterval, p s = realPt x → s = u0 := by
    intro s hs
    obtain ⟨hs1, hη⟩ := raw_realPt hg hl hs
    have h1 := huniq _ hη
    have hs0 : (0 : ℝ) ≤ (s : ℝ) / (1 - s) := div_nonneg s.2.1 (by linarith)
    have h2 : (s : ℝ) / (1 - s) = t0 := by
      rw [← h1, Real.coe_toNNReal _ hs0]
    refine Subtype.ext ?_
    show (s : ℝ) = t0 / (1 + t0)
    have hne : (1 : ℝ) - s ≠ 0 := by linarith
    rw [eq_div_iff (by positivity), ← h2]
    field_simp
    ring
  rw [Curve.visits, encard_eq_one]
  refine ⟨(N4_3Rep.Phi p u0 : ℝ), ?_⟩
  ext t
  simp only [Curve.times, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨ht, hrun⟩
    obtain ⟨s, hs⟩ := N4_3Rep.Phi_surj p hL ⟨t, ht⟩
    rw [N15_3P.run_ofRaw_eq hL ht hs] at hrun
    rw [huraw s hrun] at hs
    exact (congrArg Subtype.val hs).symm
  · rintro rfl
    exact ⟨(N4_3Rep.Phi p u0).2, by rw [N15_3P.run_ofRaw_eq hL (N4_3Rep.Phi p u0).2 rfl, hpu0]⟩

/-- **No later visit** (IG.tex 7228-7230, the single access read on the restarted path): on a
generated stage of infinite lifetime, if the path restarted at the first visit `t₀` of a positive
point `x` never returns to its start, then `t₀` is the only visit time of `x`. -/
def FirstReturn : Prop :=
  ∀ (w : Word) (a : Stage), a.generated → a.toDrive.frozen w → a.W 0 = 0 → a.life = ⊤ →
    ∀ (x : ℝ) (t0 : ℝ≥0), 0 < x → a.η t0 = (x : ℂ) → (∀ s, s < t0 → a.η s ≠ (x : ℂ)) →
      NoReturn (rpath w t0 a) → ∀ u, a.η u = (x : ℂ) → u = t0

theorem singleReturn_of (h : FirstReturn) : SingleReturn :=
  fun w a hg hfr hw0 hl x t0 hx ht0 hmin hNR =>
    visits_one_of_unique hg hl ht0 (h w a hg hfr hw0 hl x t0 hx ht0 hmin hNR)

/-- **Node 15.3 from Lemma bandcontacts and `FirstReturn`.** -/
theorem n15_3_of_firstReturn (K : ℝ) (hK : narrow K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0})
    (hFR : FirstReturn) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) :=
  N15_3S.n15_3_of_singleReturn K hK w hw hc s J hs hf hband (singleReturn_of hFR)

end IGBlueprint.Lib.N15_3O
