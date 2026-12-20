import IGBlueprint.Lib.N3_2Star
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N6_2
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N14_1RecordLimit

/-! Canonical time changes for the two transformations of a slit.
Endpoint avoidance pulls back through the surjective normalized clock. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped unitInterval
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N3_2 N4_3Rep

def dilate {a : ℝ} (ha : 0 < a) : Curve ≃ᵐ Curve where
  toFun c := c.map (dilation a)
  invFun c := c.map (dilation a⁻¹)
  left_inv := N61_1.map_map_dil ha
  right_inv c := by simpa using N61_1.map_map_dil (inv_pos.mpr ha) c
  measurable_toFun := (N17_2Chart.continuous_mapCurve (N17_2Rev.continuous_dilation ha)).measurable
  measurable_invFun := (N17_2Chart.continuous_mapCurve
    (N17_2Rev.continuous_dilation (inv_pos.mpr ha))).measurable

theorem star_invol : Function.Involutive starPath := by
  intro c
  unfold starPath
  rw [rev_map isCompact_univ (subset_univ _) continuous_antiExchange.continuousOn,
    N14_1.rev_rev_curve,N1_1.map_eq_cmap iso_anti,N1_1.map_eq_cmap iso_anti]
  exact N1_1.cmap_invol iso_anti anti_invol c

def reverseInversion : Curve ≃ᵐ Curve :=
  ⟨star_invol.toPerm,measurable_starPath,measurable_starPath⟩

theorem clock_of_distinct {p : RawCurve} (h : p 0 ≠ p 1) : 0 < Curve.clock p 1 :=
  (clock_nonneg p 1).lt_of_ne fun he => h (N6_2.const_of_clock_one he.symm 1).symm

theorem raw_endpoints {p : RawCurve} (h₀ : p 0 = pt 0) (h₁ : p 1 = pole)
    (h : ∀ t ∈ Ioo (0 : unitInterval) 1, p t ≠ pole) :
    (Curve.ofRaw p).start = pt 0 ∧ (Curve.ofRaw p).finish = pole ∧
      pole ∉ (Curve.ofRaw p).openTrace := by
  have hL := clock_of_distinct (p := p) (by rw [h₀,h₁];exact OnePoint.coe_ne_infty _)
  have he := N1_1.rep_ofRaw_Phi hL
  refine ⟨?_,?_,?_⟩
  · rw [Curve.start,← N7_1C.rep_zero,← Phi_zero p hL,he,h₀]
  · rw [Curve.finish,← N7_1C.rep_one,← Phi_one p hL,he,h₁]
  rintro ⟨s,hs,hp⟩
  let u : unitInterval := ⟨s,hs.1.le,hs.2.le⟩
  have hu : (Curve.ofRaw p).rep u = pole := (N1_2.run_eq_rep _ u).symm.trans hp
  obtain ⟨t,ht⟩ := Phi_surj p hL u
  have ht0 : 0 < t := lt_of_le_of_ne bot_le fun e => by
    rw [← e,Phi_zero p hL] at ht
    exact (show 0 < u from hs.1).ne ht
  have ht1 : t < 1 := lt_of_le_of_ne le_top fun e => by
    rw [e,Phi_one p hL] at ht
    exact (show u < 1 from hs.2).ne' ht
  rw [← ht,he] at hu
  exact h t ⟨ht0,ht1⟩ hu

theorem rep_avoids {c : Curve} {z : Sph} (hc : z ∉ c.openTrace) {t : unitInterval}
    (ht : t ∈ Ioo (0 : unitInterval) 1) : c.rep t ≠ z :=
  fun e => hc ⟨t,⟨ht.1,ht.2⟩,(N1_2.run_eq_rep _ t).trans e⟩

theorem dilated_endpoints {a : ℝ} (ha : 0 < a) {c : Curve}
    (h : c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) :
    (dilate ha c).start = pt 0 ∧ (dilate ha c).finish = pole ∧ pole ∉ (dilate ha c).openTrace := by
  have he := N17_2Chart.map_eq isCompact_univ (subset_univ c.trace)
    (N17_2Rev.continuous_dilation ha).continuousOn
  rw [show dilate ha c = _ from he]
  apply raw_endpoints
  · rw [N17_2Chart.comp_apply,N7_1C.rep_zero,← Curve.start,h.1]
    change pt ((a : ℂ) * 0) = pt 0
    rw [mul_zero]
  · rw [N17_2Chart.comp_apply,N7_1C.rep_one,← Curve.finish,h.2.1];rfl
  · intro t ht e
    exact rep_avoids h.2.2 ht (N61_1.dilation_injective ha.ne' (show dilation a (c.rep t) =
      dilation a pole from e))

theorem inverted_endpoints {c : Curve} (h₀ : c.start = pt 0) (h₁ : c.finish = pole)
    (h : pt 0 ∉ c.openTrace) : (starPath c).start = pt 0 ∧ (starPath c).finish = pole ∧
      pole ∉ (starPath c).openTrace := by
  rw [star_raw]
  apply raw_endpoints
  · rw [N1_1.rawMap_apply,N17_2Rev.revRaw_apply,unitInterval.symm_zero,N7_1C.rep_one,
      ← Curve.finish,h₁,anti_pole]
  · rw [N1_1.rawMap_apply,N17_2Rev.revRaw_apply,unitInterval.symm_one,N7_1C.rep_zero,
      ← Curve.start,h₀,anti_zero]
  · intro t ht e
    have ht' : σ t ∈ Ioo (0 : unitInterval) 1 := by
      change 0 < 1 - (t : ℝ) ∧ 1 - (t : ℝ) < 1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    exact rep_avoids h ht' (anti_invol.injective (e.trans anti_zero.symm))

end IGBlueprint.Lib.N14_2
