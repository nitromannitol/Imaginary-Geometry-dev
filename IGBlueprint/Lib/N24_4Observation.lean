import IGBlueprint.Lib.N24_4View
import IGBlueprint.Lib.N24_5DCore
import IGBlueprint.RadialMarkov

/-! Deterministic translations of observations. These identities hold
for every ray, without continuity or angular normalization. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace IGBlueprint.Lib.N24_4
open N24_5Scale

theorem cis_view (e : PlaneRay) (d s : ℝ) :
    cis ((e.viewedAt d).U s) = cis (e.U (s+d)) := by
  change cis (fracTurn (e.U d)+(e.U (s+d)-e.U d)) = _
  rw [N24_5Scale.cis_add,cis_fracTurn,← N24_5Scale.cis_add]
  congr 1
  ring

def changePast (d : ℝ) (h : ℝ → ℂ × ℝ × ℂ) (s : ℝ) : ℂ × ℝ × ℂ :=
  ((h (s+d)).1,(h (s+d)).2.1,(Real.exp (-d) : ℂ)*(h (s+d)).2.2)

theorem measurable_changePast (d : ℝ) : Measurable (changePast d) := by
  apply Measurable.of_eval
  intro s
  have h := measurable_pi_apply (X := fun _ : ℝ => ℂ × ℝ × ℂ) (s+d)
  exact h.fst.prodMk (h.snd.fst.prodMk (measurable_const.mul h.snd.snd))

theorem past_view (e : PlaneRay) (d s : ℝ) :
    (e.viewedAt d).past s = changePast d (e.past (s+d)) := by
  funext t
  unfold changePast PlaneRay.past
  have hm : min (t+d) (s+d) = min t s + d := by
    rcases le_total t s with h|h
    · rw [min_eq_left h,min_eq_left (by linarith)]
    · rw [min_eq_right h,min_eq_right (by linarith)]
  simp only [hm,cis_view]
  rfl

theorem initial_view (e : PlaneRay) (d s ρ : ℝ) :
    (e.viewedAt d).initial ρ s = e.initial ρ (s+d) := by
  unfold PlaneRay.initial PlaneRay.v PlaneRay.w
  rw [fracTurn_congr (cis_view e d s)]
  rfl

def changeRecord (d : ℝ) (q : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) :=
  (q.1-d,changePast d q.2.1,q.2.2)

theorem measurable_changeRecord (d : ℝ) : Measurable (changeRecord d) :=
  (measurable_fst.sub_const d).prodMk
    (((measurable_changePast d).comp measurable_snd.fst).prodMk measurable_snd.snd)

theorem record_view (e : PlaneRay) (d s ρ : ℝ) :
    (e.viewedAt d).record ρ s = changeRecord d (e.record ρ (s+d)) := by
  unfold PlaneRay.record changeRecord
  simp only [past_view, initial_view, add_sub_cancel_right]

end IGBlueprint.Lib.N24_4
