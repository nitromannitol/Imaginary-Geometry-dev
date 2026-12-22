import IGBlueprint.Lib.N43_5FinRgA
import IGBlueprint.Lib.N43_3FinVerA

/-!
# Node 43.5: real translations of the first arc

A real translation maps the half-plane to itself, so that the same centered ray runs from the moved seed. `run_shift`: the moved arc
is the run of the same ray. `arcC_shift`: with a large translation the landing point is positive.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N43_2Fin

variable {z : ℂ} {γ : Ray} {c : Curve} {x : ℝ}

theorem shift_H (r : ℝ) {w : ℂ} : w + r ∈ H ↔ w ∈ H := by
  show 0 < (w + (r : ℂ)).im ↔ 0 < w.im
  simp

theorem around_shift (z : ℂ) (r : ℝ) : around hWin (z + r) = around hWin z := by
  have h : {w : ℂ | w + (z + r) ∈ points hWin} = {w | w + z ∈ points hWin} := by
    ext w
    show w + (z + r) ∈ H ↔ w + z ∈ H
    rw [← add_assoc]; exact shift_H r
  unfold around
  rw [h]

theorem pos_shift (z : ℂ) (r : ℝ) (γ : Ray) (t : ℝ) : N43_1Fin.pos hWin (z + r) γ t = N43_1Fin.pos hWin z γ t + r := by
  unfold N43_1Fin.pos; rw [around_shift]; ring

theorem reads_shift {e : PlaneRay} {q : ℝ} (r : ℝ) (h : N27_1Fin.Reads hWin z γ e q) : N27_1Fin.Reads hWin (z + r) γ e q :=
  ⟨by rw [around_shift]; exact h.fine, by rw [around_shift]; exact h.live, by rw [around_shift]; exact h.log⟩

theorem trace_shift (c : Curve) (r : ℝ) : (c.map (translate r)).trace = translate r '' c.trace :=
  (N59_2Fin.map_facts' (c := c) isCompact_univ (subset_univ _) (continuous_translate _).continuousOn).2.2

theorem ft_shift (c : Curve) (r : ℝ) (w : ℂ) : w ∈ (c.map (translate r)).finiteTrace ↔ w - r ∈ c.finiteTrace := by
  show pt w ∈ (c.map (translate r)).trace ↔ pt (w - r) ∈ c.trace
  rw [trace_shift]
  constructor
  · rintro ⟨p, hp, e⟩
    have : p = pt (w - r) := translate_injective r (by rw [e]; show pt w = pt (w - r + r); rw [sub_add_cancel])
    rwa [← this]
  · intro h; exact ⟨_, h, by show pt (w - r + r) = pt w; rw [sub_add_cancel]⟩

/-- **The moved arc is the run of the same ray.** -/
theorem run_shift (h : Rst.Run z γ c x) (r : ℝ) : Rst.Run (z + r) γ (c.map (translate r)) (x + r) := by
  have hT : ∀ w : ℂ, translate r (pt w) = pt (w + r) := fun w => rfl
  have hq : translate r (realPt x) = realPt (x + r) := by show pt ((x : ℂ) + r) = pt ((x + r : ℝ) : ℂ); push_cast; rfl
  refine ⟨by rw [around_shift]; exact h.fine, ?_, ?_⟩
  · rw [around_shift, ← hq]
    refine (((continuous_translate r).tendsto _).comp h.land).congr fun t => ?_
    show pt _ = pt _
    rw [pos_shift]
  · obtain ⟨φ, E, hw, h1, h2, h3⟩ := h.walk
    have e : whl (z + r) (N43_1Fin.pos hWin (z + r) γ) (realPt (x + r)) φ = translate r ∘ whl z (N43_1Fin.pos hWin z γ) (realPt x) φ := by
      funext u
      show whl _ _ _ _ _ = translate r (whl _ _ _ _ _)
      unfold whl
      split_ifs
      · rfl
      · exact hq.symm
      · rw [pos_shift]; rfl
    have hw' : Continuous (whl (z + r) (N43_1Fin.pos hWin (z + r) γ) (realPt (x + r)) φ) := by rw [e]; exact (continuous_translate _).comp hw
    refine ⟨φ, E, hw', by rw [around_shift]; exact h1, ?_, ?_⟩
    · rw [h2, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) (continuous_translate _).continuousOn]
      congr 1
      ext u
      exact (congrFun e u).symm
    · intro u v huv
      refine h3 (translate_injective (r : ℂ) ?_)
      have := huv
      change whl _ _ _ _ _ = whl _ _ _ _ _ at this
      rw [e] at this; exact this

/-- **The moved arc.** -/
theorem arcC_shift (hz : z ∈ H) (hr : Rst.Run z γ c x) (hs : c.Simple) (hi : c.openTrace ⊆ half) {r : ℝ} (h0 : 0 < x + r) :
    ArcC (c.map (translate r)) (z + r) (x + r) := by
  have hr' := run_shift hr r
  refine ⟨(shift_H r).2 hz, hr'.start, run_finish hr', N59_2Fin.simple_map' isCompact_univ hs (subset_univ _)
    (continuous_translate _).continuousOn (translate_injective _).injOn, ?_, h0⟩
  have hs' : (c.map (translate r)).Simple := N59_2Fin.simple_map' isCompact_univ hs (subset_univ _)
    (continuous_translate _).continuousOn (translate_injective _).injOn
  rintro _ ⟨t, ht, rfl⟩
  have h1 : (c.map (translate r)).run t ∈ (c.map (translate r)).trace := ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  have h2 : (c.map (translate r)).run t ≠ realPt (x + r) := fun e => by
    have := hs' ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans (run_finish hr').symm)
    exact ht.2.ne this
  rw [trace_shift] at h1
  obtain ⟨p, hp, e⟩ := h1
  rw [← e] at h2 ⊢
  have h3 : p ≠ realPt x := fun h => h2 (by rw [h]; show pt ((x : ℂ) + r) = pt ((x + r : ℝ) : ℂ); push_cast; rfl)
  have h4 : p ∈ half := by
    obtain ⟨u, hu, rfl⟩ := hp
    rcases hu.1.eq_or_lt with e0 | e0
    · rw [← e0, show c.run 0 = _ from hr.start]; exact ⟨_, hz, rfl⟩
    rcases hu.2.eq_or_lt with e1 | e1
    · exact absurd (by rw [e1]; exact run_finish hr) h3
    · exact hi ⟨u, ⟨e0, e1⟩, rfl⟩
  obtain ⟨w, hw, rfl⟩ := h4
  exact ⟨w + r, (shift_H r).2 hw, rfl⟩

end IGBlueprint.Lib.N43_5Fin
