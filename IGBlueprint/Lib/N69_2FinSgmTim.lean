import IGBlueprint.Lib.N69_2FinSgmCrd
import IGBlueprint.Lib.N69_2FinCht

/-!
# Node 69.2, `SeamGerm`: the banks of the slit are the stem and its translate after the seam

`right_time`, `left_time`: the chart takes the real points between the seam and the right port to the stem after the seam, off the translate, and the points between
the left port and the seam to the translate after the seam, off the stem.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem)

variable {a : Arrival} {Ψ : SphereMap} {u : ℂ} {S : Curve} {l s₁ s₂ : ℝ}

theorem tail_trace {X : Curve} (hX : X.Simple) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {e : Sph} (he : X.finish = e) :
    (X.between (X.run s) e).trace = X.run '' Icc s 1 := by
  have h1 : X.firstTime {e} = 1 := by rw [← he]; exact N15_1.firstTime_run hX ⟨zero_le_one, le_rfl⟩
  unfold Curve.between
  rw [h1, N15_1.firstTime_run hX hs, N15_1.trace_part X hs.1 hs.2 le_rfl]

theorem prec_time {X : Curve} (hX : X.Simple) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (h : X.precedes (X.run s) (X.run t)) : s ≤ t := by
  have := h.2.2
  rwa [N15_1.firstTime_run hX hs, N15_1.firstTime_run hX ht] at this

/-- The clock of the translate. -/
theorem shift_clock (hS : S.Simple) : ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (S.map (coverShift 1)).run (φ s) = coverShift 1 (S.run s) := by
  have hF : ContinuousOn (coverShift 1 ∘ S.run) (Icc 0 1) := ((N59_2Fin.continuous_coverShift 1).comp (N60_4Fin.run_cont S)).continuousOn
  obtain ⟨φ, h⟩ := N62_7Fin.exists_clocked hF
  refine ⟨φ, h.strict fun x y hx hxy hy => ⟨y, ⟨hxy.le, le_rfl⟩, fun e => ?_⟩, h.maps, h.run⟩
  exact hxy.ne' (hS ⟨hx.trans hxy.le, hy⟩ ⟨hx, hxy.le.trans hy⟩ (N59_2Fin.shift_inj 1 e))

theorem shift_simple (hS : S.Simple) : (S.map (coverShift 1)).Simple := N67_1Fin.simple_map hS (N59_2Fin.continuous_coverShift 1) (mob_shift 1).bij.1

theorem real_cl (v : ℝ) : realPt v ∈ closure half := frontier_subset_closure (N47_2Fin.realPt_front v)

theorem real_inj {v w : ℝ} (h : realPt v = realPt w) : v = w := by exact_mod_cast OnePoint.coe_injective h

section Times

variable (hS : StemGood u a S l) (hU : Unfold u a S l Ψ)
include hS hU

/-- **Between the seam and the right port.** -/
theorem right_time (hs : s₁ ∈ Icc (0 : ℝ) 1) (h1 : S.run s₁ = Ψ (realPt a.seam)) {v : ℝ} (hv : v ∈ Ioo a.seam (a.port .right)) :
    (∃ s ∈ Ioo s₁ 1, S.run s = Ψ (realPt v)) ∧ ∀ s ∈ Icc (0 : ℝ) 1, coverShift 1 (S.run s) ≠ Ψ (realPt v) := by
  have hm : a.seam < a.port .right := hS.slit.mid.2
  have h2 : Ψ (realPt v) ∈ ((linePiece a.seam (a.port .right)).map Ψ).trace := by
    rw [line_img hU, uIcc_of_le hm.le]; exact ⟨_, ⟨v, Ioo_subset_Icc_self hv, rfl⟩, rfl⟩
  rw [hU.right, ← h1, tail_trace hS.simple hs hS.finish] at h2
  obtain ⟨s, hs', e⟩ := h2
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hs'.1, hs'.2⟩
  have n1 : s₁ < s := hs'.1.lt_of_ne fun h => hv.1.ne' (real_inj (hU.inj (real_cl _) (real_cl _) (by rw [← e, ← h, h1])))
  have n2 : s < 1 := hs'.2.lt_of_ne fun h => hv.2.ne (real_inj (hU.inj (real_cl _) (real_cl _) (by rw [← e, h, hU.east]; exact hS.finish)))
  refine ⟨⟨s, ⟨n1, n2⟩, e⟩, fun t ht e' => ?_⟩
  have h3 := (hU.last (Ψ (realPt v)) ⟨e ▸ run_mem _ hsI, by rw [N59_2Fin.map_shift_trace]; exact ⟨_, run_mem _ ht, e'⟩⟩).1
  rw [← e, ← h1] at h3
  exact absurd (prec_time hS.simple hsI hs h3) (not_le.2 n1)

/-- **Between the left port and the seam.** -/
theorem left_time (hs : s₂ ∈ Icc (0 : ℝ) 1) (h1 : coverShift 1 (S.run s₂) = Ψ (realPt a.seam)) {v : ℝ} (hv : v ∈ Ioo (a.port .left) a.seam) :
    (∃ s ∈ Ioo s₂ 1, coverShift 1 (S.run s) = Ψ (realPt v)) ∧ ∀ s ∈ Icc (0 : ℝ) 1, S.run s ≠ Ψ (realPt v) := by
  have hm : a.port .left < a.seam := hS.slit.mid.1
  obtain ⟨φ, f1, f2, f3⟩ := shift_clock hS.simple
  have hf : (S.map (coverShift 1)).finish = lapAt (l+1) := by
    rw [N59_2Fin.map_shift_finish, hS.finish, shift_lap]; push_cast; rfl
  have h2 : Ψ (realPt v) ∈ ((linePiece a.seam (a.port .left)).map Ψ).trace := by
    rw [line_img hU, uIcc_of_ge hm.le]; exact ⟨_, ⟨v, Ioo_subset_Icc_self hv, rfl⟩, rfl⟩
  rw [hU.left, ← h1, ← f3 _ hs, tail_trace (shift_simple hS.simple) (f2 hs) hf] at h2
  obtain ⟨r, hr, e⟩ := h2
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨(f2 hs).1.trans hr.1, hr.2⟩
  obtain ⟨_, ⟨s, hsI, rfl⟩, e2⟩ : Ψ (realPt v) ∈ coverShift 1 '' S.trace := by rw [← N59_2Fin.map_shift_trace, ← e]; exact run_mem _ hrI
  have hrs : r = φ s := shift_simple hS.simple hrI (f2 hsI) (by rw [e, f3 _ hsI, e2])
  have n1 : s₂ < s := by
    refine lt_of_le_of_ne ((f1.le_iff_le hs hsI).1 (hrs ▸ hr.1)) fun h => hv.2.ne (real_inj (hU.inj (real_cl _) (real_cl _) ?_))
    rw [← e2, ← h, h1]
  have n2 : s < 1 := hsI.2.lt_of_ne fun h => hv.1.ne' (real_inj (hU.inj (real_cl _) (real_cl _) (by
    rw [← e2, h, hU.west, show S.run 1 = lapAt l from hS.finish, shift_lap]; push_cast; rfl)))
  refine ⟨⟨s, ⟨n1, n2⟩, e2⟩, fun t ht e' => ?_⟩
  have h3 := (hU.last (Ψ (realPt v)) ⟨e' ▸ run_mem _ ht, by rw [N59_2Fin.map_shift_trace]; exact ⟨_, run_mem _ hsI, e2⟩⟩).2
  rw [← e2, ← h1, ← f3 _ hsI, ← f3 _ hs] at h3
  exact absurd ((f1.le_iff_le hsI hs).1 (prec_time (shift_simple hS.simple) (f2 hsI) (f2 hs) h3)) (not_le.2 n1)

/-- The two times of the seam. -/
theorem seam_times : ∃ s₁ ∈ Ico (0 : ℝ) 1, ∃ s₂ ∈ Ico (0 : ℝ) 1, S.run s₁ = Ψ (realPt a.seam) ∧ coverShift 1 (S.run s₂) = Ψ (realPt a.seam) := by
  obtain ⟨h1, h2⟩ := hU.common
  rw [N59_2Fin.map_shift_trace] at h2
  obtain ⟨s₁, hs₁, e₁⟩ := h1
  obtain ⟨_, ⟨s₂, hs₂, rfl⟩, e₂⟩ := h2
  refine ⟨s₁, ⟨hs₁.1, hs₁.2.lt_of_ne fun h => ?_⟩, s₂, ⟨hs₂.1, hs₂.2.lt_of_ne fun h => ?_⟩, e₁, e₂⟩
  · rw [h, show S.run 1 = lapAt l from hS.finish, ← hU.east] at e₁
    exact hS.slit.mid.2.ne' (real_inj (hU.inj (real_cl _) (real_cl _) e₁))
  · rw [h, show S.run 1 = lapAt l from hS.finish, shift_lap, show l + ((1 : ℤ) : ℝ) = l + 1 by push_cast; rfl, ← hU.west] at e₂
    exact hS.slit.mid.1.ne (real_inj (hU.inj (real_cl _) (real_cl _) e₂))

end Times

/-- **The seam is the seed or an interior point.** -/
theorem seam_ends' (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) : Ψ (realPt a.seam) = pt 0 ∨ Ψ (realPt a.seam) ∈ half := by
  obtain ⟨s₁, hs₁, -, -, e₁, -⟩ := seam_times hS hU
  rcases hs₁.1.eq_or_lt with h | h
  · left; rw [← e₁, ← h]; exact hS.start
  · right; rw [← e₁]; exact hS.inner ⟨s₁, ⟨h, hs₁.2⟩, rfl⟩

end IGBlueprint.Lib.N69_2Fin
