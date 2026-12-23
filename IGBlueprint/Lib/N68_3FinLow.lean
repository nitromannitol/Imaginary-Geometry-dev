import IGBlueprint.Lib.N68_3FinFot

/-!
# Node 68.3: the index is at least that of the band (`lowerStep`)

`index_sum`: the index of the loop of the two arms is the index of the band plus one number `≥ 0` for each side, the turn of the rest of the bank of this side
against the shore.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N68_2Fin (Lft exists_lft pic_of path path_cont cturns_run Ext)

local notation "I" => unitInterval

variable {K : ℝ} {w : Word} {u p : ℂ} {g : HField} {X : Curve} {τ α x : Side → ℝ}

theorem feet_pic (hB : Bks u (geometricBanks K w u g) X) (hF : ∀ s, Foot K w u g s (τ s) (α s) (x s)) (hpo : pole ∉ coverIn u '' (geometricBanks K w u g).rim) :
    N68_2Fin.Pic (path (geometricBanks K w u g) u) τ (stoppedArm K w u g) :=
  pic_of hB.mem hB.occ hpo fun s => ⟨(hF s).time, by rw [(hF s).run, (hF s).val]; exact N7_3Fin.realPt_not_half _, (hF s).arm⟩

theorem feet_ends (hB : Bks u (geometricBanks K w u g) X) (hF : ∀ s, Foot K w u g s (τ s) (α s) (x s)) (hpo : pole ∉ coverIn u '' (geometricBanks K w u g).rim)
    (s : Side) : (stoppedArm K w u g s).start = pt u ∧ (stoppedArm K w u g s).finish = realPt (x s) := by
  obtain ⟨φ, hφ, h1⟩ := (feet_pic hB hF hpo).clock s
  have h2 := h1 0 mem0
  have h3 := h1 1 mem1
  rw [mul_zero, N68_2Fin.path_pt hpo s mem0, hφ.zero] at h2
  rw [mul_one, N68_2Fin.path_pt hpo s ⟨(hF s).time.1.le, (hF s).time.2.le⟩, hφ.one, (hF s).run, (hF s).val] at h3
  exact ⟨h2.trans (by rw [show (geometricBanks K w u g s).run 0 = pt 0 from hB.run0 s, N56_9Fin.coverIn_zero]), h3⟩

/-- **The index of the loop of the two arms.** -/
theorem index_sum (hB : Bks u (geometricBanks K w u g) X) (hF : ∀ s, Foot K w u g s (τ s) (α s) (x s)) (hp : p ∈ H)
    (hpo : pole ∉ coverIn u '' (geometricBanks K w u g).rim) (hz : pt p ∉ coverIn u '' (geometricBanks K w u g).rim) :
    ∃ n : Side → ℕ, Idx K w g p u ((if Occ K w g p u then 1 else 0) + n .left + n .right) ∧
      ∀ s a, Lft (path (geometricBanks K w u g) u s) p (τ s) 1 a → s.sign * ((low p (pt 0) - low p (realPt (x s))) - (a 1 - a (τ s))) = n s * fullTurn := by
  set Z := geometricBanks K w u g with hZ
  have hu := hB.mem
  have hc := fun s => (path_cont hu hB.occ hpo s).2
  have hne : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, path Z u s t ≠ p := fun s t ht e =>
    hz ⟨_, N68_2Fin.run_rim Z s ht, by rw [← N68_2Fin.path_pt hpo s ht, e]⟩
  choose a ha using fun s => exists_lft (hc s) (hne s)
  have hτ := fun s => (hF s).time
  have hcut : ∀ s, Lft (path Z u s) p (τ s) 1 (a s) := fun s => (ha s).mono (hτ s).1.le le_rfl
  choose n hn using fun s => (hF s).turn hB hp hpo hz (hcut s)
  refine ⟨n, fun E hE => ?_, fun s b hb => ?_⟩
  · have hpic := feet_pic hB hF hpo
    have hend := feet_ends hB hF hpo
    obtain ⟨E1, E2, E3, -, E5⟩ := hE
    have hext : Ext (stoppedArm K w u g) E := ⟨fun s => by rw [(hend s).1, (hend s.opp).1], E1, E2, E5⟩
    have hEh : ∀ t ∈ Icc (0 : ℝ) 1, E.run t ∉ half ∧ E.run t ≠ pole := fun t ht => by
      refine ⟨?_, fun e => E5 ⟨t, ht, e⟩⟩
      rcases ht.1.eq_or_lt with h1 | h1
      · rw [← h1, show E.run 0 = _ from E1, (hend _).2]; exact N7_3Fin.realPt_not_half _
      rcases ht.2.eq_or_lt with h2 | h2
      · rw [h2, show E.run 1 = _ from E2, (hend _).2]; exact N7_3Fin.realPt_not_half _
      · exact E3 ⟨t, ⟨h1, h2⟩, rfl⟩
    have hEl := cturns_run E5 (low_lft hp (N17_2Window.continuous_run E).continuousOn hEh)
    obtain ⟨m, hm, hw, -⟩ := hext.index (hpic.turn .right p _ ((ha .right).mono le_rfl (hτ .right).2.le)) hEl
      (hpic.turn .left p _ ((ha .left).mono le_rfl (hτ .left).2.le))
    have hband := N67_2Fin.bandStep Z X u p hu hB.occ hpo hz a fun s => ha s
    have hl := hn .left
    have hr := hn .right
    rw [show E.run 1 = _ from E2, show E.run 0 = _ from E1, (hend _).2, (hend _).2] at hm
    have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    have key : (m : ℝ) * fullTurn = (((if Occ K w g p u then 1 else 0) + n .left + n .right : ℤ) : ℝ) * fullTurn := by
      rw [← hm]
      push_cast
      simp only [Side.sign] at hl hr
      by_cases h : Occ K w g p u
      · rw [ite_eq_left (show pt p ∈ coverIn u '' Z.occupied from h)] at hband
        rw [ite_eq_left h]; linarith
      · rw [ite_eq_right (show ¬ pt p ∈ coverIn u '' Z.occupied from h)] at hband
        rw [ite_eq_right h]; linarith
    have h2 : m = (if Occ K w g p u then 1 else 0) + n .left + n .right := by exact_mod_cast mul_right_cancel₀ hpi.ne' key
    rw [← h2]; exact hw
  · obtain ⟨k, hk⟩ := N29_13Fin.lift_const isPreconnected_Icc ⟨τ s, le_rfl, (hτ s).2.le⟩ hb.1 (hcut s).1 hb.2 (hcut s).2
    have h1 := hk 1 ⟨(hτ s).2.le, le_rfl⟩
    have h2 := hk (τ s) ⟨le_rfl, (hτ s).2.le⟩
    rw [← hn s, show b 1 - b (τ s) = a s 1 - a s (τ s) by linarith]

/-- **The index is at least that of the band.** -/
theorem lowerStep : LowerStep := by
  intro K w u p g hu hp _ hs hl hpo hz
  choose τ α x hF using foot_of hu hs hl
  obtain ⟨n, hn, -⟩ := index_sum (bks_of hu hs) hF hp hpo hz
  exact ⟨_, by omega, hn⟩

end IGBlueprint.Lib.N68_3Fin

