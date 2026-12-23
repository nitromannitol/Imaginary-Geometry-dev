import IGBlueprint.Lib.N68_1FinDes
import IGBlueprint.Lib.N67_1FinLaw

/-!
# Node 68.1: the stop of the bank

`bank_order`: a bank visits the principal places over its shore in the order of decreasing distance from `0`.
`outer_stop`: the bank stops at its first designated visit. This is the visited point of the shore which is farthest from `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp Is)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N67_2Fin (sh)

local notation "I" => unitInterval

variable {d : TargetFrame} {u : ℂ} {C : Chamber} {D₀ : RoundCell} {s : Side} {y y' : ℝ}

theorem abs_ray (hy : y ∈ s.opp.ray) (hy' : y' ∈ s.opp.ray) (hu : u ∈ H) : |y| < |y'| ↔ s.opp.sign * ps u y < s.opp.sign * ps u y' := by
  have hm := ps_mono hu
  unfold Side.ray at hy hy'
  cases s <;> simp only [Side.opp, Side.sign, mem_ofPred_eq, one_mul] at hy hy' ⊢
  · rw [abs_of_pos hy, abs_of_pos hy']; exact hm.lt_iff_lt.symm
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    constructor
    · intro h; have := hm (show y' < y by linarith); linarith
    · intro h; have := hm.lt_iff_lt.1 (show ps u y' < ps u y by linarith); linarith

/-- **The order of the places on a bank.** -/
theorem bank_order {c : Curve} (hu : u ∈ H) (hc : c.Simple) (hs : c.trace ⊆ closure half) (h0 : c.start = pt 0) (h1 : c.finish = pole) {t r : ℝ} (ht : t ∈ I)
    (hr : r ∈ I) (hy : y ∈ s.opp.ray) (hy' : y' ∈ s.opp.ray) (e : c.run t = wp (ps u y)) (e' : c.run r = wp (ps u y')) (h : |y'| < |y|) : t < r := by
  have k := (Sit.ray_iff hu).1 hy
  have k' := (Sit.ray_iff hu).1 hy'
  have h2 := (abs_ray hy' hy hu).1 h
  have n : ps u y ≠ 0 := fun h => by rw [h, mul_zero] at k; exact lt_irrefl _ k
  have n' : ps u y' ≠ 0 := fun h => by rw [h, mul_zero] at k'; exact lt_irrefl _ k'
  refine hit_order hc hs h0 h1 ht hr (e.trans (N47_2Fin.exch_real n)) (e'.trans (N47_2Fin.exch_real n')) ?_
  cases s <;> simp only [Side.opp, Side.sign, one_mul] at k k' h2
  · right
    exact ⟨neg_lt_neg ((inv_lt_inv₀ k k').2 h2), neg_neg_of_pos (inv_pos.2 k)⟩
  · left
    have a1 : ps u y < 0 := by linarith
    have a2 : ps u y' < 0 := by linarith
    exact ⟨neg_pos.2 (inv_lt_zero.2 a1), neg_lt_neg ((inv_lt_inv_of_neg a2 a1).2 (by linarith))⟩

theorem ps_back (hu : u ∈ H) {α : ℝ} (h : 2 * u.arg + α ∈ Ioo 0 (2 * π)) : ps u (sh u (2 * u.arg + α)) = α := (ps_eq hu h rfl).symm

theorem end_pole {α : ℝ} (h : 2 * u.arg + α = 0 ∨ 2 * u.arg + α = 2 * π) : coverIn u (wp α) = pole := by
  have h1 : cis (2 * u.arg) * Complex.exp (Complex.I * α) = 1 := by
    have h2 : cis (2 * u.arg) * Complex.exp (Complex.I * α) = cis (2 * u.arg + α) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h2]; unfold cis
    rcases h with h | h <;> rw [h]
    · simp
    · push_cast; exact Complex.exp_two_pi_mul_I
  show diskToHalf u (coverDisk u _) = _
  rw [N57_2Fin.cover_wp, h1]
  exact ite_eq_left rfl

namespace Sit

variable (S : Sit d u C D₀)
include S

theorem ban : N56_9Fin.Ban u (geometricBanks d.K d.w u d.g s) := ⟨(S.banks_is.ord.1 s).2.1.trans S.gd.shape.2.1, (S.banks_is.ord.1 s).2.2.trans S.lifted.2.1,
  (N59_2Fin.continuous_diskToHalf u S.hu).comp_continuousOn (S.gd.shape.2.2.2.2.2.1.mono (N47_2Fin.walk_closed s))⟩

theorem bank_half : (geometricBanks d.K d.w u d.g s).trace ⊆ closure half := (N47_2Fin.walk_closed s).trans S.banks_is.sub

theorem bank_miss {x : Sph} (hx : x ∈ (geometricBanks d.K d.w u d.g s).trace) : coverIn u x ≠ pole :=
  S.gd.miss x ((N47_2Fin.pre_of_ordered S.banks_is.ord).back s |>.1 hx)

/-- **The stop is the first designated visit.** -/
theorem outer_stop (s : Side) : ∃ T ∈ Ioo (0:ℝ) 1, ∃ y ∈ s.opp.ray, (geometricBanks d.K d.w u d.g s).run T = wp (ps u y) ∧
    stoppedArm d.K d.w u d.g s = ((geometricBanks d.K d.w u d.g s).part 0 T).map (coverIn u) ∧
      ∀ y' ∈ s.opp.ray, wp (ps u y') ∈ (geometricBanks d.K d.w u d.g s).trace → |y'| ≤ |y| := by
  have hu := S.hu
  have hI := S.banks_is
  have hB := S.ban (s := s)
  have hh := S.bank_half (s := s)
  have hsm := (hI.ord.1 s).1
  set c := geometricBanks d.K d.w u d.g s with hcd
  have hrun := N59_2Fin.continuous_run c
  have hord := fun {t r y y' : ℝ} => bank_order (s := s) (y := y) (y' := y') (t := t) (r := r) hu hsm hh hB.start hB.finish
  -- a visit of the stop set
  obtain ⟨t₀, ht₀, y₀, hy₀, e₀⟩ : ∃ t ∈ Ioo (0:ℝ) 1, ∃ y ∈ s.opp.ray, c.run t = wp (ps u y) := by
    obtain ⟨hb, -, -⟩ := S.gd.stop s
    obtain ⟨hm, hsh, t, ht, hv, hlap, -⟩ := hb
    have h1 : c.run t ∈ N56_9Fin.stopSet d.w s.opp (s.select 0 (-1)) u := by
      refine ⟨?_, ?_⟩
      · rw [← hv, hm.2.2.2.1]; exact ⟨_, ⟨hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩, rfl⟩
      · rw [← hsh]; exact hlap
    obtain ⟨y, hy, -, e⟩ := (stop_iff hu (hh ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)).1 h1
    exact ⟨t, ht, y, hy, e⟩
  have ht₀I : t₀ ∈ I := ⟨ht₀.1.le, ht₀.2.le⟩
  -- the places which are farther
  set J : Set ℝ := {α | s.opp.sign * ps u y₀ ≤ s.opp.sign * α ∧ 2 * u.arg + α ∈ Icc 0 (2 * π)} with hJ
  have hJc : IsCompact J := by
    have h1 : IsClosed J := (isClosed_le (f := fun _ : ℝ => s.opp.sign * ps u y₀) (g := fun α : ℝ => s.opp.sign * α) continuous_const (by fun_prop)).inter
      (isClosed_Icc.preimage (f := fun α : ℝ => 2 * u.arg + α) (by fun_prop))
    exact Metric.isCompact_of_isClosed_isBounded h1 ((isBounded_Icc (-(2 * u.arg)) (2 * π - 2 * u.arg)).subset fun α hα =>
      ⟨by linarith [hα.2.1], by linarith [hα.2.2]⟩)
  have hW : IsClosed ((fun α : ℝ => wp α) '' J) := (hJc.image (N57_2Fin.wp_cont.comp Complex.continuous_ofReal)).isClosed
  set Q : Set ℝ := Icc 0 t₀ ∩ c.run ⁻¹' ((fun α : ℝ => wp α) '' J) with hQ
  have hQc : IsClosed Q := isClosed_Icc.inter (hW.preimage hrun)
  have hpsJ : ∀ y ∈ s.opp.ray, |y₀| ≤ |y| → ps u y ∈ J := fun y hy h => by
    refine ⟨not_lt.1 fun h1 => not_lt.2 h ((abs_ray hy hy₀ hu).2 h1), ?_⟩
    exact ⟨(ps_spec hu y).1.1.le, (ps_spec hu y).1.2.le⟩
  have hdQ : ∀ t ∈ I, ∀ y ∈ s.opp.ray, c.run t = wp (ps u y) → t ≤ t₀ → t ∈ Q := fun t ht y hy e h => by
    refine ⟨⟨ht.1, h⟩, ps u y, hpsJ y hy (not_lt.1 fun h1 => ?_), e.symm⟩
    exact absurd (hord ht₀I ht hy₀ hy e₀ e h1) (not_lt.2 h)
  have hQn : Q.Nonempty := ⟨t₀, hdQ t₀ ht₀I y₀ hy₀ e₀ le_rfl⟩
  have hQb : BddBelow Q := ⟨0, fun t ht => ht.1.1⟩
  obtain ⟨⟨hT0, hTt⟩, α, hαJ, hα⟩ := hQc.csInf_mem hQn hQb
  set T := sInf Q with hTd
  simp only at hα
  have hT1 : T < 1 := hTt.trans_lt ht₀.2
  have hTI : T ∈ I := ⟨hT0, hT1.le⟩
  have hT0' : 0 < T := lt_of_le_of_ne hT0 fun h => by
    rw [← h, show c.run 0 = pt 0 from hB.start] at hα; exact N57_2Fin.wp_ne _ hα
  have hαI : 2 * u.arg + α ∈ Ioo 0 (2 * π) := by
    have h1 : ¬ (2 * u.arg + α = 0 ∨ 2 * u.arg + α = 2 * π) := fun h => S.bank_miss (s := s) ⟨T, hTI, rfl⟩ (hα ▸ end_pole h)
    push Not at h1
    exact ⟨lt_of_le_of_ne hαJ.2.1 h1.1.symm, lt_of_le_of_ne hαJ.2.2 h1.2⟩
  have hαp := (ps_back hu hαI).symm
  set y := sh u (2 * u.arg + α) with hyd
  have hσα : 0 < s.opp.sign * α := ((ray_iff hu).1 hy₀).trans_le hαJ.1
  have hy : y ∈ s.opp.ray := (ray_iff hu).2 (hαp ▸ hσα)
  have hy0 : y ≠ 0 := fun h => by rw [h, ps_zero hu] at hαp; rw [hαp, mul_zero] at hσα; exact lt_irrefl _ hσα
  have eT : c.run T = wp (ps u y) := by rw [← hαp]; exact hα.symm
  have hmin : ∀ t ∈ I, ∀ y ∈ s.opp.ray, c.run t = wp (ps u y) → T ≤ t := fun t ht y hy e => by
    rcases le_total t t₀ with h | h
    · exact csInf_le hQb (hdQ t ht y hy e h)
    · exact hTt.trans h
  -- before this visit the bank is in the open half-plane
  have hbef : ∃ a ∈ Ico (0:ℝ) T, ∀ r ∈ Ioo a T, c.run r ∈ half := by
    have h1 : ContinuousAt (fun t => wc (c.run t)) T := ContinuousAt.comp (g := wc) (N59_2Fin.continuousAt_wc (by rw [eT]; exact N57_2Fin.wp_ne _)) hrun.continuousAt
    have h2 : wc (c.run T) = α := by rw [← hα, N57_2Fin.wc_wp]
    have hO : IsOpen {w : ℂ | 2 * u.arg + w.re ∈ Ioo 0 (2 * π) ∧ 0 < s.opp.sign * w.re} :=
      (isOpen_Ioo.preimage (f := fun w : ℂ => 2 * u.arg + w.re) (continuous_const.add Complex.continuous_re)).inter
        (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))
    have h3 := h1.eventually_mem (hO.mem_nhds (by show _ ∧ _; rw [h2, Complex.ofReal_re]; exact ⟨hαI, hσα⟩))
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨max 0 (T - ε), ⟨le_max_left _ _, max_lt hT0' (by linarith)⟩, fun r hr => ?_⟩
    have hr1 : T - ε < r := (le_max_right _ _).trans_lt hr.1
    have hrI : r ∈ I := ⟨((le_max_left _ _).trans_lt hr.1).le, hr.2.le.trans hT1.le⟩
    by_contra hn
    have h5 := h4 (show dist r T < ε by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2])
    have hne : c.run r ≠ pt 0 := fun h => by
      have := hsm hrI (show (0:ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩) (h.trans hB.start.symm)
      exact absurd ((le_max_left _ _).trans_lt hr.1) (by rw [this]; exact lt_irrefl _)
    have h6 := N57_2Fin.real_of (hh ⟨r, hrI, rfl⟩) hn hne
    have h7 : wc (c.run r) = ((wc (c.run r)).re : ℝ) := Complex.ext (by simp) (by simp [h6])
    have h8 : c.run r = wp ((wc (c.run r)).re : ℝ) := by rw [← h7]; exact (N57_2Fin.wp_wc hne).symm
    have h9 := (ps_back hu h5.1).symm
    refine absurd (hmin r hrI (sh u (2 * u.arg + (wc (c.run r)).re)) ((ray_iff hu).2 (h9 ▸ h5.2)) (by rw [← h9]; exact h8)) (not_le.2 hr.2)
  have hmk := S.gd.mark s T ⟨hT0', hT1⟩ hbef y hy0 (by rw [← hcd, eT]; exact ps_cover hu y)
  have hst : c.run T ∈ N56_9Fin.stopSet d.w s.opp (s.select 0 (-1)) u := (stop_iff hu (hh ⟨T, hTI, rfl⟩)).2 ⟨y, hy, hmk, eT⟩
  refine ⟨T, ⟨hT0', hT1⟩, y, hy, eT, (N67_1Fin.stop_of_first hu hB hsm ⟨hT0', hT1⟩ hst fun t ht h => ?_).2, ?_⟩
  · have htI : t ∈ I := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨y', hy', -, e'⟩ := (stop_iff hu (hh ⟨t, htI, rfl⟩)).1 h
    exact hmin t htI y' hy' e'
  · rintro y' hy' ⟨t, ht, e'⟩
    by_contra hn
    exact absurd (hmin t ht y' hy' e') (not_le.2 (hord ht hTI hy' hy e' eT (not_le.1 hn)))

end Sit

end IGBlueprint.Lib.N68_1Fin
