import IGBlueprint.Lib.N21_3FinCanon
import IGBlueprint.Lib.N22_1FinPath

/-!
# Node 26.1: the passive separator of a stopped driver is unique

Two passive separators of one driver on `(-∞, T]` agree (`passive_unique`). While one cut is below
the other, the weighted distance does not increase: each cut is a limit of images of old points on
its own side of the interval between them, and the distance of two old points contracts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin

/-- the ray with another separator -/
def withX (e : PlaneRay) (X : ℝ → ℝ) : PlaneRay := ⟨e.U, X, e.η⟩

theorem oldPoint_withX (e : PlaneRay) (X : ℝ → ℝ) (s t x y : ℝ) :
    (withX e X).oldPoint s t x y ↔ e.oldPoint s t x y := Iff.rfl

/-- Images of two old points approach each other. -/
theorem old_contract {e : PlaneRay} (hU : Continuous e.U) {s t x y x' y' : ℝ} (hst : s ≤ t)
    (h : e.oldPoint s t x y) (h' : e.oldPoint s t x' y') :
    Real.exp (t / 2) * (y' - y) ≤ max 0 (Real.exp (s / 2) * (x' - x)) := by
  obtain ⟨Z, hZ, hZc, hZs, hZt, -, -⟩ := N21_3Fin.WP_of_old hU hst h
  obtain ⟨Z', hZ', hZc', hZs', hZt', -, -⟩ := N21_3Fin.WP_of_old hU hst h'
  have := N21_3Fin.WP.le hst hZ hZ' hZc hZc'
  rw [hZs, hZt, hZs', hZt'] at this
  have e1 : ∀ a b : ℝ, 2 * π - a - (2 * π - b) = b - a := fun a b => by ring
  rwa [e1, e1] at this

section Side

variable {e : PlaneRay} {T : ℝ} (hU : Continuous e.U) (hp : e.passiveTo T)
include hU hp

/-- Soon after `s` the cut is a limit of images of old points at or above it. -/
theorem cut_upper {s : ℝ} (h0 : 0 ≤ e.cut s) (h1 : e.cut s < 2 * π) :
    ∀ᶠ t in 𝓝[>] s, t ≤ T → e.cut t ∈ closure {y | ∃ x, e.cut s ≤ x ∧ e.oldPoint s t x y} := by
  rcases h0.eq_or_lt with h0 | h0
  · obtain ⟨δ, hδ, hold⟩ := N22_1Fin.old_near hU (ε := π / 5) (by positivity)
      (by linarith [Real.pi_pos]) s
    filter_upwards [Ioo_mem_nhdsGT (show s < s + δ by linarith)] with t ht htT
    have hst := ht.1
    have h := ((hold s ⟨by linarith, by linarith⟩ t ⟨by linarith, ht.2.le⟩ hst.le).1 π
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).1
    refine closure_mono ?_ (hp.2 s t hst htT ⟨_, _, h⟩).1
    rintro y ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    rw [← h0]
    exact (N21_3Fin.WP_of_old hU hst.le hx).choose_spec.2.2.2.2.1.le
  · set c := e.cut s
    set ε := min (c / 2) (min ((2 * π - c) / 2) (π / 5)) with hε
    have hε0 : 0 < ε := by
      have := Real.pi_pos
      refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have e1 : ε ≤ c / 2 := min_le_left _ _
    have e2 : ε ≤ (2 * π - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have e3 : ε ≤ π / 5 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨δ, hδ, hold⟩ := N22_1Fin.old_near hU (ε := ε) hε0 (by linarith [Real.pi_pos]) s
    filter_upwards [Ioo_mem_nhdsGT (show s < s + δ by linarith)] with t ht htT
    have hst := ht.1
    have h := ((hold s ⟨by linarith, by linarith⟩ t ⟨by linarith, ht.2.le⟩ hst.le).1 c
        ⟨by linarith, by linarith⟩).1
    have h2 := (hp.2 s t hst htT ⟨_, _, h⟩).2 _ h
    rw [h2]
    exact subset_closure ⟨c, le_rfl, h⟩

/-- Soon after `s` the cut is a limit of images of old points at or below it. -/
theorem cut_lower {s : ℝ} (h0 : 0 < e.cut s) (h1 : e.cut s ≤ 2 * π) :
    ∀ᶠ t in 𝓝[>] s, t ≤ T → e.cut t ∈ closure {y | ∃ x, x ≤ e.cut s ∧ e.oldPoint s t x y} := by
  rcases h1.eq_or_lt with h1 | h1
  · obtain ⟨δ, hδ, hold⟩ := N22_1Fin.old_near hU (ε := π / 5) (by positivity)
      (by linarith [Real.pi_pos]) s
    filter_upwards [Ioo_mem_nhdsGT (show s < s + δ by linarith)] with t ht htT
    have hst := ht.1
    have h := ((hold s ⟨by linarith, by linarith⟩ t ⟨by linarith, ht.2.le⟩ hst.le).1 π
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).1
    refine closure_mono ?_ (hp.2 s t hst htT ⟨_, _, h⟩).1
    rintro y ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    rw [h1]
    obtain ⟨g, g1, -, g3⟩ := hx
    have := (g3 s ⟨le_rfl, hst.le⟩).1.2
    rw [fullTurn_eq, g1] at this
    exact this.le
  · set c := e.cut s
    set ε := min (c / 2) (min ((2 * π - c) / 2) (π / 5)) with hε
    have hε0 : 0 < ε := by
      have := Real.pi_pos
      refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have e1 : ε ≤ c / 2 := min_le_left _ _
    have e2 : ε ≤ (2 * π - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have e3 : ε ≤ π / 5 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨δ, hδ, hold⟩ := N22_1Fin.old_near hU (ε := ε) hε0 (by linarith [Real.pi_pos]) s
    filter_upwards [Ioo_mem_nhdsGT (show s < s + δ by linarith)] with t ht htT
    have hst := ht.1
    have h := ((hold s ⟨by linarith, by linarith⟩ t ⟨by linarith, ht.2.le⟩ hst.le).1 c
        ⟨by linarith, by linarith⟩).1
    have h2 := (hp.2 s t hst htT ⟨_, _, h⟩).2 _ h
    rw [h2]
    exact subset_closure ⟨c, le_rfl, h⟩

end Side

section Two

variable {e : PlaneRay} {Y : ℝ → ℝ} {T : ℝ} (hU : Continuous e.U)
  (hX : ∀ t ≤ T, e.X t ∈ Icc 0 fullTurn) (hY : ∀ t ≤ T, Y t ∈ Icc 0 fullTurn)
  (hp : e.passiveTo T) (hq : (withX e Y).passiveTo T)
include hU hX hY hp hq

theorem two_step {s : ℝ} (hsT : s ≤ T) (hs : 0 < e.X s - Y s) : ∀ᶠ t in 𝓝[>] s, t ≤ T →
    Real.exp (t / 2) * (e.X t - Y t) ≤ Real.exp (s / 2) * (e.X s - Y s) := by
  have hXs := cut_mem hX hsT
  have hYs := cut_mem (e := withX e Y) hY hsT
  have hc : (withX e Y).cut s - e.cut s = e.X s - Y s := by
    simp only [PlaneRay.cut, withX]; ring
  have h1 := cut_upper hU hp hXs.1 (by linarith [hYs.2])
  have h2 := cut_lower (e := withX e Y) hU hq (by linarith [hXs.1]) hYs.2
  filter_upwards [h1, h2, self_mem_nhdsWithin] with t h1 h2 hst htT
  have hst : s < t := hst
  have e1 := h1 htT
  have e2 := h2 htT
  have key : ∀ y ∈ closure {y | ∃ x, e.cut s ≤ x ∧ e.oldPoint s t x y},
      ∀ y' ∈ closure {y | ∃ x, x ≤ (withX e Y).cut s ∧ (withX e Y).oldPoint s t x y},
      Real.exp (t / 2) * (y' - y) ≤ Real.exp (s / 2) * (e.X s - Y s) := by
    have h0 : 0 ≤ Real.exp (s / 2) * (e.X s - Y s) := (mul_pos (Real.exp_pos _) hs).le
    intro y hy
    refine closure_minimal (t := {y' | Real.exp (t / 2) * (y' - y) ≤
      Real.exp (s / 2) * (e.X s - Y s)}) ?_ (isClosed_le (by fun_prop) continuous_const)
    rintro y' ⟨x', hx', ho'⟩
    refine closure_minimal (t := {y | Real.exp (t / 2) * (y' - y) ≤
      Real.exp (s / 2) * (e.X s - Y s)}) ?_ (isClosed_le (by fun_prop) continuous_const) hy
    rintro y ⟨x, hx, ho⟩
    refine (old_contract hU hst.le ho ho').trans (max_le h0 ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have := key _ e1 _ e2
  have hc' : (withX e Y).cut t - e.cut t = e.X t - Y t := by
    simp only [PlaneRay.cut, withX]; ring
  rwa [hc'] at this

theorem two_le {t0 : ℝ} (h0T : t0 ≤ T) : e.X t0 ≤ Y t0 := by
  have hXc : ContinuousOn e.X (Iic T) := continuousOn_X hU hX hp.1
  have hYc : ContinuousOn Y (Iic T) := continuousOn_X (e := withX e Y) hU hY hq.1
  by_contra hcon
  have h0 : 0 < e.X t0 - Y t0 := by linarith [not_le.1 hcon]
  let h : ℝ → ℝ := fun t => Real.exp (t / 2) * (e.X t - Y t)
  have hh : ContinuousOn h (Iic t0) :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (t / 2)).continuousOn.mul
      ((hXc.sub hYc).mono (Iic_subset_Iic.2 h0T))
  have hh0 : 0 < h t0 := mul_pos (Real.exp_pos _) h0
  have key : ∀ s ≤ t0, (∀ v ∈ Icc s t0, 0 < e.X v - Y v) → h t0 ≤ h s := fun s hs hpos => by
    have hcl : IsClosed ({v | h v ≤ h s} ∩ Icc s t0) := by
      have := (hh.mono (Icc_subset_Iic_self (a := s))).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Iic (a := h s))
      rwa [inter_comm] at this
    have hsub := hcl.Icc_subset_of_forall_mem_nhdsWithin (show h s ≤ h s from le_rfl)
      fun v hv => by
        have h1 := two_step hU hX hY hp hq (hv.2.2.le.trans h0T) (hpos v ⟨hv.2.1, hv.2.2.le⟩)
        filter_upwards [h1, Ioo_mem_nhdsGT hv.2.2] with t ht htt
        exact le_trans (ht (htt.2.le.trans h0T)) hv.1
    exact hsub ⟨hs, le_rfl⟩
  by_cases hex : ∃ v ≤ t0, e.X v - Y v ≤ 0
  · set K : Set ℝ := {v | v ≤ t0 ∧ e.X v - Y v ≤ 0}
    have hKc : IsClosed K :=
      ((hXc.sub hYc).mono (Iic_subset_Iic.2 h0T)).preimage_isClosed_of_isClosed isClosed_Iic
        (isClosed_Iic (a := (0 : ℝ)))
    have hKb : BddAbove K := ⟨t0, fun v hv => hv.1⟩
    have hu : sSup K ∈ K := hKc.csSup_mem hex hKb
    have hlt : sSup K < t0 := lt_of_le_of_ne hu.1 fun he => by
      have := hu.2; rw [he] at this; linarith
    have hlim : Tendsto h (𝓝[>] sSup K) (𝓝 (h (sSup K))) :=
      ((hh.continuousAt (Iic_mem_nhds hlt)).tendsto).mono_left nhdsWithin_le_nhds
    have h1 : h t0 ≤ h (sSup K) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
      refine key s hs.2.le fun v hv => ?_
      by_contra hc
      exact absurd (le_csSup hKb ⟨hv.2, not_lt.1 hc⟩) (not_le.2 (hs.1.trans_le hv.1))
    have h2 : h (sSup K) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hu.2
    linarith
  · push Not at hex
    have h1 : ∀ s ≤ t0, h t0 ≤ Real.exp (s / 2) * (2 * π) := fun s hs =>
      (key s hs fun v hv => hex v hv.2).trans (mul_le_mul_of_nonneg_left (by
        have a := (hX s (hs.trans h0T)).2
        rw [fullTurn_eq] at a
        linarith [(hY s (hs.trans h0T)).1]) (Real.exp_pos _).le)
    have h2 : Tendsto (fun s : ℝ => Real.exp (s / 2) * (2 * π)) atBot (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_id.atBot_div_const (show (0 : ℝ) < 2 by norm_num))).mul_const (2 * π)
      simpa using this
    have h3 : h t0 ≤ 0 := ge_of_tendsto h2 (by
      filter_upwards [Iic_mem_atBot t0] with s hs
      exact h1 s hs)
    linarith

/-- **Two passive separators of one driver agree.** -/
theorem passive_unique {t : ℝ} (ht : t ≤ T) : e.X t = Y t :=
  le_antisymm (two_le hU hX hY hp hq ht) (two_le (e := withX e Y) (Y := e.X) hU hY hX hq hp ht)

end Two

end IGBlueprint.Lib.N26_1Fin
