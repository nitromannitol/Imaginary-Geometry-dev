import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue

/-!
The time at which a fixed connected set is cut off from infinity by a growing
curve: before that time the set lies in the outer region, and a point of the
curve on the closure of the set is already on the curve at that time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.G19

theorem loss_time {η : ℝ → ℂ} (hc : Continuous η) (h0 : Tendsto η atBot (𝓝 0))
    {E : ℝ → Set ℂ}
    (hcld : ∀ t, IsClosed (insert 0 (η '' Iic t)))
    (hanti : ∀ t s, t ≤ s → E s ⊆ E t)
    (hmax : ∀ t (C : Set ℂ), IsPreconnected C → C ⊆ (insert 0 (η '' Iic t))ᶜ →
      (C ∩ E t).Nonempty → C ⊆ E t)
    (hfar : ∀ t (r : ℝ), 0 < r → insert 0 (η '' Iic t) ⊆ closedBall (0:ℂ) r →
      ∀ w : ℂ, r < ‖w‖ → w ∈ E t)
    (hcl : ∀ t s, t ≤ s → η s ∈ closure (E t))
    {W : Set ℂ} (hW : IsPreconnected W) (hne : W.Nonempty) {u : ℝ}
    (hWu : W ⊆ (insert 0 (η '' Iic u))ᶜ) :
    ∃ T ≤ u, (∀ t < T, W ⊆ E t) ∧
      closure W ∩ insert 0 (η '' Iic u) ⊆ insert 0 (η '' Iic T) := by
  have hmono : ∀ t s : ℝ, t ≤ s → insert 0 (η '' Iic t) ⊆ insert 0 (η '' Iic s) :=
    fun t s h => insert_subset_insert (image_mono (Iic_subset_Iic.2 h))
  have hWt : ∀ t ≤ u, W ⊆ (insert 0 (η '' Iic t))ᶜ := fun t ht =>
    hWu.trans (compl_subset_compl.2 (hmono t u ht))
  set S : Set ℝ := {t | t ≤ u ∧ W ⊆ E t} with hS
  have hbdd : BddAbove S := ⟨u, fun t ht => ht.1⟩
  have hSne : S.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    have hw0 : w ≠ 0 := fun h => hWu hw (h ▸ mem_insert _ _)
    have hr : 0 < ‖w‖ / 2 := half_pos (norm_pos_iff.2 hw0)
    obtain ⟨b, hb⟩ := eventually_atBot.1 (h0.eventually (closedBall_mem_nhds (0:ℂ) hr))
    have htr : insert 0 (η '' Iic (min b u)) ⊆ closedBall (0:ℂ) (‖w‖ / 2) := by
      apply insert_subset (mem_closedBall_self hr.le)
      rintro _ ⟨t, ht, rfl⟩
      exact hb t (le_trans ht (min_le_left _ _))
    have hwE := hfar (min b u) _ hr htr w (half_lt_self (norm_pos_iff.2 hw0))
    exact ⟨min b u, min_le_right _ _,
      hmax _ W hW (hWt _ (min_le_right _ _)) ⟨w, hw, hwE⟩⟩
  refine ⟨sSup S, csSup_le hSne fun t ht => ht.1, fun t ht => ?_, ?_⟩
  · obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hSne ht
    obtain ⟨w, hw⟩ := hne
    exact hmax t W hW (hWt t (hts.le.trans hs.1)) ⟨w, hw, hanti t s hts.le (hs.2 hw)⟩
  · rintro q ⟨hqW, hq⟩
    by_cases hq0 : q = 0
    · exact hq0 ▸ mem_insert _ _
    obtain ⟨s, hsu, rfl⟩ := (mem_insert_iff.1 hq).resolve_left hq0
    refine mem_insert_of_mem _ ?_
    by_cases hsT : s ≤ sSup S
    · exact ⟨s, hsT, rfl⟩
    push Not at hsT
    have hin : ∀ t ∈ Ioo (sSup S) s, η s ∈ η '' Iic t := by
      intro t ht
      refine (mem_insert_iff.1 ?_).resolve_left hq0
      by_contra hnot
      have htu : t ≤ u := ht.2.le.trans hsu
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hcld t).isOpen_compl _ hnot
      have hpc : IsPreconnected (ball (η s) δ) := (convex_ball _ _).isPreconnected
      obtain ⟨v, hv, hvd⟩ := Metric.mem_closure_iff.1 (hcl t s ht.2.le) δ hδ
      have hsub : ball (η s) δ ⊆ E t :=
        hmax t _ hpc hball ⟨v, mem_ball'.2 hvd, hv⟩
      obtain ⟨x, hx, hxd⟩ := Metric.mem_closure_iff.1 hqW δ hδ
      have hWE : W ⊆ E t := hmax t W hW (hWt t htu) ⟨x, hx, hsub (mem_ball'.2 hxd)⟩
      exact absurd (le_csSup hbdd ⟨htu, hWE⟩) (not_le.2 ht.1)
    set A : Set ℝ := η ⁻¹' {η s} with hA
    have hAc : IsClosed A := isClosed_singleton.preimage hc
    have hAb : BddBelow A := by
      obtain ⟨b, hb⟩ := eventually_atBot.1
        (h0.eventually (isOpen_compl_singleton.mem_nhds (Ne.symm hq0)))
      refine ⟨b, fun r hr => ?_⟩
      by_contra h
      exact hb r (not_le.1 h).le hr
    have hmem : sInf A ∈ A := hAc.csInf_mem ⟨s, rfl⟩ hAb
    refine ⟨sInf A, ?_, hmem⟩
    show sInf A ≤ sSup S
    by_contra h
    push Not at h
    obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min h hsT)
    obtain ⟨r, hr, hre⟩ := hin t ⟨ht1, ht2.trans_le (min_le_right _ _)⟩
    have h1 : sInf A ≤ r := csInf_le hAb hre
    exact absurd (h1.trans hr) (not_le.2 (ht2.trans_le (min_le_left _ _)))

end IGBlueprint.Lib.G19
