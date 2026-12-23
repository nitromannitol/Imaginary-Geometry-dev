import IGBlueprint.Lib.N32_2FinGap
import IGBlueprint.Lib.N36_2FinWidSwp

/-!
# Node 36.2, step `RealizeStep`: two rays from near seeds

`sep_here`: near a simple point of a ray, off the ray of another seed and before the merger, there is a seed between the two seeds in the
order. `joined_pair`: so both rays are, before their merger, in the part of the contour between the two seeds. `near_pair`: the rays from the seeds
close to a given seed merge with its ray close to it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N31_7Fin (Fork tr Sim Nb exists_nb opp_ports same_port joined_of_fork tr_closed)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {a b : ℂ} {c : Contour} {T : ℂ → ℝ}

/-- **A seed between two seeds**, near a simple point of the first ray off the second one. -/
theorem sep_here (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (hF : Fork (pth e a) (pth e)) (ha : a ∈ S) (hb : b ∈ S)
    {t : ℝ} (hsim : Sim (pth e a) t) (hoff : pth e a t ∉ tr (pth e b) b) {O : Set ℂ} (hO : O ∈ 𝓝 (pth e a t)) :
    ∃ z ∈ S, z ∈ O ∧ ((Lt e a z ∧ Lt e z b) ∨ (Lt e b z ∧ Lt e z a)) := by
  have hra := W.ridge ha
  set p := pth e a t with hp
  obtain ⟨f, hf⟩ := exists_flat (hra.arc t)
  have hpa : 0 < dist p a := dist_pos.2 (pth_ne W ha t)
  have hpb : 0 < dist p b := dist_pos.2 fun h => hoff (h ▸ mem_insert _ _)
  have hO' : O ∩ (ball p (dist p a) ∩ ball p (dist p b)) ∩ (tr (pth e b) b)ᶜ ∈ 𝓝 p :=
    inter_mem (inter_mem hO (inter_mem (ball_mem_nhds _ hpa) (ball_mem_nhds _ hpb)))
      ((tr_closed (W.ridge hb)).isOpen_compl.mem_nhds hoff)
  obtain ⟨N, hN, hNO⟩ := exists_nb hsim hf hO'
  have hNa : N ⊆ ball p (dist p a) := fun w hw => (hNO hw).1.2.1
  have hNb : N ⊆ ball p (dist p b) := fun w hw => (hNO hw).1.2.2
  have hN3 : ∀ w ∈ N, w ∉ tr (pth e b) b := fun w hw => (hNO hw).2
  obtain ⟨u, hu, huN, hus, mu⟩ := hF t hsim f hf N (hN.opn.mem_nhds hN.mem) .right
  obtain ⟨u', hu', huN', hus', mu'⟩ := hF t hsim f hf N (hN.opn.mem_nhds hN.mem) .left
  have huS := hS hu
  have huS' := hS hu'
  have hJ : Joined (pth e u) (pth e u') N := joined_of_fork hN (W.ridge huS) mu mu' (W.ridge huS')
  have far : ∀ {v w : ℂ}, v ∈ ball p (dist p w) → v ≠ w := fun {v w} hv h => by
    rw [h, mem_ball, dist_comm] at hv; exact lt_irrefl _ hv
  have ux : u ≠ a := far (hNa huN)
  have ux' : u' ≠ a := far (hNa huN')
  have uy : u ≠ b := far (hNb huN)
  have uy' : u' ≠ b := far (hNb huN')
  have key1 : Lt e u a ∧ Lt e a u' := by
    obtain ⟨i1, i2⟩ := opp_ports (W.hub ha) hN hNa (W.arm huS ha ux) (W.arm huS' ha ux') ⟨huN, hus⟩ ⟨huN', hus'⟩ mu mu'
    exact ⟨⟨ux, i1⟩, (antiStep k e e' S W a ha u' huS' ux'.symm).2 fun h => (idx_one W huS' ha ux' 0).1 i2 h.2⟩
  have key2 : Lt e u b ↔ Lt e u' b := by
    have hoffy : ∀ r, pos (e b) b r ∉ N := fun r hr => hN3 _ hr (Or.inr ⟨r, rfl⟩)
    obtain ⟨i, hi, hi1⟩ := idx_unique W huS hb uy 0
    obtain ⟨j, hj, hj1⟩ := idx_unique W huS' hb uy' 0
    have hij := same_port (W.hub hb) hN.opn hN.conn hN.mem hNb hoffy
      (W.arm huS hb uy) (W.arm huS' hb uy') huN huN' hJ hi hj
    subst hij
    exact ⟨fun h => ⟨uy', (hi1 0 h.2) ▸ hj⟩, fun h => ⟨uy, (hj1 0 h.2) ▸ hi⟩⟩
  by_cases h : Lt e u b
  · exact ⟨u', huS', (hNO huN').1.1, Or.inl ⟨key1.2, key2.1 h⟩⟩
  · exact ⟨u, huS, (hNO huN).1.1, Or.inr ⟨(antiStep k e e' S W b hb u huS uy.symm).2 h, key1.1⟩⟩

/-- **Before the merger the ray is in the part of the contour between the seeds.** -/
theorem ray_between (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (hF : Fork (pth e a) (pth e)) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) {B : Set ℂ} (hB : IsClosed B) (hz : ∀ z ∈ S, (Lt e a z ∧ Lt e z b) ∨ (Lt e b z ∧ Lt e z a) → z ∈ B) {s₀ : ℝ}
    (h : ∀ s t, Mat (pth e a) (pth e b) s t → s₀ ≤ s) : ∀ r ≤ s₀, pth e a r ∈ B := by
  have h1 : Iio s₀ ⊆ pth e a ⁻¹' B := fun r hr => by
    refine (hB.preimage (W.ridge ha).cont).closure_eq ▸ Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨t, ht, hsim, hoff⟩ := time_off W ha hb hab (p₀ := r) (q₀ := min s₀ (r + ε)) (lt_min hr (by linarith))
      fun s t h' => (min_le_left _ _).trans (h s t h')
    refine ⟨t, ?_, ?_⟩
    · by_contra hn
      obtain ⟨z, hzS, hzO, hz'⟩ := sep_here W hS hF ha hb hsim hoff (hB.isOpen_compl.mem_nhds hn)
      exact hzO (hz z hzS hz')
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2.trans_le (min_le_right _ _)]
  intro r hr
  exact closure_minimal h1 (hB.preimage (W.ridge ha).cont) (by rw [closure_Iio]; exact hr)

/-- **Two rays are joined in the part of the contour between their seeds.** -/
theorem joined_pair (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (hF : ∀ v ∈ S, Fork (pth e v) (pth e)) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) {B : Set ℂ} (hB : IsClosed B) (hz : ∀ z ∈ S, (Lt e a z ∧ Lt e z b) ∨ (Lt e b z ∧ Lt e z a) → z ∈ B) :
    Joined (pth e a) (pth e b) B := by
  obtain ⟨s, t, hm, hl⟩ := least W ha hb hab
  exact ⟨s, t, hm, ray_between W hS (hF a ha) ha hb hab hB hz fun s' t' h => (hl s' t' h).1,
    ray_between W hS (hF b hb) hb ha hab.symm hB (fun z hzS h => hz z hzS h.symm) fun s' t' h => (hl t' s' h.symm).2⟩

/-- **The rays from the seeds close to `a` merge with the rays from `a` close to `a`.** -/
theorem near_pair (W : World k e e' S) (F : Full e e' S c T) (hS : dyadicSeeds ⊤ ⊆ S) (hf : ∀ v ∈ S, Fork (pth e v) (pth e))
    (hf' : ∀ v ∈ S, Fork (pth e' v) (pth e')) (ha : a ∈ S) {O : Set ℂ} (hO : O ∈ 𝓝 a) :
    ∀ᶠ b in 𝓝 a, b ∈ S → b ≠ a → Joined (pth e a) (pth e b) O ∧ Joined (pth e' a) (pth e' b) O := by
  have hc := F.thru.cont
  have hv := F.thru.val a ha
  -- a compact neighbourhood of the time of `a`
  obtain ⟨τ, hτ, h1⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (by rw [hv]; exact hO) : c.η ⁻¹' O ∈ 𝓝 (T a))
  have hn : ∀ᶠ b in 𝓝 a, ∀ t, c.η t = b → |t - T a| < τ := by
    have hcl : IsClosed (c.η '' {t | τ ≤ |t - T a|}) := by
      have hp : IsClosedMap c.η := by
        have hbt : Tendsto c.η (cocompact ℝ) (cocompact ℂ) := by
          have htop : Tendsto c.η atTop (cocompact ℂ) := by
            have := F.area.1.2.2
            rw [← OnePoint.comap_coe_nhds_infty.trans coclosedCompact_eq_cocompact]
            exact tendsto_comap_iff.2 this
          have hbot : Tendsto c.η atBot (cocompact ℂ) := by
            have := F.area.1.2.1
            rw [← OnePoint.comap_coe_nhds_infty.trans coclosedCompact_eq_cocompact]
            exact tendsto_comap_iff.2 this
          rw [cocompact_eq_atBot_atTop]
          exact hbot.sup htop
        exact (isProperMap_iff_tendsto_cocompact.2 ⟨hc, hbt⟩).isClosedMap
      exact hp _ (isClosed_le continuous_const (by fun_prop))
    have ha' : a ∉ c.η '' {t | τ ≤ |t - T a|} := by
      rintro ⟨t, ht, h⟩
      have h2 : τ ≤ |t - T a| := ht
      rw [F.once a ha t h, sub_self, abs_zero] at h2
      linarith
    filter_upwards [hcl.isOpen_compl.mem_nhds ha'] with b hb t ht
    by_contra h2
    exact hb ⟨t, not_lt.1 h2, ht⟩
  filter_upwards [hn] with b hb hbS hba
  have hTb := hb (T b) (F.thru.val b hbS)
  set B := c.η '' uIcc (T a) (T b) with hBd
  have hBO : B ⊆ O := by
    rintro _ ⟨t, ht, rfl⟩
    refine h1 ?_
    rw [mem_ball, Real.dist_eq]
    have h2 : |t - T a| ≤ |T b - T a| := abs_sub_left_of_mem_uIcc ht
    exact h2.trans_lt hTb
  have hBc : IsClosed B := (isCompact_uIcc.image hc).isClosed
  have hz : ∀ z ∈ S, (Lt e a z ∧ Lt e z b) ∨ (Lt e b z ∧ Lt e z a) → z ∈ B := by
    intro z hzS h
    refine ⟨T z, ?_, F.thru.val z hzS⟩
    rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Icc_subset_uIcc ⟨((F.thru.lt a ha z hzS).1 h2).le, ((F.thru.lt z hzS b hbS).1 h3).le⟩
    · exact Icc_subset_uIcc' ⟨((F.thru.lt b hbS z hzS).1 h2).le, ((F.thru.lt z hzS a ha).1 h3).le⟩
  have wid : ∀ {x y : ℝ → ℂ}, Joined x y B → Joined x y O := fun ⟨s, t, h2, h3, h4⟩ =>
    ⟨s, t, h2, fun r hr => hBO (h3 r hr), fun r hr => hBO (h4 r hr)⟩
  refine ⟨wid (joined_pair W hS hf ha hbS hba.symm hBc hz), wid (joined_pair W.swap hS hf' ha hbS hba.symm hBc fun z hzS h => ?_)⟩
  refine hz z hzS ?_
  rw [lt_swap W ha hzS, lt_swap W hzS hbS, lt_swap W hbS hzS, lt_swap W hzS ha] at h
  exact h.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩

end IGBlueprint.Lib.N36_2Fin
