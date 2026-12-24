import IGBlueprint.Lib.N11_4RchJor

/-! # Node 11.4, the banks of the alternative chord: two points of the line with one value

`loop`: `N11_4Rch.crosscut` for an arc which is one point. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint
namespace Lib.N11_4Tgn
open Lib.N11_4Rch
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve

/-- **A loop separates.** Two points of the line with the same value (the proof of `N11_4Rch.crosscut`, with the point in place of the arc). -/
theorem loop {ψ : SphereMap} {V : Region} (hψ : Extended ψ half V) (hV : pole ∉ V) {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {p : ℂ} (h0 : ψ (realPt a) = pt p) (h1 : ψ (realPt c) = pt p) (hoff : pt p ∉ V) {N : Set Sph} (hN : IsPreconnected N) (hNV : Disjoint N V)
    (hNp : pt p ∉ N) (hb : ψ (realPt b) ∈ N) (hd : ψ pole ∈ N) : False := by
  set m : ℝ := (a + c) / 2 with hm
  set ρ : ℝ := (c - a) / 2 with hρd
  have hρ : 0 < ρ := by rw [hρd]; linarith
  have hma : m - ρ = a := by rw [hm, hρd]; ring
  have hmc : m + ρ = c := by rw [hm, hρd]; ring
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hin : ∀ {u : Sph}, u ∈ half → ψ u ∈ V := fun hu => hψ.1.2.2.1.mapsTo hu
  -- the image of the half circle
  set v : ℝ → ℂ := fun t => value (ψ (pt (semi m ρ t))) with hv
  have ends : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (0 : ℝ) 1 ∨ t = 0 ∨ t = 1 := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl h.symm)
    · rcases ht.2.eq_or_lt with k | k
      · exact Or.inr (Or.inr k)
      · exact Or.inl ⟨h, k⟩
  have e0 : ψ (pt (semi m ρ 0)) = pt p := by rw [semi_zero, hma]; exact h0
  have e1 : ψ (pt (semi m ρ 1)) = pt p := by rw [semi_one, hmc]; exact h1
  have hvV : ∀ t ∈ Ioo (0 : ℝ) 1, ψ (pt (semi m ρ t)) ∈ V := fun t ht => hin (pt_half.2 (semi_im hρ ht))
  have hvp : ∀ t ∈ Icc (0 : ℝ) 1, pt (v t) = ψ (pt (semi m ρ t)) := fun t ht => by
    refine N17_2Chart.pt_value ?_
    rcases ends t ht with h | rfl | rfl
    · exact fun e => hV (e ▸ hvV t h)
    · rw [e0]; exact OnePoint.coe_ne_infty _
    · rw [e1]; exact OnePoint.coe_ne_infty _
  have v0 : v 0 = p := OnePoint.coe_injective ((hvp 0 m0).trans e0)
  have v1 : v 1 = p := OnePoint.coe_injective ((hvp 1 m1).trans e1)
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, pt (semi m ρ t) ∈ closure half := fun t ht =>
    StrongMarkov.pt_mem_closure_half' (mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le ht.1) (by nlinarith [ht.2, Real.pi_pos])))
  have hvc : ContinuousOn v (Icc 0 1) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    have h2 : ContinuousOn (fun t => ψ (pt (semi m ρ t))) (Icc 0 1) :=
      hψ.2.comp (pt_cont.comp (semi_cont m ρ)).continuousOn hcl
    exact h2.congr hvp
  have key : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, v s = v t → s = t := fun s hs t ht e => by
    have e2 : ψ (pt (semi m ρ s)) = ψ (pt (semi m ρ t)) := by
      rw [← hvp s (Ioo_subset_Icc_self hs), ← hvp t ht, e]
    rcases ends t ht with h | rfl | rfl
    · have e3 := hψ.1.2.2.1.injOn (pt_half.2 (semi_im hρ hs)) (pt_half.2 (semi_im hρ h)) e2
      exact semi_inj hρ (Ioo_subset_Icc_self hs) ht (OnePoint.coe_injective e3)
    · exact absurd (e2.trans e0 ▸ hvV s hs) hoff
    · exact absurd (e2.trans e1 ▸ hvV s hs) hoff
  -- the two halves of the loop
  have r1 : ∀ t ∈ Icc (0 : ℝ) 1, t / 2 ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have r2 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t / 2 ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have i1 : InjOn (fun t => v (t / 2)) (Icc 0 1) := by
    have k : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → v (s / 2) ≠ v (t / 2) := fun s hs t ht h e => by
      have := key (t / 2) ⟨by linarith [hs.1], by linarith [ht.2]⟩ _ (r1 s hs) e.symm
      linarith
    intro s hs t ht e
    rcases lt_trichotomy s t with h | h | h
    · exact absurd e (k s hs t ht h)
    · exact h
    · exact absurd e.symm (k t ht s hs h)
  have i2 : InjOn (fun t => v (1 - t / 2)) (Icc 0 1) := by
    have k : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → v (1 - s / 2) ≠ v (1 - t / 2) := fun s hs t ht h e => by
      have := key (1 - t / 2) ⟨by linarith [ht.2], by linarith [hs.1]⟩ _ (r2 s hs) e.symm
      linarith
    intro s hs t ht e
    rcases lt_trichotomy s t with h | h | h
    · exact absurd e (k s hs t ht h)
    · exact h
    · exact absurd e.symm (k t ht s hs h)
  have hu : arc (fun t => v (t / 2)) ∪ arc (fun t => v (1 - t / 2)) = arc v := by
    refine Subset.antisymm ?_ ?_
    · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨_, r1 t ht, rfl⟩
      · exact ⟨_, r2 t ht, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      rcases le_total t (1 / 2) with h | h
      · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, by show v (2 * t / 2) = v t; congr 1; ring⟩
      · exact Or.inr ⟨2 * (1 - t), ⟨by linarith [ht.2], by linarith⟩, by show v (1 - 2 * (1 - t) / 2) = v t; congr 1; ring⟩
  have hJ := isJordanCurve_arc_union (u := fun t => v (t / 2)) (v := fun t => v (1 - t / 2)) (a := p) (b := v (1 / 2))
    ⟨hvc.comp (by fun_prop) r1, i1, by show v (0 / 2) = p; rw [zero_div]; exact v0, rfl⟩
    ⟨hvc.comp (by fun_prop) r2, i2, by show v (1 - 0 / 2) = p; rw [zero_div, sub_zero]; exact v1, by show v (1 - 1 / 2) = v (1 / 2); norm_num⟩ (by
    rintro _ ⟨⟨t, ht, rfl⟩, s, hs, e⟩
    have e' : v (1 - s / 2) = v (t / 2) := e
    rcases ht.1.eq_or_lt with h | h
    · left; show v (t / 2) = p; rw [← h, zero_div]; exact v0
    · right
      have := key (t / 2) ⟨by linarith, by linarith [ht.2]⟩ _ (r2 s hs) e'.symm
      show v (t / 2) = v (1 / 2)
      rw [show t = 1 by linarith [ht.2, hs.2]])
  rw [hu] at hJ
  set Γ : Set ℂ := arc v with hΓ
  set E₁ : Set ℂ := {z : ℂ | 0 < z.im ∧ (z.re - m) ^ 2 + z.im ^ 2 < ρ ^ 2} with hE₁
  set E₂ : Set ℂ := {z : ℂ | 0 < z.im ∧ ρ ^ 2 < (z.re - m) ^ 2 + z.im ^ 2} with hE₂
  have hon : ∀ z : ℂ, 0 < z.im → ψ (pt z) ∈ pt '' Γ → (z.re - m) ^ 2 + z.im ^ 2 = ρ ^ 2 := by
    rintro z hz ⟨w, hw, e⟩
    · obtain ⟨t, ht, rfl⟩ := hw
      rw [hvp t ht] at e
      rcases ends t ht with h | rfl | rfl
      · have e3 := OnePoint.coe_injective (hψ.1.2.2.1.injOn (pt_half.2 (semi_im hρ h)) (pt_half.2 hz) e)
        rw [← e3]
        show (m - ρ * _ - m) ^ 2 + (ρ * _) ^ 2 = _
        linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * t)
      · exact absurd (e0.symm.trans e ▸ hin (pt_half.2 hz)) hoff
      · exact absurd (e1.symm.trans e ▸ hin (pt_half.2 hz)) hoff
  have hNΓ : ∀ q ∈ N, q ∉ pt '' Γ := by
    rintro _ hq ⟨w, ⟨t, ht, rfl⟩, rfl⟩
    · rcases ends t ht with h | rfl | rfl
      · exact disjoint_left.1 hNV hq (hvp t ht ▸ hvV t h)
      · exact hNp (v0 ▸ hq)
      · exact hNp (v1 ▸ hq)
  have hψc : ContinuousOn ψ half := hψ.2.mono subset_closure
  have c1 : IsPreconnected (ψ '' (pt '' E₁)) := ((inner_conn m ρ).image _ pt_cont.continuousOn).image _
    (hψc.mono (by rintro _ ⟨z, hz, rfl⟩; exact pt_half.2 hz.1))
  have c2 : IsPreconnected (ψ '' (pt '' E₂)) := ((outer_conn m ρ hρ).image _ pt_cont.continuousOn).image _
    (hψc.mono (by rintro _ ⟨z, hz, rfl⟩; exact pt_half.2 hz.1))
  -- both parts of the half plane are on the side `G` of `N`
  have main : ∀ G G' : Set Sph, IsOpen G → IsOpen G' → Disjoint G G' → (pt '' Γ)ᶜ ⊆ G ∪ G' → Disjoint G' (pt '' Γ) →
      pt '' Γ ⊆ closure G' → N ⊆ G → False := by
    intro G G' oG oG' hd' hcov hG' hcl' hNG
    have side : ∀ E : Set ℂ, IsPreconnected (ψ '' (pt '' E)) → (∀ z ∈ E, 0 < z.im ∧ (z.re - m) ^ 2 + z.im ^ 2 ≠ ρ ^ 2) →
        ∀ u ∈ closure half, u ∈ closure (pt '' E) → ψ u ∈ N → ψ '' (pt '' E) ⊆ G := by
      intro E hE hEm u hu huE huN
      have hmeet : (ψ '' (pt '' E) ∩ G).Nonempty := by
        have h2 : ψ u ∈ closure (ψ '' (pt '' E)) :=
          ((hψ.2 u hu).mono (by rintro _ ⟨z, hz, rfl⟩; exact subset_closure (pt_half.2 (hEm z hz).1))).mem_closure_image huE
        obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 h2 G oG (hNG huN)
        exact ⟨q, hq', hq⟩
      refine hE.subset_left_of_subset_union oG oG' hd' (fun q hq => hcov ?_) hmeet
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hq
      exact fun h => (hEm z hz).2 (hon z (hEm z hz).1 h)
    have s1 : ψ '' (pt '' E₁) ⊆ G := by
      refine side E₁ c1 (fun z hz => ⟨hz.1, hz.2.ne⟩) _ (N2_9.realPt_mem_closure_half b) ?_ hb
      refine mem_closure_of_tendsto (f := fun t : ℝ => pt (⟨b, t⟩ : ℂ)) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
      · have h2 : Continuous fun t : ℝ => (⟨b, t⟩ : ℂ) := by
          have e : (fun t : ℝ => (⟨b, t⟩ : ℂ)) = fun t : ℝ => (b : ℂ) + t * I := by
            ext t; apply Complex.ext <;> simp
          rw [e]; fun_prop
        exact ((pt_cont.comp h2).tendsto' 0 (realPt b) rfl).mono_left nhdsWithin_le_nhds
      · have hbm : (b - m) ^ 2 < ρ ^ 2 := by
          rw [hm, hρd]; nlinarith
        have h3 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (b - m) ^ 2 + t ^ 2 < ρ ^ 2 := by
          have : Continuous fun t : ℝ => (b - m) ^ 2 + t ^ 2 := by fun_prop
          exact this.continuousAt.eventually (gt_mem_nhds (by simpa using hbm))
        filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with t ht ht'
        exact mem_image_of_mem _ ⟨ht', ht⟩
    have s2 : ψ '' (pt '' E₂) ⊆ G := by
      refine side E₂ c2 (fun z hz => ⟨hz.1, hz.2.ne'⟩) _ N4_5.pole_mem_closure_half ?_ hd
      refine mem_closure_of_tendsto (f := fun t : ℝ => pt (⟨m, t⟩ : ℂ)) (b := atTop) ?_ ?_
      · have h1 : Tendsto (fun y : ℝ => (⟨m, y⟩ : ℂ)) atTop (Bornology.cobounded ℂ) := by
          rw [← tendsto_norm_atTop_iff_cobounded]
          refine tendsto_atTop_mono (fun y => ?_) tendsto_id
          exact (le_abs_self y).trans (Complex.abs_im_le_norm (⟨m, y⟩ : ℂ))
        rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
        exact OnePoint.tendsto_coe_infty.comp h1
      · filter_upwards [eventually_gt_atTop ρ] with t ht
        exact mem_image_of_mem _ ⟨hρ.trans ht, by show ρ ^ 2 < (m - m) ^ 2 + t ^ 2; nlinarith⟩
    -- a point of the half circle
    have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have h2 : ψ (pt (semi m ρ (1 / 2))) ∈ closure G' :=
      hcl' ⟨v (1 / 2), mem_image_of_mem _ (Ioo_subset_Icc_self hh), hvp _ (Ioo_subset_Icc_self hh)⟩
    obtain ⟨q, hqV, hqG⟩ := mem_closure_iff.1 h2 V hψ.1.2.1.1 (hvV _ hh)
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hψ.1.2.2.1.surjOn hqV
    rcases lt_trichotomy ((z.re - m) ^ 2 + z.im ^ 2) (ρ ^ 2) with h | h | h
    · exact disjoint_left.1 hd' (s1 (mem_image_of_mem _ (mem_image_of_mem _ ⟨hz, h⟩))) hqG
    · obtain ⟨t, ht, rfl⟩ := semi_surj hρ hz h
      exact disjoint_left.1 hG' hqG ⟨v t, mem_image_of_mem _ ht, hvp t ht⟩
    · exact disjoint_left.1 hd' (s2 (mem_image_of_mem _ (mem_image_of_mem _ ⟨hz, h⟩))) hqG
  -- the two sides on the sphere
  set A : Set Sph := pt '' jordanIn Γ with hA
  set B : Set Sph := (pt '' (jordanIn Γ ∪ Γ))ᶜ with hB
  have oA : IsOpen A := OnePoint.isOpenMap_coe _ (isOpen_jordanIn hJ)
  have hcpt : IsCompact (jordanIn Γ ∪ Γ) := by
    rw [← closure_jordanIn hJ]
    exact (isBounded_jordanIn hJ).isCompact_closure
  have oB : IsOpen B := (hcpt.image pt_cont).isClosed.isOpen_compl
  have dAB : Disjoint A B := disjoint_left.2 fun q hq hq' => hq' (image_mono subset_union_left hq)
  have hc1 : (pt '' Γ)ᶜ ⊆ A ∪ B := fun q hq => by
    by_cases h : q ∈ B
    · exact Or.inr h
    · obtain ⟨w, hw | hw, rfl⟩ := not_not.1 h
      · exact Or.inl (mem_image_of_mem _ hw)
      · exact absurd (mem_image_of_mem _ hw) hq
  have dA : Disjoint A (pt '' Γ) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    exact hw.1 (OnePoint.coe_injective e ▸ hw')
  have dB : Disjoint B (pt '' Γ) := disjoint_left.2 fun q hq hq' => hq (image_mono subset_union_right hq')
  have cA : pt '' Γ ⊆ closure A := (image_mono fun p hp => mem_closure_jordanIn hJ hp).trans
    (image_closure_subset_closure_image pt_cont)
  have cB : pt '' Γ ⊆ closure B := by
    refine ((image_mono fun p hp => mem_closure_jordanOut hJ hp).trans (image_closure_subset_closure_image pt_cont)).trans
      (closure_mono ?_)
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    obtain rfl := OnePoint.coe_injective e
    rcases hw' with h | h
    · exact disjoint_left.1 (disjoint_jordanIn_jordanOut Γ) h hw
    · exact hw.1 h
  by_cases h : (N ∩ A).Nonempty
  · exact main A B oA oB dAB hc1 dB cB (hN.subset_left_of_subset_union oA oB dAB (fun q hq => hc1 (hNΓ q hq)) h)
  · refine main B A oB oA dAB.symm (by rwa [union_comm]) dA cA fun q hq => ?_
    rcases hc1 (hNΓ q hq) with k | k
    · exact absurd ⟨q, hq, k⟩ h
    · exact k

end Lib.N11_4Tgn
end IGBlueprint
