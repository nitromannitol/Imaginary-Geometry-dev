import IGBlueprint.Lib.N11_4RchJor
import IGBlueprint.Lib.N11_4RrdOrd
import IGBlueprint.Lib.N11_4SqfStp

/-! # Node 11.4, the middle of a walk, `EdgeStep`: a loop separates

`loop_sep`: let `ψ` be a chart of a part `V` of the half plane with a continuous boundary. If two points `a < c` of the line go to one point `p`, then no
connected set off `V` and off `p` holds the image of a point between them and the image of the pole. The image of the half circle over `[a, c]` is a Jordan
curve. The proof is the one of `N11_4Rch.crosscut`, without the arc. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rch
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve LQGMetric.JordanMap

theorem loop_fin {ψ : SphereMap} {V : Region} (hB : BijOn ψ half V) (hC : ContinuousOn ψ (closure half)) (hO : IsOpen V) (hV : pole ∉ V) {a b c : ℝ} (hab : a < b)
    (hbc : b < c) {p : ℂ} (h0 : ψ (realPt a) = pt p) (h1 : ψ (realPt c) = pt p) (hoff : pt p ∉ V) {N : Set Sph} (hN : IsPreconnected N) (hNV : Disjoint N V)
    (hNp : pt p ∉ N) (hb : ψ (realPt b) ∈ N) (hd : ψ pole ∈ N) : False := by
  set m : ℝ := (a + c) / 2 with hm
  set ρ : ℝ := (c - a) / 2 with hρd
  have hρ : 0 < ρ := by rw [hρd]; linarith
  have hma : m - ρ = a := by rw [hm, hρd]; ring
  have hmc : m + ρ = c := by rw [hm, hρd]; ring
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hin : ∀ {u : Sph}, u ∈ half → ψ u ∈ V := fun hu => hB.mapsTo hu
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
      hC.comp (pt_cont.comp (semi_cont m ρ)).continuousOn hcl
    exact h2.congr hvp
  have key : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, v s = v t → s = t := fun s hs t ht e => by
    have e2 : ψ (pt (semi m ρ s)) = ψ (pt (semi m ρ t)) := by
      rw [← hvp s (Ioo_subset_Icc_self hs), ← hvp t ht, e]
    rcases ends t ht with h | rfl | rfl
    · have e3 := hB.injOn (pt_half.2 (semi_im hρ hs)) (pt_half.2 (semi_im hρ h)) e2
      exact semi_inj hρ (Ioo_subset_Icc_self hs) ht (OnePoint.coe_injective e3)
    · exact absurd (e2.trans e0 ▸ hvV s hs) hoff
    · exact absurd (e2.trans e1 ▸ hvV s hs) hoff
  set Γ : Set ℂ := v '' Icc 0 1 with hΓ
  have hJ : IsJordanCurve Γ := by
    have two : ∀ q : ℝ → ℝ, Continuous q → InjOn q (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, q t ∈ Icc (0 : ℝ) 1 ∧ (q t = 0 → t = 0) ∧ (q t = 1 → t = 0)) →
        ((∀ t ∈ Icc (0 : ℝ) 1, q t ≠ 0) ∨ ∀ t ∈ Icc (0 : ℝ) 1, q t ≠ 1) → ContinuousOn (v ∘ q) (Icc 0 1) ∧ InjOn (v ∘ q) (Icc 0 1) := by
      intro q hq hi hm hn
      refine ⟨hvc.comp hq.continuousOn fun t ht => (hm t ht).1, fun s hs t ht e => hi hs ht ?_⟩
      rcases ends _ (hm s hs).1 with h | h | h
      · exact key _ h _ (hm t ht).1 e
      · rcases ends _ (hm t ht).1 with k | k | k
        · exact (key _ k _ (hm s hs).1 e.symm).symm
        · rw [h, k]
        · exact hn.elim (fun x => absurd h (x s hs)) fun x => absurd k (x t ht)
      · rcases ends _ (hm t ht).1 with k | k | k
        · exact (key _ k _ (hm s hs).1 e.symm).symm
        · exact hn.elim (fun x => absurd k (x t ht)) fun x => absurd h (x s hs)
        · rw [h, k]
    obtain ⟨c1, i1⟩ := two (fun t => t / 2) (by fun_prop) (fun s _ t _ (e : s / 2 = t / 2) => by linarith)
      (fun t ht => ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun e => by linarith, fun e => by linarith [ht.2]⟩) (.inr fun t ht e => by linarith [ht.2])
    obtain ⟨c2, i2⟩ := two (fun t => 1 - t / 2) (by fun_prop) (fun s _ t _ (e : 1 - s / 2 = 1 - t / 2) => by linarith)
      (fun t ht => ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, fun e => by linarith [ht.2], fun e => by linarith⟩) (.inl fun t ht e => by linarith [ht.2])
    have e : Γ = arc (v ∘ fun t => t / 2) ∪ arc (v ∘ fun t => 1 - t / 2) := by
      ext q
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases le_total t (1 / 2) with h | h
        · exact .inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, congrArg v (by ring)⟩
        · exact .inr ⟨2 * (1 - t), ⟨by linarith [ht.2], by linarith⟩, congrArg v (by ring)⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨_, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
        · exact ⟨_, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    rw [e]
    refine isJordanCurve_arc_union (a := p) (b := v (1 / 2)) ⟨c1, i1, (congrArg v (by norm_num)).trans v0, congrArg v (by norm_num)⟩
      ⟨c2, i2, (congrArg v (by norm_num)).trans v1, congrArg v (by norm_num)⟩ ?_
    rintro _ ⟨⟨t, ht, rfl⟩, s, hs, h⟩
    have hs2 : 1 - s / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rcases eq_or_lt_of_le ht.1 with rfl | t0
    · exact .inl ((congrArg v (by norm_num)).trans v0)
    · have k := key (t / 2) ⟨by linarith, by linarith [ht.2]⟩ _ hs2 h.symm
      exact .inr (congrArg v (by linarith [ht.2, hs.2]))
  set E₁ : Set ℂ := {z : ℂ | 0 < z.im ∧ (z.re - m) ^ 2 + z.im ^ 2 < ρ ^ 2} with hE₁
  set E₂ : Set ℂ := {z : ℂ | 0 < z.im ∧ ρ ^ 2 < (z.re - m) ^ 2 + z.im ^ 2} with hE₂
  have hon : ∀ z : ℂ, 0 < z.im → ψ (pt z) ∈ pt '' Γ → (z.re - m) ^ 2 + z.im ^ 2 = ρ ^ 2 := by
    rintro z hz ⟨_, ⟨t, ht, rfl⟩, e⟩
    rw [hvp t ht] at e
    rcases ends t ht with h | rfl | rfl
    · have e3 := OnePoint.coe_injective (hB.injOn (pt_half.2 (semi_im hρ h)) (pt_half.2 hz) e)
      rw [← e3]
      show (m - ρ * _ - m) ^ 2 + (ρ * _) ^ 2 = _
      linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * t)
    · exact absurd (e0.symm.trans e ▸ hin (pt_half.2 hz)) hoff
    · exact absurd (e1.symm.trans e ▸ hin (pt_half.2 hz)) hoff
  have hNΓ : ∀ q ∈ N, q ∉ pt '' Γ := by
    rintro _ hq ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases ends t ht with h | rfl | rfl
    · exact disjoint_left.1 hNV hq (hvp t ht ▸ hvV t h)
    · exact hNp (v0 ▸ hq)
    · exact hNp (v1 ▸ hq)
  have hψc : ContinuousOn ψ half := hC.mono subset_closure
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
          ((hC u hu).mono (by rintro _ ⟨z, hz, rfl⟩; exact subset_closure (pt_half.2 (hEm z hz).1))).mem_closure_image huE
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
    obtain ⟨q, hqV, hqG⟩ := mem_closure_iff.1 h2 V hO (hvV _ hh)
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hB.surjOn hqV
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

/-- **A loop separates.** -/
theorem loop_sep {ψ : SphereMap} {V : Region} (hψ : Extended ψ half V) (hV : V ⊆ half) {a b c : ℝ} (hab : a < b) (hbc : b < c) {p : Sph} (h0 : ψ (realPt a) = p)
    (h1 : ψ (realPt c) = p) (hoff : p ∉ V) {N : Set Sph} (hN : IsPreconnected N) (hNV : Disjoint N V) (hNp : p ∉ N) (hb : ψ (realPt b) ∈ N) (hd : ψ pole ∈ N) :
    False := by
  induction p using OnePoint.rec with
  | coe p => exact loop_fin hψ.1.2.2.1 hψ.2 hψ.1.2.1.1 (fun h => N17_2Comp.pole_not_mem_half (hV h)) hab hbc h0 h1 hoff hN hNV hNp hb hd
  | infty =>
    have hi : Function.Injective exchange := N7_1C.exchange_injective
    have hc : Continuous exchange := N17_2Rev.continuous_exchange
    have e0 : exchange (pt 0) = pole := N15_7.stripChart_exchange.1.2.1
    have e1 : exchange pole = pt 0 := by rw [← e0, N3_2.exchange_exchange]
    have eV : exchange '' V = exchange ⁻¹' V := by
      ext q
      exact ⟨by rintro ⟨w, hw, rfl⟩; rwa [mem_preimage, N3_2.exchange_exchange], fun h => ⟨_, h, N3_2.exchange_exchange q⟩⟩
    refine loop_fin (ψ := exchange ∘ ψ) (V := exchange '' V) (p := 0) (N := exchange '' N) ?_ (hc.comp_continuousOn hψ.2) (eV ▸ hψ.1.2.1.1.preimage hc) ?_ hab hbc
      ((congrArg exchange h0).trans e1) ((congrArg exchange h1).trans e1) ?_ (hN.image _ hc.continuousOn) ((disjoint_image_iff hi).2 hNV) ?_ ⟨_, hb, rfl⟩ ⟨_, hd, rfl⟩
    · exact (hi.injOn.bijOn_image).comp hψ.1.2.2.1
    · rintro ⟨w, hw, e⟩
      have : w = pt 0 := hi (e.trans e0.symm)
      exact (N7_3Fin.realPt_zero ▸ Stp.real_not 0 : pt 0 ∉ half) (this ▸ hV hw)
    · rintro ⟨w, hw, e⟩
      obtain rfl : w = pole := hi (e.trans e1.symm)
      exact hoff hw
    · rintro ⟨w, hw, e⟩
      obtain rfl : w = pole := hi (e.trans e1.symm)
      exact hNp hw

end IGBlueprint.Lib.N11_4Sqf
