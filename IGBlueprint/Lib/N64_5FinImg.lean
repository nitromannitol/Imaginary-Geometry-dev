import IGBlueprint.Lib.N64_5FinHac
import IGBlueprint.Lib.N11_3FinStp

/-!
# Node 64.5: the image of a band in the half-plane

* `strip_compl`: the complement of the closure of a region with a chart is connected.
* `image_conn`: the complement of the image of a compact part of the closed half-plane is connected.
* `push_cut`: the image of a band under a chart is a band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff edge_times edge_free across_sub open_sub contact_of contact_on disk_closed across_open strip_after outside_near real_cl)
open IGBlueprint.Lib.N57_2Fin (disk_open disk_conn rim_of of_rim band_closed)
open IGBlueprint.Lib.N38_1Fin (frontier_strip)

local notation "I" => unitInterval

/-- A ray as a curve. -/
theorem ray_curve (s : Side) : ∃ R : Curve, R.Simple ∧ R.start = pt 0 ∧ R.finish = pole ∧ R.openTrace = s.physicalRay := by
  have hc := N14_1.continuousOn_rayFun s
  have hi : InjOn (N14_1.rayFun s) I := fun u hu v hv e =>
    congrArg Subtype.val (N14_1.injective_rayRaw s (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) e)
  have hs := N11_3Fin.simple_ofFun hc hi
  have e0 : (Curve.ofFun (N14_1.rayFun s)).start = N14_1.rayFun s 0 := (N11_3Fin.ends_ofFun hc).1
  have e1 : (Curve.ofFun (N14_1.rayFun s)).finish = N14_1.rayFun s 1 := (N11_3Fin.ends_ofFun hc).2
  have f0 : N14_1.rayFun s 0 = pt 0 := by rw [N14_1.rayFun_lt s one_pos]; simp [realPt]
  have f1 : N14_1.rayFun s 1 = pole := by simp [N14_1.rayFun]
  refine ⟨_, hs, e0.trans f0, e1.trans f1, ?_⟩
  ext z
  rw [trace_split hs, N5_2.trace_ofFun hc, e0, e1]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h6, h7⟩
    have ht0 : 0 < t := ht.1.lt_of_ne fun e => h6 (e ▸ rfl)
    have ht1 : t < 1 := ht.2.lt_of_ne fun e => h7 (e ▸ rfl)
    rw [N14_1.rayFun_lt s ht1, N9_8.mem_physicalRay, ← mul_div_assoc, ← mul_assoc]
    have : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
    rw [this, one_mul]
    exact div_pos ht0 (by linarith)
  · rintro ⟨x, hx, rfl⟩
    have hx' : 0 < s.sign * x := hx
    have hsq : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
    set y := s.sign * x with hy
    have hyx : s.sign * y = x := by rw [hy, ← mul_assoc, hsq, one_mul]
    have h1y : y / (1 + y) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h0y : 0 < y / (1 + y) := div_pos hx' (by linarith)
    refine ⟨⟨y / (1 + y), ⟨h0y.le, h1y.le⟩, ?_⟩, ?_, ?_⟩
    · rw [N14_1.rayFun_lt s h1y]
      have : s.sign * (y / (1 + y)) / (1 - y / (1 + y)) = x := by
        have h2 : (1 + y) ≠ 0 := by linarith
        rw [← hyx]; field_simp
        try ring
      rw [this]
    · rw [f0, ← N7_3Fin.realPt_zero]
      intro e
      have := N9_8.realPt_injective (show realPt x = realPt 0 from e)
      rw [hy, this, mul_zero] at hx'; exact lt_irrefl _ hx'
    · rw [f1]; exact OnePoint.coe_ne_infty _

variable {f F : SphereMap} {U : Region} {x y p : Sph}

/-- **The complement of the closure of a region with a chart is connected.** -/
theorem strip_compl (hf : StripChart f U x y) (hp : p ∉ closure U) : IsPreconnected (closure U)ᶜ := by
  obtain ⟨a, sa, a0, a1, ao⟩ := ray_curve .left
  obtain ⟨b, sb, b0, b1, bo⟩ := ray_curve .right
  have hsplit : ∀ c : Curve, c.trace = insert c.start (insert c.finish c.openTrace) := fun c => by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h1 | h1
      · exact Or.inl (h1 ▸ rfl)
      rcases ht.2.eq_or_lt with h2 | h2
      · exact Or.inr (Or.inl (h2 ▸ rfl))
      · exact Or.inr (Or.inr ⟨t, ⟨h1, h2⟩, rfl⟩)
    · rintro z (rfl | rfl | h1)
      · exact run_mem _ mem0
      · exact run_mem _ mem1
      · exact open_sub _ h1
  have hfro : a.trace ∪ b.trace = frontier half := by
    rw [hsplit a, hsplit b, a0, a1, b0, b1, ao, bo]
    ext z
    constructor
    · have hf0 : pt 0 ∈ frontier half := N7_3Fin.realPt_zero ▸ N47_2Fin.realPt_front 0
      have hfp : pole ∈ frontier half := by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨N17_2Chart.pole_mem, pole_not_half⟩
      have hfr : ∀ s : Side, s.physicalRay ⊆ frontier half := by
        rintro s _ ⟨r, -, rfl⟩; exact N47_2Fin.realPt_front r
      rintro ((h1 | h1 | h1) | (h1 | h1 | h1))
      · rw [h1]; exact hf0
      · rw [h1]; exact hfp
      · exact hfr _ h1
      · rw [h1]; exact hf0
      · rw [h1]; exact hfp
      · exact hfr _ h1
    · intro h1
      rcases N17_2Far.frontier_half_cases h1 with h2 | ⟨r, rfl⟩
      · exact Or.inl (Or.inr (Or.inl h2))
      · rcases lt_trichotomy r 0 with h3 | h3 | h3
        · exact Or.inl (Or.inr (Or.inr (N9_8.mem_physicalRay.2 (by simp [Side.sign]; exact h3))))
        · subst h3; exact Or.inl (Or.inl N7_3Fin.realPt_zero)
        · exact Or.inr (Or.inr (Or.inr (N9_8.mem_physicalRay.2 (by simp [Side.sign]; exact h3))))
  have hcl : frontier half ⊆ closure half := frontier_subset_closure
  have ha : a.trace ⊆ closure half := fun z hz => hcl (hfro ▸ Or.inl hz)
  have hb : b.trace ⊆ closure half := fun z hz => hcl (hfro ▸ Or.inr hz)
  obtain ⟨χa, Ta⟩ := Trk.of_map sa (hf.1.1.2.mono ha) (hf.2.mono ha)
  obtain ⟨χb, Tb⟩ := Trk.of_map sb (hf.1.1.2.mono hb) (hf.2.mono hb)
  have tra : (a.map f).trace = f '' a.trace := Ta.imageC
  have trb : (b.map f).trace = f '' b.trace := Tb.imageC
  have ora : (a.map f).openTrace = f '' a.openTrace := Ta.image
  have orb : (b.map f).openTrace = f '' b.openTrace := Tb.image
  have simp' : ∀ {c d : Curve} {χ : ℝ → ℝ}, c.Simple → c.trace ⊆ closure half → Trk f c 0 1 d 0 1 χ → d.Simple := fun {c d χ} hc hsub T t ht t' ht' e => by
    obtain ⟨r, hr, rfl⟩ := T.surj ht
    obtain ⟨r', hr', rfl⟩ := T.surj ht'
    rw [T.run _ hr, T.run _ hr'] at e
    rw [hc hr hr' (hf.2 (hsub (run_mem _ hr)) (hsub (run_mem _ hr')) e)]
  have hloop : Loop (a.map f) (b.map f) := by
    refine ⟨simp' sa ha Ta, simp' sb hb Tb, ?_, ?_, ?_⟩
    · exact (Ta.runL.trans (congrArg f (a0.trans b0.symm))).trans Tb.runL.symm
    · exact (Ta.runR.trans (congrArg f (a1.trans b1.symm))).trans Tb.runR.symm
    · rw [ora, orb, disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
      have := hf.2 (hb (open_sub _ hv)) (ha (open_sub _ hu)) e
      subst this
      rw [ao] at hu; rw [bo] at hv
      exact N9_3Fin.disj_rays _ hu hv
  have hJ : (a.map f).trace ∪ (b.map f).trace = frontier U := by rw [tra, trb, ← image_union, hfro, (frontier_strip hf).1]
  have hUo : IsOpen (U : Set Sph) := hf.1.1.1.2.1.1
  have hUc : IsConnected (U : Set Sph) := hf.1.1.1.2.1.2
  have hpJ : p ∉ frontier U := fun h1 => hp (frontier_subset_closure h1)
  obtain ⟨P, Q, hP, hQ, hd, hpQ, hun⟩ := two_sides (p := p) hloop (fun h1 => hpJ (hJ ▸ Or.inl h1)) (fun h1 => hpJ (hJ ▸ Or.inr h1))
  rw [hJ] at hun
  have hoff : ∀ {W : Set Sph}, W ⊆ P ∪ Q → ∀ z ∈ W, z ∉ frontier U := fun hW z hz h1 => by
    have := hW hz; rw [hun] at this; exact this h1
  have hUPQ : U ⊆ P ∪ Q := by
    rw [hun]; intro z hz h1
    rw [hUo.frontier_eq] at h1; exact h1.2 hz
  have hUP : U ⊆ P := by
    refine (isPreconnected_iff_subset_of_disjoint.1 hUc.isPreconnected P Q hP.1 hQ.1 hUPQ (by rw [hd.inter_eq, inter_empty])).resolve_right fun h1 => ?_
    obtain ⟨u, hu⟩ := hUc.nonempty
    exact hp (subset_closure (N14_1.subset_of_frontier hQ.2.isPreconnected hUo (hoff subset_union_right) ⟨u, h1 hu, hu⟩ hpQ))
  have hPU : P ⊆ U := by
    obtain ⟨u, hu⟩ := hUc.nonempty
    exact N14_1.subset_of_frontier hP.2.isPreconnected hUo (hoff subset_union_left) ⟨u, hUP hu, hu⟩
  have : (closure U)ᶜ = Q := by
    rw [closure_eq_self_union_frontier]
    ext z
    constructor
    · intro h1
      have h2 : z ∈ P ∪ Q := by rw [hun]; exact fun h3 => h1 (Or.inr h3)
      exact h2.resolve_left fun h3 => h1 (Or.inl (hPU h3))
    · rintro h1 (h2 | h2)
      · exact disjoint_left.1 hd (hUP h2) h1
      · exact hoff subset_union_right z h1 h2
  rw [this]; exact hQ.2.isPreconnected

/-- **The complement of the image of a set in the closed half-plane is connected.** -/
theorem image_conn (hF : StripChart F U x y) (hp : p ∉ closure U) {K : Set Sph} (hK : IsClosed K) (hKh : K ⊆ closure half) (hpK : pole ∈ K)
    (hc : IsPreconnected Kᶜ) : IsPreconnected (F '' K)ᶜ := by
  have hUo : IsOpen (U : Set Sph) := hF.1.1.1.2.1.1
  have hcU := frontier_strip hF
  have hFK : IsClosed (F '' K) := (hK.isCompact.image_of_continuousOn (hF.1.1.2.mono hKh)).isClosed
  have hsub : (closure U)ᶜ ⊆ (F '' K)ᶜ := compl_subset_compl.2 (by rw [hcU.2.1]; exact image_mono hKh)
  suffices key : ∀ z ∈ (F '' K)ᶜ, p ∈ connectedComponentIn (F '' K)ᶜ z by
    have : (F '' K)ᶜ = connectedComponentIn (F '' K)ᶜ p := Subset.antisymm (fun z hz => by
      rw [← connectedComponentIn_eq (key z hz)]; exact mem_connectedComponentIn hz) (connectedComponentIn_subset _ _)
    rw [this]; exact isPreconnected_connectedComponentIn
  intro z hz
  by_contra hn
  set N := connectedComponentIn (F '' K)ᶜ z with hN
  have hzN : z ∈ N := mem_connectedComponentIn hz
  have hNo : IsOpen N := N47_2Fin.isOpen_comp hFK.isOpen_compl z
  have hNU : ∀ w ∈ N, w ∉ (closure U)ᶜ := fun w hw h1 => hn (by
    rw [hN, connectedComponentIn_eq hw]
    exact (strip_compl hF hp).subset_connectedComponentIn h1 hsub hp)
  have hNU' : N ⊆ U := fun w hw => by
    have h1 : w ∈ closure U := not_not.1 (hNU w hw)
    by_contra h2
    have h3 : w ∈ frontier U := by rw [hUo.frontier_eq]; exact ⟨h1, h2⟩
    rw [hcU.1] at h3
    obtain ⟨b, hb, rfl⟩ := h3
    rcases N17_2Far.frontier_half_cases hb with rfl | ⟨t, rfl⟩
    · exact connectedComponentIn_subset _ _ hw ⟨_, hpK, rfl⟩
    · obtain ⟨v, h4, h5⟩ := _root_.mem_closure_iff.1 (outside_near hF (fun e => hp (e ▸ mem_univ p)) t) N hNo hw
      exact hNU v h4 h5
  obtain ⟨G, hG, eG⟩ := (continuousOn_iff'.1 hF.1.1.2) N hNo
  have hGo : IsOpen (G ∩ half) := hG.inter N1_1.isOpen_half
  have hmem : ∀ w ∈ closure half, w ∈ G ↔ F w ∈ N := fun w hw => by
    constructor
    · intro h1; have : w ∈ G ∩ closure half := ⟨h1, hw⟩; rw [← eG] at this; exact this.1
    · intro h1; have : w ∈ F ⁻¹' N ∩ closure half := ⟨h1, hw⟩; rw [eG] at this; exact this.1
  have hall : Kᶜ ⊆ G ∩ half := by
    refine N14_1.subset_of_frontier hc hGo (fun w hw h1 => ?_) ?_
    · have hwh : w ∈ closure half := closure_mono inter_subset_right (frontier_subset_closure h1)
      have hFw : F w ∉ F '' K := fun ⟨k, hk, e⟩ => hw (hF.2 (hKh hk) hwh e ▸ hk)
      have hclN : F w ∈ closure N := by
        have h2 : ContinuousWithinAt F (G ∩ half) w := (hF.1.1.2 w hwh).mono (inter_subset_right.trans subset_closure)
        exact closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact (hmem v (subset_closure hv.2)).1 hv.1) (h2.mem_closure_image (frontier_subset_closure h1))
      have hFN : F w ∈ N := by
        obtain ⟨v, h3, h4⟩ := _root_.mem_closure_iff.1 hclN _ (N47_2Fin.isOpen_comp hFK.isOpen_compl (F w)) (mem_connectedComponentIn hFw)
        rw [hN, connectedComponentIn_eq h4, ← connectedComponentIn_eq h3]
        exact mem_connectedComponentIn hFw
      have hwh' : w ∈ half := by
        have h3 := hNU' hFN
        rw [hcU.2.2] at h3
        obtain ⟨v, hv, e⟩ := h3
        exact hF.2 (subset_closure hv) hwh e ▸ hv
      rw [hGo.frontier_eq] at h1
      exact h1.2 ⟨(hmem w hwh).2 hFN, hwh'⟩
    · have h3 := hNU' hzN
      rw [hcU.2.2] at h3
      obtain ⟨v, hv, rfl⟩ := h3
      exact ⟨v, fun h4 => hz ⟨v, h4, rfl⟩, (hmem v (subset_closure hv)).2 hzN, hv⟩
  have h1 := hall (show north (-1) ∈ Kᶜ from fun h1 => N57_2Fin.south_out (hKh h1))
  exact N57_2Fin.south_out (subset_closure h1.2)

end IGBlueprint.Lib.N64_5Fin
