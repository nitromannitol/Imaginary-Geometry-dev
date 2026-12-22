import IGBlueprint.Lib.N34_4ClipHull
import IGBlueprint.Lib.N34_4BdryTopo

/-!
# Node 34.4: the obstacle just before a contact fills almost what the obstacle at the contact fills
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

theorem clip_near {G U : Set ℂ} {T : ℂ → ℂ} {α β : ℝ → ℂ} {u t s : ℝ} (hG : ClipBox G U T)
    (hup : ∀ z ∈ U, 0 < (T z).im) (h1 : ClipArc G U T α u) (h2 : ClipArc G U T β t)
    (hs : s ∈ Ioo 0 u) (ht : 0 < t) (hst : α s = β t) (hsU : α s ∈ U)
    (hord : ∀ x ∈ Ioc 0 u, ∀ y ∈ Ioc 0 t, ∀ x' ∈ Ioc 0 u, ∀ y' ∈ Ioc 0 t,
      α x = β y → α x' = β y' → (x ≤ x' ↔ y ≤ y')) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∀ s₀ t₁ : ℝ, s₀ ∈ Ioc 0 s → t₁ ∈ Ioc 0 t → t - δ < t₁ → α s₀ = β t₁ →
      InteractingSLE.fillH (T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 t))) ⊆
        InteractingSLE.fillH (T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 t₁))) ∪ closedBall (T (α s)) ρ := by
  set c : ℂ := T (α s) with hc
  -- the neighbourhood of the contact point
  set V : Set ℂ := U ∩ T ⁻¹' ball c ρ with hV
  have hTc : ContinuousAt T (α s) :=
    hG.cont.continuousAt (mem_of_superset (hG.openU.mem_nhds hsU) hG.sub)
  have hVn : V ∈ 𝓝 (α s) :=
    inter_mem (hG.openU.mem_nhds hsU) (hTc.preimage_mem_nhds (ball_mem_nhds _ hρ))
  have hsI : s ∈ Icc 0 u := ⟨hs.1.le, hs.2.le⟩
  have htI : t ∈ Icc 0 t := right_mem_Icc.2 ht.le
  obtain ⟨δ₁, hδ₁, hA⟩ := Metric.mem_nhdsWithin_iff.1 ((h1.cont s hsI).preimage_mem_nhdsWithin hVn)
  obtain ⟨δ₂, hδ₂, hB'⟩ := Metric.mem_nhdsWithin_iff.1
    ((h2.cont t htI).preimage_mem_nhdsWithin (hst ▸ hVn))
  have hclosed : IsClosed (α '' Icc 0 (s - δ₁ / 2)) :=
    (isCompact_Icc.image_of_continuousOn (h1.cont.mono
      (Icc_subset_Icc_right (by linarith [hs.2])))).isClosed
  have hnot : β t ∉ α '' Icc 0 (s - δ₁ / 2) := by
    rintro ⟨x, hx, he⟩
    rw [← hst] at he
    have := h1.inj ⟨hx.1, by linarith [hx.2, hs.2]⟩ hsI he
    linarith [hx.2]
  obtain ⟨δ₃, hδ₃, hC⟩ := Metric.mem_nhdsWithin_iff.1
    ((h2.cont t htI).preimage_mem_nhdsWithin (hclosed.isOpen_compl.mem_nhds hnot))
  refine ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, fun s₀ t₁ hs₀ ht₁ htt he => ?_⟩
  have hball : ∀ y ∈ Icc t₁ t, ∀ δ, min δ₂ δ₃ ≤ δ → y ∈ ball t δ ∩ Icc 0 t := by
    intro y hy δ hδ
    refine ⟨?_, ht₁.1.le.trans hy.1, hy.2⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2, lt_min hδ₂ hδ₃]⟩
  have hs₀' : s - δ₁ / 2 < s₀ := by
    by_contra h
    exact hC (hball t₁ (left_mem_Icc.2 ht₁.2) _ (min_le_right _ _))
      ⟨s₀, ⟨hs₀.1.le, not_lt.1 h⟩, he⟩
  have hαV : ∀ x ∈ Icc s₀ s, α x ∈ V := fun x hx => by
    refine hA ⟨?_, hs₀.1.le.trans hx.1, hx.2.trans hs.2.le⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hβV : ∀ y ∈ Icc t₁ t, β y ∈ V := fun y hy => hB' (hball y hy _ (min_le_left _ _))
  have hIα : Icc s₀ s ⊆ Icc 0 u := Icc_subset_Icc hs₀.1.le hs.2.le
  have hIβ : Icc t₁ t ⊆ Icc 0 t := Icc_subset_Icc_left ht₁.1.le
  set B : Set ℂ := T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 t)) with hBdef
  set B1 : Set ℂ := T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 t₁)) with hB1def
  set Pa : Set ℂ := T '' (α '' Icc s₀ s) with hPa
  set K2 : Set ℂ := Pa ∪ T '' (β '' Icc t₁ t) with hK2def
  have hGα : α '' Icc s₀ s ⊆ G := by
    rintro _ ⟨x, hx, rfl⟩; exact hG.sub (hαV x hx).1
  have hGβ : β '' Icc t₁ t ⊆ G := by
    rintro _ ⟨y, hy, rfl⟩; exact hG.sub (hβV y hy).1
  have hPaB1 : Pa ⊆ B1 := image_mono (subset_inter hGα ((image_mono hIα).trans subset_union_left))
  have hBsub : B ⊆ B1 ∪ K2 := by
    rintro _ ⟨z, ⟨hz, ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨hz, Or.inl ⟨x, hx, rfl⟩⟩, rfl⟩
    · by_cases h : y ≤ t₁
      · exact Or.inl ⟨_, ⟨hz, Or.inr ⟨y, ⟨hy.1, h⟩, rfl⟩⟩, rfl⟩
      · exact Or.inr (Or.inr ⟨_, ⟨y, ⟨(not_le.1 h).le, hy.2⟩, rfl⟩, rfl⟩)
  have hK2sub : K2 ⊆ B := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨z, ⟨hGα hz, Or.inl (image_mono hIα hz)⟩, rfl⟩
    · exact ⟨z, ⟨hGβ hz, Or.inr (image_mono hIβ hz)⟩, rfl⟩
  have hB1sub : B1 ⊆ B := image_mono (inter_subset_inter_right _
    (union_subset_union_right _ (image_mono (Icc_subset_Icc_right ht₁.2))))
  have hK2im : ∀ w ∈ K2, 0 < w.im := by
    rintro _ (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact hup _ (hαV x hx).1
    · exact hup _ (hβV y hy).1
  have hK2ball : K2 ⊆ closedBall c ρ := by
    rintro _ (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact ball_subset_closedBall (hαV x hx).2
    · exact ball_subset_closedBall (hβV y hy).2
  have hBc : IsCompact B := by
    rw [hBdef, clip_union]
    exact (clip_isCompact hG h1.cont).union (clip_isCompact hG h2.cont)
  have hB1c : IsCompact B1 := by
    rw [hB1def, clip_union]
    exact (clip_isCompact hG h1.cont).union
      (clip_isCompact hG (h2.cont.mono (Icc_subset_Icc_right ht₁.2)))
  have hK2c : IsCompact K2 :=
    ((isCompact_Icc.image_of_continuousOn (h1.cont.mono hIα)).image_of_continuousOn
      (hG.cont.mono hGα)).union
    ((isCompact_Icc.image_of_continuousOn (h2.cont.mono hIβ)).image_of_continuousOn
      (hG.cont.mono hGβ))
  have hPac : IsPreconnected Pa :=
    (isPreconnected_Icc.image α (h1.cont.mono hIα)).image T (hG.cont.mono hGα)
  have hmeet : B1 ∩ K2 = Pa := by
    refine Subset.antisymm ?_ fun w hw => ⟨hPaB1 hw, Or.inl hw⟩
    rintro w ⟨hw1, hw2 | ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩
    · exact hw2
    obtain ⟨p, ⟨hpG, hp⟩, hpe⟩ := hw1
    have hyG : β y ∈ G := hGβ ⟨y, hy, rfl⟩
    have hpy : p = β y := hG.inj hpG hyG hpe
    rw [hpy] at hp
    have hy0 : 0 < y := ht₁.1.trans_le hy.1
    rcases hp with ⟨x, hx, hxe⟩ | ⟨y', hy', hye⟩
    · have hx0 : 0 < x := by
        refine lt_of_le_of_ne hx.1 fun h => ?_
        exact h1.out (by rw [h, hxe]; exact hyG)
      have hs₀u : s₀ ∈ Ioc 0 u := ⟨hs₀.1, hs₀.2.trans hs.2.le⟩
      have hxs : x ≤ s := (hord x ⟨hx0, hx.2⟩ y ⟨hy0, hy.2⟩ s ⟨hs.1, hs.2.le⟩ t ⟨ht, le_rfl⟩
        hxe hst).2 hy.2
      have hs₀x : s₀ ≤ x := (hord s₀ hs₀u t₁ ht₁ x ⟨hx0, hx.2⟩ y ⟨hy0, hy.2⟩ he hxe).2 hy.1
      exact ⟨_, ⟨x, ⟨hs₀x, hxs⟩, rfl⟩, by rw [hxe]⟩
    · have h3 : y' = y := h2.inj ⟨hy'.1, hy'.2.trans ht₁.2⟩ ⟨hy0.le, hy.2⟩ hye
      have h4 : y = t₁ := le_antisymm (h3 ▸ hy'.2) hy.1
      exact ⟨_, ⟨s₀, ⟨le_rfl, hs₀.2⟩, rfl⟩, by rw [he, h4]⟩
  -- the filling
  intro z hz
  by_cases hzc : z ∈ closedBall c ρ
  · exact Or.inr hzc
  refine Or.inl (by_contra fun hz1 => ?_)
  have hzH : z ∈ H := hz.1
  have hzB1 : z ∉ B1 := fun h => hz1 ⟨hzH, Or.inl (subset_closure h)⟩
  have hunb : ¬ Bornology.IsBounded (connectedComponentIn (H \ closure B1) z) := fun h =>
    hz1 ⟨hzH, Or.inr h⟩
  obtain ⟨R, hR⟩ := hBc.isBounded.subset_closedBall (0 : ℂ)
  set L : ℝ := max (max R (‖c‖ + ρ)) 0 with hLdef
  have hL : 0 ≤ L := le_max_right _ _
  have hBL : B ⊆ closedBall 0 L :=
    hR.trans (closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_left _ _)))
  have hcL : closedBall c ρ ⊆ closedBall 0 L := by
    refine (closedBall_subset_closedBall' ?_).trans
      (closedBall_subset_closedBall (le_max_left (max R (‖c‖ + ρ)) 0))
    rw [dist_zero_right, add_comm]
    exact le_max_right _ _
  obtain ⟨w, hwC, hwL⟩ : ∃ w ∈ connectedComponentIn (H \ closure B1) z, w ∉ closedBall (0 : ℂ) L := by
    by_contra h
    push Not at h
    exact hunb (isBounded_closedBall.subset h)
  have hzmem : z ∈ H \ closure B1 := ⟨hzH, by rwa [hB1c.isClosed.closure_eq]⟩
  have hwmem := connectedComponentIn_subset _ _ hwC
  set K1 : Set ℂ := lineSeg L ∪ B1 with hK1
  have hsubK1 : H \ closure B1 ⊆ K1ᶜ := by
    rintro v ⟨hvH, hvB⟩ (⟨x, -, rfl⟩ | h)
    · exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((x : ℝ) : ℂ).im from hvH))
    · exact hvB (subset_closure h)
  have hzw : z ∈ connectedComponentIn K1ᶜ w := by
    have h3 : connectedComponentIn (H \ closure B1) z ⊆ connectedComponentIn K1ᶜ w :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hwC
        ((connectedComponentIn_subset _ _).trans hsubK1)
    exact h3 (mem_connectedComponentIn hzmem)
  have h12 : IsPreconnected (K1 ∩ K2) := by
    have h3 : lineSeg L ∩ K2 = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => ?_
      obtain ⟨x, -, rfl⟩ := hv.1
      exact lt_irrefl (0 : ℝ) (by simpa using hK2im _ hv.2)
    rw [hK1, union_inter_distrib_right, h3, empty_union, hmeet]
    exact hPac
  have hwK1 : w ∉ K1 := hsubK1 hwmem
  have h4 := late_dom_subset (z0 := w) (c := c) (ε := ρ) hρ.le
    ((isCompact_lineSeg L).union hB1c) hK2c h12 hK2ball (fun h => hwL (hcL h)) hwK1 hzw
  rcases h4 with h4 | h4
  swap
  · exact hzc h4
  have hsub : (K1 ∪ K2)ᶜ ⊆ (lineSeg L ∪ B)ᶜ := by
    refine compl_subset_compl.2 ?_
    rw [hK1, union_assoc]
    exact union_subset_union_right _ hBsub
  have h5 : z ∈ (K1 ∪ K2)ᶜ := connectedComponentIn_subset _ _ h4
  have h6 : w ∈ connectedComponentIn (lineSeg L ∪ B)ᶜ z := by
    have hw0 : w ∈ (K1 ∪ K2)ᶜ := by
      rintro (h | h)
      exacts [hwK1 h, hwL (hcL (hK2ball h))]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn h4
      ((connectedComponentIn_subset _ _).trans hsub) (mem_connectedComponentIn hw0)
  exact ob_notMem_fillH hL hBc.isClosed hBL hzH hwL h6 hz

end IGBlueprint.Lib.N34_4
