import IGBlueprint.Lib.N11_4AvgDsc
import IGBlueprint.Lib.N11_4RgaZp
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.S2_N11_4FrDTop
import IGBlueprint.Lib.S2_N11_4Access
import IGBlueprint.Lib.N15_3Access

/-!
# Node 11.4, the arrival gates: the half plane without two caps

`Caps L ρ`: two disc charts whose closed upper half discs are disjoint and miss `0`. `dom L ρ` is the half plane without the
closed caps of radius `ρ i`. `dom_conn`: it is connected. `exists_core`: it has a strip chart from `0` to `∞`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Avg

open Lib.N11_4 Lib.N11_4FrG Lib.N11_4Rga
open IGBlueprint.Lib.SphereRiemann (LocConn)

/-- The closed upper half disc. -/
def hd (r : ℝ) : Set ℂ := {w | 0 ≤ w.im ∧ ‖w‖ ≤ r}

/-- The upper half disc with its diameter. -/
def ho : Set ℂ := {w | 0 ≤ w.im ∧ ‖w‖ < 1}

theorem hd_convex (r : ℝ) : Convex ℝ (hd r) := by
  have : hd r = {w : ℂ | 0 ≤ w.im} ∩ closedBall 0 r := by ext w; simp [hd]
  rw [this]
  exact (convex_halfSpace_im_ge 0).inter (convex_closedBall _ _)

theorem hd_compact (r : ℝ) : IsCompact (hd r) := by
  have : hd r = closedBall 0 r ∩ {w : ℂ | 0 ≤ w.im} := by ext w; simp [hd, and_comm]
  rw [this]
  exact (isCompact_closedBall 0 r).inter_right (isClosed_le continuous_const continuous_im)

/-- Without a point of the circle the half disc is still convex. -/
theorem hd_punct {r : ℝ} {w₀ : ℂ} (h : ‖w₀‖ = r) : Convex ℝ (hd r \ {w₀}) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hd_convex r hx.1 hy.1 ha hb hab, fun e => ?_⟩
  have e : a • x + b • y = w₀ := e
  by_cases hxy : x = y
  · rw [hxy, ← add_smul, hab, one_smul] at e
    exact hy.2 e
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    rw [hab, zero_smul, zero_add, one_smul] at e
    exact hy.2 e
  rcases hb.eq_or_lt with rfl | hb'
  · rw [add_zero] at hab
    rw [hab, zero_smul, add_zero, one_smul] at e
    exact hx.2 e
  have := norm_combo_lt_of_ne hx.1.2 hy.1.2 hxy ha' hb' hab
  rw [e, h] at this
  exact lt_irrefl _ this

theorem half_pre : IsPreconnected half :=
  (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

structure Caps (L : Fin 2 → ℂ → ℂ) (ρ : Fin 2 → ℝ) : Prop where
  dsc : ∀ i, Dsc (L i)
  pos : ∀ i, 0 < ρ i
  lt : ∀ i, ρ i < 1
  dis : ∀ i j, i ≠ j → Disjoint (lsph (L i) '' ho) (lsph (L j) '' ho)
  zero : ∀ i, pt 0 ∉ lsph (L i) '' ball 0 1

/-- The half plane without the caps. -/
def dom (L : Fin 2 → ℂ → ℂ) (ρ : Fin 2 → ℝ) : Set Sph := half \ ⋃ i, lsph (L i) '' hd (ρ i)

variable {L : Fin 2 → ℂ → ℂ} {ρ : Fin 2 → ℝ}

namespace Caps

theorem sub (C : Caps L ρ) (i : Fin 2) : hd (ρ i) ⊆ ho := fun _ hw => ⟨hw.1, hw.2.trans_lt (C.lt i)⟩

theorem cap_compact (C : Caps L ρ) (i : Fin 2) : IsCompact (lsph (L i) '' hd (ρ i)) :=
  (hd_compact _).image_of_continuousOn ((C.dsc i).scont.mono fun _ hw => mem_ball_zero_iff.2 (C.sub i hw).2)

theorem caps_closed (C : Caps L ρ) : IsClosed (⋃ i, lsph (L i) '' hd (ρ i)) :=
  isClosed_iUnion_of_finite fun i => (C.cap_compact i).isClosed

theorem dom_open (C : Caps L ρ) : IsOpen (dom L ρ) := N17_2Far.isOpen_half.sdiff C.caps_closed

/-- A point of the disc `i` lies in the domain exactly when it is in the half plane and beyond the circle. -/
theorem mem_dom (C : Caps L ρ) (i : Fin 2) {w : ℂ} (hw : ‖w‖ < 1) : lsph (L i) w ∈ dom L ρ ↔ 0 < w.im ∧ ρ i < ‖w‖ := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := ((C.dsc i).shalf hw).1 h1
    exact ⟨h3, not_le.1 fun k => h2 (mem_iUnion.2 ⟨i, w, ⟨h3.le, k⟩, rfl⟩)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨((C.dsc i).shalf hw).2 h1, fun h => ?_⟩
    obtain ⟨j, v, hv, e⟩ := mem_iUnion.1 h
    by_cases hij : i = j
    · subst hij
      have := (C.dsc i).sinj (C.sub i hv).2 hw e
      rw [← this] at h2
      exact absurd hv.2 (not_le.2 h2)
    · exact disjoint_left.1 (C.dis i j hij) ⟨w, ⟨h1.le, hw⟩, rfl⟩ ⟨v, C.sub j hv, e⟩

/-- The half annulus of the disc `i`. -/
theorem ann_sub (C : Caps L ρ) (i : Fin 2) : lsph (L i) '' sec (ρ i) 1 ⊆ dom L ρ := by
  rintro _ ⟨w, hw, rfl⟩
  exact (C.mem_dom i hw.2.2).2 ⟨hw.1, hw.2.1⟩

theorem ann_conn (C : Caps L ρ) (i : Fin 2) : IsPreconnected (lsph (L i) '' sec (ρ i) 1) :=
  (sec_preconnected (C.pos i).le).image _ ((C.dsc i).scont.mono fun _ hw => mem_ball_zero_iff.2 hw.2.2)

theorem ann_nonempty (C : Caps L ρ) (i : Fin 2) : (sec (ρ i) 1).Nonempty := by
  obtain ⟨x, h1, h2⟩ := exists_between (C.lt i)
  have hx : 0 < x := (C.pos i).trans h1
  have e : ‖(x : ℂ) * I‖ = x := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hx.le]
  exact ⟨x * I, by simpa using hx, by rw [e]; exact h1, by rw [e]; exact h2⟩

/-- **Every component of the domain holds both annuli.** -/
theorem ann_comp (C : Caps L ρ) {x : Sph} (hx : x ∈ dom L ρ) (i : Fin 2) :
    lsph (L i) '' sec (ρ i) 1 ⊆ connectedComponentIn (dom L ρ) x := by
  set K := connectedComponentIn (dom L ρ) x with hK
  have hKo : IsOpen K := C.dom_open.connectedComponentIn
  have hKs : K ⊆ dom L ρ := connectedComponentIn_subset _ _
  have hxK : x ∈ K := mem_connectedComponentIn hx
  -- the caps next to the component
  set T : Set Sph := K ∪ ⋃ j ∈ {j : Fin 2 | (lsph (L j) '' sec (ρ j) 1 ∩ K).Nonempty}, lsph (L j) '' hd (ρ j) with hT
  have hsub : ∀ j, (lsph (L j) '' sec (ρ j) 1 ∩ K).Nonempty → lsph (L j) '' sec (ρ j) 1 ⊆ K := by
    rintro j ⟨p, hp, hpK⟩
    have h1 := (C.ann_conn j).subset_connectedComponentIn hp (C.ann_sub j)
    rwa [← connectedComponentIn_eq hpK] at h1
  have hTo : IsOpen (half ∩ T) := by
    have e : half ∩ T = half ∩ (K ∪ ⋃ j ∈ {j : Fin 2 | (lsph (L j) '' sec (ρ j) 1 ∩ K).Nonempty}, lsph (L j) '' ball 0 1) := by
      ext p
      refine and_congr_right fun hp => or_congr_right' fun hpK => ?_
      constructor
      · intro h
        obtain ⟨j, hj, w, hw, e⟩ := mem_iUnion₂.1 h
        exact mem_iUnion₂.2 ⟨j, hj, w, mem_ball_zero_iff.2 (C.sub j hw).2, e⟩
      · intro h
        obtain ⟨j, hj, w, hw, rfl⟩ := mem_iUnion₂.1 h
        have hw1 := mem_ball_zero_iff.1 hw
        have h0 := ((C.dsc j).shalf hw1).1 hp
        refine mem_iUnion₂.2 ⟨j, hj, w, ⟨h0.le, not_lt.1 fun k => hpK (hsub j hj ⟨w, ⟨h0, k, hw1⟩, rfl⟩)⟩, rfl⟩
    rw [e]
    exact N17_2Far.isOpen_half.inter (hKo.union (isOpen_biUnion fun j _ => (C.dsc j).sopen isOpen_ball Subset.rfl))
  have hTc : half ∩ closure T ⊆ T := by
    rintro p ⟨hp, hpT⟩
    rw [hT, closure_union, (Set.toFinite _).closure_biUnion] at hpT
    rcases hpT with h | h
    · by_cases hpd : p ∈ dom L ρ
      · refine Or.inl ?_
        exact (isPreconnected_connectedComponentIn.subset_closure (subset_insert p K) (insert_subset h subset_closure)).subset_connectedComponentIn
          (mem_insert_of_mem _ hxK) (insert_subset hpd hKs) (mem_insert _ _)
      · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 fun k => hpd ⟨hp, k⟩)
        refine Or.inr (mem_iUnion₂.2 ⟨j, ?_, w, hw, rfl⟩)
        have hO : IsOpen (lsph (L j) '' ball 0 1) := (C.dsc j).sopen isOpen_ball Subset.rfl
        obtain ⟨q, ⟨v, hv, rfl⟩, hq⟩ := mem_closure_iff.1 h _ hO ⟨w, mem_ball_zero_iff.2 (C.sub j hw).2, rfl⟩
        have hv1 := mem_ball_zero_iff.1 hv
        have h1 := (C.mem_dom j hv1).1 (hKs hq)
        exact ⟨_, ⟨v, ⟨h1.1, h1.2, hv1⟩, rfl⟩, hq⟩
    · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
      rw [(C.cap_compact j).isClosed.closure_eq] at h
      exact Or.inr (mem_iUnion₂.2 ⟨j, hj, h⟩)
  have hall : half ⊆ T := by
    have h1 := half_pre.subset_of_closure_inter_subset hTo
      ⟨x, (hKs hxK).1, (hKs hxK).1, Or.inl hxK⟩ (by
        rintro p ⟨h1, h2⟩
        exact ⟨h2, hTc ⟨h2, closure_mono inter_subset_right h1⟩⟩)
    exact h1.trans inter_subset_right
  -- a point of the cap `i`
  have hc : ‖((ρ i : ℝ) : ℂ) * I‖ = ρ i := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (C.pos i).le]
  have hci : 0 < (((ρ i : ℝ) : ℂ) * I).im := by simpa using C.pos i
  have hci1 : ‖((ρ i : ℝ) : ℂ) * I‖ < 1 := by rw [hc]; exact C.lt i
  rcases hall (((C.dsc i).shalf hci1).2 hci) with h | h
  · exact absurd ((C.mem_dom i hci1).1 (hKs h)).2 (by rw [hc]; exact lt_irrefl _)
  · obtain ⟨j, hj, w, hw, e⟩ := mem_iUnion₂.1 h
    by_cases hij : i = j
    · subst hij; exact hsub i hj
    · exact absurd ⟨w, C.sub j hw, e⟩ (disjoint_left.1 (C.dis i j hij) ⟨_, ⟨hci.le, hci1⟩, rfl⟩)

theorem dom_conn (C : Caps L ρ) : IsConnected (dom L ρ) := by
  obtain ⟨w, hw⟩ := C.ann_nonempty 0
  have h0 : lsph (L 0) w ∈ dom L ρ := C.ann_sub 0 ⟨w, hw, rfl⟩
  refine ⟨⟨_, h0⟩, isPreconnected_of_forall _ fun x hx => ⟨connectedComponentIn (dom L ρ) x, connectedComponentIn_subset _ _,
    C.ann_comp hx 0 ⟨w, hw, rfl⟩, mem_connectedComponentIn hx, isPreconnected_connectedComponentIn⟩⟩

/-! ### The boundary -/

/-- A point of the closed half plane outside the open caps is a limit of the domain. -/
theorem mem_closure (C : Caps L ρ) {p : Sph} (hp : p ∈ closure half) (h : ∀ i, p ∉ lsph (L i) '' hd (ρ i)) : p ∈ closure (dom L ρ) := by
  have h1 : (⋃ i, lsph (L i) '' hd (ρ i))ᶜ ∈ 𝓝 p := C.caps_closed.isOpen_compl.mem_nhds (by simpa using h)
  refine mem_closure_iff_nhds.2 fun t ht => ?_
  obtain ⟨q, ⟨h2, h3⟩, h4⟩ := mem_closure_iff_nhds.1 hp _ (inter_mem ht h1)
  exact ⟨q, h2, h4, h3⟩

theorem closure_off (C : Caps L ρ) (i : Fin 2) {w : ℂ} (hw : ‖w‖ < ρ i) : lsph (L i) w ∉ closure (dom L ρ) := by
  have hO : IsOpen (lsph (L i) '' ball 0 (ρ i)) := (C.dsc i).sopen isOpen_ball (ball_subset_ball (C.lt i).le)
  intro h
  obtain ⟨_, ⟨v, hv, rfl⟩, hq⟩ := mem_closure_iff.1 h _ hO ⟨w, mem_ball_zero_iff.2 hw, rfl⟩
  have hv := mem_ball_zero_iff.1 hv
  exact lt_asymm hv ((C.mem_dom i (hv.trans (C.lt i))).1 hq).2

theorem closure_sub (_ : Caps L ρ) : closure (dom L ρ) ⊆ closure half := closure_mono sdiff_subset

theorem compl_eq : (dom L ρ)ᶜ = halfᶜ ∪ ⋃ i, lsph (L i) '' hd (ρ i) := by
  rw [dom, sdiff_eq, compl_inter, compl_compl]

theorem center_off (C : Caps L ρ) (i : Fin 2) : lsph (L i) 0 ∉ half := fun h => by
  have := ((C.dsc i).shalf (by simp)).1 h
  simp at this

theorem center_cap (C : Caps L ρ) (i : Fin 2) : lsph (L i) 0 ∈ lsph (L i) '' hd (ρ i) :=
  ⟨0, ⟨by simp, by simpa using (C.pos i).le⟩, rfl⟩

theorem compl_conn (C : Caps L ρ) : IsConnected (dom L ρ)ᶜ := by
  rw [compl_eq]
  have h1 : IsPreconnected (halfᶜ : Set Sph) := by
    have := punctured_preconnected (p := pt I) (by
      rintro ⟨z, hz, e⟩
      rw [OnePoint.coe_injective e] at hz
      exact absurd (show (I : ℂ).im < 0 from hz) (by simp)) (fun _ : Empty => (∅ : Set Sph)) (fun i => i.elim)
    rw [iUnion_of_empty, union_empty, sdiff_singleton_eq_self (show pt I ∉ (halfᶜ : Set Sph) from fun h => h ⟨I, by show 0 < (I : ℂ).im; simp, rfl⟩)] at this
    exact this
  refine ⟨⟨pole, Or.inl N17_2Comp.pole_not_mem_half⟩, ?_⟩
  have e : halfᶜ ∪ ⋃ i, lsph (L i) '' hd (ρ i) = ⋃ i, (halfᶜ ∪ lsph (L i) '' hd (ρ i)) := by rw [union_iUnion]
  rw [e]
  refine isPreconnected_iUnion ⟨pole, mem_iInter.2 fun i => Or.inl N17_2Comp.pole_not_mem_half⟩ fun i => ?_
  exact h1.union _ (C.center_off i) (C.center_cap i) ((hd_convex _).isPreconnected.image _
    ((C.dsc i).scont.mono fun _ hw => mem_ball_zero_iff.2 (C.sub i hw).2))

theorem compl_loc (C : Caps L ρ) : LocConn (dom L ρ)ᶜ := by
  have h : ∀ i, LocConn (lsph (L i) '' hd (ρ i)) := fun i => N11_4FrD.locConn_convex_image (hd_convex _) (hd_compact _)
    ((C.dsc i).scont.mono fun _ hw => mem_ball_zero_iff.2 (C.sub i hw).2)
  have e : (dom L ρ)ᶜ = (halfᶜ ∪ lsph (L 0) '' hd (ρ 0)) ∪ lsph (L 1) '' hd (ρ 1) := by
    rw [compl_eq, union_assoc]
    congr 1
    ext p
    simp [Fin.exists_fin_two]
  rw [e]
  have hh := N17_2Far.isOpen_half.isClosed_compl
  exact HydroTrack.locConn_union (hh.union (C.cap_compact 0).isClosed) (C.cap_compact 1).isClosed
    (HydroTrack.locConn_union hh (C.cap_compact 0).isClosed N15_3Acc.locConn_compl_half (h 0)) (h 1)

theorem comp (C : Caps L ρ) : IsComp ((dom L ρ)ᶜ)ᶜ (dom L ρ) := by
  rw [compl_compl]
  obtain ⟨z, hz⟩ := C.dom_conn.nonempty
  exact ⟨z, hz, (C.dom_conn.isPreconnected.connectedComponentIn hz).symm⟩

/-- A boundary point of the domain is seen once. -/
theorem punct (C : Caps L ρ) {p : Sph} (hp : p ∈ closure (dom L ρ)) : IsPreconnected ((dom L ρ)ᶜ \ {p}) := by
  rw [compl_eq]
  refine punctured_preconnected (fun h => ?_) _ fun i y hy hne => ?_
  · obtain ⟨q, ⟨y, hy, rfl⟩, w, hw, e⟩ := mem_closure_iff.1 (C.closure_sub hp) _
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)) h
    obtain rfl := OnePoint.coe_injective e
    exact lt_asymm (show w.im < 0 from hy) hw
  · have hcont := (C.dsc i).scont.mono fun w (hw : w ∈ hd (ρ i)) => mem_ball_zero_iff.2 (C.sub i hw).2
    by_cases h : p ∈ lsph (L i) '' hd (ρ i)
    · obtain ⟨w₀, hw₀, rfl⟩ := h
      have h0 : ‖w₀‖ = ρ i := le_antisymm hw₀.2 (not_lt.1 fun k => C.closure_off i k hp)
      have e : lsph (L i) '' hd (ρ i) \ {lsph (L i) w₀} = lsph (L i) '' (hd (ρ i) \ {w₀}) := by
        ext q
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hn⟩
          exact ⟨w, ⟨hw, fun k => hn (congrArg _ k)⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, fun k => hn ((C.dsc i).sinj (C.sub i hw).2 (C.sub i hw₀).2 k)⟩
      refine ⟨_, Subset.rfl, ?_, ⟨hy, hne⟩, lsph (L i) 0, ⟨C.center_cap i, fun k => ?_⟩, C.center_off i⟩
      · rw [e]
        exact (hd_punct h0).isPreconnected.image _ (hcont.mono sdiff_subset)
      · have := (C.dsc i).sinj (by simp) (C.sub i hw₀).2 k
        rw [← this, norm_zero] at h0
        exact (C.pos i).ne h0
    · exact ⟨_, fun q hq => ⟨hq, fun k => h ((show q = p from k) ▸ hq)⟩, (hd_convex _).isPreconnected.image _ hcont, hy,
        lsph (L i) 0, C.center_cap i, C.center_off i⟩

theorem zero_off (C : Caps L ρ) (i : Fin 2) : pt 0 ∉ lsph (L i) '' hd (ρ i) := fun ⟨w, hw, e⟩ =>
  C.zero i ⟨w, mem_ball_zero_iff.2 (C.sub i hw).2, e⟩

theorem pole_cap (_ : Caps L ρ) (i : Fin 2) : pole ∉ lsph (L i) '' hd (ρ i) := fun ⟨_, _, e⟩ => OnePoint.coe_ne_infty _ e

/-- **The strip chart of the domain.** -/
theorem exists_core (C : Caps L ρ) : ∃ f : SphereMap, StripChart f (dom L ρ) (pt 0) pole := by
  have hp0 : pt 0 ∉ dom L ρ := fun h => (N11_4Rga.mem_half.1 h.1).ne' (by simp)
  have hpp : pole ∉ dom L ρ := fun h => N17_2Comp.pole_not_mem_half h.1
  have hF := C.dom_open.isClosed_compl
  obtain ⟨f, hf⟩ := N77_3Fin.exists_chordChart hF.isCompact C.compl_conn ⟨pt 0, hp0, pole, hpp, OnePoint.coe_ne_infty 0⟩
    C.compl_loc C.comp ⟨C.mem_closure (mem_cl le_rfl) C.zero_off, hp0⟩ ⟨C.mem_closure N17_2Chart.pole_mem C.pole_cap, hpp⟩
    (OnePoint.coe_ne_infty 0)
  have hcl : ∀ u ∈ closure half, f u ∈ closure (dom L ρ) := fun u hu => (N77_3Fin.closure_eq hf.1) ▸ mem_image_of_mem _ hu
  refine ⟨f, hf, fun u hu v hv e => ?_⟩
  by_cases h : f u ∈ dom L ρ
  · have h1 : ∀ w ∈ closure half, f w ∈ dom L ρ → w ∈ half := fun w hw k =>
      by_contra fun k' => N77_3Fin.chart_out hpp hf hpp hw k' k
    exact hf.1.1.2.2.1.injOn (h1 u hu h) (h1 v hv (e ▸ h)) e
  · exact preimage_unique hF C.comp hf.1 h (C.punct (hcl u hu)) hu hv rfl e.symm

end Caps

end IGBlueprint.Lib.N11_4Avg
