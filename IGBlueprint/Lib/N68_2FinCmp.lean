import IGBlueprint.Lib.N68_2FinFlk
import IGBlueprint.Lib.N67_2FinBnd

/-!
# Node 68.2: the flank of a component (`flankStep`)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.ArcTurn (CTurns)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked)
open IGBlueprint.Lib.N31_8Fin (side_preconnected side_near side_open)

variable {γ : Side → ℝ → ℂ} {τ : Side → ℝ} {Y : Side → Curve} {u z : ℂ} {f : Flattening} {s : Side} {R : ℝ} {C : Region}

theorem half_open : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_H

theorem pt_half {v : ℂ} : pt v ∈ half ↔ v ∈ H := ⟨fun ⟨_, h, e⟩ => OnePoint.coe_injective e ▸ h, fun h => ⟨v, h, rfl⟩⟩

/-- A component of the half-plane off the arms, in the plane. -/
theorem room_of (h : Two γ u) (k : Pic γ τ Y) (hC : C ∈ componentsOf (half \ ((Y .left).trace ∪ (Y .right).trace))) : Room γ τ u (pt ⁻¹' C) := by
  obtain ⟨x, hx, rfl⟩ := hC
  set A := half \ ((Y .left).trace ∪ (Y .right).trace) with hA
  have hAo : IsOpen A := half_open.sdiff ((N9_8.isClosed_trace _).union (N9_8.isClosed_trace _))
  have hsub : connectedComponentIn A x ⊆ A := connectedComponentIn_subset _ _
  have hCo : IsOpen (connectedComponentIn A x) := hAo.connectedComponentIn
  have htr : ∀ s, (Y s).trace ⊆ (Y .left).trace ∪ (Y .right).trace := fun s => by cases s; exacts [subset_union_left, subset_union_right]
  refine ⟨k.time, k.real, hCo.preimage OnePoint.continuous_coe, ?_, fun v hv => pt_half.1 (hsub hv).1, fun s t ht hD => (hsub hD).2 (htr s ?_), fun v hv hvH => ?_⟩
  · obtain ⟨v, -, e⟩ := hx.1
    exact ⟨v, by show pt v ∈ connectedComponentIn A x; rw [show pt v = x from e]; exact mem_connectedComponentIn hx⟩
  · rw [k.trace]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  · by_contra hn
    have hvA : pt v ∈ A := ⟨pt_half.2 hvH, fun h1 => hn (by
      rcases h1 with h1 | h1 <;> rw [k.trace] at h1 <;> obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h1
      exacts [⟨.left, t, ht, OnePoint.coe_injective e⟩, ⟨.right, t, ht, OnePoint.coe_injective e⟩])⟩
    have hvo : IsOpen (pt ⁻¹' connectedComponentIn A (pt v)) := hAo.connectedComponentIn.preimage OnePoint.continuous_coe
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 hv.1 _ hvo (mem_connectedComponentIn hvA)
    have e1 := connectedComponentIn_eq (show pt w ∈ connectedComponentIn A (pt v) from w1)
    have e2 := connectedComponentIn_eq (show pt w ∈ connectedComponentIn A x from w2)
    refine hv.2 ?_
    have hDo : IsOpen (pt ⁻¹' connectedComponentIn A x) := hCo.preimage OnePoint.continuous_coe
    rw [hDo.interior_eq]
    show pt v ∈ connectedComponentIn A x
    rw [e2, ← e1]; exact mem_connectedComponentIn hvA

theorem jmp_arm (h : Two γ u) (hB : Band γ) (k : Pic γ τ Y) {D : Set ℂ} (d : Dsc γ u D f s z R) {t : ℝ} (ht : t ∈ Ioo 0 (τ s)) (e : γ s t = z) (s' : Side) :
    Jmp (γ s') f 0 (τ s') (if s' = s then 1 else 0) := by
  have hc := (h.cont s').mono (Icc_subset_Icc_right (k.time s').2.le)
  have hin : ∀ r ∈ Icc 0 (τ s'), r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨hr.1, hr.2.trans (k.time s').2.le⟩
  split_ifs with hs
  · subst hs
    refine jmp_count d.base d.lift 1 (τ s') {t} (Finset.card_singleton t) hc (k.time s').1.le (fun r => ?_) fun r hr => ?_
    · rw [Finset.mem_singleton]
      exact ⟨fun e1 => e1 ▸ ⟨Ioo_subset_Icc_self ht, e⟩, fun h1 => one_visit h hB d (hin r h1.1) h1.2 (hin t (Ioo_subset_Icc_self ht)) e⟩
    · rw [Finset.mem_singleton] at hr
      subst hr
      exact ⟨ht, (d.runs s' r (hin r (Ioo_subset_Icc_self ht)) e).2⟩
  · exact jmp_zero d.base hc (k.time s').1.le fun r hr e1 => hs (d.runs s' r (hin r hr) e1).1

/-- **The flank.** -/
theorem flank_of (h : Two γ u) (hB : Band γ) (k : Pic γ τ Y) (hC : C ∈ componentsOf (half \ ((Y .left).trace ∪ (Y .right).trace))) : Flank Y C := by
  have r := room_of h k hC
  obtain ⟨z, f, s, R, d, t, ht, e⟩ := exists_disc h r
  obtain ⟨N, hN, hNs, hm, hre, R', hR, hfar⟩ := small_disc h hB d (k.time s).2 ht e
  obtain ⟨a, ha, b, hb, q1, q2, q3⟩ := piece_of h k d e hN hNs hm hre hR hfar
  have hfr : ∀ v, pt v ∈ frontier C ↔ v ∈ frontier (pt ⁻¹' C) := fun v =>
    Set.ext_iff.1 (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe C) v
  refine ⟨s, a, ha, b, hb, q1, ?_, q3, fun E hE v hv hvA => ?_⟩
  · refine q2.trans ?_
    rintro _ ⟨v, ⟨v1, v2⟩, rfl⟩
    have h1 := v1.trans_le hR.2
    exact ⟨pt_half.2 (d.room v h1).1, (hfr v).2 ((d.line v h1).2 v2)⟩
  obtain ⟨v', ⟨v1, v2⟩, ev⟩ := q2 (image_mono Ioo_subset_Icc_self hvA)
  obtain rfl : v' = v := OnePoint.coe_injective ev
  obtain ⟨E1, E2, E3, -, E5⟩ := hE
  have hst : ∀ s, (Y s).start = pt u := fun s => by
    obtain ⟨φ, hφ, h1⟩ := k.clock s
    have := h1 0 ⟨le_rfl, zero_le_one⟩
    rw [hφ.zero, mul_zero, h.zero] at this; exact this
  have hfi : ∀ s, (Y s).finish ∉ half := fun s h2 => by
    obtain ⟨φ, hφ, h1⟩ := k.clock s
    have h3 := h1 1 ⟨zero_le_one, le_rfl⟩
    rw [hφ.one, mul_one] at h3
    exact k.real s (pt_half.1 (h3 ▸ h2))
  have hX : Ext Y E := ⟨fun s => by rw [hst, hst], E1, E2, E5⟩
  have hEh : ∀ p ∈ E.trace, p ∉ half := by
    rintro _ ⟨x, hx, rfl⟩ hp
    rcases hx.1.eq_or_lt with h1 | h1
    · refine hfi .right ?_
      rw [← E1]; show E.run 0 ∈ half; rw [h1]; exact hp
    rcases hx.2.eq_or_lt with h2 | h2
    · refine hfi .left ?_
      rw [← E2]; show E.run 1 ∈ half; rw [← h2]; exact hp
    · exact E3 ⟨x, ⟨h1, h2⟩, rfl⟩ hp
  have hEv : ∀ w ∈ H, ∀ x ∈ Icc (0 : ℝ) 1, value (E.run x) ≠ w := fun w hw x hx e1 => by
    have h1 : E.run x ≠ pole := fun e2 => E5 ⟨x, hx, e2⟩
    exact hEh _ ⟨x, hx, rfl⟩ (by rw [← N17_2Chart.pt_value h1, e1]; exact pt_half.2 hw)
  have hz : ‖f.F z‖ < R := by rw [d.base, norm_zero]; exact d.pos
  obtain ⟨ρ, hρ, hj⟩ := hX.jump h.cont (fun s => Ioo_subset_Icc_self (k.time s)) k.turn (jmp_arm h hB k d ht e)
    (jmp_zero d.base (N31_7Fin.continuousOn_value E5) zero_le_one (hEv z (d.room z hz).1))
  -- the two sides are off the loop
  have hoff : ∀ w, ‖f.F w‖ < R' → (f.F w).im ≠ 0 → ∀ s', ∀ x ∈ Icc (0 : ℝ) 1, γ s' x ≠ w := fun w hw him s' x hx e1 => by
    obtain ⟨rfl, h2⟩ := hfar s' x hx (by rw [e1]; exact hw)
    exact him (by rw [← e1]; exact hre x h2)
  have hside : ∀ e, ∀ w ∈ incidentSide f e R', ‖f.F w‖ < R' ∧ (f.F w).im ≠ 0 := fun e w hw => ⟨hw.1, fun h1 => by
    have h2 : e.sign * (f.F w).im < 0 := hw.2
    rw [h1, mul_zero] at h2; exact lt_irrefl _ h2⟩
  have htr : ∀ w, ‖f.F w‖ < R' → (f.F w).im ≠ 0 → ∀ s', pt w ∉ (Y s').trace := fun w hw him s' h1 => by
    rw [k.trace] at h1
    obtain ⟨_, ⟨x, hx, rfl⟩, e1⟩ := h1
    exact hoff w hw him s' x ⟨hx.1, hx.2.trans (k.time s').2.le⟩ (OnePoint.coe_injective e1)
  have hpole : pole ∉ (loop Y E).trace := fun h1 => by
    rcases hX.trace h1 with (h2 | h2) | h2
    · rw [k.trace] at h2; obtain ⟨w, -, e1⟩ := h2; exact OnePoint.coe_ne_infty w e1
    · exact E5 h2
    · rw [k.trace] at h2; obtain ⟨w, -, e1⟩ := h2; exact OnePoint.coe_ne_infty w e1
  have hloop : ∀ e, ∀ w ∈ incidentSide f e R', pt w ∉ (loop Y E).trace := fun e w hw h1 => by
    obtain ⟨w1, w2⟩ := hside e w hw
    rcases hX.trace h1 with (h2 | h2) | h2
    · exact htr w w1 w2 _ h2
    · exact hEh _ h2 (pt_half.2 (d.room w (w1.trans_le hR.2)).1)
    · exact htr w w1 w2 _ h2
  -- the index on the two sides
  have hidx : ∀ v ∈ incidentSide f .left R', ∀ w ∈ incidentSide f .right R',
      (loop Y E).indexAt v - (loop Y E).indexAt w = (if Side.right = s then (1 : ℤ) else 0) - (if Side.left = s then 1 else 0) := fun v hv w hw => by
    obtain ⟨v₀, w₀, a1, a2, a3, a4⟩ := side_pt f (lt_min hρ hR.1)
    have b1 := a1.trans_le (min_le_right ρ R')
    have b2 := a2.trans_le (min_le_right ρ R')
    have m1 : v₀ ∈ incidentSide f .left R' := ⟨b1, by simpa [Side.sign] using a3⟩
    have m2 : w₀ ∈ incidentSide f .right R' := ⟨b2, by simpa [Side.sign] using a4⟩
    rw [index_const hX.closed hpole (side_preconnected f .left R') (hloop .left) hv m1,
      index_const hX.closed hpole (side_preconnected f .right R') (hloop .right) hw m2,
      hj v₀ w₀ (a1.trans_le (min_le_left _ _)) (a2.trans_le (min_le_left _ _)) a3 a4 (fun s' x hx => ⟨hoff v₀ b1 a3.ne' s' x hx, hoff w₀ b2 a4.ne s' x hx⟩)
        fun x hx => ⟨hEv v₀ (d.room v₀ (b1.trans_le hR.2)).1 x hx, hEv w₀ (d.room w₀ (b2.trans_le hR.2)).1 x hx⟩]
    push_cast; rfl
  have hdis : ∀ e, Disjoint (incidentSide f e R') (incidentSide f e.opp R') := fun e => disjoint_left.2 fun w h1 h2 => by
    have h3 : e.sign * (f.F w).im < 0 := h1.2
    have h4 : e.opp.sign * (f.F w).im < 0 := h2.2
    cases e <;> simp only [Side.sign, Side.opp] at h3 h4 <;> linarith
  -- the component is on one side
  have hcomp : ∃ e, incidentSide f e R' ⊆ pt ⁻¹' C := by
    have hz' : ‖f.F z‖ < R' := by rw [d.base, norm_zero]; exact hR.1
    have hzf : z ∈ frontier (pt ⁻¹' C) := (d.line z hz).2 (by rw [d.base]; rfl)
    obtain ⟨p, p1, p2⟩ := mem_closure_iff.1 hzf.1 _ (isOpen_dsc f R') hz'
    have p3 : (f.F p).im ≠ 0 := fun h1 => ((d.line p (lt_of_lt_of_le p1 hR.2)).2 h1).2 (by rwa [r.opn.interior_eq])
    have hall : ∀ e, p ∈ incidentSide f e R' → incidentSide f e R' ⊆ pt ⁻¹' C := fun e he => by
      refine conn_sub (side_preconnected f e R') ⟨p, he, p2⟩ r.opn (disjoint_left.2 fun w h1 h2 => ?_)
      exact (hside e w h1).2 ((d.line w (h1.1.trans_le hR.2)).1 h2)
    rcases lt_or_gt_of_ne p3 with h1 | h1
    · exact ⟨.right, hall .right ⟨p1, by simpa [Side.sign] using h1⟩⟩
    · exact ⟨.left, hall .left ⟨p1, by simpa [Side.sign] using h1⟩⟩
  have hhalf : ∀ e, pt '' incidentSide f e R' ⊆ half \ ((Y .left).trace ∪ (Y .right).trace) := by
    rintro e _ ⟨w, hw, rfl⟩
    obtain ⟨w1, w2⟩ := hside e w hw
    exact ⟨pt_half.2 (d.room w (w1.trans_le hR.2)).1, fun h1 => h1.elim (htr w w1 w2 _) (htr w w1 w2 _)⟩
  have hcl : ∀ e, v' ∈ closure (incidentSide f e R') := fun e => mem_closure_iff.2 fun W hW hvW => side_near f e v1 v2 hW hvW
  refine ⟨incidentSide f s.opp R', incidentSide f s R', side_open _ _ _, side_open _ _ _, ⟨hcl _, hcl _⟩, (hdis s).symm, fun v hv w hw => ?_, ?_, ?_⟩
  · cases s
    · have := hidx w hw v hv
      simp at this; linarith
    · have := hidx v hv w hw
      simp at this; linarith
  · rw [image_union]; exact union_subset (hhalf _) (hhalf _)
  · obtain ⟨e, he⟩ := hcomp
    have h1 : e = s.opp ∨ e = s := by cases e <;> cases s <;> simp [Side.opp]
    rcases h1 with rfl | rfl
    · exact Or.inl (image_subset_iff.2 he)
    · exact Or.inr (image_subset_iff.2 he)

end IGBlueprint.Lib.N68_2Fin
