import IGBlueprint.Lib.N72_7FinFsiCro
import IGBlueprint.Lib.N72_7FinFsiPoc

/-!
# Node 72.7, `SideStep`: the edge does not leave along the wrong side

`Pic.excl`: the end of the edge `A` is not the stretch of the right side after the foot, run backwards. Else three disjoint connected sets would accumulate at
this stretch: the disk of the band, the pocket after the foot, and the domain of the edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (fr turn_fr)

theorem half_of_fr {x : ℝ} {z : Sph} (h : fr x z ∈ half) : z ∈ half := by
  rw [← (turn_fr x).image] at h
  obtain ⟨w, hw, e⟩ := h
  exact (turn_fr x).inj e ▸ hw

namespace Pic

variable {X L A : Curve} {Z : BankPair} {x c₀ τ v₀ v₁ q c q' : ℝ} (h : Pic X L Z x c₀ τ v₀ v₁ q)
include h

/-- A connected set off the right side is in the pocket or off it. -/
theorem stay {p : Pocket} (hp : p.ofChord L) (hf : c₀ ≤ p.first) {S : Region} (hS : IsPreconnected S) (hh : S ⊆ half) (hd : Disjoint S (Z .right).trace)
    (hn : ¬ Disjoint S (fr x '' onSphere p.dom)) : closure S ⊆ fr x '' closure (onSphere p.dom) := by
  have ho : IsOpen (fr x '' onSphere p.dom) := (frH x).isOpenMap _ (N6_6Region.dom_region hp).1
  have h1 : S ⊆ fr x '' onSphere p.dom := by
    refine N14_1.subset_of_frontier hS ho (fun w hw hfr => ?_) (not_disjoint_iff_nonempty_inter.1 hn)
    have h2 : w ∈ frH x '' frontier (onSphere p.dom) := by rw [(frH x).image_frontier]; exact hfr
    obtain ⟨z, hz, rfl⟩ := h2
    rw [(N6_6Region.dom_region hp).1.frontier_eq] at hz
    rcases N6_6Region.closed_cases hp hz.1 with h3 | h3 | ⟨t, ht, rfl⟩
    · exact hz.2 h3
    · obtain ⟨u, -, rfl⟩ := hp.2.2.2.2.2.1 h3
      exact N7_3Fin.realPt_not_half u (half_of_fr (hh hw))
    · exact disjoint_left.1 hd hw (h.right_sub ⟨hf.trans ht.1, ht.2.trans hp.2.2.1⟩)
  have h4 : closure (fr x '' onSphere p.dom) = fr x '' closure (onSphere p.dom) := ((frH x).image_closure _).symm
  exact h4 ▸ closure_mono h1

/-- The open band is off the rim. -/
theorem disk_rim {C : Chamber} (hC : C ∈ Z.disks) (hU : IsOpen C.U) : Disjoint C.U Z.rim := by
  rw [← h.edge, disjoint_left]
  intro z hz hz'
  exact hz'.2 (interior_maximal (occ hC) hU hz)

/-- **The edge does not leave along the wrong side.** -/
theorem excl (hc : Hit L x c₀ q c q') {D : Region} {r₀ : ℝ} {ψ : ℝ → ℝ} (hN : Close L A Z x c₀ v₁ q c r₀ X D ψ) (hanti : StrictAntiOn ψ (Icc r₀ 1)) : False := by
  have m0 : r₀ ∈ Icc r₀ 1 := ⟨le_rfl, hN.mem.2.le⟩
  have m1 : (1 : ℝ) ∈ Icc r₀ 1 := ⟨hN.mem.2.le, le_rfl⟩
  set e := ψ r₀ with he
  have hce : c < e := by rw [← hN.one]; exact hanti m0 m1 hN.mem.2
  have heI : e ∈ Icc c₀ 1 := hN.maps m0
  -- the stretch after the foot is on the edge
  have hcov : ∀ t ∈ Ioc c e, fr x (L.run t) ∈ half ∧ fr x (L.run t) ∈ closure D := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc' hN.mem.2.le hN.cont ⟨by rw [hN.one]; exact ht.1.le, ht.2⟩
    have hs1 : s ≠ 1 := fun e1 => by rw [e1, hN.one] at ht; exact ht.1.false
    rw [hN.run s hs]
    exact ⟨hN.up s ⟨hs.1, hs.2.lt_of_ne hs1⟩, hN.edge (N9_8.run_mem_trace A s)⟩
  obtain ⟨p, hp, hsd, hfc, hcc, hlow⟩ := h.pocket hc hce fun t ht => half_of_fr (hcov t ht).1
  have hf : c₀ ≤ p.first := by rw [hfc]; exact hc.mem.1.le
  have hpl : c < p.last := by rw [← hfc]; exact hp.2.1
  have hXr : (Z .right).trace ⊆ X.run '' Icc 0 v₁ := fun z hz => image_mono (Icc_subset_Icc_right h.tau.2.le) (h.rim_sub (Or.inr hz))
  -- the domain of the edge is off the pocket
  have hDQ : Disjoint D (fr x '' onSphere p.dom) := by
    by_contra hn
    have h1 := h.stay hp hf hN.conn hN.half (hN.offX.mono_right hXr) hn
    obtain ⟨ε, hε, hl⟩ := hN.line
    have hq := h.ext.neg
    have e0 : q' + x = (-q)⁻¹ := by rw [hc.eq, neg_neg, inv_inv]
    have e1 : (ε - q)⁻¹ < q' + x := by rw [e0]; exact inv_strictAnti₀ (by linarith) (by linarith)
    have e2 : 0 < (ε - q)⁻¹ := inv_pos.2 (by linarith)
    set y := (max 0 ((ε - q)⁻¹ - x) + q') / 2 with hy
    have hm : max 0 ((ε - q)⁻¹ - x) < q' := max_lt hc.pos (by linarith)
    have hy0 : 0 < y := by have := le_max_left 0 ((ε - q)⁻¹ - x); have := hc.pos; linarith
    have hyq : y < q' := by linarith
    have hyx : (ε - q)⁻¹ < y + x := by have := le_max_right 0 ((ε - q)⁻¹ - x); linarith
    have hyp : 0 < y + x := e2.trans hyx
    have h2 : realPt (-(y + x)⁻¹) ∈ closure D := hl ⟨_, ⟨by
      have := inv_strictAnti₀ e2 hyx
      rw [inv_inv] at this; linarith, by
      have := inv_strictAnti₀ hyp (show y + x < q' + x by linarith)
      rw [hc.eq]; linarith⟩, rfl⟩
    obtain ⟨z, hz, e3⟩ := h1 h2
    rw [← fr_real hyp.ne'] at e3
    exact hlow y hy0 hyq ((turn_fr x).inj e3 ▸ hz)
  -- the disk of the band
  have hqr : fr x (L.run c) = realPt q := by rw [hc.run, hc.img]
  have hqR : realPt q ∈ (Z .right).trace := hqr ▸ h.right_sub ⟨hc.mem.1.le, hc.mem.2.le⟩
  obtain ⟨C, ⟨hC, hqC⟩, -⟩ := h.ord.2.2.2.1 .right (realPt q) ⟨hqR, fun h1 => h.not_left h1.1⟩
  obtain ⟨-, -, hpr, F, hF, hbk⟩ := id hC
  have hFc : ContinuousOn F (closure half) := hF.1.1.2
  have hFb : BijOn F half C.U := hF.1.1.1.2.2.1
  have hPo : IsOpen C.U := hF.1.1.1.2.1.1
  have hPc : IsPreconnected C.U := hF.1.1.1.2.1.2.isPreconnected
  have hne : C.leave ≠ C.enter := fun e1 => by
    rw [← hF.1.2.1, ← hF.1.2.2] at e1
    exact (N42_1Fin.realPt_ne_pole 0) (by rw [← hF.2 N6_6.pt_zero_mem_closure_half N4_5.pole_mem_closure_half e1]; simp [realPt])
  have hPrim := h.disk_rim hC hPo
  have hFcl : ∀ r : ℝ, F (realPt r) ∈ closure C.U := fun r => by
    rw [← hFb.image_eq]
    exact ((hFc _ (N7_3Fin.realPt_mem r)).mono subset_closure).mem_closure_image (N7_3Fin.realPt_mem r)
  obtain ⟨O, hO, hqO, hOs⟩ := open_arc (h.ord.1 .right).1 (hpr .right) hne hqC
  have hMc : Continuous fun t => fr x (L.run t) := (turn_fr x).cont.comp (N17_2Window.continuous_run L)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hO.preimage hMc) c (show fr x (L.run c) ∈ O by rw [hqr]; exact hqO)
  -- near the time of the foot the right side is on the bank of the disk
  have hnear : ∀ t ∈ Icc c₀ 1, |t - c| < δ → ∃ r : ℝ, F (realPt r) = fr x (L.run t) := fun t ht htc => by
    have h1 : fr x (L.run t) ∈ bank F .right := by
      rw [hbk .right]
      exact hOs ⟨hb (show t ∈ Metric.ball c δ by rwa [Metric.mem_ball, Real.dist_eq]), h.right_sub ht⟩
    obtain ⟨_, ⟨r, -, rfl⟩, e1⟩ := h1
    exact ⟨r, e1⟩
  have hPQ : Disjoint C.U (fr x '' onSphere p.dom) := by
    by_contra hn
    have h1 := h.stay hp hf hPc (h.dsk C hC) (hPrim.mono_right fun _ hz => Or.inr hz) hn
    set t := max c₀ (c - δ / 2) with ht
    have ht1 : t < c := max_lt hc.mem.1 (by linarith)
    have ht2 : t ∈ Icc c₀ 1 := ⟨le_max_left _ _, ht1.le.trans hc.mem.2.le⟩
    obtain ⟨r, hr⟩ := hnear t ht2 (by have := le_max_right c₀ (c - δ / 2); rw [abs_lt]; constructor <;> linarith)
    obtain ⟨z, hz, e1⟩ := h1 (hFcl r)
    rw [hr] at e1
    have h2 := (N6_6Region.run_mem hp h.smp ⟨h.mem.1.trans ht2.1, ht2.2⟩).1 ((turn_fr x).inj e1 ▸ hz)
    rw [hfc] at h2
    linarith [h2.1]
  -- two times after the foot
  set w := min (min e p.last) (c + δ) with hw
  have hcw : c < w := lt_min (lt_min hce hpl) (by linarith)
  have hwe : w ≤ e := (min_le_left _ _).trans (min_le_left _ _)
  have hwl : w ≤ p.last := (min_le_left _ _).trans (min_le_right _ _)
  have hwd : w ≤ c + δ := min_le_right _ _
  set t₁ := (3 * c + w) / 4 with ht1
  set t₂ := (c + w) / 2 with ht2
  have a1 : c < t₁ := by linarith
  have a2 : t₁ < t₂ := by linarith
  have a3 : t₂ < w := by linarith
  have hsub : ∀ t ∈ Icc t₁ t₂, t ∈ Ioc c e ∧ t ∈ Icc c₀ 1 := fun t ht => ⟨⟨a1.trans_le ht.1, by linarith [ht.2]⟩, by linarith [ht.1, hc.mem.1], by linarith [ht.2, heI.2]⟩
  have hbank : ∀ t ∈ Icc t₁ t₂, ∃ s : ℝ, p.chart (realPt s) = L.run t := fun t ht => by
    have h1 : L.run t ∈ (p.arc L).openTrace := by
      show L.run t ∈ (L.part p.first p.last).openTrace
      rw [N15_1.openTrace_part' h.smp hp.1 hp.2.1 hp.2.2.1, hfc]
      exact ⟨t, ⟨a1.trans_le ht.1, by linarith [ht.2]⟩, rfl⟩
    rw [← hp.2.2.2.2.2.2.2.1] at h1
    obtain ⟨_, ⟨s, -, rfl⟩, e1⟩ := h1
    exact ⟨s, e1⟩
  have n1 : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, a2.le⟩
  have n2 : t₂ ∈ Icc t₁ t₂ := ⟨a2.le, le_rfl⟩
  have hdl : ∀ t ∈ Icc t₁ t₂, |t - c| < δ := fun t ht => by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨r₁, hr1⟩ := hnear t₁ (hsub _ n1).2 (hdl _ n1)
  obtain ⟨r₂, hr2⟩ := hnear t₂ (hsub _ n2).2 (hdl _ n2)
  obtain ⟨s₁, hs1⟩ := hbank t₁ n1
  obtain ⟨s₂, hs2⟩ := hbank t₂ n2
  have hG := hp.2.2.2.2.1
  have hMr : (fun t => fr x (L.run t)) '' Icc t₁ t₂ ⊆ (Z .right).trace := image_subset_iff.2 fun t ht => h.right_sub (hsub t ht).2
  obtain ⟨ε, hε, hl⟩ := hN.line
  have mid : (t₁ + t₂) / 2 ∈ Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
  refine two_sides (P := C.U) (Q := fr x '' onSphere p.dom) (D := D) (F := F) (G := fr x ∘ p.chart) (M := fun t => fr x (L.run t)) (r₁ := r₁) (r₂ := r₂)
    (s₁ := s₁) (s₂ := s₂) (q := q) (y := q - ε / 2) a2 (h.dsk C hC)
    (image_subset_iff.2 fun z hz => (turn_fr x).maps (N6_6Region.dom_in hp hz).1) hN.half hPc
    ((N6_6Region.dom_region hp).2.isPreconnected.image _ (turn_fr x).cont.continuousOn) hN.conn ?_ ?_ (hl ⟨_, ⟨by linarith, by linarith⟩, rfl⟩)
    hPQ (hN.offZ.symm.mono_left (occ hC)) hDQ.symm hMc.continuousOn (fun s hs t ht e1 => ?_) (fun t ht => (hcov t (hsub t ht).1).1)
    (hPrim.mono_right (hMr.trans fun _ hz => Or.inr hz)) ?_ (hN.offX.mono_right (hMr.trans hXr))
    hFc hF.2 hFb.mapsTo ((turn_fr x).cont.comp_continuousOn hG.1.1.2) ((turn_fr x).inj.comp_injOn hG.2)
    (fun z hz => mem_image_of_mem _ (hG.1.1.1.2.2.1.mapsTo hz)) hr1 hr2 (congrArg (fr x) hs1) (congrArg (fr x) hs2) _ mid
    (hcov _ (hsub _ (Ioo_subset_Icc_self mid)).1).2
  · obtain ⟨r, hr⟩ := hnear c ⟨hc.mem.1.le, hc.mem.2.le⟩ (by rw [sub_self, abs_zero]; exact hδ)
    rw [← hqr, ← hr]; exact hFcl r
  · rw [← hqr]
    exact ((turn_fr x).cont.continuousWithinAt).mem_closure_image hcc
  · have b1 := (hsub s hs).2
    have b2 := (hsub t ht).2
    exact h.smp ⟨h.mem.1.trans b1.1, b1.2⟩ ⟨h.mem.1.trans b2.1, b2.2⟩ ((turn_fr x).inj e1)
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨t, -, e1⟩
    exact (N6_6Region.dom_in hp hz).2 ((turn_fr x).inj e1 ▸ N9_8.run_mem_trace L t)

end Pic

end IGBlueprint.Lib.N72_7Fin.Fot
