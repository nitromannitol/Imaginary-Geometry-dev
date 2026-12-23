import IGBlueprint.Lib.N65_3FinBiE
import IGBlueprint.Lib.N60_3FinAcc
import IGBlueprint.Lib.N57_2FinCev

/-!
# Node 65.3, `WallStep`: the chart of a late cut in the coordinate of the arms

`Scut d t Φ U`: `Φ` is a chart of the domain left at the time `t`; the domain is off the path up to this time, and its real points over the open half-plane are on this path.
`scut_of`: the chart of a `Cutting` is one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (Ph ph wp wp_wc wc_wp wc_im half_wc cover_wp cov_zero real_of out_half out_zero_half)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N63_7Fin (Fo cover_surj)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverInv_bijOn)
open IGBlueprint.Lib.N23_1Fin (AllGen traceSet traceSet_disjoint real_mem_liftSet)

/-- The path up to the time `t`, in the coordinate of the arms. -/
def pastIn (d : Fusion) (t : ℝ≥0) : Set Sph := (fun s => diskToHalf d.u (pt ((Fusion.r d).tip s))) '' Icc 0 t

/-- `Φ` is a chart of the domain left at the time `t`. -/
structure Scut (d : Fusion) (t : ℝ≥0) (Φ : SphereMap) (U : Region) : Prop where
  ext : Extended Φ half U
  sub : U ⊆ half
  mem : pt d.u ∈ U
  off : Disjoint U (pastIn d t)
  bdry : ∀ x ∈ closure half, x ∉ half → Φ x ∈ half → Φ x ∈ pastIn d t

/-- The chart of the cut in the coordinate of the arms. -/
def cch (c : OneCut) : SphereMap := c.f ∘ exchange

theorem cch_Fo (c : OneCut) (x : Sph) : cch c x = exchange (Fo c x) := (N3_2.exchange_exchange _).symm
theorem Fo_cch (c : OneCut) (x : Sph) : Fo c x = exchange (cch c x) := rfl

theorem cch_ext {c : OneCut} (h : N49_1Fin.Cu c) : Extended (cch c) half c.U := by
  have hT := N47_2Fin.turn_exchange
  obtain ⟨⟨h1, h2, h3, h4, -⟩, h6⟩ := h.extended
  have hm : MapsTo exchange half half := hT.maps
  have hb : BijOn exchange half half := ⟨hm, hT.inj.injOn, by rw [SurjOn, hT.image]⟩
  have hc : ContinuousOn (cch c) (closure half) := h6.comp hT.cont.continuousOn hT.maps'
  refine ⟨⟨h1, h2, h3.comp hb, hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩
  have hd : DifferentiableOn ℂ (localCoord c.f) H := h.ff_diff.congr fun z hz => h.f_coord hz
  have h7 : DifferentiableOn ℂ (localCoord (cch c)) H := N60_1Fin.hol_comp hd N60_1Fin.exchange_hol hm
  obtain ⟨w, hw, e⟩ := hz
  obtain rfl : w = z := OnePoint.coe_injective e
  exact (h7 w hw).differentiableAt (N49_1Fin.Cu.isOpen_H.mem_nhds hw)

/-- The chart of the cut under the cover: the point over the lifted chart. -/
theorem cch_cov {d d' : Fusion} {t : ℝ≥0} {c : OneCut} {O : Set ℂ} (hC : Cutting d t d' c O) (h0 : (Fusion.r d).W 0 = 2 * d.u.arg) {x : Sph}
    (hx : x ∈ closure half) (hx0 : x ≠ pt 0) :
    cch c (coverOut c.v x) = diskToHalf d.u (pt (Complex.exp (Complex.I * radialCoverInv (Fusion.r d).W t (wc x + (Fusion.r d).W t)))) := by
  rw [cch_Fo, ← hC.tgt', ← hC.cov x hx hx0]
  have e : Ph (Fusion.r d).W t x = wp (ph (Fusion.r d).W t (wc x)) := ite_eq_right hx0
  rw [e]
  show exchange (exchange (diskToHalf d.u (coverDisk d.u _))) = _
  rw [N3_2.exchange_exchange, cover_wp]
  congr 2
  unfold ph cis
  rw [← Complex.exp_add, h0]
  congr 1
  push_cast; ring

/-- **The chart of a cut.** -/
theorem scut_of {d d' : Fusion} {t : ℝ≥0} {c : OneCut} {O : Set ℂ} (hu : d.u ∈ H) (hA : AllGen (Fusion.r d).W) (h0 : (Fusion.r d).W 0 = 2 * d.u.arg)
    (hne : ∀ s, (Fusion.r d).tip s ≠ 0) (hC : Cutting d t d' c O) : Scut d t (cch c) c.U := by
  have hcu := hC.cu
  have hext := cch_ext hcu
  have hv := hcu.v_mem
  have hcl : closure D = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have htip : ∀ s, (Fusion.r d).tip s ∈ closure D := fun s => N23_1Fin.tip_mem_closure hA.cont (hA.gen0 s)
  have hdisc : ∀ {p : ℂ}, p ∈ closure D → pt p ∈ closure disc := fun hp => N47_2Fin.mem_cdisc.2 (by
    rwa [hcl, mem_closedBall_zero_iff] at hp)
  refine ⟨hext, hcu.U_half, ?_, disjoint_left.2 ?_, fun z hz hzn hh => ?_⟩
  · rw [← hC.tgt, ← hcu.f_centre]; exact hcu.f_image.mapsTo ⟨_, hv, rfl⟩
  · rintro w hw ⟨s, hs, e⟩
    obtain ⟨z, hz, rfl⟩ := hext.1.2.2.1.surjOn hw
    obtain ⟨x, hx, rfl⟩ := cover_surj hv (subset_closure hz)
    by_cases hx0 : x = pt 0
    · have e1 : cch c (coverOut c.v x) = diskToHalf d.u (pt 0) := by
        rw [hx0]
        show c.f (exchange (exchange (diskToHalf c.v (coverDisk c.v (pt 0))))) = _
        rw [N3_2.exchange_exchange, cov_zero]
        have e2 : ∀ v : ℂ, diskToHalf v (pt 0) = pt v := fun v => by
          rw [N33_1Fin.diskToHalf_pt zero_ne_one]; unfold N33_1Fin.dh; simp
        rw [e2, e2, hcu.f_centre, hC.tgt]
      have e3 := N47_2Fin.injOn_dth hu (hdisc (htip s)) (hdisc (subset_closure (mem_ball_self one_pos))) (e.trans e1)
      exact hne s (OnePoint.coe_injective e3)
    · have hxh : x ∈ half := by
        by_contra hn
        have h1 := real_of hx hn hx0
        have h2 : x = wp ((wc x).re : ℂ) := by
          rw [show (((wc x).re : ℝ) : ℂ) = wc x from Complex.ext (by simp) (by simpa using h1.symm), wp_wc hx0]
        have h3 := N57_2Fin.out_front hv (w := (wc x).re)
        rw [← h2, N17_2Far.isOpen_half.frontier_eq] at h3
        exact h3.2 hz
      have hb := (radialCoverInv_bijOn hA.cont (hA.gen0 t)).mapsTo (show 0 < (wc x + (Fusion.r d).W t).im by simpa using half_wc hxh)
      have hb' : Complex.exp (Complex.I * radialCoverInv (Fusion.r d).W t (wc x + (Fusion.r d).W t)) ∈ radialDomain (Fusion.r d).W t := hb
      rw [cch_cov hC h0 hx hx0] at e
      have e3 := N47_2Fin.injOn_dth hu (hdisc (htip s)) (hdisc (subset_closure (RadSew.radialDomain_subset_D hb'))) e
      refine traceSet_disjoint (hA.gen0 t) (Or.inr ⟨s, hs, ?_⟩) hb'
      exact OnePoint.coe_injective e3
  · obtain ⟨x, hx, rfl⟩ := cover_surj hv hz
    have hx0 : x ≠ pt 0 := fun e => hzn (e ▸ out_zero_half hv)
    have hxn : x ∉ half := fun h => hzn (out_half hv h)
    have h1 := real_of hx hxn hx0
    have h2 := real_mem_liftSet hA.cont (hA.gen0 t) hA.tip0.continuousOn ((wc x).re + (Fusion.r d).W t)
    have e1 : (((wc x).re + (Fusion.r d).W t : ℝ) : ℂ) = wc x + (Fusion.r d).W t := by
      push_cast; rw [show (((wc x).re : ℝ) : ℂ) = wc x from Complex.ext (by simp) (by simpa using h1.symm)]
    rw [e1] at h2
    rw [cch_cov hC h0 hx hx0] at hh ⊢
    rcases h2 with h3 | ⟨s, hs, e⟩
    · exfalso
      have h4 : ‖Complex.exp (Complex.I * radialCoverInv (Fusion.r d).W t (wc x + (Fusion.r d).W t))‖ = 1 := mem_sphere_zero_iff_norm.1 h3
      obtain ⟨q, hq, e⟩ := hh
      have h5 := N47_2Fin.dth_hd hu (show 0 ≤ q.im from le_of_lt hq)
      have h6 := OnePoint.coe_injective (N36_2Fin.inj_toHalf hu (h5.trans e))
      have h7 := N47_2Fin.norm_hd_lt hu hq
      rw [h6, h4] at h7; exact lt_irrefl _ h7
    · exact ⟨s, hs, by show diskToHalf d.u (pt (radialTip _ s)) = _; rw [e]⟩

end IGBlueprint.Lib.N65_3Fin
