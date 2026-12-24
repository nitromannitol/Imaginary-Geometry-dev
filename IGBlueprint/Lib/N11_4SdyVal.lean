import IGBlueprint.Lib.N11_4SdyOrd
import IGBlueprint.Lib.N11_4SdjWal
import IGBlueprint.Lib.N7_3FinTwo
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N27_4_MapArc

/-!
# Node 11.4, `StayStep`: the two walks beside a middle follow their banks

`up_val`, `down_val`: near an end without a stroke no wall value of the pass is positive. `stick_pair`: so the first walk follows the wall
to the top if its value there is at most `0`, and the second walk follows the first one to the bottom if the value there is at least `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N11_4Sdy

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht Rim rim_cases rim_real rim_sub cht_exchange)
open IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N12_2Fin (bp bp_cont bp_inj)
open IGBlueprint.Lib.N11_4Sdj (side1_of dch dch_cht dch_pole down_trace val_near)

variable {P : Profile} {d : ℝ} {s : Side} {x : Curve} {p : Pass}

/-- The values of the wall in the chart of the side disk. -/
theorem disk_val (hp : P.valid) (hd : P.clearEnds d) (hx : Middle x) (s : Side) {e : End} {r : ℝ} (hr : 0 < r)
    (h : (incident x s.sign).chart (bp s r) ∈ e.near d) : ((P.wall s).inSide (incident x s.sign)).val r = e.wallValue (P.wall s) := by
  obtain ⟨T, hT, hw⟩ := exists_disk hx s
  rw [hw _ (hp.1 _)]
  have h1 : (incident x s.sign).chart (bp s r) = bp s (T.symm r) := (hT.of hr.le).2
  have h0 : 0 < T.symm r := by
    refine lt_of_le_of_ne (hT.of hr.le).1 fun h2 => ?_
    have := T.apply_symm_apply r
    rw [← h2, hT.t0] at this
    exact hr.ne this
  rw [h1] at h
  rw [← val_near hp hd h0 h, ← N8_1Fin.mvU_val T _ (T.symm r), T.apply_symm_apply]

theorem up_val (hp : P.valid) (hd : P.clearEnds d) (hx : Middle x) (s : Side) {e : End} (h0 : e.wallValue (P.wall s) ≤ 0) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (h : ∀ r ∈ Ioo a b, (incident x s.sign).chart (bp s r) ∈ e.near d) :
    ∃ r ∈ Ioo a b, ((P.wall s).inSide (incident x s.sign)).val r ≤ 0 :=
  have h1 : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  ⟨_, h1, (disk_val hp hd hx s (by linarith) (h _ h1)).trans_le h0⟩

theorem down_val (hp : P.valid) (hd : P.clearEnds d) (hx : Middle x) (hu : p.data = (P.wall p.side).inSide (incident x p.side.sign))
    (hg : p.good) {e : End} (h0 : 0 ≤ e.wallValue (P.wall p.side)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : ∀ r ∈ Ioo a b, (incident x p.side.sign).chart (dch p (bp p.side.opp r)) ∈ e.near d) : ∃ r ∈ Ioo a b, p.down.data.val r ≤ 0 := by
  set c := (a + b) / 2 with hc
  have c0 : 0 < c := by rw [hc]; linarith
  have cb : c < b := by rw [hc]; linarith
  have hfin : ((fun m : ℝ × ℝ => m.1) '' {m | m ∈ p.remaining.steps}).Finite := Set.Finite.image _ (List.finite_toSet _)
  have h5 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (fun m : ℝ × ℝ => m.1) '' {m | m ∈ p.remaining.steps} :=
    compl_mem_ae_iff.2 (hfin.measure_zero _)
  obtain ⟨z, hz, h1, h2⟩ := N12_1Fin.ae_pick (hg.2.2.2.2.2.2.1.2.2.and (ae_restrict_of_ae h5)) (inv_nonneg.2 (c0.trans cb).le)
    ((inv_lt_inv₀ (c0.trans cb) c0).2 cb)
  have z0 : 0 < z := (inv_pos.2 (c0.trans cb)).trans hz.1
  have hy : z⁻¹ ∈ Ioo a b := ⟨lt_trans (by rw [hc]; linarith) ((lt_inv_comm₀ z0 c0).1 hz.2), (inv_lt_comm₀ (c0.trans cb) z0).1 hz.1⟩
  refine ⟨z⁻¹, hy, ?_⟩
  have h7 : p.down.data.val z⁻¹ = -p.remaining.val z := by
    have := flip_val' (data_of_remaining hg).1 (inv_pos.2 z0) fun m hm he => h2 ⟨m, hm, he.trans (inv_inv z)⟩
    rwa [inv_inv] at this
  rw [h7, h1, neg_nonpos]
  unfold Pass.exposed
  split_ifs with hO
  swap; · exact le_rfl
  obtain ⟨w, hw, e1⟩ := (show ∀ᶠ c in 𝓝 z, p.retained.chart (realPt (p.side.sign * c)) ∈ p.side.physicalRay from hO).self_of_nhds
  have hw : 0 < p.side.sign * w := hw
  have e2 : p.retained.chart (realPt (p.side.sign * z)) = bp p.side (p.side.sign * w) := by
    rw [← e1]; show _ = realPt _; rw [sgn]
  have e3 : |p.retained.atReal (p.side.sign * z)| = p.side.sign * w := by
    unfold Pocket.atReal
    rw [e2]
    show |((p.side.sign * (p.side.sign * w) : ℝ) : ℂ).re| = _
    rw [Complex.ofReal_re, abs_sgn, abs_of_pos hw]
  have e4 : dch p (bp p.side.opp z⁻¹) = bp p.side (p.side.sign * w) := by
    show p.retained.chart (exchange (realPt (p.side.opp.sign * z⁻¹))) = _
    rw [N13_1Fin.exch_sign (inv_ne_zero z0.ne'), N9_3Fin.opp_opp, inv_inv, e2]
  have h8 := h _ hy
  rw [e4] at h8
  rw [e3, hu, disk_val hp hd hx p.side hw h8]
  exact h0

theorem ray_simple (s : Side) : (alongRay s).Simple := (last_alongRay s).simple

/-- **The two paths of a pass beside a middle follow their banks.** -/
theorem stick_pair (hp : P.valid) (hd : P.clearEnds d) (hx : Middle x) (hk : ordinary p.k)
    (hu : p.data = (P.wall p.side).inSide (incident x p.side.sign)) (hv : p.data.valid) (hR : Regular p) (hR' : Regular p.down)
    (hg : p.good) (hg' : p.down.good) :
    (End.top.wallValue (P.wall p.side) ≤ 0 →
      Stick .top d (End.top.outward (alongRay p.side)) (p.arc.map (incident x p.side.sign).chart)) ∧
    (0 ≤ End.bottom.wallValue (P.wall p.side) →
      Stick .bottom d (p.arc.map (incident x p.side.sign).chart) (p.downArc.map (incident x p.side.sign).chart)) := by
  obtain ⟨T, hT, -⟩ := exists_disk hx p.side
  set D := (incident x p.side.sign).chart with hD
  have hS := side1_of hg
  have a1 : p.arc.trace ⊆ closure half := hg.2.1.2.2
  have a2 : p.downArc.trace ⊆ closure half := by
    rw [down_trace hg hg']
    exact image_subset_iff.2 fun q hq => (dch_cht hg).maps (hg'.2.1.2.2 hq)
  have t1 : (p.arc.map D).trace = D '' p.arc.trace := N19_2.trace_map_eq a1 hT.cht.cont
  have t2 : (p.downArc.map D).trace = D '' p.downArc.trace := N19_2.trace_map_eq a2 hT.cht.cont
  constructor
  · intro h0
    refine stick_of (F := D) (σ := p.side) hT.cht (N14_1.simple_rev (ray_simple _)) ?_ ?_ rfl hk hv hR hg t1 fun a b ha hab h => ?_
    · exact (N31_6.start_rev _).trans ((N14_1.alongRay_finish _).trans hT.inf.symm)
    · refine (rev_trace _).trans ((rim_trace _).trans ?_)
      ext q
      constructor
      · intro hq
        rcases rim_cases hq with rfl | ⟨v, hv, rfl⟩
        · exact ⟨pole, Or.inr (Or.inl rfl), hT.inf⟩
        · refine ⟨realPt (p.side.sign * T (p.side.sign * v)), rim_real (by rw [sgn]; exact hT.pos hv), ?_⟩
          rw [hT.bank _ hv, sgn]
      · rintro ⟨q, hq, rfl⟩
        rcases rim_cases hq with rfl | ⟨v, hv, rfl⟩
        · exact Or.inr (Or.inl hT.inf)
        · have h1 := (hT.of hv).2
          rw [sgn] at h1
          rw [h1]
          exact rim_real (by rw [sgn]; exact (hT.of hv).1)
    · rw [hu]; exact up_val hp hd hx p.side h0 ha hab h
  · intro h0
    have hF : Cht (D ∘ dch p) := hT.cht.comp (dch_cht hg)
    have e0 : (D ∘ dch p) pole = pt 0 := (congrArg D (dch_pole hg)).trans hT.zero
    refine stick_of (p := p.down) (F := D ∘ dch p) (σ := p.side.opp) hF ?_ ?_ ?_ rfl hk (N8_1Fin.flip_valid (data_of_remaining hg).1) hR' hg' ?_
      fun a b ha hab h => down_val hp hd hx hu hg h0 ha hab h
    · exact (N27_4.map_simple_trace isClosed_closure.isCompact a1 hT.cht.cont hT.cht.inj hg.2.2.1).1
    · rw [N6_4Fin.start_map_on a1 hT.cht.cont, hg.2.1.1, hT.zero, e0]
    · rw [t1, image_comp, ← side_image hS]
      show _ = D '' ((p.retained.chart ∘ exchange) '' Rim p.side.opp)
      rw [image_comp, exch_rim]
    · rw [t2, image_comp, down_trace hg hg']

end IGBlueprint.Lib.N11_4Sdy

end
