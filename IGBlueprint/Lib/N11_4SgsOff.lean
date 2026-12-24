import IGBlueprint.Lib.N11_4SdgCut
import IGBlueprint.Lib.N11_4SdyVal

/-!
# Node 11.4, `GoodStepW`: `OffStep`

`near_up`, `near_down`: a point of the bank of the pass which is near the far end lies on the wall, and the wall value of the pass there is
positive. `offStep`: so the pass is not stopped in the tube of the far box, and the gate does not meet the bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N11_4Sgs

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Rim rim_cases rim_real rim_sub cht_exchange)
open IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N12_2Fin (bp bp_cont bp_inj)
open IGBlueprint.Lib.N11_4Sdy (disk_val)
open IGBlueprint.Lib.N11_4Sdj (Geo Before V_act act_box)
open Strand (Based)

variable {P : Profile} {d : ℝ} {s : Side} {x y a : Curve} {v : Wall}

theorem rim_not_half {q : Sph} (h : q ∈ Rim s) : q ∉ half := by
  rcases rim_cases h with rfl | ⟨x, -, rfl⟩
  · rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  · exact realPt_not_half x

theorem near_up (hp : P.valid) (hd : P.clearEnds d) (hx : Middle x) {e : End} (h0 : 0 < e.wallValue (P.wall s)) {r : ℝ} (hr : 0 < r)
    (h : pch s x (bp s r) ∈ e.near d) : 0 < ((P.wall s).inSide (incident x s.sign)).val r := by
  rw [disk_val hp hd hx s hr h]; exact h0

theorem disk_rim (hx : Middle x) {r : ℝ} (hr : 0 ≤ r) : pch s x (bp s r) ∈ Rim s := by
  obtain ⟨T, hT, -⟩ := exists_disk hx s
  obtain ⟨h1, h2⟩ := hT.of hr
  have h2 : pch s x (bp s r) = realPt (s.sign * T.symm r) := h2
  rw [h2]; exact rim_real (by rw [sgn]; exact h1)

theorem near_down (hp : P.valid) (hd : P.clearEnds d) (hx : Middle x) {e : End} (h0 : e.wallValue (P.wall s) < 0)
    (B : Beside s (P.wall s) x y a v) (hy : y.trace ∩ e.near d ⊆ closure s.physicalRay) {r : ℝ} (hr : 0 < r)
    (h : (pch s x ∘ (incident a s.opp.sign).chart ∘ exchange) (bp s.opp r) ∈ e.near d) :
    (pch s x ∘ (incident a s.opp.sign).chart ∘ exchange) (bp s.opp r) ∈ Rim s ∧ 0 < v.flip.val r := by
  obtain ⟨T, hT, -⟩ := exists_disk hx s
  have hS : Side1 s a (incident a s.opp.sign) := (side1_incident ⟨B.chord.1, B.chord.2.2, B.off⟩ B.simple B.chord.2.1).2
  set R := incident a s.opp.sign with hRd
  have hD : N9_3Fin.Cht (pch s x) := hT.cht
  have hF : N9_3Fin.Cht (R.chart ∘ exchange) := hS.emb.cht.comp cht_exchange
  have hG : N9_3Fin.Cht (pch s x ∘ R.chart ∘ exchange) := hT.cht.comp hF
  have ex : ∀ t : ℝ, 0 < t → exchange (bp s.opp t) = bp s t⁻¹ := fun t ht => by
    show exchange (realPt (s.opp.sign * t)) = _
    rw [N13_1Fin.exch_sign ht.ne', N9_3Fin.opp_opp]; rfl
  -- a point of the bank near the end
  have key : ∀ t : ℝ, 0 < t → (pch s x ∘ R.chart ∘ exchange) (bp s.opp t) ∈ e.near d →
      (pch s x ∘ R.chart ∘ exchange) (bp s.opp t) ∈ Rim s ∧ ∃ w : ℝ, 0 < w ∧ R.chart (bp s t⁻¹) = bp s w := fun t ht hn => by
    have h1 : R.chart (bp s t⁻¹) ∈ a.trace := by
      rw [← side_image hS]; exact ⟨_, rim_real (by rw [sgn]; exact (inv_pos.2 ht).le), rfl⟩
    have h2 : (pch s x ∘ R.chart ∘ exchange) (bp s.opp t) = pch s x (R.chart (bp s t⁻¹)) := congrArg (fun q => pch s x (R.chart q)) (ex t ht)
    have h3 : (pch s x ∘ R.chart ∘ exchange) (bp s.opp t) ∈ Rim s := by
      rw [← N10_7Fin.closure_ray]
      refine hy ⟨?_, hn⟩
      rw [← B.map, N19_2.trace_map_eq B.chord.2.2 hD.cont, h2]
      exact ⟨_, h1, rfl⟩
    refine ⟨h3, ?_⟩
    rw [h2] at h3
    have ne : R.chart (bp s t⁻¹) ≠ pt 0 ∧ R.chart (bp s t⁻¹) ≠ pole := by
      constructor
      · intro h4
        rw [← hS.ends.1, ← realPt_zero] at h4
        have := (mul_eq_zero.1 (realPt_inj (hS.emb.cht.inj (realPt_mem _) (realPt_mem _) h4))).resolve_left (sign_ne _)
        exact (inv_pos.2 ht).ne' this
      · intro h4
        rw [← hS.ends.2] at h4
        exact OnePoint.coe_ne_infty _ (hS.emb.cht.inj (realPt_mem _) N17_2Chart.pole_mem h4)
    rcases rim_cases h3 with h4 | ⟨z, hz, h4⟩
    · exact absurd (hT.cht.inj (B.chord.2.2 h1) N17_2Chart.pole_mem (h4.trans hT.inf.symm)) ne.2
    · have h5 := hT.bank _ hz
      rw [sgn] at h5
      have h6 := hT.cht.inj (B.chord.2.2 h1) (realPt_mem _) (h4.trans h5.symm)
      refine ⟨_, lt_of_le_of_ne (hT.pos hz) fun h7 => ne.1 ?_, h6⟩
      rw [h6, ← h7, mul_zero, realPt_zero]
  refine ⟨(key r hr h).1, ?_⟩
  have hc : Continuous fun t => (pch s x ∘ R.chart ∘ exchange) (bp s.opp t) := hG.cont.comp_continuous (bp_cont _) fun _ => realPt_mem _
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 ((N12_2Fin.near_open e d).preimage hc) r h
  obtain ⟨r', hr', h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (val_right v.flip r)
  have hr' : r < r' := hr'
  set b := min r' (r + ε) with hb
  have rb : r < b := lt_min hr' (by linarith)
  have b0 := hr.trans rb
  have hfin : ((fun m : ℝ × ℝ => m.1) '' {m | m ∈ v.steps}).Finite := Set.Finite.image _ (List.finite_toSet _)
  have h5 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (fun m : ℝ × ℝ => m.1) '' {m | m ∈ v.steps} := compl_mem_ae_iff.2 (hfin.measure_zero _)
  obtain ⟨z, hz, h3, h4⟩ := N12_1Fin.ae_pick (B.wall.and (ae_restrict_of_ae h5)) (inv_nonneg.2 b0.le) ((inv_lt_inv₀ b0 hr).2 rb)
  have z0 : 0 < z := (inv_pos.2 b0).trans hz.1
  have z1 : r < z⁻¹ := (lt_inv_comm₀ z0 hr).1 hz.2
  have z2 : z⁻¹ < b := (inv_lt_comm₀ b0 z0).1 hz.1
  have near : ∀ t, r < t → t < b → (pch s x ∘ R.chart ∘ exchange) (bp s.opp t) ∈ e.near d := fun t h6 h7 =>
    h1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [h7.trans_le (min_le_right _ _)])
  have h6 : v.flip.val r = -v.val z := by
    rw [← (h2 ⟨z1, z2.trans_le (min_le_left _ _)⟩ : v.flip.val z⁻¹ = v.flip.val r)]
    have := flip_val' B.valid (inv_pos.2 z0) fun m hm he => h4 ⟨m, hm, he.trans (inv_inv z)⟩
    rwa [inv_inv] at this
  have h7 : ∀ᶠ q in 𝓝 z, R.chart (realPt (s.sign * q)) ∈ s.physicalRay := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with q hq
    have q0 : 0 < q := (inv_pos.2 b0).trans hq.1
    obtain ⟨-, w, hw, e1⟩ := key q⁻¹ (inv_pos.2 q0) (near _ ((lt_inv_comm₀ q0 hr).1 hq.2) ((inv_lt_comm₀ b0 q0).1 hq.1))
    rw [inv_inv] at e1
    rw [show R.chart (realPt (s.sign * q)) = bp s w from e1]
    exact N11_4Sdj.bp_ray hw
  obtain ⟨-, w, hw, e1⟩ := key z⁻¹ (inv_pos.2 z0) (near _ z1 z2)
  have h8 := near _ z1 z2
  have h9 : (pch s x ∘ R.chart ∘ exchange) (bp s.opp z⁻¹) = pch s x (R.chart (bp s z⁻¹⁻¹)) :=
    congrArg (fun q => pch s x (R.chart q)) (ex _ (inv_pos.2 z0))
  rw [h9, e1] at h8
  rw [inv_inv] at e1
  have e3 : |R.atReal (s.sign * z)| = w := by
    unfold Pocket.atReal
    rw [show R.chart (realPt (s.sign * z)) = bp s w from e1]
    show |((s.sign * w : ℝ) : ℂ).re| = _
    rw [Complex.ofReal_re, abs_sgn, abs_of_pos hw]
  rw [h6, h3, ite_eq_left h7, e3, disk_val hp hd hx s hw h8]
  exact neg_pos.2 h0

/-- **`OffStep` holds.** -/
theorem offStep : OffStep := by
  intro A Φ Dm hp G B₁ ok hb x y w φ hx hy B
  obtain ⟨e1, e2⟩ := gt_eq B₁ ok hb
  have L0 := G.pos
  have hw := (act_box hb).2
  have O := G.tube Φ.b hw
  have hd : Φ.p.clearEnds (Φ.h Φ.b - 40 * Φ.L) := N11_4Sdj.clear_mono ok.clear (sub_le_sub_right
    ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) L0.le)).trans (le_max_left _ _)) _)
  have hF : Φ.F₁.F.outer = (N11_4Sdj.lbl Φ Φ.b).broad := by
    have hw' : Φ.J₁.e.wallValue (Φ.J₁.p.wall Φ.s) ≠ 0 := by rw [B₁.at_, B₁.prof]; exact hw
    rw [show N11_4Sdj.lbl Φ Φ.b = Φ.J₁.A.edge Φ.J₁.h Φ.s from ok.tied₁.edges Φ.s]
    exact (B₁.ok.models.edgeBox Φ.J₁.h Φ.s hw').outer
  have key : ∀ r : ℝ, 0 < r → φ (realPt ((sd Φ).sign * r)) ∈ closure half ∧ (φ (realPt ((sd Φ).sign * r)) ∈ Φ.b.near (Φ.h Φ.b - 40 * Φ.L) →
      φ (realPt ((sd Φ).sign * r)) ∈ Rim Φ.s ∧ 0 < w.val r) := by
    intro r hr
    cases hi : Φ.i
    · obtain ⟨a, v, Be, rfl, rfl⟩ := B.down hi
      have es : sd Φ = Φ.s.opp := by unfold sd; rw [hi]; rfl
      have h' : Φ.b.wallValue (Φ.p.wall Φ.s) < 0 := by unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact hb
      obtain ⟨T, hT, -⟩ := exists_disk hx.1 Φ.s
      have hS := (side1_incident ⟨Be.chord.1, Be.chord.2.2, Be.off⟩ Be.simple Be.chord.2.1).2
      rw [es]
      refine ⟨hT.cht.maps ((hS.emb.cht.comp cht_exchange).maps (realPt_mem _)), fun hn => ?_⟩
      refine near_down hp hd hx.1 h' Be ?_ hr hn
      have := ((hy hi).2.2.1 Φ.b h'.le).1
      rwa [N11_4Rdn.trace_outward] at this
    · obtain ⟨rfl, rfl⟩ := B.up hi
      have es : sd Φ = Φ.s := by unfold sd; rw [hi]; rfl
      have h' : 0 < Φ.b.wallValue (Φ.p.wall Φ.s) := by unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact hb
      rw [es]
      have h1 := disk_rim (s := Φ.s) hx.1 hr.le
      exact ⟨rim_sub _ h1, fun hn => ⟨h1, near_up hp hd hx.1 h' hr hn⟩⟩
  constructor
  · intro r hr hv i hi hm
    obtain ⟨k1, k2⟩ := key r hr
    rw [hF] at hi hm
    rw [B₁.at_, e1] at hm
    have hc : N11_4Rdn.zm Φ.b (Φ.h Φ.b) (φ (realPt ((sd Φ).sign * r))) ∈ closure half := N7_4.mapsTo_dilation (Real.exp_pos _) k1
    have h1 := (N11_4.zoom_mem_near _ _ _ _).1 (O.broad i hi ⟨hm, hc⟩)
    have h2 := (k2 (N11_4Rdn.near_mono (by linarith) h1)).2
    linarith
  · intro r hr hm
    rw [← e2, (V_act (act_box hb).1).1] at hm
    have h1 := (key r hr).2 (gate_sub O.box O.area L0 _ hm)
    obtain ⟨q, hq, e⟩ := hm
    refine rim_not_half h1.1 ?_
    rw [← e]
    exact (dilationHomeo_mem_half (Real.exp_pos _) q).2 (O.box.2.2 (image_mono (fun _ h => h.1) hq))

end IGBlueprint.Lib.N11_4Sgs

end
