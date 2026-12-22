import IGBlueprint.Lib.N7_4FinAL
import IGBlueprint.Lib.N9_4FinRatio
import IGBlueprint.Lib.N7_3FinTurnB

/-!
# Node 7.4: reversed lines and scaled starts

`ends_side`: the pocket of the reversed line is the reversed pocket, up to a dilation. `VV_scale`: the value
of a pass started from a dilated word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Trav Emb Walk Side1 near seen realPt_mem sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {u : Wall} {m : Curve}

/-- A constant piece at the start is invisible. -/
theorem const_join_all (c : Curve) : (Curve.const c.start).join c = c := by
  have e : Curve.ofFun c.run = c := by
    rw [N1_2.ofFun_eq_ofRaw (q := c.rep) fun u => (N1_2.run_eq_rep c u).symm, N17_2Chart.ofRaw_rep]
  have h1 : (Curve.const c.start).join c = Curve.ofFun (c.run ∘ fun t : ℝ => max 0 (2 * t - 1)) := by
    refine N17_2Chart.ofFun_congr fun u => ?_
    by_cases h : (u : ℝ) ≤ 1 / 2
    · simp only [h, ite_true, Function.comp_apply]
      have h2 : (Curve.const c.start).run (2 * u) ∈ (Curve.const c.start).trace :=
        ⟨_, ⟨by linarith [u.2.1], by linarith⟩, rfl⟩
      rw [DefectA06.trace_const] at h2
      rw [show (Curve.const c.start).run (2 * u) = c.start from h2, max_eq_left (by linarith)]
      rfl
    · simp only [h, ite_false, Function.comp_apply]
      rw [max_eq_right (by linarith)]
  rw [h1, StrongMarkov.ofFun_comp' (N17_2Window.continuous_run c).continuousOn
    (fun u hu => ⟨le_max_left _ _, max_le zero_le_one (by linarith [hu.2])⟩)
    (by fun_prop) (fun a _ b _ hab => max_le_max_left _ (by linarith)) (by norm_num) (by norm_num), e]

theorem exch_exch (p : Sph) : exchange (exchange p) = p := N3_2.exchange_exchange p

/-- The conjugate of a chart by the exchange of the ends. -/
theorem emb_conj {f : SphereMap} (h : Emb f) (h0 : f (pt 0) = pt 0) : Emb (exchange ∘ f ∘ exchange) := by
  have h1 := N9_3Fin.Cht.comp N9_3Fin.cht_exchange (N9_3Fin.Cht.comp h.cht N9_3Fin.cht_exchange)
  refine ⟨h1.cont, h1.inj, ?_, h1.up, h1.diff⟩
  show exchange (f (exchange pole)) = pole
  rw [N17_2Ends.exchange_pole, h0, N17_2Ends.exchange_pt_zero]

theorem exch_ray {y : ℝ} (hy : 0 < s.sign * y) : exchange (realPt y) = realPt (-y⁻¹) ∧ s.sign * -y⁻¹ < 0 := by
  have h0 : y ≠ 0 := fun h => by rw [h, mul_zero] at hy; exact lt_irrefl _ hy
  refine ⟨N9_4Fin.exch_real h0, ?_⟩
  have h1 : 0 < s.sign * y⁻¹ := by
    have h2 : s.sign * y⁻¹ = (s.sign * y) * (y⁻¹ * y⁻¹) := by field_simp
    rw [h2]
    exact mul_pos hy (mul_self_pos.2 (inv_ne_zero h0))
  linarith

/-- The reversal of a good line. -/
theorem ends_line (hm : Line m) (hg : m ∈ Gd s) : Line (changeEnds m) ∧ changeEnds m ∈ Gd s.opp := by
  have hs : (changeEnds m).Simple := N6_6Pocket.simple_changeEnds hg.2.1
  have h0 : (changeEnds m).start = pt 0 := by rw [N17_2Ends.start_changeEnds, hg.1, N17_2Ends.exchange_pole]
  have h1 : (changeEnds m).finish = pole := by
    rw [N17_2Ends.finish_changeEnds, show m.start = pt 0 from hm.zero, N7_1C.exchange_zero]
  refine ⟨line_of h0 (N17_2Ends.trace_changeEnds_subset hm.sub) hs h1, h1, hs, disjoint_left.2 ?_⟩
  intro p hp hr
  rw [N6_6Pocket.trace_changeEnds] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨y, hy, e⟩ := hr
  obtain ⟨e1, e2⟩ := exch_ray hy
  have h2 : q = realPt (-y⁻¹) := by rw [← e1, e, exch_exch]
  refine disjoint_left.1 hg.2.2 hq ⟨-y⁻¹, ?_, h2.symm⟩
  show 0 < s.sign * -y⁻¹
  rw [sign_opp] at e2
  linarith

/-- **The pocket of the reversed line.** -/
theorem ends_side (hm : Line m) (hg : m ∈ Gd s) : ∃ b : ℝ, 0 < b ∧ EqOn (pk s.opp (changeEnds m)).chart
    (exchange ∘ (pk s m).chart ∘ exchange ∘ dilation b) (closure half) := by
  obtain ⟨hm', hg'⟩ := ends_line hm hg
  have h1 := side1_pk hm hg
  have h2 := side1_pk hm' hg'
  have hoo := opp_opp s
  have hE := emb_conj h1.emb h1.ends.1
  set χ := (pk s m).chart with hχ
  have hxi : Function.Injective exchange := N7_1C.exchange_injective
  have hr : (exchange ∘ χ ∘ exchange) '' half = (pk s.opp (changeEnds m)).chart '' half := by
    refine N7_3Fin.range_of_region h2 hE.pre (fun p hp h => ?_) (fun p hp hn hf => ?_) ?_
    · rw [N6_6Pocket.trace_changeEnds] at h
      obtain ⟨q, hq, e⟩ := h
      have e' : q = χ (exchange p) := hxi e
      exact (Side1.rgn h1).off _ (N17_2Raw.mapsTo_exchange_half hp) (by rw [e'] at hq; exact hq)
    · rw [N6_6Pocket.trace_changeEnds]
      refine ⟨_, (Side1.rgn h1).edge (exchange p) (N17_2Raw.mapsTo_exchange hp) (fun h => hn ?_) ?_, rfl⟩
      · have := N17_2Raw.mapsTo_exchange_half h
        rwa [exch_exch] at this
      · have := N17_2Raw.mapsTo_exchange_half hf
        rwa [Function.comp_apply, exch_exch] at this
    · have hs1 : 0 < s.opp.opp.sign * s.sign := by rw [hoo, N7_3Fin.sign_sq]; exact one_pos
      have hs2 : 0 < s.sign * s.sign := by rw [N7_3Fin.sign_sq]; exact one_pos
      obtain ⟨v, hv, e⟩ := h1.to_opp hs1
      rw [hoo] at hv
      obtain ⟨e1, e2⟩ := exch_ray hv
      obtain ⟨e3, -⟩ := exch_ray hs2
      refine ⟨-(s.sign)⁻¹, -v⁻¹, ?_, by rw [hoo]; exact e2⟩
      show exchange (χ (exchange (realPt (-(s.sign)⁻¹)))) = _
      rw [← e3, exch_exch, ← e1, e]
  obtain ⟨a, b, ha, hab⟩ := N7_3Fin.aff_of_range hE.pre h2.emb hr
  have hb : b = 0 := by
    have h3 := hab (realPt_mem 0)
    have h4 : (exchange ∘ χ ∘ exchange) (pt 0) = pt 0 := by
      show exchange (χ (exchange (pt 0))) = pt 0
      rw [N17_2Ends.exchange_pt_zero, show χ pole = pole from h1.ends.2, N17_2Ends.exchange_pole]
    rw [Function.comp_apply (f := (pk s.opp (changeEnds m)).chart), N7_3Fin.aff_realPt, mul_zero, zero_add,
      realPt_zero, h4, ← h2.ends.1, ← realPt_zero] at h3
    exact (N7_3Fin.realPt_inj (h2.emb.inj (realPt_mem _) (realPt_mem _) h3)).symm
  refine ⟨a⁻¹, inv_pos.2 ha, fun p hp => ?_⟩
  have h3 := hab (dil_mem (inv_pos.2 ha) hp)
  show _ = (exchange ∘ χ ∘ exchange) (dilation a⁻¹ p)
  rw [h3, hb, Function.comp_apply, ← N17_2Chart.dilation_eq, dil_redo ha.ne']

/-! ### Words at another scale -/

theorem passWord_mv {d : ℝ≥0} (hd : 0 < d) (hu : u.valid) :
    passWord k s (mvU (mT d hd) u) = mvW (mT d hd) (passWord k s u) := by
  have h0 := mT_zero hd
  have hs : (mvM (mT d hd) u.steps).map (fun x => (s.sign * x.1, x.2)) =
      mvM (mT d hd) (u.steps.map fun x => (s.sign * x.1, x.2)) := by
    unfold mvM
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun m _ => Prod.ext ?_ rfl
    show s.sign * mT d hd m.1 = mT d hd (s.sign * m.1)
    rw [mT_apply, mT_apply]; ring
  unfold passWord
  rw [N7_3Fin.change_steps hu, N7_3Fin.change_steps (mvU_valid h0 hu)]
  simp only [Wall.marks, mvU, hs]
  cases s <;> simp [Side.select, mvW, mvM, h0]

/-- **The value of a pass started from a dilated word.** -/
theorem VV_scale {Z : Type} [MeasurableSpace Z] (hk : ordinary k) {F : Z × Curve → ℝ≥0∞} (hF : Measurable F) {d : ℝ≥0}
    (hd : 0 < d) (n : ℕ) (z : Z) {w : Word} (h : Inw k s (st0 w)) (h' : Inw k s (st0 (mvW (mT d hd) w))) :
    VV k s F n (z, st0 (mvW (mT d hd) w)) =
      VV k s (pull (Curve.const (pt 0)) (dilation (d : ℝ)) F) n (z, st0 w) := by
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  have hE := emb_dil hd'
  have h0 : dilation (d : ℝ) (pt 0) = pt 0 := by rw [← realPt_zero, dil_real, mul_zero]
  have hP : (Curve.const (pt 0)).finish = dilation (d : ℝ) (pt 0) := by rw [h0]; exact (N8_4Fin.const_ends _).2
  rw [← VV_pre hk hF hE.cont hP n z h]
  have hch : ∀ p ∈ closure half, ch (pre (Curve.const (pt 0)) (dilation (d : ℝ)) (st0 w)) p = dilation (d : ℝ) p :=
    fun p hp => by
      show N3_2.fillChart (bk (dilation (d : ℝ) ∘ ch (st0 w))) p = _
      rw [bk_congr (g' := dilation (d : ℝ)) fun q hq => by rw [Function.comp_apply, ch_st0 w hq]; rfl]
      exact fill_bk hE.cont hp
  have ha : (pre (Curve.const (pt 0)) (dilation (d : ℝ)) (st0 w)).1 = Curve.const (pt 0) := by
    show (Curve.const (pt 0)).join ((Curve.const (pt 0)).map (dilation (d : ℝ))) = _
    rw [const_map, h0]
    have := const_join_all (Curve.const (pt 0))
    rwa [(N8_4Fin.const_ends _).1] at this
  have hI : Inw k s (pre (Curve.const (pt 0)) (dilation (d : ℝ)) (st0 w)) := by
    refine ⟨?_, h.rel⟩
    rw [ha]
    exact trav_congr (trav_dil (N7_3Fin.trav_id s) hd') hch
  exact VV_dil hk hF n z hI h' ⟨ha.symm, rfl, fun p hp => by
    rw [ch_st0 _ hp, Function.comp_apply, hch _ (dil_mem (inv_pos.2 hd') hp), dil_redo hd'.ne']; rfl⟩

end IGBlueprint.Lib.N7_4Fin
