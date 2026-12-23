import IGBlueprint.Lib.N7_4FinAM

/-!
# Node 7.4: the second pass as a first pass beyond the first walk

`dp_turn`: the value of the second pass in the pocket of the line, given the first walk `A`, is the value of a
first pass in the pocket of the reversed line in the region beyond `A`, along the flipped wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Trav Emb Walk Side1 near seen realPt_mem sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N17_2Chart (aff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u : Wall} {m A : Curve}

/-- The exchange turns dilations around. -/
theorem exch_dil {a : ℝ} (ha : 0 < a) (p : Sph) :
    exchange (dilation a⁻¹ p) = dilation a (exchange p) := by
  rw [N17_2Rev.dilation_exchange ha]

/-! ### Walls -/

/-- The flip of a dilated wall. -/
theorem flip_mv {d : ℝ≥0} (hd : 0 < d) (hu : u.valid) :
    (mvU (mT d hd) u).flip = mvU (mT d⁻¹ (inv_pos.2 hd)) u.flip := by
  have h0 := mT_zero hd
  rw [flip_eq hu, flip_eq (mvU_valid h0 hu), top_eq, top_eq]
  unfold mvU mvM
  simp only [List.map_map, ← List.map_reverse]
  congr 1
  refine List.map_congr_left fun m _ => Prod.ext ?_ rfl
  show (mT d hd m.1)⁻¹ = mT d⁻¹ _ (m.1)⁻¹
  rw [mT_apply, mT_apply, mul_inv, NNReal.coe_inv]

theorem flip_nz (hu : u.valid) (h : ∀ i, u.diff i ≠ 0) : ∀ i, u.flip.diff i ≠ 0 := by
  rw [N7_3Fin.diff_iff, flip_eq hu]
  intro m₁ hm₁
  obtain ⟨m₂, hm₂, rfl⟩ := List.mem_map.1 hm₁
  exact (N7_3Fin.diff_iff u).1 h m₂ (List.mem_reverse.1 hm₂)

/-- **The flipped wall seen from the reversed line.** -/
theorem flip_pocket (hm : Line m) (hg : m ∈ Gd s) (hu : u.valid) {b : ℝ≥0} (hb : 0 < b)
    (hE : EqOn (incident (changeEnds m) s.opp.sign).chart
      (exchange ∘ (incident m s.sign).chart ∘ exchange ∘ dilation (b : ℝ)) (closure half)) :
    u.flip.inSide (incident (changeEnds m) s.opp.sign) =
      mvU (mT b⁻¹ (inv_pos.2 hb)) (u.inSide (incident m s.sign)).flip := by
  have h1 : Side1 s.opp m (incident m s.sign) := side1_pk hm hg
  have h1' : Side1 s.opp.opp (changeEnds m) (incident (changeEnds m) s.opp.sign) :=
    side1_pk (ends_line hm hg).1 (ends_line hm hg).2
  have hoo := opp_opp s
  have hv := (inSide_facts h1 hu).1
  have hb' : (0 : ℝ) < b := NNReal.coe_pos.2 hb
  have ht : (u.inSide (incident m s.sign)).top = u.top := by
    rw [top_eq, top_eq]
    simp [Wall.inSide, List.map_map, Function.comp_def]
  rw [flip_eq hu, flip_eq hv, ht]
  unfold Wall.inSide mvU mvM
  simp only [List.map_map, ← List.map_reverse]
  congr 1
  refine List.map_congr_left fun m₁ hm₁ => Prod.ext ?_ rfl
  have hm0 : 0 < m₁.1 := ((N7_3Fin.valid_iff u).1 hu).2 m₁ (List.mem_reverse.1 hm₁)
  have hsm : 0 < s.sign * (s.sign * m₁.1) := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hm0
  obtain ⟨y, hy, h4⟩ := Side1.free h1 (v := s.sign * m₁.1) (by rw [hoo]; exact hsm)
  rw [hoo] at hy
  have hs' : s.opp.sign = -s.sign := sign_opp s
  have sL : (incident m s.sign).side.sign = s.sign := by rw [h1.side, hoo]
  have sR : (incident (changeEnds m) s.opp.sign).side.sign = s.opp.sign := by rw [h1'.side, hoo]
  have hy0 : y ≠ 0 := fun h => by rw [h, mul_zero] at hy; exact lt_irrefl _ hy
  obtain ⟨e1, -⟩ := exch_ray hsm
  have e2 : exchange (realPt (-y⁻¹)) = realPt y := by
    rw [N9_4Fin.exch_real (neg_ne_zero.2 (inv_ne_zero hy0)), inv_neg, inv_inv, neg_neg]
  have h5 : (incident (changeEnds m) s.opp.sign).chart (realPt ((b : ℝ)⁻¹ * -y⁻¹)) =
      realPt (s.opp.sign * (m₁.1)⁻¹) := by
    rw [hE (realPt_mem _)]
    show exchange ((incident m s.sign).chart (exchange (dilation (b : ℝ) (realPt _)))) = _
    rw [dil_real, ← mul_assoc, mul_inv_cancel₀ hb'.ne', one_mul, e2, h4, e1, hs']
    congr 1
    rw [mul_inv, neg_mul]; cases s <;> simp [Side.sign]
  show |(incident (changeEnds m) s.opp.sign).realInv ((incident (changeEnds m) s.opp.sign).side.sign * (m₁.1)⁻¹)| =
    mT b⁻¹ _ (|(incident m s.sign).realInv ((incident m s.sign).side.sign * m₁.1)|⁻¹)
  rw [sL, sR, mT_apply]
  unfold Pocket.realInv
  rw [← h5, ← h4, N6_4Fin.inverseOn_eq h1'.emb.inj (realPt_mem _), N6_4Fin.inverseOn_eq h1.emb.inj (realPt_mem _)]
  show |((((b : ℝ)⁻¹ * -y⁻¹ : ℝ)) : ℂ).re| = _ * |((y : ℝ) : ℂ).re|⁻¹
  rw [Complex.ofReal_re, Complex.ofReal_re, abs_mul, abs_neg, abs_inv, abs_inv, abs_of_pos hb', NNReal.coe_inv]

/-- Nearness read through the chart of a pocket. -/
theorem near_pk (h : Side1 s.opp m (incident m s.sign)) {f : SphereMap} {y z : ℝ} (hy : 0 < s.sign * y)
    (e : (incident m s.sign).chart (realPt y) = realPt z) :
    near s f z ↔ near s (f ∘ (incident m s.sign).chart) y := by
  obtain ⟨Θ, h0, hΘ⟩ := exists_theta h
  rw [opp_opp] at hΘ
  have hz : z = Θ y := N7_3Fin.realPt_inj (e.symm.trans (hΘ y hy.le))
  have h1 : ∀ᶠ x in 𝓝 y, 0 ≤ s.sign * x :=
    ((continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hy)).mono fun x hx => le_of_lt hx
  have h2 : map Θ (𝓝 y) = 𝓝 (Θ y) := Θ.toHomeomorph.map_nhds_eq y
  unfold near
  rw [hz, ← h2, eventually_map]
  exact eventually_congr (h1.mono fun x hx => by rw [Function.comp_apply, hΘ x hx])

/-- **The remaining wall read in the pocket of the line beyond.** -/
theorem rem_scaled (hm : Line m) (hg : m ∈ Gd s) {wT : Wall} (hv : wT.valid) (hz : ∀ i, wT.diff i ≠ 0)
    {f g₁ : SphereMap} (hg₁ : Emb g₁) (hown : ∃ S : Set ℝ, S.Finite ∧ ∀ r ∉ S, 0 < r → wT.val r = seen s u f (s.sign * r))
    {a : ℝ≥0} (ha : 0 < a) (hE : EqOn (f ∘ (incident m s.sign).chart) (g₁ ∘ dilation (a : ℝ)) (closure half)) :
    N7_3Fin.rem s (u, bk g₁) = mvU (mT a ha) (wT.inSide (incident m s.sign)) := by
  have h1 : Side1 s.opp m (incident m s.sign) := side1_pk hm hg
  have hoo := opp_opp s
  have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
  obtain ⟨i1, i2, i3⟩ := inSide_facts h1 hv
  obtain ⟨S, hS, hown⟩ := hown
  have hsm : ∀ x : ℝ, s.sign * (s.sign * x) = x := fun x => by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  refine (N7_3Fin.rem_of hg₁ (mvU_valid (mT_zero ha) i1) (mvU_diff (i2 hz)) ?_).symm
  -- the exceptional radii
  have hB : {y : ℝ | ∃ z ∈ (fun x => s.sign * x) '' S, (incident m s.sign).chart (realPt y) = realPt z}.Finite :=
    fin_pre h1.emb (hS.image _)
  have hB' : ((fun r : ℝ => s.sign * ((a : ℝ)⁻¹ * r)) ⁻¹'
      {y : ℝ | ∃ z ∈ (fun x => s.sign * x) '' S, (incident m s.sign).chart (realPt y) = realPt z}).Finite :=
    hB.preimage fun x _ y _ e => mul_left_cancel₀ (inv_ne_zero ha'.ne') (mul_left_cancel₀ (sign_ne s) e)
  filter_upwards [ae_restrict_of_ae (hB'.countable.ae_notMem volume), ae_restrict_mem measurableSet_Ioi] with r hr h0
  have h0 : 0 < r := h0
  set x := (a : ℝ)⁻¹ * r with hx
  have hx0 : 0 < x := mul_pos (inv_pos.2 ha') h0
  have hrx : r = mT a ha x := by rw [mT_apply, hx, ← mul_assoc, mul_inv_cancel₀ ha'.ne', one_mul]
  have hy : 0 < s.sign * (s.sign * x) := by rw [hsm]; exact hx0
  obtain ⟨z, hz1, hz2⟩ := h1.to_opp (y := s.sign * x) (by rw [hoo]; exact hy)
  have hz1 : 0 < s.sign * z := by rw [hoo] at hz1; exact hz1
  have hat : (incident m s.sign).atReal (s.sign * x) = z := by unfold Pocket.atReal; rw [← hz2]; rfl
  have habs : |s.sign * x| = x := by rw [abs_side hy.le, hsm]
  have hzS : s.sign * z ∉ S := fun h => hr ⟨z, ⟨_, h, hsm z⟩, hz2.symm⟩
  rw [hrx, mvU_val]
  have h2 := i3 (s.sign * x) hy.le
  rw [habs, hat, abs_side hz1.le, hown _ hzS hz1, hsm] at h2
  rw [h2]
  have hn : near s f z ↔ near s g₁ (s.sign * mT a ha x) := by
    rw [near_pk h1 hy hz2.symm]
    have h3 := N7_3Fin.near_aff (s := s) (f := g₁) (c := 0) ha' (s.sign * x)
    rw [add_zero, ← N17_2Chart.dilation_eq] at h3
    rw [mT_apply, mul_left_comm s.sign (a : ℝ) x, ← h3]
    exact eventually_congr (Eventually.of_forall fun t => by rw [hE (realPt_mem t)])
  have hval : f (realPt z) = g₁ (realPt (s.sign * mT a ha x)) := by
    have h4 := hE (realPt_mem (s.sign * x))
    rw [Function.comp_apply, ← hz2, Function.comp_apply, dil_real] at h4
    rw [h4, mT_apply, mul_left_comm]
  unfold seen
  rw [hval]
  exact if_congr hn rfl rfl

/-! ### The value of the second pass -/

/-- The payoff read through the chart `f` of a region beyond `A`, from the reversed line. -/
def turF (f : SphereMap) (A : Curve) (Φ : Curve × WalkPair → ℝ≥0∞) (p : Curve × Curve) : ℝ≥0∞ :=
  Φ (imgB (bk f, changeEnds p.1), (A, imgB (bk (f ∘ exchange), p.2)))

theorem measurable_turF {f : SphereMap} {Φ : Curve × WalkPair → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (turF f A Φ) := by
  refine hΦ.comp (Measurable.prodMk (measurable_imgB.comp (measurable_const.prodMk ?_))
    (measurable_const.prodMk (measurable_imgB.comp (measurable_const.prodMk measurable_snd))))
  exact N17_2Rev.measurable_changeEnds.comp measurable_fst

/-- **The second pass is a first pass in a region beyond the first walk.** -/
theorem dp_turn (hk : ordinary k) {f : SphereMap} (hf : Emb f) (hm : Line m) (hg : m ∈ Gd s)
    (hML : Line (m.map f)) (hMg : m.map f ∈ Gd s) {A' : Curve} (hA' : Side1 s A' (incident A' s.opp.sign))
    (hAA : A'.map (pk s (m.map f)).chart = A) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hE : EqOn (f ∘ (pk s m).chart) ((pk s (m.map f)).chart ∘ ret s A' ∘ dilation a₀) (closure half)) {wT : Wall}
    (hv : wT.valid) (hz : ∀ i, wT.diff i ≠ 0)
    (hown : ∃ S : Set ℝ, S.Finite ∧ ∀ r ∉ S, 0 < r → wT.val r = seen s u f (s.sign * r))
    {Φ : Curve × WalkPair → ℝ≥0∞} (hΦ : Measurable Φ) (j : ℕ) :
    Dp k s u Φ j (m.map f, A) = VV k s.opp (turF f A Φ) j (changeEnds m, uini k s.opp wT.flip (changeEnds m)) := by
  obtain ⟨hm', hg'⟩ := ends_line hm hg
  obtain ⟨b₀, hb₀, hEb⟩ := ends_side hm hg
  lift a₀ to ℝ≥0 using ha₀.le with a
  lift b₀ to ℝ≥0 using hb₀.le with b
  have ha : 0 < a := NNReal.coe_pos.1 ha₀
  have hb : 0 < b := NNReal.coe_pos.1 hb₀
  set M := m.map f with hMd
  have h1 : Side1 s.opp m (incident m s.sign) := side1_pk hm hg
  have h1' : Side1 s.opp.opp (changeEnds m) (incident (changeEnds m) s.opp.sign) := side1_pk hm' hg'
  have hM1 := side1_pk hML hMg
  set g₁ := (pk s M).chart ∘ ret s A' with hg₁d
  have hg₁ : Emb g₁ := hM1.emb.comp hA'.emb
  set w₁ := wT.inSide (incident m s.sign) with hw₁
  have hw₁v : w₁.valid := (inSide_facts h1 hv).1
  have hgB : gB s (M, A) = bk g₁ := by
    have := gB_eq hML hMg hA'
    rwa [hAA] at this
  have hrem : N7_3Fin.rem s (u, bk g₁) = mvU (mT a ha) w₁ := rem_scaled hm hg hv hz hg₁ hown ha hE
  have hwd : dwd k s u (M, A) = mvW (mT a⁻¹ (inv_pos.2 ha)) (passWord k s.opp w₁.flip) := by
    unfold dwd
    rw [hgB, hrem, N7_3Fin.flM_eq (mvU_valid (mT_zero ha) hw₁v), flip_mv ha hw₁v,
      passWord_mv _ (flip_valid hw₁v)]
  have hv₂ : wT.flip.inSide (incident (changeEnds m) s.opp.sign) = mvU (mT b⁻¹ (inv_pos.2 hb)) w₁.flip :=
    flip_pocket hm hg hv hb hEb
  have i0 : Inw k s.opp (st0 (passWord k s.opp w₁.flip)) := inw_ini hk (flip_valid hw₁v)
  have ia : Inw k s.opp (st0 (mvW (mT a⁻¹ (inv_pos.2 ha)) (passWord k s.opp w₁.flip))) := by
    rw [← passWord_mv _ (flip_valid hw₁v)]; exact inw_ini hk (mvU_valid (mT_zero _) (flip_valid hw₁v))
  have ib : Inw k s.opp (st0 (mvW (mT b⁻¹ (inv_pos.2 hb)) (passWord k s.opp w₁.flip))) := by
    rw [← passWord_mv _ (flip_valid hw₁v)]; exact inw_ini hk (mvU_valid (mT_zero _) (flip_valid hw₁v))
  have hc' := h1'.emb.cont
  have hc0 : (incident (changeEnds m) s.opp.sign).chart (pt 0) = pt 0 := h1'.ends.1
  have hP : (Curve.const (pt 0)).finish = (incident (changeEnds m) s.opp.sign).chart (pt 0) := by
    rw [hc0]; exact (N8_4Fin.const_ends _).2
  have hF := measurable_turF (f := f) (A := A) hΦ
  unfold Dp uini
  rw [hwd, hv₂, passWord_mv _ (flip_valid hw₁v), VV_scale hk (measurable_GP hΦ) _ j _ i0 ia,
    VV_pre hk hF hc' hP j _ ib, VV_scale hk (measurable_pull hF) _ j _ i0 ib,
    VV_inw hk (measurable_pull (measurable_GP hΦ)) j _ i0, VV_inw hk (measurable_pull (measurable_pull hF)) j _ i0]
  refine val_half hk (fun D hD h0 => ?_) j i0
  -- the payoffs agree
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hda := emb_dil (NNReal.coe_pos.2 (inv_pos.2 ha))
  have hdb := emb_dil (NNReal.coe_pos.2 (inv_pos.2 hb))
  have hcx : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hjo : ∀ {h : SphereMap}, Emb h → h (pt 0) = pt 0 → ∀ {c : Curve}, c.trace ⊆ closure half → c.start = pt 0 →
      (Curve.const (pt 0)).join (c.map h) = c.map h := fun {h} hh hh0 {c} hc h0 => by
    have h2 := const_join_all (c.map h)
    rwa [(N7_3Fin.map_facts hc hh.cont).1, h0, hh0] at h2
  have hz0 : ∀ d : ℝ, dilation d (pt 0) = pt 0 := fun d => by rw [← realPt_zero, dil_real, mul_zero]
  have hRx : ContinuousOn (f ∘ exchange) (closure half) := hf.cont.comp hcx N17_2Raw.mapsTo_exchange
  have hGx : ContinuousOn (g₁ ∘ exchange) (closure half) := hg₁.cont.comp hcx N17_2Raw.mapsTo_exchange
  have eM : imgB (bk f, changeEnds (changeEnds m)) = M := by
    rw [N6_5Fin.changeEnds_invol, imgB_bk hf.cont hm.sub]
  have hstb : (D.map (dilation ((b⁻¹ : ℝ≥0) : ℝ))).start = pt 0 := by
    rw [(N7_3Fin.map_facts hD hdb.cont).1, h0, hz0]
  have eL : pull (Curve.const (pt 0)) (dilation ((a⁻¹ : ℝ≥0) : ℝ)) (GP s Φ) ((M, A), D) =
      Φ (M, (A, (D.map (dilation ((a⁻¹ : ℝ≥0) : ℝ))).map (g₁ ∘ exchange))) := by
    have e2 : bk (N3_2.fillChart (gB s (M, A)) ∘ exchange) = bk (g₁ ∘ exchange) := bk_congr fun p hp => by
      rw [Function.comp_apply, hgB]; exact fill_bk hg₁.cont (N17_2Raw.mapsTo_exchange hp)
    unfold pull GP
    simp only
    rw [imgB_bk hda.cont hD, hjo hda (hz0 _) hD h0, e2, imgB_bk hGx (sub_map hD hda)]
  have eR : pull (Curve.const (pt 0)) (dilation ((b⁻¹ : ℝ≥0) : ℝ)) (pull (Curve.const (pt 0))
      (incident (changeEnds m) s.opp.sign).chart (turF f A Φ)) (changeEnds m, D) =
      Φ (M, (A, ((D.map (dilation ((b⁻¹ : ℝ≥0) : ℝ))).map (incident (changeEnds m) s.opp.sign).chart).map
        (f ∘ exchange))) := by
    unfold pull turF
    simp only
    rw [imgB_bk hdb.cont hD, hjo hdb (hz0 _) hD h0, imgB_bk hc' (sub_map hD hdb),
      hjo h1'.emb hc0 (sub_map hD hdb) hstb, imgB_bk hRx (sub_map (sub_map hD hdb) h1'.emb), eM]
  show pull _ _ (GP s Φ) ((M, A), D) = pull _ _ (pull _ _ (turF f A Φ)) (changeEnds m, D)
  rw [eL, eR]
  congr 3
  have h1'm := h1'.emb.maps
  rw [N17_2Chart.map_map hK hK (sub_map hD hdb) hc' h1'm hRx,
    N17_2Chart.map_map hK hK hD hda.cont hda.maps hGx, N17_2Chart.map_map hK hK hD hdb.cont hdb.maps (hRx.comp hc' h1'm)]
  refine N17_2Chart.map_congr hD fun p hp => ?_
  show g₁ (exchange (dilation _ p)) = f (exchange ((incident (changeEnds m) s.opp.sign).chart (dilation _ p)))
  rw [hEb (hdb.maps hp)]
  show _ = f (exchange (exchange ((incident m s.sign).chart (exchange (dilation (b : ℝ) (dilation _ p))))))
  rw [exch_exch, NNReal.coe_inv, NNReal.coe_inv, dil_redo hb₀.ne']
  have h5 := hE (N17_2Raw.mapsTo_exchange hp)
  rw [show (pk s M).chart ∘ ret s A' ∘ dilation (a : ℝ) = g₁ ∘ dilation (a : ℝ) from rfl] at h5
  show _ = (f ∘ (pk s m).chart) (exchange p)
  rw [h5, Function.comp_apply]
  congr 1
  exact exch_dil ha₀ p

end IGBlueprint.Lib.N7_4Fin
