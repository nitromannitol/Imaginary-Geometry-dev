import IGBlueprint.Lib.N7_4FinAO

/-!
# Node 7.4: a pass seen through a chart

`UU_tr`: the pass in the pocket of the image of a line under a chart that keeps the ray is the image of the
pass in the pocket of the line, along the wall seen through the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 near seen realPt_mem sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N17_2Chart (aff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {m : Curve} {f : SphereMap}

/-- A chart that fixes the origin and keeps the ray `s`. -/
structure Kp (s : Side) (f : SphereMap) : Prop where
  emb : Emb f
  zero : f (pt 0) = pt 0
  ray : ∀ y : ℝ, f (realPt y) ∈ s.physicalRay ↔ y ∈ s.ray

theorem kp_ret {A : Curve} (h : Side1 s A (incident A s.opp.sign)) : Kp s.opp (ret s A) :=
  ⟨h.emb, h.ends.1, fun _ => ⟨h.of_opp, h.to_opp⟩⟩

theorem Kp.comp {g : SphereMap} (hf : Kp s f) (hg : Kp s g) : Kp s (f ∘ g) where
  emb := hf.emb.comp hg.emb
  zero := by rw [Function.comp_apply, hg.zero, hf.zero]
  ray y := by
    constructor
    · intro h
      rcases N7_3Fin.closed_cases (hg.emb.maps (realPt_mem y)) with h1 | h1 | ⟨x, h1⟩
      · obtain ⟨v, -, e⟩ := h
        exact absurd (hf.emb.up h1) (by rw [← Function.comp_apply (f := f), ← e]; exact N7_3Fin.realPt_not_half v)
      · exact absurd h1 (hg.emb.ne_pole y)
      · rw [Function.comp_apply, h1, hf.ray] at h
        exact (hg.ray y).1 (h1 ▸ ⟨x, h, rfl⟩)
    · intro h
      obtain ⟨x, hx, e⟩ := (hg.ray y).2 h
      rw [Function.comp_apply, ← e]
      exact (hf.ray x).2 hx

/-- The image of a good line. -/
theorem Kp.line (hf : Kp s f) (hm : Line m) (hg : m ∈ Gd s) : Line (m.map f) ∧ m.map f ∈ Gd s := by
  obtain ⟨m1, m2, -⟩ := N7_3Fin.map_facts hm.sub hf.emb.cont
  have hsim := N7_3Fin.simple_map hg.2.1 hm.sub hf.emb.cont hf.emb.inj
  have hfi : (m.map f).finish = pole := by rw [m2, hg.1]; exact hf.emb.inf
  exact ⟨line_of (by rw [m1, show m.start = pt 0 from hm.zero, hf.zero]) (sub_map hm.sub hf.emb) hsim hfi, hfi, hsim,
    (disj_map hf.emb hf.ray hm.sub).2 hg.2.2⟩

/-- **The pocket of the image of a line.** -/
theorem Kp.pocket (hf : Kp s f) (hm : Line m) (hg : m ∈ Gd s) : ∃ d : ℝ, 0 < d ∧
    EqOn (f ∘ (pk s m).chart) ((pk s (m.map f)).chart ∘ dilation d) (closure half) := by
  obtain ⟨hM, hG⟩ := hf.line hm hg
  have h1 := side1_pk hm hg
  have h2 := side1_pk hM hG
  have hoo := opp_opp s
  have hE : Emb (f ∘ (pk s m).chart) := hf.emb.comp h1.emb
  have htr : (m.map f).trace = f '' m.trace := (N7_3Fin.map_facts hm.sub hf.emb.cont).2.2
  have hr : (f ∘ (pk s m).chart) '' half = (pk s (m.map f)).chart '' half := by
    refine N7_3Fin.range_of_region h2 hE.pre (fun p hp h => ?_) (fun p hp hn hh => ?_) ?_
    · rw [htr] at h
      obtain ⟨q, hq, e⟩ := h
      have e' : q = (pk s m).chart p := hf.emb.inj (hm.sub hq) (subset_closure (h1.emb.up hp)) e
      exact (Side1.rgn h1).off p hp (by rw [← e']; exact hq)
    · rw [htr]
      refine ⟨_, ?_, rfl⟩
      rcases N7_3Fin.closed_cases hp with h | h | ⟨x, rfl⟩
      · exact absurd h hn
      · rw [h, hE.inf] at hh
        exact absurd rfl (half_ne hh).2
      · rcases le_or_gt 0 (s.opp.sign * x) with h3 | h3
        · exact h1.right h3
        · obtain ⟨v, hv, e⟩ := h1.to_opp (y := x) (by
            show 0 < s.opp.opp.sign * x
            rw [sign_opp]; linarith)
          rw [hoo] at hv
          obtain ⟨z, -, hz⟩ := (hf.ray v).2 hv
          rw [Function.comp_apply, ← e, ← hz] at hh
          exact absurd hh (N7_3Fin.realPt_not_half z)
    · have hs1 : 0 < s.opp.opp.sign * s.sign := by rw [hoo, N7_3Fin.sign_sq]; exact one_pos
      obtain ⟨v, hv, e⟩ := h1.to_opp hs1
      rw [hoo] at hv
      obtain ⟨z, hz, hz'⟩ := (hf.ray v).2 hv
      refine ⟨s.sign, z, by rw [Function.comp_apply, ← e, hz'], ?_⟩
      have hz : 0 < s.sign * z := hz
      rw [sign_opp]; linarith
  obtain ⟨a, b, ha, hab⟩ := N7_3Fin.aff_of_range hE.pre h2.emb hr
  have hb : b = 0 := by
    have h3 := hab (realPt_mem 0)
    rw [Function.comp_apply (f := (pk s (m.map f)).chart), N7_3Fin.aff_realPt, mul_zero, zero_add, realPt_zero,
      Function.comp_apply, show (pk s m).chart (pt 0) = pt 0 from h1.ends.1, hf.zero, ← h2.ends.1,
      ← realPt_zero] at h3
    exact (N7_3Fin.realPt_inj (h2.emb.inj (realPt_mem _) (realPt_mem _) h3)).symm
  exact ⟨a, ha, fun p hp => by rw [hab hp, hb, N17_2Chart.dilation_eq]⟩

/-- Walls without zero steps with the same values off a finite set are equal. -/
theorem wall_ext_off {u v : Wall} (hu : u.valid) (hv : v.valid) (hu0 : ∀ i, u.diff i ≠ 0) (hv0 : ∀ i, v.diff i ≠ 0)
    {S : Set ℝ} (hS : S.Finite) (h : ∀ r ∉ S, 0 < r → u.val r = v.val r) : u = v := by
  refine wall_ext hu hv hu0 hv0 fun r hr => ?_
  obtain ⟨z, h1, h2, h3, h4⟩ := ((N7_3Fin.val_right u r).and ((N7_3Fin.val_right v r).and
    ((N8_2Fin.ne_of_finite hS r).and self_mem_nhdsWithin))).exists
  rw [← h1, ← h2]
  exact h z h3 (hr.trans_lt h4)

/-- **A pass seen through a chart that keeps its ray.** -/
theorem UU_tr (hk : ordinary k) (hf : Kp s f) (hm : Line m) (hg : m ∈ Gd s) {u u' : Wall} (hu : u.valid)
    (hu0 : ∀ i, u.diff i ≠ 0) (hu' : u'.valid) (hu0' : ∀ i, u'.diff i ≠ 0)
    (hval : ∃ S : Set ℝ, S.Finite ∧ ∀ r ∉ S, 0 < r → u'.val r = u.val |(value (f (realPt (s.sign * r)))).re|) :
    UU k s (uini k s u (m.map f)) = (UU k s (uini k s u' m)).map fun c => imgB (bk f, c) := by
  obtain ⟨hM, hG⟩ := hf.line hm hg
  obtain ⟨d₀, hd₀, hE⟩ := hf.pocket hm hg
  lift d₀ to ℝ≥0 using hd₀.le with d
  have hd : 0 < d := NNReal.coe_pos.1 hd₀
  have h1 : Side1 s.opp m (incident m s.sign) := side1_pk hm hg
  have h2 : Side1 s.opp (m.map f) (incident (m.map f) s.sign) := side1_pk hM hG
  have hoo := opp_opp s
  obtain ⟨S, hS, hval⟩ := hval
  obtain ⟨i1, i2, i3⟩ := inSide_facts h1 hu'
  obtain ⟨j1, j2, j3⟩ := inSide_facts h2 hu
  have hsm : ∀ x : ℝ, s.sign * (s.sign * x) = x := fun x => by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  -- the walls in the two pockets differ by a dilation
  have hB : {y : ℝ | ∃ z ∈ (fun x => s.sign * x) '' S, (incident m s.sign).chart (realPt y) = realPt z}.Finite :=
    fin_pre h1.emb (hS.image _)
  have hB' : ((fun r : ℝ => s.sign * ((d : ℝ)⁻¹ * r)) ⁻¹'
      {y : ℝ | ∃ z ∈ (fun x => s.sign * x) '' S, (incident m s.sign).chart (realPt y) = realPt z}).Finite :=
    hB.preimage fun x _ y _ e => mul_left_cancel₀ (inv_ne_zero hd₀.ne') (mul_left_cancel₀ (sign_ne s) e)
  have hw : u.inSide (incident (m.map f) s.sign) = mvU (mT d hd) (u'.inSide (incident m s.sign)) := by
    refine wall_ext_off j1 (mvU_valid (mT_zero hd) i1) (j2 hu0) (mvU_diff (i2 hu0')) hB' fun r hr h0 => ?_
    set x := (d : ℝ)⁻¹ * r with hx
    have hx0 : 0 < x := mul_pos (inv_pos.2 hd₀) h0
    have hrx : r = d * x := by rw [hx, ← mul_assoc, mul_inv_cancel₀ hd₀.ne', one_mul]
    have hy : 0 < s.sign * (s.sign * x) := by rw [hsm]; exact hx0
    obtain ⟨z, hz1, hz2⟩ := h1.to_opp (y := s.sign * x) (by rw [hoo]; exact hy)
    have hz1 : 0 < s.sign * z := by rw [hoo] at hz1; exact hz1
    have hat : (incident m s.sign).atReal (s.sign * x) = z := by unfold Pocket.atReal; rw [← hz2]; rfl
    have habs : |s.sign * x| = x := by rw [abs_side hy.le, hsm]
    have hzS : s.sign * z ∉ S := fun h => hr ⟨z, ⟨_, h, hsm z⟩, hz2.symm⟩
    have h3 := i3 (s.sign * x) hy.le
    rw [habs, hat, abs_side hz1.le, hval _ hzS hz1, hsm] at h3
    have hyr : 0 < s.sign * (s.sign * r) := by rw [hsm]; exact h0
    have habr : |s.sign * r| = r := by rw [abs_side hyr.le, hsm]
    have h4 := j3 (s.sign * r) hyr.le
    rw [habr] at h4
    have h5 : (incident (m.map f) s.sign).atReal (s.sign * r) = (value (f (realPt z))).re := by
      unfold Pocket.atReal
      have h6 := hE (realPt_mem (s.sign * x))
      rw [Function.comp_apply, Function.comp_apply, dil_real, mul_left_comm (d : ℝ) s.sign x, ← hrx] at h6
      rw [hz2]
      exact congrArg (fun p => (value p).re) h6.symm
    have h7 : r = mT d hd x := by rw [mT_apply]; exact hrx
    have h8 : (mvU (mT d hd) (u'.inSide (incident m s.sign))).val r = (u'.inSide (incident m s.sign)).val x := by
      rw [h7, mvU_val]
    rw [h4, h5, h8, h3]
  -- the values
  set W := passWord k s (u'.inSide (incident m s.sign)) with hWd
  have hW : passWord k s (u.inSide (incident (m.map f) s.sign)) = mvW (mT d hd) W := by rw [hw, passWord_mv hd i1]
  have i0 : Inw k s (st0 W) := inw_ini hk i1
  have id' : Inw k s (st0 (mvW (mT d hd) W)) := by rw [← hW]; exact inw_ini hk j1
  have hP1 : (Curve.const (pt 0)).finish = (incident m s.sign).chart (pt 0) := by
    rw [h1.ends.1]; exact (N8_4Fin.const_ends _).2
  have hP2 : (Curve.const (pt 0)).finish = (incident (m.map f) s.sign).chart (pt 0) := by
    rw [h2.ends.1]; exact (N8_4Fin.const_ends _).2
  have hmf : Measurable fun c : Curve => imgB (bk f, c) := measurable_imgB.comp measurable_prodMk_left
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hdE := emb_dil hd₀
  have hz0 : dilation (d : ℝ) (pt 0) = pt 0 := by rw [← realPt_zero, dil_real, mul_zero]
  have hjo : ∀ {h : SphereMap}, Emb h → h (pt 0) = pt 0 → ∀ {c : Curve}, c.trace ⊆ closure half → c.start = pt 0 →
      (Curve.const (pt 0)).join (c.map h) = c.map h := fun {h} hh hh0 {c} hc h0 => by
    have h2 := const_join_all (c.map h)
    rwa [(N7_3Fin.map_facts hc hh.cont).1, h0, hh0] at h2
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF hmf]
  have hF1 : Measurable fun p : Unit × Curve => F p.2 := hF.comp measurable_snd
  have hF2 : Measurable fun p : Unit × Curve => F (imgB (bk f, p.2)) := (hF.comp hmf).comp measurable_snd
  have e1 := UU_lint (k := k) (s := s) hF1 () (uini k s u (m.map f))
  have e2 := UU_lint (k := k) (s := s) hF2 () (uini k s u' m)
  simp only at e1 e2
  rw [e1, e2]
  refine iSup_congr fun n => ?_
  unfold uini
  rw [hW, VV_pre hk hF1 h2.emb.cont hP2 n () id', VV_scale hk (measurable_pull hF1) hd n () i0 id',
    VV_pre hk hF2 h1.emb.cont hP1 n () i0, VV_inw hk (measurable_pull (measurable_pull hF1)) n () i0,
    VV_inw hk (measurable_pull hF2) n () i0]
  refine val_half hk (fun D hD h0 => ?_) n i0
  have hDd : (D.map (dilation (d : ℝ))).start = pt 0 := by rw [(N7_3Fin.map_facts hD hdE.cont).1, h0, hz0]
  unfold pull
  simp only
  rw [imgB_bk hdE.cont hD, hjo hdE hz0 hD h0, imgB_bk h2.emb.cont (sub_map hD hdE),
    hjo h2.emb h2.ends.1 (sub_map hD hdE) hDd, imgB_bk h1.emb.cont hD, hjo h1.emb h1.ends.1 hD h0,
    imgB_bk hf.emb.cont (sub_map hD h1.emb), N17_2Chart.map_map hK hK hD hdE.cont hdE.maps h2.emb.cont,
    N17_2Chart.map_map hK hK hD h1.emb.cont h1.emb.maps hf.emb.cont]
  congr 1
  exact N17_2Chart.map_congr hD fun p hp => (hE hp).symm

end IGBlueprint.Lib.N7_4Fin
