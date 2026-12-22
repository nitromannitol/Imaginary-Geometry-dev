import IGBlueprint.Lib.N11_1FinAsmB
import IGBlueprint.Lib.CurveMapCongr

/-! # Node 11.1: the frozen statement from the nine remaining ones -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinDefs

open IGBlueprint IGBlueprint.Lib.N11_1FinGeo IGBlueprint.Lib.N11_1FinCov IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinAff

variable {n N : ℕ} {B δ : ℝ}

theorem common_half {P : Partition n} (h : P.valid N B δ) : P.common ⊆ half := by
  obtain ⟨z, -, e⟩ := h.2.2.2.2.2.1
  rw [e]
  exact (connectedComponentIn_subset _ _).trans diff_subset

theorem cm_eq {P : Partition n} (h : P.valid N B δ) : fc P.d '' {z | pt z ∈ P.common} =
    value '' ((P.d.f ∘ P.core) '' half) := by
  ext w
  constructor
  · rintro ⟨z, ⟨p, hp, hz⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, by show value (P.d.f (P.core p)) = _; rw [hz]; rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have h1 : P.core p ∈ half := common_half h (mem_image_of_mem _ hp)
    obtain ⟨z, -, hz⟩ := h1
    refine ⟨z, ?_, ?_⟩
    · show pt z ∈ P.common
      rw [hz]; exact mem_image_of_mem _ hp
    · show value (P.d.f (pt z)) = _
      rw [hz]; rfl

theorem place_box {z : ℂ} (hz : z ∈ box (Ioo (-(7 / 2)) (7 / 2)) 0 1) : z ∈ box J 0 1 :=
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩

theorem vis_congr {P P' : Partition n} (h : P.valid N B δ) (h' : P'.valid N B δ)
    (hc : EqOn (P.d.f ∘ P.core) (P'.d.f ∘ P'.core) (closure half))
    (hp : ∀ i, EqOn (P.place i) (P'.place i) withRails) {e : Curve} (he : e.trace ⊆ closure half)
    (R : ℝ) : P.physical e = P'.physical e ∧
      vis P R (P.physical e) = vis P' R (P'.physical e) := by
  have e1 : P.physical e = P'.physical e := CurveMapCongr.map_congr (hc.mono he)
  have e2 : cm P = cm P' := by
    unfold cm
    rw [cm_eq h, cm_eq h', (hc.mono subset_closure).image_eq]
    congr 1
    exact iUnion_congr fun i => image_congr fun z hz => gf_congr hp i (place_box hz)
  have hrc : rCenter ∈ box J 0 1 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [rCenter]
  have e3 : ∀ i, gf P i rCenter = gf P' i rCenter := fun i => gf_congr hp i hrc
  have e4 : zo P R = zo P' R := by
    unfold zo
    simp only [e3]
  refine ⟨e1, ?_⟩
  unfold vis
  simp only [e1, e2, e3, e4]

theorem cm_H {P : Partition n} (h : P.valid N B δ) : cm P ⊆ IGBlueprint.H := by
  rintro w (⟨z, hz, rfl⟩ | hw)
  · obtain ⟨y, hy, e⟩ := common_half h hz
    exact (fc_pt h.1 (by rw [← pt_inj e]; exact hy)).2
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hw
    exact dm_H h.1 (gf_mem h i (place_box hz))

theorem vis_empty {P : Partition n} (h : P.valid N B δ) {R : ℝ} {c : Curve}
    (hd : Disjoint c.trace (P.nearby R)) : vis P R c = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi => hi ?_
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ hc
  have h1 := connectedComponentIn_subset _ _ hz
  refine disjoint_left.1 hd hc (zo_nearby (fun h0 => ?_) h1.2)
  have := cm_H h h1.1
  rw [h0] at this
  exact lt_irrefl (0 : ℝ) this

/-- The nine remaining statements. -/
structure All : Prop extends Parts where
  unif : Uniform
  unvis : Unvisited
  mat : Matched

variable {k : ℝ} {C E : Comparison n}

theorem af_triangle {X : Type*} [MeasurableSpace X] {P P' Q Q' : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] {η : ℝ}
    (h1 : 1 - η ≤ af P P') (h2 : 1 - η ≤ af Q Q') :
    |af P Q - af P' Q'| ≤ 2 * √(2 * η) := by
  have a1 := af_close P P' Q
  have a2 := af_close Q Q' P'
  rw [af_comm Q P', af_comm Q' P'] at a2
  have b1 : √(2 * (1 - af P P')) ≤ √(2 * η) := Real.sqrt_le_sqrt (by linarith)
  have b2 : √(2 * (1 - af Q Q')) ≤ √(2 * η) := Real.sqrt_le_sqrt (by linarith)
  have := abs_sub_le (af P Q) (af P' Q) (af P' Q')
  linarith

/-- The factors of one record. -/
theorem factors {c η R : ℝ} (hc : ∀ P P' : Partition n, P.valid N B δ → P'.valid N B δ →
      (∀ i, EqOn (P.place i) (P'.place i) withRails) →
      SameRails P P' → ∀ e e' Q Q', Ended k P e Q → Ended k P' e' Q' → c ≤ af Q Q')
    (hu : ∀ P : Partition n, P.valid N B δ → ∀ e Q Z, Ended k P e Q →
      Ended k P (Curve.const (pt 0)) Z →
      1 - η ≤ af Q (mix (vis P R (P.physical e)) Q Z) ∧ 1 - η ≤ af Z (mix (vis P R (P.physical e)) Z Z))
    (hC : C.valid N B δ) {e : Curve} {Q Z : Bool → Measure (Row n)}
    (hQ : ∀ t, Ended k (C.A t) e (Q t)) (hZ : ∀ t, Ended k (C.A t) (Curve.const (pt 0)) (Z t)) :
    let I := vis (C.A false) R ((C.A false).physical e)
    let b := af (cutI Iᶜ (Z true)) (cutI Iᶜ (Z false))
    c ≤ b ∧ c ≤ af (Z true) (Q false) ∧ c ≤ af (Z false) (Q true) ∧
      af (Z true) (Q false) ≤ 1 ∧ af (Z false) (Q true) ≤ 1 ∧
      c ≤ af (cutI I (Z false)) (cutI I (Q true)) ∧
      |af (Z true) (Q false) - af (cutI I (Z true)) (cutI I (Q false)) * b| ≤ 2 * √(2 * η) ∧
      |af (Z false) (Q true) - af (cutI I (Z false)) (cutI I (Q true)) * b| ≤ 2 * √(2 * η) := by
  intro I b
  have hv := hC.2.2.2.1
  have hp := hC.2.2.2.2.1
  have hr : SameRails (C.A false) (C.A true) := hC.2.2.2.2.2
  have pQ := fun t => (hQ t).prob
  have pZ := fun t => (hZ t).prob
  have q1 := pQ true
  have q0 := pQ false
  have z1 := pZ true
  have z0 := pZ false
  have hI : vis (C.A true) R ((C.A true).physical e) = I :=
    (vis_congr (hv false) (hv true) hC.2.2.1.1 hp (hQ false).half R).2.symm
  have u0 := hu _ (hv false) e _ _ (hQ false) (hZ false)
  have u1 := hu _ (hv true) e _ _ (hQ true) (hZ true)
  rw [hI] at u1
  have c1 : c ≤ af (Z false) (Z true) := hc _ _ (hv false) (hv true) hp hr _ _ _ _ (hZ false) (hZ true)
  have c2 : c ≤ af (Q false) (Z true) := hc _ _ (hv false) (hv true) hp hr _ _ _ _ (hQ false) (hZ true)
  have c3 : c ≤ af (Z false) (Q true) := hc _ _ (hv false) (hv true) hp hr _ _ _ _ (hZ false) (hQ true)
  have := isProb_mix I (Z true) (Z true)
  have := isProb_mix I (Q false) (Z false)
  have := isProb_mix I (Z false) (Z false)
  have := isProb_mix I (Q true) (Z true)
  refine ⟨?_, by rwa [af_comm], c3, af_le_one _ _, af_le_one _ _,
    c3.trans (af_map (measurable_keepI I)), ?_, ?_⟩
  · refine (c1.trans (af_map (measurable_keepI Iᶜ))).trans (le_of_eq ?_)
    exact af_comm _ _
  · rw [← af_mix]
    exact af_triangle u1.2 u0.1
  · show |_ - _ * af (cutI Iᶜ (Z true)) (cutI Iᶜ (Z false))| ≤ _
    rw [af_comm (cutI Iᶜ (Z true)), ← af_mix]
    exact af_triangle u0.2 u1.1

theorem cut_empty (Q Q' : Measure (Row n)) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    af (cutI ∅ Q) (cutI ∅ Q') = 1 := by
  have h : ∀ Q : Measure (Row n), IsProbabilityMeasure Q → cutI ∅ Q = Measure.dirac 0 := fun Q hQ => by
    have : keepI (∅ : Set (Fin n)) = fun _ => 0 := by
      funext y i; simp [keepI]
    show Q.map (keepI ∅) = _
    rw [this, Measure.map_const, measure_univ, one_smul]
  rw [h Q inferInstance, h Q' inferInstance]
  exact af_self _

/-- **The frozen statement from the nine remaining ones.** -/
theorem n11_1_from (H : All) (k δ B : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (n N : ℕ) :
    ∃ (M : ℝ) (g : Comparison n → Curve → ℝ) (ok : Comparison n → Set Curve),
    0 < M ∧
    (∀ C : Comparison n, C.valid N B δ →
      logDensity (C.law k true) (C.law k false) (g C) ∧
      MeasurableSet (ok C) ∧ (∀ᵐ c ∂C.law k false, c ∈ ok C) ∧
      ∀ c ∈ ok C, |g C c| ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ C : Comparison n, C.valid N B δ → ∀ c ∈ ok C,
      (Disjoint (C.before.physical c).trace (C.before.nearby R) → |g C c| < ε) ∧
      ∀ E : Comparison n, E.valid N B δ → C.agrees E R → ∀ e ∈ ok E,
        OrderedMatch (C.before.nearby R) (C.before.physical c) (E.before.physical e) →
          |g C c - g E e| < ε := by
  obtain ⟨c, hc, hcu⟩ := H.unif k δ B n N hk hd hB
  choose! g ok h1 h2 h3 h4 using
    fun (C : Comparison n) (hC : C.valid N B δ) => exists_ratio H.toParts hk hd hC
  refine ⟨2 * |Real.log c| + 1, g, ok, by positivity, fun C hC => ⟨h1 C hC, h2 C hC, h3 C hC,
    fun e he => ?_⟩, fun ε hε => ?_⟩
  · obtain ⟨Q, Z, hQ, hZ, hx⟩ := h4 C hC e he
    have hv := hC.2.2.2.1
    have q1 := (hQ true).prob
    have q0 := (hQ false).prob
    have z1 := (hZ true).prob
    have z0 := (hZ false).prob
    have c2 := hcu _ _ (hv false) (hv true) hC.2.2.2.2.1 hC.2.2.2.2.2 _ _ _ _ (hQ false) (hZ true)
    have c3 := hcu _ _ (hv false) (hv true) hC.2.2.2.2.1 hC.2.2.2.2.2 _ _ _ _ (hZ false) (hQ true)
    rw [af_comm] at c2
    obtain ⟨b1, b2⟩ := exp_bounds hc c3 c2 (af_le_one _ _) (af_le_one _ _) hx
    have b3 := Real.log_le_log hc b1
    have b4 := Real.log_le_log (Real.exp_pos _) b2
    rw [Real.log_exp] at b3 b4
    rw [one_div, Real.log_inv] at b4
    have b5 := neg_abs_le (Real.log c)
    refine abs_le.2 ⟨by linarith, by linarith⟩
  -- the error
  have hK := errK_pos hc
  obtain ⟨η, hη, hηs⟩ : ∃ η : ℝ, 0 < η ∧ errK c * √(2 * η) < ε := by
    refine ⟨(ε / (2 * errK c)) ^ 2 / 2, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ (two_ne_zero), Real.sqrt_sq (by positivity)]
    rw [show errK c * (ε / (2 * errK c)) = ε / 2 by field_simp]
    linarith
  obtain ⟨R, hR, hun⟩ := H.unvis k δ B n N hk hd hB η hη
  obtain ⟨R', hR', hma⟩ := H.mat k δ B n N hk hd hB η R hη hR
  refine ⟨max R R', lt_max_of_lt_left hR, fun C hC e he => ⟨fun hdis => ?_, fun E hE hag e' he' ho => ?_⟩⟩
  · obtain ⟨Q, Z, hQ, hZ, hx⟩ := h4 C hC e he
    have q1 := (hQ true).prob
    have q0 := (hQ false).prob
    have z1 := (hZ true).prob
    have z0 := (hZ false).prob
    have hI : vis (C.A false) R ((C.A false).physical e) = ∅ :=
      vis_empty (hC.2.2.2.1 false) (hdis.mono_right (nearby_mono _ (le_max_left _ _)))
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := factors hcu hun hC hQ hZ
    rw [hI, cut_empty] at t6 t7 t8
    rw [hI] at t1
    have hc1 : c ≤ 1 := t2.trans t4
    have hs := Real.sqrt_nonneg (2 * η)
    have key := ratio_near (x' := 0) (a0' := 1) (a1' := 1) (E := 1) (E' := 1) (b' := 1) hc hs
      t3 t2 t5 t4 hx hc1 hc1 le_rfl le_rfl (by simp) t6 t1 hc1 t7 t8 (by simp) (by simp)
      (by simp) (by simp)
    rw [sub_zero] at key
    exact key.trans_lt hηs
  · obtain ⟨Q, Z, hQ, hZ, hx⟩ := h4 C hC e he
    obtain ⟨Q', Z', hQ', hZ', hx'⟩ := h4 E hE e' he'
    have q1 := (hQ true).prob
    have q0 := (hQ false).prob
    have z1 := (hZ true).prob
    have z0 := (hZ false).prob
    have q1' := (hQ' true).prob
    have q0' := (hQ' false).prob
    have z1' := (hZ' true).prob
    have z0' := (hZ' false).prob
    have hv := hC.2.2.2.1
    have hv' := hE.2.2.2.1
    have hsub : (C.A false).nearby R' ⊆ (C.A false).nearby (max R R') := nearby_mono _ (le_max_right _ _)
    have hn : (C.A true).nearby R' = (C.A false).nearby R' := (nearby_congr hC.2.2.2.2.1 R').symm
    have hC1 := vis_congr (hv false) (hv true) hC.2.2.1.1 hC.2.2.2.2.1 (hQ false).half R
    have hE1 := vis_congr (hv' false) (hv' true) hE.2.2.1.1 hE.2.2.2.2.1 (hQ' false).half R
    have hpl : ∀ i, EqOn ((C.A true).place i) ((E.A true).place i) withRails := fun i z hz =>
      ((hC.2.2.2.2.1 i hz).symm.trans (hag.1 i hz)).trans (hE.2.2.2.2.1 i hz)
    have m0 := hma _ _ (hv false) (hv' false) hag.1 (agrees_mono hsub (hag.2 false)) _ _ _ _ _ _
      (hQ false) (hQ' false) (hZ false) (hZ' false) (ordered_mono hsub ho)
    have m1 := hma _ _ (hv true) (hv' true) hpl (by rw [hn]; exact agrees_mono hsub (hag.2 true)) _ _ _ _
      _ _ (hQ true) (hQ' true) (hZ true) (hZ' true) (by
        rw [hn, ← hC1.1, ← hE1.1]; exact ordered_mono hsub ho)
    rw [← hC1.2] at m1
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := factors hcu hun hC hQ hZ
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := factors hcu hun hE hQ' hZ'
    rw [← m0.1] at s1 s6 s7 s8
    set I := vis (C.A false) R ((C.A false).physical e)
    have p1 := isProb_cutI I (Q true)
    have p2 := isProb_cutI I (Q false)
    have p3 := isProb_cutI I (Z true)
    have p4 := isProb_cutI I (Z false)
    have p5 := isProb_cutI I (Q' true)
    have p6 := isProb_cutI I (Q' false)
    have p7 := isProb_cutI I (Z' true)
    have p8 := isProb_cutI I (Z' false)
    exact (ratio_near hc (Real.sqrt_nonneg _) t3 t2 t5 t4 hx s3 s2 s5 s4 hx' t6 t1 s1 t7 t8 s7 s8
      (af_triangle m1.2.2 m0.2.1) (af_triangle m0.2.2 m1.2.1)).trans_lt hηs

end IGBlueprint.Lib.N11_1FinDefs
