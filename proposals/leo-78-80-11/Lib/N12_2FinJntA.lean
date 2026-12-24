import IGBlueprint.Lib.N12_2FinLocAux
import IGBlueprint.Lib.N13_1FinXi
import IGBlueprint.Lib.N13_2FinSD
import IGBlueprint.Lib.N7_4FinBC
import IGBlueprint.Lib.N7_4FinAM
import IGBlueprint.Lib.N8_4FinTail
import IGBlueprint.Lib.N62_6FinQCPol

/-!
# Node 12.2: joins of curves and the matching off a band

`SC`: simple or constant. The pieces of such a join are of this kind (`SC.left`, `SC.right`), the reversal of a join is the join of the
reversals (`rev_join_sc`). `mat_join`: matchings of the pieces give a matching of the joins. `mat_rev_sc`: reversal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N12_1Fin (Mat iso_of)
open IGBlueprint.Lib.N31_6 (start_rev finish_rev start_join finish_join)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-- Simple or constant. -/
def SC (c : Curve) : Prop := c.Simple ∨ c = Curve.const c.start

theorem ne_of_simple' {c : Curve} (h : c.Simple) : c.start ≠ c.finish := fun e =>
  zero_ne_one (h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ e)

theorem SC.const {c : Curve} (h : SC c) (e : c.start = c.finish) : c = Curve.const c.start :=
  h.elim (fun h => absurd e (ne_of_simple' h)) id

theorem SC.simple {c : Curve} (h : SC c) (e : c.start ≠ c.finish) : c.Simple :=
  h.elim id fun h => absurd (by rw [h, (N8_4Fin.const_ends _).1, (N8_4Fin.const_ends _).2]) e

theorem rev_const (x : Sph) : (Curve.const x).rev = Curve.const x :=
  N62_6Fin.QC.const_of (by rw [N10_7Fin.rev_trace, DefectA06.trace_const])

theorem SC.rev {c : Curve} (h : SC c) : SC c.rev := by
  rcases h with h | h
  · exact .inl (N14_1.simple_rev h)
  · right; rw [h, rev_const, (N8_4Fin.const_ends _).1]

variable {a b a' b' c d : Curve}

/-! ### The pieces of a join -/

theorem pj_left (hab : a.finish = b.start) {t : ℝ} (ht : t ∈ I) :
    WindSwap.pj hab ⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩ = a.run t := by
  rw [N7_3Fin.pj_apply, ite_eq_left (show t / 2 ≤ 1 / 2 by linarith [ht.2])]
  congr 1
  show 2 * (t / 2) = t
  ring

theorem pj_right (hab : a.finish = b.start) {t : ℝ} (ht : t ∈ I) :
    WindSwap.pj hab ⟨(t + 1) / 2, by linarith [ht.1], by linarith [ht.2]⟩ = b.run t := by
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    rw [N7_3Fin.pj_apply, ite_eq_left (show ((0 : ℝ) + 1) / 2 ≤ 1 / 2 by norm_num)]
    show a.run (2 * ((0 + 1) / 2)) = b.start
    rw [← hab, show (2 : ℝ) * ((0 + 1) / 2) = 1 by norm_num]; rfl
  · rw [N7_3Fin.pj_apply, ite_eq_right (show ¬ (t + 1) / 2 ≤ 1 / 2 by linarith)]
    congr 1
    show 2 * ((t + 1) / 2) - 1 = t
    ring

theorem left_const (hab : a.finish = b.start) (hs : (a.join b).Simple) (e : a.start = a.finish) : a = Curve.const a.start := by
  refine N62_6Fin.QC.const_of ?_
  rintro _ ⟨t, ht, rfl⟩
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have h := N24_5Ray.eq_on_of_eq hs (WindSwap.join_eq hab).symm (a := ⟨0 / 2, by norm_num, by norm_num⟩)
    (b := ⟨1 / 2, by norm_num, by norm_num⟩) (by rw [pj_left hab h0, pj_left hab h1]; exact e)
    (x := ⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩) (by show (0 : ℝ) / 2 ≤ t / 2; linarith [ht.1])
    (by show t / 2 ≤ 1 / 2; linarith [ht.2])
  rw [pj_left hab h0, pj_left hab ht] at h
  exact h

theorem right_const (hab : a.finish = b.start) (hs : (a.join b).Simple) (e : b.start = b.finish) : b = Curve.const b.start := by
  refine N62_6Fin.QC.const_of ?_
  rintro _ ⟨t, ht, rfl⟩
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have h := N24_5Ray.eq_on_of_eq hs (WindSwap.join_eq hab).symm (a := ⟨(0 + 1) / 2, by norm_num, by norm_num⟩)
    (b := ⟨(1 + 1) / 2, by norm_num, by norm_num⟩) (by rw [pj_right hab h0, pj_right hab h1]; exact e)
    (x := ⟨(t + 1) / 2, by linarith [ht.1], by linarith [ht.2]⟩) (by show ((0 : ℝ) + 1) / 2 ≤ (t + 1) / 2; linarith [ht.1])
    (by show (t + 1) / 2 ≤ (1 + 1) / 2; linarith [ht.2])
  rw [pj_right hab h0, pj_right hab ht] at h
  exact h

theorem const_trace (h : a = Curve.const a.start) : a.trace = {a.start} := by
  conv_lhs => rw [h]
  exact DefectA06.trace_const _

theorem SC.pieces (hab : a.finish = b.start) (h : SC (a.join b)) : SC a ∧ SC b := by
  rcases h with h | h
  · by_cases ea : a.start = a.finish
    · have h1 := left_const hab h ea
      refine ⟨.inr h1, ?_⟩
      have h2 : a.join b = b := by rw [h1, ← ea.trans hab |>.symm, N7_4Fin.const_join_all]
      rw [h2] at h; exact .inl h
    · by_cases eb : b.start = b.finish
      · have h1 := right_const hab h eb
        refine ⟨?_, .inr h1⟩
        have h2 : a.join b = a := by rw [h1, ← hab, N8_4Fin.join_const]
        rw [h2] at h; exact .inl h
      · obtain ⟨-, -, -, -, h1, h2⟩ := N13_2Fin.parts_of h hab ea eb
        exact ⟨.inl h1, .inl h2⟩
  · have h1 := const_trace h
    rw [start_join hab, N7_3Fin.trace_join hab] at h1
    have h2 : b.trace ⊆ {a.start} := subset_union_right.trans h1.le
    exact ⟨.inr (N62_6Fin.QC.const_of (subset_union_left.trans h1.le)),
      .inr (by rw [show b.start = a.start from h2 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩]; exact N62_6Fin.QC.const_of h2)⟩

theorem join_left (hab : a.finish = b.start) (h : SC a) (e : a.start = a.finish) : a.join b = b := by
  rw [h.const e, e, hab, N7_4Fin.const_join_all]

theorem join_right (hab : a.finish = b.start) (h : SC b) (e : b.start = b.finish) : a.join b = a := by
  rw [h.const e, ← hab, N8_4Fin.join_const]

theorem rev_join_sc (hab : a.finish = b.start) (h : SC (a.join b)) : (a.join b).rev = b.rev.join a.rev := by
  obtain ⟨sa, sb⟩ := h.pieces hab
  have hr : b.rev.finish = a.rev.start := by rw [finish_rev, start_rev, hab]
  by_cases ea : a.start = a.finish
  · rw [join_left hab sa ea, join_right hr sa.rev (by rw [start_rev, finish_rev, ea])]
  by_cases eb : b.start = b.finish
  · rw [join_right hab sb eb, join_left hr sb.rev (by rw [start_rev, finish_rev, eb])]
  have hs : (a.join b).Simple := h.simple fun e => ea ?_
  · exact N13_1Fin.rev_join hab (sa.simple ea) (sb.simple eb) fun p => N7_4Fin.join_meet hab hs
  · have h1 := const_trace (h.const e)
    rw [start_join hab, N7_3Fin.trace_join hab] at h1
    exact (h1.le (.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) : a.finish = a.start).symm

/-! ### Matchings -/

/-- Two changes of the clock, one after the other. -/
theorem glue_iso (e f : I ≃o I) {θ θ' : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (h0' : 0 < θ') (h1' : θ' < 1) :
    ∃ g : I ≃o I, (∀ t u : I, (t : ℝ) = θ * u → (g t : ℝ) = θ' * e u) ∧
      ∀ t u : I, (t : ℝ) = θ + (1 - θ) * u → (g t : ℝ) = θ' + (1 - θ') * f u := by
  have d1 := sub_pos.2 h1
  have d1' := sub_pos.2 h1'
  let L : ℝ → ℝ := fun t => θ' * e (projIcc 0 1 zero_le_one (t / θ))
  let R : ℝ → ℝ := fun t => θ' + (1 - θ') * f (projIcc 0 1 zero_le_one ((t - θ) / (1 - θ)))
  let ψ : ℝ → ℝ := fun t => if t ≤ θ then L t else R t
  have hL : ∀ (t : ℝ) (u : I), t = θ * u → L t = θ' * e u := fun t u h => by
    show θ' * _ = _
    rw [h, mul_div_cancel_left₀ _ h0.ne', projIcc_val]
  have hR : ∀ (t : ℝ) (u : I), t = θ + (1 - θ) * u → R t = θ' + (1 - θ') * f u := fun t u h => by
    show θ' + (1 - θ') * _ = _
    rw [h, add_sub_cancel_left, mul_div_cancel_left₀ _ d1.ne', projIcc_val]
  have Lθ : L θ = θ' := by rw [hL θ 1 (by simp), show e 1 = 1 from e.map_top]; simp
  have Rθ : R θ = θ' := by rw [hR θ 0 (by simp), show f 0 = 0 from f.map_bot]; simp
  have ψ1 : ∀ t, t ≤ θ → ψ t = L t := fun t ht => ite_eq_left ht
  have ψ2 : ∀ t, θ ≤ t → ψ t = R t := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [ψ1 _ le_rfl, Lθ, Rθ]
    · exact ite_eq_right (not_le.2 ht)
  have loc1 : ∀ t ∈ Icc 0 θ, ∃ u : I, t = θ * u := fun t ht =>
    ⟨⟨t / θ, div_nonneg ht.1 h0.le, (div_le_one h0).2 ht.2⟩, by show t = θ * (t / θ); field_simp⟩
  have loc2 : ∀ t ∈ Icc θ 1, ∃ u : I, t = θ + (1 - θ) * u := fun t ht =>
    ⟨⟨(t - θ) / (1 - θ), div_nonneg (by linarith [ht.1]) d1.le, (div_le_one d1).2 (by linarith [ht.2])⟩, by
      show t = θ + (1 - θ) * ((t - θ) / (1 - θ)); field_simp; ring⟩
  have s1 : StrictMonoOn ψ (Icc 0 θ) := fun s hs t ht hst => by
    obtain ⟨u, hu⟩ := loc1 s hs
    obtain ⟨v, hv⟩ := loc1 t ht
    rw [ψ1 _ hs.2, ψ1 _ ht.2, hL s u hu, hL t v hv]
    rw [hu, hv] at hst
    have h3 : (u : ℝ) < v := lt_of_mul_lt_mul_left hst h0.le
    have h4 : (e u : ℝ) < e v := e.strictMono (Subtype.coe_lt_coe.1 h3)
    exact mul_lt_mul_of_pos_left h4 h0'
  have s2 : StrictMonoOn ψ (Icc θ 1) := fun s hs t ht hst => by
    obtain ⟨u, hu⟩ := loc2 s hs
    obtain ⟨v, hv⟩ := loc2 t ht
    rw [ψ2 _ hs.1, ψ2 _ ht.1, hR s u hu, hR t v hv]
    rw [hu, hv] at hst
    have h3 : (u : ℝ) < v := lt_of_mul_lt_mul_left (lt_of_add_lt_add_left hst) d1.le
    have h4 : (f u : ℝ) < f v := f.strictMono (Subtype.coe_lt_coe.1 h3)
    have h5 := mul_lt_mul_of_pos_left h4 d1'
    linarith
  have s : StrictMonoOn ψ I := by
    have := s1.union s2 (c := θ) ⟨right_mem_Icc.2 h0.le, fun t ht => ht.2⟩ ⟨left_mem_Icc.2 h1.le, fun t ht => ht.1⟩
    rwa [Icc_union_Icc_eq_Icc h0.le h1.le] at this
  have m : ∀ t ∈ I, ψ t ∈ I := fun t ht => by
    rcases le_total t θ with h | h
    · obtain ⟨u, hu⟩ := loc1 t ⟨ht.1, h⟩
      rw [ψ1 _ h, hL t u hu]
      exact ⟨mul_nonneg h0'.le (e u).2.1, by nlinarith [(e u).2.1, (e u).2.2]⟩
    · obtain ⟨u, hu⟩ := loc2 t ⟨h, ht.2⟩
      rw [ψ2 _ h, hR t u hu]
      exact ⟨add_nonneg h0'.le (mul_nonneg d1'.le (f u).2.1), by nlinarith [(f u).2.1, (f u).2.2]⟩
  have sj : ∀ w ∈ I, ∃ t ∈ I, ψ t = w := fun w hw => by
    rcases le_total w θ' with h | h
    · let u : I := e.symm ⟨w / θ', div_nonneg hw.1 h0'.le, (div_le_one h0').2 h⟩
      have hu : θ * (u : ℝ) ≤ θ := by nlinarith [u.2.2]
      refine ⟨θ * u, ⟨mul_nonneg h0.le u.2.1, hu.trans h1.le⟩, ?_⟩
      rw [ψ1 _ hu, hL _ u rfl, OrderIso.apply_symm_apply]
      show θ' * (w / θ') = w
      field_simp
    · let u : I := f.symm ⟨(w - θ') / (1 - θ'), div_nonneg (by linarith) d1'.le, (div_le_one d1').2 (by linarith [hw.2])⟩
      have hu : θ ≤ θ + (1 - θ) * (u : ℝ) := by nlinarith [u.2.1]
      refine ⟨θ + (1 - θ) * u, ⟨h0.le.trans hu, by nlinarith [u.2.2]⟩, ?_⟩
      rw [ψ2 _ hu, hR _ u rfl, OrderIso.apply_symm_apply]
      show θ' + (1 - θ') * ((w - θ') / (1 - θ')) = w
      field_simp; ring
  obtain ⟨g, hg⟩ := iso_of m s sj
  refine ⟨g, fun t u h => ?_, fun t u h => ?_⟩
  · rw [hg, ψ1 _ (by rw [h]; nlinarith [u.2.2]), hL _ u h]
  · rw [hg, ψ2 _ (by rw [h]; nlinarith [u.2.1]), hR _ u h]

/-- The clock of a part. -/
theorem part_iso (hc : c.Simple) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ e : I ≃o I, ∀ t, (c.part u v).rep (e t) = c.run (u + (v - u) * t) := by
  obtain ⟨φ, h⟩ := N6_5Fin.par_part hc hu huv hv
  obtain ⟨e, he⟩ := iso_of h.mem h.mono h.surj
  refine ⟨e, fun t => ?_⟩
  rw [← h.run t t.2, ← he, N17_2Chart.run_coe]

/-- **Matchings of the pieces** give a matching of the joins. -/
theorem mat_join {H : ℝ} (hab : a.finish = b.start) (hab' : a'.finish = b'.start) (h : SC (a.join b)) (h' : SC (a'.join b'))
    (ea : a.start = a.finish ↔ a'.start = a'.finish) (eb : b.start = b.finish ↔ b'.start = b'.finish)
    (ma : Mat H a a') (mb : Mat H b b') : Mat H (a.join b) (a'.join b') := by
  obtain ⟨sa, sb⟩ := h.pieces hab
  obtain ⟨sa', sb'⟩ := h'.pieces hab'
  by_cases e1 : a.start = a.finish
  · rwa [join_left hab sa e1, join_left hab' sa' (ea.1 e1)]
  by_cases e2 : b.start = b.finish
  · rwa [join_right hab sb e2, join_right hab' sb' (eb.1 e2)]
  have key : ∀ {a b : Curve} (hab : a.finish = b.start) (_ : SC (a.join b)) (_ : a.start ≠ a.finish), (a.join b).Simple := by
    intro a b hab h ha
    refine h.simple fun e => ha ?_
    have h1 := const_trace (h.const e)
    rw [start_join hab, N7_3Fin.trace_join hab] at h1
    exact (h1.le (.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) : a.finish = a.start).symm
  have s := key hab h e1
  have s' := key hab' h' (fun e => e1 (ea.2 e))
  obtain ⟨θ, hθ, p1, p2, -, -⟩ := N13_2Fin.parts_of s hab e1 e2
  obtain ⟨θ', hθ', p1', p2', -, -⟩ := N13_2Fin.parts_of s' hab' (fun e => e1 (ea.2 e)) (fun e => e2 (eb.2 e))
  obtain ⟨x, hx⟩ := part_iso s le_rfl hθ.1 hθ.2.le
  obtain ⟨y, hy⟩ := part_iso s hθ.1.le hθ.2 le_rfl
  obtain ⟨x', hx'⟩ := part_iso s' le_rfl hθ'.1 hθ'.2.le
  obtain ⟨y', hy'⟩ := part_iso s' hθ'.1.le hθ'.2 le_rfl
  rw [p1] at hx; rw [p2] at hy; rw [p1'] at hx'; rw [p2'] at hy'
  obtain ⟨m, hm⟩ := ma
  obtain ⟨n, hn⟩ := mb
  obtain ⟨g, g1, g2⟩ := glue_iso ((x.trans m).trans x'.symm) ((y.trans n).trans y'.symm) hθ.1 hθ.2 hθ'.1 hθ'.2
  refine ⟨g, fun t => ?_⟩
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
  have d := sub_pos.2 hθ.2
  rcases le_total (t : ℝ) θ with ht | ht
  · let u : I := ⟨t / θ, div_nonneg t.2.1 hθ.1.le, (div_le_one hθ.1).2 ht⟩
    have hu : (t : ℝ) = θ * u := by show (t : ℝ) = θ * (t / θ); field_simp [hθ.1.ne']
    have h1 := hx u
    have h2 := hx' (x'.symm (m (x u)))
    rw [OrderIso.apply_symm_apply] at h2
    rw [g1 t u hu, hu, show θ * (u : ℝ) = 0 + (θ - 0) * u by ring, ← h1,
      show θ' * ((((x.trans m).trans x'.symm) u : I) : ℝ) = 0 + (θ' - 0) * (x'.symm (m (x u)) : I) by
        rw [zero_add, sub_zero]; rfl, ← h2]
    exact hm _
  · let u : I := ⟨(t - θ) / (1 - θ), div_nonneg (by linarith) d.le, (div_le_one d).2 (by linarith [t.2.2])⟩
    have hu : (t : ℝ) = θ + (1 - θ) * u := by
      show (t : ℝ) = θ + (1 - θ) * ((t - θ) / (1 - θ)); rw [mul_div_cancel₀ _ d.ne']; ring
    have h1 := hy u
    have h2 := hy' (y'.symm (n (y u)))
    rw [OrderIso.apply_symm_apply] at h2
    rw [g2 t u hu, hu, ← h1,
      show θ' + (1 - θ') * ((((y.trans n).trans y'.symm) u : I) : ℝ) = θ' + (1 - θ') * (y'.symm (n (y u)) : I) from rfl, ← h2]
    exact hn _

/-- **Reversal of a matching.** -/
theorem mat_rev_sc {H : ℝ} (hc : SC c) (hd : SC d) (e : c.start = c.finish ↔ d.start = d.finish) (h : Mat H c d) :
    Mat H c.rev d.rev := by
  by_cases h1 : c.start = c.finish
  · have h2 := hc.const h1
    have h3 := hd.const (e.1 h1)
    have h4 : c.rev = c := by rw [h2, rev_const]
    have h5 : d.rev = d := by rw [h3, rev_const]
    rwa [h4, h5]
  · exact h.rev (hc.simple h1) (hd.simple fun h => h1 (e.2 h))

end IGBlueprint.Lib.N12_2Fin
