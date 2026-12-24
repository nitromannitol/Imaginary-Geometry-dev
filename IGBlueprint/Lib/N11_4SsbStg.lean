import IGBlueprint.Lib.N11_4SqcRun
import IGBlueprint.Lib.N11_4AfterGate

/-! # Node 11.4, `AfterStep`: the stage of a stroke

`reg_of`: a stage whose path up to `t` is simple may be replaced by one which dies at `t`, with a path which is injective up to the end of its life.
`reads2`: the two readings after the cut. `free`: a point of the line off the path comes from one old point; the reading is the old one, marks are carried, and what
holds near the new point holds near the old one. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N7_3Fin (nhds_le_map realPt_mem)
open IGBlueprint.Lib.N6_4Fin (Al img)

variable {w : Word} {a : Stage} {t : ℝ≥0}

theorem reg_of (hw : w.ordered) (ha : N11_1FinDefs.Fine w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hs : (a.segment t).Simple) :
    ∃ (b : Stage) (T : ℝ≥0), N11_1FinDefs.Fine w b ∧ N42_1Fin.Reg w b ∧ 0 < T ∧ (T : ℝ≥0∞) ≤ b.life ∧ b.segment T = a.segment t := by
  obtain ⟨b, T, hb, hT, hl, he⟩ := N11_4Sqc.fine_of_nice hw (N11_4Sqc.nice_of_fine ha h0 ht hs)
  refine ⟨b, T, hb, ⟨hb.traced.frozen, hb.traced.generated, hb.traced.zero, hb.traced.transports, ?_⟩, hT, hl.ge, he.symm⟩
  obtain ⟨φ, hφ⟩ := N11_4Sqc.exists_clk (t := T) hb
  have hT' : (0 : ℝ) < T := hT
  have hsb : (b.segment T).Simple := he ▸ hs
  -- the values at two times differ
  have key : ∀ x y : ℝ≥0, x < y → y ≤ T → b.η x ≠ b.η y := by
    intro x y hxy hy e
    have hx' : (x : ℝ) < y := hxy
    have hy' : (y : ℝ) ≤ T := hy
    have hr : ∀ z : ℝ≥0, z ≤ T → (z : ℝ) / T ∈ unitInterval ∧ N11_4Sqc.raw b T (z / T) = b.η z := fun z hz =>
      ⟨⟨by positivity, (div_le_one hT').2 hz⟩, by unfold N11_4Sqc.raw; rw [mul_div_cancel₀ _ hT'.ne', Real.toNNReal_coe]⟩
    obtain ⟨x1, x2⟩ := hr x (hxy.le.trans hy)
    obtain ⟨y1, y2⟩ := hr y hy
    have hlt : (x : ℝ) / T < y / T := div_lt_div_of_pos_right hx' hT'
    have e1 : φ (x / T) = φ (y / T) := hsb (hφ.maps x1) (hφ.maps y1) (by rw [hφ.run _ x1, hφ.run _ y1, x2, y2, e])
    have e2 : ∀ r ∈ Icc ((x : ℝ) / T) (y / T), b.η ((T : ℝ) * r).toNNReal = b.η x := fun r hr' => by
      have r1 : r ∈ unitInterval := ⟨x1.1.trans hr'.1, hr'.2.trans y1.2⟩
      have e3 : φ r = φ (x / T) := le_antisymm ((hφ.mono r1 y1 hr'.2).trans e1.ge) (hφ.mono x1 r1 hr'.1)
      have e4 := hφ.run r r1
      rw [e3, hφ.run _ x1, x2] at e4
      exact (OnePoint.coe_injective e4).symm
    obtain ⟨m, m1, m2⟩ := exists_between hlt
    have h3 : ((T : ℝ) * m).toNNReal < T := by
      rw [Real.toNNReal_lt_iff_lt_coe (mul_nonneg hT'.le (x1.1.trans m1.le))]
      calc (T : ℝ) * m < T * 1 := mul_lt_mul_of_pos_left (m2.trans_le y1.2) hT'
        _ = T := mul_one _
    have h4 := hb.simple.1 (show ((((T : ℝ) * m).toNNReal : ℝ≥0) : ℝ≥0∞) < b.life by rw [hl]; exact ENNReal.coe_lt_coe.2 h3)
      (show (x : ℝ≥0∞) < b.life by rw [hl]; exact ENNReal.coe_lt_coe.2 (hxy.trans_le hy)) (e2 m ⟨m1.le, m2.le⟩)
    have h5 : (T : ℝ) * m = x := by
      have := congrArg NNReal.toReal h4
      rwa [Real.coe_toNNReal _ (mul_nonneg hT'.le (x1.1.trans m1.le))] at this
    have h6 : m = x / T := by rw [← h5]; field_simp
    exact m1.ne' h6
  intro x hx y hy e
  have hx' : x ≤ T := by rw [mem_ofPred_eq, hl] at hx; exact ENNReal.coe_le_coe.1 hx
  have hy' : y ≤ T := by rw [mem_ofPred_eq, hl] at hy; exact ENNReal.coe_le_coe.1 hy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd e (key x y h hy')
  · exact h
  · exact absurd e.symm (key y x h hx')

/-! ### The line after the cut -/

variable (hw : w.ordered) (hr : N42_1Fin.Reg w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life)

theorem real_out (v : ℝ) : realPt v ∉ half := by
  rintro ⟨z, hz, e⟩
  have e' : z = (v : ℂ) := OnePoint.coe_injective e
  have hz' : 0 < z.im := hz
  rw [e', Complex.ofReal_im] at hz'
  exact lt_irrefl _ hz'

private theorem half_op : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H

include hw hr h0 ht in
/-- The two readings after the cut, on the old line. -/
theorem reads2 (s : Side) {v : ℝ} (hv : v ∈ s.ray) :
    (a.zipChart t (realPt v) ∉ (a.segment t).trace → (a.reword w t).cum s |v| = w.cum s |(value (a.zipChart t (realPt v))).re|) ∧
      (a.zipChart t (realPt v) ∈ half → (a.reword w t).cum s |v| = 0) := by
  have h := gate_reading hw hr h0 ht (φ := id) continuousOn_id (N := univ) (F := halfᶜ) (P := ∅) (r := fun s q => w.cum s |(value q).re|)
    half_op.isClosed_compl (by rintro s _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact real_out x)
    (fun s v _ _ => ⟨fun _ => by show _ = w.cum s |((v : ℂ)).re|; rw [Complex.ofReal_re], fun h => absurd (real_out v) h⟩) s v hv (mem_univ _)
  refine ⟨fun h1 => h.1 ?_, fun h1 => h.2 (not_not_intro h1)⟩
  rw [empty_union, image_id]; exact h1

include hr h0 ht in
/-- The line after the cut is a continuous path. -/
theorem zip_cont : Continuous fun v : ℝ => a.zipChart t (realPt v) :=
  (hr.geo h0 ht).cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun v => realPt_mem v

include hw hr h0 ht in
/-- **A point of the line off the path** comes from one old point. -/
theorem free {s : Side} {v : ℝ} (hv : v ∈ s.ray) (h : a.zipChart t (realPt v) ∉ (a.segment t).trace) :
    ∃ y ∈ s.ray, a.zipChart t (realPt v) = realPt y ∧ (a.reword w t).cum s |v| = w.cum s |y| ∧ (y ∈ w.marks → v ∈ (a.reword w t).marks) ∧
      ∀ Q : Sph → Prop, (∀ᶠ u : ℝ in 𝓝 v, Q (a.zipChart t (realPt u))) → ∀ᶠ x : ℝ in 𝓝 y, Q (realPt x) := by
  obtain ⟨W, -, hd, hc, -, -, hre, -⟩ := hr.alive h0 ht
  obtain ⟨y, hy, e, hal, him⟩ := (hc s v hv).resolve_left h
  have hv0 : v ≠ 0 := by rintro rfl; exact absurd (show 0 < s.sign * 0 from hv) (by simp)
  have hy0 : y ≠ 0 := by rintro rfl; exact absurd (show 0 < s.sign * 0 from hy) (by simp)
  refine ⟨y, hy, e, ?_, fun hm => ?_, fun Q hQ => ?_⟩
  · rw [(reads2 hw hr h0 ht s hv).1 h, e]
    show w.cum s |((y : ℂ)).re| = _
    rw [Complex.ofReal_re]
  · -- the mark is carried to `v`
    have hmem : ∃ β, (y, β) ∈ w.atSide s := by
      have hy' : 0 < s.sign * y := hy
      unfold Word.marks InteractingSLE.forceJumpSet at hm
      rcases hm with h1 | ⟨i, hi⟩ | ⟨i, hi⟩
      · exact absurd h1 hy0
      · cases s
        · refine ⟨(w.left.get i).2, ?_⟩
          rw [← hi]; exact List.get_mem _ _
        · have h1 : y ≤ 0 := hi ▸ hw.2.1 i
          simp [Side.sign] at hy'; linarith
      · cases s
        · have h1 : 0 ≤ y := hi ▸ hw.2.2.2 i
          simp [Side.sign] at hy'; linarith
        · refine ⟨(w.right.get i).2, ?_⟩
          rw [← hi]; exact List.get_mem _ _
    obtain ⟨β, hβ⟩ := hmem
    have h1 : (v, β) ∈ (a.reword w t).atSide s := by
      rw [hre, N7_3Fin.atSide_pushed]
      refine List.mem_map.2 ⟨_, hβ, ?_⟩
      rw [hd.loc_self hy hal, him]
    unfold Word.marks InteractingSLE.forceJumpSet
    cases s
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show (v, β) ∈ (a.reword w t).left from h1)
      exact Or.inr (Or.inl ⟨i, congrArg Prod.fst hi⟩)
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show (v, β) ∈ (a.reword w t).right from h1)
      exact Or.inr (Or.inr ⟨i, congrArg Prod.fst hi⟩)
  · set g := a.zipChart t with hg
    have cg := zip_cont hr h0 ht
    have hP : IsClosed (a.segment t).trace := (N4_1.isCompact_trace _).isClosed
    -- the old coordinate, as a continuous function on the line
    set J : Set ℝ := {u | u ∈ s.ray ∧ g (realPt u) ∉ (a.segment t).trace} with hJ
    have hray : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
    have hJo : IsOpen J := hray.inter (hP.isOpen_compl.preimage cg)
    set Y : ℝ → ℝ := fun u => (value (g (realPt u))).re with hY
    have hYJ : ∀ u ∈ J, g (realPt u) = realPt (Y u) ∧ img W t (Y u) = u := fun u hu => by
      obtain ⟨x, -, e1, -, e2⟩ := (hc s u hu.1).resolve_left hu.2
      have : Y u = x := by show (value (g (realPt u))).re = x; rw [e1]; exact Complex.ofReal_re x
      rw [this]; exact ⟨e1, e2⟩
    have hYv : Y v = y := by show (value (g (realPt v))).re = y; rw [e]; exact Complex.ofReal_re y
    have hvJ : v ∈ J := ⟨hv, h⟩
    -- a continuous extension of `Y` near `v`
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hJo v hvJ
    have hK : Icc (v - δ / 2) (v + δ / 2) ⊆ J := fun u hu => hball (by
      rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hYc : ContinuousOn Y J := fun u hu => by
      have h3 : ContinuousAt value (g (realPt u)) := by rw [(hYJ u hu).1]; exact N1_1.continuousAt_value _
      exact (Complex.continuous_re.continuousAt.comp (h3.comp (f := fun z : ℝ => g (realPt z)) cg.continuousAt)).continuousWithinAt
    set Z : ℝ → ℝ := fun u => Y (max (v - δ / 2) (min u (v + δ / 2))) with hZ
    have hcl : ∀ u : ℝ, max (v - δ / 2) (min u (v + δ / 2)) ∈ Icc (v - δ / 2) (v + δ / 2) := fun u =>
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have hZc : Continuous Z := (hYc.mono hK).comp_continuous (by fun_prop) hcl
    have hZe : ∀ u ∈ Icc (v - δ / 2) (v + δ / 2), Z u = Y u := fun u hu => by
      show Y _ = Y u; rw [min_eq_left hu.2, max_eq_right hu.1]
    have hN : Icc (v - δ / 2) (v + δ / 2) ∈ 𝓝 v := Icc_mem_nhds (by linarith) (by linarith)
    have key := nhds_le_map hZc hN fun u hu u' hu' e1 => by
      rw [hZe u hu, hZe u' hu'] at e1
      rw [← (hYJ u (hK hu)).2, ← (hYJ u' (hK hu')).2, e1]
    rw [hZe v (mem_of_mem_nhds hN), hYv] at key
    refine key ?_
    show ∀ᶠ u in 𝓝 v, Q (realPt (Z u))
    filter_upwards [hQ, hN] with u h1 h2
    rw [hZe u h2, ← (hYJ u (hK h2)).1]; exact h1

end IGBlueprint.Lib.N11_4Ssn
