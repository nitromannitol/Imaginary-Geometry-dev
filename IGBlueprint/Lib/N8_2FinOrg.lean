import IGBlueprint.Lib.N8_2FinWst
import IGBlueprint.Lib.N8_2FinCut
import IGBlueprint.Lib.N8_2FinLip
import IGBlueprint.Lib.N5_4Transfer
import IGBlueprint.Lib.N74_1Sep

/-!
# Node 8.2: the state of a stage at a small time

`org_compare`: when the driver is small up to a small time `t`, the value of the state of the last piece
at `t` is close to the value of the pass along `vst` at the positions of the marks at `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Facts pushed Emb)
open IGBlueprint.Lib.N3_2 (fillChart)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem dist_pt_le (z w : ℂ) : dist (pt z) (pt w) ≤ Real.pi * ‖z - w‖ :=
  (CurveBorel.dist_le_sdist _ _).trans (N74_1Sep.sdist_pt_le z w)

theorem dist_const_le {c : Curve} {p : Sph} {r : ℝ} (hr : 0 ≤ r) (h : ∀ q ∈ c.trace, dist q p ≤ r) :
    dist c (.const p) ≤ Real.pi / 2 * r := by
  have e1 := N17_2Chart.ofRaw_rep c
  have h1 : dist (Curve.ofRaw c.rep) (Curve.ofRaw (ContinuousMap.const _ p)) ≤ Real.pi / 2 * r := by
    rw [CurveBorel.dist_ofRaw]
    refine (CurveBorel.matchCost_le_dist _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (ContinuousMap.dist_le hr).2 fun u => h _ (N17_2Chart.rep_mem_trace _ u)
  have e2 : Curve.const p = Curve.ofRaw (ContinuousMap.const _ p) := N1_2.ofFun_eq_ofRaw fun _ => rfl
  rw [e1, ← e2] at h1
  exact h1

/-- The chart at a small time is close to the identity. -/
theorem zip_near {b : Stage} (hb : Pre b) {t : ℝ≥0} (ht : 0 < t) {ε : ℝ}
    (h : ∀ r : ℝ≥0, r ≤ t → |b.W r| ≤ ε) {p : Sph} (hp : p ∈ closure half) :
    dist (b.zipChart t p) p ≤ Real.pi * (24 * ε + 8 * Real.sqrt t) := by
  obtain ⟨c, hc, hcW, -⟩ := hb.exists_full
  obtain ⟨h1, h2⟩ := LiftedFuture.zipChart_spec hc ht
  rw [zip_W hcW t] at h1 h2
  have h3 : ∀ q ∈ half, dist (b.zipChart t q) q ≤ Real.pi * (24 * ε + 8 * Real.sqrt t) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h2 z hz]
    refine (dist_pt_le _ _).trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
    exact N5_4.norm_unzip_sub_le (a := c) hc.2.2.1.1 hc.2.2.2 (fun r hr => by rw [hcW]; exact h r hr) hz
  haveI : (𝓝[half] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  have h4 : Tendsto (fun q => dist (b.zipChart t q) q) (𝓝[half] p) (𝓝 (dist (b.zipChart t p) p)) :=
    ((h1 p hp).tendsto.mono_left (nhdsWithin_mono _ subset_closure)).dist
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact le_of_tendsto h4 (eventually_nhdsWithin_of_forall h3)

theorem translate_near {r : ℝ} (hr : 0 ≤ r) (p : Sph) :
    dist (translate (r : ℂ) p) p ≤ Real.pi * r := by
  induction p using OnePoint.rec with
  | infty =>
    show dist pole pole ≤ _
    rw [_root_.dist_self]
    positivity
  | coe z =>
    refine (dist_pt_le (z + r) z).trans (le_of_eq ?_)
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr]

/-- The state at the root with the word `w`. -/
def bs (w : Word) : St := (.const (pt 0), w, bk id)

theorem ch_bs (w : Word) : EqOn (ch (bs w)) id (closure half) := fill_bk continuousOn_id

theorem zero_mem : pt 0 ∈ closure half := StrongMarkov.pt_mem_closure_half' le_rfl

theorem tipped_bs (w : Word) : Tipped (bs w) :=
  (N42_1Fin.finish_const (pt 0)).trans (ch_bs w zero_mem).symm

theorem cont_const : Cont (.const (pt 0)) := by
  refine ⟨?_, N42_1Fin.start_const _⟩
  rw [DefectA06.trace_const]
  exact singleton_subset_iff.2 zero_mem

/-- A state whose arc and chart are within `r` of the constant arc at `0` and of the identity. -/
structure Near (x : St) (r : ℝ) : Prop where
  tip : Tipped x
  chart : ∀ p ∈ closure half, dist (ch x p) p ≤ r
  trace : ∀ q ∈ x.1.trace, dist q (pt 0) ≤ r

theorem near_bs (w : Word) : Near (bs w) 0 := by
  refine ⟨tipped_bs w, fun p hp => ?_, fun q hq => ?_⟩
  · rw [ch_bs w hp, id, _root_.dist_self]
  · have : q = pt 0 := by simpa [bs, DefectA06.trace_const] using hq
    rw [this, _root_.dist_self]

theorem Near.mono {x : St} {r r' : ℝ} (h : Near x r) (hr : r ≤ r') : Near x r' :=
  ⟨h.tip, fun p hp => (h.chart p hp).trans hr, fun q hq => (h.trace q hq).trans hr⟩

theorem arc_near {x : St} {c : Curve} (hc : Cont c) {ρ r : ℝ} (hx : Near x ρ) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (h : ∀ q ∈ c.trace, dist q (pt 0) ≤ r) :
    dist (arcOf x c) (.const (pt 0)) ≤ Real.pi / 2 * (ρ + r) := by
  refine dist_const_le (by positivity) fun q hq => ?_
  have h1 := N7_3Fin.map_facts hc.1 (ch_cont x)
  have h2 : x.1.finish = (c.map (ch x)).start := by
    rw [h1.1, hc.2]; exact hx.tip
  have h3 : (arcOf x c).trace = _ := N7_3Fin.trace_join h2
  rw [h3, show (c.map (fillChart x.2.2)).trace = _ from h1.2.2] at hq
  rcases hq with hq | ⟨q', hq', rfl⟩
  · linarith [hx.trace q hq]
  · linarith [dist_triangle (ch x q') q' (pt 0), hx.chart q' (hc.1 hq'), h q' hq']

theorem line_near {r : ℝ} (hr : 0 ≤ r) : ∀ q ∈ (linePiece 0 r).trace, dist q (pt 0) ≤ Real.pi * r := by
  rw [N7_3Fin.linePiece_eq, N19_2.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  refine (dist_pt_le (((u : ℝ) * r : ℝ) : ℂ) 0).trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg u.2.1 hr)]
  exact mul_le_of_le_one_left hr u.2.2

/-- The first position is small. -/
theorem pstn_small {m : ℕ} {W : ℝ → ℝ} (hW : Continuous W) {t ε e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e)
    (hε : 0 ≤ ε) (h : ∀ s ∈ Icc (0 : ℝ) t, |W s| ≤ ε) (y : Fin m → ℝ) :
    (pstn e y t W).1 ≤ e + 2 * Real.sqrt t + 2 * ε := by
  have h1 := rightImg_near_le (W := fun _ => (0 : ℝ)) (W' := fun s => -W s) continuous_const hW.neg ht hε
    (fun s hs => by rw [zero_sub, neg_neg]; exact h s hs) e e
  rw [N1_2.rightImg_zero_driver he ht, sub_self, abs_zero, add_zero] at h1
  have h2 : Real.sqrt (e ^ 2 + 4 * t) ≤ e + 2 * Real.sqrt t := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t, mul_nonneg he (Real.sqrt_nonneg t)]
  show -(-rightImg (fun s => -W s) (- -e) t - W t) ≤ _
  rw [neg_neg]
  linarith [(abs_le.1 (h t ⟨ht, le_rfl⟩)).2]

/-- Uniform continuity, for functions with values in `[0,∞]`. -/
def UC (Φ : Curve → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a b : Curve, dist a b ≤ δ → Φ a ≤ Φ b + ε

theorem pushed_cw {k β e : ℝ} {m : ℕ} (d y : Fin m → ℝ) (W : ℝ → ℝ) (t : ℝ) :
    pushed (cw k β e 0 (mk d y)) W t = cw k β (pstn e y t W).1 (pstn e y t W).2.1
      (mk d (pstn e y t W).2.2) := by
  unfold pushed cw pstn
  simp only [List.map_cons, List.map_nil, neg_neg]
  rw [mk_map d y fun x => N6_4Fin.posR W t x]

variable {k : ℝ}

/-- The state of the pass along `vst` after the first connector. -/
theorem Fv_succ {β : ℝ} {m : ℕ} {d : Fin m → ℝ} {x : ℝ × ℝ × (Fin m → ℝ)} (hx : x ∈ Pos m)
    (Φ : Curve → ℝ≥0∞) (n : ℕ) :
    Fv k β d Φ (n + 1) x = val k .right Φ n (conS k .right (ini k .right (vst β d x))) ∧
      ¬ (passWord k .right (vst β d x)).ready ∧ sit .right (passWord k .right (vst β d x)) ≠ ∅ ∧
        nxt .right (passWord k .right (vst β d x)) = x.1 := by
  obtain ⟨h1, h2, h3⟩ : ¬ (passWord k .right (vst β d x)).ready ∧
      sit .right (passWord k .right (vst β d x)) ≠ ∅ ∧ nxt .right (passWord k .right (vst β d x)) = x.1 :=
    site_first (k := k) (vst_valid (β := β) (d := d) hx)
  refine ⟨?_, h1, h2, h3⟩
  unfold Fv
  rw [ite_eq_left hx]
  show (if (passWord k .right (vst β d x)).ready then _ else
    if sit .right (passWord k .right (vst β d x)) = ∅ then _ else _) = _
  rw [ite_eq_right h1, ite_eq_right h2]

/-- **The state at a small time and the pass along `vst`.** -/
theorem org_compare (hk : ordinary k) {Φ : Curve → ℝ≥0∞} (hΦ : UC Φ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {m : ℕ} {β : ℝ} {d y : Fin m → ℝ} {e : ℝ} {t : ℝ≥0} {a : Stage} {Q : Curve}
      {T : N3_2.BankMap} (n : ℕ), Near (Q, cw k β e 0 (mk d y), T) r₀ →
      -2 < β → (∀ i, d i ≠ 0) → 0 ≤ e → e ≤ r₀ → 0 < t → Real.sqrt t ≤ r₀ → (t : ℝ≥0∞) < a.life →
      Pre a → (∀ r : ℝ≥0, r ≤ t → |a.W r| ≤ r₀) → pstn e y t a.toDrive.realDriver ∈ Pos m →
      val k .right Φ n (cutS (Q, cw k β e 0 (mk d y), T) t a) ≤
          Fv k β d Φ (n + 1) (pstn e y t a.toDrive.realDriver) + ε ∧
        Fv k β d Φ (n + 1) (pstn e y t a.toDrive.realDriver) ≤
          val k .right Φ n (cutS (Q, cw k β e 0 (mk d y), T) t a) + ε := by
  obtain ⟨δ, hδ, hΦδ⟩ := hΦ ε hε
  have hpi := Real.pi_pos
  refine ⟨δ / (19 * Real.pi ^ 2), by positivity, ?_⟩
  intro m β d y e t a Q T n hN hβ hd he her ht htr htl ha hW hpos
  set r₀ := δ / (19 * Real.pi ^ 2) with hr₀
  have hr0 : 0 < r₀ := by rw [hr₀]; positivity
  have hδr : δ = 19 * Real.pi ^ 2 * r₀ := by rw [hr₀]; field_simp
  set W := a.toDrive.realDriver with hWd
  have hWc : Continuous W := ha.cont.comp continuous_real_toNNReal
  set P := pstn e y t W with hP
  set w := cw k β e 0 (mk d y) with hw
  obtain ⟨hF, hnr, hE, hnx⟩ := Fv_succ (k := k) (β := β) (d := d) hpos Φ n
  set v := vst β d P with hv
  set b : St := (Q, w, T) with hb
  set z := cutS b t a with hz
  set x := conS k .right (ini k .right v) with hx
  have hvv : v.valid := vst_valid hpos
  obtain ⟨hn1, hIx⟩ := inv_con hk (inv_ini (k := k) (s := .right) hvv) hnr hE
  have hrel : Rel k .right x.2.1 z.2.1 := by
    show Rel k .right ((passWord k .right v).atNewRoot k (nxt .right (passWord k .right v))) (pushed w W t)
    rw [hnx, hw, pushed_cw]
    exact vst_root hk hβ hd hpos
  -- the two states with the same word
  obtain ⟨c, hc⟩ := ha.exists_cuts ht htl
  set z' : St := (z.1, x.2.1, z.2.2) with hz'
  have e1 : val k .right Φ n z = val k .right Φ n z' :=
    ((val_congr hk (aeFit hk .right) Φ n (x := z') (x' := z) rfl rfl hrel).1).symm
  have hMet : Met k .right x.2.1 := ⟨v, x, hIx, rfl⟩
  have hTz : Tipped z' := tipped_next hN.tip hc.seg hc.cont hc.maps hc.tip x.2.1
  have hTx : Tipped x := hIx.trav.tip
  -- the charts
  have hp0 : 0 < P.1 := hpos.1
  have hp1 : P.1 ≤ 5 * r₀ := by
    have h1 := pstn_small hWc t.coe_nonneg he hr0.le (fun s hs => hW _ (Real.toNNReal_le_iff_le_coe.2 hs.2)) y
    linarith
  have hZ : ∀ p ∈ closure half, dist (ch z' p) p ≤ r₀ + Real.pi * (32 * r₀) := fun p hp => by
    have h1 : ch z' p = ch b (a.zipChart t p) := by
      show fillChart (bk (fillChart b.2.2 ∘ a.zipChart t)) p = _
      exact fill_bk ((ch_cont b).comp hc.cont hc.maps) hp
    rw [h1]
    have h2 : dist (a.zipChart t p) p ≤ Real.pi * (32 * r₀) :=
      (zip_near ha ht hW hp).trans (mul_le_mul_of_nonneg_left (by linarith) hpi.le)
    linarith [dist_triangle (ch b (a.zipChart t p)) (a.zipChart t p) p, hN.chart _ (hc.maps hp)]
  have hX : ∀ p ∈ closure half, dist (ch x p) p ≤ Real.pi * (5 * r₀) := fun p hp => by
    have h1 : ch x p = translate ((P.1 : ℝ) : ℂ) p := by
      show fillChart (bk (fillChart (ini k .right v).2.2 ∘
        translate ((nxt .right (passWord k .right v) : ℝ) : ℂ))) p = _
      rw [hnx]
      exact (fill_bk (comp_cont (ch_cont (ini k .right v)) (emb_translate P.1)) hp).trans
        (ch_ini v ((emb_translate P.1).maps hp))
    rw [h1]
    exact (translate_near hp0.le p).trans (mul_le_mul_of_nonneg_left hp1 hpi.le)
  have hch : ∀ p ∈ closure half, dist (ch z' p) (ch x p) ≤ Real.pi * (38 * r₀) := fun p hp => by
    have h1 := dist_triangle_right (ch z' p) (ch x p) p
    nlinarith [hZ p hp, hX p hp, Real.pi_gt_three]
  -- the arcs
  have hA : dist z'.1 (.const (pt 0)) ≤ Real.pi / 2 * (r₀ + Real.pi * (32 * r₀)) := by
    refine arc_near hc.seg hN hr0.le (by positivity) fun q hq => ?_
    rw [segment_raw (N2_5.continuous_eta_of_generated ha.gen), N19_2.trace_ofRaw] at hq
    obtain ⟨u, rfl⟩ := hq
    refine (dist_pt_le _ 0).trans (mul_le_mul_of_nonneg_left ?_ hpi.le)
    rw [sub_zero]
    refine (N5_4.norm_eta_le ha.gen ha.cont ha.zero htl hW ?_).trans (by linarith)
    refine Real.toNNReal_le_iff_le_coe.2 ?_
    exact mul_le_of_le_one_right t.2 u.2.2
  have hB : dist x.1 (.const (pt 0)) ≤ Real.pi / 2 * (0 + Real.pi * (5 * r₀)) := by
    have h1 : x.1 = arcOf (bs w) (linePiece 0 P.1) := by
      show arcOf (ini k .right v) (linePiece 0 (nxt .right (passWord k .right v))) = _
      rw [hnx]
      rfl
    rw [h1]
    refine arc_near (cont_line P.1) (near_bs w) le_rfl (by positivity) fun q hq => ?_
    exact (line_near hp0.le q hq).trans (mul_le_mul_of_nonneg_left hp1 hpi.le)
  have hAB : dist z'.1 x.1 ≤ δ := by
    have h1 := dist_triangle_right z'.1 x.1 (.const (pt 0))
    nlinarith [mul_pos (mul_pos hpi hpi) hr0, mul_pos (mul_pos hpi hr0) (sub_pos.2 Real.pi_gt_three)]
  have hCD : Real.pi / 2 * (Real.pi * (38 * r₀)) ≤ δ := by
    nlinarith [mul_pos (mul_pos hpi hpi) hr0]
  rw [e1, hF]
  refine ⟨val_near hk (aeFit hk .right) n rfl hMet hTz hTx fun c hc => ?_,
    val_near hk (aeFit hk .right) n rfl hMet hTx hTz fun c hc => ?_⟩
  · exact hΦδ _ _ ((dist_arc_le hTz hTx (by positivity) hch hc).trans (max_le hAB hCD))
  · refine hΦδ _ _ ?_
    rw [dist_comm]
    exact (dist_arc_le hTz hTx (by positivity) hch hc).trans (max_le hAB hCD)

end IGBlueprint.Lib.N8_2Fin
