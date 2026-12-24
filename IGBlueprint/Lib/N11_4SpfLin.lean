import IGBlueprint.Lib.N11_4SpfFrn
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N7_3FinPass
import IGBlueprint.Lib.N42_1FinOrder

/-!
# Node 11.4, one pass: the connectors run along the wall

`OnRay`: a state of the pass whose chart is a translation and whose past is the part of the ray `t` up to its tip. `adv_ray`: a connector
keeps this. `val_tip`: where a chord can start, the wall is positive at the tip. `lineStep`: `LineStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Spf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Sdp IGBlueprint.Lib.N11_4Strokes
open IGBlueprint.Lib.N7_3Fin

attribute [local instance] PathMeasurable.sph_borel
attribute [-instance] IGBlueprint.curveTopology

variable {k : ℝ} {t : Side} {w : Wall} {c : Cursor}

/-- The past is the part of the ray from `0` to `x`, and the chart is the translation to `x`. -/
structure OnRay (t : Side) (c : Cursor) (x : ℝ) : Prop where
  pos : 0 ≤ t.sign * x
  chart : c.chart = translate (x : ℂ)
  tr : c.past.trace = realPt '' {y | 0 ≤ t.sign * y ∧ t.sign * y ≤ t.sign * x}

theorem comp_translate (x y : ℝ) : translate (x : ℂ) ∘ translate (y : ℂ) = translate ((x + y : ℝ) : ℂ) := by
  funext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (z + (y : ℂ) + (x : ℂ)) = pt (z + ((x + y : ℝ) : ℂ))
    congr 1; push_cast; ring

/-- The rest of the ray completes the past. -/
theorem OnRay.whole {x : ℝ} (h : OnRay t c x) (hT : Trav t c.chart c.past) : c.past.join ((alongRay t).map c.chart) = alongRay t := by
  have hl := last_alongRay t
  have htip : c.past.finish = realPt x := by rw [hT.tip, h.chart, ← realPt_zero, translate_realPt, zero_add]
  obtain ⟨t1, t2, t3, t4⟩ := tail_facts t x
  have e : (alongRay t).map c.chart = tail t x := by rw [h.chart]; rfl
  rw [e]
  rcases hT.simple with hs | hc
  · have hj : c.past.finish = (tail t x).start := htip.trans t1.symm
    have hs2 := simple_join hj hs t3 fun p hp hp' => by
      rw [h.tr] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      rw [t4] at hp'
      rcases hp' with h1 | ⟨z, hz, h1⟩
      · exact absurd h1 (OnePoint.coe_ne_infty _)
      · have h2 := realPt_inj h1
        subst h2
        rw [t1]
        exact congrArg realPt (mul_left_cancel₀ (sign_ne t) (le_antisymm hy.2 hz))
    refine N6_4.eq_of_trace hs2 hl.simple ?_ ?_ ?_
    rotate_left
    · rw [N42_1Fin.start_join hj, hT.walk.start, hl.walk.start]
    · rw [N42_1Fin.finish_join hj, t2, hl.fin]
    · rw [trace_join hj, h.tr, t4, alongRay_trace]
      ext p
      constructor
      · rintro (⟨y, hy, rfl⟩ | rfl | ⟨y, hy, rfl⟩)
        · exact .inr ⟨y, hy.1, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨y, h.pos.trans hy, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact .inr (.inl rfl)
        · rcases le_total (t.sign * y) (t.sign * x) with h1 | h1
          · exact .inl ⟨y, ⟨hy, h1⟩, rfl⟩
          · exact .inr (.inr ⟨y, h1, rfl⟩)
  · have hx : x = 0 := by
      have h1 : realPt x = pt 0 := by rw [← htip, hc]; exact N7_3Base.curve_const_run _ _
      exact realPt_inj (h1.trans realPt_zero.symm)
    subst hx
    have e2 : tail t 0 = alongRay t := by
      refine N15_8Fin.map_ident _ fun q => ?_
      induction q using OnePoint.rec with
      | infty => rfl
      | coe z => show pt (z + ((0 : ℝ) : ℂ)) = pt z; rw [Complex.ofReal_zero, add_zero]
    rw [e2, hc, N7_3Geometry.const_join_eq hl.walk.start]

/-- What the connectors keep: the pass is over and was the ray, or it is on the ray. -/
def Runs (k : ℝ) (t : Side) (w : Wall) (c : Cursor) : Prop :=
  (c.done = true ∧ c.past = alongRay t) ∨ (St k t w 0 c ∧ ∃ x, OnRay t c x)

theorem runs_begin (hw : w.valid) : Runs k t w (Cursor.beginPass k t w 0) := by
  refine .inr ⟨st_begin hw, 0, by simp, ?_, ?_⟩
  · funext p
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z => show pt z = pt (z + ((0 : ℝ) : ℂ)); rw [Complex.ofReal_zero, add_zero]
  · show (Curve.const (pt 0)).trace = _
    rw [DefectA06.trace_const]
    ext p
    constructor
    · rintro rfl
      exact ⟨0, by simp, realPt_zero⟩
    · rintro ⟨y, hy, rfl⟩
      have h1 : t.sign * y = 0 := le_antisymm (by simpa using hy.2) hy.1
      have h2 : y = 0 := (mul_eq_zero.1 h1).resolve_left (sign_ne t)
      rw [h2]; exact realPt_zero

/-- **A connector runs along the wall.** -/
theorem adv_ray (hk : ordinary k) (h : Runs k t w c) : Runs k t w (adv k t c) := by
  rcases h with h | ⟨hS, x, hx⟩
  · unfold adv; rw [ite_eq_left (Or.inl h.1)]; exact .inl h
  by_cases hr : c.w.ready
  · unfold adv; rw [ite_eq_left (Or.inr hr)]; exact .inr ⟨hS, x, hx⟩
  have hd : ¬(c.done = true ∨ c.w.ready) := by rw [not_or]; exact ⟨by rw [hS.run]; exact Bool.false_ne_true, hr⟩
  have ha : adv k t c = c.connect k t := by unfold adv; exact ite_eq_right hd
  have hs : c.step k t = c.connect k t := by
    unfold Cursor.step
    rw [hS.run, ite_eq_right Bool.false_ne_true, ite_eq_right hr]
  rw [ha]
  by_cases hE : c.w.sites t ∩ t.ray = ∅
  · left
    unfold Cursor.connect
    simp only [ite_eq_left hE]
    exact ⟨rfl, hx.whole hS.trav⟩
  · have hl : ¬ isLast k t c := by unfold isLast; rw [ite_eq_right hr]; exact hE
    have h1 := (st_step hk hS (fun h => absurd h hr) hl).1
    rw [hs] at h1
    refine .inr ⟨h1, x + nextMark c.w t, ?_⟩
    have hy : 0 < t.sign * nextMark c.w t := (Finset.mem_filter.1 (nextMark_spec hE).1).2
    obtain ⟨h3, -, h5⟩ := trav_translate hy
    have hch := hS.trav.emb.cont
    have hsub := h3.walk.sub
    obtain ⟨m1, -, m3⟩ := map_facts hsub hch
    have hj : c.past.finish = ((linePiece 0 (nextMark c.w t)).map c.chart).start := by rw [m1, h3.walk.start, hS.trav.tip]
    unfold Cursor.connect
    simp only [ite_eq_right hE]
    refine ⟨by rw [mul_add]; linarith [hx.pos], ?_, ?_⟩
    · show c.chart ∘ translate ((nextMark c.w t : ℝ) : ℂ) = _
      rw [hx.chart, comp_translate]
    · show (c.past.join ((linePiece 0 (nextMark c.w t)).map c.chart)).trace = _
      rw [trace_join hj, m3, h5, hx.tr, hx.chart]
      ext p
      constructor
      · rintro (⟨y, hy1, rfl⟩ | ⟨_, ⟨y, hy1, rfl⟩, rfl⟩)
        · exact ⟨y, ⟨hy1.1, by rw [mul_add]; linarith [hy1.2]⟩, rfl⟩
        · rw [translate_realPt]
          refine ⟨y + x, ⟨?_, ?_⟩, rfl⟩ <;> rw [mul_add] <;> [linarith [hy1.1, hx.pos]; (rw [mul_add]; linarith [hy1.2])]
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        rcases le_total (t.sign * y) (t.sign * x) with h6 | h6
        · exact .inl ⟨y, ⟨hy1, h6⟩, rfl⟩
        · refine .inr ⟨_, ⟨y - x, ⟨?_, ?_⟩, rfl⟩, ?_⟩
          · rw [mul_sub]; linarith
          · rw [mul_add] at hy2; rw [mul_sub]; linarith
          · rw [translate_realPt, sub_add_cancel]

theorem runs_connected (hk : ordinary k) (hw : w.valid) : Runs k t w (connected k t w) := by
  have h : ∀ n, Runs k t w ((adv k t)^[n] (Cursor.beginPass k t w 0)) := fun n => by
    induction n with
    | zero => exact runs_begin hw
    | succ n ih => rw [Function.iterate_succ_apply']; exact adv_ray hk ih
  exact h _

/-- **Where a chord can start, the wall is positive at the tip.** -/
theorem val_tip (hk : ordinary k) (hS : St k t w 0 c) {x : ℝ} (hx : OnRay t c x) (hr : c.w.ready) : 0 < w.val (t.sign * x) := by
  obtain ⟨S, hSf, hS1⟩ := hS.hgt
  have hc : c.w.cum t 0 = w.val (t.sign * x) - 2 := by
    refine N8_4Fin.cum_root hk.1 hS.ord t (Eventually.frequently ?_)
    have h5 : ((fun r : ℝ => t.sign * r) ⁻¹' S).Finite := hSf.preimage fun a _ b _ e => mul_left_cancel₀ (sign_ne t) e
    have h6 : ∀ᶠ r in 𝓝[>] (0 : ℝ), w.val (t.sign * x + r) = w.val (t.sign * x) := by
      have : Tendsto (fun r : ℝ => t.sign * x + r) (𝓝[>] 0) (𝓝[>] (t.sign * x)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h7 : Tendsto (fun r : ℝ => t.sign * x + r) (𝓝 0) (𝓝 (t.sign * x + 0)) := (continuous_const.add continuous_id).tendsto 0
          rw [add_zero] at h7
          exact h7.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          have h8 : (0 : ℝ) < r := hr
          show t.sign * x < _
          linarith
      exact this.eventually (val_right w _)
    filter_upwards [(N8_4Fin.off_finite h5 0).filter_mono nhdsWithin_le_nhds, h6, self_mem_nhdsWithin] with r h1 h2 h3
    have h4 : (0 : ℝ) < r := h3
    have hv : ∀ y : ℝ, c.chart (realPt y) = realPt (y + x) := fun y => by rw [hx.chart, translate_realPt]
    have hp : 0 < t.sign * (t.sign * r + x) := by rw [mul_add, N8_4Fin.ss]; linarith [hx.pos]
    have hnear : near t c.chart (t.sign * r) := by
      have : ∀ᶠ y in 𝓝 (t.sign * r), 0 < t.sign * (y + x) :=
        (continuous_const.mul (continuous_id.add continuous_const)).continuousAt.eventually (lt_mem_nhds hp)
      exact this.mono fun y hy => ⟨y + x, hy, (hv y).symm⟩
    have hno : c.chart (realPt (t.sign * r)) ∉ t.opp.physicalRay := by
      rw [hv, mem_opp]; exact not_lt.2 hp.le
    rw [((hS1 _ (h1 h4.ne')).2.1) hno]
    unfold seen
    rw [ite_eq_left hnear, hv]
    have habs : |(value (realPt (t.sign * r + x))).re| = t.sign * x + r := by
      show |((t.sign * r + x : ℝ) : ℂ).re| = _
      have h1 : |t.sign * r + x| = t.sign * (t.sign * r + x) := by
        have h2 : |t.sign| = 1 := by cases t <;> norm_num [Side.sign]
        rw [← abs_of_pos hp, abs_mul, h2, one_mul]
      rw [Complex.ofReal_re, h1, mul_add, N8_4Fin.ss]; ring
    rw [habs, h2]; ring
  have := N8_1Fin.cum_of_ready hr t
  linarith

/-- **`LineStep`.** -/
theorem lineStep : LineStep := by
  intro k hk t w hw ψ hψ _ Z hZ _ hZ1
  obtain ⟨h1, h2⟩ := strokes_up k hk t w hw
  have hrun := runs_connected (t := t) hk hw
  generalize connected k t w = c at h1 h2 hrun
  rcases hrun with ⟨hd, hp⟩ | ⟨hS, x, hx⟩
  · rw [h1 hd, hp]
    have h3 : ∀ᵐ d ∂Measure.dirac (alongRay t), d = alongRay t := (ae_dirac_iff (N1_2.measurableSet_singleton_curve _)).2 rfl
    exact h3.mono fun d e => by rw [e]
  obtain ⟨hr, J, j1, j2, j3⟩ := h2 hS.run
  have hl := last_alongRay t
  have hK := hl.walk.sub
  have p0 : c.past.Prefix (alongRay t) := by
    have hj : c.past.finish = ((alongRay t).map c.chart).start := by rw [(map_facts hK hS.trav.emb.cont).1, hl.walk.start, hS.trav.tip]
    have := N10_9Fin.prefix_join hj
    rwa [hx.whole hS.trav] at this
  -- the past meets `Z`
  obtain ⟨r', a1, a2, a3⟩ := hZ1 _ hx.pos (val_tip hk hS hx hr)
  have hmem : realPt (t.sign * r') ∈ c.past.trace := by
    rw [hx.tr]; exact ⟨_, by rw [mem_ofPred_eq, N8_4Fin.ss]; exact ⟨a1, a2⟩, rfl⟩
  have key : ∀ d : Curve, d.trace ⊆ closure half → c.past.Prefix d → (d.map ψ).through Z = (c.past.map ψ).through Z := fun d hd hpd => by
    obtain ⟨τ, hτ, e⟩ := N11_1Rep.prefix_map hpd (hψ.mono hd)
    rw [← e]
    refine (N7_4.through_part_eq_of_hits _ hZ hτ.1 hτ.2 ?_).symm
    have h5 : ψ (realPt (t.sign * r')) ∈ (c.past.map ψ).trace := by
      rw [(map_facts hS.trav.walk.sub hψ).2.2]; exact mem_image_of_mem ψ hmem
    rw [← e] at h5
    obtain ⟨u, hu, eu⟩ := h5
    exact ⟨u, hu, by rw [eu]; exact a3⟩
  have hpre : ∀ᵐ d ∂upLaw k t w, c.past.Prefix d := by
    rw [← j2]
    have hm : MeasurableSet {d : Curve | c.past.Prefix d} := (measurable_const.prodMk measurable_id) measurableSet_prefix
    refine (ae_map_iff measurable_snd.aemeasurable hm).2 ?_
    have f1 : ∀ᵐ z ∂J, z.1.generated := ae_of_ae_map measurable_fst.aemeasurable (by
      rw [j1]; exact (N8_2Arc.ae_gen_stageLaw hk.1 hr.1).mono fun _ h => N4_6Gen.generated_of_mem h)
    filter_upwards [j3, f1] with z g1 g2
    have g4 : z.1.path.start = pt 0 := (N4_3Start.path_start g2).trans realPt_zero
    refine StrongMarkov.prefix_trans (N10_9Fin.prefix_join ?_) g1
    rw [(map_facts (N7_3Geometry.path_in_closure_half g2) hS.trav.emb.cont).1, g4, hS.trav.tip]
  filter_upwards [hpre, up_half hk t hw] with d d1 d2
  rw [key d d2 d1, key _ hK p0]

end IGBlueprint.Lib.N11_4Spf
