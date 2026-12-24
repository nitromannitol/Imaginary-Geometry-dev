import IGBlueprint.Lib.N11_4SglUnd
import IGBlueprint.Lib.N11_4SglDed
import IGBlueprint.Lib.N11_4SgcDed
import IGBlueprint.Lib.N7_3FinTwo
import IGBlueprint.Lib.N10_9MsFinB
import IGBlueprint.Lib.N11_1RepRec

/-! # Node 11.4, one pass at the gate: almost every pass

`Nice`: the strokes of the pass fit and stop at their first dead point (`ae_nice`). So all its cursors are cursors of `Runs` (`Nice.runs`).
`dead_val`: a dead point lies over a point of the wall at which the wall has a value `≤ 0`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N8_1Fin (bk Reg st)
open IGBlueprint.Lib.N11_4 (trav_ray st_value)

variable {k : ℝ} {t : Side} {w : Wall} {h : HField} {n : ℕ}

/-- The cursor `n` of the pass, and the stage which is sampled there. -/
abbrev pc (k : ℝ) (t : Side) (w : Wall) (h : HField) (n : ℕ) : Cursor := (upPass k t w h).cursor n
abbrev sg (k : ℝ) (t : Side) (w : Wall) (h : HField) (n : ℕ) : Stage := sampleStage (k, (pc k t w h n).w, (pc k t w h n).h)

/-- A pass whose strokes fit and stop at their first dead point. -/
structure Nice (k : ℝ) (t : Side) (w : Wall) (h : HField) : Prop where
  fit : Regular (upPass k t w h)
  reg : ∀ n, (pc k t w h n).done = false → (pc k t w h n).w.ready → sg k t w h n ∈ Reg
  dead : ∀ n, (pc k t w h n).done = false → (pc k t w h n).w.ready → (sg k t w h n).path.trace ∩ dead t (pc k t w h n).w ⊆ {(sg k t w h n).path.finish}

/-- The step `n` of the induction of 7.3, for one pass. -/
theorem ind (hk : ordinary k) (hw : w.valid) (n : ℕ) : Ind ((passWord k t w).field k) k t (fun _ => ()) (fun _ => w) id n := by
  have : IsProbabilityMeasure ((passWord k t w).field k) := N7_1F.isProb_word k _
  exact ind_all hk (Eventually.of_forall fun _ => hw) (first (s := t) hk hw) n

theorem smp_eq {v : Word} (hr : v.ready) (g : HField) : smp k (v, g) = sampleStage (k, v, g) := ite_eq_left hr

/-- The kernel of 7.3 is the field of the word of the cursor. -/
theorem kap_eq (hk : ordinary k) (hS : St k t w h (pc k t w h n)) :
    kap Unit k n (obs k t (fun _ => ()) (fun _ => w) id n h) = (pc k t w h n).w.field k := by
  show WK k ((obs k t (fun _ => ()) (fun _ => w) id n h).2 n).2.1 = _
  rw [obs_self]
  exact WK_eq hk hS.ord

theorem smp_stage (hk : ordinary k) {v : Word} (hv : v.ready) : (v.field k).map (fun g => smp k (v, g)) = stageLaw k v := by
  have hm : Measurable fun g : HField => smp k (v, g) := (measurable_smp k).comp (measurable_const.prodMk measurable_id)
  rw [← N15_6.coupled_fst hk.1 hv.1, ← smp_law hk hv]
  exact (Measure.map_map measurable_fst (hm.prodMk measurable_id)).symm

theorem ae_dead_n (hk : ordinary k) (hw : w.valid) (n : ℕ) : ∀ᵐ h ∂(passWord k t w).field k, (pc k t w h n).done = false → (pc k t w h n).w.ready →
    (pth (smp k ((pc k t w h n).w, (pc k t w h n).h))).trace ∩ dead t (pc k t w h n).w ⊆ {(pth (smp k ((pc k t w h n).w, (pc k t w h n).h))).finish} := by
  have I := ind (t := t) hk hw n
  let N : Set (Obs Unit × HField) := {q | (q.1.2 n).2.1.ready →
    (pth (smp k ((q.1.2 n).2.1, q.2))).trace ∩ dead t (q.1.2 n).2.1 ⊆ {(pth (smp k ((q.1.2 n).2.1, q.2))).finish}}
  have mw : Measurable fun q : Obs Unit × HField => (q.1.2 n).2.1 := (measurable_wat n).comp measurable_fst
  have hN : MeasurableSet N := by
    have h1 : MeasurableSet {q : Obs Unit × HField | (q.1.2 n).2.1.ready} := mw measurableSet_rdy
    exact h1.imp (((measurable_pth.comp ((measurable_smp k).comp (mw.prodMk measurable_snd))).prodMk mw) (N11_4Sgc.meas_first t))
  have h1 := (I.law.ae_iff hN).2 ?_
  · refine ((ae_restrict_iff'₀ I.nul).1 h1).mono fun h h2 ha hr => ?_
    have h3 := h2 ha
    change _ → _ at h3
    rw [obs_self] at h3
    exact h3 hr
  · refine (ae_restrict_iff'₀ I.nul).2 (I.inv.mono fun h hS ha => ?_)
    have hS : St k t w h (pc k t w h n) := hS ha
    rw [kap_eq hk hS]
    by_cases hr : (pc k t w h n).w.ready
    · have hc : Cls k t (pc k t w h n).w := ⟨hS.ord, fun r hr' => hS.hgt.cum_opp hk hS.ord hr'⟩
      have m : Measurable fun g : HField => smp k ((pc k t w h n).w, g) := (measurable_smp k).comp (measurable_const.prodMk measurable_id)
      have a1 : ∀ᵐ a ∂stageLaw k (pc k t w h n).w, (pth a).trace ∩ dead t (pc k t w h n).w ⊆ {(pth a).finish} := by
        filter_upwards [ae_dead (t := t) hk hr hc, ae_smp_fit hk hr hc] with a h1 h2
        rw [pth_eq h2.1]; exact h1
      rw [← smp_stage hk hr] at a1
      filter_upwards [ae_of_ae_map m.aemeasurable a1] with g hg
      show _ → _
      rw [obs_self]
      exact fun _ => hg
    · refine Eventually.of_forall fun g hh => absurd ?_ hr
      have hh : ((obs k t (fun _ => ()) (fun _ => w) id n h).2 n).2.1.ready := hh
      rwa [obs_self] at hh

/-- **Almost every pass is nice.** -/
theorem ae_nice (hk : ordinary k) (hw : w.valid) : ∀ᵐ h ∂(passWord k t w).field k, Nice k t w h := by
  have : IsProbabilityMeasure ((passWord k t w).field k) := N7_1F.isProb_word k _
  have h1 : ∀ᵐ h ∂(passWord k t w).field k, Regular (upPass k t w h) :=
    ae_regular' hk (Eventually.of_forall fun _ => hw) (first (s := t) hk hw)
  filter_upwards [h1, ae_all_iff.2 fun n => (ind (t := t) hk hw n).fit hk, ae_all_iff.2 fun n => ae_dead_n (t := t) hk hw n] with h a1 a2 a3
  have a4 : ∀ n, (pc k t w h n).done = false → (pc k t w h n).w.ready → sg k t w h n ∈ Reg := fun n hd hr => by
    have h3 : smp k ((pc k t w h n).w, (pc k t w h n).h) ∈ Reg := (a2 n hd hr).1
    rwa [smp_eq hr] at h3
  refine ⟨a1, a4, fun n hd hr => ?_⟩
  have := a3 n hd hr
  rw [smp_eq hr, pth_eq (a4 n hd hr)] at this
  exact this

theorem Nice.st (hN : Nice k t w h) (hk : ordinary k) (hw : w.valid) (hd : (pc k t w h n).done = false) : St k t w h (pc k t w h n) :=
  (st_all (p := upPass k t w h) hk hw hN.fit n hd).1

/-- **All cursors of a nice pass are cursors of `Runs`.** -/
theorem Nice.runs (hN : Nice k t w h) (hk : ordinary k) (hw : w.valid) : ∀ n, (pc k t w h n).done = false → N11_4Sdg.Runs k t w (pc k t w h n)
  | 0, _ => .zero h
  | n + 1, hd => by
    have h0 : (pc k t w h n).done = false := not_done_of_succ hd
    have hl : ¬isLast k t (pc k t w h n) := not_last hd
    have ih := hN.runs hk hw n h0
    have e : pc k t w h (n + 1) = (pc k t w h n).step k t := cursor_succ (upPass k t w h) n
    rw [e]
    unfold isLast at hl
    unfold Cursor.step
    rw [h0]
    simp only [Bool.false_eq_true, ite_false]
    by_cases hr : (pc k t w h n).w.ready
    · simp only [hr, ite_true] at hl ⊢
      have hF : Fit t (pc k t w h n).w (sg k t w h n) := hN.fit n h0 hr
      have hlt : (sg k t w h n).life < ⊤ := lt_top_iff_ne_top.2 hl
      have := N11_4Sdg.Runs.act _ _ ih hr (hN.reg n h0 hr) hF hlt (dead_end hk (hN.st hk hw h0) hF hlt) (hN.dead n h0 hr)
      unfold Cursor.activeStep
      simp only [hl, ite_false]
      exact this
    · simp only [hr, ite_false] at hl ⊢
      exact .conn _ ih hr hl

/-- **A dead point lies over a point of the wall with a value `≤ 0`.** -/
theorem dead_val {c : Cursor} (hk : ordinary k) (hS : St k t w h c) {p : Sph} (hp : p ∈ dead t c.w) :
    ∃ r : ℝ, 0 < r ∧ c.chart p = realPt (t.sign * r) ∧ w.val r ≤ 0 := by
  obtain ⟨r₀, h0, hc, rfl⟩ := hp
  have ss : ∀ x : ℝ, t.sign * (t.sign * x) = x := fun x => by rw [← mul_assoc, sign_sq, one_mul]
  have hT := hS.trav
  obtain ⟨g, hg, hm⟩ := hT.real
  have hray : ∀ z : ℝ, 0 < z → 0 < t.sign * g (t.sign * z) := fun z hz => by
    have h1 := trav_ray hT (x := t.sign * z) (show 0 < t.sign * (t.sign * z) by rw [ss]; exact hz)
    rw [hg _ (by rw [ss]; exact hz.le)] at h1
    obtain ⟨y, hy, e⟩ := h1
    rw [← realPt_inj e]; exact hy
  set r := t.sign * g (t.sign * r₀) with hr
  have hr0 : 0 < r := hray r₀ h0
  refine ⟨r, hr0, by rw [hr, ss]; exact hg _ (by rw [ss]; exact h0.le), ?_⟩
  have key : c.w.cum t r₀ = w.val r - 2 := by
    refine st_value hS t h0.le ?_ hk.1
    have cG : ContinuousAt (fun z : ℝ => t.sign * g (t.sign * z)) r₀ := by
      have h1 : Continuous fun z : ℝ => c.chart (realPt (t.sign * z)) :=
        hT.emb.cont.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))) fun z => realPt_mem _
      have h2 : ContinuousAt (fun z : ℝ => realPt (g (t.sign * z))) r₀ :=
        h1.continuousAt.congr (Filter.eventually_of_mem (Ioi_mem_nhds h0) fun z (hz : 0 < z) => hg _ (by rw [ss]; exact hz.le))
      have h3 : IsOpenEmbedding (fun x : ℂ => (x : Sph)) := OnePoint.isOpenEmbedding_coe
      have h4 : ContinuousAt (fun z : ℝ => ((g (t.sign * z) : ℝ) : ℂ)) r₀ := h3.isInducing.continuousAt_iff.2 h2
      have h5 : ContinuousAt (fun z : ℝ => g (t.sign * z)) r₀ := by
        have := Complex.continuous_re.continuousAt.comp h4
        exact this
      exact continuousAt_const.mul h5
    have up : ∀ z, r₀ < z → r < t.sign * g (t.sign * z) := fun z hz => by
      cases t
      · simp only [Side.sign] at *
        have := hm (show 0 ≤ (-1:ℝ) * (-1 * z) by linarith) (show 0 ≤ (-1:ℝ) * (-1 * r₀) by linarith) (by linarith)
        linarith
      · simp only [Side.sign] at *
        have := hm (show 0 ≤ (1:ℝ) * (1 * r₀) by linarith) (show 0 ≤ (1:ℝ) * (1 * z) by linarith) (by linarith)
        linarith
    have T : Tendsto (fun z : ℝ => t.sign * g (t.sign * z)) (𝓝[>] r₀) (𝓝[>] r) :=
      tendsto_nhdsWithin_iff.2 ⟨cG.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => up z hz⟩
    filter_upwards [T.eventually (val_right w r), self_mem_nhdsWithin] with z hz (hzr : r₀ < z)
    have z0 : 0 < z := h0.trans hzr
    have hzs : t.sign * z ∈ t.ray := by show 0 < t.sign * (t.sign * z); rw [ss]; exact z0
    have e : c.chart (realPt (t.sign * z)) = realPt (g (t.sign * z)) := hg _ (by rw [ss]; exact z0.le)
    have hopp : c.chart (realPt (t.sign * z)) ∉ t.opp.physicalRay := by
      rw [e]
      rintro ⟨y, hy, e'⟩
      have h2 : 0 < t.opp.sign * y := hy
      rw [realPt_inj e', sign_opp] at h2
      linarith [hray z z0]
    refine ⟨fun hh => absurd hh hopp, fun _ => ?_⟩
    have hnear : near t c.chart (t.sign * z) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hzs) fun x hx => trav_ray hT hx
    have ha : |g (t.sign * z)| = t.sign * g (t.sign * z) := by
      have h1 : |t.sign| = 1 := by cases t <;> simp [Side.sign]
      rw [← abs_of_pos (hray z z0), abs_mul, h1, one_mul]
    have hv : value (realPt (g (t.sign * z))) = ((g (t.sign * z) : ℝ) : ℂ) := rfl
    have hseen : seen t w c.chart (t.sign * z) = w.val r := by
      unfold seen
      rw [ite_eq_left hnear, e, hv, Complex.ofReal_re, ha]
      exact hz
    rw [hseen]; ring
  linarith

end IGBlueprint.Lib.N11_4Sgl
