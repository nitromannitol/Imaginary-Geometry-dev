import IGBlueprint.Lib.N15_3Core

/-!
# Node 15.3: the restart chart

Two facts about the restart at a time `t` were assumed in `RestartChart` (N15_3Core).

* **The strict order of exposed force points** is proved here (`sep_right`). Before `t` the
  force point of an exposed mark stays strictly right of the driver, so the force point minus the
  driver solves the centred Loewner flow (`fsol_of_V`). Two solutions from `0 < x < y` stay
  ordered (`InteractingSLE.re_lt_of_isForwardSol`).
* **The restarted path ends at `pole`** on an infinite lifetime (`rpath_finish`): the restarted
  drive has lifetime `life - t`.

What is left is the visit statement `RestartVisit`, the image under the chart at `t` of a visit
after `t`. It is required only on an infinite lifetime. The finish statement in `RestartChart`
cannot hold on a finite lifetime, and the upper bound has an infinite lifetime almost surely
(`life_of_finish`). `upper_core'` and `upper_right'` are `upper_core` and `upper_right` with
`RestartVisit` in place of `RestartChart`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N15_3

open IGBlueprint IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N2_7Contact

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### The strict order of exposed force points -/

/-- A force point strictly right of the driver gives a solution of the centred flow. -/
theorem fsol_of_V (a : Drive) {V : ℝ≥0 → ℝ} (hVc : Continuous V) (hW : Continuous a.W) {x : ℝ}
    {t : ℝ≥0}
    (hV : ∀ s : ℝ≥0, s ≤ t → V s = x + ∫ r in (0 : ℝ)..s, 2 / (V r.toNNReal - a.W r.toNNReal))
    (hpos : ∀ s : ℝ≥0, s ≤ t → a.W s < V s) :
    QuantumZipper.IsForwardSol a.realDriver (x : ℂ) t
      (fun r => ((V r.toNNReal - a.W r.toNNReal : ℝ) : ℂ)) := by
  refine ⟨(Complex.continuous_ofReal.comp ((hVc.comp continuous_real_toNNReal).sub
    (hW.comp continuous_real_toNNReal))).continuousOn, fun r hr => ⟨?_, ?_⟩⟩
  · have hle : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    exact Complex.ofReal_ne_zero.2 (sub_pos.2 (hpos _ hle)).ne'
  · have hle : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    have h := hV r.toNNReal hle
    rw [Real.coe_toNNReal _ hr.1] at h
    have hi : ∫ s in (0 : ℝ)..r, (2 : ℂ) / ((V s.toNNReal - a.W s.toNNReal : ℝ) : ℂ) =
        ((∫ s in (0 : ℝ)..r, 2 / (V s.toNNReal - a.W s.toNNReal) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun s _ => ?_
      push_cast
      ring
    rw [hi]
    show ((V r.toNNReal - a.W r.toNNReal : ℝ) : ℂ) = (x : ℂ) - (a.W r.toNNReal : ℂ) +
        ((∫ s in (0 : ℝ)..r, 2 / (V s.toNNReal - a.W s.toNNReal) : ℝ) : ℂ)
    rw [h]
    push_cast
    ring

/-- **Exposed marks keep strictly ordered force points.** -/
theorem sep_right {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (hW : Continuous a.W) (hVc : ∀ j : Fin w.right.length, Continuous fun t => a.V .right j t)
    (hw : w.ordered) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {j0 j : Fin w.right.length}
    (hexp : a.exposed (w.xR j0) t) (hlt : w.xR j0 < w.xR j) :
    a.right w j0 t < a.right w j t := by
  have hw0 : a.W 0 = 0 := hp.1
  obtain ⟨-, -, hvR0, -, -, -, -, -, hwle, hmono, -, hintR, -, -, hvReq, -, -, -, -⟩ := hp
  have hlts : ∀ s : ℝ≥0, s ≤ t → (s : ℝ≥0∞) < a.life := fun s hs =>
    lt_of_le_of_lt (by exact_mod_cast hs) ht
  -- the mark is positive
  have hx0 : 0 < w.xR j0 := by
    rcases (hw.2.2.2 j0).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨u, hu⟩ := hexp
      obtain ⟨hne, heq⟩ := hu.2 0 ⟨le_rfl, t.2⟩
      apply hne
      rw [heq, intervalIntegral.integral_same, add_zero, ← h]
      show ((0 : ℝ) : ℂ) - (a.W (0 : ℝ).toNNReal : ℂ) = 0
      rw [Real.toNNReal_zero, hw0]
      simp
  have hj : j0 ≤ j := by
    by_contra h
    push Not at h
    exact absurd (hw.2.2.1 h.le) (not_le.2 hlt)
  have hint : ∀ (i : Fin w.right.length) (v : ℝ≥0), v ≤ t → IntervalIntegrable
      (fun s => 2 / N2_6.gapF (fun t => a.V .right (i : ℕ) t) a.W s) MeasureTheory.volume 0 v := by
    intro i v hv
    refine (intervalIntegrable_congr fun s _ => ?_).1 ((hintR v (hlts v hv) i).const_mul (-2))
    show -2 * (a.W s.toNNReal - a.V .right (i : ℕ) s.toNNReal)⁻¹ =
      2 / (a.V .right (i : ℕ) s.toNNReal - a.W s.toNNReal)
    rw [show a.V .right (i : ℕ) s.toNNReal - a.W s.toNNReal =
      -(a.W s.toNNReal - a.V .right (i : ℕ) s.toNNReal) by ring, div_neg, div_eq_mul_inv]
    ring
  -- the force point of the exposed mark stays right of the driver
  have hpos0 : ∀ s : ℝ≥0, s ≤ t → a.W s < a.V .right j0 s := by
    intro s hs
    have hne : a.V .right j0 s ≠ a.W s := fun he =>
      not_exposed_of_contact_local a hW hw0 (hVc j0) hx0 (hvR0 j0)
        (fun v hv => hvReq v (hlts v (hv.trans hs)) j0) (hint j0 s hs) he
        (exposed_mono a hexp hs)
    exact lt_of_le_of_ne (hwle s (hlts s hs) j0) (Ne.symm hne)
  have hpos1 : ∀ s : ℝ≥0, s ≤ t → a.W s < a.V .right j s := fun s hs =>
    (hpos0 s hs).trans_le (hmono s (hlts s hs) hj)
  have hv0 := fsol_of_V a (hVc j0) hW (fun s hs => hvReq s (hlts s hs) j0) hpos0
  have hv1 := fsol_of_V a (hVc j) hW (fun s hs => hvReq s (hlts s hs) j) hpos1
  have hr := InteractingSLE.re_lt_of_isForwardSol (hW.comp continuous_real_toNNReal)
    (show a.W (0 : ℝ).toNNReal = 0 by rw [Real.toNNReal_zero, hw0]) hx0 hlt hv0 hv1 t
    ⟨t.2, le_rfl⟩
  simp only [Complex.ofReal_re, Real.toNNReal_coe] at hr
  show a.V .right j0 t < a.V .right j t
  linarith

/-! ### The end of the restarted path -/

/-- **The restarted path ends at `pole`** on an infinite lifetime. -/
theorem rpath_finish (w : Word) (t : ℝ≥0) {a : Stage} (hl : a.life = ⊤) :
    (StageMarkov.rpath w t a).finish = pole := by
  unfold StageMarkov.rpath N61_1.pathOf
  rw [N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply]
  split_ifs
  · have hl' : (N61_1.mkStage (N2_1.Ψ w (StageMarkov.stSh w t a))).life = ⊤ := by
      show a.life - t = ⊤
      rw [hl]
      exact ENNReal.top_sub_coe
    simp [Stage.fromTime, Stage.endPoint, hl']
  · rfl

/-! ### The upper bound from the visit statement -/

/-- **The visit statement of the restart chart**: on an infinite lifetime, a right mark exposed
at `t > 0` and visited after `t` is visited by the restarted path at its position relative to
the tip. -/
def RestartVisit (K : ℝ) : Prop :=
  ∀ (w : Word), w.ordered → ∀ j0 : Fin w.right.length, ∀ (e : Experiment)
    (X : e.space → Stage), Runs K w e.law X → ∀ᵐ ω ∂e.law, (X ω).life = ⊤ →
      ∀ t : ℝ≥0, 0 < t → (X ω).toDrive.exposed (w.xR j0) t →
        (∃ u, t ≤ u ∧ (X ω).η u = (w.xR j0 : ℂ)) →
        ((X ω).toDrive.right w j0 t - (X ω).W t) ∈ (StageMarkov.rpath w t (X ω)).realTrace

/-- `upper_core` with the restart chart reduced to `RestartVisit`. -/
theorem upper_core' {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (jy j0 : Fin w.right.length) (hy0 : 0 < w.xR jy) (hyx : w.xR jy < w.xR j0)
    (hgap : ∀ i, w.xR jy ≤ w.xR i → w.xR i ≤ w.xR j0 → i = jy ∨ i = j0)
    (hy2 : -2 < w.cum .right (w.xR jy))
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole)
    (hvy : ∀ᵐ c ∂chordal K w, w.xR jy ∈ c.realTrace)
    (hvx : ∀ᵐ c ∂chordal K w, w.xR j0 ∈ c.realTrace)
    (hRV : RestartVisit K) :
    w.cum .right (w.xR j0) ≤ crit K := by
  by_contra hn
  push Not at hn
  set y := w.xR jy with hydef
  set x := w.xR j0 with hxdef
  -- the bad set of the restart
  set E : Set (StageMarkov.St w.left.length w.right.length × Curve) :=
    {p | p.2.finish = pole ∧ realPt (p.1.2 j0) ∈ p.2.trace} with hEdef
  have hE : MeasurableSet E := by
    refine (measurable_snd measurableSet_finish_pole).inter ?_
    exact measurableSet_mem_trace (g := fun s : StageMarkov.St _ _ => realPt (s.2 j0))
      (N61_1.continuous_realPt.measurable.comp ((measurable_pi_apply j0).comp measurable_snd))
  set T : ℚ → ℝ≥0 := fun q => (q : ℝ).toNNReal with hTdef
  have hM : ∀ᵐ a ∂stageLaw K w, ∀ q : ℚ, 0 < q → ((T q : ℝ≥0) : ℝ≥0∞) < a.life →
      N6_3.rker hK w (T q) a (Prod.mk (StageMarkov.stSt w (T q) a) ⁻¹' E) = 0 →
        (StageMarkov.stSt w (T q) a, StageMarkov.rpath w (T q) a) ∉ E := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < q
    · have ht : 0 < T q := Real.toNNReal_pos.2 (by exact_mod_cast hq)
      filter_upwards [restart_null hK hw ht hE] with a ha _
      exact ha
    · exact Eventually.of_forall fun a h => absurd h hq
  have hRk : ∀ᵐ a ∂stageLaw K w, ∀ q : ℚ, 0 < q → ((T q : ℝ≥0) : ℝ≥0∞) < a.life →
      chordal K (a.reword w (T q)) = N6_3.rker hK w (T q) a ∧
        StageMarkov.stSt w (T q) a ∈ StageMarkov.GoodStart := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < q
    · have ht : 0 < T q := Real.toNNReal_pos.2 (by exact_mod_cast hq)
      filter_upwards [N6_3.ae_rker hK hw ht, N6_3.ae_goodStart hK hw ht] with a h1 h2 _ hl
      exact ⟨h1 hl, h2 hl⟩
    · exact Eventually.of_forall fun a h => absurd h hq
  -- an experiment
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have hlaw : e.law.map X = stageLaw K w := hlaw₀
  have hch := N6_3.chordal_eq_raw hK hw hR
  have hvis' := hRV w hw j0 e X hR
  obtain ⟨hXm, ⟨F, B, hP, hEv⟩, hae⟩ := hR
  have hmeas : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [hch] at hc hvy hvx
  rw [← hlaw] at hM hRk
  have : IsProbabilityMeasure e.law := hP
  obtain ⟨ω, hω1, hω2, hω3, hω4, hω5, hω6, hω8, hω9⟩ :=
    ((ae_of_ae_map hmeas.aemeasurable hc).and ((ae_of_ae_map hmeas.aemeasurable hvy).and
      ((ae_of_ae_map hmeas.aemeasurable hvx).and ((ae_of_ae_map hXa hM).and
      ((ae_of_ae_map hXa hRk).and (hvis'.and (hEv.2.2.2.2.and hae))))))).exists
  -- the stage
  set a := X ω with hadef
  obtain ⟨hfr, hg⟩ := hω9
  have hl : a.life = ⊤ := life_of_finish hg hω1
  have hp := hω8
  have hW : Continuous a.W := hfr.1
  have hVc : ∀ i : Fin w.right.length, Continuous (fun t => a.V .right (i : ℕ) t) :=
    fun i => hfr.2.1 .right i
  have hw0 : a.W 0 = 0 := hp.1
  have hlt : ∀ v : ℝ≥0, (v : ℝ≥0∞) < a.life := fun v => by rw [hl]; exact ENNReal.coe_lt_top
  have hω7 : ∀ t : ℝ≥0, a.toDrive.exposed x t → ∀ j, x < w.xR j →
      a.toDrive.right w j0 t < a.toDrive.right w j t := fun t hexp j hj =>
    sep_right hω8 hW hVc hw (hlt t) hexp hj
  obtain ⟨-, -, hvR0, -, -, -, -, -, hwle, hmono, -, hintR, -, -, hvReq, -, -, -, -⟩ := hp
  have hint : ∀ (i : Fin w.right.length) (v : ℝ≥0), IntervalIntegrable
      (fun s => 2 / N2_6.gapF (fun t => a.V .right (i : ℕ) t) a.W s) MeasureTheory.volume 0 v := by
    intro i v
    refine (intervalIntegrable_congr fun s _ => ?_).1 ((hintR v (hlt v) i).const_mul (-2))
    show -2 * (a.W s.toNNReal - a.V .right (i : ℕ) s.toNNReal)⁻¹ =
      2 / (a.V .right (i : ℕ) s.toNNReal - a.W s.toNNReal)
    rw [show a.V .right (i : ℕ) s.toNNReal - a.W s.toNNReal =
      -(a.W s.toNNReal - a.V .right (i : ℕ) s.toNNReal) by ring, div_neg, div_eq_mul_inv]
    ring
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  -- the first visits of `y` and `x`
  have hx0 : 0 < x := hy0.trans hyx
  obtain ⟨ty, hty⟩ := time_of_visit hg hl hω2
  obtain ⟨tx, htx⟩ := time_of_visit hg hl hω3
  obtain ⟨τy, -, hτy, hminy, hswy⟩ := first_visit_swallows hW hw0 hg hl hy0 hty
  obtain ⟨τ, -, hτ, -, hswx⟩ := first_visit_swallows hW hw0 hg hl hx0 htx
  have hlt' : τy < τ := by
    rcases lt_trichotomy τy τ with h | h | h
    · exact h
    · rw [h, hτ] at hτy
      exact absurd (by exact_mod_cast hτy : x = y) hyx.ne'
    · exact (InteractingSLE.Theorem14.GW4Leaf.trace_ne_of_real_swallowed hW hw0 hγ hτ
        (Or.inr ⟨hy0, hyx⟩) (fun s' hs' => hminy s' (lt_of_le_of_lt hs' h)) τy hτy).elim
  -- the contact of `y`
  have hcy := contact_of_swallows a.toDrive hW hw0 (hVc jy) hy0 (hvR0 jy)
    (fun v _ => hwle v (hlt v) jy) (fun v _ => hvReq v (hlt v) jy) (fun v _ => hint jy v) hswy
  -- a rational cut
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (τy : ℝ) < τ from hlt')
  have hq0 : 0 < q := by exact_mod_cast (NNReal.coe_nonneg τy).trans_lt hq1
  set t := T q with htdef
  have htq : (t : ℝ) = q := Real.coe_toNNReal _ (by exact_mod_cast hq0.le)
  have hτyt : τy ≤ t := by
    rw [← NNReal.coe_le_coe, htq]
    exact hq1.le
  have htτ : t < τ := by
    rw [← NNReal.coe_lt_coe, htq]
    exact hq2
  have hexp : a.toDrive.exposed x t := hswx.2.2.2 t htτ
  have hfin : (StageMarkov.rpath w t a).finish = pole := rpath_finish w t hl
  have hvis := hω6 hl t (Real.toNNReal_pos.2 (by exact_mod_cast hq0)) hexp ⟨τ, htτ.le, hτ⟩
  obtain ⟨hrk, hgs⟩ := hω5 q hq0 (hlt t)
  -- facts at time `t`
  have hR0 : ∀ j : Fin w.right.length, a.W t ≤ a.toDrive.right w j t := fun j => hwle t (hlt t) j
  have hmon : ∀ i j : Fin w.right.length, i ≤ j → a.toDrive.right w i t ≤ a.toDrive.right w j t :=
    fun i j hij => hmono t (hlt t) hij
  have hpl : InteractingSLE.IsIntegratedSLEPath K w.xL w.xR w.ρL w.ρR a.W
      (fun i t => a.V .left (i : ℕ) t) (fun i t => a.V .right (i : ℕ) t) (fun t => B t ω) ⊤ := by
    rw [← hl]
    exact hω8
  have hco : ∀ j : Fin w.right.length, w.xR j ≤ y →
      a.toDrive.right w j t = a.toDrive.right w jy t := by
    intro j hj
    have hjy : j ≤ jy := by
      by_contra h
      push Not at h
      have h1 : y ≤ w.xR j := hw.2.2.1 h.le
      rcases hgap j h1 (by linarith) with h2 | h2
      · exact absurd h2 (ne_of_gt h)
      · rw [h2] at hj
        linarith
    exact coalesce_right hpl hjy hcy.1 hτyt
  set x' := a.toDrive.right w j0 t - a.W t with hx'def
  have hx'0 : 0 < x' := by
    have hne : a.toDrive.right w j0 t ≠ a.W t := fun he =>
      not_exposed_of_contact_local a.toDrive hW hw0 (hVc j0) hx0 (hvR0 j0)
        (fun v _ => hvReq v (hlt v) j0) (hint j0 t) he hexp
    have := hR0 j0
    rw [hx'def]
    exact sub_pos.2 (lt_of_le_of_ne this (Ne.symm hne))
  -- below `x'` the forces are those through `y`
  have hbelow : ∀ j : Fin w.right.length, a.toDrive.right w j t < a.toDrive.right w j0 t →
      w.xR j ≤ y := by
    intro j hj
    by_contra h
    push Not at h
    rcases le_or_gt (w.xR j) x with h1 | h1
    · rcases hgap j h.le h1 with h2 | h2
      · rw [h2] at h
        exact lt_irrefl _ h
      · rw [h2] at hj
        exact lt_irrefl _ hj
    · have h2 : j0 ≤ j := by
        by_contra h3
        push Not at h3
        exact absurd (hw.2.2.1 h3.le) (not_le.2 h1)
      exact absurd (hmon j0 j h2) (not_le.2 hj)
  -- the restarted word
  set j0' : Fin (a.reword w t).right.length := Fin.cast N15_1M.length_right_rw.symm j0
  have hxj : (a.reword w t).xR j0' = x' := by
    rw [N15_1M.xR_rw]
    rfl
  have hord : (a.reword w t).ordered := StageMarkov.ordered_wd hgs
  have hprev : (a.reword w t).nearerLegal .right ((a.reword w t).xR j0') := by
    intro r hr0 hr
    rw [hxj, abs_of_pos hx'0] at hr
    rw [cum_reword_right a w t hR0 r]
    by_cases hry : a.toDrive.right w jy t - a.W t ≤ r
    · have e : (∑ j : Fin w.right.length,
          if a.toDrive.right w j t - a.W t ≤ r then w.ρR j else 0) = w.cum .right y := by
        rw [cum_right_eq w hw]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : a.toDrive.right w j t - a.W t ≤ r ↔ w.xR j ≤ y := by
          constructor
          · intro h
            exact hbelow j (by linarith)
          · intro h
            rw [hco j h]
            exact hry
        by_cases h : w.xR j ≤ y
        · rw [if_pos (hiff.2 h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
      rw [e]
      exact hy2
    · have e : (∑ j : Fin w.right.length,
          if a.toDrive.right w j t - a.W t ≤ r then w.ρR j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        intro h
        have h1 := hbelow j (by linarith)
        rw [hco j h1] at h
        exact hry h
      rw [e]
      norm_num
  have hcum : crit K < (a.reword w t).cum .right ((a.reword w t).xR j0') := by
    rw [hxj, cum_reword_right a w t hR0 x']
    have e : (∑ j : Fin w.right.length,
        if a.toDrive.right w j t - a.W t ≤ x' then w.ρR j else 0) = w.cum .right x := by
      rw [cum_right_eq w hw]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : a.toDrive.right w j t - a.W t ≤ x' ↔ w.xR j ≤ x := by
        rw [hx'def, sub_le_sub_iff_right]
        constructor
        · intro h
          by_contra h'
          push Not at h'
          exact absurd h (not_le.2 (hω7 t hexp j h'))
        · intro h
          have hj : j ≤ j0 := by
            by_contra h3
            push Not at h3
            have h4 : x ≤ w.xR j := hw.2.2.1 h3.le
            rcases hgap j (by linarith) h with h5 | h5
            · rw [h5] at h4
              linarith
            · exact absurd h5 (ne_of_gt h3)
          exact hmon j j0 hj
      by_cases h : w.xR j ≤ x
      · rw [if_pos (hiff.2 h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
    rw [e]
    exact hn
  have hnov := novisit_right hK hord j0' (by rw [hxj]; exact hx'0) hprev hcum
  -- the restart kernel gives zero to the section
  have hzero : N6_3.rker hK w t a (Prod.mk (StageMarkov.stSt w t a) ⁻¹' E) = 0 := by
    rw [← hrk]
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hnov] with c hc hmem
    exact hc hmem.1 (by rw [hxj]; exact hmem.2)
  exact hω4 q hq0 (hlt t) hzero ⟨hfin, hvis⟩

/-- **The upper bound of node 15.3 on the right**, from `RestartVisit`. -/
theorem upper_right' {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {I : Set ℝ} (hIo : IsOpen I)
    (hs : I ⊆ Side.right.ray) (hIm : Disjoint I w.marks)
    (hf : ∀ᵐ c ∂chordal K w, I ⊆ c.realTrace) (hRV : RestartVisit K) {x : ℝ} (hx : x ∈ I) :
    w.cum .right |x| ≤ crit K := by
  have hx0 : 0 < x := by
    have h := hs hx
    simp only [Side.ray, Side.sign, mem_setOf_eq, one_mul] at h
    exact h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hIo x hx
  set y := x - min ε x / 2 with hydef
  have hm : 0 < min ε x := lt_min hε hx0
  have hy0 : 0 < y := by
    have := min_le_right ε x
    rw [hydef]
    linarith
  have hyx : y < x := by
    rw [hydef]
    linarith
  have hseg : ∀ z, y ≤ z → z ≤ x → z ∈ I := fun z h1 h2 => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
    have := min_le_left ε x
    rw [hydef] at h1
    linarith)
  have hyI : y ∈ I := hseg y le_rfl hyx.le
  have hfree : ∀ i, ¬ (y ≤ w.xR i ∧ w.xR i ≤ x) := fun i h =>
    hIm.ne_of_mem (hseg _ h.1 h.2)
      (show w.xR i ∈ w.marks from Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)) rfl
  have hy2 := lower hK hw hc .right hIo hs hIm hf hyI
  rw [abs_of_pos hy0] at hy2
  rw [abs_of_pos hx0]
  obtain ⟨w₂, jy, j0, hw₂, hch, hcum, hjy, hj0, hgap⟩ := exists_two K hK hw hy0 hyx hfree
  have h := upper_core' hK hw₂ jy j0 (by rw [hjy]; exact hy0) (by rw [hjy, hj0]; exact hyx)
    (by rw [hjy, hj0]; exact hgap) (by rw [hjy, hcum]; exact hy2)
    (by rw [hch]; exact hc) (by rw [hch, hjy]; filter_upwards [hf] with c h; exact h hyI)
    (by rw [hch, hj0]; filter_upwards [hf] with c h; exact h hx) hRV
  rwa [hj0, hcum] at h

end IGBlueprint.Lib.N15_3
