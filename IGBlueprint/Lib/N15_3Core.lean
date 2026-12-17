import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N15_1Markov

/-!
# Node 15.3: the upper bound from the restart at a rational cut

IG.tex 7210-7218. Take passive right marks `y < x` of a filled interval, both visited. The first
visit of `y` comes before the first visit of `x` (a point beyond `y` is not visited before `y`).
At a rational time `t` between them the forces through `y` have coalesced (`coalesce_right`)
and `x` is exposed. In the restarted word the mark of `x` then has nearer cumulatives `0` and
`cum y`, and cumulative `cum x`. So if `cum x > crit K`, the restarted chord does not visit it
(`novisit_right`), and by the restart at the fixed time `t` (`restart_null`) the original chord
does not visit `x` after `t`.

`upper_core` takes two facts about the restart chart as hypotheses:
* `hcorr`: a mark exposed at `t` and visited later is visited by the restarted path at its
  position relative to the tip;
* `hsep`: exposed marks keep strictly ordered force points.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N15_3

open IGBlueprint IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N2_7Contact

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem life_of_finish {a : Stage} (hg : a.generated)
    (h : (Curve.ofRaw (PathMeasurable.raw a)).finish = pole) : a.life = ⊤ := by
  have hgood := PathMeasurable.good_of_generated hg
  rw [N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood] at h
  by_contra hne
  simp [Stage.fromTime, Stage.endPoint, hne, pt, pole] at h

theorem time_of_visit {a : Stage} (hg : a.generated) (hl : a.life = ⊤) {z : ℝ}
    (h : z ∈ (Curve.ofRaw (PathMeasurable.raw a)).realTrace) : ∃ t : ℝ≥0, a.η t = (z : ℂ) := by
  have hgood := PathMeasurable.good_of_generated hg
  simp only [Curve.realTrace, mem_preimage, N15_3G1Cut.trace_ofRaw, mem_range] at h
  obtain ⟨u, hu⟩ := h
  rw [PathMeasurable.raw_apply, if_pos hgood] at hu
  unfold Stage.fromTime at hu
  split_ifs at hu with h1
  · exact ⟨_, OnePoint.coe_injective hu⟩
  · simp [Stage.endPoint, hl, pole, realPt, pt] at hu

/-- The right cumulatives of the restarted word, read off the force points. -/
theorem cum_reword_right (a : Stage) (w : Word) (t : ℝ≥0)
    (hR0 : ∀ j, a.W t ≤ a.toDrive.right w j t) (r : ℝ) :
    (a.reword w t).cum .right r = ∑ j : Fin w.right.length,
      if a.toDrive.right w j t - a.W t ≤ r then w.ρR j else 0 := by
  show (∑ j : Fin (a.reword w t).right.length,
      if |(a.reword w t).xR j| ≤ r then (a.reword w t).ρR j else 0) = _
  simp_rw [N15_1M.xR_rw, N15_1M.ρR_rw]
  rw [Fin.sum_congr' (fun j => if |a.toDrive.right w j t - a.W t| ≤ r then w.ρR j else 0)
    N15_1M.length_right_rw]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_of_nonneg (by linarith [hR0 j])]

theorem cum_right_eq (w : Word) (hw : w.ordered) (r : ℝ) :
    w.cum .right r = ∑ j : Fin w.right.length, if w.xR j ≤ r then w.ρR j else 0 := by
  show (∑ j : Fin w.right.length, if |w.xR j| ≤ r then w.ρR j else 0) = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_of_nonneg (hw.2.2.2 j)]

/-- **The upper bound of node 15.3 on the right, from the restart chart.** -/
theorem upper_core {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (jy j0 : Fin w.right.length) (hy0 : 0 < w.xR jy) (hyx : w.xR jy < w.xR j0)
    (hgap : ∀ i, w.xR jy ≤ w.xR i → w.xR i ≤ w.xR j0 → i = jy ∨ i = j0)
    (hy2 : -2 < w.cum .right (w.xR jy))
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole)
    (hvy : ∀ᵐ c ∂chordal K w, w.xR jy ∈ c.realTrace)
    (hvx : ∀ᵐ c ∂chordal K w, w.xR j0 ∈ c.realTrace)
    (hcorr : ∀ᵐ a ∂stageLaw K w, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life →
      a.toDrive.exposed (w.xR j0) t → (∃ u, t ≤ u ∧ a.η u = (w.xR j0 : ℂ)) →
      (StageMarkov.rpath w t a).finish = pole ∧
        (a.toDrive.right w j0 t - a.W t) ∈ (StageMarkov.rpath w t a).realTrace)
    (hsep : ∀ᵐ a ∂stageLaw K w, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
      a.toDrive.exposed (w.xR j0) t → ∀ j, w.xR j0 < w.xR j →
        a.toDrive.right w j0 t < a.toDrive.right w j t) :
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
  obtain ⟨hXm, ⟨F, B, hP, hEv⟩, hae⟩ := hR
  have hmeas : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [hch] at hc hvy hvx
  rw [← hlaw] at hM hRk hcorr hsep
  have : IsProbabilityMeasure e.law := hP
  obtain ⟨ω, hω1, hω2, hω3, hω4, hω5, hω6, hω7, hω8, hω9⟩ :=
    ((ae_of_ae_map hmeas.aemeasurable hc).and ((ae_of_ae_map hmeas.aemeasurable hvy).and
      ((ae_of_ae_map hmeas.aemeasurable hvx).and ((ae_of_ae_map hXa hM).and
      ((ae_of_ae_map hXa hRk).and ((ae_of_ae_map hXa hcorr).and
      ((ae_of_ae_map hXa hsep).and (hEv.2.2.2.2.and hae)))))))).exists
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
  obtain ⟨hfin, hvis⟩ := hω6 t (Real.toNNReal_pos.2 (by exact_mod_cast hq0)) (hlt t) hexp
    ⟨τ, htτ.le, hτ⟩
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
          exact absurd h (not_le.2 (hω7 t (hlt t) hexp j h'))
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

/-! ### Two passive marks, and the upper bound -/

theorem xR_skip {w : Word} {n : ℕ} (hn : n ≤ w.right.length) (z : ℝ) (i : Fin w.right.length) :
    (insR w n z).xR (skip n (len_insR hn z) i) = w.xR i := by
  show ((insR w n z).right.get _).1 = (w.right.get i).1
  rw [get_skip hn]

theorem xR_ins_self {w : Word} {n : ℕ} (hn : n ≤ w.right.length) (z : ℝ) :
    (insR w n z).xR ⟨n, by rw [← len_insR hn]; omega⟩ = z := by
  show ((insR w n z).right.get _).1 = z
  rw [get_insR_self hn]

/-- An index of the word with an inserted mark is the new one or the image of an old one. -/
theorem idx_insR {w : Word} {n : ℕ} (hn : n ≤ w.right.length) (z : ℝ)
    (i : Fin (insR w n z).right.length) :
    i = ⟨n, by rw [← len_insR hn]; omega⟩ ∨ ∃ i', skip n (len_insR hn z) i' = i := by
  by_cases h : i ∈ Set.range (skip n (len_insR hn z))
  · exact Or.inr h
  · exact Or.inl (Fin.ext (range_skip hn z i h))

/-- **Two passive right marks** `y < x` in a mark-free stretch. -/
theorem exists_two (k : ℝ) (hk : 0 < k) {w : Word} (hw : w.ordered) {y x : ℝ} (hy0 : 0 < y)
    (hyx : y < x) (hfree : ∀ i, ¬ (y ≤ w.xR i ∧ w.xR i ≤ x)) :
    ∃ (w₂ : Word) (jy j0 : Fin w₂.right.length), w₂.ordered ∧ chordal k w₂ = chordal k w ∧
      (∀ r, w₂.cum .right r = w.cum .right r) ∧ w₂.xR jy = y ∧ w₂.xR j0 = x ∧
      ∀ i, y ≤ w₂.xR i → w₂.xR i ≤ x → i = jy ∨ i = j0 := by
  have hx0 : 0 < x := hy0.trans hyx
  obtain ⟨n, hn, hlo, hhi⟩ := exists_split hw.2.2.1 x
  have hw₁ := ordered_insR hw hn hx0.le hlo (fun i h => (hhi i h).le)
  have hch₁ := chordal_insR hk hw hn hx0.le hlo (fun i h => (hhi i h).le)
  obtain ⟨n', hn', hlo', hhi'⟩ := exists_split hw₁.2.2.1 y
  have hw₂ := ordered_insR hw₁ hn' hy0.le hlo' (fun i h => (hhi' i h).le)
  have hch₂ := chordal_insR hk hw₁ hn' hy0.le hlo' (fun i h => (hhi' i h).le)
  refine ⟨_, ⟨n', by rw [← len_insR hn']; omega⟩,
    skip n' (len_insR hn' y) ⟨n, by rw [← len_insR hn]; omega⟩, hw₂, hch₂.trans hch₁,
    fun r => (cum_insR _ hn' y .right r).trans (cum_insR w hn x .right r), xR_ins_self hn' y,
    by rw [xR_skip hn', xR_ins_self hn], fun i h1 h2 => ?_⟩
  rcases idx_insR hn' y i with h | ⟨i₁, rfl⟩
  · exact Or.inl h
  · right
    rw [xR_skip hn'] at h1 h2
    rcases idx_insR hn x i₁ with h | ⟨i₂, rfl⟩
    · rw [h]
    · rw [xR_skip hn] at h1 h2
      exact absurd ⟨h1, h2⟩ (hfree i₂)

/-- The restart-chart facts used by the upper bound, for every ordered word and right mark. -/
def RestartChart (K : ℝ) : Prop :=
  ∀ (w : Word), w.ordered → ∀ j0 : Fin w.right.length,
    (∀ᵐ a ∂stageLaw K w, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life →
      a.toDrive.exposed (w.xR j0) t → (∃ u, t ≤ u ∧ a.η u = (w.xR j0 : ℂ)) →
      (StageMarkov.rpath w t a).finish = pole ∧
        (a.toDrive.right w j0 t - a.W t) ∈ (StageMarkov.rpath w t a).realTrace) ∧
    (∀ᵐ a ∂stageLaw K w, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
      a.toDrive.exposed (w.xR j0) t → ∀ j, w.xR j0 < w.xR j →
        a.toDrive.right w j0 t < a.toDrive.right w j t)

/-- **The upper bound of node 15.3 on the right**, from the restart chart. -/
theorem upper_right {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {I : Set ℝ} (hIo : IsOpen I)
    (hs : I ⊆ Side.right.ray) (hIm : Disjoint I w.marks)
    (hf : ∀ᵐ c ∂chordal K w, I ⊆ c.realTrace) (hRC : RestartChart K) {x : ℝ} (hx : x ∈ I) :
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
  obtain ⟨hcorr, hsep⟩ := hRC w₂ hw₂ j0
  have h := upper_core hK hw₂ jy j0 (by rw [hjy]; exact hy0) (by rw [hjy, hj0]; exact hyx)
    (by rw [hjy, hj0]; exact hgap) (by rw [hjy, hcum]; exact hy2)
    (by rw [hch]; exact hc) (by rw [hch, hjy]; filter_upwards [hf] with c h; exact h hyI)
    (by rw [hch, hj0]; filter_upwards [hf] with c h; exact h hx) hcorr hsep
  rwa [hj0, hcum] at h

end IGBlueprint.Lib.N15_3
