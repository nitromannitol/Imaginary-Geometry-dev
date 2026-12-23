import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N34_4SideLocal
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N10_7FinCap
import IGBlueprint.Lib.N37_3Opening

/-!
# Node 77.5: at fixed levels the tips of the first path are not on the second one

`single_visit_notMem`: under the conditional law `pairComponents p A` of the second path, a finite
point `z ≠ 0` which the first path `A` visits exactly once is almost surely not on the second path.

Proof. Lift `z` to the log plane. A lift `w` which lies on the lift `b` of the second path lies on a
translate `a_n` of the lift of `A`, and on no other one (single visit). The order of the lifts
gives `n ∈ {0,1}`. Then `w` is in the closure of one component of the gap between `a_0` and `a_1`,
and in the chart of its lens `w` becomes a real point `x ≠ 0`, which the chordal law misses.

`tip_notMem` passes this to the pair law, and `tips_free` applies it to the tips of the two
single-visit prefixes. The geometry of the stubs, and measurable versions `Z₁`, `Z₂` of the two
tips, enter as hypotheses, so that the file needs only `S77OrderedData`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5Tips

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

/-! ### The word -/

theorem cum_adj (l r : ℝ) (s : Side) {z : ℝ} (hz : 0 ≤ z) :
    (Word.adjacent l r).cum s z = s.select l r := by
  cases s
  · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ z then l else 0) = l
    simp [hz]
  · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ z then r else 0) = r
    simp [hz]

/-- The chordal law of the pair word misses every real point except `0`. -/
theorem word_null (p : PairParameters) (hp : p.good) {x : ℝ} (hx : x ≠ 0) :
    ∀ᵐ c ∂chordal p.q p.word, realPt x ∉ c.trace := by
  have hlam : 0 < lam p.q := by
    have h0 : 0 < p.q := hp.1.1
    unfold lam InteractingSLE.sleLambda
    positivity
  have hl : -2 < p.left := by
    have : 0 < (p.r - p.d) / lam p.q := div_pos (by linarith [hp.2.2]) hlam
    unfold PairParameters.left; linarith
  have hr : -2 < p.right := by
    have : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
    unfold PairParameters.right; linarith
  have hm : -2 < min p.left p.right := lt_min hl hr
  have key : ∀ (s : Side) (y : ℝ), 0 < y → ∀ᵐ c ∂chordal p.q p.word,
      realPt (s.sign * y) ∉ c.trace := by
    intro s y hy
    refine N10_7Fin.no_real (k := p.q) ⟨hp.1.1, hp.1.2.le⟩ hm
      (B := |p.left| + |p.right|) (by positivity) (w := p.word) (s := s)
      (N37_3.adjacent_ready hl hr) (fun σ z hz => ?_) hy (fun z hz => ?_)
    · rw [PairParameters.word, cum_adj _ _ _ hz]
      cases σ
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [PairParameters.word, cum_adj _ _ _ hz.1]
      cases s
      · exact min_le_left _ _
      · exact min_le_right _ _
  rcases lt_or_gt_of_ne hx with h | h
  · have := key .left (-x) (by linarith)
    simpa [Side.sign] using this
  · have := key .right x h
    simpa [Side.sign] using this

/-! ### Lifts -/

theorem properLine_of_line {a : Passage} (ha : a.line) : N34_3.ProperLine a :=
  ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩

theorem line29 {a : Passage} (ha : N34_3.ProperLine a) : N29_1.ProperLine a.pos :=
  ⟨ha.cont, ha.inj, ha.bot, ha.top⟩

theorem deck_re (i : ℤ) (w : ℂ) : (deck i w).re = w.re := by simp [deck]

theorem deck_injective (i : ℤ) : Function.Injective (deck i) := fun u v h => by
  unfold deck at h; exact add_right_cancel h

theorem exp_deck (i : ℤ) (w : ℂ) : Complex.exp (deck i w) = Complex.exp w := by
  unfold deck
  have : (fullTurn : ℂ) * i * Complex.I = i * (2 * π * Complex.I) := by
    unfold fullTurn; push_cast; ring
  rw [Complex.exp_add, this, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem translate_zero (a : Passage) : a.translate 0 = a := by
  have h : deck 0 ∘ a.pos = a.pos := funext fun t => by simp [deck]
  unfold Passage.translate
  rw [h]

theorem translate_line {a : Passage} (ha : N34_3.ProperLine a) (i : ℤ) :
    N34_3.ProperLine (a.translate i) :=
  ⟨(continuous_id.add continuous_const).comp ha.cont, (deck_injective i).comp ha.inj,
    ha.bot.congr fun _t => (deck_re i _).symm, ha.top.congr fun _t => (deck_re i _).symm⟩

theorem countable_log {z : ℂ} (hz : z ≠ 0) : {w : ℂ | Complex.exp w = z}.Countable := by
  refine (countable_range fun n : ℤ => Complex.log z + n * (2 * π * Complex.I)).mono
    fun w hw => ?_
  have h : Complex.exp w = Complex.exp (Complex.log z) := by
    rw [Complex.exp_log hz]; exact hw
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, hn.symm⟩

/-- A lifted path, as a raw curve. -/
theorem lift_raw {a : Passage} (ha : N34_3.ProperLine a) {A : Curve}
    (hA : a.packedLine.map expPacked = A) :
    ∃ g : RawCurve, A = Curve.ofRaw g ∧ ∀ u : unitInterval, g u = expPacked (N34_3.lineFun a u) := by
  have hK : IsCompact (range (N34_3.lineRaw a ha)) :=
    isCompact_range (N34_3.lineRaw a ha).continuous
  have hsub : range (N34_3.lineRaw a ha) ⊆ ({pt (-1)} ∪ {pt 1}) ∪ packed '' range a.pos := by
    have h := N34_3.packedLine_trace_sub ha
    rw [N34_3.packedLine_eq ha, N4_7Dim.trace_ofRaw] at h
    exact h
  have hg : ContinuousOn expPacked (range (N34_3.lineRaw a ha)) :=
    (N34_3.continuousOn_expPacked_gap (range a.pos)).mono hsub
  refine ⟨N17_2Chart.comp expPacked (N34_3.lineRaw a ha) hg (fun u => mem_range_self u), ?_,
    fun u => rfl⟩
  rw [← hA, N34_3.packedLine_eq ha, N17_2Chart.map_ofRaw hK (fun u => mem_range_self u) hg]

theorem raw_value {a : Passage} {u : unitInterval} {z : ℂ} (hz : z ≠ 0)
    (h : expPacked (N34_3.lineFun a u) = pt z) :
    (u : ℝ) ∈ Ioo (0:ℝ) 1 ∧ Complex.exp (a.pos (N34_3.logit u)) = z := by
  rcases eq_or_lt_of_le u.2.1 with h0 | h0
  · rw [← h0, N34_3.lineFun_zero, N34_3.expPacked_neg_one] at h
    exact absurd (OnePoint.coe_injective h) (Ne.symm hz)
  rcases eq_or_lt_of_le u.2.2 with h1 | h1
  · rw [h1, N34_3.lineFun_one, N34_3.expPacked_one] at h
    exact absurd h (OnePoint.infty_ne_coe _)
  refine ⟨⟨h0, h1⟩, ?_⟩
  rw [N34_3.lineFun_mid a ⟨h0, h1⟩, N34_3.expPacked_packed_gap] at h
  exact OnePoint.coe_injective h

theorem mem_trace_lift {a : Passage} (ha : N34_3.ProperLine a) {A : Curve}
    (hA : a.packedLine.map expPacked = A) {z : ℂ} (hz : z ≠ 0) (h : pt z ∈ A.trace) :
    ∃ s, Complex.exp (a.pos s) = z := by
  obtain ⟨g, hg, hgv⟩ := lift_raw ha hA
  rw [hg, N4_7Dim.trace_ofRaw] at h
  obtain ⟨u, hu⟩ := h
  exact ⟨_, (raw_value hz ((hgv u).symm.trans hu)).2⟩

/-! ### One visit, independently of the representative -/

/-- Every representative of `c` is constant `x` between two of its visits to `x`. -/
def Once (c : Curve) (x : Sph) : Prop :=
  ∀ g : RawCurve, c = Curve.ofRaw g → ∀ u₁ u₂ : unitInterval, g u₁ = x → g u₂ = x →
    ∀ w ∈ uIcc u₁ u₂, g w = x

theorem once_of_times {c : Curve} {x : Sph} {τ : ℝ} (hτ : c.times x = {τ}) : Once c x := by
  let _ := sphMetric
  intro g hg U₁ U₂ g₁ g₂
  have hcost : matchCost g c.rep = 0 := by
    rw [← CurveBorel.fd_ofRaw, N17_2Chart.ofRaw_rep, ← hg]
    exact dist_self c
  have hm : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, mc g c.rep e < 1 / ((n:ℝ) + 1) :=
    fun n => CurveBorel.exists_mc_lt (by rw [hcost]; positivity)
  choose e he using hm
  have hconv : ∀ u, Tendsto (fun n => c.rep (e n u)) atTop (𝓝 (g u)) := by
    intro u
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (dist_le_sdist _ _).trans ((le_mc g c.rep (e n) u).trans (he n).le)
  obtain ⟨v, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq (fun n => (e n U₁, e n U₂))
  have hv1 : Tendsto (fun n => e (φ n) U₁) atTop (𝓝 v.1) := (continuous_fst.tendsto v).comp hv
  have hv2 : Tendsto (fun n => e (φ n) U₂) atTop (𝓝 v.2) := (continuous_snd.tendsto v).comp hv
  have hτv : ∀ (U w : unitInterval), g U = x → Tendsto (fun n => e (φ n) U) atTop (𝓝 w) →
      (w : ℝ) = τ := by
    intro U w hgU hw
    have h1 : Tendsto (fun n => c.rep (e (φ n) U)) atTop (𝓝 (c.rep w)) :=
      (c.rep.continuous.tendsto w).comp hw
    have h2 := (hconv U).comp hφ.tendsto_atTop
    have h3 : c.rep w = x := (tendsto_nhds_unique h1 h2).trans hgU
    have h4 : (w : ℝ) ∈ c.times (x) := ⟨w.2, (N17_2Chart.run_coe c w).trans h3⟩
    rw [hτ] at h4
    exact h4
  have h12 : v.2 = v.1 := Subtype.ext ((hτv U₂ v.2 g₂ hv2).trans (hτv U₁ v.1 g₁ hv1).symm)
  rw [h12] at hv2
  intro w hw
  have hlo : Tendsto (fun n => min (e (φ n) U₁) (e (φ n) U₂)) atTop (𝓝 v.1) := by
    simpa using hv1.min hv2
  have hhi : Tendsto (fun n => max (e (φ n) U₁) (e (φ n) U₂)) atTop (𝓝 v.1) := by
    simpa using hv1.max hv2
  have hw' : Tendsto (fun n => e (φ n) w) atTop (𝓝 v.1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
    · rw [← (e (φ n)).monotone.map_min]
      exact (e (φ n)).monotone hw.1
    · rw [← (e (φ n)).monotone.map_max]
      exact (e (φ n)).monotone hw.2
  have h1 : Tendsto (fun n => c.rep (e (φ n) w)) atTop (𝓝 (c.rep v.1)) :=
    (c.rep.continuous.tendsto v.1).comp hw'
  have h2 := (hconv w).comp hφ.tendsto_atTop
  have h3 : Tendsto (fun n => c.rep (e (φ n) U₁)) atTop (𝓝 (c.rep v.1)) :=
    (c.rep.continuous.tendsto v.1).comp hv1
  have h4 := (hconv U₁).comp hφ.tendsto_atTop
  exact (tendsto_nhds_unique h2 h1).trans ((tendsto_nhds_unique h3 h4).trans g₁)

/-- The reversed and inverted representative. -/
def invRaw (g : RawCurve) : RawCurve :=
  ⟨invert ∘ N17_2Rev.revRaw g, SphereTopology.continuous_invert.comp (N17_2Rev.revRaw g).continuous⟩

theorem invRaw_apply (g : RawCurve) (u : unitInterval) :
    invRaw g u = invert (g (unitInterval.symm u)) := rfl

theorem invertedReverse_ofRaw (g : RawCurve) :
    invertedReverse (Curve.ofRaw g) = Curve.ofRaw (invRaw g) := by
  unfold invertedReverse
  rw [N17_2Rev.rev_ofRaw, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _)
    SphereTopology.continuous_invert.continuousOn]
  exact congrArg Curve.ofRaw (ContinuousMap.ext fun u => rfl)

theorem once_invert {A : Curve} {x : Sph} (h : Once (invertedReverse A) x) : Once A (invert x) := by
  intro g hg u₁ u₂ g₁ g₂ w hw
  have h' := h (invRaw g) (by rw [hg, invertedReverse_ofRaw]) (unitInterval.symm u₁)
    (unitInterval.symm u₂)
    (by rw [invRaw_apply, unitInterval.symm_symm, g₁, SphereTopology.invert_invert])
    (by rw [invRaw_apply, unitInterval.symm_symm, g₂, SphereTopology.invert_invert])
    (unitInterval.symm w)
    ((show Antitone unitInterval.symm from
      fun _ _ h => unitInterval.symm_le_symm.2 h).mapsTo_uIcc hw)
  rw [invRaw_apply, unitInterval.symm_symm] at h'
  rw [← h', SphereTopology.invert_invert]

/-- A point visited once by `A` has one time on the lift. -/
theorem single_time {a : Passage} (ha : N34_3.ProperLine a) {A : Curve}
    (hA : a.packedLine.map expPacked = A) {z : ℂ} (hz : z ≠ 0) (hon : Once A (pt z)) {s₁ s₂ : ℝ}
    (h₁ : Complex.exp (a.pos s₁) = z) (h₂ : Complex.exp (a.pos s₂) = z) : s₁ = s₂ := by
  by_contra hne
  obtain ⟨g, hg, hgv⟩ := lift_raw ha hA
  have value_at : ∀ s : ℝ, Complex.exp (a.pos s) = z →
      ∃ u : unitInterval, (u : ℝ) ∈ Ioo (0:ℝ) 1 ∧ N34_3.logit u = s ∧ g u = pt z := by
    intro s hs
    obtain ⟨u, hu, e⟩ := N34_3.logit_surj s
    refine ⟨⟨u, Ioo_subset_Icc_self hu⟩, hu, e, ?_⟩
    rw [hgv]
    show expPacked (N34_3.lineFun a u) = pt z
    rw [N34_3.lineFun_mid a hu, N34_3.expPacked_packed_gap, e, hs]
  obtain ⟨U₁, hU₁, e₁, g₁⟩ := value_at s₁ h₁
  obtain ⟨U₂, hU₂, e₂, g₂⟩ := value_at s₂ h₂
  have hmid := hon g hg U₁ U₂ g₁ g₂
  have hU : (U₁ : ℝ) ≠ U₂ := fun h => hne (by rw [← e₁, ← e₂, h])
  have hin : ∀ t ∈ uIcc (U₁ : ℝ) U₂, t ∈ Ioo (0:ℝ) 1 ∧ Complex.exp (a.pos (N34_3.logit t)) = z := by
    intro t ht
    have ht0 : t ∈ Ioo (0:ℝ) 1 := (ordConnected_Ioo.uIcc_subset hU₁ hU₂) ht
    have hmem : (⟨t, Ioo_subset_Icc_self ht0⟩ : unitInterval) ∈ uIcc U₁ U₂ := by
      rcases le_total U₁ U₂ with h | h
      · rw [uIcc_of_le h]
        rw [uIcc_of_le (show (U₁ : ℝ) ≤ U₂ from h)] at ht
        exact ht
      · rw [uIcc_of_ge h]
        rw [uIcc_of_ge (show (U₂ : ℝ) ≤ U₁ from h)] at ht
        exact ht
    have := hmid _ hmem
    rw [hgv] at this
    exact ⟨ht0, (raw_value hz this).2⟩
  have hc : (uIcc (U₁ : ℝ) U₂).Countable := by
    refine MapsTo.countable_of_injOn (f := fun t => a.pos (N34_3.logit t))
      (t := {w | Complex.exp w = z}) (fun t ht => (hin t ht).2) ?_ (countable_log hz)
    intro s hs t ht h
    exact N34_3.logit_injOn (hin s hs).1 (hin t ht).1 (ha.inj h)
  have hlt : min (U₁ : ℝ) U₂ < max (U₁ : ℝ) U₂ := min_lt_max.2 hU
  have := hc.mono (show Ioo (min (U₁ : ℝ) U₂) (max (U₁ : ℝ) U₂) ⊆ uIcc (U₁ : ℝ) U₂ from
    Ioo_subset_Icc_self)
  exact absurd (Cardinal.Real.Ioo_countable_iff.1 this) (not_le.2 hlt)

/-! ### The order of the lifts -/

/-- The order data of two lifts. -/
def Ordered (a b : Passage) : Prop :=
  ∀ i : ℤ, (a.translate i).lower (b.translate i) ∧ (b.translate i).lower (a.translate (i+1))

theorem ordered_of {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) : Ordered a b :=
  fun i => ⟨(h.2.2 i).1, (h.2.2 i).2.1⟩

theorem sides {a : Passage} (ha : N34_3.ProperLine a) :
    IsOpen a.above ∧ IsOpen a.below ∧ Disjoint a.above a.below ∧
      a.above ∪ a.below = (range a.pos)ᶜ ∧
      range a.pos ⊆ closure a.above ∩ closure a.below := by
  obtain ⟨hu, hd, hdisj, hcov, -, -, -, -, hfr⟩ := (line29 ha).sides'
  exact ⟨hu, hd, hdisj, hcov, hfr⟩

theorem above_off {a : Passage} (ha : N34_3.ProperLine a) {w : ℂ} (h : w ∈ a.above) :
    w ∉ range a.pos := by
  have : w ∈ (range a.pos)ᶜ := (sides ha).2.2.2.1 ▸ Or.inl h
  exact this

theorem below_off {a : Passage} (ha : N34_3.ProperLine a) {w : ℂ} (h : w ∈ a.below) :
    w ∉ range a.pos := by
  have : w ∈ (range a.pos)ᶜ := (sides ha).2.2.2.1 ▸ Or.inr h
  exact this

theorem mem_below_of_closure {a : Passage} (ha : N34_3.ProperLine a) {w : ℂ}
    (h : w ∈ closure a.below) (hw : w ∉ range a.pos) : w ∈ a.below := by
  obtain ⟨hu, -, hdisj, hcov, -⟩ := sides ha
  have h1 : w ∈ (a.above)ᶜ := closure_minimal (s := a.below) (t := (a.above)ᶜ)
    (fun x hx hx' => disjoint_left.1 hdisj hx' hx) hu.isClosed_compl h
  have h2 : w ∈ a.above ∪ a.below := by rw [hcov]; exact hw
  exact h2.resolve_left h1

theorem mem_above_of_closure {a : Passage} (ha : N34_3.ProperLine a) {w : ℂ}
    (h : w ∈ closure a.above) (hw : w ∉ range a.pos) : w ∈ a.above := by
  obtain ⟨-, hd, hdisj, hcov, -⟩ := sides ha
  have h1 : w ∈ (a.below)ᶜ := closure_minimal (s := a.above) (t := (a.below)ᶜ)
    (fun x hx hx' => disjoint_left.1 hdisj hx hx') hd.isClosed_compl h
  have h2 : w ∈ a.above ∪ a.below := by rw [hcov]; exact hw
  exact h2.resolve_right h1

/-- A point of `b` on one translate of `a` only is on the translate `0` or `1`. -/
theorem level {a b : Passage} (ha : N34_3.ProperLine a) (h : Ordered a b) {w : ℂ} {n : ℤ}
    (hwn : w ∈ range (a.translate n).pos) (hoff : ∀ j ≠ n, w ∉ range (a.translate j).pos)
    (hwb : w ∈ range b.pos) : n = 0 ∨ n = 1 := by
  have mb : Monotone fun i : ℤ => (a.translate i).below :=
    monotone_int_of_le_succ fun i => (h i).1.1.trans (h i).2.1
  have ma : Antitone fun i : ℤ => (a.translate i).above :=
    antitone_int_of_succ_le fun i => (h i).2.2.1.trans (h i).1.2.1
  have hwb0 : w ∈ range (b.translate 0).pos := by rw [translate_zero]; exact hwb
  have c1 : w ∈ closure (a.translate (0+1)).below := (h 0).2.2.2.1 hwb0
  have c0 : w ∈ closure (a.translate 0).above := (h 0).1.2.2.2 hwb0
  by_contra hc
  rcases lt_or_ge n 0 with hn | hn
  · have h0 : w ∈ (a.translate 0).above :=
      mem_above_of_closure (translate_line ha 0) c0 (hoff 0 (by omega))
    exact above_off (translate_line ha n) (ma hn.le h0) hwn
  · have h1 : w ∈ (a.translate (0+1)).below :=
      mem_below_of_closure (translate_line ha _) c1 (hoff _ (by omega))
    exact below_off (translate_line ha n) (mb (show (0:ℤ)+1 ≤ n by omega) h1) hwn

theorem closure_comp {f : ℝ → ℂ} (hf : N29_1.ProperLine f) {S S' : Set ℂ}
    (hS : N29_1.SidePair f S S') (hSf : range f ⊆ closure S) {O : Set ℂ} (hO : IsOpen O) {w : ℂ}
    (hw : w ∈ range f) (hwO : w ∈ O) :
    ∃ q ∈ S ∩ O, w ∈ closure (connectedComponentIn (S ∩ O) q) := by
  obtain ⟨t, rfl⟩ := hw
  obtain ⟨M, hM, T, hT, hSM, hTS⟩ := N34_4.side_locally hf hS t (hO.mem_nhds hwO)
  have hwS : f t ∈ closure (S ∩ interior M) := by
    have h1 : f t ∈ interior M := mem_interior_iff_mem_nhds.2 hM
    have := isOpen_interior.inter_closure ⟨h1, hSf (mem_range_self t)⟩
    rwa [inter_comm] at this
  have hsub : S ∩ interior M ⊆ T := (inter_subset_inter_right _ interior_subset).trans hSM
  obtain ⟨q, hq⟩ := closure_nonempty_iff.1 ⟨_, hwS⟩
  refine ⟨q, hTS (hsub hq), ?_⟩
  exact closure_mono (hsub.trans (hT.subset_connectedComponentIn (hsub hq) hTS)) hwS

/-- The point is in the closure of one component of the gap. -/
theorem gap_closure {a b : Passage} (ha : N34_3.ProperLine a) (h : Ordered a b) {w : ℂ} {n : ℤ}
    (hn : n = 0 ∨ n = 1) (hwn : w ∈ range (a.translate n).pos)
    (hoff : ∀ j ≠ n, w ∉ range (a.translate j).pos) :
    ∃ q ∈ a.gapRegion (a.translate 1),
      w ∈ closure (connectedComponentIn (a.gapRegion (a.translate 1)) q) := by
  have ha1 := translate_line ha 1
  have h01 := h 0
  rw [translate_zero, show (0:ℤ)+1 = 1 from rfl] at h01
  rcases hn with rfl | rfl
  · rw [translate_zero] at hwn
    have hc : w ∈ closure (a.translate 1).below :=
      closure_mono h01.2.1 (h01.1.2.2.1 hwn)
    have hO : w ∈ (a.translate 1).below := mem_below_of_closure ha1 hc (hoff 1 (by omega))
    exact closure_comp (line29 ha) (S := a.above) (S' := a.below) (Or.inl ⟨rfl, rfl⟩)
      (fun y hy => ((sides ha).2.2.2.2 hy).1) (sides ha1).2.1 hwn hO
  · have hc : w ∈ closure a.above := closure_mono h01.1.2.1 (h01.2.2.2.2 hwn)
    have h0 : w ∉ range a.pos := by
      have := hoff 0 (by omega)
      rwa [translate_zero] at this
    have hO : w ∈ a.above := mem_above_of_closure ha hc h0
    have := closure_comp (line29 ha1) (S := (a.translate 1).below) (S' := (a.translate 1).above)
      (Or.inr ⟨rfl, rfl⟩) (fun y hy => ((sides ha1).2.2.2.2 hy).2) (sides ha).1 hwn hO
    rw [inter_comm] at this
    exact this

/-! ### The lens -/

theorem inverseOn_continuousOn {f : SphereMap} {U : Set Sph} (hU : IsCompact U)
    (hf : ContinuousOn f U) (hi : InjOn f U) : ContinuousOn (InverseOn f U) (f '' U) := by
  have hinv : ∀ x ∈ U, InverseOn f U (f x) = x := fun x hx => by
    have h := Classical.epsilon_spec (p := fun x' => x' ∈ U ∧ f x' = f x) ⟨x, hx, rfl⟩
    exact hi h.1 hx h.2
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (C ∩ U), ((hU.inter_left hC).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y; constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hinv x hx] at hy
    exact ⟨⟨x, ⟨hy, hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hxC, hxU⟩, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, hinv x hxU]; exact hxC, x, hxU, rfl⟩

theorem trace_map_on (c : Curve) {f : Sph → Sph} (hf : ContinuousOn f c.trace) :
    (c.map f).trace = f '' c.trace := by
  show (Curve.ofFun (f ∘ c.run)).trace = _
  rw [N30_2Trace.trace_ofFun (hf.comp (N1_2.continuousOn_run c) (mapsTo_image _ _)), image_comp]
  rfl

theorem closure_half_real {u : Sph} (hu : u ∈ closure half) (h1 : u ∉ half) (h2 : u ≠ pt 0)
    (h3 : u ≠ pole) : ∃ x : ℝ, x ≠ 0 ∧ u = realPt x := by
  induction u using OnePoint.rec with
  | infty => exact absurd rfl h3
  | coe z =>
    have hopen : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
    have hle : 0 ≤ z.im := by
      by_contra h
      obtain ⟨y, ⟨a, ha, rfl⟩, b, hb, hab⟩ :=
        mem_closure_iff.1 hu _ hopen ⟨z, not_le.1 h, rfl⟩
      have : b = a := OnePoint.coe_injective hab
      subst this
      have hb' : 0 < b.im := hb
      exact absurd ha (not_lt.2 hb'.le)
    have hge : ¬ 0 < z.im := fun h => h1 ⟨z, h, rfl⟩
    have h0 : z.im = 0 := le_antisymm (not_lt.1 hge) hle
    have hz : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [h0])
    refine ⟨z.re, fun h => h2 ?_, ?_⟩
    · show pt z = pt 0
      rw [← hz, h, Complex.ofReal_zero]
    · show pt z = pt (z.re : ℂ)
      rw [hz]

theorem mem_line_of_packed {c : Passage} (hc : N34_3.ProperLine c) {w : ℂ}
    (h : packed w ∈ c.packedLine.trace) : w ∈ range c.pos := by
  rcases N34_3.packedLine_trace_sub hc h with (h | h) | ⟨y, hy, e⟩
  · exact absurd h (N34_3.packed_ne_pt w (s := -1) (by norm_num) ∘ fun e => by simpa using e)
  · exact absurd h (N34_3.packed_ne_pt w (s := 1) (by norm_num) ∘ fun e => by simpa using e)
  · exact N34_3.packed_injective e ▸ hy

theorem packed_mem_line {c : Passage} (hc : N34_3.ProperLine c) (t : ℝ) :
    packed (c.pos t) ∈ c.packedLine.trace := by
  rw [N34_3.packedLine_eq hc, N4_7Dim.trace_ofRaw]
  obtain ⟨u, hu, e⟩ := N34_3.logit_surj t
  refine ⟨⟨u, Ioo_subset_Icc_self hu⟩, ?_⟩
  show N34_3.lineFun c u = packed (c.pos t)
  rw [N34_3.lineFun_mid c hu, e]

/-- In the chart of its lens the point is a real point, the same for every second path. -/
theorem lens_pull {a : Passage} (ha : N34_3.ProperLine a) {l : Lens}
    (hl : l.incident a (a.translate 1)) {w : ℂ} (hwcl : w ∈ closure (points l.dom)) {n : ℤ}
    (hn : n = 0 ∨ n = 1) (hwn : w ∈ range (a.translate n).pos)
    (hoff : ∀ j ≠ n, w ∉ range (a.translate j).pos) :
    ∃ x : ℝ, x ≠ 0 ∧ ∀ b : Passage, N34_3.ProperLine b → l.crosses b.packedLine →
      w ∈ range b.pos → realPt x ∈ (l.traversal b.packedLine).trace := by
  obtain ⟨⟨-, hmaps, hcont, hbij, -⟩, ⟨q, hq, hdom⟩, hwalls⟩ := hl
  have hroom : packed w ∈ closure l.room :=
    image_closure_subset_closure_image N34_3.continuous_packed (mem_image_of_mem _ hwcl)
  have hex : ∃ u, u ∈ closure half ∧ l.chart u = packed w := hbij.surjOn hroom
  set u := InverseOn l.chart (closure half) (packed w) with hu_def
  have hu : u ∈ closure half ∧ l.chart u = packed w := Classical.epsilon_spec hex
  have hwgap : ∀ y ∈ points l.dom, y ∈ a.gapRegion (a.translate 1) := by
    intro y hy
    rw [hdom] at hy
    exact connectedComponentIn_subset _ _ hy
  have hwside : w ∉ a.gapRegion (a.translate 1) := by
    intro h
    rcases hn with rfl | rfl
    · rw [translate_zero] at hwn
      exact above_off ha h.1 hwn
    · exact below_off (translate_line ha 1) h.2 hwn
  have h1 : u ∉ half := by
    intro h
    obtain ⟨y, hy, e⟩ := hmaps h
    rw [hu.2] at e
    exact hwside (N34_3.packed_injective e ▸ hwgap y hy)
  have hboth : packed w ∈ a.packedLine.trace → packed w ∈ (a.translate 1).packedLine.trace →
      False := by
    intro h0 h1
    have m0 := mem_line_of_packed ha h0
    have m1 := mem_line_of_packed (translate_line ha 1) h1
    rcases hn with rfl | rfl
    · exact hoff 1 (by omega) m1
    · exact hoff 0 (by omega) (by rw [translate_zero]; exact m0)
  have h2 : u ≠ pt 0 := by
    intro h
    have e : packed w = l.entry := by rw [← hu.2, h]; rfl
    exact hboth (e ▸ hwalls.1.1) (e ▸ hwalls.2.1.1)
  have h3 : u ≠ pole := by
    intro h
    have e : packed w = l.exit := by rw [← hu.2, h]; rfl
    exact hboth (e ▸ hwalls.1.2.1) (e ▸ hwalls.2.1.2.1)
  obtain ⟨x, hx, hux⟩ := closure_half_real hu.1 h1 h2 h3
  refine ⟨x, hx, fun b hb hcross hwb => ?_⟩
  obtain ⟨t, ht⟩ := hwb
  have hmem : packed w ∈ (b.packedLine.between l.entry l.exit).trace := by
    rw [hcross.2.1]
    exact ⟨ht ▸ packed_mem_line hb t, hroom⟩
  have hsub : (b.packedLine.between l.entry l.exit).trace ⊆ l.chart '' closure half := by
    rw [hcross.2.1, hbij.image_eq]
    exact inter_subset_right
  have hinv := inverseOn_continuousOn (isClosed_closure.isCompact) hcont hbij.injOn
  rw [Lens.traversal, trace_map_on _ (hinv.mono hsub), ← hux]
  exact ⟨_, hmem, rfl⟩

/-! ### The core statement -/

/-- A finite point `z ≠ 0` visited once by the first path is missed by the second. -/
theorem single_visit_notMem (p : PairParameters) (hp : p.good) {A : Curve} {M : Measure Curve}
    [IsProbabilityMeasure M] (h : pairComponents p A M) {z : ℂ} (hz : z ≠ 0)
    (hzA : pt z ∈ A.trace) (hon : Once A (pt z)) : ∀ᵐ B ∂M, pt z ∉ B.trace := by
  obtain ⟨hcomp, hlaw, -, hae⟩ := h
  have hA : (heldLift A).lifts A := by
    obtain ⟨B, hB⟩ := hae.exists
    exact hB.1.1
  have ha := properLine_of_line hA.1
  obtain ⟨s0, hs0⟩ := mem_trace_lift ha hA.2 hz hzA
  have key : ∀ w ∈ {w : ℂ | Complex.exp w = z},
      ∀ᵐ B ∂M, w ∉ range (relativeLift (heldLift A) B).pos := by
    intro w hw
    have hw' : Complex.exp w = Complex.exp ((heldLift A).pos s0) := by rw [hs0]; exact hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw'
    have hdeck : ∀ (j : ℤ) (y : ℂ), deck j y = y + j * (2 * π * Complex.I) := by
      intro j y
      unfold deck fullTurn; push_cast; ring
    have hwn : w ∈ range ((heldLift A).translate n).pos :=
      ⟨s0, (hdeck n _).trans hn.symm⟩
    have hoff : ∀ j ≠ n, w ∉ range ((heldLift A).translate j).pos := by
      rintro j hj ⟨s, hs⟩
      have hs' : deck j ((heldLift A).pos s) = w := hs
      have h1 : Complex.exp ((heldLift A).pos s) = z := by
        rw [← exp_deck j, hs']; exact hw
      have h2 := single_time ha hA.2 hz hon h1 hs0
      rw [h2, hdeck, hn] at hs'
      have h3 := mul_right_cancel₀ Complex.two_pi_I_ne_zero (add_left_cancel hs')
      exact hj (by exact_mod_cast h3)
    by_cases hn01 : n = 0 ∨ n = 1
    swap
    · filter_upwards [hae] with B hB hwb
      exact hn01 (level ha (ordered_of hB.1) hwn hoff hwb)
    obtain ⟨B0, hB0⟩ := hae.exists
    obtain ⟨q, hq, hwq⟩ := gap_closure ha (ordered_of hB0.1) hn01 hwn hoff
    obtain ⟨l, hl, hld⟩ := hcomp _ ⟨q, hq, rfl⟩
    obtain ⟨x, hx, hpull⟩ := lens_pull ha hl.1 (hld ▸ hwq) hn01 hwn hoff
    have hnull := word_null p hp hx
    rw [← (hlaw l hl).2] at hnull
    filter_upwards [ae_of_ae_map (hlaw l hl).1 hnull, hae] with B hB hB' hwb
    exact hB (hpull _ (properLine_of_line hB'.1.2.1.1) (hB'.2.1 l hl) hwb)
  filter_upwards [(ae_ball_iff (countable_log hz)).2 key, hae] with B hB hB' hmem
  have hbl := hB'.1.2.1
  obtain ⟨t, ht⟩ := mem_trace_lift (properLine_of_line hbl.1) hbl.2 hz hmem
  exact hB _ ht (mem_range_self t)

/-! ### From the conditional laws to the pair law -/

/-- A tip `Z A` of the first path which is a single visit is not on the second path. -/
theorem tip_notMem (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) {Z : Curve → Sph} (hZ : AEMeasurable Z (P.map Prod.fst))
    (S : Curve → Prop) (hS : ∀ᵐ x ∂P, S x.1 →
      ∃ z : ℂ, z ≠ 0 ∧ Z x.1 = pt z ∧ pt z ∈ x.1.trace ∧ Once x.1 (pt z)) :
    ∀ᵐ x ∂P, S x.1 → Z x.1 ∉ x.2.trace := by
  obtain ⟨hprob, -, ⟨K, ⟨-, -, hKm, hKp, hrect⟩, hKc⟩, -⟩ := hP
  have hfst : Measurable (Prod.fst : DirectedPair → Curve) := measurable_fst
  set Q := P.map Prod.fst with hQ
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hfst.aemeasurable).2 hprob
  set Z' := hZ.mk Z with hZ'
  set K' := hKm.mk K with hK'
  have hK'm : Measurable K' := hKm.measurable_mk
  have hgood : MeasurableSet {A : Curve | K' A univ = 1} :=
    (Measure.measurable_coe MeasurableSet.univ).comp hK'm (measurableSet_singleton 1)
  let L : Kernel Curve Curve :=
    ⟨fun A => if K' A univ = 1 then K' A else Measure.dirac A,
      Measurable.ite hgood hK'm Measure.measurable_dirac⟩
  have : IsMarkovKernel L := ⟨fun A => by
    show IsProbabilityMeasure (if K' A univ = 1 then K' A else Measure.dirac A)
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance⟩
  have hKL : ∀ᵐ A ∂Q, L A = K A := by
    filter_upwards [hKm.ae_eq_mk, hKp] with A hA hpA
    show (if K' A univ = 1 then K' A else Measure.dirac A) = K A
    rw [hK', ← hA, ite_eq_left hpA.measure_univ]
  have hjoint : P = Q ⊗ₘ L := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB]
    have h1 : P (A ×ˢ B) = ∫⁻ x in Prod.fst ⁻¹' A, K x.1 B ∂P := hrect A B hA hB
    rw [h1, hQ, setLIntegral_map hA (L.measurable_coe hB) hfst]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hfst.aemeasurable hKL] with x hx
    rw [hx]
  have hE : MeasurableSet {q : Curve × Curve | Z' q.1 ∈ q.2.trace} :=
    N15_3.measurableSet_mem_trace hZ.measurable_mk
  set N : Set Curve := {A | L A (Prod.mk A ⁻¹' {q : Curve × Curve | Z' q.1 ∈ q.2.trace}) ≠ 0}
    with hN
  have hNm : MeasurableSet N :=
    (Kernel.measurable_kernel_prodMk_left (κ := L) hE) (measurableSet_singleton 0).compl
  have hoff : ∀ᵐ x ∂P, x.1 ∉ N → Z' x.1 ∉ x.2.trace := by
    have hm : MeasurableSet {x : Curve × Curve | x.1 ∉ N → Z' x.1 ∉ x.2.trace} := by
      have : {x : Curve × Curve | x.1 ∉ N → Z' x.1 ∉ x.2.trace}
          = Prod.fst ⁻¹' N ∪ {q : Curve × Curve | Z' q.1 ∈ q.2.trace}ᶜ := by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_compl_iff]
        exact ⟨fun h => or_iff_not_imp_left.2 h, fun h => h.resolve_left⟩
      rw [this]
      exact (measurable_fst hNm).union hE.compl
    have h : ∀ᵐ x ∂(Q ⊗ₘ L), x.1 ∉ N → Z' x.1 ∉ x.2.trace := by
      rw [Measure.ae_compProd_iff hm]
      refine Eventually.of_forall fun A => ?_
      by_cases hA : A ∈ N
      · exact Eventually.of_forall fun _ h => absurd hA h
      · have h0 : L A (Prod.mk A ⁻¹' {q : Curve × Curve | Z' q.1 ∈ q.2.trace}) = 0 :=
          not_not.1 hA
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with B hB _
        exact hB
    rwa [← hjoint] at h
  filter_upwards [hS, hoff, ae_of_ae_map hfst.aemeasurable hKL,
    ae_of_ae_map hfst.aemeasurable hZ.ae_eq_mk, ae_of_ae_map hfst.aemeasurable hKc,
    ae_of_ae_map hfst.aemeasurable hKp] with x hSx hx hL hZx hc hpr hs
  obtain ⟨z, hz, hZz, hzA, hon⟩ := hSx hs
  have hZ'z : Z' x.1 = pt z := by rw [hZ', ← hZx, hZz]
  rw [hZx, ← hZ']
  refine hx fun hmem => hmem ?_
  have := hpr
  have h := single_visit_notMem p hp hc hz hzA hon
  rw [← hL] at h
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h] with B hB
  show Z' x.1 ∉ B.trace
  rw [hZ'z]; exact hB

/-! ### The two tips -/

theorem start_invertedReverse (c : Curve) : (invertedReverse c).start = invert c.finish := by
  have h : invertedReverse c = Curve.ofRaw (invRaw c.rep) := by
    rw [← invertedReverse_ofRaw, N17_2Chart.ofRaw_rep]
  rw [h, N4_3Rep.start_ofRaw, invRaw_apply, unitInterval.symm_zero]
  exact congrArg invert (N17_2Chart.run_coe c 1).symm

/-- The tip of a single-visit prefix is a finite point other than `0`. -/
theorem tip_data {A : Curve} (h0 : A.start = pt 0) (hg : stubGeometry A) {s : ℝ}
    (hs : singleTip A s) :
    ∃ z : ℂ, z ≠ 0 ∧ (orderedPrefix A s).finish = pt z ∧
      A.times (pt z) = {(coordinateRay A).capTime A s} := by
  obtain ⟨-, hgen, -, hmono, -, hbot, -, -⟩ := hg
  refine ⟨(coordinateRay A).η s, fun hz => ?_, N27_1.PrefixState.finish_prefixTo hgen s, hs⟩
  have h1 : (0:ℝ) ∈ A.times (pt ((coordinateRay A).η s)) := by
    rw [hz]; exact ⟨unitInterval.zero_mem, h0⟩
  have h2 : (0:ℝ) = (coordinateRay A).capTime A s := by
    have hs' : A.times (pt ((coordinateRay A).η s)) = {(coordinateRay A).capTime A s} := hs
    rw [hs'] at h1
    exact h1
  have h3 : 0 ≤ (coordinateRay A).capTime A (s-1) :=
    le_of_tendsto hbot ((eventually_le_atBot (s-1)).mono fun t ht => hmono.monotone ht)
  have h4 := hmono (show s-1 < s by linarith)
  rw [← h2] at h4
  exact absurd h4 (not_lt.2 h3)

/-- **Z.** At fixed levels the tips of the first path are not on the second one. -/
theorem tips_free (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P)
    (hg : ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1))
    (s t : ℝ) {Z₁ Z₂ : Curve → Sph} (hm₁ : Measurable Z₁) (hm₂ : Measurable Z₂)
    (h₁ : ∀ᵐ x ∂P, (orderedPrefix x.1 s).finish = Z₁ x.1)
    (h₂ : ∀ᵐ x ∂P, (invertedReverse (orderedPrefix (invertedReverse x.1) t)).start = Z₂ x.1) :
    ∀ᵐ x ∂P, (singleTip x.1 s → (orderedPrefix x.1 s).finish ∉ x.2.trace) ∧
      (singleTip (invertedReverse x.1) t →
        (invertedReverse (orderedPrefix (invertedReverse x.1) t)).start ∉ x.2.trace) := by
  have m₁ : ∀ᵐ x ∂P, singleTip x.1 s → Z₁ x.1 ∉ x.2.trace := by
    refine tip_notMem p hp P hP hm₁.aemeasurable (fun A => singleTip A s) ?_
    filter_upwards [hg, h₁] with x hx e hs
    obtain ⟨z, hz, hfin, htimes⟩ := tip_data hx.1.1 hx.2.1 hs
    have hm : (coordinateRay x.1).capTime x.1 s ∈ x.1.times (pt z) := by rw [htimes]; rfl
    exact ⟨z, hz, e.symm.trans hfin, ⟨_, hm.1, hm.2⟩, once_of_times htimes⟩
  have m₂ : ∀ᵐ x ∂P, singleTip (invertedReverse x.1) t → Z₂ x.1 ∉ x.2.trace := by
    refine tip_notMem p hp P hP hm₂.aemeasurable (fun A => singleTip (invertedReverse A) t) ?_
    filter_upwards [hg, h₂] with x hx e hs
    have hrep : x.1 = Curve.ofRaw x.1.rep := (N17_2Chart.ofRaw_rep _).symm
    have hB : invertedReverse x.1 = Curve.ofRaw (invRaw x.1.rep) := by
      rw [← invertedReverse_ofRaw, ← hrep]
    have h0 : (invertedReverse x.1).start = pt 0 := by
      rw [start_invertedReverse, hx.1.2.1]; rfl
    obtain ⟨z', hz', hfin, htimes⟩ := tip_data h0 hx.2.2 hs
    have hinv : invert (pt z') = pt z'⁻¹ := by
      show (if z' = 0 then pole else pt z'⁻¹) = pt z'⁻¹
      rw [ite_eq_right hz']
    refine ⟨z'⁻¹, inv_ne_zero hz', ?_, ?_, ?_⟩
    · rw [← e, start_invertedReverse, hfin, hinv]
    · have hm : (coordinateRay (invertedReverse x.1)).capTime (invertedReverse x.1) t ∈
          (invertedReverse x.1).times (pt z') := by rw [htimes]; rfl
      have h1 : pt z' ∈ (invertedReverse x.1).trace := ⟨_, hm.1, hm.2⟩
      rw [hB, N4_7Dim.trace_ofRaw] at h1
      obtain ⟨u, hu⟩ := h1
      have h2 := N4_7Dim.trace_ofRaw x.1.rep
      rw [← hrep] at h2
      rw [h2, ← hinv, ← hu, invRaw_apply, SphereTopology.invert_invert]
      exact mem_range_self _
    · rw [← hinv]
      exact once_invert (once_of_times htimes)
  filter_upwards [m₁, m₂, h₁, h₂] with x a b e₁ e₂
  exact ⟨fun hs => e₁ ▸ a hs, fun hs => e₂ ▸ b hs⟩

end IGBlueprint.Lib.N77_5Tips
