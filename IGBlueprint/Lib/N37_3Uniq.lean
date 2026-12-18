import IGBlueprint.Lib.N37_3Edge
import IGBlueprint.Lib.N61_1K
import InteractingSLE.Foundations.Loewner.HullFilling
import InteractingSLE.Spec.Sec7.Lemma71Capacity
import InteractingSLE.Spec.Sec6.DrivingCriterion

/-!
# Node 37.3: a stage up to a hit is determined by its segment

* `exists_match2`: for raw curves of matching cost zero, every time `u` of the first has a time
  `v` of the second with the same point, and the points visited up to `u` and up to `v` agree.
* `prefix_corr`: for two stages whose segments up to `s` and `s'` agree as curves, every time
  `t ≤ s` has a time `t' ≤ s'` with the same trace point and the same trace image up to it.
* `agree_of_segment`: if moreover both traces generate the Loewner hulls of their drivers up to
  these times, then `s = s'`, and the traces and the drivers agree up to `s` (equal images give
  equal hulls, and the capacity of a hull is twice its time).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Ed

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.CurveBorel

attribute [local instance] CurveBorel.sphMetric

local notation "I" => unitInterval

/-! ### Matching of prefixes -/

/-- **Matching of prefixes** for raw curves of matching cost zero. -/
theorem exists_match2 {p q : RawCurve} (hm : matchCost p q = 0) (u : I) :
    ∃ v : I, q v = p u ∧ (∀ v' ≤ v, ∃ u' ≤ u, p u' = q v') ∧
      ∀ u' ≤ u, ∃ v' ≤ v, q v' = p u' := by
  have hex : ∀ k : ℕ, ∃ e : I ≃o I, mc p q e < 1 / ((k : ℝ) + 1) := fun k =>
    exists_mc_lt (by rw [hm]; positivity)
  choose e he using hex
  have hcost : ∀ k u, dist (p u) (q (e k u)) ≤ 1 / ((k : ℝ) + 1) := fun k u =>
    (dist_le_sdist _ _).trans ((le_mc p q (e k) u).trans (he k).le)
  obtain ⟨v, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := fun k => e k u)
    (fun k => mem_univ _)
  have hv : q v = p u := N61_1.eq_of_lim_dist hlim
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) fun k => by
      rw [dist_comm]; exact hcost (φ k) u
  obtain ⟨-, h1⟩ := N61_1.exists_mono_match hm u
  refine ⟨v, hv, fun v' hv' => ?_, fun u' hu' => ?_⟩
  · rcases hv'.lt_or_eq with hlt | heq
    · have hev : ∀ᶠ k in atTop, (v' : ℝ) < (e (φ k) u : ℝ) :=
        ((continuous_subtype_val.tendsto v).comp hlim).eventually (lt_mem_nhds hlt)
      obtain ⟨u', -, ψ, hψ, hlim'⟩ := isCompact_univ.tendsto_subseq
        (x := fun k => (e (φ k)).symm v') (fun k => mem_univ _)
      have hlt' : ∀ᶠ k in atTop, ((e (φ (ψ k))).symm v' : ℝ) < u := by
        filter_upwards [hψ.tendsto_atTop.eventually hev] with k hk
        have h1 := (e (φ (ψ k))).symm.strictMono (Subtype.coe_lt_coe.1 hk)
        rw [OrderIso.symm_apply_apply] at h1
        exact h1
      refine ⟨u', Subtype.coe_le_coe.1 (le_of_tendsto
        ((continuous_subtype_val.tendsto u').comp hlim') (hlt'.mono fun k hk => hk.le)),
        N61_1.eq_of_lim_dist hlim'
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop) fun k => ?_⟩
      have h := hcost (φ (ψ k)) ((e (φ (ψ k))).symm v')
      rw [OrderIso.apply_symm_apply] at h
      exact h
    · exact ⟨u, le_rfl, by rw [heq, hv]⟩
  · obtain ⟨v', -, ψ, hψ, hlim'⟩ := isCompact_univ.tendsto_subseq
      (x := fun k => e (φ k) u') (fun k => mem_univ _)
    refine ⟨v', Subtype.coe_le_coe.1 (le_of_tendsto_of_tendsto'
      ((continuous_subtype_val.tendsto v').comp hlim')
      ((continuous_subtype_val.tendsto v).comp (hlim.comp hψ.tendsto_atTop))
      fun k => Subtype.coe_le_coe.2 ((e (φ (ψ k))).monotone hu')), ?_⟩
    exact N61_1.eq_of_lim_dist hlim'
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop) fun k => by
        rw [dist_comm]; exact hcost (φ (ψ k)) u'

/-! ### Prefixes of segments -/

/-- A time `x ≤ s u` is `s u'` for some `u' ≤ u`. -/
theorem exists_time (s x : ℝ≥0) (u : I) (hx : (x : ℝ) ≤ s * u) :
    ∃ u' : I, u' ≤ u ∧ ((s : ℝ) * u').toNNReal = x := by
  by_cases hs : (s : ℝ) = 0
  · have hx0 : (x : ℝ) = 0 := le_antisymm (by simpa [hs] using hx) x.2
    refine ⟨0, unitInterval.nonneg', ?_⟩
    rw [hs, zero_mul, Real.toNNReal_zero]
    exact (NNReal.coe_eq_zero.1 hx0).symm
  · have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (Ne.symm hs)
    have hu1 : (x : ℝ) / s ≤ u := by rw [div_le_iff₀ hs']; linarith
    refine ⟨⟨(x : ℝ) / s, div_nonneg x.2 s.2, hu1.trans u.2.2⟩, Subtype.coe_le_coe.1 hu1, ?_⟩
    show ((s : ℝ) * ((x : ℝ) / s)).toNNReal = x
    rw [mul_div_cancel₀ _ hs, Real.toNNReal_coe]

theorem toNNReal_mul_le (s : ℝ≥0) {u u' : I} (h : u' ≤ u) :
    ((s : ℝ) * u').toNNReal ≤ ((s : ℝ) * u).toNNReal :=
  Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 h) s.2)

theorem coe_toNNReal_mul (s : ℝ≥0) (u : I) : ((((s : ℝ) * u).toNNReal : ℝ≥0) : ℝ) = s * u :=
  Real.coe_toNNReal _ (mul_nonneg s.2 u.2.1)

theorem pt_injectiveU : Function.Injective pt := Option.some_injective _

/-- **Prefix correspondence** for stages whose segments agree. -/
theorem prefix_corr {a b : Stage} (hca : Continuous a.η) (hcb : Continuous b.η) {s s' : ℝ≥0}
    (hm : matchCost (segRaw a hca s) (segRaw b hcb s') = 0) (t : ℝ≥0) (ht : t ≤ s) :
    ∃ t' ≤ s', a.η '' Icc 0 t = b.η '' Icc 0 t' ∧ a.η t = b.η t' := by
  obtain ⟨u, -, hu⟩ := exists_time s t 1 (by simpa using ht)
  obtain ⟨v, hv, h1, h2⟩ := exists_match2 hm u
  set t' := ((s' : ℝ) * v).toNNReal with ht'
  have ht's : t' ≤ s' := by
    rw [ht', Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right s'.2 v.2.2
  have hpt : ∀ (u' : I) (v' : I), segRaw b hcb s' v' = segRaw a hca s u' →
      b.η ((s' : ℝ) * v').toNNReal = a.η ((s : ℝ) * u').toNNReal := fun u' v' h =>
    pt_injectiveU h
  refine ⟨t', ht's, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u', hu'u, hu'⟩ := exists_time s x u (by rw [← coe_toNNReal_mul s u, hu]; exact hx.2)
      obtain ⟨v', hv'v, he⟩ := h2 u' hu'u
      refine ⟨((s' : ℝ) * v').toNNReal, ⟨bot_le, toNNReal_mul_le s' hv'v⟩, ?_⟩
      rw [hpt u' v' he, hu']
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨v', hv'v, hv'⟩ := exists_time s' y v (by rw [← coe_toNNReal_mul s' v]; exact hy.2)
      obtain ⟨u', hu'u, he⟩ := h1 v' hv'v
      refine ⟨((s : ℝ) * u').toNNReal, ⟨bot_le, ?_⟩, ?_⟩
      · rw [← hu]; exact toNNReal_mul_le s hu'u
      · rw [← hv', ← hpt u' v' he.symm]
  · rw [← hu, ← hpt u v hv]

/-! ### Hulls and drivers -/

/-- The real driver of a stage. -/
def rdrv (a : Stage) : ℝ → ℝ := fun x => a.W x.toNNReal

theorem continuous_rdrv {a : Stage} (hW : Continuous a.W) : Continuous (rdrv a) :=
  hW.comp continuous_real_toNNReal

/-- The trace of a stage generates the hulls of its driver up to `s`. -/
def Fills (a : Stage) (s : ℝ≥0) : Prop :=
  ∀ t ≤ s, InteractingSLE.IsFilling (QuantumZipper.fwdHull (rdrv a) t) (a.η '' Icc 0 t)

theorem hull_eq_of_image {a b : Stage} (hca : Continuous a.η) {t t' : ℝ≥0}
    (ha : InteractingSLE.IsFilling (QuantumZipper.fwdHull (rdrv a) t) (a.η '' Icc 0 t))
    (hb : InteractingSLE.IsFilling (QuantumZipper.fwdHull (rdrv b) t') (b.η '' Icc 0 t'))
    (himg : a.η '' Icc 0 t = b.η '' Icc 0 t') :
    QuantumZipper.fwdHull (rdrv a) t = QuantumZipper.fwdHull (rdrv b) t' := by
  have hK : IsCompact (a.η '' Icc 0 t) := isCompact_Icc.image hca
  rw [← himg] at hb
  have e1 := (InteractingSLE.isFilling_iff_inter_H_eq_fillH hK.isBounded hK.isClosed).1 ha
  have e2 := (InteractingSLE.isFilling_iff_inter_H_eq_fillH hK.isBounded hK.isClosed).1 hb
  have s1 : QuantumZipper.fwdHull (rdrv a) t ⊆ QuantumZipper.H := fun _ hz => hz.1
  have s2 : QuantumZipper.fwdHull (rdrv b) t' ⊆ QuantumZipper.H := fun _ hz => hz.1
  rw [← inter_eq_left.2 s1, ← inter_eq_left.2 s2, e1, e2]

theorem time_eq_of_hull {a b : Stage} (hWa : Continuous a.W) (hWb : Continuous b.W)
    (hWa0 : a.W 0 = 0) (hWb0 : b.W 0 = 0) {t t' : ℝ≥0}
    (h : QuantumZipper.fwdHull (rdrv a) t = QuantumZipper.fwdHull (rdrv b) t') : t = t' := by
  have h1 := InteractingSLE.Sec7.Lemma71.hcapSet_eq_of_fwdHull_eq (continuous_rdrv hWa)
    (by simp [rdrv, hWa0]) (NNReal.coe_nonneg t) (A := QuantumZipper.fwdHull (rdrv a) t) rfl
  have h2 := InteractingSLE.Sec7.Lemma71.hcapSet_eq_of_fwdHull_eq (continuous_rdrv hWb)
    (by simp [rdrv, hWb0]) (NNReal.coe_nonneg t') (A := QuantumZipper.fwdHull (rdrv a) t) h.symm
  rw [h1] at h2
  exact NNReal.coe_injective (by linarith)

/-- **A stage up to a hit is determined by its segment.** -/
theorem agree_of_segment {a b : Stage} (hca : Continuous a.η) (hcb : Continuous b.η)
    (hWa : Continuous a.W) (hWb : Continuous b.W) (hWa0 : a.W 0 = 0) (hWb0 : b.W 0 = 0)
    {s s' : ℝ≥0} (hfa : Fills a s) (hfb : Fills b s') (h : a.segment s = b.segment s') :
    s = s' ∧ ∀ t ≤ s, a.η t = b.η t ∧ a.W t = b.W t := by
  have hm : matchCost (segRaw a hca s) (segRaw b hcb s') = 0 := by
    have ea : a.segment s = Curve.ofRaw (segRaw a hca s) := N1_2.ofFun_eq_ofRaw fun _ => rfl
    have eb : b.segment s' = Curve.ofRaw (segRaw b hcb s') := N1_2.ofFun_eq_ofRaw fun _ => rfl
    have e : Curve.ofRaw (segRaw a hca s) = Curve.ofRaw (segRaw b hcb s') :=
      ea.symm.trans (h.trans eb)
    exact matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact e)
  have hm' : matchCost (segRaw b hcb s') (segRaw a hca s) = 0 := by
    rw [matchCost_comm]; exact hm
  have key : ∀ t ≤ s, a.η t = b.η t ∧
      QuantumZipper.fwdHull (rdrv a) t = QuantumZipper.fwdHull (rdrv b) t := by
    intro t ht
    obtain ⟨t', ht's, himg, hpt⟩ := prefix_corr hca hcb hm t ht
    have hH := hull_eq_of_image hca (hfa t ht) (hfb t' ht's) himg
    have htt := time_eq_of_hull hWa hWb hWa0 hWb0 hH
    subst htt
    exact ⟨hpt, hH⟩
  have hss' : s ≤ s' := by
    obtain ⟨t', ht's, himg, -⟩ := prefix_corr hca hcb hm s le_rfl
    have := time_eq_of_hull hWa hWb hWa0 hWb0 (hull_eq_of_image hca (hfa s le_rfl) (hfb t' ht's) himg)
    rw [this]; exact ht's
  have hs's : s' ≤ s := by
    obtain ⟨t', ht's, himg, -⟩ := prefix_corr hcb hca hm' s' le_rfl
    have := time_eq_of_hull hWb hWa hWb0 hWa0
      (hull_eq_of_image hcb (hfb s' le_rfl) (hfa t' ht's) himg)
    rw [this]; exact ht's
  have hEq : EqOn (rdrv a) (rdrv b) (Icc 0 (s : ℝ)) :=
    InteractingSLE.Sec6.eqOn_of_fwdHull_eq (continuous_rdrv hWa) (continuous_rdrv hWb)
      (by simp [rdrv, hWa0]) (by simp [rdrv, hWb0]) s.2 fun x hx => by
        have hx' : x.toNNReal ≤ s := by
          rw [Real.toNNReal_le_iff_le_coe]; exact hx.2
        have := (key _ hx').2
        rwa [Real.coe_toNNReal _ hx.1] at this
  refine ⟨le_antisymm hss' hs's, fun t ht => ⟨(key t ht).1, ?_⟩⟩
  have := hEq ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  simpa [rdrv] using this

/-! ### Stages with the trace clause -/

/-- The trace clause gives the filling property strictly before the lifetime. -/
theorem fills_of_trace {d : RootData} {b : Stage} (hb : d.trace b) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < b.life) (hW : Continuous b.W) : Fills b s := by
  obtain ⟨t', hst', ht'L⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
  have hst : s < t' := ENNReal.coe_lt_coe.1 hst'
  have hgen := (hb.2.2.2.2.1 t' ht'L).1.1
  intro r hr
  have hrt : r < t' := lt_of_le_of_lt hr hst
  have hf := hgen.2.2 r (by simpa using hrt)
  have e1 : (b.η ∘ min t') '' Icc 0 r = b.η '' Icc 0 r :=
    image_congr fun x hx => by
      show b.η (min t' x) = b.η x
      rw [min_eq_right (hx.2.trans hrt.le)]
  have hcs : Continuous fun x : ℝ => (stopped b t').W x.toNNReal :=
    (hW.comp (continuous_const.min continuous_id)).comp continuous_real_toNNReal
  have e2 : QuantumZipper.fwdHull (fun x : ℝ => (stopped b t').W x.toNNReal) r =
      QuantumZipper.fwdHull (rdrv b) r :=
    QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn hcs (continuous_rdrv hW) r.2 fun x hx => by
      show b.W (min t' x.toNNReal) = b.W x.toNNReal
      rw [min_eq_right]
      rw [Real.toNNReal_le_iff_le_coe]
      exact hx.2.trans (NNReal.coe_le_coe.2 hrt.le)
  have hf' : InteractingSLE.IsFilling (QuantumZipper.fwdHull (fun x : ℝ => (stopped b t').W x.toNNReal) r)
      ((b.η ∘ min t') '' Icc 0 r) := hf
  rwa [e1, e2] at hf'

/-- The exit time from a cap crossed by a stage with the trace clause. -/
theorem exit_spec {d : RootData} {b : Stage} (hb : d.trace b) (hc : Continuous b.η) {B : Cap}
    (hB : B.valid) (hBI : B.flat ⊆ d.I) :
    ((exit b B : ℝ≥0) : ℝ≥0∞) < b.life ∧ pt (b.η (exit b B)) ∈ B.edge.trace ∧
      ∀ r < exit b B, pt (b.η r) ∉ B.edge.trace := by
  have hT : IsClosed B.edge.trace := (N37_3.isCompact_trace _).isClosed
  obtain ⟨t, htL, hthit⟩ := hb.2.2.2.2.2 B hB hBI
  set S := {s : ℝ≥0 | pt (b.η s) ∈ B.edge.trace} with hSdef
  have hSc : IsClosed S := hT.preimage ((OnePoint.continuous_coe (X := ℂ)).comp hc)
  have hsS : sInf S ∈ S := hSc.csInf_mem ⟨t, hthit⟩ (OrderBot.bddBelow S)
  have hst : sInf S ≤ t := csInf_le (OrderBot.bddBelow S) hthit
  refine ⟨lt_of_le_of_lt (ENNReal.coe_le_coe.2 hst) htL, hsS, fun r hr hm =>
    notMem_of_lt_csInf hr (OrderBot.bddBelow S) (show r ∈ S from hm)⟩

/-- Marks of a stage with the trace clause, from its driver. -/
theorem marks_eq {d : RootData} {b c : Stage} (hb : d.trace b) (hc : d.trace c) {s : ℝ≥0}
    (hsb : (s : ℝ≥0∞) < b.life) (hsc : (s : ℝ≥0∞) < c.life) (hW : ∀ t ≤ s, b.W t = c.W t)
    {t : ℝ≥0} (ht : t ≤ s) (e : Side) (i : ℕ) : b.V e i t = c.V e i t := by
  have hstop : b.toDrive.stopW s = c.toDrive.stopW s := funext fun u => hW _ (min_le_left _ _)
  have hlen : ∀ e : Side, (d.word.atSide e).length = 1 := fun e => by
    cases e <;> rfl
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain ⟨hLb, hRb⟩ := hb.2.2.2.1 s hsb
    obtain ⟨hLc, hRc⟩ := hc.2.2.2.1 s hsc
    have htI : t ∈ Icc 0 s := ⟨bot_le, ht⟩
    cases e
    · let i0 : Fin d.word.left.length := ⟨0, by simp [RootData.word, Word.adjacent]⟩
      obtain ⟨v, hv, hev⟩ := hLb i0
      obtain ⟨v', hv', hev'⟩ := hLc i0
      have h1 := ((InteractingSLE.Certify2426.isLeftForceImage_iff).1 hv).2.2.2 t
      have h2 := ((InteractingSLE.Certify2426.isLeftForceImage_iff).1 hv').2.2.2 t
      show b.toDrive.left d.word i0 t = c.toDrive.left d.word i0 t
      rw [hev htI, hev' htI, h1, h2, hstop]
    · let i0 : Fin d.word.right.length := ⟨0, by simp [RootData.word, Word.adjacent]⟩
      obtain ⟨v, hv, hev⟩ := hRb i0
      obtain ⟨v', hv', hev'⟩ := hRc i0
      have h1 := ((InteractingSLE.Certify2426.isRightForceImage_iff).1 hv).2.2.2 t
      have h2 := ((InteractingSLE.Certify2426.isRightForceImage_iff).1 hv').2.2.2 t
      show b.toDrive.right d.word i0 t = c.toDrive.right d.word i0 t
      rw [hev htI, hev' htI, h1, h2, hstop]
  · have pad : ∀ a : Stage, d.trace a → (s : ℝ≥0∞) < a.life → a.V e i t = 0 := fun a ha hs => by
      have h := (ha.2.2.2.2.1 s hs).2.1.2.2.1 e i (by rw [hlen e]; omega)
      have h' := congrFun h t
      simpa [stopped, min_eq_right ht] using h'
    rw [pad b hb hsb, pad c hc hsc]

/-- **Stages with the trace clause and equal edges agree up to the exit.** -/
theorem agree_of_edge {d : RootData} {b c : Stage} (hb : d.trace b) (hc : d.trace c)
    (hcb : N37_3Kl.AllCont b) (hcc : N37_3Kl.AllCont c) {B : Cap} (hB : B.valid)
    (hBI : B.flat ⊆ d.I) (h : d.edge b B = d.edge c B) :
    exit b B = exit c B ∧ ((exit b B : ℝ≥0) : ℝ≥0∞) < b.life ∧
      ((exit b B : ℝ≥0) : ℝ≥0∞) < c.life ∧
      ∀ t ≤ exit b B, b.η t = c.η t ∧ b.W t = c.W t ∧ ∀ e i, b.V e i t = c.V e i t := by
  obtain ⟨hLb, -, -⟩ := exit_spec hb hcb.2 hB hBI
  obtain ⟨hLc, -, -⟩ := exit_spec hc hcc.2 hB hBI
  obtain ⟨hs, hag⟩ := agree_of_segment hcb.2 hcc.2 hcb.1.1 hcc.1.1 hb.2.2.1 hc.2.2.1
    (fills_of_trace hb hLb hcb.1.1) (fills_of_trace hc hLc hcc.1.1) h
  have hLc' : ((exit b B : ℝ≥0) : ℝ≥0∞) < c.life := by rw [hs]; exact hLc
  refine ⟨hs, hLb, hLc', fun t ht => ⟨(hag t ht).1, (hag t ht).2, fun e i =>
    marks_eq hb hc hLb hLc' (fun u hu => (hag u hu).2) ht e i⟩⟩

end IGBlueprint.Lib.N37_3Ed
