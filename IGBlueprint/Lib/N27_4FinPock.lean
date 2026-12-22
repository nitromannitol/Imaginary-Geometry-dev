import IGBlueprint.Lib.N27_4FinSame
import IGBlueprint.Lib.N27_4FinLand
import IGBlueprint.Lib.N8_1FinMart
import IGBlueprint.Lib.N6_5FinRead

/-!
# Node 27.4: the second line in the pocket of the first

For a pair with the conditional law of 5.3, whose first path misses the ray on the side `e` and
whose second word is flat on that side, the second path and its field, read in the marked chart
of the side `e` of the first path, have the coupled law of the word with one weight at the origin.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N4_5J
open IGBlueprint.Lib.N7_3Fin

/-- Chords for which the side chart marked at `1` is a pocket chart. -/
def Clear (e : Side) : Set Curve := {c | Good c ∧ Thin e ∅ c}

theorem measurableSet_clear (e : Side) : MeasurableSet (Clear e) :=
  measurableSet_goodCurve.inter (measurableSet_thin e ∅)

theorem clear_pocket {e : Side} {c : Curve} (hc : c ∈ Clear e) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = e ∧ realPt e.sign ∈ p.base ∧
      EqOn (fillChart (markChart e 1 c)) p.chart (closure half) := by
  have h := mark_pocket hc.1 hc.2 (r := 1) one_pos
  simpa using h

/-- The coordinate and the argument of the marked chart. -/
def markCoord (e : Side) (c : Curve) (z : ℂ) : ℂ := coordOf (markChart e 1 c) z
def markArg (e : Side) (c : Curve) (z : ℂ) : ℝ := argObs e (markChart e 1 c) z

theorem markCoord_eq {e : Side} {c : Curve} {p : Pocket}
    (hF : EqOn (fillChart (markChart e 1 c)) p.chart (closure half)) {z : ℂ} (hz : 0 ≤ z.im) :
    markCoord e c z = localCoord p.chart z := by
  unfold markCoord
  rw [coordOf_eq _ hz]
  show value (fillChart (markChart e 1 c) (pt z)) = value (p.chart (pt z))
  rw [hF (N6_1.pt_mem_closure_half' hz)]

theorem markArg_eq {e : Side} {c : Curve} {p : Pocket} (hp : p.ofChord c) (hs : p.side = e)
    (hF : EqOn (fillChart (markChart e 1 c)) p.chart (closure half)) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) : markArg e c z = p.arg z := by
  subst hs
  exact argObs_eq hp hF hz

theorem measurable_markCoord (e : Side) :
    Measurable fun x : Curve × ℂ => markCoord e x.1 x.2 :=
  measurable_mark_coord e 1 measurable_fst measurable_snd

/-- The field in the marked chart. -/
def markField (k : ℝ) (e : Side) (x : Curve × HField) : HField :=
  pullAdd hWin (markCoord e x.1) (fun z => -chi k * markArg e x.1 z) x.2

/-- The path in the marked chart. -/
def markPath (e : Side) (x : Curve × Curve) : Curve := obsBranch e 1 x

theorem markField_eq {k : ℝ} {e : Side} {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (hs : p.side = e) (hF : EqOn (fillChart (markChart e 1 c)) p.chart (closure half))
    (h : HField) : markField k e (c, h) = p.inPocket k h := by
  rw [inPocket_eq]
  refine N4_6FieldRead.pullAdd_congr_on h (fun z hz => markCoord_eq hF ?_) fun z hz => ?_
  · exact (show (0 : ℝ) < z.im from hz).le
  · show -chi k * markArg e c z = -chi k * p.arg z
    rw [markArg_eq hp hs hF hz]

theorem markPath_eq {e : Side} {c y : Curve} {p : Pocket} (hy : Good y) (hp : p.ofChord c)
    (hs : p.side = e) (hF : EqOn (fillChart (markChart e 1 c)) p.chart (closure half))
    (h : Pasted c y e) : markPath e (c, y) = p.branch y :=
  (obs_eq hy hp hF (inside_branch h hp hs)).2

theorem mark_facts {e : Side} {c : Curve} (hc : c ∈ Clear e) :
    DifferentiableOn ℂ (markCoord e c) (points hWin) ∧ InjOn (markCoord e c) (points hWin) ∧
      MapsTo (markCoord e c) (points hWin) (points hWin) ∧
      ContinuousOn (markArg e c) (points hWin) := by
  obtain ⟨p, hp, hs, -, hF⟩ := clear_pocket hc
  obtain ⟨h1, h2, h3, -, h5⟩ := pocket_facts hp
  have key : EqOn (markCoord e c) (localCoord p.chart) QuantumZipper.H := fun z hz =>
    markCoord_eq hF (show (0 : ℝ) < z.im from hz).le
  exact ⟨h1.congr key, h3.congr key.symm, h2.congr key.symm,
    h5.congr fun z hz => markArg_eq hp hs hF hz⟩

/-- The marked chart, extended by the identity on the other curves. -/
def fullCoord (e : Side) (c : Curve) (z : ℂ) : ℂ := if c ∈ Clear e then markCoord e c z else z
def fullArg (k : ℝ) (e : Side) (c : Curve) (z : ℂ) : ℝ :=
  if c ∈ Clear e then -chi k * markArg e c z else 0

theorem fullCoord_eq {e : Side} {c : Curve} (hc : c ∈ Clear e) : fullCoord e c = markCoord e c :=
  funext fun _ => ite_eq_left hc
theorem fullCoord_ne {e : Side} {c : Curve} (hc : c ∉ Clear e) : fullCoord e c = id :=
  funext fun _ => ite_eq_right hc
theorem fullArg_eq {k : ℝ} {e : Side} {c : Curve} (hc : c ∈ Clear e) :
    fullArg k e c = fun z => -chi k * markArg e c z := funext fun _ => ite_eq_left hc
theorem fullArg_ne {k : ℝ} {e : Side} {c : Curve} (hc : c ∉ Clear e) : fullArg k e c = fun _ => 0 :=
  funext fun _ => ite_eq_right hc

theorem meas_mark_coord (e : Side) (z : ℂ) : Measurable fun c => markCoord e c z :=
  measurable_mark_coord e 1 measurable_id measurable_const

theorem meas_mark_arg (e : Side) (z : ℂ) : Measurable fun c => markArg e c z :=
  measurable_mark_arg e 1 measurable_id measurable_const

section Meas

attribute [local irreducible] markCoord markArg pullAdd

theorem meas_fullCoord (e : Side) (z : ℂ) : Measurable fun c => fullCoord e c z := by
  unfold fullCoord
  exact Measurable.ite (p := fun c => c ∈ Clear e) (measurableSet_clear e) (meas_mark_coord e z)
    measurable_const

theorem meas_fullArg (k : ℝ) (e : Side) (z : ℂ) : Measurable fun c => fullArg k e c z := by
  unfold fullArg
  exact Measurable.ite (p := fun c => c ∈ Clear e) (measurableSet_clear e)
    ((meas_mark_arg e z).const_mul _) measurable_const

theorem full_facts (k : ℝ) (e : Side) (c : Curve) :
    DifferentiableOn ℂ (fullCoord e c) (points hWin) ∧ InjOn (fullCoord e c) (points hWin) ∧
      MapsTo (fullCoord e c) (points hWin) (points hWin) ∧
      ContinuousOn (fullArg k e c) (points hWin) := by
  by_cases hc : c ∈ Clear e
  · rw [fullCoord_eq hc, fullArg_eq hc]
    have h := mark_facts hc
    exact ⟨h.1, h.2.1, h.2.2.1, continuousOn_const.mul h.2.2.2⟩
  · rw [fullCoord_ne hc, fullArg_ne hc]
    exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _, continuousOn_const⟩

theorem measurable_fullField (k : ℝ) (e : Side) : Measurable fun p : HField × Curve =>
    pullAdd hWin (fullCoord e p.2) (fullArg k e p.2) p.1 :=
  N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (fullCoord e) (fullArg k e)
    (fun c => (full_facts k e c).1) (fun c => (full_facts k e c).2.1)
    (fun c => (full_facts k e c).2.2.1) (fun z _ => meas_fullCoord e z)
    (fun c => (full_facts k e c).2.2.2) (fun z _ => meas_fullArg k e z)

theorem exists_markField (k : ℝ) (e : Side) :
    ∃ Φ : Curve × HField → HField, Measurable Φ ∧
      ∀ c ∈ Clear e, ∀ h, Φ (c, h) = markField k e (c, h) := by
  refine ⟨(fun p : HField × Curve => pullAdd hWin (fullCoord e p.2) (fullArg k e p.2) p.1) ∘
    Prod.swap, (measurable_fullField k e).comp measurable_swap, fun c hc h => ?_⟩
  unfold markField
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  rw [fullCoord_eq hc, fullArg_eq hc]

end Meas

theorem one_cum_self {s : Side} {m r : ℝ} (hr : 0 ≤ r) : (Word.one s 0 m).cum s r = m := by
  rw [N14_1.cum_list']
  cases s <;> simp [Word.one, Word.atSide, Side.select, hr]

theorem one_cum_opp {s : Side} {m r : ℝ} : (Word.one s 0 m).cum s.opp r = 0 := by
  rw [N14_1.cum_list']
  cases s <;> simp [Word.one, Word.atSide, Side.select, Side.opp]

theorem one_legal {s : Side} {m : ℝ} (hm : -2 < m) : (Word.one s 0 m).legal := by
  refine ⟨(N4_6.ready_one s hm).1, fun t r hr => ?_⟩
  rcases N6_5Fin.side_or t s with rfl | rfl
  · rwa [one_cum_self hr]
  · rw [one_cum_opp]; norm_num

/-- A flat reading is the word with one weight. -/
theorem read_one {k m : ℝ} (hk : ordinary k) (hm : -2 < m) {p : Pocket} {w v : Word}
    (hw : ∀ r, 0 ≤ r → w.cum p.side r = 0) (hv : p.readsWord w v m) :
    paired k v = paired k (Word.one p.side.opp 0 m) := by
  have hc : ∀ s r, 0 ≤ r → v.cum s r = (Word.one p.side.opp 0 m).cum s r := by
    intro s r hr
    rcases N6_5Fin.side_or s p.side with rfl | rfl
    · refine N6_5Fin.cum_eq_of_pos (fun r hr => ?_) hr
      have h1 : p.side.sign * r ∈ p.side.ray := by
        show 0 < p.side.sign * (p.side.sign * r)
        cases p.side <;> simpa [Side.sign] using hr
      have h2 := hv.2.2 _ h1
      have h3 : |p.side.sign * r| = r := by
        cases p.side <;> simp [Side.sign, abs_of_pos hr]
      rw [h3] at h2
      rw [h2, Pocket.read, hw _ (abs_nonneg _)]
      have := one_cum_opp (s := p.side.opp) (m := m) (r := r)
      rw [N5_3Fin.opp_opp] at this
      exact this.symm
    · rw [hv.2.1 r hr, one_cum_self hr]
  have hl := one_legal (s := p.side.opp) hm
  exact paired_eq_of_cum hk ⟨hv.1, fun s r hr => (hc s r hr).symm ▸ hl.2 s r hr⟩ hl hc

/-- **The second line in the pocket of the first.** -/
theorem pocket_pair {k m : ℝ} (hk : ordinary k) (hm : -2 < m) {e : Side} {w : Word}
    (hw : ∀ r, 0 ≤ r → w.cum e r = 0) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → Curve} {F : Ω → HField}
    (hC : Conditional P A (fun ω => (B ω, F ω)) (ReadsSecond k e w m))
    (hA : ∀ᵐ ω ∂P, A ω ∈ Clear e) (hB : ∀ᵐ ω ∂P, Good (B ω)) :
    PathOf k (Word.one e.opp 0 m) P (fun ω => markField k e (A ω, F ω))
        (fun ω => markPath e (A ω, B ω)) ∧
      ∀ᵐ ω ∂P, Pasted (A ω) (B ω) e := by
  obtain ⟨K, hG, hR⟩ := hC
  have hAm : AEMeasurable A P := hG.1
  have hBF : AEMeasurable (fun ω => (B ω, F ω)) P := hG.2.1
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_markField k e
  let T : Curve × (Curve × HField) → Curve × HField := fun x =>
    (markPath e (x.1, x.2.1), Φ (x.1, x.2.2))
  have hT : Measurable T :=
    ((measurable_obsBranch e 1).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hΦ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have heq : (fun ω => (markPath e (A ω, B ω), markField k e (A ω, F ω))) =ᵐ[P]
      fun ω => T (A ω, (B ω, F ω)) := by
    filter_upwards [hA] with ω h
    show _ = (markPath e (A ω, B ω), Φ (A ω, F ω))
    rw [hΦe _ h]
  have hTm : AEMeasurable (fun ω => T (A ω, (B ω, F ω))) P := hT.comp_aemeasurable (hAm.prodMk hBF)
  have hR' := ae_of_ae_map hAm hR
  have hBK : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (A ω), Good y.1 :=
    N8_1Fin.given_ae hG (p := fun x => Good x.2.1) hB
  have hfib : ∀ᵐ ω ∂P, ∀ S : Set (Curve × HField), MeasurableSet S →
      ∫⁻ y, (T ⁻¹' S).indicator 1 (A ω, y) ∂K (A ω) = paired k (Word.one e.opp 0 m) S := by
    filter_upwards [hR', hBK, hA] with ω h1 h2 h3 S hS
    obtain ⟨p, hp, hs, -, hF⟩ := clear_pocket h3
    obtain ⟨v, hv, hP, -⟩ := h1.2.1 p hp hs
    have hp1 : AEMeasurable (Prod.fst : Curve × HField → Curve) (K (A ω)) := measurable_fst.aemeasurable
    have h4 : ∀ᵐ y ∂K (A ω), Pasted (A ω) y.1 e := ae_of_ae_map hp1 h1.1.2.1
    have h5 : ∀ᵐ y ∂K (A ω), T (A ω, y) = (p.branch y.1, p.inPocket k y.2) := by
      filter_upwards [h2, h4] with y a1 a2
      show (markPath e (A ω, y.1), Φ (A ω, y.2)) = _
      rw [hΦe _ h3, markField_eq hp hs hF, markPath_eq a1 hp hs hF a2]
    have h6 : (K (A ω)).map (fun y => T (A ω, y)) = paired k (Word.one e.opp 0 m) := by
      rw [Measure.map_congr h5, hP.2]
      subst hs
      exact read_one hk hm hw hv
    have hTA : Measurable fun y => T (A ω, y) := hT.comp measurable_prodMk_left
    rw [← h6, Measure.map_apply hTA hS, ← lintegral_indicator_one (hTA hS)]
    rfl
  refine ⟨⟨hTm.congr heq.symm, ?_⟩, ?_⟩
  · rw [Measure.map_congr heq]
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply_of_aemeasurable hTm hS]
    have h7 := (N8_1Fin.given_lint hG (Λ := (T ⁻¹' S).indicator 1)
      ((measurable_one.indicator (hT hS)).comp_aemeasurable (hAm.prodMk hBF))).2.2
    have h8 : ∫⁻ ω, (T ⁻¹' S).indicator 1 (A ω, (B ω, F ω)) ∂P =
        P ((fun ω => T (A ω, (B ω, F ω))) ⁻¹' S) := by
      have hn : NullMeasurableSet ((fun ω => T (A ω, (B ω, F ω))) ⁻¹' S) P := hTm.nullMeasurableSet_preimage hS
      rw [← lintegral_indicator_one₀ hn]
      rfl
    rw [← h8, ← h7, lintegral_congr_ae (hfib.mono fun ω h => h S hS), lintegral_const, measure_univ,
      mul_one]
  · obtain ⟨L, hL, hKL⟩ := exists_kernel_of_given hG
    have hP1 : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (A ω), Pasted (A ω) y.1 e := by
      filter_upwards [hR'] with ω h1
      exact ae_of_ae_map measurable_fst.aemeasurable h1.1.2.1
    have hRd : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (A ω), (A ω, y.1) ∈ Reads e := by
      filter_upwards [hP1, hA] with ω a1 a2
      filter_upwards [a1] with y hy using reads_of_pasted a2.1 a2.2 hy
    let N : Set (Curve × (Curve × HField)) := {x | (x.1, x.2.1) ∉ Reads e}
    have hN : MeasurableSet N :=
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (measurableSet_reads e)).compl
    have h7 := (N8_1Fin.given_lint hG (Λ := N.indicator 1)
      ((measurable_one.indicator hN).comp_aemeasurable (hAm.prodMk hBF))).2.2
    have h9 : ∫⁻ ω, ∫⁻ y, N.indicator 1 (A ω, y) ∂K (A ω) ∂P = 0 := by
      rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
      filter_upwards [hRd] with ω h
      rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
      filter_upwards [h] with y hy
      exact indicator_of_notMem (fun hh : (A ω, y) ∈ N => hh hy) _
    rw [h9] at h7
    have h10 := (lintegral_eq_zero_iff' ((measurable_one.indicator hN).comp_aemeasurable
      (hAm.prodMk hBF))).1 h7.symm
    filter_upwards [h10] with ω h
    have : (A ω, (B ω, F ω)) ∉ N := fun hh => by
      have h' : N.indicator (1 : Curve × (Curve × HField) → ℝ≥0∞) (A ω, (B ω, F ω)) = 0 := h
      rw [indicator_of_mem hh] at h'
      exact one_ne_zero h'
    exact pasted_of_reads (not_not.1 this)

end IGBlueprint.Lib.N27_4Fin
