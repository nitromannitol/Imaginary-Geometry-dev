import IGBlueprint.Lib.N27_4_CutLaw
import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N27_4RefData
import IGBlueprint.Lib.N21_2Anchor

/-!
# Node 27.4: null events by holding the receiver and cutting the incoming branch

`ae_notMem_of_cuts` reduces a null statement on the reference law to one fixed receiver curve, one
fixed pocket, one rational cut time and one fixed past of the cut. The cut time may depend on the past
in any way: it only has to exist for each sample of the event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- Read an almost sure property of the pair in the fibers. -/
theorem ae_ae_pair_of_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {A : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P A G K) {E : Set (X × Y)} (hE : MeasurableSet E)
    (hAG : ∀ᵐ ω ∂P, (A ω, G ω) ∈ E) : ∀ᵐ c ∂P.map A, ∀ᵐ y ∂K c, (c, y) ∈ E := by
  obtain ⟨κ, hκ, hκK, hprod⟩ := N1_1.map_pair_eq_compProd h
  haveI := hκ
  have h1 : ∀ᵐ z ∂P.map (fun ω => (A ω, G ω)), z ∈ E :=
    (ae_map_iff (h.1.prodMk h.2.1) hE).2 hAG
  rw [hprod] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1, hκK] with c hc hk
  rw [← hk]
  exact hc

/-- The held curve of the reference pair. -/
def heldCurve (k d : ℝ) (e : Side) (h : HField) : Curve :=
  e.select (graphPath k (refWordR k d) (shift h (-d))) (graphPath k (refWordL k d) h)

/-- The incoming curve of the reference pair. -/
def incCurve (k d : ℝ) (e : Side) (h : HField) : Curve :=
  e.select (graphPath k (refWordL k d) h) (graphPath k (refWordR k d) (shift h (-d)))

/-- The field that drives the incoming curve. -/
def incField (d : ℝ) (e : Side) (h : HField) : HField := e.select h (shift h (-d))

/-- The reference field from the field of the incoming curve. -/
def unIncField (d : ℝ) (e : Side) (h : HField) : HField := e.select h (shift h d)

theorem unIncField_incField (d : ℝ) (e : Side) (h : HField) :
    unIncField d e (incField d e h) = h := by
  cases e
  · rfl
  · change shift (shift h (-d)) d = h
    rw [N21_2.shift_shift_window, neg_add_cancel, N21_2.shift_zero_window]

theorem incField_unIncField (d : ℝ) (e : Side) (h : HField) :
    incField d e (unIncField d e h) = h := by
  cases e
  · rfl
  · change shift (shift h d) (-d) = h
    rw [N21_2.shift_shift_window, add_neg_cancel, N21_2.shift_zero_window]

theorem measurable_unIncField (d : ℝ) (e : Side) : Measurable (unIncField d e) := by
  cases e
  · exact measurable_id
  · exact N21_2.measurable_shift_eval.comp (measurable_const.prodMk measurable_id)

/-- The stage and the field of the incoming branch in the pocket `p`. -/
def heldPair (k d : ℝ) (e : Side) (p : Pocket) (h : HField) : Stage × HField :=
  (pocketStage k (d / lam k - 2) e p (incField d e h), p.inPocket k (incField d e h))

/-- The sample has the held curve `c`, and its incoming curve is read in the pocket `p` of `c`. -/
structure HeldAt (k d : ℝ) (e : Side) (c : Curve) (p : Pocket) (h : HField) : Prop where
  held : heldCurve k d e h = c
  branch : (heldPair k d e p h).1.path = p.branch (incCurve k d e h)
  pasted : Pasted c (incCurve k d e h) e
  gen : (heldPair k d e p h).1.generated
  cont : Continuous (heldPair k d e p h).1.W
  zero : (heldPair k d e p h).1.W 0 = 0
  life : (heldPair k d e p h).1.life = ⊤
  simple : N2_8.SimpleStage (heldPair k d e p h).1
  path_simple : (heldPair k d e p h).1.path.Simple
  path_chord : halfChord (heldPair k d e p h).1.path
  sle : ∃ β : ℝ≥0 → ℝ, IsIntegratedSLEPath k (Word.one e.opp 0 (d / lam k - 2)).xL
    (Word.one e.opp 0 (d / lam k - 2)).xR (Word.one e.opp 0 (d / lam k - 2)).ρL
    (Word.one e.opp 0 (d / lam k - 2)).ρR (heldPair k d e p h).1.W
    (fun i => (heldPair k d e p h).1.toDrive.left (Word.one e.opp 0 (d / lam k - 2)) i)
    (fun i => (heldPair k d e p h).1.toDrive.right (Word.one e.opp 0 (d / lam k - 2)) i) β
    (heldPair k d e p h).1.life

/-- The pocket `p` is the whole side `e` of the simple chord `c`. -/
structure SinglePocket (e : Side) (c : Curve) (p : Pocket) : Prop where
  simple : c.Simple
  chord : halfChord c
  inner : MapsTo c.run (Ioo 0 1) half
  of : p.ofChord c
  side : p.side = e
  first : p.first = 0
  last : p.last = 1

theorem held_conditional {k d : ℝ} (hk : flowing k) (hd : 0 < d) (e : Side) :
    Conditional ((refWordL k d).field k) (heldCurve k d e)
      (fun h => (incCurve k d e h, incField d e h))
      (ReadsSecond k e (e.select (refWordL k d) (refWordR k d)) (d / lam k - 2)) := by
  obtain ⟨hP, -, -, hL_path, hR_path⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure ((refWordL k d).field k) := hP
  have h53 := n5_3 ((refWordL k d).field k) hP k d ⟨hk.1, hk.2.le⟩ hd (refWordL k d) (refWordR k d)
    (refWordL_legal hk hd) (refWordR_legal hk hd) (refWord_diffBy (d := d) hk)
    (fun hk4 => (hk.2.ne hk4).elim) id (graphPath k (refWordL k d))
    (fun g => graphPath k (refWordR k d) (shift g (-d))) hL_path hR_path
  cases e
  · exact h53.2
  · exact h53.1

/-- The path of a coupled stage with a legal word is a simple chord. -/
theorem ae_coupled_path_chord {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) :
    ∀ᵐ q ∂coupled k w, q.1.path.Simple ∧ halfChord q.1.path := by
  have h1 : ∀ᵐ c ∂chordal k w, c.Simple ∧ halfChord c :=
    (ae_noRealInterval_chordal hk hw .left).mono fun c hc => ⟨hc.1, hc.2.1⟩
  have h2 : ∀ᵐ a ∂stageLaw k w, a.path.Simple ∧ halfChord a.path :=
    ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw.1) h1
  rw [← N15_6.coupled_fst hk.1 hw.1] at h2
  exact ae_of_ae_map measurable_fst.aemeasurable h2

theorem refWord_cum_opp (k d : ℝ) (e : Side) :
    ∀ x ∈ e.ray, (e.select (refWordL k d) (refWordR k d)).cum e |x| = 0 := by
  intro x _
  cases e <;> (rw [N14_1.cum_list']; simp [refWordL, refWordR, Word.one, Word.atSide, Side.select])

theorem ae_notMem_of_cuts {k d : ℝ} (hk : flowing k) (hd : 0 < d) (e : Side) {N : Set HField}
    (hN : NullMeasurableSet N ((refWordL k d).field k)) {Good : HField → Prop}
    (hGood : ∀ᵐ h ∂(refWordL k d).field k, Good h) {ok : Curve → Pocket → ℚ → HField → Prop}
    (hcover : ∀ (c : Curve) (p : Pocket), SinglePocket e c p → ∀ h ∈ N, Good h →
      HeldAt k d e c p h → ∃ r : ℚ, 0 < r ∧ ok c p r h)
    (hbad : ∀ (c : Curve) (p : Pocket), SinglePocket e c p → ∀ r : ℚ, 0 < r → ∀ h₀ ∈ N, Good h₀ →
      HeldAt k d e c p h₀ → ok c p r h₀ → ∃ Bad : Set (Curve × HField),
        paired k (Word.one e.opp (cutPos e.opp (d / lam k - 2) (heldPair k d e p h₀).1
          (r : ℝ).toNNReal) (d / lam k - 2)) Bad = 0 ∧
        ∀ h ∈ N, Good h → HeldAt k d e c p h →
          cutPast e.opp (d / lam k - 2) (r : ℝ).toNNReal (heldPair k d e p h) =
            cutPast e.opp (d / lam k - 2) (r : ℝ).toNNReal (heldPair k d e p h₀) →
          cutFuture k (r : ℝ).toNNReal (heldPair k d e p h) ∈ Bad) :
    ∀ᵐ h ∂(refWordL k d).field k, h ∉ N := by
  set P : Measure HField := (refWordL k d).field k with hPdef
  obtain ⟨hP, -, -, -, -⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P := hP
  obtain ⟨-, -, -, -, hL_int, hR_int⟩ := refPair_ae_facts hk hd
  obtain ⟨K, hG, hK⟩ := held_conditional hk hd e
  let G : HField → Curve × HField := fun h => (incCurve k d e h, incField d e h)
  let back : Curve × HField → HField := fun y => unIncField d e y.2
  have hback : Measurable back := (measurable_unIncField d e).comp measurable_snd
  have hbG : ∀ h, back (G h) = h := fun h => unIncField_incField d e h
  -- The held curve is a simple chord in the open half plane.
  have hcurve : ∀ᵐ h ∂P, (heldCurve k d e h).Simple ∧ halfChord (heldCurve k d e h) ∧
      MapsTo (heldCurve k d e h).run (Ioo 0 1) half := by
    cases e
    · exact hR_int
    · exact hL_int
  have hcurve' : ∀ᵐ c ∂P.map (heldCurve k d e), c.Simple ∧ halfChord c ∧
      MapsTo c.run (Ioo 0 1) half := by
    let E : Set (Curve × (Curve × HField)) := {z | z.1 = hG.1.mk _ (back z.2)}
    have hE : MeasurableSet E :=
      measurableSet_eq_fun measurable_fst (hG.1.measurable_mk.comp (hback.comp measurable_snd))
    have h1 := ae_ae_pair_of_given hG hE (hG.1.ae_eq_mk.mono fun h hh => by
      change heldCurve k d e h = hG.1.mk _ (back (G h))
      rw [hbG]
      exact hh)
    have h2 := ae_ae_of_given hG (Q := fun y => heldCurve k d e (back y) = hG.1.mk _ (back y))
      (hG.1.ae_eq_mk.mono fun h hh => by
        change heldCurve k d e (back (G h)) = hG.1.mk _ (back (G h))
        rw [hbG]
        exact hh)
    have h3 := ae_ae_of_given hG (Q := fun y => (heldCurve k d e (back y)).Simple ∧
      halfChord (heldCurve k d e (back y)) ∧ MapsTo (heldCurve k d e (back y)).run (Ioo 0 1) half)
      (hcurve.mono fun h hh => by
        change (heldCurve k d e (back (G h))).Simple ∧ halfChord (heldCurve k d e (back (G h))) ∧
          MapsTo (heldCurve k d e (back (G h))).run (Ioo 0 1) half
        rw [hbG]
        exact hh)
    filter_upwards [h1, h2, h3, hG.2.2.2.1] with c e1 e2 e3 hKc
    haveI := hKc
    obtain ⟨y, f1, f2, f3⟩ := (e1.and (e2.and e3)).exists
    have f4 : heldCurve k d e (back y) = c := f2.trans (Eq.symm f1)
    rw [f4] at f3
    exact f3
  -- The null-measurable event in the fibers.
  have hNN : ∀ᵐ h ∂P, h ∈ toMeasurable P N ↔ h ∈ N :=
    hN.toMeasurable_ae_eq.mono fun h hh => iff_of_eq hh
  refine ae_notMem_of_fibers hG hback hbG hN ?_
  let E : Set (Curve × (Curve × HField)) := {z | z.1 = hG.1.mk _ (back z.2)}
  have hE : MeasurableSet E :=
    measurableSet_eq_fun measurable_fst (hG.1.measurable_mk.comp (hback.comp measurable_snd))
  have h1 := ae_ae_pair_of_given hG hE (hG.1.ae_eq_mk.mono fun h hh => by
    change heldCurve k d e h = hG.1.mk _ (back (G h))
    rw [hbG]
    exact hh)
  have h2 := ae_ae_of_given hG (Q := fun y => heldCurve k d e (back y) = hG.1.mk _ (back y) ∧
      Good (back y) ∧ (back y ∈ toMeasurable P N ↔ back y ∈ N) ∧ incCurve k d e (back y) = y.1 ∧
      incField d e (back y) = y.2) (by
    filter_upwards [hG.1.ae_eq_mk, hGood, hNN] with h e1 e2 e3
    change heldCurve k d e (back (G h)) = hG.1.mk _ (back (G h)) ∧ Good (back (G h)) ∧
      (back (G h) ∈ toMeasurable P N ↔ back (G h) ∈ N) ∧
      incCurve k d e (back (G h)) = incCurve k d e h ∧ incField d e (back (G h)) = incField d e h
    rw [hbG]
    exact ⟨e1, e2, e3, rfl, rfl⟩)
  filter_upwards [h1, h2, hcurve', hG.2.2.2.1, hK] with c e1 e2 hc hKc hR
  haveI := hKc
  obtain ⟨p, hof, hside, h0, hlast, hQ, hbr, hpast⟩ :=
    exists_pocket_law hk hd (refWord_cum_opp k d e) hc.1 hc.2.1 hc.2.2 hR
  have hsp : SinglePocket e c p := ⟨hc.1, hc.2.1, hc.2.2, hof, hside, h0, hlast⟩
  have hgood := ae_pocketStage_good hk hd (h := fun y : Curve × HField => y.2) hQ
  have hb : -2 < d / lam k - 2 := by linarith [div_pos hd (N4_3.lam_pos hk.1)]
  have hleg : (Word.one e.opp 0 (d / lam k - 2)).legal :=
    N23_1.legal_one_of_side (s := e.opp) (x := 0) (Or.inl rfl) hb
  have hbank := N4_6BankSample.ae_bank_stage ⟨hk.1, hk.2.le⟩ (N5_2.ready_of_legal hleg)
  rw [← hQ.2] at hbank
  have hbank' := ae_of_ae_map hQ.1 hbank
  have hchord := ae_coupled_path_chord hk hleg
  rw [← hQ.2] at hchord
  have hchord' := ae_of_ae_map hQ.1 hchord
  have hpast' : ∀ᵐ y ∂K c, Pasted c y.1 e := ae_of_ae_map measurable_fst.aemeasurable hpast
  have hheld : ∀ᵐ y ∂K c, HeldAt k d e c p (back y) := by
    filter_upwards [e1, e2, hbr, hgood, hpast', hbank', hchord'] with y f1 f2 f3 f4 f5 f6 f7
    have g1 : heldCurve k d e (back y) = c := f2.1.trans (Eq.symm f1)
    refine ⟨g1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold heldPair
      rw [f2.2.2.2.1, f2.2.2.2.2]
      exact f3
    · rw [f2.2.2.2.1]
      exact f5
    all_goals unfold heldPair; rw [f2.2.2.2.2]
    · exact f4.1
    · exact f4.2.1
    · exact f4.2.2.1
    · exact f4.2.2.2
    · exact f6.2.2.2.2.1
    · exact f7.1
    · exact f7.2
    · exact f6.2.2.2.2.2
  let Nc : Set (Curve × HField) := {y | back y ∈ N ∧ Good (back y) ∧ HeldAt k d e c p (back y)}
  have hNc : NullMeasurableSet Nc (K c) := by
    refine (hback (measurableSet_toMeasurable P N)).nullMeasurableSet.congr ?_
    filter_upwards [e2, hheld] with y f1 f2
    refine propext ⟨fun h => ⟨f1.2.2.1.1 h, f1.2.1, f2⟩, fun h => f1.2.2.1.2 h.1⟩
  have hlife := ae_coupled_stage ⟨hk.1, hk.2.le⟩ hleg
  have hpair : ∀ y : Curve × HField,
      heldPair k d e p (back y) = pocketPair k (d / lam k - 2) e p y := fun y => by
    unfold heldPair pocketPair
    rw [show incField d e (back y) = y.2 from incField_unIncField d e y.2]
  have hcuts : ∀ r : ℚ, 0 < r → ∀ᵐ y ∂K c, y ∈ Nc →
      ¬∃ h₀ ∈ N, Good h₀ ∧ HeldAt k d e c p h₀ ∧ ok c p r h₀ ∧
        cutPast e.opp (d / lam k - 2) (r : ℝ).toNNReal (heldPair k d e p h₀) =
          cutPast e.opp (d / lam k - 2) (r : ℝ).toNNReal
            (pocketPair k (d / lam k - 2) e p y) := by
    intro r hr
    have hr' : 0 < (r : ℝ).toNNReal := Real.toNNReal_pos.2 (by exact_mod_cast hr)
    refine ae_not_of_cut hk.1 (p := p) (μ := K c) hQ hr'
      (hlife.mono fun q hq => by rw [hq.2.2.2]; exact ENNReal.coe_lt_top) hNc
      (Γ := fun x => ∃ h₀ ∈ N, Good h₀ ∧ HeldAt k d e c p h₀ ∧ ok c p r h₀ ∧
        cutPast e.opp (d / lam k - 2) (r : ℝ).toNNReal (heldPair k d e p h₀) = x) ?_
    rintro x ⟨h₀, hN₀, hg₀, hh₀, ho₀, rfl⟩
    obtain ⟨Bad, hB0, hB⟩ := hbad c p hsp r hr h₀ hN₀ hg₀ hh₀ ho₀
    refine ⟨Bad, hB0, fun y hy hxy => ?_⟩
    rw [← hpair y] at hxy ⊢
    exact hB (back y) hy.1 hy.2.1 hy.2.2 hxy
  have hall : ∀ᵐ y ∂K c, ∀ r : ℚ, 0 < r → y ∈ Nc →
      ¬∃ h₀ ∈ N, Good h₀ ∧ HeldAt k d e c p h₀ ∧ ok c p r h₀ ∧
        cutPast e.opp (d / lam k - 2) (r : ℝ).toNNReal (heldPair k d e p h₀) =
          cutPast e.opp (d / lam k - 2) (r : ℝ).toNNReal
            (pocketPair k (d / lam k - 2) e p y) := by
    refine ae_all_iff.2 fun r => ?_
    by_cases hr : 0 < r
    · exact (hcuts r hr).mono fun y hy _ => hy
    · exact ae_of_all _ fun y h => absurd h hr
  filter_upwards [hall, e2, hheld] with y f1 f2 f3 hyN
  obtain ⟨r, hr, hok⟩ := hcover c p hsp (back y) hyN f2.2.1 f3
  exact f1 r hr ⟨hyN, f2.2.1, f3⟩ ⟨back y, hyN, f2.2.1, f3, hok, by rw [hpair y]⟩

end IGBlueprint.Lib.N27_4
