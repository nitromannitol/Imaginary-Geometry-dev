import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N42_1FinNull
import IGBlueprint.Lib.N4_6TipClass

/-!
# Node 40.1: strands of ready words avoid the marks

* `ae_off`: almost no strand of a ready word meets a nonzero mark before its lifetime.
* `nullMeasurableSet_ok`: regular strands which avoid the marks form a null-measurable set
  (the first conditions are treated as in `N42_1FinNull`).
* `Fresh.ae_of`: an almost sure property of the strands of fixed words holds for random words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N30_2Rec
open InteractingSLE.MartChar.RealFlow

/-- Regular, alive, and off the nonzero marks. -/
structure Ok (v : Word) (a : Stage) : Prop where
  reg : Reg v a
  pos : 0 < a.life
  off : ∀ s i, i < (v.atSide s).length → (entry (v.atSide s) i).1 ≠ 0 →
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.η t ≠ (((entry (v.atSide s) i).1 : ℝ) : ℂ)

section Null

variable {Ω : Type} [MeasurableSpace Ω] {V : Ω → Word} {X : Ω → Stage}

theorem nullMeasurableSet_ok [StandardBorelSpace Ω] (P : Measure Ω) [SFinite P]
    (hV : Measurable V) (hX : Measurable X) :
    NullMeasurableSet {ω | (V ω).ordered ∧ Ok (V ω) (X ω)} P := by
  set Y := contVer X with hY
  have hYm : Measurable Y := measurable_contVer hX
  have hYc : ∀ ω, Cont (Y ω) := contVer_cont X
  have hlen : ∀ s : Side, Measurable fun ω => ((V ω).atSide s).length := fun s =>
    measurable_length.comp (measurable_atSide hV s)
  have hent : ∀ (s : Side) (i : ℕ), Measurable fun ω => (entry ((V ω).atSide s) i).1 := fun s i =>
    measurable_fst.comp (measurable_getD (measurable_atSide hV s) i)
  have hYf : Measurable fun q : Ω × ℝ≥0 => Y q.1 := hYm.comp measurable_fst
  have hcf : ∀ q : Ω × ℝ≥0, Cont (Y q.1) := fun q => hYc q.1
  have hVf : Measurable fun q : Ω × ℝ≥0 => V q.1 := hV.comp measurable_fst
  have hlf : Measurable fun q : Ω × ℝ≥0 => (Y q.1).life := meas_life hYf
  have hLf : Measurable fun q : Ω × ℝ≥0 => (Y q.1).life.toNNReal := ENNReal.measurable_toNNReal.comp hlf
  have hcoe : Measurable fun q : Ω × ℝ≥0 => (q.2 : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp measurable_snd
  have hge : MeasurableSet {q : Ω × ℝ≥0 | (Y q.1).life ≤ (q.2 : ℝ≥0∞)} := measurableSet_le hlf hcoe
  have hlt : MeasurableSet {q : Ω × ℝ≥0 | (q.2 : ℝ≥0∞) < (Y q.1).life} := measurableSet_lt hcoe hlf
  -- the conditions
  have c0 : NullMeasurableSet {ω | (V ω).ordered ∧ X ω ∈ N4_6Gen.Gen} P :=
    ((measurableSet_ordered hV).inter (hX N4_6Gen.measurableSet_gen)).nullMeasurableSet
  have hside : ∀ {p : Side → Ω → Prop}, (∀ s, NullMeasurableSet {ω | p s ω} P) →
      NullMeasurableSet {ω | ∀ s, p s ω} P := fun {p} h => by
    convert (h .left).inter (h .right) using 1
    ext ω
    exact ⟨fun h => ⟨h _, h _⟩, fun h s => by cases s; exacts [h.1, h.2]⟩
  have hnat : ∀ {p : ℕ → Ω → Prop}, (∀ i, NullMeasurableSet {ω | p i ω} P) →
      NullMeasurableSet {ω | ∀ i, p i ω} P := fun {p} h => by
    simp only [ofPred_forall]
    exact NullMeasurableSet.iInter h
  have c1 : NullMeasurableSet {ω | ∀ s i, ((V ω).atSide s).length ≤ i → ∀ t, (Y ω).V s i t = 0} P := by
    refine hside fun s => hnat fun i => ?_
    have h1 : NullMeasurableSet {ω | ∀ t, (Y ω).V s i t = 0} P :=
      null_forall P (p := fun ω t => (Y ω).V s i t = 0)
        (measurableSet_eq_fun (meas_V_at hYf hcf measurable_snd s i) measurable_const)
    exact ((measurableSet_le (hlen s) measurable_const).nullMeasurableSet.compl.union h1).congr
      (Eventually.of_forall fun ω => propext (by
        show (¬ _ ∨ _) ↔ (_ → _)
        exact imp_iff_not_or.symm))
  have c2 : NullMeasurableSet {ω | ∀ t : ℝ≥0, (Y ω).life ≤ t → (Y ω).W t = (Y ω).W (Y ω).life.toNNReal} P :=
    null_forall P (p := fun ω t => (Y ω).life ≤ t → (Y ω).W t = (Y ω).W (Y ω).life.toNNReal)
      (hge.imp (measurableSet_eq_fun (meas_W_at hYf hcf measurable_snd) (meas_W_at hYf hcf hLf)))
  have c3 : NullMeasurableSet {ω | ∀ s i, ∀ t : ℝ≥0, (Y ω).life ≤ t →
      (Y ω).V s i t = (Y ω).V s i (Y ω).life.toNNReal} P := by
    refine hside fun s => hnat fun i => ?_
    exact null_forall P (p := fun ω t => (Y ω).life ≤ t → (Y ω).V s i t = (Y ω).V s i (Y ω).life.toNNReal)
      (hge.imp (measurableSet_eq_fun (meas_V_at hYf hcf measurable_snd s i) (meas_V_at hYf hcf hLf s i)))
  have hr : ∀ (sg : ℝ) {x : Ω × ℝ≥0 → ℝ}, Measurable x → Measurable fun q : Ω × ℝ≥0 =>
      rightImg (fun r : ℝ => sg * (Y q.1).W r.toNNReal) (x q) q.2 := fun sg x hx =>
    InteractingSLE.Theorem14.GW2Nv.measurable_rightImg_at (W := fun t (q : Ω × ℝ≥0) => sg * (Y q.1).W t)
      (fun t => (meas_W hYf t).const_mul sg) (fun q => (hcf q).1.1.const_mul sg |>.comp continuous_id) hx
      measurable_snd
  have c4 : NullMeasurableSet {ω | ∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (Y ω).life → i < (V ω).left.length →
        (Y ω).V .left i t = -rightImg (fun r : ℝ => -(Y ω).W r.toNNReal) (-(entry (V ω).left i).1) t} P := by
    refine hnat fun i => ?_
    refine null_forall P (p := fun ω t => (t : ℝ≥0∞) < (Y ω).life → i < (V ω).left.length →
        (Y ω).V .left i t = -rightImg (fun r : ℝ => -(Y ω).W r.toNNReal) (-(entry (V ω).left i).1) t)
      (hlt.imp (MeasurableSet.imp (measurableSet_lt measurable_const ((hlen .left).comp measurable_fst))
        (measurableSet_eq_fun (meas_V_at hYf hcf measurable_snd .left i) ?_)))
    have h1 := hr (-1) ((hent .left i).comp measurable_fst).neg
    simp only [neg_one_mul] at h1
    exact h1.neg
  have c5 : NullMeasurableSet {ω | ∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (Y ω).life → i < (V ω).right.length →
        (Y ω).V .right i t = rightImg (fun r : ℝ => (Y ω).W r.toNNReal) (entry (V ω).right i).1 t} P := by
    refine hnat fun i => ?_
    refine null_forall P (p := fun ω t => (t : ℝ≥0∞) < (Y ω).life → i < (V ω).right.length →
        (Y ω).V .right i t = rightImg (fun r : ℝ => (Y ω).W r.toNNReal) (entry (V ω).right i).1 t)
      (hlt.imp (MeasurableSet.imp (measurableSet_lt measurable_const ((hlen .right).comp measurable_fst))
        (measurableSet_eq_fun (meas_V_at hYf hcf measurable_snd .right i) ?_)))
    have h1 := hr 1 ((hent .right i).comp measurable_fst)
    simp only [one_mul] at h1
    exact h1
  have c6 : NullMeasurableSet {ω | N2_8Transfer.InjCond (Y ω) ∧ 0 < (Y ω).life} P :=
    ((measurableSet_setOfPred.2 (N2_8Transfer.measurable_injCond.comp hYm)).inter
      (measurableSet_lt measurable_const (meas_life hYm))).nullMeasurableSet
  have hη : Measurable fun q : Ω × ℝ≥0 => (Y q.1).η q.2 := meas_eta_at hYf hcf measurable_snd
  have hre : Measurable fun q : Ω × ℝ≥0 => ((Y q.1).η q.2).re := Complex.measurable_re.comp hη
  have hη : Measurable fun q : Ω × ℝ≥0 => (Y q.1).η q.2 := meas_eta_at hYf hcf measurable_snd
  have c7 : NullMeasurableSet {ω | ∀ s i, i < ((V ω).atSide s).length → (entry ((V ω).atSide s) i).1 ≠ 0 →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < (Y ω).life → (Y ω).η t ≠ (((entry ((V ω).atSide s) i).1 : ℝ) : ℂ)} P := by
    refine hside fun s => hnat fun i => ?_
    have h1 : NullMeasurableSet {ω | ∀ t : ℝ≥0, (t : ℝ≥0∞) < (Y ω).life →
        (Y ω).η t ≠ (((entry ((V ω).atSide s) i).1 : ℝ) : ℂ)} P :=
      null_forall P (p := fun ω t => (t : ℝ≥0∞) < (Y ω).life →
        (Y ω).η t ≠ (((entry ((V ω).atSide s) i).1 : ℝ) : ℂ))
        (hlt.imp (measurableSet_eq_fun hη
          (Complex.measurable_ofReal.comp ((hent s i).comp measurable_fst))).compl)
    have h2 : NullMeasurableSet {ω | i < ((V ω).atSide s).length} P :=
      (measurableSet_lt measurable_const (hlen s)).nullMeasurableSet
    have h3 : NullMeasurableSet {ω | (entry ((V ω).atSide s) i).1 ≠ 0} P :=
      (measurableSet_eq_fun (hent s i) measurable_const).compl.nullMeasurableSet
    refine (h2.compl.union (h3.compl.union h1)).congr (Eventually.of_forall fun ω => propext ?_)
    show (¬ _ ∨ (¬ _ ∨ _)) ↔ (_ → _ → _)
    rw [← imp_iff_not_or, ← imp_iff_not_or]
    rfl
  convert c0.inter (c1.inter (c2.inter (c3.inter (c4.inter (c5.inter (c6.inter c7)))))) using 1
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨ho, h⟩
    have hg : X ω ∈ N4_6Gen.Gen := N4_6Gen.mem_gen_of_regular (w := V ω) (regular_of h.reg h.pos)
    have hXY : Y ω = X ω := ite_eq_left hg
    rw [hXY]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (reg_iff ho hg).1 ⟨h.reg, h.pos⟩
    exact ⟨⟨ho, hg⟩, h1, h2, h3, h4, h5, ⟨h6, h7⟩, h.off⟩
  · rintro ⟨⟨ho, hg⟩, h1, h2, h3, h4, h5, ⟨h6, h7⟩, h8⟩
    have hXY : Y ω = X ω := ite_eq_left hg
    rw [hXY] at h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨h9, h10⟩ := (reg_iff ho hg).2 ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨ho, h9, h10, h8⟩

end Null

/-! ### Fixed words -/

theorem ray_of_ordered {w : Word} (hw : w.ordered) {s : Side} {m : ℝ × ℝ} (hm : m ∈ w.atSide s)
    (h0 : m.1 ≠ 0) : m.1 ∈ s.ray := by
  have h := (N7_1K.ordered_iff _).1 hw
  cases s
  · have h1 := h.1.2 _ hm
    show 0 < -1 * m.1
    have : m.1 < 0 := lt_of_le_of_ne h1 h0
    linarith
  · have h1 := h.2.2 _ hm
    show 0 < 1 * m.1
    have : 0 < m.1 := lt_of_le_of_ne h1 (Ne.symm h0)
    linarith

/-- On a run, a mark with a small reading is not met before the lifetime. -/
theorem runs_off {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hc : w.cum s |x| ≤ crit k) {e : Experiment} {X : e.space → Stage} (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → (X ω).η t ≠ (x : ℂ) := by
  have hinj := N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hR
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hae, hinj, hE.2.2.2.2] with ω hω hi hp t ht he
  have hW : Continuous (X ω).W := hω.1.1
  have h0 : (X ω).W 0 = 0 := hp.1
  have hx0 : x ≠ 0 := fun h => by rw [h] at hx; exact absurd hx (by cases s <;> simp [Side.ray])
  have ht0 : 0 < t := pos_iff_ne_zero.2 fun h => by
    rw [h, hω.2.1.1] at he
    exact hx0 (by exact_mod_cast he.symm)
  have him : ((X ω).η t).im = 0 := by rw [he, Complex.ofReal_im]
  obtain ⟨s', hs'⟩ := N2_8.exists_record hω.2.1 hW h0 hi ht0 ht.le him
  have hre : ((X ω).η t).re = x := by rw [he, Complex.ofReal_re]
  have hss : s = s' := by
    have h1 := hs'.2.1
    rw [hre] at h1
    exact side_unique hx h1
  subst hss
  have hready := (ready_iff.1 (_root_.IGBlueprint.Lib.N15_1M.ready_reword_of_path hp ht)).2 s
  have hcum : ((X ω).reword w t).cum s 0 = w.cum s |x| := by
    cases s
    · have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
      rw [N4_6TipClass.cum_left_open]
      show (∑ i : Fin w.left.length, if (X ω).toDrive.left w i t = (X ω).W t then w.ρL i else 0) =
        ∑ i : Fin w.left.length, if |w.xL i| ≤ |x| then w.ρL i else 0
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [N4_6TipClass.left_collision_iff hω.2 hp ht hs' i, hre, abs_of_nonpos (hw.1.2.1 i),
        abs_of_neg hx', neg_le_neg_iff]
    · have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
      rw [N4_6TipClass.cum_right_open]
      show (∑ i : Fin w.right.length, if (X ω).toDrive.right w i t = (X ω).W t then w.ρR i else 0) =
        ∑ i : Fin w.right.length, if |w.xR i| ≤ |x| then w.ρR i else 0
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [N4_6TipClass.right_collision_iff hω.2 hp ht hs' i, hre, abs_of_nonneg (hw.1.2.2.2 i),
        abs_of_pos hx']
  rw [hcum] at hready
  have h2 : crit k < -2 := by have := hk.2; unfold crit; linarith
  linarith

/-- Transfer of a non-visit statement before the lifetime to the stage law. -/
theorem stage_off {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {x : ℝ}
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
      ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → (X ω).η t ≠ (x : ℂ)) :
    ∀ᵐ a ∂stageLaw k w, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.η t ≠ (x : ℂ) := by
  obtain ⟨e, X, hR, hXa, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  have hXm : Measurable X := hR.1
  have key : ∀ T : ℚ, ∀ᵐ a ∂stageLaw k w, ¬ (N2_3.Good a ∧
      (recT (fun _ => ((T : ℝ).toNNReal : ℝ≥0∞)) a).1 ∈ N2_5.badSet x ∧
      ((T : ℝ).toNNReal : ℝ≥0∞) < a.life) := fun T => by
    have hm : MeasurableSet {a : Stage | ¬ (N2_3.Good a ∧
        (recT (fun _ => ((T : ℝ).toNNReal : ℝ≥0∞)) a).1 ∈ N2_5.badSet x ∧
        ((T : ℝ).toNNReal : ℝ≥0∞) < a.life)} :=
      (N2_3.measurableSet_good.inter
        ((measurable_fst.comp (measurable_recT measurable_const) (N2_5.measurableSet_badSet x)).inter
          (measurableSet_lt measurable_const PathMeasurable.measurable_life))).compl
    rw [← hlaw]
    refine (ae_map_iff hXm.aemeasurable hm).2 ?_
    filter_upwards [h e X hR] with ω hω
    rintro ⟨hG, ⟨-, t, ht, he⟩, hT⟩
    rw [recT_life, min_eq_left hT.le] at ht
    have he' : (cutStage (normS (X ω)) (min ((T : ℝ).toNNReal : ℝ≥0∞) (X ω).life)).η t = (x : ℂ) := he
    rw [normS_eq hG, min_eq_left hT.le, cutStage_eta, cutT_of_lt ht] at he'
    exact hω t (ht.trans_lt hT) he'
  filter_upwards [ae_all_iff.2 key, ae_reg hk hw] with a ha hreg t ht he
  have hG := N2_3.good_of_regular (regular_of hreg.1 hreg.2)
  obtain ⟨T, h1, h2⟩ : ∃ T : ℚ, (t : ℝ≥0∞) ≤ ((T : ℝ).toNNReal : ℝ≥0∞) ∧
      ((T : ℝ).toNNReal : ℝ≥0∞) < a.life := by
    obtain ⟨T, -, h3, h4⟩ := ENNReal.lt_iff_exists_rat_btwn.1 ht
    exact ⟨T, h3.le, h4⟩
  refine ha T ⟨hG, ⟨((cont_of_reg hreg.1 hreg.2).cutStage _ |>.2 : Continuous
    (cutStage a (min ((T : ℝ).toNNReal : ℝ≥0∞) a.life)).η) |> fun h => ?_, t, ?_, ?_⟩, h2⟩
  · show Continuous (cutStage (normS a) (min ((T : ℝ).toNNReal : ℝ≥0∞) a.life)).η
    rw [normS_eq hG]; exact h
  · rw [recT_life, min_eq_left h2.le]; exact h1
  · show (cutStage (normS a) (min ((T : ℝ).toNNReal : ℝ≥0∞) a.life)).η t = _
    rw [normS_eq hG, min_eq_left h2.le, cutStage_eta, cutT_of_lt h1, he]

/-- **Almost no strand of a ready word meets a nonzero mark before its lifetime.** -/
theorem ae_off {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, ∀ s, ∀ m ∈ w.atSide s, m.1 ≠ 0 →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.η t ≠ ((m.1 : ℝ) : ℂ) := by
  have key : ∀ s, ∀ᵐ a ∂stageLaw k w, ∀ m ∈ w.atSide s, m.1 ≠ 0 →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.η t ≠ ((m.1 : ℝ) : ℂ) := fun s => by
    have h2 : ∀ m : {m // m ∈ w.atSide s}, ∀ᵐ a ∂stageLaw k w, m.1.1 ≠ 0 →
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.η t ≠ ((m.1.1 : ℝ) : ℂ) := by
      rintro ⟨m, hm⟩
      by_cases h0 : m.1 = 0
      · exact .of_forall fun a h => absurd h0 h
      have hx := ray_of_ordered hw.1 hm h0
      by_cases hc : crit k < w.cum s |m.1|
      · filter_upwards [N4_4.n4_4 k w s m.1 ⟨hk.1, hk.2.le⟩ hw ⟨m.2, hm⟩ hx hc, ae_reg hk hw] with a ha hreg _ t ht he
        have ht0 : 0 < t := pos_iff_ne_zero.2 fun h => by
          rw [h, hreg.1.gen.1.1] at he
          exact h0 (by exact_mod_cast he.symm)
        exact ha t (hreg.1.swallow ht0 ht.le hx he) he
      · exact (stage_off hk hw fun e X hR => runs_off hk hw hx (not_lt.1 hc) hR).mono fun a ha _ => ha
    have : Countable {m // m ∈ w.atSide s} := (List.finite_toSet (w.atSide s)).to_subtype.to_countable
    filter_upwards [ae_all_iff.2 h2] with a ha m hm
    exact ha ⟨m, hm⟩
  filter_upwards [key .left, key .right] with a h1 h2 s
  cases s
  · exact h1
  · exact h2

theorem ae_ok {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) : ∀ᵐ a ∂stageLaw k w, Ok w a := by
  filter_upwards [ae_reg hk hw, ae_off hk hw] with a h1 h2
  exact ⟨h1.1, h1.2, fun s i hi h0 => h2 s _ (mem_iff_entry.2 ⟨i, hi, rfl⟩) h0⟩

/-! ### Random words -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓡 : Type} [MeasurableSpace 𝓡] {Q : Measure Ω}
  [IsFiniteMeasure Q] {k : ℝ} {R : Ω → 𝓡} {v : 𝓡 → Word} {g : Ω → HField}

/-- An almost sure property for fixed words holds for random words. -/
theorem Fresh.ae_of (h : Fresh Q k R v g) {S : Set (𝓡 × HField)}
    (hS : NullMeasurableSet S (Q.map fun ω => (R ω, g ω)))
    (hae : ∀ᵐ ω ∂Q, ∀ᵐ y ∂(v (R ω)).field k, (R ω, y) ∈ S) : ∀ᵐ ω ∂Q, (R ω, g ω) ∈ S := by
  set ν := Q.map fun ω => (R ω, g ω) with hν
  have hRg : AEMeasurable (fun ω => (R ω, g ω)) Q := h.mR.prodMk h.mg
  obtain ⟨t, htS, htm, hte⟩ := hS.exists_measurable_subset_ae_eq
  obtain ⟨u, huS, hum, hue⟩ := hS.exists_measurable_superset_ae_eq
  have h0 : ∀ {A : Set (𝓡 × HField)}, MeasurableSet A →
      ν A = ∫⁻ ω, (v (R ω)).field k {y | (R ω, y) ∈ A} ∂Q := fun {A} hA => by
    have h1 := h.lint (F := A.indicator 1) (measurable_one.indicator hA)
    rw [← lintegral_map' (measurable_one.indicator hA).aemeasurable hRg, lintegral_indicator_one hA] at h1
    rw [h1]
    refine lintegral_congr fun ω => ?_
    have hA' : MeasurableSet {y : HField | (R ω, y) ∈ A} := measurable_prodMk_left hA
    exact lintegral_indicator_one hA'
  have hd : ν (u \ t) = 0 := by
    have h2 : u =ᵐ[ν] t := hue.trans hte.symm
    exact (ae_eq_set.1 h2).1
  have hsec : ∀ {A : Set (𝓡 × HField)}, MeasurableSet A →
      Measurable fun r => (v r).field k {y | (r, y) ∈ A} := fun {A} hA =>
    Kernel.measurable_kernel_prodMk_left (κ := fk k v h.mv) hA
  have hz : ∀ {A : Set (𝓡 × HField)}, MeasurableSet A →
      (ν A = 0 ↔ ∀ᵐ ω ∂Q, (v (R ω)).field k {y | (R ω, y) ∈ A} = 0) := fun {A} hA => by
    have hm : AEMeasurable (fun ω => (v (R ω)).field k {y | (R ω, y) ∈ A}) Q :=
      (hsec hA).comp_aemeasurable h.mR
    rw [h0 hA, lintegral_eq_zero_iff' hm]
    rfl
  rw [hz (hum.diff htm)] at hd
  have ht0 : ν tᶜ = 0 := by
    rw [hz htm.compl]
    filter_upwards [hd, hae] with ω h1 h2
    refine measure_mono_null (t := {y | (R ω, y) ∈ u \ t} ∪ {y | (R ω, y) ∈ S}ᶜ) (fun y hy => ?_)
      (measure_union_null h1 h2)
    by_cases hyS : (R ω, y) ∈ S
    · exact Or.inl ⟨huS hyS, hy⟩
    · exact Or.inr hyS
  have h3 : ∀ᵐ p ∂ν, p ∈ t := ht0
  exact (ae_of_ae_map hRg h3).mono fun ω hω => htS hω

/-- **The strand of a random word is regular and avoids the marks.** -/
theorem Fresh.ae_ok [StandardBorelSpace 𝓡] (h : Fresh Q k R v g) (hk : flowing k)
    (hr : ∀ᵐ ω ∂Q, (v (R ω)).ready) : ∀ᵐ ω ∂Q, Ok (v (R ω)) (sampleStage (k, v (R ω), g ω)) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hV : Measurable fun p : 𝓡 × HField => v p.1 := h.mv.comp measurable_fst
  have h1 := h.ae_of (nullMeasurableSet_ok (Q.map fun ω => (R ω, g ω)) hV (measurable_smp (k := k) h.mv))
    (hr.mono fun ω hω => (ae_sample hk hω (IGBlueprint.Lib.N40_1Fin.ae_ok hk hω)).mono fun y hy => ⟨hω.1, hy⟩)
  exact h1.mono fun ω hω => hω.2

end IGBlueprint.Lib.N40_1Fin
