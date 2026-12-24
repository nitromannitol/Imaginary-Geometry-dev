import IGBlueprint.Lib.N11_4ShhUnq
import IGBlueprint.Lib.N11_4SqeMet

/-! # Node 11.4, the middle of a walk, `BackStep`: the strokes and the walks of the rule are analytic

`ana_cutS`: the clauses `Cut`; `ana_stp`: the strokes in the good environments; `ana_hist`: the walks after `j` strokes. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Env Ref see meas_see Rule wal rdg ded wnd core Sofar)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY meas_resX meas_resY)
open IGBlueprint.Lib.N11_4Sdj (meas_arc)
open IGBlueprint.Lib.N11_4Sgs (meas_way)
open IGBlueprint.Lib.N11_4Sqe (meas_meets meet_iff first_iff meas_miss meas_mid)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- An environment, a path and a stroke. -/
abbrev Pth : Type := (Env × Curve) × Curve

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ}

/-! ### The clauses of a stroke -/

theorem m_way : Measurable fun p : Pth => way p.1.1.2 p.1.2 := meas_way.comp measurable_fst
theorem m_join : Measurable fun p : Pth => p.1.2.join p.2 := CurveMeas.measurable_join.comp (measurable_fst.snd.prodMk measurable_snd)
theorem m_wayj : Measurable fun p : Pth => way p.1.1.2 (p.1.2.join p.2) :=
  meas_way.comp (f := fun p : Pth => (p.1.1, p.1.2.join p.2)) (measurable_fst.fst.prodMk m_join)
theorem m_x : Measurable fun p : Pth => resX p.1.1.1 := meas_resX.comp measurable_fst.fst.fst
theorem m_y : Measurable fun p : Pth => resY Φ.i p.1.1.1 := (meas_resY Φ.i).comp measurable_fst.fst.fst
theorem m_part (a b : ℝ) : Measurable fun p : Pth => p.2.part a b := CurveMeas.measurable_part.comp (f := fun p : Pth => (p.2, a, b)) (measurable_snd.prodMk measurable_const)
theorem m_fin : Measurable fun p : Pth => p.2.finish := N1_1.measurable_finish.comp measurable_snd
theorem m_end : Measurable fun p : Pth => p.1.2.finish := N1_1.measurable_finish.comp measurable_fst.snd

/-- The part of the path before the first time at its end. -/
theorem ana_meet : Ana {p : Pth | ∀ n : ℕ, Disjoint (p.2.part (1 / ((n : ℝ) + 2)) 1).trace ((way p.1.1.2 p.1.2).through {p.1.2.finish}).trace} := by
  have mw : Measurable fun q : Pth × ℝ => way q.1.1.1.2 q.1.1.2 := m_way.comp measurable_fst
  have me : Measurable fun q : Pth × ℝ => q.1.1.2.finish := m_end.comp measurable_fst
  have mp : ∀ {g : Pth × ℝ → ℝ}, Measurable g → Measurable fun q : Pth × ℝ => (way q.1.1.1.2 q.1.1.2).part 0 (g q) := fun hg =>
    CurveMeas.measurable_part.comp (mw.prodMk (measurable_const.prodMk hg))
  have mr : Measurable fun q : Pth × ℝ => (way q.1.1.1.2 q.1.1.2).run q.2 := by
    have := N1_1.measurable_finish.comp (mp measurable_snd)
    refine (congrArg Measurable (funext fun q => ?_)).mp this
    exact N1_1J.part_finish _ 0 q.2
  have h1 : MeasurableSet {q : Pth × ℝ | q.2 ∈ I ∧ ((way q.1.1.1.2 q.1.1.2).run q.2 = q.1.1.2.finish ∨ q.2 = 1) ∧ ∀ n : ℕ, 1 / ((n : ℝ) + 2) ≤ q.2 →
      q.1.1.2.finish ∉ ((way q.1.1.1.2 q.1.1.2).part 0 (q.2 - 1 / ((n : ℝ) + 2))).trace} := by
    refine (measurable_snd measurableSet_Icc).inter (((measurableSet_eq_fun mr me).union (measurable_snd (measurableSet_singleton 1))).inter ?_)
    show MeasurableSet {q : Pth × ℝ | ∀ n : ℕ, _}
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun n => MeasurableSet.imp (measurableSet_le measurable_const measurable_snd) ?_
    exact ((me.prodMk (mp (measurable_snd.sub measurable_const))) ExtWangWuLevel.measurableSet_mem_trace_pair).compl
  have h2 : MeasurableSet {q : Pth × ℝ | ∀ n : ℕ, Disjoint (q.1.2.part (1 / ((n : ℝ) + 2)) 1).trace (((way q.1.1.1.2 q.1.1.2).part 0 q.2).trace ∩ univ)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => (((m_part _ _).comp measurable_fst).prodMk (mp measurable_snd)) (meas_meets isClosed_univ)
  refine (congrArg Ana (Set.ext fun p => ?_)).mp (h1.inter h2).ana.proj
  constructor
  · rintro ⟨t, h3, h4⟩ n
    have h5 := (thr_iff _ _ _).1 h3
    have h6 := h4 n
    rw [inter_univ] at h6
    show Disjoint _ (Curve.part _ 0 (Curve.firstTime _ _)).trace
    rw [h5]; exact h6
  · intro h
    refine ⟨_, (thr_iff (way p.1.1.2 p.1.2) p.1.2.finish _).2 rfl, fun n => ?_⟩
    rw [inter_univ]; exact h n

/-- The flank as a curve. -/
def wlc (Φ : Strand A) (y : Curve) : Curve := if Φ.i then alongRay Φ.s else y

theorem wal_wlc (y : Curve) : wal Φ y = (wlc Φ y).trace := by
  unfold wal flk wlc; rw [ite_eq_left rfl]

theorem m_wlc : Measurable fun p : Pth => wlc Φ (resY Φ.i p.1.1.1) := by
  have : Measurable (wlc Φ) := by unfold wlc; split_ifs; exacts [measurable_const, measurable_id]
  exact this.comp m_y

theorem ana_firstS (G : N11_4Sdj.Geo Φ) : Ana {p : Pth | p.2.Simple ∧
    p.2.trace ∩ (Φ.V Φ.b ∪ (wal Φ (resY Φ.i p.1.1.1) ∩ (ded Φ (resY Φ.i p.1.1.1) \ {p.2.start}))) ⊆ {p.2.finish}} := by
  have c1 : MeasurableSet {p : Pth | p.2.Simple} := measurable_snd N4_5I.measurableSet_simple
  have c5 : MeasurableSet {p : Pth | ∀ n : ℕ, Disjoint (p.2.part 0 (1 - 1 / ((n : ℝ) + 3))).trace (Φ.V Φ.b)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => (m_part _ _) (N6_3Fin.measurableSet_miss (G.V_closed _))
  have c6 := Ana.iInter fun n : ℕ => (ana_miss Φ).preimage ((m_part (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))).prodMk (m_y (Φ := Φ)))
  refine (congrArg Ana (Set.ext fun p => and_congr_right fun hs => ?_)).mp (c1.ana.inter (c5.ana.inter c6))
  rw [← inter_sdiff_assoc, first_iff hs]
  exact ⟨fun h n => ⟨h.1 n, mem_iInter.1 h.2 n⟩, fun h => ⟨fun n => (h n).1, mem_iInter.2 fun n => (h n).2⟩⟩

theorem meas_stopA (T : N11_4Sch.Site Φ Dm) : MeasurableSet {p : Pth | Boxed Φ.i Φ.b Φ.u ∧ p.2.finish ∈ Φ.V Φ.b ∧
    ((Φ.i = false → (resY Φ.i p.1.1.1).Simple) ∧ Φ.Mid (resY Φ.i p.1.1.1) (way p.1.1.2 (p.1.2.join p.2))) ∧
      Φ.arc (way p.1.1.2 (p.1.2.join p.2)) = p.1.2.join p.2} :=
  (MeasurableSet.const _).inter ((m_fin (T.geo.V_closed _).measurableSet).inter (((m_y.prodMk m_wayj) (meas_mid T.geo T.base₀ T.base₁)).inter
    (measurableSet_curve_eq ((meas_arc T.geo).comp m_wayj) m_join)))

theorem meas_stopB : MeasurableSet {p : Pth | p.2.finish ∈ (wlc Φ (resY Φ.i p.1.1.1)).trace ∧ p.2.finish ∈ ded Φ (resY Φ.i p.1.1.1) ∧
    p.2.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b ∧ Disjoint p.2.trace (core Φ Φ.b)} :=
  ((m_fin.prodMk m_wlc) ExtWangWuLevel.measurableSet_mem_trace_pair).inter (((m_fin.prodMk m_y) (meas_dead Φ)).inter
    ((m_fin (((N12_2Fin.near_open _ _).union (N12_2Fin.near_open _ _)).measurableSet)).compl.inter (measurable_snd (meas_miss (N12_2Fin.near_open _ _)))))

/-- **The clauses `Cut`.** -/
theorem ana_cutS (T : N11_4Sch.Site Φ Dm) : Ana {p : Pth | (Φ.i = false → (resY Φ.i p.1.1.1).Simple) ∧
    Cut Φ (resX p.1.1.1) (resY Φ.i p.1.1.1) p.1.1.2 p.1.2 p.2} := by
  have c0 : MeasurableSet {p : Pth | Φ.i = false → (resY Φ.i p.1.1.1).Simple} := measurableSet_imp _ (m_y N4_5I.measurableSet_simple)
  have c2 : MeasurableSet {p : Pth | p.2.start = p.1.2.finish} := measurableSet_eq_fun (N1_1.measurable_start.comp measurable_snd) m_end
  have c3 : MeasurableSet {p : Pth | Disjoint p.2.trace (resX p.1.1.1).openTrace} := by
    refine (congrArg MeasurableSet (Set.ext fun p => ?_)).mp ((m_x.prodMk measurable_snd) N14_1.measurableSet_disjoint_openTrace)
    exact disjoint_comm
  have c6 : Ana {p : Pth | Sofar Φ (resY Φ.i p.1.1.1) p.1.1.2 (p.1.2.join p.2)} := (ana_sofar T).preimage (measurable_fst.fst.prodMk m_join)
  refine (congrArg Ana (Set.ext fun p => ?_)).mp
    ((c0.ana.inter (c2.ana.inter (c3.ana.inter (c6.inter ((ana_firstS T.geo).inter ((meas_stopA T).union (meas_stopB (Φ := Φ))).ana))))).inter ana_meet)
  constructor
  · rintro ⟨⟨h0, h2, h3, h6, ⟨h1, h5⟩, h7⟩, h4⟩
    refine ⟨h0, h1, h2, h3, (meet_iff h1 _).2 h4, h5, h6, ?_⟩
    rcases h7 with h7 | h7
    · exact Or.inl ⟨h7.1, h7.2.1, h7.2.2.1.2, h7.2.2.2⟩
    · exact Or.inr ⟨by rw [wal_wlc]; exact h7.1, h7.2⟩
  · rintro ⟨h0, h⟩
    refine ⟨⟨h0, h.start, h.mid, h.sofar, ⟨h.simple, h.first⟩, ?_⟩, (meet_iff h.simple _).1 h.meet⟩
    rcases h.stop with h7 | h7
    · exact Or.inl ⟨h7.1, h7.2.1, ⟨h0, h7.2.2.1⟩, h7.2.2.2⟩
    · exact Or.inr ⟨by rw [← wal_wlc]; exact h7.1, h7.2⟩

/-! ### The walks -/

variable {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap}

/-- **The strokes in the good environments.** -/
theorem ana_stp (T : N11_4Sch.Site Φ Dm) (hE : Ana (envS Φ G w φ)) : Ana {p : Pth | p.1.1 ∈ envS Φ G w φ ∧ Stp Φ p.1.1 p.1.2 p.2} := by
  have k : Ana {q : Env × Curve | Keep Φ (resY Φ.i q.1.1) q.1.2 q.2} := ana_union (meas_pointS (Boxed Φ.i Φ.a Φ.u)).ana (ana_far T)
  have v : MeasurableSet {p : Pth | p.1.2.finish ∉ Φ.V Φ.b} := (m_end (T.geo.V_closed _).measurableSet).compl
  refine (congrArg Ana (Set.ext fun p => ?_)).mp ((hE.preimage measurable_fst.fst).inter (v.ana.inter ((k.preimage measurable_fst).inter (ana_cutS T))))
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, fun hi => ((N11_4Sdj.firstTest_iff _).1 (h.1.1.2.1 hi)).1, h.2.2.2⟩⟩

variable {r : Rule Ref}

/-- **The walks after `j` strokes.** -/
theorem ana_hist (T : N11_4Sch.Site Φ Dm) (hE : Ana (envS Φ G w φ)) : ∀ j : ℕ, Ana {q : Env × Curve | q.1 ∈ envS Φ G w φ ∧ Hist Φ r q.1 j q.2}
  | 0 => by
    refine (congrArg Ana (Set.ext fun q => and_congr_right fun _ => ?_)).mp ((hE.preimage measurable_fst).inter
      (measurableSet_eq_fun measurable_snd (r.mini.comp (meas_see.comp measurable_fst)) :
        MeasurableSet {q : Env × Curve | q.2 = r.ini (see q.1)}).ana)
    constructor
    · intro h; rw [show q.2 = _ from h]; exact .zero
    · intro h
      generalize hm : q.2 = m at h
      cases h; exact hm
  | j + 1 => by
    have ih := ana_hist T hE j
    have m1 : Measurable fun o : (Env × Curve) × (Curve × Curve) => ((o.1.1, o.2.1), o.2.2) :=
      (measurable_fst.fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
    have m2 : Measurable fun o : (Env × Curve) × (Curve × Curve) => r.nx ((see o.1.1, o.2.1), o.2.2) :=
      r.mnx.comp (((meas_see.comp measurable_fst.fst).prodMk measurable_snd.fst).prodMk measurable_snd.snd)
    refine (congrArg Ana (Set.ext fun q => ?_)).mp (((ih.preimage (measurable_fst.comp m1)).inter (((ana_stp T hE).preimage m1).inter
      (measurableSet_curve_eq measurable_fst.snd m2).ana)).proj)
    constructor
    · rintro ⟨⟨m, σ⟩, ⟨h1, h2⟩, ⟨-, h3⟩, h4⟩
      refine ⟨h1, ?_⟩
      rw [show q.2 = _ from h4]
      exact .succ j m σ h2 h3.1 h3.2.1 h3.2.2
    · rintro ⟨h1, h2⟩
      generalize hm : q.2 = m' at h2
      cases h2 with
      | succ _ m σ a b c d => exact ⟨(m, σ), ⟨h1, a⟩, ⟨h1, b, c, d⟩, hm⟩

end IGBlueprint.Lib.N11_4Shh
