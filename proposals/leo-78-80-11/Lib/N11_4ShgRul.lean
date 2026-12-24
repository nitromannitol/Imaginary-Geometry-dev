import IGBlueprint.Lib.N11_4ShgHis
import IGBlueprint.Lib.N11_4ShgSep
import IGBlueprint.Lib.N11_4ShgGo
import IGBlueprint.Lib.N11_4SchPar

/-! # Node 11.4, the middle of a walk: the rule by which the path is drawn

`ruleStep`: what the reference sees tells how the path goes on after a stroke, whether it can still become an arc, and whether it is one. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Ref Env see Over Rule)
open IGBlueprint.Lib.N11_4Sdg (sd)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

variable {A : Scheme} {Φ : Strand A} {n : ℕ} {B Dm : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph}
  {K : Ref → Curve}

theorem V_wnd (G : Geo Φ) (e : End) : Φ.V e ⊆ wnd Φ e := by
  have L0 := G.pos
  by_cases h : e.activePart Φ.u Φ.i
  · have O := G.tube e (N11_4Sdj.act_ne h)
    rw [(N11_4Sdj.V_act h).1]
    exact N11_4.gate_sub O.box O.area L0 e
  · rw [(N11_4Sdj.V_flat h).1]
    exact N12_2Fin.level_near (by linarith)

theorem meas_see' : Measurable see := by unfold see; fun_prop

theorem rule_ok (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hK : RecOK Φ G K) (hE : Ana (envS Φ G w φ)) :
    ∃ (r : Rule Ref) (F : Set (Ref × Curve)), RuleOK Φ G w φ r F := by
  obtain ⟨go, mg, hg⟩ := exists_go T X hK hE fun y hy => hy.1
  have mGood : MeasurableSet {q : Env × Curve | Good q.1.2 q.2} := by
    have h1 : MeasurableSet {q : Env × Curve | q.2.start = q.1.2.1.finish} :=
      measurableSet_eq_fun (N1_1.measurable_start.comp measurable_snd) (N1_1.measurable_finish.comp measurable_fst.snd.fst)
    have h2 : MeasurableSet {q : Env × Curve | (q.1.2.1.join q.2).Simple} :=
      (CurveMeas.measurable_join.comp (measurable_fst.snd.fst.prodMk measurable_snd)) N4_5I.measurableSet_simple
    have h3 : MeasurableSet {q : Env × Curve | (way q.1.2 q.2).Simple} := (N11_4Sgs.meas_way) N4_5I.measurableSet_simple
    exact h1.inter ((h2.compl.union h3).congr (Set.ext fun q => (imp_iff_not_or (a := (q.1.2.1.join q.2).Simple)).symm))
  have flanks : ∀ y ∈ envS Φ G w φ, Φ.i = false → (resY Φ.i y.1).Simple := fun y hy hi => (hy.1.2.1 hi).1
  obtain ⟨L₁, mL₁, hL₁⟩ := sep meas_see' hE (meas_keep T) MeasurableSet.univ fun y hy y' hy' e m h _ => keep_carry T hK hy.1 hy'.1 e h
  obtain ⟨F₁, mF₁, hF₁⟩ := sep meas_see' hE (meas_over T) mGood fun y hy y' hy' e m h g => ⟨flanks y' hy', over_carry T X hK hy hy' e h.2 g⟩
  have mV : MeasurableSet {q : Ref × Curve | q.2.finish ∈ Φ.V Φ.b} := (N1_1.measurable_finish.comp measurable_snd) (T.geo.V_closed Φ.b).measurableSet
  have mW : MeasurableSet {q : (Ref × Curve) × Curve | q.2.finish ∈ Φ.V Φ.b} := (N1_1.measurable_finish.comp measurable_snd) (T.geo.V_closed Φ.b).measurableSet
  have mj : Measurable fun q : (Ref × Curve) × Curve => q.1.2.join q.2 := CurveMeas.measurable_join.comp (measurable_fst.snd.prodMk measurable_snd)
  let r : Rule Ref :=
    { ini := fun z => if N11_4Sde.Boxed Φ.i Φ.a Φ.u then Curve.const z.2.finish else go (z, z.2.finish)
      Lv := L₁ \ {q | q.2.finish ∈ Φ.V Φ.b}
      nx := fun q => if q.2.finish ∈ Φ.V Φ.b then q.1.2.join q.2 else (q.1.2.join q.2).join (go (q.1.1, q.2.finish))
      mini := by
        by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
        · simp only [hb, ite_true]; exact meas_const.comp measurable_snd
        · simp only [hb, ite_false]; exact mg.comp (measurable_id.prodMk (N1_1.measurable_finish.comp measurable_snd))
      mLv := mL₁.diff mV
      mnx := Measurable.ite mW mj (CurveMeas.measurable_join.comp (mj.prodMk (mg.comp (measurable_fst.fst.prodMk (N1_1.measurable_finish.comp measurable_snd))))) }
  have c1 : N11_4Sde.Boxed Φ.i Φ.a Φ.u → ∀ y : Env, r.ini (see y) = Curve.const y.2.1.finish := fun hb y => ite_eq_left hb
  have c2 : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u → ∀ y ∈ envS Φ G w φ, ∀ r₀, 0 ≤ r₀ → fp (sd Φ) (φ y.1) r₀ ∈ Φ.W Φ.a →
      (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) (φ y.1) q ∉ Φ.W Φ.a) → ∃ r₁, Stop Φ (w y.1) (φ y.1) r₀ r₁ ∧ r.ini (see y) = leg (sd Φ) (φ y.1) r₀ r₁ :=
    fun hb y hy r₀ h0 h1 h2 => by
      obtain ⟨r₁, S, e⟩ := hg y hy r₀ h0 (start_free X hK hy.1 hb h0 h1 h2)
      refine ⟨r₁, S, (ite_eq_right hb).trans ?_⟩
      rw [← e]
      obtain ⟨H, r', k0, k1, k2, k3⟩ := head_free T X hK hy hb
      have er : r₀ = r' := le_antisymm (not_lt.1 fun h => h2 r' k0 h k1) (not_lt.1 fun h => k2 r₀ h0 h h1)
      have L := lane_of hy.1.1.1 (X.bed _ hy.1).1.bed
      have ef : y.2.1.finish = fp (sd Φ) (φ y.1) r₀ := by rw [← H.fin, k3, (leg_facts (sd Φ) L.chart.2 0 r').2.1, er]
      exact congrArg (fun p => go (see y, p)) ef
  have c3 : ∀ y ∈ envS Φ G w φ, ∀ m σ, σ.finish ∈ Φ.V Φ.b → r.nx ((see y, m), σ) = m.join σ := fun y _ m σ h => ite_eq_left h
  have c4 : ∀ y ∈ envS Φ G w φ, ∀ m σ, σ.finish ∈ wal Φ (resY Φ.i y.1) → σ.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b → ∃ r₀ r₁, 0 ≤ r₀ ∧
      fp (sd Φ) (φ y.1) r₀ = σ.finish ∧ Stop Φ (w y.1) (φ y.1) r₀ r₁ ∧ r.nx ((see y, m), σ) = (m.join σ).join (leg (sd Φ) (φ y.1) r₀ r₁) :=
    fun y hy m σ h1 h2 => by
      obtain ⟨r₀, h0, e0, hk⟩ := start_foot X hK hy.1 h1 h2
      obtain ⟨r₁, S, e⟩ := hg y hy r₀ h0 (e0 ▸ hk)
      refine ⟨r₀, r₁, h0, e0, S, (ite_eq_right fun h => h2 (Or.inr (V_wnd T.geo _ h))).trans ?_⟩
      rw [← e, e0]
  have good : ∀ y ∈ envS Φ G w φ, ∀ n m, Hist Φ r y n m → Good y.2 m := fun y hy n m h => by
    obtain ⟨h1, h2⟩ := hist_inv T X hK hy (fun hb => c1 hb y) (fun hb => c2 hb y hy) (c3 y hy) (c4 y hy) n m h
    exact good_of (head T X hK hy) h1 h2
  refine ⟨r, F₁ ∩ {q | q.2.finish ∈ Φ.V Φ.b}, mF₁.inter mV, fun z h h' => h'.2 h.2, c1, c2, c3, c4, fun y hy n m _ => ?_, fun y hy n m h => ?_⟩
  · exact ⟨fun h => ⟨h.2, (hL₁ y hy m trivial).1 h.1⟩, fun h => ⟨(hL₁ y hy m trivial).2 h.2, h.1⟩⟩
  · have h1 := hF₁ y hy m (good y hy n m h)
    refine ⟨fun h2 => (h1.1 h2.1).2, fun h2 => ⟨h1.2 ⟨flanks y hy, h2⟩, ?_⟩⟩
    have := h2.2.1.hit
    rwa [h2.2.2.2] at this

/-- **The rule of the walk.** -/
theorem ruleStep (i : Bool) (k : ℝ) (p : Profile) : N11_4Sch.RuleStep i k p := by
  intro n B _ _ _
  refine Eventually.of_forall fun L A _ J₀ J₁ _ _ s => ⟨(), 0, fun C D D₀ D₁ T G w φ f X hE => ?_⟩
  obtain ⟨K, hK⟩ := exists_rec T G
  exact rule_ok T X hK hE

end IGBlueprint.Lib.N11_4Shg
