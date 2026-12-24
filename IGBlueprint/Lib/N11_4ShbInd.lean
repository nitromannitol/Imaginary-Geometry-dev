import IGBlueprint.Lib.N11_4ShbPrg
import IGBlueprint.Lib.N11_4SgsTop
import IGBlueprint.Lib.N11_4StrokesUp

/-! # Node 11.4, the middle of a walk, `LawPart`: the law of the path after `j` strokes

One environment (`Cx`). `Lam j` is the law of the front and the path after `j` strokes of the rule. `ind`: it is the law of the front of the walk and of the path
after `j` strokes along which the walk goes. The step is the strong Markov property (`MarkAt`) at the states of the two modes. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Env Ref see meas_see Rule Over Stroke strokeLaw ae_bind_ana)
open IGBlueprint.Lib.N11_4Sdj (meas_cross meas_out meas_path)
open IGBlueprint.Lib.N11_3Fin (meas_finish)
open IGBlueprint.Lib.N11_4Sgs (meas_way meas_front)
open IGBlueprint.Lib.N11_4Rdm2 (ana_null ae_map_ana)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- A front and a path. -/
abbrev Fp := (Curve × Curve) × Curve

variable {A : Scheme}

/-- `MarkStep` for one environment. -/
def MarkAt (Φ : Strand A) (x y : Curve) (w : Wall) (φ : SphereMap) (μ : Mode) : Prop :=
  ∀ (S : Set ((Curve × Curve) × Curve)) (Z : (Curve × Curve) × Curve → Pt) (St : Kernel ((Curve × Curve) × Curve) Curve)
    (Λ : Measure ((Curve × Curve) × Curve)), IsFiniteKernel St → IsFiniteMeasure Λ → MeasurableSet S →
    (∀ q ∈ S, Live Φ w φ x y q.1 q.2 (Z q) ∧ (Z q).μ = μ ∧ St q = strokeLaw Φ (Z q)) →
    (∀ᵐ c ∂wlk Φ w φ, ∀ m m', (Φ.front c, m) ∈ S → (way (Φ.front c) m).Prefix c → (Φ.front c, m') ∈ S → (way (Φ.front c) m').Prefix c → m = m') →
    (∀ E : Set ((Curve × Curve) × Curve), MeasurableSet E →
      wlk Φ w φ {c | Φ.Dep y c ∧ ∃ m, (Φ.front c, m) ∈ S ∩ E ∧ (way (Φ.front c) m).Prefix c} = Λ (S ∩ E)) →
    ∀ E : Set (((Curve × Curve) × Curve) × Curve), MeasurableSet E →
      wlk Φ w φ {c | Φ.Dep y c ∧ ∃ m σ, (Φ.front c, m) ∈ S ∧ Stroke Φ (Z (Φ.front c, m)) σ ∧ (way (Φ.front c) (m.join σ)).Prefix c ∧ ((Φ.front c, m), σ) ∈ E} =
        ∫⁻ q in S, St q {σ | (q, σ) ∈ E} ∂Λ

/-- The paths after `j` strokes. -/
def HS (Φ : Strand A) (G : Set (Curve × Curve)) (w : View → Wall) (φ : View → SphereMap) (r : Rule Ref) (j : ℕ) : Set (Env × Curve) :=
  {q | q.1 ∈ envS Φ G w φ ∧ Hist Φ r q.1 j q.2}

/-- One environment. -/
structure Cx (Φ : Strand A) (Dm : ℝ) (G : Set (Curve × Curve)) (w : View → Wall) (φ : View → SphereMap) (r : Rule Ref) (F : Set (Ref × Curve))
    (S : Env × Curve → Pt) (St : Kernel (Env × Curve) Curve) (v : View) (x y : Curve) (n : ℕ) (B : ℝ) : Prop where
  site : N11_4Sch.Site Φ Dm
  one : One Φ (w v) (φ v) r F v x y n B
  aH : ∀ j, Ana (HS Φ G w φ r j)
  aP : Ana (ptS Φ G w φ r)
  sel : ∀ q ∈ liveS Φ G w φ, LiveAt Φ w φ q (S q)
  ker : ∀ z ∈ ptS Φ G w φ r, St z = strokeLaw Φ (S z)
  run : ∀ y ∈ envS Φ G w φ, ∀ j, ∀ᵐ m ∂(r.pull see meas_see).run St j y, Hist Φ r y j m ∧ ((see y, m) ∈ r.Lv → (y, m) ∈ ptS Φ G w φ r)
  env : ∀ᵐ c ∂wlk Φ (w v) (φ v), Φ.Dep y c → (v, Φ.front c) ∈ envS Φ G w φ
  nice : ∀ᵐ c ∂wlk Φ (w v) (φ v), Φ.Dep y c → Nice Φ (w v) (φ v) r F v x y n B c
  fresh : MarkAt Φ x y (w v) (φ v) .fresh
  launch : MarkAt Φ x y (w v) (φ v) .launch
  fin : IsFiniteMeasure (wlk Φ (w v) (φ v))

variable {Φ : Strand A} {Dm : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {r : Rule Ref} {F : Set (Ref × Curve)}
  {S : Env × Curve → Pt} {St : Kernel (Env × Curve) Curve} {v : View} {x y : Curve} {n : ℕ} {B : ℝ}

theorem hist0 {e : Env} {m : Curve} (h : Hist Φ r e 0 m) : m = r.ini (see e) := by cases h; rfl

/-! ### Measurability -/

/-- **The departure.** -/
theorem meas_dep (T : N11_4Sch.Site Φ Dm) (y : Curve) : MeasurableSet {c : Curve | Φ.Dep y c} := by
  have G := T.geo
  have mp := meas_path G
  have d1 : MeasurableSet {c | (Φ.path c).finish ∈ Φ.W Φ.a} := mp (meas_finish (G.W_closed _))
  have d3 : MeasurableSet {c | Flat Φ.i Φ.a Φ.u → (Φ.path c).trace ⊆ closure Φ.s.physicalRay} :=
    measurableSet_imp _ (mp (measurableSet_trace_sub isClosed_closure))
  have d4 : MeasurableSet {c : Curve | Twin Φ.i Φ.a Φ.u → Φ.path c = Φ.path (Φ.a.outward y)} :=
    measurableSet_imp _ (measurableSet_curve_eq mp measurable_const)
  refine (congrArg MeasurableSet (Set.ext fun z => ?_)).mp ((d1.inter ((meas_front G T.base₀).inter d3)).inter d4)
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩, fun h => ⟨⟨h.hit, h.boxed, h.flat⟩, h.twin⟩⟩

theorem meas_fr (T : N11_4Sch.Site Φ Dm) : Measurable Φ.front := (meas_cross T.geo).prodMk (meas_out T.geo)

theorem meas_goes (T : N11_4Sch.Site Φ Dm) : MeasurableSet {z : Curve × Curve | Goes Φ z.1 z.2} := by
  have m1 : Measurable fun z : Curve × Curve => (((default, Φ.front z.1), z.2) : Env × Curve) :=
    (measurable_const.prodMk ((meas_fr T).comp measurable_fst)).prodMk measurable_snd
  exact ((meas_way.comp m1).prodMk measurable_fst) N11_4Strokes.measurableSet_prefix

theorem meas_const : Measurable fun c : Curve => Curve.const c.finish := by
  have h : ∀ c : Curve, Curve.const c.finish = c.part 1 1 := fun c => (N7_4.part_self_eq_const c 1).symm
  simp_rw [h]
  exact CurveMeas.measurable_part.comp (f := fun c : Curve => (c, (1 : ℝ), (1 : ℝ))) (measurable_id.prodMk measurable_const)

/-- The environment and the path. -/
def em (v : View) (q : Fp) : Env × Curve := ((v, q.1), q.2)

theorem meas_em (v : View) : Measurable (em v) := (measurable_const.prodMk measurable_fst).prodMk measurable_snd

/-- The walks which go along a path after `j` strokes, with the front in `E`. -/
def Ps (Φ : Strand A) (G : Set (Curve × Curve)) (w : View → Wall) (φ : View → SphereMap) (r : Rule Ref) (v : View) (y : Curve) (j : ℕ) (E : Set Fp) : Set Curve :=
  {c | Φ.Dep y c ∧ ∃ m, em v (Φ.front c, m) ∈ HS Φ G w φ r j ∧ Goes Φ c m ∧ (Φ.front c, m) ∈ E}

theorem Cx.aPs (H : Cx Φ Dm G w φ r F S St v x y n B) (j : ℕ) {E : Set Fp} (hE : MeasurableSet E) : Ana (Ps Φ G w φ r v y j E) := by
  have m1 : Measurable fun z : Curve × Curve => (Φ.front z.1, z.2) := ((meas_fr H.site).comp measurable_fst).prodMk measurable_snd
  exact (meas_dep H.site y).ana.inter (((((H.aH j).preimage ((meas_em v).comp m1)).inter ((meas_goes H.site).ana.inter (m1 hE).ana))).proj)

/-! ### The laws -/

variable (Φ w φ r St v y) in
/-- The law of the front. -/
def law0 : Measure (Curve × Curve) := ((wlk Φ (w v) (φ v)).restrict {c | Φ.Dep y c}).map Φ.front

variable (r St v) in
/-- The path after `j` strokes, given the front. -/
def Rn (j : ℕ) : Kernel (Curve × Curve) Curve := ((r.pull see meas_see).run St j).comap (Prod.mk v) measurable_prodMk_left

instance [IsFiniteKernel St] (j : ℕ) : IsFiniteKernel (Rn r St v j) := by unfold Rn; infer_instance

variable (Φ w φ r St v y) in
/-- The law of the front and the path after `j` strokes. -/
def Lam (j : ℕ) : Measure Fp := law0 Φ w φ v y ⊗ₘ Rn r St v j

theorem Cx.fin0 (H : Cx Φ Dm G w φ r F S St v x y n B) : IsFiniteMeasure (law0 Φ w φ v y) := by
  have := H.fin; unfold law0; infer_instance

theorem law0_apply (H : Cx Φ Dm G w φ r F S St v x y n B) {E : Set (Curve × Curve)} (hE : MeasurableSet E) :
    law0 Φ w φ v y E = wlk Φ (w v) (φ v) {c | Φ.Dep y c ∧ Φ.front c ∈ E} := by
  unfold law0
  rw [Measure.map_apply (meas_fr H.site) hE, Measure.restrict_apply (meas_fr H.site hE), inter_comm]; rfl

/-- Almost every front is in `envS`. -/
theorem Cx.env0 (H : Cx Φ Dm G w φ r F S St v x y n B) : ∀ᵐ u ∂law0 Φ w φ v y, (v, u) ∈ envS Φ G w φ := by
  have := H.fin
  have aE : Ana (envS Φ G w φ) := by
    refine (congrArg Ana (Set.ext fun e => ?_)).mp (H.aH 0).proj
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨r.ini (see e), h, .zero⟩⟩
  exact ae_map_ana (meas_fr H.site) (aE.preimage (measurable_const.prodMk measurable_id)) ((ae_restrict_iff' (meas_dep H.site y)).2 H.env)

/-- Almost every path after `j` strokes is one of the rule, with a state where it draws on. -/
theorem Cx.good [IsFiniteKernel St] (H : Cx Φ Dm G w φ r F S St v x y n B) (j : ℕ) :
    ∀ᵐ q ∂Lam Φ w φ r St v y j, em v q ∈ HS Φ G w φ r j ∧ (((see (em v q).1, (em v q).2) ∈ r.Lv) → em v q ∈ ptS Φ G w φ r) := by
  have := H.fin0
  have mL : Measurable fun q : Env × Curve => (see q.1, q.2) := (meas_see.comp measurable_fst).prodMk measurable_snd
  have aA : Ana {q : Fp | em v q ∈ HS Φ G w φ r j ∧ (((see (em v q).1, (em v q).2) ∈ r.Lv) → em v q ∈ ptS Φ G w φ r)} := by
    refine (congrArg Ana (Set.ext fun q => ?_)).mp (((H.aH j).inter (N11_4Sdm.ana_or H.aP (mL r.mLv).compl)).preimage (meas_em v))
    exact ⟨fun h => ⟨h.1, fun h2 => h.2.resolve_right fun h3 => h3 h2⟩, fun h => ⟨h.1, (em_or h.2)⟩⟩
  have : IsFiniteMeasure (Lam Φ w φ r St v y j) := by unfold Lam; infer_instance
  let K : Curve × Curve → Measure Fp := fun u => (Rn r St v j u).map (Prod.mk u)
  have hK : ∀ {E : Set Fp}, MeasurableSet E → ∀ u, K u E = Rn r St v j u (Prod.mk u ⁻¹' E) := fun hE u => Measure.map_apply measurable_prodMk_left hE
  refine ae_bind_ana (μ := law0 Φ w φ v y) (K := K) ?_ (fun E hE => ?_) aA ?_
  · refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    simp_rw [hK hE]
    exact Kernel.measurable_kernel_prodMk_left hE
  · simp_rw [hK hE]
    exact Measure.compProd_apply hE
  · filter_upwards [H.env0] with u hu
    refine ae_map_ana measurable_prodMk_left aA ?_
    filter_upwards [H.run (v, u) hu j] with m hm
    exact ⟨⟨hu, hm.1⟩, hm.2⟩
where
  em_or {p q : Prop} (h : p → q) : q ∨ ¬p := by by_cases hp : p; exacts [Or.inl (h hp), Or.inr hp]

/-- **No stroke.** -/
theorem Cx.ind0 [IsFiniteKernel St] (H : Cx Φ Dm G w φ r F S St v x y n B) {E : Set Fp} (hE : MeasurableSet E) :
    wlk Φ (w v) (φ v) (Ps Φ G w φ r v y 0 E) = Lam Φ w φ r St v y 0 E := by
  have := H.fin0
  have mi : Measurable fun u : Curve × Curve => (u, r.ini (see (v, u))) := measurable_id.prodMk (r.mini.comp (meas_see.comp measurable_prodMk_left))
  have e1 : Lam Φ w φ r St v y 0 E = law0 Φ w φ v y ((fun u => (u, r.ini (see (v, u)))) ⁻¹' E) := by
    unfold Lam
    rw [Measure.compProd_apply hE, ← lintegral_indicator_one (mi hE)]
    refine lintegral_congr fun u => ?_
    have e2 : Rn r St v 0 u = Measure.dirac (r.ini (see (v, u))) := by
      show (r.pull see meas_see).run St 0 (v, u) = _
      exact Kernel.deterministic_apply _ _
    rw [e2, Measure.dirac_apply' _ (measurable_prodMk_left hE)]
    rfl
  rw [e1, law0_apply H (mi hE)]
  refine measure_congr ?_
  filter_upwards [H.env, H.nice] with c h1 h2
  refine propext ⟨?_, ?_⟩
  · rintro ⟨hd, m, ⟨-, h3⟩, -, h4⟩
    refine ⟨hd, ?_⟩
    have : m = r.ini (see (v, Φ.front c)) := hist0 h3
    show (_, _) ∈ E
    rw [← this]; exact h4
  · rintro ⟨hd, h3⟩
    exact ⟨hd, _, ⟨h1 hd, .zero⟩, (h2 hd).ini, h3⟩

end IGBlueprint.Lib.N11_4Shb
