import IGBlueprint.Lib.N11_4ShgBor
import IGBlueprint.Lib.N11_4RfcLus

/-! # Node 11.4, the rule of a walk: the Borel function which gives the way

`exists_go`: a Borel function of what the reference sees and of the point at which the way begins gives the way along the flank to the next stop. Its graph
is analytic (`N11_4Rfc.meas_graph`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Ref Env see meas_see)
open IGBlueprint.Lib.N11_4Sdg (sd)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {A : Scheme} {Φ : Strand A} {n : ℕ} {B Dm : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph}
  {K : Ref → Curve}

theorem exists_go (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hK : RecOK Φ G K) {E : Set Env} (hE : Ana E) (sub : ∀ y ∈ E, y.1 ∈ goodV Φ G) :
    ∃ go : Ref × Sph → Curve, Measurable go ∧ ∀ y ∈ E, ∀ r₀, 0 ≤ r₀ → fp (sd Φ) (φ y.1) r₀ ∈ (K (see y)).trace →
      ∃ r₁, Stop Φ (w y.1) (φ y.1) r₀ r₁ ∧ go (see y, fp (sd Φ) (φ y.1) r₀) = leg (sd Φ) (φ y.1) r₀ r₁ := by
  let Q := Env × (ℝ × ℝ)
  -- the beginnings and the ways, in Borel form
  let D : Set Q := {q | q.1 ∈ E ∧ ((0 ≤ q.2.1 ∧ fpB Φ f (q.1, q.2.1) ∈ (K (see q.1)).trace) ∧ StopB Φ w f q)}
  have m1 : Measurable fun q : Q => fpB Φ f (q.1, q.2.1) := (meas_fpB X.mf).comp (measurable_fst.prodMk measurable_snd.fst)
  have m2 : Measurable fun q : Q => (see q.1, fpB Φ f (q.1, q.2.1)) := (meas_see.comp measurable_fst).prodMk m1
  have aD : Ana D := by
    have b1 : MeasurableSet {q : Q | (0 : ℝ) ≤ q.2.1} := measurableSet_le measurable_const measurable_snd.fst
    have b2 : MeasurableSet {q : Q | fpB Φ f (q.1, q.2.1) ∈ (K (see q.1)).trace} :=
      (measurable_id.prodMk (hK.meas.comp (meas_see.comp measurable_fst))) (N15_3.measurableSet_mem_trace m1)
    exact (hE.preimage measurable_fst).inter ((b1.inter b2).inter (meas_stopB T.geo X.mw X.mf)).ana
  let R : Set ((Ref × Sph) × Curve) := {z | ∃ q : Q, q ∈ D ∧ z = ((see q.1, fpB Φ f (q.1, q.2.1)), lgB Φ f q)}
  have aR : Ana R := by
    refine Ana.proj (S := {z : ((Ref × Sph) × Curve) × Q | z.2 ∈ D ∧ z.1 = ((see z.2.1, fpB Φ f (z.2.1, z.2.2.1)), lgB Φ f z.2)}) ?_
    exact (aD.preimage measurable_snd).inter
      (measurableSet_eq_fun measurable_fst ((m2.comp measurable_snd).prodMk ((meas_lgB X.mf).comp measurable_snd))).ana
  let V : Set (Ref × Sph) := {z | ∃ c, (z, c) ∈ R}
  have aV : Ana V := aR.proj
  have uniq : ∀ {z c c'}, (z, c) ∈ R → (z, c') ∈ R → c = c' := by
    rintro z c c' ⟨⟨y, a, b⟩, ⟨hy, ⟨h0, h1⟩, hs⟩, e⟩ ⟨⟨y', a', b'⟩, ⟨hy', ⟨h0', h1'⟩, hs'⟩, e'⟩
    have gy := sub y hy
    have gy' := sub y' hy'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain ⟨e1', e2'⟩ := Prod.ext_iff.1 e'
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (e1.symm.trans e1')
    change see y = see y' at e3
    change fpB Φ f (y, a) = fpB Φ f (y', a') at e4
    change fpB Φ f (y, a) ∈ (K (see y)).trace at h1
    change c = lgB Φ f (y, (a, b)) at e2
    change c' = lgB Φ f (y', (a', b')) at e2'
    rw [fpB_eq X gy] at h1 e4
    rw [fpB_eq X gy'] at e4
    rw [e2, e2', lgB_eq X gy, lgB_eq X gy']
    exact stop_leg T X hK gy gy' e3 h0 h0' h1 e4 ((stop_iff X gy a b).2 hs) ((stop_iff X gy' a' b').2 hs')
  let g : V → Curve := fun z => z.2.choose
  have hg : ∀ z : V, (z.1, g z) ∈ R := fun z => z.2.choose_spec
  have mg : Measurable g := by
    refine N11_4Rfc.meas_graph aV (R := {p : V × Curve | (p.1.1, p.2) ∈ R}) (aR.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      fun z c => ⟨fun h => uniq h (hg z), ?_⟩
    rintro rfl
    exact hg z
  obtain ⟨go, mgo, hgo⟩ : ∃ O : Ref × Sph → Curve, Measurable O ∧ g = O ∘ Subtype.val := Measurable.exists_eq_measurable_comp mg
  refine ⟨go, mgo, fun y hy r₀ h0 h1 => ?_⟩
  have gy := sub y hy
  obtain ⟨r₁, hs⟩ := stop_ex T X hK gy h0 h1
  have h2 : ((see y, fp (sd Φ) (φ y.1) r₀), leg (sd Φ) (φ y.1) r₀ r₁) ∈ R := by
    refine ⟨(y, (r₀, r₁)), ⟨hy, ⟨h0, ?_⟩, (stop_iff X gy r₀ r₁).1 hs⟩, ?_⟩
    · show fpB Φ f (y, r₀) ∈ _; rw [fpB_eq X gy]; exact h1
    · show _ = ((see y, fpB Φ f (y, r₀)), lgB Φ f (y, (r₀, r₁))); rw [fpB_eq X gy, lgB_eq X gy]
  refine ⟨r₁, hs, ?_⟩
  exact (congrFun hgo ⟨_, _, h2⟩).symm.trans (uniq (hg ⟨_, _, h2⟩) h2)

end IGBlueprint.Lib.N11_4Shg
