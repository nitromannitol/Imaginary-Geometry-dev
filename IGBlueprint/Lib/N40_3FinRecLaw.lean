import IGBlueprint.Lib.N29_12FinRuleB
import IGBlueprint.Lib.N27_5FinFam
import IGBlueprint.Lib.N40_3FinSpl

/-!
# Node 40.3: the conditional curves are ordinary flow lines

`cl` is the conditional law of the curve of a flow line, stopped at an exit, given the field near it. `ae_cl`: almost every
curve for this law is the curve of a ray of a field in a disc which looks near it like a good plane field. `ae_conic_cl`:
the same for the field of the cone on the sheets of the labelled discs. So a curve of positive conditional probability
is locally an ordinary flow line; the null sets for the list of the windows are fixed before the receiver is seen.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N27_5Fin (cl one_law exists_family)
open IGBlueprint.Lib.N43_1Fin (Pair Basis Reads)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {φ : ℝ} {w₀ : ℂ}

/-- The curve `e` is the curve, up to the exit from `w.1`, of a flow line from `z` of a field on a disc, which on `w.2` is
the field `y` and is congruent to a good plane field. -/
def Own (hk : flowing k) (hG : PlaneGraph (sd k)) (F : WPField (sd k).r → PlaneRay) (φ : ℝ) (w₀ : ℂ) (V : Window) (z : ℂ)
    (w : Window × Window) (y : Fld w.2) (e : Curve) : Prop :=
  ∃ (f : Fld V) (γ : Ray) (g : PlaneField), Pd hk hG φ z f γ ∧ Gd hk hG F φ w₀ g ∧ restrictField w.2 f = y ∧
    fieldCongr (sd k).r y (restrictField w.2 g) ∧ Reads V z γ w.1 e

theorem ae_cl (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (φ : ℝ) (w₀ : ℂ) {V : Window}
    (hV : Greenian V) (hVt : V ≠ ⊤) (hVc : IsConnected (points V)) (hcpt : IsCompact (closure (points V))) {z : ℂ}
    {w : Window × Window} (hw : Pair (points V) w) (hz : z ∈ points w.1) :
    ∀ᵐ x ∂gffLaw V 0, ∀ᵐ e ∂cl (sd k) z (φ * (sd k).σ) w.1 w.2 (restrictField w.2 x),
      Own hk hG F φ w₀ V z w (restrictField w.2 x) e := by
  have hp : (sd k).good := N28_4Fin.good hk
  have hin : insideCompactly w.2 V := hw.inside subset_rfl
  have hO : w.2 ≤ V := subset_closure.trans hin.2
  have hzV : z ∈ points V := hO (hw.ins.2 (subset_closure hz))
  have hne : (points w.2).Nonempty := ⟨z, hw.ins.2 (subset_closure hz)⟩
  obtain ⟨Λ, hΛ, hΛi⟩ := exists_family hk hV hVt hVc (fun _ => z) (fun _ => hzV) (fun _ => φ)
  have hprob : IsProbabilityMeasure Λ := hΛ.2.2.1
  have hlaw : Λ.map Prod.fst = (Background.proper V 0).law := hΛ.2.2.2.1.2
  have hlaw' : Λ.map Prod.fst = gffLaw V 0 := hlaw.trans (ite_eq_right hVt)
  have hr : Measurable (restrictField (U := V) w.2) := N25_2.measurable_restrictField hO
  -- the rays are fine
  have a1 : ∀ᵐ y ∂Λ, Pd hk hG φ z (y.1 : Fld V) (raysOf y 0) := by
    have h1 := typical_hb hk hG V z φ hzV hV hVc
    have h0 := hΛi 0
    rw [show (fun u : ℂ => (0 : ℂ → ℝ) (u + z) + φ * (Seed.flow k 0 0).σ) = fun _ => φ * chi k from
      funext fun u => zero_add _] at h0
    rw [← h0] at h1
    have h2 : ∀ᵐ y ∂Λ, (raysOf y 0, moveField (around V z) z (φ * chi k) y.1) ∈ hb hk hG V z φ := by
      refine ae_of_ae_map (f := fun y : Std V => (raysOf y 0, moveField (around V z) z (φ * chi k) y.1)) ?_ h1
      exact (((measurable_pi_iff.1 measurable_raysOf 0)).prodMk
        ((measurable_moveField around_maps).comp measurable_fst)).aemeasurable
    filter_upwards [h2] with e he
    obtain ⟨b1, b2, b3⟩ := he hcpt
    exact ⟨b1, b2, b3⟩
  -- the fields look like good plane fields
  have a2 : ∀ᵐ f ∂gffLaw V 0, ∃ g, Gd hk hG F φ w₀ g ∧
      fieldCongr (sd k).r (restrictField w.2 f) (restrictField w.2 g) := by
    let q : Fld w.2 → Prop := fun H => ∃ g, Gd hk hG F φ w₀ g ∧ fieldCongr (sd k).r H (restrictField w.2 g)
    have h1 : ∀ᵐ g ∂plaw (sd k), q (pf k w.2 g) :=
      (ae_gd frozen27_3 frozen27_5 @N28_2Proof.n28_2 hk hG hF φ w₀).mono fun g hg =>
        ⟨g, hg, fc_symm (pf_congr hk hne g)⟩
    exact (ae_local hk hV (m := 0) (fun _ _ => InnerProductSpace.harmonicAt_const 0) hin hne h1).mono
      fun f ⟨g, a, c⟩ => ⟨g, a, fc_trans (pf_congr hk hne f) c⟩
  rw [← hlaw'] at a2
  have a3 := ae_of_ae_map measurable_fst.aemeasurable a2
  obtain ⟨R, hR, h1, h2, -⟩ := one_law (V := V) (m := 0) (θ := φ) (γ := fun e => raysOf e 0) hp hΛ.2.1 hVt measurable_fst
    hlaw (measurable_pi_iff.1 measurable_raysOf 0) (hΛ.2.2.2.2.1 0) hw hz
  have hstd : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  have hstd' : StandardBorelSpace (Fld w.2) := LQGMetric.standardBorelSpace_distOn w.2
  have := N27_5Fin.cl_markov hp hw hz (φ * (sd k).σ)
  have hm : Measurable fun e : Std V => (restrictField w.2 e.1, R (raysOf e 0)) :=
    (hr.comp measurable_fst).prodMk (hR.comp (measurable_pi_iff.1 measurable_raysOf 0))
  have h3 : ∀ᵐ y ∂Λ.map fun e : Std V => (restrictField w.2 e.1, R (raysOf e 0)), Own hk hG F φ w₀ V z w y.1 y.2 := by
    refine ae_map_of_ae hm ?_
    filter_upwards [a1, a3, h1] with e b1 ⟨g, b2, b3⟩ b4
    exact ⟨_, _, g, b1, b2, rfl, b3, b4⟩
  have h4 := Measure.ae_ae_of_ae_compProd (h2.2.ae_le h3)
  have h5 := ae_of_ae_map (hr.comp measurable_fst).aemeasurable h4
  rw [← hlaw']
  have h6 : ∀ᵐ x ∂Λ.map Prod.fst, x ∈ {x : Fld V | ∀ᵐ e ∂cl (sd k) z (φ * (sd k).σ) w.1 w.2 (restrictField w.2 x),
      Own hk hG F φ w₀ V z w (restrictField w.2 x) e} := ae_map_of_ae measurable_fst h5
  exact h6

/-- The curves of the conditional laws on the sheets are ordinary flow lines. -/
def OwnAll {p : Seed} (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w₀ : ℂ)
    {ι : Type} (w : ι → Window × Window) (h : PlaneField) : Prop :=
  ∀ L : Lab, L.ok ⊤ → ∀ j l, closure (points (w l).2) ⊆ points L.win → rs j ∈ points (w l).1 →
    ∃ V : Window, points L.win ⊆ points V ∧
      ∀ᵐ e ∂cl (sd p.q) (rs j) (φ * (sd p.q).σ) (w l).1 (w l).2 (restrictField (w l).2 (L.sh.field L.win p h)),
        Own hk hG F φ w₀ V (rs j) (w l) (restrictField (w l).2 (L.sh.field L.win p h)) e

/-- **On the sheets of the cone** the curves of the conditional laws are ordinary flow lines. -/
theorem ae_conic_cl {p : Seed} (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    {F : WPField (sd p.q).r → PlaneRay} (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w₀ : ℂ) {ι : Type} [Countable ι]
    {w : ι → Window × Window} (hw : Basis (points ⊤) w) : ∀ᵐ h ∂wpField p.r, OwnAll hk hG F φ w₀ w h.rep := by
  refine of_plaw hp (?_ : ∀ᵐ h ∂plaw p, OwnAll hk hG F φ w₀ w h)
  unfold OwnAll
  refine ae_all_iff.2 fun L => ?_
  by_cases hL : L.ok ⊤
  swap
  · exact ae_of_all _ fun _ h => absurd h hL
  simp only [ae_all_iff]
  intro _ j l h1 h2
  obtain ⟨ρ', hρ, hsub⟩ := hL.wider
  have hρ0 : 0 < ρ' := hL.1.trans hρ
  set W := ballWin (ratC L.q) ρ' with hWd
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := ratC L.q) hρ0
  have hin : insideCompactly L.win W := inside_disc hρ
  have hLW : L.win ≤ W := subset_closure.trans hin.2
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC L.q) ρ' := fun h0 =>
    (hsub (Metric.ball_subset_closedBall h0)).2 rfl
  have hcpt : IsCompact (closure (points W)) := by
    rw [hWd, points_ball]
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  have hwW : Pair (points W) (w l) := (hw.pair l).mono (h1.trans hLW)
  have hwL : (w l).2 ≤ L.win := subset_closure.trans h1
  have a1 := ae_cl hk hG hF φ w₀ g1 g2 g3 hcpt hwW h2
  have hs1 : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  have hs2 : StandardBorelSpace (Fld L.win) := LQGMetric.standardBorelSpace_distOn L.win
  have hprob : IsProbabilityMeasure (gffLaw W 0) := N25_2.isProbabilityMeasure_gffLaw g1.2
    (continuousOn_const.locallyIntegrableOn W.isOpen.measurableSet)
  let q : Fld L.win → Prop := fun H => ∀ᵐ e ∂cl (sd p.q) (rs j) (φ * (sd p.q).σ) (w l).1 (w l).2 (restrictField (w l).2 H),
    Own hk hG F φ w₀ W (rs j) (w l) (restrictField (w l).2 H) e
  have a2 : ∀ᵐ T ∂gffLaw W 0, q (restrictField L.win T) := a1.mono fun T hT => by
    show ∀ᵐ e ∂_, _
    rw [restrict_restrict hwL hLW]; exact hT
  have a3 := ae_map_of_ae (N25_2.measurable_restrictField hLW) a2
  have hprob' := isProb_plaw hp
  have hid : HasLawOn (plaw p) (id : PlaneField → PlaneField) (Background.plane p.r).law := ⟨aemeasurable_id, Measure.map_id⟩
  have a4 := (field_ac hp (fits_conic hp) hid g1 (W := W) (fun _ _ => trivial) hL.ne hin.1 hin.2
    (l := L.sh) (discSheet_over hρ0 h0 L.N)).ae_le a3
  have hm : AEMeasurable (fun h : PlaneField => L.sh.field L.win p (id h)) (plaw p) :=
    ((N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField hL.le)).aemeasurable
  exact (ae_of_ae_map hm a4).mono fun h hh => ⟨W, hLW, hh⟩

end IGBlueprint.Lib.N40_3Fin
