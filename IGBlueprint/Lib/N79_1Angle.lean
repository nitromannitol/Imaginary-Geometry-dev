import IGBlueprint.Lib.N79_1Plane
import IGBlueprint.Lib.N79_1RayMember
import IGBlueprint.Lib.N28_4FinWin
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N22_1PlaneSplit
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N27_5ExitPullAC
import IGBlueprint.Lib.N31_8FinLocal
import IGBlueprint.S22
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N29_12FinTest
import IGBlueprint.Lib.N27_5TravelFixed
import IGBlueprint.Lib.N22_1AdmissibleBall
import Mathlib.Probability.Kernel.CondDistrib

/-!
Simple pieces of two disc rays of one angle do not branch, for any field on a window whose law modulo constants is
absolutely continuous with respect to the law of the plane field, and whose moved parts on the two discs are absolutely
continuous with respect to the field laws from which the two rays are read. The plane statement is
`N79_1Plane.ae_noBranch`; the ray is read by one measurable map of the field modulo constants.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric Topology

namespace IGBlueprint.Lib.N79_1Angle

open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1Nest
  IGBlueprint.Lib.N79_1Plane

/-- A property of the image holds for the image law once it holds almost everywhere upstairs. It need not be
measurable. -/
theorem ae_map_of_ae {Ω β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace β]
    [MeasurableEq β] {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → β} (hg : Measurable g) {Q : β → Prop}
    (h : ∀ᵐ ω ∂μ, Q (g ω)) : ∀ᵐ w ∂μ.map g, Q w := by
  obtain ⟨S, hSsub, hSm, hSae⟩ : ∃ S ⊆ {ω | Q (g ω)}, MeasurableSet S ∧ ∀ᵐ ω ∂μ, ω ∈ S := by
    refine ⟨(toMeasurable μ {ω | Q (g ω)}ᶜ)ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · exact compl_subset_comm.1 (subset_toMeasurable _ _)
    · rw [ae_iff]
      simp only [mem_compl_iff, not_not, ofPred_mem_eq, measure_toMeasurable]
      exact ae_iff.1 h
  have hA : MeasurableSet {p : β × Ω | p.2 ∈ S ∧ g p.2 = p.1} :=
    (measurable_snd hSm).inter (measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst)
  have h2 : ∀ᵐ p ∂(μ.map g) ⊗ₘ condDistrib id g μ, p.2 ∈ S ∧ g p.2 = p.1 := by
    rw [show (μ.map g) ⊗ₘ condDistrib id g μ = μ.map (fun a => (g a, a)) from
      compProd_map_condDistrib (X := g) (Y := id) hg.aemeasurable measurable_id.aemeasurable]
    have hpm : Measurable fun a => (g a, a) := hg.prodMk measurable_id
    rw [ae_map_iff hpm.aemeasurable hA]
    filter_upwards [hSae] with ω hω
    exact ⟨hω, rfl⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd h2] with w hw
  obtain ⟨ω, hω, he⟩ := hw.exists
  exact he ▸ hSsub hω

theorem pr_disc {a : ℂ} {d e : ℝ} (h0 : (0 : ℂ) ∈ ball a d) (h : d < e) : Pr (win (ball a d)) (win (ball a e)) := by
  have hd : 0 < d := pos_of_mem_ball h0
  have h0e : (0 : ℂ) ∈ ball a e := ball_subset_ball h.le h0
  refine ⟨by rw [N79_1.points_disc]; exact h0, ?_, ?_, N79_1.disc_compactly a hd h, ?_⟩
  · rw [N79_1.points_disc]; exact (convex_ball a d).isConnected ⟨0, h0⟩
  · rw [N79_1.points_disc]; exact (convex_ball a e).isConnected ⟨0, h0e⟩
  · rw [N79_1.points_disc, closure_ball a (hd.trans h).ne']; exact isCompact_closedBall a e

/-- The member of a disc ray, as a property of the map. -/
def Reads (q : ℝ) (V O U : Window) (z : ℂ) (F : Fld (around O z) → Curve) : Prop :=
  Measurable F ∧ ∀ᵐ x ∂exitJoint (.flow q 0 0) (fun _ => 0) (around V z) (around U z),
    F (restrictField (around O z) x.2) = x.1.exitPath (around V z)

/-- The law of the data of a disc ray, on the window on which the ray is read. -/
def dataLaw (q : ℝ) (V O U : Window) (z : ℂ) : Measure (Fld (around O z)) :=
  (exitJoint (.flow q 0 0) (fun _ => 0) (around V z) (around U z)).map fun x => restrictField (around O z) x.2

theorem r_pos {q : ℝ} (hq : flowing q) : 0 < (sd q).r :=
  have h := good hq
  mul_pos (by have := h.2; linarith) (div_pos Real.pi_pos (Real.sqrt_pos.2 h.1))

variable {q : ℝ} {a z : ℂ} {d e ε : ℝ}

/-- A member of a disc ray reads the ray from the field modulo constants. -/
theorem ae_reads (hq : flowing q) (hG : PlaneGraph (sd q)) (hz : z ∈ ball a d) (h1 : d < e) (h2 : e < ε)
    {F : Fld (around (win (ball a e)) z) → Curve}
    (hF : Reads q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z F) :
    ∀ᵐ T ∂dataLaw q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z,
      F T = lg hq hG (around (win (ball a d)) z) (around (win (ball a e)) z) (reduceField (sd q).r T) := by
  have hz0 : (0 : ℂ) ∈ ball (a - z) d := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa [norm_sub_rev] using hz
  have hpr : Pr (around (win (ball a d)) z) (around (win (ball a e)) z) := by
    rw [N79_1.around_disc, N79_1.around_disc]; exact pr_disc hz0 h1
  have hU : properData (around (win (ball a ε)) z) (fun _ => 0) := by
    rw [N79_1.around_disc]
    exact N79_1.disc_properData (ball_subset_ball (h1.trans h2).le hz0)
  have hO : insideCompactly (around (win (ball a e)) z) (around (win (ball a ε)) z) := by
    rw [N79_1.around_disc, N79_1.around_disc]
    exact N79_1.disc_compactly _ ((pos_of_mem_ball hz0).trans h1) h2
  have h3 := ae_exit_local hq hG hU hpr hO
  have hm : Measurable fun T : Fld (around (win (ball a e)) z) =>
      lg hq hG (around (win (ball a d)) z) (around (win (ball a e)) z) (reduceField (sd q).r T) :=
    (measurable_lg hq hG _ _).comp (N21_2Fin.measurable_reduce _)
  have hle : around (win (ball a e)) z ≤ around (win (ball a ε)) z := by
    rw [N79_1.around_disc, N79_1.around_disc]
    change points _ ⊆ points _
    rw [N79_1.points_disc, N79_1.points_disc]
    exact ball_subset_ball h2.le
  have hdm : Measurable fun x : ExitPair (around (win (ball a ε)) z) =>
      restrictField (around (win (ball a e)) z) x.2 := (N25_2.measurable_restrictField hle).comp measurable_snd
  refine (ae_map_iff hdm.aemeasurable (measurableSet_eq_fun hF.1 hm)).2 ?_
  filter_upwards [hF.2, h3] with x hx hy
  exact hx.trans hy.symm

/-- The canonical representative of the field on `X` modulo constants. -/
def code (r : ℝ) (X : Window) {B : Window} (h : Fld B) : Fld X := (reduceField r (restrictField X h)).rep

/-- The plane side reading of a disc ray from the canonical representative on a window `X`. -/
def read (hq : flowing q) (hG : PlaneGraph (sd q)) (c : ℝ) (a z : ℂ) (d e : ℝ) {X : Window} (w : Fld X) : Curve :=
  (lg hq hG (around (win (ball a d)) z) (around (win (ball a e)) z)
    (reduceField (sd q).r (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) w)))).map
      (translate z)

theorem mapsTo_around (a z : ℂ) (e : ℝ) :
    ∀ w ∈ points (around (win (ball a e)) z), w + z ∈ points (win (ball a e)) := by
  intro w hw
  rw [N79_1.around_disc, N79_1.points_disc, mem_ball_iff_norm] at hw
  rw [N79_1.points_disc, mem_ball_iff_norm]
  rwa [show w + z - a = w - (a - z) by ring]

/-- The moved field of the canonical representative is the moved field, modulo constants. -/
theorem reduce_move_code {r : ℝ} (hr : 0 < r) (c : ℝ) {X B : Window} (hXne : (points X).Nonempty)
    (hOne : (points (win (ball a e))).Nonempty) (hOX : win (ball a e) ≤ X) (hXB : X ≤ B) (h : Fld B) :
    reduceField r (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (code r X h))) =
      reduceField r (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) h)) := by
  have : Fact (points X).Nonempty := ⟨hXne⟩
  have h1 : reduceField r (code r X h) = reduceField r (restrictField X h) := N21_2Fin.reduce_rep hr _
  obtain ⟨j, hj⟩ := N21_2Fin.reduce_eq_iff.1 h1.symm
  rw [hj, N21_2.restrict_shift hOX, N21_2Fin.restrict_restrict hOX hXB]
  have h2 : ∀ g : Fld (win (ball a e)),
      moveField (around (win (ball a e)) z) z c (shift g (j * r)) =
        shift (moveField (around (win (ball a e)) z) z c g) (j * r) := fun g => by
    unfold moveField
    exact N21_2.pullAdd_shift_window (by fun_prop) (add_left_injective z).injOn (mapsTo_around a z e)
      continuousOn_const g _
  rw [h2]
  exact (Quot.sound ⟨j, rfl⟩).symm

/-- The reading of a disc ray from the plane field: almost surely it is the plane ray, stopped. -/
theorem ae_read_plane (hq : flowing q) (hG : PlaneGraph (sd q)) {F : WPField (sd q).r → PlaneRay}
    (hF : PlaneVersion (sd q) F) (θ c : ℝ) (hc : θ * (sd q).σ = c) (hz : z ∈ ball a d) (h1 : d < e)
    {X : Window} (hXne : (points X).Nonempty) (hOX : win (ball a e) ≤ X) :
    ∀ᵐ h ∂plaw (sd q), read hq hG c a z d e (code (sd q).r X h) =
      seen (ray F θ z h) z ((ray F θ z h).exitTime (around (win (ball a d)) z)) := by
  have hz0 : (0 : ℂ) ∈ ball (a - z) d := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa [norm_sub_rev] using hz
  have hpr : Pr (around (win (ball a d)) z) (around (win (ball a e)) z) := by
    rw [N79_1.around_disc, N79_1.around_disc]; exact pr_disc hz0 h1
  have h3 := ae_read (good hq) hF z c
    (Q := fun x => lg hq hG (around (win (ball a d)) z) (around (win (ball a e)) z)
      (x.2.part (around (win (ball a e)) z)) = x.1.exitPath (around (win (ball a d)) z))
    (ae_lg hq hG hpr)
  filter_upwards [h3] with h hh
  have hlg := hh
  have hOne : (points (win (ball a e))).Nonempty :=
    ⟨z, by rw [N79_1.points_disc]; exact ball_subset_ball h1.le hz⟩
  have hO'ne : (points (around (win (ball a e)) z)).Nonempty :=
    ⟨0, by rw [N79_1.around_disc, N79_1.points_disc]; exact ball_subset_ball h1.le hz0⟩
  have hpart : (nf (sd q).r z c h).part (around (win (ball a e)) z) =
      reduceField (sd q).r (moveField (around (win (ball a e)) z) z c
        (restrictField (win (ball a e)) (code (sd q).r X h))) := by
    rw [reduce_move_code (r_pos hq) c hXne hOne hOX le_top]
    have : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
    unfold nf
    obtain ⟨φ, hφ⟩ : ∃ φ : Test (⊤ : Window), mass φ = 1 := N21_2Fin.exists_mass_one ⟨0, trivial⟩
    rw [N21_2.part_reduce (r_pos hq) le_top hφ,
      N29_12Fin.restrict_moveField (U := ⊤) (V := ⊤) le_top (fun _ _ => trivial)]
    congr 1
    unfold moveField
    exact (N27_5.pullAdd_restrict_left (E := around (win (ball a e)) z) (V := win (ball a e)) le_top (by fun_prop)
      (add_left_injective z).injOn (mapsTo_around a z e) continuousOn_const h).symm
  unfold read seen ray
  rw [hc, ← hpart, hlg]
  rfl

/-- A property of the canonical representative which holds for the plane field holds for every field whose law modulo
constants on `X` is absolutely continuous with respect to it. -/
theorem ae_transfer {r : ℝ} (hr : 0 < r) {B X : Window} (hXne : (points X).Nonempty) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → Fld B} (hred : AEMeasurable (fun ω => reduceField r (restrictField X (T ω))) P)
    {p : Seed} (hp : p.good) (hpr : p.r = r)
    (hac : P.map (fun ω => reduceField r (restrictField X (T ω))) ≪ (wpField r).map fun f => f.part X)
    {Q : Fld X → Prop} (hplane : ∀ᵐ h ∂plaw p, Q (code r X h)) : ∀ᵐ ω ∂P, Q (code r X (T ω)) := by
  have : Fact (points X).Nonempty := ⟨hXne⟩
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have : StandardBorelSpace (Fld X) := LQGMetric.standardBorelSpace_distOn X
  have : IsProbabilityMeasure (plaw p) := N28_4Fin.isProb_plaw hp
  have hg : Measurable fun h : PlaneField => code r X h :=
    (N21_2Fin.measurable_rep hr).comp ((N21_2Fin.measurable_reduce _).comp (N25_2.measurable_restrictField le_top))
  have hdown := ae_map_of_ae hg hplane
  have hrep : Measurable fun x : ModField X r => x.rep := N21_2Fin.measurable_rep hr
  have hlaw : P.map (fun ω => code r X (T ω)) ≪ (plaw p).map fun h => code r X h := by
    have e1 : P.map (fun ω => code r X (T ω)) =
        (P.map (fun ω => reduceField r (restrictField X (T ω)))).map fun x => x.rep :=
      (AEMeasurable.map_map_of_aemeasurable hrep.aemeasurable hred).symm
    have e2 : (plaw p).map (fun h => code r X h) =
        ((wpField r).map fun f => f.part X).map fun x => x.rep := by
      have hw : wpField r = (plaw p).map (reduceField r) := by
        rw [← hpr, ← law_nf hp 0 0]
        congr 1
        funext h
        exact congrArg _ (N34_3.moveField_zero_zero h)
      have hq : Measurable fun f : WPField r => f.part X :=
        (N21_2Fin.measurable_reduce _).comp ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep hr))
      rw [hw, Measure.map_map hq (N21_2.measurable_reduce _), Measure.map_map hrep
        (hq.comp (N21_2.measurable_reduce _))]
      congr 1
      funext h
      have : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
      obtain ⟨φ, hφ⟩ : ∃ φ : Test (⊤ : Window), mass φ = 1 := N21_2Fin.exists_mass_one ⟨0, trivial⟩
      exact (congrArg ModField.rep (N21_2.part_reduce hr le_top hφ h)).symm
    rw [e1, e2]
    exact hac.map hrep
  have hcm : AEMeasurable (fun ω => code r X (T ω)) P := hrep.comp_aemeasurable hred
  exact ae_of_ae_map hcm (hlaw.ae_le hdown)

variable {a' z' : ℂ} {d' e' ε' : ℝ}

/-- **Simple pieces of two disc rays of one angle do not branch.** `T` is the field of that angle on a window `B`. Its
law modulo constants on `X`, which holds both reading discs, is absolutely continuous with respect to the plane field, and
its moved parts are absolutely continuous with respect to the two data laws. -/
theorem ae_noBranch_disc (hq : flowing q) (c : ℝ)
    (hz : z ∈ ball a d) (h1 : d < e) (h2 : e < ε) (hz' : z' ∈ ball a' d') (h1' : d' < e') (h2' : e' < ε')
    {F : Fld (around (win (ball a e)) z) → Curve}
    (hF : Reads q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z F)
    {F' : Fld (around (win (ball a' e')) z') → Curve}
    (hF' : Reads q (win (ball a' d')) (win (ball a' e')) (win (ball a' ε')) z' F')
    {B X : Window} (hOX : win (ball a e) ≤ X) (hOX' : win (ball a' e') ≤ X) (hXB : X ≤ B)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Fld B}
    (hred : AEMeasurable (fun ω => reduceField (sd q).r (restrictField X (T ω))) P)
    (hac : P.map (fun ω => reduceField (sd q).r (restrictField X (T ω))) ≪
      (wpField (sd q).r).map fun f => f.part X)
    (hm : AEMeasurable (fun ω => moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω))) P)
    (hma : P.map (fun ω => moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω))) ≪
      dataLaw q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z)
    (hm' : AEMeasurable
      (fun ω => moveField (around (win (ball a' e')) z') z' c (restrictField (win (ball a' e')) (T ω))) P)
    (hma' : P.map (fun ω => moveField (around (win (ball a' e')) z') z' c (restrictField (win (ball a' e')) (T ω))) ≪
      dataLaw q (win (ball a' d')) (win (ball a' e')) (win (ball a' ε')) z') :
    ∀ᵐ ω ∂P, ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      (((F (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω)))).map
        (translate z)).part u v).Simple →
      (((F' (moveField (around (win (ball a' e')) z') z' c (restrictField (win (ball a' e')) (T ω)))).map
        (translate z')).part u' v').Simple →
      NoBranch (((F (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω)))).map
        (translate z)).part u v)
        (((F' (moveField (around (win (ball a' e')) z') z' c (restrictField (win (ball a' e')) (T ω)))).map
          (translate z')).part u' v') := by
  have hn := IGBlueprint.n28_3 q 0 0 hq (N79_1.flow_zero hq)
  have hG : PlaneGraph (sd q) := hn.2.2.1
  obtain ⟨G, hGv⟩ := hn.2.2.2.1
  have hr := r_pos hq
  have hOne : (points (win (ball a e))).Nonempty :=
    ⟨z, by rw [N79_1.points_disc]; exact ball_subset_ball h1.le hz⟩
  have hOne' : (points (win (ball a' e'))).Nonempty :=
    ⟨z', by rw [N79_1.points_disc]; exact ball_subset_ball h1'.le hz'⟩
  have hXne : (points X).Nonempty := hOne.mono hOX
  have : Fact (points X).Nonempty := ⟨hXne⟩
  have hσ : (sd q).σ ≠ 0 := (show 0 < (sd q).σ from N28_4Fin.chi_pos' hq).ne'
  have hθ : c / (sd q).σ * (sd q).σ = c := div_mul_cancel₀ _ hσ
  set Q : Fld X → Prop := fun w => ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
    ((read hq hG c a z d e w).part u v).Simple → ((read hq hG c a' z' d' e' w).part u' v').Simple →
    NoBranch ((read hq hG c a z d e w).part u v) ((read hq hG c a' z' d' e' w).part u' v') with hQ
  have hplane : ∀ᵐ h ∂plaw (sd q), Q (code (sd q).r X h) := by
    filter_upwards [ae_noBranch hq hG hGv (c / (sd q).σ) z z',
      ae_read_plane hq hG hGv (c / (sd q).σ) c hθ hz h1 hXne hOX,
      ae_read_plane hq hG hGv (c / (sd q).σ) c hθ hz' h1' hXne hOX'] with h hh he he'
    simp only [hQ, he, he']
    exact hh _ _
  have hQP : ∀ᵐ ω ∂P, Q (code (sd q).r X (T ω)) :=
    ae_transfer hr hXne hred (good hq) rfl hac hplane
  have hRa := ae_of_ae_map hm (hma.ae_le (ae_reads hq hG hz h1 h2 hF))
  have hRa' := ae_of_ae_map hm' (hma'.ae_le (ae_reads hq hG hz' h1' h2' hF'))
  filter_upwards [hQP, hRa, hRa'] with ω hω hR hR'
  have he : (F (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω)))).map (translate z) =
      read hq hG c a z d e (code (sd q).r X (T ω)) := by
    rw [hR]; unfold read
    rw [reduce_move_code hr c hXne hOne hOX hXB]
  have he' : (F' (moveField (around (win (ball a' e')) z') z' c (restrictField (win (ball a' e')) (T ω)))).map
      (translate z') = read hq hG c a' z' d' e' (code (sd q).r X (T ω)) := by
    rw [hR']; unfold read
    rw [reduce_move_code hr c hXne hOne' hOX' hXB]
  rw [he, he']
  exact hω

/-! ### The field of an annular cut

`φ` is the conformal map from the strip coordinate, `β` the correction of the angle. -/

/-- A pullback is measurable as soon as the map is conformal on a slightly larger window. -/
theorem measurable_pull {N E E'' : Window} {g : ℂ → ℂ} {β : ℂ → ℝ} (hE : insideCompactly E E'')
    (hd : DifferentiableOn ℂ g (points E'')) (hi : InjOn g (points E''))
    (hmaps : MapsTo g (points E'') (points N)) (hβ : ContinuousOn β (points E)) :
    Measurable (pullAdd (U := N) E g β) := by
  have hEE'' : E ≤ E'' := fun w hw => hE.2 (subset_closure hw)
  have hd0 : ∀ w ∈ points E'', deriv g w ≠ 0 := fun w hw =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn E''.isOpen hd hi hw
  set V : Window := N4_1.imgWin E'' g hd hi with hVdef
  have hVN : V ≤ N := hmaps.image_subset
  have hβli : LocallyIntegrableOn β (points E) := hβ.locallyIntegrableOn E.isOpen.measurableSet
  set Φ : Fld V → Fld E := fun v =>
    restrictField E (distPullback (N4_1.bij_imgWin hd hi) v) + regular E β with hΦ
  have hfac : pullAdd (U := N) E g β = Φ ∘ restrictField (U := N) V := by
    funext T
    rw [N4_1.pullAdd_eq_pull hd hi hVN hEE'' hd0 hβli T]
    simp only [Function.comp_apply, hΦ, N25_2.restrictField_eq hVN]
    rfl
  rw [hfac]
  have hΦm : Measurable Φ := by
    exact (N25_2.measurable_add_fld (regular E β)).comp
      ((N25_2.measurable_restrictField hEE'').comp (measurable_distPullback (N4_1.bij_imgWin hd hi)))
  exact hΦm.comp (N25_2.measurable_restrictField hVN)

theorem harmonic_move {β : ℂ → ℝ} {a z : ℂ} {r : ℝ} (hβ : Harmonic (ball a r) β) (c : ℝ) :
    Harmonic (ball (a - z) r) fun w => β (w + z) + c := by
  intro x hx
  have hx' : x + z ∈ ball a r := by
    rw [mem_ball_iff_norm] at hx ⊢
    rwa [show x + z - a = x - (a - z) by ring]
  exact (N25_2.harmonicAt_comp_add (hβ (x + z) hx')).add (InnerProductSpace.harmonicAt_const c)

theorem maps_move (a z : ℂ) (r : ℝ) : MapsTo (fun w => w + z) (ball (a - z) r) (ball a r) := by
  intro w hw
  rw [mem_ball_iff_norm] at hw ⊢
  rwa [show w + z - a = w - (a - z) by ring]

/-- The moved parts of the pulled field on a disc have laws absolutely continuous with respect to the data law. -/
theorem moved_ac (hq : flowing q) (c : ℝ) {N : Window} (hN : LQGMetric.ZBAdmissible N) {m β : ℂ → ℝ} {φ : ℂ → ℂ}
    (hm : Harmonic (points N) m) (hz : z ∈ ball a d) (h1 : d < e) (h2 : e < ε)
    (hφ : DifferentiableOn ℂ φ (ball a ε)) (hi : InjOn φ (ball a ε)) (hmaps : MapsTo φ (ball a ε) (points N))
    (hβ : Harmonic (ball a ε) β) :
    AEMeasurable (fun h => moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h))
        (gffLaw N m) ∧
      (gffLaw N m).map (fun h => moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h)) ≪
        dataLaw q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z := by
  have hz0 : (0 : ℂ) ∈ ball (a - z) d := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa [norm_sub_rev] using hz
  have hd0 : 0 < d := pos_of_mem_ball hz0
  obtain ⟨f, hef, hfε⟩ := exists_between h2
  have he0 : 0 < e := hd0.trans h1
  have hf0 : 0 < f := he0.trans hef
  have hO : around (win (ball a e)) z = win (ball (a - z) e) := N79_1.around_disc a z e
  have hβc : ContinuousOn β (ball a e) :=
    (N25_2.continuousOn_of_harmonic hβ).mono (ball_subset_ball h2.le)
  have hme : (fun h => moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h)) =
      pullAdd (U := N) (around (win (ball a e)) z) (fun w => φ (w + z)) fun w => β (w + z) + c := by
    funext h
    have hpe : points (win (ball a e)) = ball a e := N79_1.points_disc a e
    have hsub : ball a e ⊆ ball a ε := ball_subset_ball h2.le
    unfold moveField
    exact N4_6FieldCompose.pullAdd_comp (W := around (win (ball a e)) z) (V := win (ball a e)) (f := φ) (a := β)
      (g := fun w => w + z) (b := fun _ => c) (by rw [hpe]; exact hφ.mono hsub) (by rw [hpe]; exact hi.mono hsub)
      (by rw [hpe]; exact hmaps.mono_left hsub) (by rw [hpe]; exact hβc) (by fun_prop)
      (add_left_injective z).injOn (mapsTo_around a z e) continuousOn_const h
  have hmapsm : MapsTo (fun w => w + z) (ball (a - z) ε) (ball a ε) := maps_move a z ε
  have hdm : DifferentiableOn ℂ (fun w => φ (w + z)) (ball (a - z) ε) :=
    hφ.comp (by fun_prop) hmapsm
  have him : InjOn (fun w => φ (w + z)) (ball (a - z) ε) := hi.comp (add_left_injective z).injOn hmapsm
  have hβm := harmonic_move (z := z) hβ c
  have hpt : ∀ r : ℝ, points (win (ball (a - z) r)) = ball (a - z) r := fun r => N79_1.points_disc _ r
  have hEE : insideCompactly (win (ball (a - z) e)) (win (ball (a - z) f)) := N79_1.disc_compactly _ he0 hef
  have hEE' : insideCompactly (win (ball (a - z) f)) (win (ball (a - z) ε)) := N79_1.disc_compactly _ hf0 hfε
  have hU : properData (win (ball (a - z) ε)) (fun _ => 0) :=
    N79_1.disc_properData (ball_subset_ball (h1.trans h2).le hz0)
  have hsubf : ball (a - z) f ⊆ ball (a - z) ε := ball_subset_ball hfε.le
  have hmeas : Measurable (pullAdd (U := N) (win (ball (a - z) e)) (fun w => φ (w + z)) fun w => β (w + z) + c) := by
    refine measurable_pull hEE ?_ ?_ ?_ ?_
    · rw [hpt]; exact hdm.mono hsubf
    · rw [hpt]; exact him.mono hsubf
    · rw [hpt]; exact (hmaps.comp hmapsm).mono_left hsubf
    · rw [hpt]; exact (N25_2.continuousOn_of_harmonic hβm).mono (ball_subset_ball h2.le)
  have hac := N27_5.exit_pull_ac (E := win (ball (a - z) e)) (E'' := win (ball (a - z) f))
    (E' := win (ball (a - z) ε)) (g := fun w => φ (w + z)) (β := fun w => β (w + z) + c) hN hm
    (by rw [hpt]; exact nonempty_ball.2 hf0) hEE hEE' hU.1.2 (by rw [hpt]; exact hdm) (by rw [hpt]; exact him)
    (by rw [hpt]; exact hmaps.comp hmapsm) (by rw [hpt]; exact hβm)
  have hdl : dataLaw q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z =
      (gffLaw (around (win (ball a ε)) z) fun _ => 0).map
        (restrictField (around (win (ball a e)) z)) := by
    have hU' : properData (around (win (ball a ε)) z) (fun _ => 0) := by rw [N79_1.around_disc]; exact hU
    have hV : exitWindow (around (win (ball a d)) z) (around (win (ball a ε)) z) := by
      rw [N79_1.around_disc, N79_1.around_disc]
      exact N79_1.disc_exitWindow hz0 (h1.trans h2)
    have hfield := N27_1.exitJoint_field (fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU) (p := sd q) (good hq)
      hU' hV (locallyIntegrableOn_const 0)
    have hle : around (win (ball a e)) z ≤ around (win (ball a ε)) z := by
      rw [N79_1.around_disc, N79_1.around_disc]
      change points _ ⊆ points _
      rw [N79_1.points_disc, N79_1.points_disc]
      exact ball_subset_ball h2.le
    unfold dataLaw
    rw [← hfield, Measure.map_map (N25_2.measurable_restrictField hle) measurable_snd]
    rfl
  rw [hme, hdl, hO, N79_1.around_disc a z ε]
  exact ⟨hmeas.aemeasurable, hac⟩

/-- The pulled field modulo constants on a window has a law absolutely continuous with respect to the plane field. -/
theorem red_ac {r : ℝ} (p : Seed) (hp : p.good) (hpr : p.r = r) {N B X X'' : Window}
    (hN : LQGMetric.ZBAdmissible N) (hB : LQGMetric.ZBAdmissible B) {m β : ℂ → ℝ} {φ : ℂ → ℂ}
    (hm : Harmonic (points N) m) (hX : insideCompactly X X'') (hX'' : insideCompactly X'' B)
    (hXne : (points X).Nonempty) (hφ : DifferentiableOn ℂ φ (points B)) (hi : InjOn φ (points B))
    (hmaps : MapsTo φ (points B) (points N)) (hβ : Harmonic (points B) β) :
    AEMeasurable (fun h => reduceField r (restrictField X (pullAdd B φ β h))) (gffLaw N m) ∧
      (gffLaw N m).map (fun h => reduceField r (restrictField X (pullAdd B φ β h))) ≪
        (wpField r).map fun f => f.part X := by
  have hXX : X ≤ X'' := fun w hw => hX.2 (subset_closure hw)
  have hXB'' : X'' ≤ B := fun w hw => hX''.2 (subset_closure hw)
  have hXB : X ≤ B := hXX.trans hXB''
  have hβc := N25_2.continuousOn_of_harmonic hβ
  have he : (fun h : Fld N => reduceField r (restrictField X (pullAdd B φ β h))) =
      fun h => reduceField r (pullAdd X φ β h) := by
    funext h
    rw [N21_2.restrictField_pullAdd hXB hφ hi hmaps hβc]
  have hmp : Measurable (pullAdd (U := N) X φ β) :=
    measurable_pull hX (hφ.mono hXB'') (hi.mono hXB'') (hmaps.mono_left hXB'') (hβc.mono hXB)
  have hmeas : Measurable fun h : Fld N => reduceField r (pullAdd X φ β h) :=
    (N21_2Fin.measurable_reduce r).comp hmp
  rw [he]
  refine ⟨hmeas.aemeasurable, ?_⟩
  have h1 := N27_5.exit_pull_ac (E := X) (E'' := X'') (E' := B) (g := φ) (β := β) hN hm
    (hXne.mono hXX) hX hX'' hB hφ hi hmaps hβ
  have hXi : insideCompactly X B := ⟨hX.1, (hX.2.trans (subset_closure.trans hX''.2))⟩
  have h2 := (N31_8Fin.local_ac hp (P := gffLaw B fun _ => 0) (h := fun x => x) (U := B) (V := X)
    ⟨(hXne.mono hXB), hB⟩ (fun x _ => InnerProductSpace.harmonicAt_const 0)
    ⟨aemeasurable_id, Measure.map_id⟩ hXB hXi hXne).2
  rw [hpr] at h2
  have h3 := h1.map (N21_2Fin.measurable_reduce (V := X) r)
  rw [Measure.map_map (N21_2Fin.measurable_reduce r) hmp,
    Measure.map_map (N21_2Fin.measurable_reduce r) (N25_2.measurable_restrictField hXB)] at h3
  exact h3.trans h2

/-- A stopped ray stays in the closure of the disc until it leaves. -/
theorem seen_mem {e : PlaneRay} (hR : Ridge (pos e z) z) (hz0 : (0 : ℂ) ∈ ball (a - z) d) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) : ∀ c ∈ Icc (0 : ℝ) 1,
      ((seen e z (e.exitTime (win (ball (a - z) d)))).part u v).run c ∈ pt '' closedBall a d := by
  set T := e.exitTime (win (ball (a - z) d)) with hT
  set S : Set ℝ := {s | e.η s ∉ points (win (ball (a - z) d))} with hS
  have hTS : T = sInf S := rfl
  have hη : Continuous e.η := by
    have := hR.cont.sub (continuous_const (y := z))
    refine this.congr fun t => ?_
    simp [pos]
  have hmem : ∀ t ≤ T, e.η t ∈ closedBall (a - z) d := by
    have hlt : ∀ s, s < T → e.η s ∈ ball (a - z) d := by
      intro s hs
      by_cases hne : S.Nonempty
      · have h0 : Tendsto e.η atBot (𝓝 0) := by
          have := hR.bot.sub_const z
          rw [sub_self] at this
          refine this.congr fun t => ?_
          simp [pos]
        obtain ⟨M, hM⟩ := eventually_atBot.1 (h0.eventually (isOpen_ball.mem_nhds hz0))
        have hbb : BddBelow S := ⟨M, fun t ht => le_of_not_gt fun hlt => ht (by
          rw [N79_1.points_disc]; exact hM t hlt.le)⟩
        have := notMem_of_lt_csInf (hTS ▸ hs) hbb
        rw [hS, mem_ofPred_eq, not_not, N79_1.points_disc] at this
        exact this
      · have : s ∉ S := fun h => hne ⟨s, h⟩
        rw [hS, mem_ofPred_eq, not_not, N79_1.points_disc] at this
        exact this
    intro t ht
    have h1 : Iio T ⊆ e.η ⁻¹' closedBall (a - z) d := fun s hs => ball_subset_closedBall (hlt s hs)
    have h2 := (isClosed_closedBall.preimage hη).closure_subset_iff.2 h1
    rw [closure_Iio] at h2
    exact h2 ht
  obtain ⟨τ, -, -, hτ⟩ := seen_part (e := e) hR T hu huv hv
  have hcl : IsClosed (pt '' closedBall a d) :=
    ((isCompact_closedBall a d).image OnePoint.continuous_coe).isClosed
  have h1 : Ioc (0 : ℝ) 1 ⊆ (((seen e z T).part u v).run) ⁻¹' (pt '' closedBall a d) := by
    intro c hc
    rw [mem_preimage, (hτ c hc).1]
    refine mem_image_of_mem _ ?_
    have h3 := hmem _ (hτ c hc).2
    rw [mem_closedBall_iff_norm] at h3 ⊢
    show ‖e.η (τ c) + z - a‖ ≤ d
    rwa [show e.η (τ c) + z - a = e.η (τ c) - (a - z) by ring]
  have h2 := (hcl.preimage (N17_2Window.continuous_run ((seen e z T).part u v))).closure_subset_iff.2 h1
  rw [closure_Ioc zero_ne_one] at h2
  exact fun c hc => h2 hc

/-- **Simple pieces of two disc rays of one angle do not branch, for the field of an annular cut.** `N` is the annular
window, `φ` the conformal map from the strip coordinate and `β` the correction of the angle. -/
theorem ae_noBranch_annulus (hq : flowing q) (c : ℝ) {N : Window} (hN : LQGMetric.ZBAdmissible N) {m β : ℂ → ℝ}
    {φ : ℂ → ℂ} (hm : Harmonic (points N) m)
    (hz : z ∈ ball a d) (h1 : d < e) (h2 : e < ε) (hz' : z' ∈ ball a' d') (h1' : d' < e') (h2' : e' < ε')
    (hφ : DifferentiableOn ℂ φ (ball a ε)) (hφ' : DifferentiableOn ℂ φ (ball a' ε'))
    (hi : InjOn φ (ball a ε)) (hi' : InjOn φ (ball a' ε'))
    (hij : (closedBall a d ∩ closedBall a' d').Nonempty → InjOn φ (ball a ε ∪ ball a' ε'))
    (hmaps : MapsTo φ (ball a ε) (points N)) (hmaps' : MapsTo φ (ball a' ε') (points N))
    (hβ : Harmonic (ball a ε) β) (hβ' : Harmonic (ball a' ε') β)
    {F : Fld (around (win (ball a e)) z) → Curve}
    (hF : Reads q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z F)
    {F' : Fld (around (win (ball a' e')) z') → Curve}
    (hF' : Reads q (win (ball a' d')) (win (ball a' e')) (win (ball a' ε')) z' F') :
    ∀ᵐ h ∂gffLaw N m, ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      (((F (moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h))).map
        (translate z)).part u v).Simple →
      (((F' (moveField (around (win (ball a' e')) z') z' c (pullAdd (win (ball a' e')) φ β h))).map
        (translate z')).part u' v').Simple →
      NoBranch (((F (moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h))).map
        (translate z)).part u v)
        (((F' (moveField (around (win (ball a' e')) z') z' c (pullAdd (win (ball a' e')) φ β h))).map
          (translate z')).part u' v') := by
  have hmv := moved_ac hq c hN hm hz h1 h2 hφ hi hmaps hβ
  have hmv' := moved_ac hq c hN hm hz' h1' h2' hφ' hi' hmaps' hβ'
  have hpt : ∀ (x : ℂ) (r : ℝ), points (win (ball x r)) = ball x r := N79_1.points_disc
  have hd0 : 0 < d := pos_of_mem_ball hz
  have hd0' : 0 < d' := pos_of_mem_ball hz'
  have he0 : 0 < e := hd0.trans h1
  have he0' : 0 < e' := hd0'.trans h1'
  obtain ⟨f, hef, hfε⟩ := exists_between h2
  obtain ⟨f', hef', hfε'⟩ := exists_between h2'
  have hf0 : 0 < f := he0.trans hef
  have hf0' : 0 < f' := he0'.trans hef'
  have hfar : ∀ (x : ℂ) (r : ℝ), 0 < r → ∀ U : Window, points U ⊆ ball x r → LQGMetric.ZBAdmissible U := by
    intro x r hr U hU
    have hd : Disjoint (points U) (ball (x + ((r + 1 : ℝ) : ℂ)) 1) := by
      refine Disjoint.mono_left hU (ball_disjoint_ball ?_)
      rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact N22_1.zbAdmissible_of_disjoint_ball one_pos hd
  by_cases hov : (closedBall a d ∩ closedBall a' d').Nonempty
  · have hi2 := hij hov
    set B : Window := win (ball a ε ∪ ball a' ε') with hBdef
    set X : Window := win (ball a e ∪ ball a' e') with hXdef
    set X'' : Window := win (ball a f ∪ ball a' f') with hX''def
    have hPB : points B = ball a ε ∪ ball a' ε' := (isOpen_ball.union isOpen_ball).interior_eq
    have hPX : points X = ball a e ∪ ball a' e' := (isOpen_ball.union isOpen_ball).interior_eq
    have hPX'' : points X'' = ball a f ∪ ball a' f' := (isOpen_ball.union isOpen_ball).interior_eq
    have hcomp : ∀ r r' s s' : ℝ, 0 < r → 0 < r' → r < s → r' < s' →
        IsCompact (closure (ball a r ∪ ball a' r')) ∧ closure (ball a r ∪ ball a' r') ⊆ ball a s ∪ ball a' s' := by
      intro r r' s s' hr hr' hrs hrs'
      rw [closure_union, closure_ball a hr.ne', closure_ball a' hr'.ne']
      exact ⟨(isCompact_closedBall a r).union (isCompact_closedBall a' r'),
        union_subset_union (closedBall_subset_ball hrs) (closedBall_subset_ball hrs')⟩
    have hX : insideCompactly X X'' := by
      unfold insideCompactly; rw [hPX, hPX'']; exact hcomp _ _ _ _ he0 he0' hef hef'
    have hX'' : insideCompactly X'' B := by
      unfold insideCompactly; rw [hPX'', hPB]; exact hcomp _ _ _ _ hf0 hf0' hfε hfε'
    have hB : LQGMetric.ZBAdmissible B := by
      have hε0 : 0 < ε := he0.trans h2
      have hε0' : 0 < ε' := he0'.trans h2'
      refine hfar a (ε + ε' + dist a' a) (by positivity) B ?_
      rw [hPB]
      refine union_subset (ball_subset_ball ?_) (ball_subset_ball' ?_)
      · linarith [dist_nonneg (x := a') (y := a)]
      · linarith
    have hφB : DifferentiableOn ℂ φ (points B) := by
      rw [hPB]; exact hφ.union_of_isOpen hφ' isOpen_ball isOpen_ball
    have hiB : InjOn φ (points B) := by rw [hPB]; exact hi2
    have hmB : MapsTo φ (points B) (points N) := by rw [hPB]; exact hmaps.union hmaps'
    have hβB : Harmonic (points B) β := by
      rw [hPB]; exact fun x hx => hx.elim (hβ x) (hβ' x)
    have hXne : (points X).Nonempty := ⟨z, by rw [hPX]; exact Or.inl (ball_subset_ball h1.le hz)⟩
    have hOX : win (ball a e) ≤ X := by
      change points _ ⊆ points _; rw [hpt, hPX]; exact subset_union_left
    have hOX' : win (ball a' e') ≤ X := by
      change points _ ⊆ points _; rw [hpt, hPX]; exact subset_union_right
    have hXB : X ≤ B := by
      change points _ ⊆ points _; rw [hPX, hPB]
      exact union_subset_union (ball_subset_ball h2.le) (ball_subset_ball h2'.le)
    have hred := red_ac (sd q) (good hq) rfl hN hB hm hX hX'' hXne hφB hiB hmB hβB
    have hres : ∀ (O : Window), O ≤ B → ∀ h : Fld N, restrictField O (pullAdd B φ β h) = pullAdd O φ β h :=
      fun O hO h => N21_2.restrictField_pullAdd hO hφB hiB hmB (N25_2.continuousOn_of_harmonic hβB) h
    have h3 := ae_noBranch_disc hq c hz h1 h2 hz' h1' h2' hF hF' (B := B) (X := X) hOX hOX' hXB
      (P := gffLaw N m) (T := fun h => pullAdd B φ β h) hred.1 hred.2
    simp only [hres _ (hOX.trans hXB), hres _ (hOX'.trans hXB)] at h3
    exact h3 hmv.1 hmv.2 hmv'.1 hmv'.2
  · have hn := IGBlueprint.n28_3 q 0 0 hq (N79_1.flow_zero hq)
    have hG : PlaneGraph (sd q) := hn.2.2.1
    obtain ⟨G, hGv⟩ := hn.2.2.2.1
    have hr := r_pos hq
    have hσ : (sd q).σ ≠ 0 := (show 0 < (sd q).σ from N28_4Fin.chi_pos' hq).ne'
    have hθ : c / (sd q).σ * (sd q).σ = c := div_mul_cancel₀ _ hσ
    have hin : ∀ {a z : ℂ} {d e ε : ℝ}, z ∈ ball a d → d < e → e < ε → DifferentiableOn ℂ φ (ball a ε) →
        InjOn φ (ball a ε) → MapsTo φ (ball a ε) (points N) → Harmonic (ball a ε) β →
        ∀ F : Fld (around (win (ball a e)) z) → Curve,
        Reads q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z F →
        AEMeasurable (fun h => moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h))
          (gffLaw N m) →
        (gffLaw N m).map (fun h => moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h)) ≪
          dataLaw q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z →
        ∀ᵐ h ∂gffLaw N m, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
          (((F (moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h))).map
            (translate z)).part u v).run t ∈ pt '' closedBall a d := by
      intro a z d e ε hz h1 h2 hφ hi hmaps hβ F hF hmm hma
      have hz0 : (0 : ℂ) ∈ ball (a - z) d := by
        rw [mem_ball_iff_norm] at hz ⊢
        simpa [norm_sub_rev] using hz
      have he0 : 0 < e := (pos_of_mem_ball hz).trans h1
      obtain ⟨f, hef, hfε⟩ := exists_between h2
      have hPO : points (win (ball a e)) = ball a e := hpt _ _
      have hsub : ball a e ⊆ ball a ε := ball_subset_ball h2.le
      have hOne : (points (win (ball a e))).Nonempty := ⟨z, by rw [hPO]; exact ball_subset_ball h1.le hz⟩
      obtain ⟨g, heg, hgf⟩ := exists_between hef
      have hred := red_ac (sd q) (good hq) rfl (N := N) (B := win (ball a ε)) (X := (win (ball a e))) (X'' := win (ball a g))
        (m := m) (β := β) (φ := φ) hN (hfar a ε (he0.trans h2) _ (hpt _ _).le) hm
        (N79_1.disc_compactly a he0 heg) (N79_1.disc_compactly a (he0.trans heg) (hgf.trans hfε)) hOne
        (by rw [hpt]; exact hφ) (by rw [hpt]; exact hi) (by rw [hpt]; exact hmaps) (by rw [hpt]; exact hβ)
      have hOB : (win (ball a e)) ≤ win (ball a ε) := by change points _ ⊆ points _; rw [hPO, hpt]; exact hsub
      have hres : ∀ h : Fld N, restrictField (win (ball a e)) (pullAdd (win (ball a ε)) φ β h) = pullAdd (win (ball a e)) φ β h := fun h =>
        N21_2.restrictField_pullAdd hOB (by rw [hpt]; exact hφ) (by rw [hpt]; exact hi)
          (by rw [hpt]; exact hmaps) (by rw [hpt]; exact N25_2.continuousOn_of_harmonic hβ) h
      have hQ := ae_transfer hr hOne hred.1 (good hq) rfl hred.2
        (Q := fun w => ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
          ((read hq hG c a z d e w).part u v).run t ∈ pt '' closedBall a d)
        (by
          filter_upwards [ae_read_plane hq hG hGv (c / (sd q).σ) c hθ hz h1 (X := (win (ball a e))) hOne le_rfl,
            ae_ray hq hGv (c / (sd q).σ) z] with h he hR u v hu huv hv
          rw [he, N79_1.around_disc]
          exact seen_mem (hR.ridge z) hz0 hu huv hv)
      have hRa := ae_of_ae_map hmm (hma.ae_le (ae_reads hq hG hz h1 h2 hF))
      filter_upwards [hQ, hRa] with h hh hR u v hu huv hv t ht
      have he : (F (moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h))).map (translate z) =
          read hq hG c a z d e (code (sd q).r (win (ball a e)) (pullAdd (win (ball a ε)) φ β h)) := by
        rw [hR]; unfold read
        rw [reduce_move_code hr c hOne hOne le_rfl hOB, hres]
      rw [he]
      exact hh u v hu huv hv t ht
    have hA := hin hz h1 h2 hφ hi hmaps hβ F hF hmv.1 hmv.2
    have hA' := hin hz' h1' h2' hφ' hi' hmaps' hβ' F' hF' hmv'.1 hmv'.2
    filter_upwards [hA, hA'] with h hh hh' u v u' v' hu huv hv hu' huv' hv' _ _
    intro p0 p q0 q' hp0 hpp hp1 hq0 hqq hq1 _ hst
    exfalso
    obtain ⟨x, hx, hxe⟩ := hh u v hu huv hv p0 ⟨hp0, (hpp.trans hp1).le⟩
    obtain ⟨y, hy, hye⟩ := hh' u' v' hu' huv' hv' q0 ⟨hq0, (hqq.trans hq1).le⟩
    have : x = y := OnePoint.coe_injective (hxe.trans (hst.trans hye.symm))
    exact hov ⟨x, hx, this ▸ hy⟩

end IGBlueprint.Lib.N79_1Angle
