import IGBlueprint.Lib.N30_4FinSMeC
import IGBlueprint.Lib.N5_3FinRecon

/-!
# Node 30.4, starts: the equation of the first piece is a Borel condition

`capMap_chart`: the map of the cap at the tip is a chart.  `measurable_capField`: the field in the cap is
a measurable function of the ray, the time and the field on a window which contains the image of the cap.
`exists_equation`: for one radius, the equation between the first piece and the cap graph is the trace
of a Borel set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N30_4FinSMe

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.PlaneTurn N21_2Fin

/-- The cap map at the tip is a conformal chart into the exterior, and the correction is continuous. -/
theorem capMap_chart {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) {R : ℝ}
    (hR : 0 < R) (hR' : 8 * R < 1) (z : ℂ) (θ : ℝ) :
    DifferentiableOn ℂ (fun u => e.capMap p s R u + z) (points (hCap (2 * R))) ∧
    InjOn (fun u => e.capMap p s R u + z) (points (hCap (2 * R))) ∧
    MapsTo (e.tipChart p s R).f (points (hCap (2 * R))) (N21_3.puncDisc : Set ℂ) ∧
    ContinuousOn (fun u => θ * p.σ + (e.tipChart p s R).correction p.q p.b u - e.chartTerm p s (e.capMap p s R u))
      (points (hCap (2 * R))) := by
  have hz : 8 * R < (tz e s).im := by rw [tz_im]; exact hR'
  obtain ⟨hd, hi, hm⟩ := opening_chart (-e.U s) (-e.V s) p.ρ (tz e s) R (tx e p s R) hR hz
  rw [PlaneTurn.points_punctured] at hm
  have hsub : points (hCap (2 * R)) ⊆ Metric.ball (0 : ℂ) (3 * R) := fun u hu => by
    have := (mem_of_points_hCap hu).2
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hF := N21_3.isConformalBijection_chart hf
  refine ⟨(hF.1.comp hd hm).add_const z, fun u hu u' hu' huu =>
    hi hu hu' (hF.2.injOn (hm hu) (hm hu') (add_right_cancel huu)), hm, ?_⟩
  exact (continuousOn_const.add ((continuousOn_correction (-e.U s) (-e.V s) p.ρ (tz e s) R (tx e p s R)
    hR hz p.q p.b).mono hsub)).sub ((continuousOn_chart p hf).2.comp hd.continuousOn hm)

/-- The cap at the tip is mapped into the window. -/
def Maps (p : Seed) (B : Window) (z : ℂ) (R : ℝ) (e : PlaneRay) (s : ℝ) : Prop :=
  ∀ u ∈ points (hCap (2 * R)), e.capMap p s R u + z ∈ points B

variable {Ω : Type} [MeasurableSpace Ω] {e : Ω → PlaneRay} {s : Ω → ℝ} (p : Seed)

theorem measurable_capField (he : Measurable e) (hs : Measurable s) (hr : ∀ ω, Rr (e ω) (s ω)) {R : ℝ}
    (hR : 0 < R) (hR' : 8 * R < 1) {B : Window} (z : ℂ) (θ : ℝ) (hm : ∀ ω, Maps p B z R (e ω) (s ω)) :
    Measurable fun q : Fld B × Ω => (e q.2).capField p (s q.2) R z θ q.1 := by
  obtain ⟨hU, hX⟩ := measurable_angles he hs hr
  have hc := fun ω => capMap_chart (hr ω).tip.1 p hR hR' z θ
  have hg : ∀ ω, N21_3.GoodRay (e ω) := fun ω => ⟨(hr ω).cont.1.2, (hr ω).lim⟩
  have hpt : ∀ u ∈ points (hCap (2 * R)), Measurable (fun ω => (e ω).capMap p (s ω) R u) ∧
      Measurable fun ω => (e ω).chartTerm p (s ω) ((e ω).capMap p (s ω) R u) := fun u hu =>
    measurable_chart_point p he (fun ω => (hr ω).cont) hs hg (fun ω => (hr ω).tip.1)
      (measurable_f p R hU hX (u := fun _ => u) measurable_const) fun ω => (hc ω).2.2.1 hu
  have h1 : ∀ u ∈ points (hCap (2 * R)), Measurable fun ω => (e ω).capMap p (s ω) R u + z :=
    fun u hu => (hpt u hu).1.add_const z
  have h2 : ∀ u ∈ points (hCap (2 * R)), Measurable fun ω => θ * p.σ + ((e ω).tipChart p (s ω) R).correction p.q p.b u -
      (e ω).chartTerm p (s ω) ((e ω).capMap p (s ω) R u) := fun u hu => by
    have hb : u ∈ ball (0 : ℂ) (3 * R) := by
      have := (mem_of_points_hCap hu).2
      rw [Metric.mem_ball, dist_zero_right]; linarith
    exact (measurable_const.add (measurable_corr p hU hX hR hR' p.q p.b hb)).sub (hpt u hu).2
  have h3 := measurable_pullAdd_chartFamily (U := B) (V := hCap (2 * R))
    (fun ω u => (e ω).capMap p (s ω) R u + z)
    (fun ω u => θ * p.σ + ((e ω).tipChart p (s ω) R).correction p.q p.b u -
      (e ω).chartTerm p (s ω) ((e ω).capMap p (s ω) R u))
    (fun ω => (hc ω).1) (fun ω => (hc ω).2.1) hm h1 (fun ω => (hc ω).2.2.2) h2
  exact h3

/-- The equation between the first piece in the cap of radius `R` and the cap graph. -/
def Eqn (p : Seed) {B : Window} (z : ℂ) (θ R : ℝ) (e : PlaneRay) (h : Fld B) (s : ℝ) : Prop :=
  (e.tipChart p s R).cut (e.inward s) =
    capGraph p.q ((e.tipChart p s R).word, R, ⟨hCap (2 * R), e.capField p s R z θ h⟩)

theorem measurable_pair {A C : Type} [MeasurableSpace A] [MeasurableSpace C] {F : A → Ω → C}
    (hF : Measurable fun q : A × Ω => F q.1 q.2) {h : Ω → A} (hh : Measurable h) : Measurable fun ω => F (h ω) ω :=
  hF.comp (hh.prodMk measurable_id)

theorem measurableSet_eqn (hG : Measurable (capGraph p.q)) (he : Measurable e) (hs : Measurable s)
    (hr : ∀ ω, Rr (e ω) (s ω)) {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) {B : Window} (z : ℂ) (θ : ℝ)
    (hm : ∀ ω, Maps p B z R (e ω) (s ω)) {h : Ω → Fld B} (hh : Measurable h) :
    MeasurableSet {ω | Eqn p z θ R (e ω) (h ω) (s ω)} := by
  obtain ⟨hU, hX⟩ := measurable_angles he hs hr
  have h1 : Measurable fun ω => (e ω).capField p (s ω) R z θ (h ω) :=
    measurable_pair (F := fun k ω => (e ω).capField p (s ω) R z θ k) (measurable_capField p he hs hr hR hR' z θ hm) hh
  have h2 : Measurable fun ω => ((((e ω).tipChart p (s ω) R).word, R,
      ⟨hCap (2 * R), (e ω).capField p (s ω) R z θ (h ω)⟩) : Word × ℝ × Patch) :=
    (measurable_tipWord p R hU hX).prodMk (measurable_const.prodMk
      ((N5_3Fin.measurable_mkPatch (hCap (2 * R))).comp h1))
  exact measurableSet_eq_fun (measurable_cut p he hs hr hR hR') (hG.comp h2)

/-- **One radius.** The equation is the trace of a Borel set. -/
theorem exists_equation (hG : Measurable (capGraph p.q)) (B : Window) (z : ℂ) (θ : ℝ) {R : ℝ} (hR : 0 < R)
    (hR' : 8 * R < 1) : ∃ S : Set (PlaneRay × Fld B × ℝ), MeasurableSet S ∧
      ∀ (e : PlaneRay) (h : Fld B) (s : ℝ), Rr e s → Maps p B z R e s → ((e, h, s) ∈ S ↔ Eqn p z θ R e h s) := by
  have h := measurableSet_eqn (Ω := {x : PlaneRay × Fld B × ℝ // Rr x.1 x.2.2 ∧ Maps p B z R x.1 x.2.2})
    (e := fun ω => ω.1.1) (s := fun ω => ω.1.2.2) p hG (measurable_fst.comp measurable_subtype_coe)
    ((measurable_snd.comp measurable_snd).comp measurable_subtype_coe) (fun ω => ω.2.1) hR hR' z θ (fun ω => ω.2.2)
    (h := fun ω => ω.1.2.1) ((measurable_fst.comp measurable_snd).comp measurable_subtype_coe)
  obtain ⟨S, hS, hSe⟩ := h
  exact ⟨S, hS, fun e h s h4 h5 => Set.ext_iff.1 hSe ⟨(e, h, s), h4, h5⟩⟩

end IGBlueprint.Lib.N30_4FinSMe
