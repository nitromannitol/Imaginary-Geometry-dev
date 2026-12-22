import IGBlueprint.Lib.N31_3FinProper
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.S28Graph

/-!
# Node 31.3: the first family determines the additional rays

`determination_of`: the trace from the seed `w i` up to a level of the exhaustion is the limit of the traces from close seeds
of the first family, stopped at the same centred window. Each of these is read from the geometry of the first family.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Prop

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U A B : Window} {m : ℂ → ℝ} {k θ : ℝ} {z₀ : ℂ}

/-- The law of the ray from one seed with the field seen from it. -/
theorem sample_law {h : Ω → Fld U} {γ : Ω → Ray} (hm : properMean U m)
    (hs : RaySample (.proper U m) (sd k) P z₀ θ h γ) :
    HasLawOn P (fun x => (γ x, moveField (around U z₀) z₀ (θ * (sd k).σ) (h x)))
      (maximal (sd k) (around U z₀) fun w => m (w + z₀) + θ * (sd k).σ) := by
  have h1 := hs.2.2
  dsimp only at h1
  rwa [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hm.2.1)] at h1

theorem sample_data {h : Ω → Fld U} {γ : Ω → Ray} (hm : properMean U m)
    (hs : RaySample (.proper U m) (sd k) P z₀ θ h γ) :
    properData (around U z₀) fun w => m (w + z₀) + θ * (sd k).σ :=
  N30_2Around.properData_around _ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 hs.1

/-- Almost surely the ray is regular. -/
theorem sample_rg {h : Ω → Fld U} {γ : Ω → Ray} (hk : flowing k) (hm : properMean U m)
    (hs : RaySample (.proper U m) (sd k) P z₀ θ h γ) : ∀ᵐ x ∂P, N25_1Fin.Rg (sd k) (around U z₀) (γ x) :=
  N25_1Fin.rg_proper (N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) (sample_data hm hs)) (sample_law hm hs)

theorem exhausts_around (hm : properMean U m) (hz : z₀ ∈ points U) :
    Exhausts (around U z₀) (exhauster (around U z₀)) :=
  Classical.epsilon_spec (N22_1Fin.exists_exhausts_of_proper
    (N30_2Around.properData_around 0 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 hz))

/-- A level of the exhaustion is the stopped ray at this level. -/
theorem stop_level {p : Seed} {V : Window} {g : Ray} (h : N25_1Fin.Rg p V g) (n : ℕ) :
    Ray.stop V (exhauster V n) g = g n := by
  rw [h.stop_eq (h.ex.1 n).1.1 (h.ex.1 n).1.2.2 subset_rfl]
  exact (h.cons n).1.2.2

attribute [-instance] curveTopology in
theorem limitCurve_of {G : ℕ → Curve} {a : Curve} (h : directedLimit atTop G a) : CurveMeas.limitCurve G = a := by
  have h1 : directedLimit atTop G (CurveMeas.limitCurve G) :=
    Classical.epsilon_spec (p := fun c => directedLimit atTop G c) ⟨a, h⟩
  exact tendsto_nhds_unique ((CurveMeas.directedLimit_iff G _).1 h1) ((CurveMeas.directedLimit_iff G a).1 h)

/-- **One level of one additional ray.** -/
theorem read_level (hT : TraceShiftProper) (hE : ExitFromGeometry) (hk : flowing k) (hm : properMean U m) {z : ℕ → ℂ}
    (hd : denseList U z) (θ : ℝ) {w₀ : ℂ} (hw : w₀ ∈ points U) (n : ℕ) :
    ∃ f : (ℕ → OpenPath) → Curve, Measurable f ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld U) (γ : Ω → ℕ → Ray) (δ : Ω → Ray),
        SameField (.proper U m) k P z (fun _ => θ) h γ → RaySample (.proper U m) (sd k) P w₀ θ h δ →
        ∀ᵐ x ∂P, f (geometries U z (γ x)) = Ray.geometry U w₀ (δ x) n := by
  classical
  have hp := good hk
  have hq : (sd k).q < 4 := hk.2
  have hG : PlaneGraph (sd k) := (IGBlueprint.n28_3 k 0 0 hk (by linarith [chi_pos' hk])).2.2.1
  set W := around U w₀ with hW
  have hex : Exhausts W (exhauster W) := exhausts_around hm hw
  set A := exhauster W n with hA
  set B := exhauster W (n + 1) with hB
  have hPr : Pr A B := ⟨(hex.1 n).1.1, (hex.1 n).1.2.1, (hex.1 (n + 1)).1.2.1, (hex.1 n).2, (hex.1 (n + 1)).1.2.2.1⟩
  have hBW : insideCompactly B W := (hex.1 (n + 1)).1.2.2
  have hBne : (points B).Nonempty := ⟨0, (hex.1 (n + 1)).1.1⟩
  obtain ⟨G, hGr⟩ := exists_reads hp hG hPr
  -- close seeds of the first family
  obtain ⟨y, hy, hyt⟩ := mem_closure_iff_seq_limit.1 (hd.2 hw)
  choose s hs using hy
  obtain rfl : (fun j => z (s j)) = y := funext hs
  obtain ⟨O, hO, -, -, N, hN⟩ := exists_common hBW hBne hyt
  have hin : ∀ j ≥ N, insideCompactly B (around U (z (s j))) := fun j hj => by
    refine ⟨hBW.1, fun b hb => N25_1Fin.mem_around.2 (hO.2 ?_)⟩
    have hc : Continuous fun b : ℂ => b + z (s j) := continuous_id.add continuous_const
    exact map_mem_closure (f := fun b : ℂ => b + z (s j)) hc hb (hN j hj)
  set c := θ * (sd k).σ with hc
  obtain ⟨φ, hφ, hconv⟩ := hT (sd k) hp U m hm B G hGr.meas hBne c w₀ _ hBW hyt
  let q : ℕ → ℕ := fun l => φ (l + N)
  have hqN : ∀ l, N ≤ q l := fun l => (Nat.le_add_left _ _).trans (hφ.id_le _)
  have hAin : ∀ l, exitWindow A (around U (z (s (q l)))) := fun l =>
    ⟨hPr.1, hPr.2.1, hPr.2.2.2.1.1, (hPr.2.2.2.1.2.trans subset_closure).trans (hin _ (hqN l)).2⟩
  choose κ hκ hκe using fun l => hE U A (z (s (q l))) (hAin l)
  refine ⟨fun Z => (CurveMeas.limitCurve fun l => κ l (Z (s (q l)))).map (translate w₀), ?_, ?_⟩
  · refine (N26_3Fin.measurable_mapCurve (N30_2Trace.continuous_translate w₀)).comp ?_
    exact CurveMeas.measurable_limitCurve.comp
      (measurable_pi_iff.2 fun l => (hκ l).comp (measurable_pi_apply (s (q l))))
  intro Ω _ P h γ δ hs1 hs2
  have hh : HasLawOn P h (gffLaw U m) := by
    have h1 := hs1.2.2.2.1
    rwa [Background.law, ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hm.2.1)] at h1
  have h1 : ∀ᵐ x ∂P, directedLimit atTop (fun l => G (lf (sd k) U B (z (s (φ l))) c (h x))) (G (lf (sd k) U B w₀ c (h x))) := by
    rw [← hh.2] at hconv
    exact ae_of_ae_map hh.1 hconv
  have h2 : ∀ᵐ x ∂P, ∀ l, G (lf (sd k) U B (z (s (q l))) c (h x)) = κ l (geometries U z (γ x) (s (q l))) := by
    rw [ae_all_iff]; intro l
    have hsl := hs1.2.2.2.2 (s (q l))
    filter_upwards [hGr.proper hp hq (sample_data hm hsl) hPr (hin _ (hqN l)) (sample_law hm hsl),
      sample_rg hk hm hsl] with x h1 h2
    exact h1.trans (hκe l _ _ h2).symm
  filter_upwards [h1, h2, hGr.proper hp hq (sample_data hm hs2) hPr hBW (sample_law hm hs2), sample_rg hk hm hs2]
    with x x1 x2 x3 x4
  have x5 : G (lf (sd k) U B w₀ c (h x)) = (δ x n).exitPath A := by
    refine x3.trans ?_
    rw [stop_level x4]
  have x6 : directedLimit atTop (fun l => κ l (geometries U z (γ x) (s (q l)))) ((δ x n).exitPath A) := by
    rw [← x5]
    refine (x1.comp (tendsto_add_atTop_nat N)).congr fun l => ?_
    exact congrArg (fun e => Curve.fd e (G (lf (sd k) U B w₀ c (h x)))) (x2 l)
  show (CurveMeas.limitCurve fun l => κ l (geometries U z (γ x) (s (q l)))).map (translate w₀) = _
  rw [limitCurve_of x6]
  rfl

/-- **Determination.** -/
theorem determination_of (hT : TraceShiftProper) (hE : ExitFromGeometry) : Determination := by
  intro U m k θ z w
  by_cases hb : flowing k ∧ properMean U m ∧ denseList U z ∧ ∀ i, w i ∈ points U
  · obtain ⟨hk, hm, hd, hw⟩ := hb
    choose f hf hfe using fun i n => read_level hT hE hk hm hd θ (hw i) n
    refine ⟨fun Z i n => f i n Z, measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun n => hf i n, ?_⟩
    intro Ω _ P a ha
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun n =>
      hfe i n P a.field a.dense (fun x => a.extra x i) ha.2.2.1 (ha.2.2.2.2.2.2.2 i)] with x hx
    exact funext fun i => funext fun n => hx i n
  · refine ⟨fun Z => Z, measurable_id, fun P a ha => absurd ?_ hb⟩
    exact ⟨ha.2.2.1.1, ha.1, ha.2.1, fun i => (ha.2.2.2.2.2.2.2 i).1⟩

end IGBlueprint.Lib.N31_3Fin
