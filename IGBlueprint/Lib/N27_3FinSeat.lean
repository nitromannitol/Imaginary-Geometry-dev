import IGBlueprint.Lib.N27_3FinRecB
import IGBlueprint.Lib.N25_6FinMea

/-!
# Node 27.3: a nest at the tip of a stopped ray, read in one fibre

`Seat V e τ ρ o N`: a usable clear nest at the tip of the ray `e` at the time `τ`. `Seat.tm_cont`: the
additive term is continuous. `Seat.fibre_code`: in a fibre the code of the future ray is the code of the
curve of the interior test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm)
open IGBlueprint.Lib.N24_3Fin (F mapOf ext Hull hull_trace mapOf_trace)
open IGBlueprint.Lib.N27_1Fin (phys Clear)
open IGBlueprint.Lib.N25_6Fin (fx tm prof dbl)
open IGBlueprint.Lib.N4_1Chain (clos)

/-- A clear nest at the tip of a stopped ray. -/
structure Seat (V : Window) (e : PlaneRay) (τ ρ : ℝ) (o : Opening) (N : Nest) : Prop where
  a : o.a = e.lifted ρ τ
  use : o.usable N
  unf : o.unforced
  clr : Clr o.word N
  maps : MapsTo (phys (e.trace τ) o) (closure (points N.outer.inside)) (points V)
  tip : e.η τ ∈ points V

theorem inv_eq {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) (ζ : ℂ) :
    localCoord (e.inv τ) ζ = F (e.trace τ) ζ := by
  show N21_3.chart (e.inv τ) _ = N21_3.chart (mapOf (e.trace τ)) _
  rw [mapOf_trace hg hτ]

theorem trace_absolute (e : PlaneRay) (s : ℝ) : (e.absolute s).trace s = e.trace s := by
  show insert 0 _ = insert 0 _
  congr 1
  refine image_congr fun u hu => ?_
  show e.η (min s u) = _
  rw [min_eq_right (mem_Iic.1 hu)]

theorem inv_absolute (e : PlaneRay) (τ : ℝ) : (e.absolute τ).inv τ = e.inv τ := by
  unfold PlaneRay.inv; rw [trace_absolute]

/-- Two rays with one past. -/
theorem trace_of_past {e e' : PlaneRay} {τ : ℝ} (h : e'.absolute τ = e.absolute τ) : e'.trace τ = e.trace τ := by
  rw [← trace_absolute e', h, trace_absolute]

namespace Seat

variable {V : Window} {e : PlaneRay} {τ ρ T : ℝ} {o : Opening} {N : Nest} (h : Seat V e τ ρ o N)
include h

theorem z_pos : 0 < o.z.im := (N24_1Fin.geo_of_valid h.use.1).z_pos

theorem aw : o.a.w = -e.U τ := by rw [h.a]; rfl

theorem mid_Hp : points N.middle.inside ⊆ Hp o := fun z hz =>
  ⟨N25_6Fin.middle_le h.use.2.1 hz, fun h1 => h.use.2.2 (by
    rw [mem_singleton_iff] at h1; rw [← h1]
    exact subset_closure (N4_1.middle_subset_outer h.use.2.1 hz))⟩

theorem conf (hg : e.geometricTo T) (hτ : τ ≤ T) :
    DifferentiableOn ℂ (phys (e.trace τ) o) (points N.middle.inside) ∧
      InjOn (phys (e.trace τ) o) (points N.middle.inside) := by
  have hK := hull_trace hg hτ
  refine ⟨?_, (phys_injOn hK h.z_pos).mono h.mid_Hp⟩
  exact hK.F_diff.comp (N25_6Fin.opening_conf h.use).1 fun z hz => f_punc h.z_pos (h.mid_Hp hz)

/-- **The additive term is continuous.** -/
theorem tm_cont {p : Seed} (hp : p.good) (hρ : p.ρ = ρ) (hg : e.geometricTo T) (hτ : τ ≤ T) :
    ContinuousOn (tm p e τ o N) (points N.middle.inside) := by
  obtain ⟨l, hl, h0, hw⟩ := N25_6Fin.exists_branch h.use
  have hN := h.use.2.1
  have hO := hN.2.2.1
  have hV := N25_6Fin.middle_le hN
  have hmO : points N.middle.inside ⊆ clos N.outer := fun z hz =>
    N25_6Fin.clos_mono hN.2.2.2.2 (subset_closure ⟨z, hz, rfl⟩)
  have hF := N25_6Fin.continuousOn_prof hl (o.a.strength p.q) p.b
  have hcal : o.calibration p.q p.b p.C = 0 :=
    N24_1Fin.calibration_zero hp h.use.1 h.unf ((hg.2.2.2 τ hτ).1) (by rw [h.a, hρ]; rfl)
  have hwt : ∀ z ∈ points N.middle.inside, o.windowTerm N p.q p.b z =
      o.word.mean p.q z + prof l (o.a.strength p.q) p.b z - o.a.harmonic p.q p.C (o.f z) := by
    intro z hz
    have := N25_6Fin.windowTerm_eq h.use hl h0 hw p.q p.b p.C (hmO hz) (hV hz)
    rwa [hcal, sub_zero] at this
  have hfm := N25_6Fin.f_mid h.use
  have hfc := (N25_6Fin.opening_conf h.use).1.continuousOn
  have hch : ContinuousOn (fun z => e.chartTerm p τ (fx e τ o z)) (points N.middle.inside) := by
    refine (N21_2Fin.continuousOn_chartTerm (N24_3Fin.ray_spec hg hτ) p).comp
      ((h.conf hg hτ).1.continuousOn.congr fun z _ => inv_eq hg hτ _) fun z hz => ?_
    rw [(N24_3Fin.ray_trace hg hτ).2.1]
    show localCoord (e.inv τ) (o.f z) ∈ _
    rw [inv_eq hg hτ]
    exact phys_ext (hull_trace hg hτ) h.z_pos (h.mid_Hp hz)
  have hhar : ContinuousOn (fun z => o.a.harmonic p.q p.C (o.f z)) (points N.middle.inside) := by
    refine (N21_3.harmonicOnNhd_harmonic o.a p.q p.C).continuousOn.comp hfc fun z hz => ?_
    have := hfm hz
    rw [PlaneTurn.points_punctured] at this
    exact this.1
  refine ContinuousOn.sub ?_ hch
  exact ((((N2_2Integrand.continuousOn_mean o.word p.q).mono hV).add
    (hF.mono (hmO.trans (N25_6Fin.clos_sub_dbl hO)))).sub hhar).congr hwt

omit h in
/-- The reading of the interior test only looks at the past. -/
theorem read_eq {U : Window} {p : Seed} {x' : ExitPair U} (hx : x'.1.absolute τ = e.absolute τ)
    (hg : e.geometricTo T) (hτ : τ ≤ T) :
    (o.fromExit N p τ x').2 = pullAdd N.middle.inside (phys (e.trace τ) o) (tm p e τ o N) x'.2 := by
  have h1 := trace_of_past hx
  have h2 : x'.1.inv τ = e.inv τ := by unfold PlaneRay.inv; rw [h1]
  show pullAdd N.middle.inside (localCoord (x'.1.inv τ) ∘ o.f)
    (fun z => o.windowTerm N p.q p.b z - x'.1.chartTerm p τ ((localCoord (x'.1.inv τ) ∘ o.f) z)) x'.2 = _
  rw [h2, N21_2Fin.chartTerm_past h1]
  have h3 : (localCoord (e.inv τ) ∘ o.f) = phys (e.trace τ) o := funext fun z => inv_eq hg hτ _
  show pullAdd N.middle.inside (localCoord (e.inv τ) ∘ o.f) (tm p e τ o N) x'.2 = _
  rw [h3]

/-- **The code in a fibre.** -/
theorem fibre_code {U : Window} {k σ : ℝ} (hk : flowing k) {κ : Measure (ExitPair U)} [IsProbabilityMeasure κ]
    (hg : e.geometricTo T) (hτ : τ ≤ T)
    (hrec : ∀ᵐ x' ∂κ, capT V σ x'.1 = τ ∧ x'.1.absolute τ = e.absolute τ ∧ Adm (Seed.flow k 0 0) V x'.1)
    (ht : o.tested N k (κ.map (o.fromExit N (Seed.flow k 0 0) τ))) {D : Set ℂ} (hD : IsOpen D)
    (hcov : D \ e.trace τ ⊆ phys (e.trace τ) o '' points N.inner.inside) :
    AEMeasurable (o.fromExit (U := U) N (Seed.flow k 0 0) τ) κ ∧
    ∀ᵐ x' ∂κ, cod x'.1.η τ D = ccod (phys (e.trace τ) o) (e.η τ) D (o.fromExit N (Seed.flow k 0 0) τ x').1 ∧
      ∃ q : RawCurve, InH (Hp o) q ∧ (o.fromExit N (Seed.flow k 0 0) τ x').1 = Curve.ofRaw q := by
  obtain ⟨c, hc0, hcl, -⟩ := id h.clr
  have hrdy := word_ready h.use.1 hc0 hcl
  have hv := N5_2L.launch_valid_id h.use.2.1 hrdy
  have hm : AEMeasurable (o.fromExit (U := U) N (Seed.flow k 0 0) τ) κ := by
    by_contra hn
    have h1 := ht.1.2
    simp only [Measure.map_of_not_aemeasurable_of_ne_zero hn (IsProbabilityMeasure.ne_zero κ)] at h1
    exact N27_1Fin.experiment_no_atom hk.1 h.use.2.1 hrdy _ h1
  refine ⟨hm, ?_⟩
  have h2 : ∀ᵐ x' ∂κ, Up (o.fromExit N (Seed.flow k 0 0) τ x').1 :=
    ae_of_ae_map hm (ht.1.1.ae_le (model_inH hk h.use h.clr))
  filter_upwards [h2, hrec] with x' h3 ⟨h4, h5, h6⟩
  have htr := trace_of_past h5
  have hη : x'.1.η τ = e.η τ := by
    have := congrArg (fun a : PlaneRay => a.η τ) h5
    simpa [PlaneRay.absolute] using this
  have hU : x'.1.U τ = e.U τ := by
    have := congrArg (fun a : PlaneRay => a.U τ) h5
    simpa [PlaneRay.absolute] using this
  have hle : τ ≤ x'.1.exitTime V := by rw [← h4]; exact min_le_right _ _
  have hlt : τ < x'.1.exitTime V := lt_of_le_of_ne hle fun h7 => h6.1.1 (by
    rw [← h7, hη]; exact h.tip)
  have h8 := own_code h6.2.1.1 hlt h.z_pos (by rw [hU]; exact h.aw) h.use.2.1 h.use.2.2 h6.1.1
    (by rw [htr]; exact h.maps) hD (by rw [htr]; exact hcov) h3
  rw [htr, hη] at h8
  exact h8

end Seat

end IGBlueprint.Lib.N27_3Fin
