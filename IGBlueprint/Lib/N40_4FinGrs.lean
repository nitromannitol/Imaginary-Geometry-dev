import IGBlueprint.Lib.N40_4FinLoc
import IGBlueprint.Lib.N40_4FinRsi
import IGBlueprint.Lib.N40_4FinGcr
import IGBlueprint.Lib.N42_4FinSec

/-!
# Node 40.4: the residual of the run, given the walls

`GapRes u p q d J D`: under the law `J` of the plane field given the walls `d`, the field `D` is a free field in the domain left by
the walls and the past of the run up to the time `q`, given this past and the residual. `exists_gapRes`: this holds for almost all
walls.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N22_1Fin (rayCode RayPath StdAe Pit)
open IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Plane
open IGBlueprint.Lib.N42_4Fin (aem_walls aem_sector reduce_sector aem_of_sector ae_sector)

variable {p : Seed} {K : ℝ} {u : StrictPlan}

/-- The code of the past of the run. -/
def codL (u : StrictPlan) (p : Seed) (q : ℝ) (h : PlaneField) : RayPath := rayCode ((run u p h).e.absolute q)

/-- The domain left by the walls and the past of the run. -/
def offH (u : StrictPlan) (p : Seed) (d : Walls) (q : ℝ) (h : PlaneField) : Set ℂ := offL (cds (d, codL u p q h))

/-- The walls are rays, and the domain is the complement of the walls and of the past of the run. -/
structure Ofd (u : StrictPlan) (p : Seed) (q : ℝ) (d : Walls) (h : PlaneField) (a b : PlaneRay) : Prop where
  walls : d = (a.sequence, b.sequence)
  ha : Thr a
  hb : Thr b
  ca : IsClosed (insert 0 (range a.η))
  cb : IsClosed (insert 0 (range b.η))
  hr : Thr (run u p h).e
  off : offH u p d q h = off3 a b (run u p h).e q
  pit : Pit (offH u p d q h)

/-- The value of the mean at the fresh sides. -/
def Sides (u : StrictPlan) (p : Seed) (q : ℝ) (d : Walls) (D : PlaneField → PlaneField) (h : PlaneField) : Prop :=
  let c := run u p h
  c.done = false → ∀ a : ℝ, (∀ i ∈ c.stages, i.2 ≤ a) → a < q → ∀ θ ρ : ℝ, Fresh c.e a q θ →
    θ ∉ spots c.e q (c.marks q) → 0 < ρ → (∀ v ∈ H ∩ ball (θ : ℂ) ρ, Complex.exp (Psi c.e q v) ∈ offH u p d q h) →
    SideVal c.e p q c.angle (hvalue (h - D h)) θ

structure GapRes (u : StrictPlan) (p : Seed) (q : ℝ) (d : Walls) (J : Measure PlaneField) (D : PlaneField → PlaneField) : Prop where
  mD : AEMeasurable D J
  mc : AEMeasurable (codL u p q) J
  green : GreenGiven J (readSigma J fun h => (codL u p q h, h - D h)) D (fun _ => 0) (offH u p d q)
  harm : ∀ᵐ h ∂J, HarmonicDist (h - D h) (offH u p d q h)
  side : ∀ᵐ h ∂J, Sides u p q d D h

theorem exists_gapRes (hp : p.sector K) (hu : u.valid) {J : Walls → Measure PlaneField}
    (hJ : Given (wpField p.r) (walls p) (sectorField p) J) (q : ℚ) :
    ∃ D : PlaneField → PlaneField, ∀ᵐ d ∂(wpField p.r).map (walls p), GapRes u p q d (J d) D ∧ ∀ᵐ h ∂J d, ∃ a b, Ofd u p q d h a b := by
  have hPp := prob_wp hp
  have hr := N21_3Fin.r_pos hp.2.2.1
  have hP : StdAe (wpField p.r) := stdAe_wp hr
  have hW := std_walls hp hJ.1
  have hsm := aem_sector hp
  obtain ⟨D₀, R⟩ := exists_runRes hp hu q
  set D : PlaneField → PlaneField := fun h => D₀ (reduceField p.r h) with hDd
  have hDx : ∀ x, D (sectorField p x) = D₀ x := fun x => by rw [hDd]; simp only; rw [reduce_sector hp]
  refine ⟨D, ?_⟩
  -- the law of the plane field
  set Q := (wpField p.r).map (sectorField p) with hQ
  have hQp : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hsm).2 inferInstance
  have hQs : StdAe Q := ⟨PlaneField, _, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have mW : AEMeasurable (sectorWalls p) Q := aem_of_sector hp hJ.1
  have mc : AEMeasurable (codL u p q) Q := aem_of_sector hp R.mc.snd
  have mD : AEMeasurable D Q := aem_of_sector hp (R.mD.congr (ae_of_all _ fun x => (hDx x).symm))
  have msub : ∀ {μ : Measure PlaneField}, AEMeasurable D μ → AEMeasurable (fun h => h - D h) μ := fun h =>
    (N27_3K1.measurable_sub_fld2 measurable_fst measurable_snd).comp_aemeasurable (aemeasurable_id.prodMk h)
  have hmap : Q.map (sectorWalls p) = (wpField p.r).map (walls p) := AEMeasurable.map_map_of_aemeasurable mW hsm
  have hGiv : Given Q (sectorWalls p) id J := by
    refine ⟨mW, aemeasurable_id, by rw [hmap]; exact hJ.2.2.1, by rw [hmap]; exact hJ.2.2.2.1, fun A B hA hB => ?_⟩
    have h1 := hJ.2.2.2.2 A B hA hB
    have n1 : NullMeasurableSet (sectorWalls p ⁻¹' A) Q := mW.nullMeasurableSet_preimage hA
    have h2 : Q {h | sectorWalls p h ∈ A ∧ id h ∈ B} = wpField p.r {x | walls p x ∈ A ∧ sectorField p x ∈ B} := by
      have n2 : NullMeasurableSet {h | sectorWalls p h ∈ A ∧ id h ∈ B} Q := n1.inter hB.nullMeasurableSet
      rw [hQ, Measure.map_apply₀ hsm n2]; rfl
    rw [h2, h1]
    have n3 : AEMeasurable (fun h => J (sectorWalls p h) B) Q :=
      (Measure.measurable_coe hB).comp_aemeasurable ((show AEMeasurable J (Q.map (sectorWalls p)) by rw [hmap]; exact hJ.2.2.1).comp_aemeasurable mW)
    rw [← lintegral_indicator₀ n1, ← lintegral_indicator₀ (hJ.1.nullMeasurableSet_preimage hA), hQ, lintegral_map' (n3.indicator₀ n1) hsm]
    rfl
  -- the domain
  have hO : ∀ᵐ x ∂wpField p.r, ∃ a b, Ofd u p q (walls p x) (sectorField p x) a b := by
    filter_upwards [run_off hp hu] with x ⟨a, b, h⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h q
    exact ⟨a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hHol : ∀ᵐ h ∂Q, Hol (offH u p (sectorWalls p h) q h) := ae_sector hp (hO.mono fun x ⟨a, b, h⟩ =>
    ⟨h.pit.closed, h.pit.conn, h.pit.zero, h.pit.pt⟩)
  have hG : GreenGiven Q (readSigma Q fun h => (sectorWalls p h, codL u p q h, h - D h)) D (fun _ => 0)
      fun h => offH u p (sectorWalls p h) q h := by
    refine green_pull hsm rfl hP hQs (mW.prodMk (mc.prodMk (msub mD))) mD ?_
    have e1 : readSigma (wpField p.r) (fun x => (sectorWalls p (sectorField p x), codL u p q (sectorField p x), sectorField p x - D (sectorField p x))) =
        readSigma (wpField p.r) fun x => (cod u p q x, sectorField p x - D₀ x) := by
      have := readSigma_equiv (P := wpField p.r) (F := fun x => (cod u p q x, sectorField p x - D₀ x))
        (u := fun z : (Walls × RayPath) × PlaneField => (z.1.1, z.1.2, z.2)) (v := fun z => ((z.1, z.2.1), z.2.2))
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd) (fun _ => rfl)
      rw [← this]
      congr 1
      funext x
      simp only [hDx]; rfl
    rw [e1]
    exact green_field_congr (ae_of_all _ fun x => (hDx x).symm) R.green
  have hF := green_given hGiv (by rw [hmap]; exact hW) (mc.prodMk (msub mD)) mD hHol hG
  rw [hmap] at hF
  have t := fun {T : Type} [MeasurableSpace T] {g : PlaneField → T} (hg : AEMeasurable g Q) =>
    trans_ae hJ hP hW (q := fun _ y => g y = hg.mk g y) (ae_of_ae_map hsm hg.ae_eq_mk)
  have t0 := trans_ae hJ hP hW (q := fun d y => sectorWalls p y = d) (ae_of_all _ fun _ => rfl)
  filter_upwards [hF, t mc, t mD, t0, trans_ae hJ hP hW (q := fun d y => ∃ a b, Ofd u p q d y a b) hO,
    trans_ae hJ hP hW (q := fun d y => HarmonicDist (y - D y) (offH u p d q y)) (R.harm.mono fun x hx => by rw [hDx]; exact hx),
    trans_ae hJ hP hW (q := fun d y => Sides u p q d D y) ((run_side hp hu R).mono fun x hx => by
      intro hd a h1 h2 θ ρ h3 h4 h5 h6
      rw [hDx]; exact hx hd a h1 h2 θ ρ h3 h4 h5 h6)] with d a1 a2 a3 a0 a4 a5 a6
  refine ⟨⟨⟨_, mD.measurable_mk, a3⟩, ⟨_, mc.measurable_mk, a2⟩, ⟨a1.1, a1.2.1, fun φ => (a1.2.2 φ).trans ?_⟩, a5, a6⟩, a4⟩
  filter_upwards [a0] with y hy
  rw [hy]

end IGBlueprint.Lib.N40_4Fin
