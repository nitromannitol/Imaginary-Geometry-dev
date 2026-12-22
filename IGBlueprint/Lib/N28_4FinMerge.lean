import IGBlueprint.Lib.N28_4FinJoint
import IGBlueprint.Lib.CurveMeasBase

/-!
# Node 28.4: the merging event of two seeds is measurable in the seeds and the field

`Mrg x y`: the two paths have a common terminal part. `mg F θ`: a measurable subset of the
triples `(z, w, h)` which almost surely is the merging event of the rays from `z` and `w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real unitInterval Classical

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_5 (rawP pathF RegSet measurable_rawP measurableSet_regSet measurable_rayη)

theorem sph_borel4 : BorelSpace Sph := ⟨rfl⟩
attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable sph_borel4

/-- The two paths have a common terminal part. -/
def Mrg (x y : ℝ → ℂ) : Prop := ∃ s t, Mat x y s t

variable {x y v : ℝ → ℂ} {z w : ℂ}

theorem Mrg.symm (h : Mrg x y) : Mrg y x := by
  obtain ⟨s, t, h⟩ := h; exact ⟨t, s, h.symm⟩

theorem Mrg.trans (h : Mrg x y) (h' : Mrg y v) : Mrg x v := by
  obtain ⟨s, t, h⟩ := h
  obtain ⟨t', u, h'⟩ := h'
  obtain ⟨t₁, -, h1, -⟩ := h.symm.later (le_max_left t t')
  obtain ⟨u₁, -, h2, -⟩ := h'.later (le_max_right t t')
  exact ⟨t₁, u₁, h1.symm.trans h2⟩

theorem Mat.map {s t : ℝ} (h : Mat x y s t) (f : ℂ → ℂ) : Mat (f ∘ x) (f ∘ y) s t := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun r => congrArg f (he r)⟩

theorem mrg_map {f : ℂ → ℂ} (hf : Function.Injective f) : Mrg (f ∘ x) (f ∘ y) ↔ Mrg x y := by
  refine ⟨fun ⟨s, t, e, he⟩ => ⟨s, t, e, fun r => hf (he r)⟩, fun ⟨s, t, h⟩ => ⟨s, t, h.map f⟩⟩

theorem mrg_shift (d : ℝ) : Mrg (fun r => x (r + d)) (fun r => y (r + d)) ↔ Mrg x y := by
  have key : ∀ (d : ℝ) {x y : ℝ → ℂ}, Mrg x y → Mrg (fun r => x (r + d)) fun r => y (r + d) := by
    rintro d x y ⟨s, t, e, he⟩
    let a : ∀ (d s : ℝ), Ici (s - d) ≃o Ici s := fun d s =>
      { toFun := fun r => ⟨r + d, by have := mem_Ici.1 r.2; exact mem_Ici.2 (by linarith)⟩
        invFun := fun r => ⟨r - d, by have := mem_Ici.1 r.2; exact mem_Ici.2 (by linarith)⟩
        left_inv := fun r => Subtype.ext (by simp)
        right_inv := fun r => Subtype.ext (by simp)
        map_rel_iff' := fun {p q} => by
          show (p : ℝ) + d ≤ q + d ↔ (p : ℝ) ≤ q
          exact add_le_add_iff_right d }
    refine ⟨s - d, t - d, ((a d s).trans e).trans (a d t).symm, fun r => ?_⟩
    show y ((e (a d s r) : ℝ) - d + d) = x (r + d)
    rw [sub_add_cancel]; exact he (a d s r)
  refine ⟨fun h => ?_, key d⟩
  have := key (-d) h
  simpa using this

theorem mrg_iff (hx : Ridge x z) (hy : Ridge y w) :
    Mrg x y ↔ ((crv x z).tailPairs (crv y w)).Nonempty := by
  refine ⟨fun ⟨s, t, h⟩ => ⟨_, (mem_tailPairs hx hy).2 ⟨s, t, h, rfl⟩⟩, fun ⟨p, hp⟩ => ?_⟩
  obtain ⟨s, t, h, -⟩ := (mem_tailPairs hx hy).1 hp
  exact ⟨s, t, h⟩

/-! ### The path as a measurable function -/

theorem continuous_tr (z : ℂ) : Continuous (translate z) := N5_2.continuous_translate z

/-- The raw path of a ray from `z`. -/
def rw' (p : ℂ × PlaneRay) : RawCurve :=
  (⟨translate p.1, continuous_tr p.1⟩ : C(Sph, Sph)).comp (rawP p.2)

theorem measurable_rw' : Measurable rw' := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have e : (fun p : ℂ × PlaneRay => rw' p u) = fun p => if p.2 ∈ RegSet then
      (if (u : ℝ) ≤ 0 then pt p.1 else if (u : ℝ) < 1 then
        pt (p.2.η (Real.log (u/(1-u))) + p.1) else pole) else pole := by
    funext p
    show translate p.1 (rawP p.2 u) = _
    rw [N24_5.rawP_apply]
    by_cases h1 : p.2 ∈ RegSet
    · rw [ite_eq_left h1, ite_eq_left h1]
      unfold pathF
      split_ifs
      · show pt (0 + p.1) = _; rw [zero_add]
      · rfl
      · rfl
    · rw [ite_eq_right h1, ite_eq_right h1]; rfl
  rw [e]
  refine Measurable.ite (measurable_snd measurableSet_regSet) ?_ measurable_const
  split_ifs
  · exact OnePoint.continuous_coe.measurable.comp measurable_fst
  · exact OnePoint.continuous_coe.measurable.comp
      (((measurable_rayη _).comp measurable_snd).add measurable_fst)
  · exact measurable_const

theorem Nice.reg {e : PlaneRay} (h : Nice e) : e ∈ RegSet :=
  N24_5.mem_regSet (fun T => (h.full.can.2 T).1) h.top

theorem rw'_eq {e : PlaneRay} (h : Nice e) (z : ℂ) :
    Curve.ofRaw (rw' (z, e)) = crv (pos e z) z := by
  rw [crv_eq (h.ridge z)]
  congr 1
  ext u : 1
  show translate z (rawP e u) = pathX (pos e z) z u
  rw [N24_5.rawP_apply, ite_eq_left h.reg]
  unfold pathF pathX
  split_ifs
  · show pt (0 + z) = _; rw [zero_add]
  · rfl
  · rfl

/-- The merging event, read from two rays. -/
def mS : Set ((ℂ × PlaneRay) × (ℂ × PlaneRay)) :=
  (fun p => ((Curve.ofRaw (rw' p.1)).rep, (Curve.ofRaw (rw' p.2)).rep)) ⁻¹' CurveMeas.G 2 2

theorem measurableSet_mS : MeasurableSet mS := by
  have h1 : Measurable fun p : ℂ × PlaneRay => (Curve.ofRaw (rw' p)).rep :=
    CurveRepMeasurable.measurable_rep.comp (CurveBorel.continuous_ofRaw.measurable.comp measurable_rw')
  exact ((h1.comp measurable_fst).prodMk (h1.comp measurable_snd)) (CurveMeas.measurableSet_G 2 2)

theorem mem_mS {e f : PlaneRay} (he : Nice e) (hf : Nice f) (z w : ℂ) :
    ((z, e), (w, f)) ∈ mS ↔ Mrg (pos e z) (pos f w) := by
  rw [mrg_iff (he.ridge z) (hf.ridge w), CurveMeas.tailPairs_eq, CurveMeas.nonempty_iff]
  show ((Curve.ofRaw (rw' (z, e))).rep, (Curve.ofRaw (rw' (w, f))).rep) ∈ CurveMeas.G 2 2 ↔ _
  rw [rw'_eq he, rw'_eq hf]

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- The merging event of the rays from two seeds. -/
def mg (F : WPField (sd k).r → PlaneRay) (θ : ℝ) : Set ((ℂ × ℂ) × PlaneField) :=
  {p | ((p.1.1, ray F θ p.1.1 p.2), (p.1.2, ray F θ p.1.2 p.2)) ∈ mS}

theorem measurable_ray_joint (hF : Measurable F) (θ : ℝ) :
    Measurable fun p : ℂ × PlaneField => ray F θ p.1 p.2 :=
  hF.comp (measurable_nf_joint _ _)

theorem measurableSet_mg (hF : Measurable F) (θ : ℝ) : MeasurableSet (mg F θ) := by
  have h1 : Measurable fun p : (ℂ × ℂ) × PlaneField => (p.1.1, ray F θ p.1.1 p.2) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_ray_joint hF θ).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have h2 : Measurable fun p : (ℂ × ℂ) × PlaneField => (p.1.2, ray F θ p.1.2 p.2) :=
    (measurable_snd.comp measurable_fst).prodMk ((measurable_ray_joint hF θ).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (h1.prodMk h2) measurableSet_mS

theorem ae_mg (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ((z, w), h) ∈ mg F θ ↔ Mrg (ln F θ z h) (ln F θ w h) := by
  filter_upwards [ae_ray hk hF θ z, ae_ray hk hF θ w] with h h1 h2 using mem_mS h1 h2 z w

end IGBlueprint.Lib.N28_4Fin
