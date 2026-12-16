import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N1_2Restart

/-!
# Node 1.1: curves moved by an isometry of the sphere

A map `f` of the sphere preserving the spherical distance acts on raw curves by composition and
preserves every matching cost, so it acts on `Curve` (`cmap`), isometrically, hence measurably.
Since every curve has a constant-clock representative, `c.map f = cmap f c` for every curve, and
`ofFun (f ∘ g) = cmap f (ofFun g)` for `g` continuous on `[0,1]`. The mirror `z ↦ -z̄` and the
identity are such maps; the mirror is an involution, so `cmap mirror` is one too.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Real

namespace IGBlueprint.Lib.N1_1

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

/-- `f` preserves the spherical distance. -/
def Iso (f : Sph → Sph) : Prop := ∀ x y, sdist (f x) (f y) = sdist x y

theorem Iso.continuous {f : Sph → Sph} (hf : Iso f) : Continuous f := by
  have key : ∀ x y, dist (f x) (f y) ≤ (π / 2) * dist x y := fun x y =>
    (dist_le_sdist _ _).trans (by rw [hf]; exact sdist_le_dist x y)
  exact (LipschitzWith.of_dist_le_mul (K := ⟨π / 2, by positivity⟩) key).continuous

/-- Composition of a raw curve with an isometry. -/
def rawMap {f : Sph → Sph} (hf : Iso f) (p : RawCurve) : RawCurve :=
  ⟨f ∘ p, hf.continuous.comp p.continuous⟩

@[simp] theorem rawMap_apply {f : Sph → Sph} (hf : Iso f) (p : RawCurve) (u : unitInterval) :
    rawMap hf p u = f (p u) := rfl

theorem mc_rawMap {f : Sph → Sph} (hf : Iso f) (p q : RawCurve) (e : unitInterval ≃o unitInterval) :
    mc (rawMap hf p) (rawMap hf q) e = mc p q e := by
  unfold mc
  simp only [rawMap_apply, show ∀ x y, sdist (f x) (f y) = sdist x y from hf]

theorem matchCost_rawMap {f : Sph → Sph} (hf : Iso f) (p q : RawCurve) :
    matchCost (rawMap hf p) (rawMap hf q) = matchCost p q := by
  refine le_antisymm (le_of_forall_gt fun r hr => ?_) (le_of_forall_gt fun r hr => ?_)
  · obtain ⟨e, he⟩ := exists_mc_lt hr
    exact (matchCost_le_mc _ _ e).trans_lt (by rw [mc_rawMap]; exact he)
  · obtain ⟨e, he⟩ := exists_mc_lt hr
    exact (matchCost_le_mc _ _ e).trans_lt (by rw [← mc_rawMap hf]; exact he)

/-- The action of an isometry on curves. -/
def cmap {f : Sph → Sph} (hf : Iso f) : Curve → Curve :=
  Quot.lift (fun p => Curve.ofRaw (rawMap hf p)) fun p q h =>
    Quot.sound (show matchCost (rawMap hf p) (rawMap hf q) = 0 by rw [matchCost_rawMap]; exact h)

theorem cmap_ofRaw {f : Sph → Sph} (hf : Iso f) (p : RawCurve) :
    cmap hf (Curve.ofRaw p) = Curve.ofRaw (rawMap hf p) := rfl

theorem dist_cmap {f : Sph → Sph} (hf : Iso f) (c d : Curve) : dist (cmap hf c) (cmap hf d) = dist c d := by
  obtain ⟨p, rfl⟩ := ofRaw_surjective c
  obtain ⟨q, rfl⟩ := ofRaw_surjective d
  rw [cmap_ofRaw, cmap_ofRaw, dist_ofRaw, dist_ofRaw, matchCost_rawMap]

theorem continuous_cmap {f : Sph → Sph} (hf : Iso f) : Continuous (cmap hf) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun c d => by
    rw [dist_cmap]; simp).continuous

theorem measurable_cmap {f : Sph → Sph} (hf : Iso f) : Measurable (cmap hf) :=
  (continuous_cmap hf).measurable

/-- `Curve.map` by an isometry is `cmap`, for every curve. -/
theorem map_eq_cmap {f : Sph → Sph} (hf : Iso f) (c : Curve) : c.map f = cmap hf c := by
  have hc := N4_3Rep.hasRep c
  conv_rhs => rw [← N1_2.ofRaw_rep hc]
  rw [cmap_ofRaw]
  exact N1_2.ofFun_eq_ofRaw fun u => by
    simp only [rawMap_apply, Function.comp_apply, N1_2.run_eq_rep]

theorem map_eq_cmap' {f : Sph → Sph} (hf : Iso f) : (fun c : Curve => c.map f) = cmap hf :=
  funext (map_eq_cmap hf)

/-- The raw curve of a function continuous on `[0,1]`. -/
def rawOf {g : ℝ → Sph} (hg : ContinuousOn g unitInterval) : RawCurve :=
  ⟨fun u => g u, hg.comp_continuous continuous_subtype_val Subtype.prop⟩

theorem ofFun_eq_rawOf {g : ℝ → Sph} (hg : ContinuousOn g unitInterval) :
    Curve.ofFun g = Curve.ofRaw (rawOf hg) :=
  N1_2.ofFun_eq_ofRaw fun _ => rfl

theorem ofFun_comp {f : Sph → Sph} (hf : Iso f) {g : ℝ → Sph} (hg : ContinuousOn g unitInterval) :
    Curve.ofFun (f ∘ g) = cmap hf (Curve.ofFun g) := by
  rw [ofFun_eq_rawOf hg, cmap_ofRaw]
  exact N1_2.ofFun_eq_ofRaw fun _ => rfl

theorem cmap_invol {f : Sph → Sph} (hf : Iso f) (hff : ∀ x, f (f x) = x) (c : Curve) :
    cmap hf (cmap hf c) = c := by
  obtain ⟨p, rfl⟩ := ofRaw_surjective c
  rw [cmap_ofRaw, cmap_ofRaw]
  congr 1
  ext u
  simp [hff]

/-! ### The mirror and the identity -/

theorem mirror_pt (z : ℂ) : mirror (pt z) = pt (-(star z)) := rfl

theorem mirror_pole : mirror pole = pole := rfl

theorem mirror_mirror (x : Sph) : mirror (mirror x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (-(star (-(star z)))) = pt z
    simp

theorem sdist_pole_pt (w : ℂ) : sdist pole (pt w) = 2 * arcsin (1 / √(1 + ‖w‖ ^ 2)) := rfl

theorem sdist_pt_pole (z : ℂ) : sdist (pt z) pole = 2 * arcsin (1 / √(1 + ‖z‖ ^ 2)) := rfl

theorem sdist_pt_pt (z w : ℂ) :
    sdist (pt z) (pt w) = 2 * arcsin (‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2))) := rfl

theorem iso_mirror : Iso mirror := by
  intro x y
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      show sdist pole (pt (-(star w))) = sdist pole (pt w)
      rw [sdist_pole_pt, sdist_pole_pt, norm_neg, norm_star]
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      show sdist (pt (-(star z))) pole = sdist (pt z) pole
      rw [sdist_pt_pole, sdist_pt_pole, norm_neg, norm_star]
    | coe w =>
      show sdist (pt (-(star z))) (pt (-(star w))) = sdist (pt z) (pt w)
      have e : ‖-(star z) - -(star w)‖ = ‖z - w‖ := by
        rw [neg_sub_neg, ← star_sub, norm_star, norm_sub_rev]
      rw [sdist_pt_pt, sdist_pt_pt, e, norm_neg, norm_star, norm_neg, norm_star]

theorem iso_id : Iso id := fun _ _ => rfl

theorem cmap_id (c : Curve) : cmap iso_id c = c := by
  obtain ⟨p, rfl⟩ := ofRaw_surjective c
  rfl

theorem map_id (c : Curve) : c.map id = c := by
  rw [map_eq_cmap iso_id, cmap_id]

theorem iso_toRight (s : Side) : Iso s.toRight := by
  cases s
  · exact iso_mirror
  · exact iso_id

theorem toRight_invol (s : Side) (x : Sph) : s.toRight (s.toRight x) = x := by
  cases s
  · exact mirror_mirror x
  · rfl

/-- `inChart s.toRight` is an involution on measures of curves. -/
theorem inChart_toRight_invol (s : Side) (μ : Measure Curve) :
    inChart s.toRight (inChart s.toRight μ) = μ := by
  unfold inChart
  rw [map_eq_cmap' (iso_toRight s), Measure.map_map (measurable_cmap _) (measurable_cmap _)]
  have : cmap (iso_toRight s) ∘ cmap (iso_toRight s) = id :=
    funext fun c => cmap_invol _ (toRight_invol s) c
  rw [this, Measure.map_id]

end IGBlueprint.Lib.N1_1
