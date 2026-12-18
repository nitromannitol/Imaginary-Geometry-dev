import IGBlueprint.Lib.N30_1RayPrefix
import IGBlueprint.Lib.N30_1RayLoops
import IGBlueprint.Lib.N30_1SurveyUnion
import IGBlueprint.Lib.N30_1Subparts

/-! The compact-prefix reduction of the actual Section 30 survey.
Arbitrarily early enclosing loops preserve a chosen face after
discarding initial tails, and every retained simple logarithmic
traversal gives finitely many genuine canonical parts of its
original positive-cut record. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.WangWu (jordanIn JordanSides)
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N30_1SurveyParts

/-- Translating the bounded side of a Jordan curve translates each
interior point. -/
theorem translated_mem_jordanIn {J : Set ℂ} {x z : ℂ} (hx : x ∈ jordanIn J) :
    x+z ∈ jordanIn ((fun p => p+z) '' J) := by
  let e : ℂ ≃ᵢ ℂ := IsometryEquiv.addRight z
  let h := e.toHomeomorph
  have hxJ : x ∈ Jᶜ := hx.1
  have he := h.image_connectedComponentIn hxJ
  rw [image_compl_eq h.bijective] at he
  refine ⟨?_ ,?_⟩
  · rintro ⟨p,hp,he⟩
    exact hx.1 ((add_right_cancel he) ▸ hp)
  · change Bornology.IsBounded (connectedComponentIn (h '' J)ᶜ (h x))
    rw [← he]
    exact e.isometry.lipschitzWith.isBounded_image hx.2

/-- A finite collection of actual positive schedule cuts with
arbitrarily early loop closures and simple compact logarithmic
lifts can be replaced by simple canonical parts for each chosen
complementary component. The record labels and original normalized
part times are retained. -/
theorem exists_simple_parts_of_survey {n m : ℕ} (d : Survey n) (γ : Fin n → Ray)
    (s : Schedule n m) (hcut : ∀ j, ∃ t, (s j).atCut = .cut t)
    (hinside : ∀ j, (d.arc γ (s j)).finiteTrace ⊆ points d.b.U)
    (hgeo : ∀ j T, (s j).atCut = .cut T →
      (Ray.atClock (around d.b.U (d.z (s j).label)) (γ (s j).label) T).geometricTo T)
    (hloops : ∀ j T, (s j).atCut = .cut T →
      ∀ S : ℝ, ∃ u v : ℝ, u < v ∧ v ≤ S ∧
        (Ray.atClock (around d.b.U (d.z (s j).label)) (γ (s j).label) T).closes u v)
    (hlog : ∀ j T, (s j).atCut = .cut T →
      ∀ S < T, ∃ w : ℝ → ℂ, ContinuousOn w (Icc S T) ∧ InjOn w (Icc S T) ∧
        ∀ t ∈ Icc S T,
          (Ray.atClock (around d.b.U (d.z (s j).label)) (γ (s j).label) T).η t =
            Complex.exp (w t))
    {V : Window} {A : Set ℂ} (hA : IsComp (points V \ Schedule.union d.b.U d.z γ s) A) :
    ∃ (k : ℕ) (label : Fin k → Fin m) (u v : Fin k → ℝ),
      (∀ i, 0 ≤ u i ∧ u i < v i ∧ v i ≤ 1 ∧
        ((d.arc γ (s (label i))).part (u i) (v i)).Simple) ∧
      IsComp (points V \ ⋃ i, ((d.arc γ (s (label i))).part (u i) (v i)).finiteTrace) A := by
  choose t ht using hcut
  let seed (j : Fin m) := d.z (s j).label
  let e (j : Fin m) := Ray.atClock (around d.b.U (seed j)) (γ (s j).label) (t j)
  let η (j : Fin m) (r : ℝ) := (e j).η r + seed j
  let K := ⋃ j, insert (seed j) (η j '' Iic (t j))
  have heGeo (j : Fin m) : (e j).geometricTo (t j) := hgeo j (t j) (ht j)
  have hK : Schedule.union d.b.U d.z γ s = K := by
    rw [N30_1SurveyUnion.union_eq_arc_traces d γ s (fun j => ⟨t j,ht j⟩) hinside]
    congr 1
    funext j
    exact N30_1RayPrefix.survey_arc_trace_eq d γ (s j) (ht j) (heGeo j)
  have hTail (j : Fin m) : Tendsto (η j) atBot (𝓝 (seed j)) := by
    simpa only [η,zero_add] using (heGeo j).1.add_const (seed j)
  have hLoop (j : Fin m) (T : ℝ) : ∃ u v : ℝ, u < v ∧ v ≤ T ∧
      IsJordanCurve (η j '' Icc u v) ∧ seed j ∈ jordanIn (η j '' Icc u v) := by
    obtain ⟨u,v,huv,hv,hcloses⟩ := hloops j (t j) (ht j) (min T (t j))
    have hη : ContinuousOn (e j).η (Icc u v) := (heGeo j).2.2.1.mono
      (fun q hq => mem_Iic.2 (hq.2.trans (hv.trans (min_le_right _ _))))
    obtain ⟨hJ,hJ0⟩ := N30_1RayLoops.closes_jordan hη hcloses
    have heImg : η j '' Icc u v = (fun p => p+seed j) '' ((e j).η '' Icc u v) :=
      (image_image (fun p => p+seed j) (e j).η _).symm
    have hJ' : IsJordanCurve (η j '' Icc u v) := by
      rw [heImg]
      exact InteractingSLE.Foundations.Schoenflies.isJordanCurve_image hJ
        (continuous_id.add continuous_const).continuousOn (fun _ _ _ _ h => add_right_cancel h)
    exact ⟨u,v,huv,hv.trans (min_le_left _ _),hJ',by
      rw [heImg]
      simpa using translated_mem_jordanIn (z := seed j) hJ0⟩
  rw [hK] at hA
  obtain ⟨z,hz,rfl⟩ := hA
  obtain ⟨S,hS,hComp⟩ := N30_1EarlyLoopReduction.exists_compact_truncation seed η t hTail hLoop hz
  have hparts (j : Fin m) :
      ∃ Q : Set (ℝ × ℝ), Q.Finite ∧
        (∀ p ∈ Q, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ ((d.arc γ (s j)).part p.1 p.2).Simple) ∧
        η j '' Icc (S j) (t j) = ⋃ p ∈ Q, ((d.arc γ (s j)).part p.1 p.2).finiteTrace := by
    obtain ⟨w,hwc,hwi,he⟩ := hlog j (t j) (ht j) (S j) (hS j)
    have h := N30_1RayPrefix.exists_parts_prefixTo_map (heGeo j) (hS j) (seed j) hwc hwi he
    have hArc : d.arc γ (s j) = ((e j).prefixTo (t j)).map (translate (seed j)) := by
      unfold Survey.arc
      rw [ht j]
      rfl
    rwa [← hArc] at h
  choose Q hQ hQvalid hQcover using hparts
  letI (j : Fin m) : Fintype (Q j) := (hQ j).fintype
  let I := Σ j : Fin m, Q j
  let k := Fintype.card I
  let f := Fintype.equivFin I
  let label (j : Fin k) := (f.symm j).1
  let u (j : Fin k) := (f.symm j).2.1.1
  let v (j : Fin k) := (f.symm j).2.1.2
  have hUnion : (⋃ j, η j '' Icc (S j) (t j)) =
      ⋃ i, ((d.arc γ (s (label i))).part (u i) (v i)).finiteTrace := by
    ext p
    constructor
    · intro hp
      obtain ⟨j,hp'⟩ := mem_iUnion.1 hp
      obtain ⟨q,hq,hpq⟩ := mem_iUnion₂.1 (hQcover j ▸ hp')
      let i : I := ⟨j,⟨q,hq⟩⟩
      refine mem_iUnion.2 ⟨f i,?_⟩
      dsimp [label,u,v]
      rwa [f.symm_apply_apply]
    · intro hp
      obtain ⟨j,hp'⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨label j,(hQcover (label j)).symm ▸
        mem_iUnion₂.2 ⟨(f.symm j).2.1,(f.symm j).2.2,hp'⟩⟩
  refine ⟨k,label,u,v,fun i => hQvalid (label i) (f.symm i).2.1 (f.symm i).2.2,?_⟩
  rw [← hUnion]
  refine ⟨z,?_ ,hComp⟩
  refine ⟨hz.1,?_⟩
  intro h
  obtain ⟨j,⟨q,hq,he⟩⟩ := mem_iUnion.1 h
  exact hz.2 (mem_iUnion.2 ⟨j,Or.inr ⟨q,hq.2,he⟩⟩)

end IGBlueprint.Lib.N30_1SurveyParts
