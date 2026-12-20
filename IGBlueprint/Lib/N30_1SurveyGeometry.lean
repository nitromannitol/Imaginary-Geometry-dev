import IGBlueprint.Lib.N30_1SurveyParts
import IGBlueprint.Lib.N30_1SimplePrefix

/-! The finite-record analytic induction gives the exact survey
conclusion, both for ordinary simple prefixes and for compact simple
parts selected by the early-loop reduction. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1SurveyGeometry

/-- Circular extension on each face of each subnetwork. -/
def CircularFaces {k : ℕ} (c : Fin k → Curve) (V : Window) : Prop :=
  ∀ (S : Finset (Fin k)) (A : Set ℂ),
    IsComp (points V \ ⋃ i ∈ S, (c i).finiteTrace) A →
    ∃ (O : Set ℂ) (F : SphereMap), circularDomain O ∧ Extended F (pt '' O) (pt '' A)

/-- The local geometry required for the finite-record induction:
finite ends of common intervals and finitely many physical values
where an opposite-side switch can occur. -/
def ContactGeometry {k : ℕ} (c : Fin k → Curve) : Prop :=
  (∀ i j : Fin k, i ≠ j →
    (frontier (interior ((value ∘ (c i).run) ⁻¹' (c j).finiteTrace))).Finite) ∧
  (∀ i j : Fin k, i ≠ j → ∃ Bad : Set ℂ, Bad.Finite ∧
    ∀ τ ∈ Ioo (0 : ℝ) 1, value ((c i).run τ) ∈ (c j).finiteTrace →
      value ((c i).run τ) ∉ Bad →
      ∃ (F : ℂ ≃ₜ ℂ) (N : Set ℂ), F 0 = value ((c i).run τ) ∧ IsOpen N ∧ F 0 ∈ N ∧
        (∀ z ∈ N, z ∈ (c j).finiteTrace ↔ (F.symm z).im = 0) ∧
        ¬ ((∃ᶠ v in 𝓝[<] τ, 0 < (F.symm (value ((c i).run v))).im) ∧
            ∃ᶠ v in 𝓝[>] τ, (F.symm (value ((c i).run v))).im < 0) ∧
        ¬ ((∃ᶠ v in 𝓝[<] τ, (F.symm (value ((c i).run v))).im < 0) ∧
            ∃ᶠ v in 𝓝[>] τ, 0 < (F.symm (value ((c i).run v))).im))

/-- Actual positive cuts with geometric past have finite spherical
traces, even when the record is not simple. -/
theorem trace_is_finite {e : PlaneRay} {T : ℝ} (hgeo : e.geometricTo T) (z : ℂ) :
    ((e.prefixTo T).map (translate z)).trace ⊆ pt '' (univ : Set ℂ) := by
  have h := N30_1RayPrefix.prefixTo_map_eq_raw hgeo z
  dsimp at h
  rw [h,N15_3G1Cut.trace_ofRaw,N30_1PrefixParts.range_prefixRaw]
  exact image_mono (subset_univ _)

/-- A chosen component represented by actual simple parts satisfies
exactly the frozen finite-exception predicate for the original records
whenever the simple parts satisfy the finite-record geometry. -/
theorem finiteExceptions_of_part_geometry {m k : ℕ} {V : Window}
    (hV : smoothBoundary V) (hVc : IsCompact (closure (points V)))
    (c : Fin m → Curve) (hfin : ∀ i, (c i).trace ⊆ pt '' (univ : Set ℂ))
    (htrace : ∀ i, (c i).finiteTrace ⊆ points V)
    (label : Fin k → Fin m) (u v : Fin k → ℝ)
    (hparts : ∀ i, 0 ≤ u i ∧ u i < v i ∧ v i ≤ 1 ∧ ((c (label i)).part (u i) (v i)).Simple)
    (hUniform : CircularFaces (fun i => (c (label i)).part (u i) (v i)) V)
    (hContact : ContactGeometry (fun i => (c (label i)).part (u i) (v i)))
    {A : Set ℂ} (hA : IsComp (points V \ ⋃ i, ((c (label i)).part (u i) (v i)).finiteTrace) A) :
    finiteExceptions c V A := by
  let d (i : Fin k) := (c (label i)).part (u i) (v i)
  have hd (i : Fin k) : (d i).trace ⊆ (c (label i)).trace :=
    N30_1Subparts.trace_part_subset (hparts i).1 (hparts i).2.1.le (hparts i).2.2.1
  have he : finiteExceptions d V A := N30_1FiniteRecordGeometry.finiteExceptions_of_no_switch
    hV hVc d (fun i => (hparts i).2.2.2) (fun i => (hd i).trans (hfin (label i)))
    (fun i => (preimage_mono (hd i)).trans (htrace (label i))) hUniform hContact.1 hContact.2 hA
  exact N30_1Subparts.finiteExceptions_of_parts label u v hparts he

/-- For a finite schedule, each actual geometrically valid positive
cut has finite trace in the sphere. -/
theorem survey_trace_is_finite {n m : ℕ} (d : Survey n) (γ : Fin n → Ray)
    (s : Schedule n m) (hcut : ∀ j, ∃ t, (s j).atCut = .cut t)
    (hgeo : ∀ j T, (s j).atCut = .cut T →
      (Ray.atClock (around d.b.U (d.z (s j).label)) (γ (s j).label) T).geometricTo T) :
    ∀ j, (d.arc γ (s j)).trace ⊆ pt '' (univ : Set ℂ) := by
  intro j
  obtain ⟨t,ht⟩ := hcut j
  unfold Survey.arc
  rw [ht]
  exact trace_is_finite (hgeo j t ht) _

/-- In the ordinary simple-ray case the exact conclusion for every
admissible smooth compact window follows from the finite-record
analytic and two-contact inputs. -/
theorem finiteExceptions_of_simple_survey {n m : ℕ} (d : Survey n) (γ : Fin n → Ray)
    (s : Schedule n m) (hcut : ∀ j, ∃ t, (s j).atCut = .cut t)
    (hinside : ∀ j, (d.arc γ (s j)).finiteTrace ⊆ points d.b.U)
    (hgeo : ∀ j T, (s j).atCut = .cut T →
      (Ray.atClock (around d.b.U (d.z (s j).label)) (γ (s j).label) T).geometricTo T)
    (hsimple : ∀ j T, (s j).atCut = .cut T →
      let e := Ray.atClock (around d.b.U (d.z (s j).label)) (γ (s j).label) T
      InjOn e.η (Iic T) ∧ ∀ t ≤ T, e.η t ≠ 0)
    {V : Window} (hVc : insideCompactly V d.b.U) (hV : smoothBoundary V)
    (hK : Schedule.union d.b.U d.z γ s ⊆ points V)
    (hUniform : CircularFaces (d.arc γ ∘ s) V) (hContact : ContactGeometry (d.arc γ ∘ s))
    {A : Set ℂ} (hA : IsComp (points V \ Schedule.union d.b.U d.z γ s) A) :
    finiteExceptions (d.arc γ ∘ s) V A := by
  rw [N30_1SurveyUnion.union_eq_arc_traces d γ s hcut hinside] at hK hA
  have hs (j : Fin m) : (d.arc γ (s j)).Simple := by
    obtain ⟨t,ht⟩ := hcut j
    unfold Survey.arc
    rw [ht]
    exact N30_1SimplePrefix.simple_prefixTo_map (hgeo j t ht) (hsimple j t ht).1 (hsimple j t ht).2 _
  exact N30_1FiniteRecordGeometry.finiteExceptions_of_no_switch
    hV hVc.1 (d.arc γ ∘ s) hs (survey_trace_is_finite d γ s hcut hgeo)
    (fun j => (subset_iUnion (fun i => (d.arc γ (s i)).finiteTrace) j).trans hK)
    hUniform hContact.1 hContact.2 hA

/-- In the conical case, discard the initial tails behind enclosing
loops and apply the analytic induction to the remaining actual simple
parts. The conclusion is again the exact frozen predicate. -/
theorem finiteExceptions_of_loop_survey {n m : ℕ} (d : Survey n) (γ : Fin n → Ray)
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
          (Ray.atClock (around d.b.U (d.z (s j).label)) (γ (s j).label) T).η t = Complex.exp (w t))
    {V : Window} (hVc : insideCompactly V d.b.U) (hV : smoothBoundary V)
    (hK : Schedule.union d.b.U d.z γ s ⊆ points V)
    (hPartsGeometry : ∀ (k : ℕ) (label : Fin k → Fin m) (u v : Fin k → ℝ),
      (∀ i, 0 ≤ u i ∧ u i < v i ∧ v i ≤ 1 ∧ ((d.arc γ (s (label i))).part (u i) (v i)).Simple) →
      let c (i : Fin k) := (d.arc γ (s (label i))).part (u i) (v i)
      CircularFaces c V ∧ ContactGeometry c)
    {A : Set ℂ} (hA : IsComp (points V \ Schedule.union d.b.U d.z γ s) A) :
    finiteExceptions (d.arc γ ∘ s) V A := by
  obtain ⟨k,label,u,v,hparts,hcomp⟩ := N30_1SurveyParts.exists_simple_parts_of_survey
    d γ s hcut hinside hgeo hloops hlog hA
  obtain ⟨hUniform,hContact⟩ := hPartsGeometry k label u v hparts
  rw [N30_1SurveyUnion.union_eq_arc_traces d γ s hcut hinside] at hK
  exact finiteExceptions_of_part_geometry hV hVc.1 (d.arc γ ∘ s)
    (survey_trace_is_finite d γ s hcut hgeo)
    (fun i => (subset_iUnion (fun j => (d.arc γ (s j)).finiteTrace) i).trans hK)
    label u v hparts hUniform hContact hcomp

end IGBlueprint.Lib.N30_1SurveyGeometry
