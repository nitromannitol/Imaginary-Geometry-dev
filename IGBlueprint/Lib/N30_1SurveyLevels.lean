import IGBlueprint.Lib.N30_1ExitTrace

/-! All finite schedules use the same simultaneous level geometry.
This packages the preceding analytic proof so its remaining inputs
are precisely the sampling and contact geometry at the levels. -/

set_option autoImplicit false
noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N30_1SurveyLevels

open N30_1SurveyGeometry N30_1SelectedCut

/-- Once compact-exit geometry holds at every stored level, every
admissible finite positive survey satisfies the exact finite-exception
conclusion under the two possible kinds of traversal geometry and
the remaining circular-chart and pairwise contact inputs. -/
theorem finiteExceptions_of_levels {n : ℕ} (d : Survey n) (γ : Fin n → Ray)
    (hgeo : ∀ i k, (γ i k).geometricTo (Ray.endTime (around d.b.U (d.z i)) (γ i) k))
    (htrace : ∀ i k, (γ i k).trace (Ray.endTime (around d.b.U (d.z i)) (γ i) k) ⊆
      points (around d.b.U (d.z i)))
    (hmode : (∀ i k, InjOn (γ i k).η (Iic (Ray.endTime (around d.b.U (d.z i)) (γ i) k)) ∧
      ∀ t ≤ Ray.endTime (around d.b.U (d.z i)) (γ i) k, (γ i k).η t ≠ 0) ∨
      ((∀ i k, (γ i k).simpleLiftTo (Ray.endTime (around d.b.U (d.z i)) (γ i) k)) ∧
        ∀ i k S, ∃ u v : ℝ, u < v ∧ v ≤ S ∧ (γ i k).closes u v))
    {m : ℕ} (s : Schedule n m) (hfit : d.cutsFit γ s)
    (hcut : ∀ j, ∃ t, (s j).atCut = .cut t)
    {V : Window} (hVc : insideCompactly V d.b.U) (hV : smoothBoundary V)
    (hK : Schedule.union d.b.U d.z γ s ⊆ points V)
    (hSimpleGeometry : (∀ j, (d.arc γ (s j)).Simple) → CircularFaces (d.arc γ ∘ s) V ∧
      ContactGeometry (d.arc γ ∘ s))
    (hPartsGeometry : ∀ (k : ℕ) (label : Fin k → Fin m) (u v : Fin k → ℝ),
      (∀ i, 0 ≤ u i ∧ u i < v i ∧ v i ≤ 1 ∧ ((d.arc γ (s (label i))).part (u i) (v i)).Simple) →
      let c (i : Fin k) := (d.arc γ (s (label i))).part (u i) (v i)
      CircularFaces c V ∧ ContactGeometry c)
    {A : Set ℂ} (hA : IsComp (points V \ Schedule.union d.b.U d.z γ s) A) :
    finiteExceptions (d.arc γ ∘ s) V A := by
  have hlive (j : Fin m) (T : ℝ) (hT : (s j).atCut = .cut T) :
      Ray.live (around d.b.U (d.z (s j).label)) (γ (s j).label) T := by
    have h := hfit j
    dsimp at h
    rwa [hT] at h
  have hG (j : Fin m) (T : ℝ) (hT : (s j).atCut = .cut T) :
      (Ray.atClock (around d.b.U (d.z (s j).label)) (γ (s j).label) T).geometricTo T :=
    atClock_geometricTo (hlive j T hT) (hgeo (s j).label)
  have hIn (j : Fin m) : (d.arc γ (s j)).finiteTrace ⊆ points d.b.U := by
    obtain ⟨t,ht⟩ := hcut j
    unfold Survey.arc
    rw [ht]
    exact front_inside (hlive j t ht) (hgeo (s j).label) (htrace (s j).label)
  rcases hmode with hsimple | ⟨hlog,hloop⟩
  · have hSimple (j : Fin m) (T : ℝ) (hT : (s j).atCut = .cut T) := atClock_simple_past
      (hlive j T hT) (fun k => (hsimple (s j).label k).1) (fun k => (hsimple (s j).label k).2)
    have hs (j : Fin m) : (d.arc γ (s j)).Simple := by
      obtain ⟨t,ht⟩ := hcut j
      unfold Survey.arc
      rw [ht]
      exact N30_1SimplePrefix.simple_prefixTo_map (hG j t ht) (hSimple j t ht).1 (hSimple j t ht).2 _
    obtain ⟨hUniform,hContact⟩ := hSimpleGeometry hs
    exact finiteExceptions_of_simple_survey d γ s hcut hIn hG hSimple hVc hV hK hUniform hContact hA
  · have hL (j : Fin m) (T : ℝ) (hT : (s j).atCut = .cut T) (S : ℝ) (hST : S < T) :
      ∃ w : ℝ → ℂ, ContinuousOn w (Icc S T) ∧ InjOn w (Icc S T) ∧
        ∀ t ∈ Icc S T,
          (Ray.atClock (around d.b.U (d.z (s j).label)) (γ (s j).label) T).η t = Complex.exp (w t) := by
      obtain ⟨w,hwc,hwi,hw⟩ := atClock_simpleLiftTo (hlive j T hT) (hlog (s j).label)
      exact ⟨w,hwc.mono Icc_subset_Iic_self,hwi.mono Icc_subset_Iic_self,fun t ht => (hw t ht.2).symm⟩
    exact finiteExceptions_of_loop_survey d γ s hcut hIn hG
      (fun j T ht => atClock_early_loops (hlive j T ht) (hloop (s j).label))
      hL hVc hV hK hPartsGeometry hA

end IGBlueprint.Lib.N30_1SurveyLevels
