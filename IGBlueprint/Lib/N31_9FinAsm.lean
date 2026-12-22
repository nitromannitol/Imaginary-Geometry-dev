import IGBlueprint.Lib.N31_7Fin
import IGBlueprint.Lib.N31_9FinNo
import IGBlueprint.Lib.N31_9FinFork
import IGBlueprint.Lib.N31_8Fin
import IGBlueprint.Lib.N31_3Fin
import IGBlueprint.S31Nets

/-!
# Node 31.9: the two fields are equal

`disc_or_fork`: on each disc the difference of two fields with the same geometries is constant, or it has a fork (31.7, 31.5).
`ae_no_fork`: there are no forks. `field_same`: so the fields are equal, by 31.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_9Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N31_8Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ} {k θ : ℝ} {z w : ℕ → ℂ}
  {h₁ h₂ : Ω → Fld U} {γ₁ γ₂ : Ω → ℕ → Ray} {G : ℕ → Fld U → Ray}

/-- The rays along any field with the right law. -/
theorem Ref.along (H : Ref U m k θ w G) (hP : IsProbabilityMeasure P) {h : Ω → Fld U} (hl : HasLawOn P h (gffLaw U m)) :
    SameField (.proper U m) k P w (fun _ => θ) h fun x i => G i (h x) := by
  have hVt : ¬ (Background.proper U m).U = ⊤ := H.mean.2.1
  refine ⟨H.flow, H.fit, hP, ⟨hl.1, hl.2.trans ((Measure.map_id).symm.trans H.law.2)⟩, fun i =>
    ⟨(H.smp i).1, (H.meas i).comp_aemeasurable hl.1, (ite_eq_right hVt).mpr ?_⟩⟩
  have h1 := N31_3Fin.sample_law H.mean (H.smp i)
  have mF : Measurable fun f : Fld U => (G i f, moveField (around U (w i)) (w i) (θ * (sd k).σ) f) :=
    (H.meas i).prodMk (measurable_moveField around_maps)
  refine ⟨mF.comp_aemeasurable hl.1, ?_⟩
  refine Eq.trans ?_ h1.2
  have h2 := AEMeasurable.map_map_of_aemeasurable mF.aemeasurable hl.1
  rw [hl.2] at h2
  exact h2.symm

/-- The integers of the two samples. -/
def Dif (w : ℕ → ℂ) (G : ℕ → Fld U → Ray) (f g : Fld U) (j : ℕ) : ℤ := ix w G f j - ix w G g j

/-- **One disc: constant, or a fork.** -/
theorem disc_or_fork (hk2 : k ≠ 2) (hint : ∃ i : ℤ, 2 / (4 - k) = i) (H : Ref U m k θ w G) (hw : range w = dyadicSeeds U)
    (a₁ : denseRays P m k θ z h₁ γ₁) (a₂ : denseRays P m k θ z h₂ γ₂)
    (ha : ∀ᵐ x ∂P, geometries U z (γ₁ x) = geometries U z (γ₂ x)) {o : ℂ} {s : ℝ} (hs : 0 < s)
    (ho : insideCompactly (ballWin o (6 * s)) U) :
    ∀ᵐ x ∂P, (∃ c, Represents (h₁ x - h₂ x) (ball o s) fun _ => c) ∨
      ∃ p ρ, 0 < ρ ∧ ball p ρ ⊆ ball o s ∧ ForkAt w (Dif w G (h₁ x) (h₂ x)) p ρ := by
  have hk := H.flow
  have hPr : IsProbabilityMeasure P := a₁.2.2.2.2.1
  have hμ := (N22_1Fin.isWPField_wpField (N31_3Fin.period_pos hk)).1
  set V := ballWin o (4 * s) with hVd
  have hVU : V ≤ U := by
    intro v hv
    refine ho.2 (subset_closure ?_)
    have hv' : v ∈ ball o (4 * s) := by rw [← ball_points]; exact hv
    rw [ball_points]
    exact ball_subset_ball (by linarith) hv'
  have hsV : ball o s ⊆ points V := by rw [ball_points]; exact ball_subset_ball (by linarith)
  let a : TreeSample U Ω := ⟨h₁, γ₁, fun x i => G i (h₁ x)⟩
  let b : TreeSample U Ω := ⟨h₂, γ₂, fun x i => G i (h₂ x)⟩
  have va : a.valid P m k θ z w := ⟨a₁.1, a₁.2.1, a₁.2.2, H.along hPr (dense_law a₁)⟩
  have vb : b.valid P m k θ z w := ⟨a₂.1, a₂.2.1, a₂.2.2, H.along hPr (dense_law a₂)⟩
  obtain ⟨K, kg, k1⟩ := IGBlueprint.Lib.N31_7Fin.n31_7 P m k θ z w a b va vb hw ha o s hs ho
  obtain ⟨l1, l1'⟩ := localLaw P m k θ z h₁ γ₁ a₁ o s hs ho
  obtain ⟨l2, l2'⟩ := localLaw P m k θ z h₂ γ₂ a₂ o s hs ho
  have k2 : ∀ᵐ x ∂P, ∀ e : Side, ∀ᵐ f ∂K (reduceField (period k) (restrictField V (e.select (h₁ x) (h₂ x)))),
      f.part V = reduceField (period k) (restrictField V (e.select (h₁ x) (h₂ x))) ∧
        SkelJ k θ (h₁ x - h₂ x) o s w (Dif w G (h₁ x) (h₂ x)) f.rep := by
    filter_upwards [k1] with x hx e
    exact hx e
  have key := complete P (wpField (period k)) (fun f => f.part V) K K _ _ kg kg l1 l2 l1' l2'
    (fun f g => Rules k (θ + π) (θ + π) f.rep g.rep) (planeBanks @IGBlueprint.n31_5 k (θ + π) (θ + π) hk)
    (fun x f => f.part V = reduceField (period k) (restrictField V (h₁ x)) ∧
      SkelJ k θ (h₁ x - h₂ x) o s w (Dif w G (h₁ x) (h₂ x)) f.rep)
    (fun x f => f.part V = reduceField (period k) (restrictField V (h₂ x)) ∧
      SkelJ k θ (h₁ x - h₂ x) o s w (Dif w G (h₁ x) (h₂ x)) f.rep)
    (k2.mono fun x hx => hx .left) (k2.mono fun x hx => hx .right)
  filter_upwards [key] with x ⟨f₁, f₂, ⟨e1, s1⟩, ⟨e2, s2⟩, hR⟩
  obtain ⟨j, hj⟩ := linked_one hVU e1 e2
  refine ball_or_fork hk hk2 hint (hsV.trans hVU) s1 s2.skel hR ⟨j, fun A hA => hj A (hA.trans hsV)⟩ fun A hA hAn hAs => ?_
  obtain ⟨y, hy⟩ := hAn
  obtain ⟨y', hy', hyw⟩ := mem_closure_iff.1 (N31_3Fin.dyadic_dense U (hVU (hsV (hAs hy)))) A hA hy
  rw [← hw] at hyw
  obtain ⟨j, rfl⟩ := hyw
  exact ⟨j, hy'⟩

/-- **No forks**, in countably many discs at once. -/
theorem ae_no_fork (H : Ref U m k θ w G) (hw : range w = dyadicSeeds U) (l₁ : HasLawOn P h₁ (gffLaw U m))
    (l₂ : HasLawOn P h₂ (gffLaw U m))
    (hg : ∀ᵐ x ∂P, ∀ i, Ray.geometry U (w i) (G i (h₁ x)) = Ray.geometry U (w i) (G i (h₂ x))) :
    ∀ᵐ x ∂P, ∀ p ρ, 0 < ρ → ball p ρ ⊆ points U → ¬ ForkAt w (Dif w G (h₁ x) (h₂ x)) p ρ := by
  have key : ∀ (n : ℕ) (q : ℚ), 0 < (q : ℝ) → insideCompactly (ballWin (TopologicalSpace.denseSeq ℂ n) (6 * q)) U →
      ∀ᵐ x ∂P, ∀ p ρ, 0 < ρ → ball p ρ ⊆ ball (TopologicalSpace.denseSeq ℂ n) q → ∀ ρ' : ℝ, 0 < ρ' →
        ball (TopologicalSpace.denseSeq ℂ n) q ⊆ ball p ρ' → ¬ ForkAt w (Dif w G (h₁ x) (h₂ x)) p ρ' := by
    intro n q hq ho
    set o := TopologicalSpace.denseSeq ℂ n with ho'
    have hne : (w ⁻¹' ball o q).Nonempty := by
      have h1 : o ∈ points U := ho.2 (subset_closure (by rw [ball_points]; exact mem_ball_self (by positivity)))
      obtain ⟨y, hy, hyw⟩ := mem_closure_iff.1 (N31_3Fin.dyadic_dense U h1) _ isOpen_ball (mem_ball_self hq)
      rw [← hw] at hyw
      obtain ⟨j, rfl⟩ := hyw
      exact ⟨j, hy⟩
    obtain ⟨e, he⟩ := (Set.to_countable (w ⁻¹' ball o q)).exists_eq_range hne
    have hmem : ∀ i, w (e i) ∈ ball o q := fun i => (he ▸ mem_range_self i : e i ∈ w ⁻¹' ball o q)
    have hex : ∀ᵐ f ∂gffLaw U m, finiteExits U (w ∘ e) (fun i => G (e i) f) o q := by
      filter_upwards [(IGBlueprint.n31_1 (gffLaw U m) (.proper U m) k θ w id (fun f i => G i f) H.same hw).2 o q hq ho] with f ⟨h1, h2⟩
      exact ⟨fun i hi => h1 (e i) hi, h2.subset fun x ⟨i, hi, hx⟩ => ⟨e i, hi, hx⟩⟩
    filter_upwards [no_fork (H.comp e) hq ho hmem hex l₁ l₂ (hg.mono fun x hx i => hx (e i))] with x hx p ρ hρ hsub ρ' _ hsub' ⟨c, c', h3, hD, hF⟩
    refine hx ⟨c, c', h3, fun i => hD (e i) (hsub' (hmem i)), fun ε hε => ?_⟩
    obtain ⟨i, j, hi, hj, ei, ej⟩ := hF (min (ε / 2) ρ) (lt_min (half_pos hε) hρ)
    have h4 : ∀ l, w l ∈ ball p (min (ε / 2) ρ) → ∃ l', e l' = l := fun l hl => by
      have : l ∈ w ⁻¹' ball o q := hsub (ball_subset_ball (min_le_right _ _) hl)
      rwa [he] at this
    obtain ⟨i, rfl⟩ := h4 i hi
    obtain ⟨j, rfl⟩ := h4 j hj
    refine ⟨i, j, ?_, ei, ej⟩
    have h5 := (mem_ball.1 hi).trans_le (min_le_left _ _)
    have h6 := (mem_ball.1 hj).trans_le (min_le_left _ _)
    rw [dist_comm] at h6
    show dist (w (e i)) (w (e j)) < ε
    linarith [dist_triangle (w (e i)) p (w (e j))]
  have h1 : ∀ᵐ x ∂P, ∀ (n : ℕ) (q : ℚ), 0 < (q : ℝ) → insideCompactly (ballWin (TopologicalSpace.denseSeq ℂ n) (6 * q)) U →
      ∀ p ρ, 0 < ρ → ball p ρ ⊆ ball (TopologicalSpace.denseSeq ℂ n) q → ∀ ρ' : ℝ, 0 < ρ' →
        ball (TopologicalSpace.denseSeq ℂ n) q ⊆ ball p ρ' → ¬ ForkAt w (Dif w G (h₁ x) (h₂ x)) p ρ' := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q : ℝ) ∧ insideCompactly (ballWin (TopologicalSpace.denseSeq ℂ n) (6 * q)) U
    · exact (key n q hq.1 hq.2).mono fun x hx _ _ => hx
    · exact .of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hq
  filter_upwards [h1] with x hx p ρ hρ hU
  obtain ⟨n, q, hq, ho, s, hs, hsub⟩ := exists_disc_near (U := ballWin p ρ) (p := p) (by rw [ball_points]; exact mem_ball_self hρ)
  have h2 : closure (points (ballWin (TopologicalSpace.denseSeq ℂ n) (6 * q))) ⊆ ball p ρ := by
    have := ho.2; rwa [ball_points p] at this
  refine hx n q hq ⟨ho.1, h2.trans hU⟩ p s hs hsub ρ hρ (Subset.trans ?_ h2)
  rw [ball_points]
  exact (ball_subset_ball (by linarith)).trans subset_closure

/-- **The two fields are equal.** -/
theorem field_same (hk2 : k ≠ 2) (hint : ∃ i : ℤ, 2 / (4 - k) = i) (a₁ : denseRays P m k θ z h₁ γ₁)
    (a₂ : denseRays P m k θ z h₂ γ₂) (ha : ∀ᵐ x ∂P, geometries U z (γ₁ x) = geometries U z (γ₂ x)) : ∀ᵐ x ∂P, h₁ x = h₂ x := by
  have hm := a₁.1
  have hPr : IsProbabilityMeasure P := a₁.2.2.2.2.1
  have e1 := dense_law a₁
  have e2 := dense_law a₂
  -- the dyadic points and their rays
  have hcount : (dyadicSeeds U).Countable := by
    refine (countable_range fun q : ℕ × ℤ × ℤ => ((q.2.1 : ℂ) + q.2.2 * Complex.I) / 2 ^ q.1).mono ?_
    rintro z ⟨-, n, a, b, rfl⟩
    exact ⟨(n, a, b), rfl⟩
  have hne : (dyadicSeeds U).Nonempty := by
    obtain ⟨u, hu⟩ := hm.2.2.1.nonempty
    exact closure_nonempty_iff.1 ⟨u, N31_3Fin.dyadic_dense U hu⟩
  obtain ⟨w, hw⟩ := hcount.exists_eq_range hne
  have hwU : ∀ i, w i ∈ points U := fun i => (hw ▸ mem_range_self i : w i ∈ dyadicSeeds U).1
  obtain ⟨G, H⟩ := exists_ref hm a₁.2.2.1 a₁.2.2.2.1 θ hwU
  have hg : ∀ᵐ x ∂P, ∀ i, Ray.geometry U (w i) (G i (h₁ x)) = Ray.geometry U (w i) (G i (h₂ x)) := by
    let a : TreeSample U Ω := ⟨h₁, γ₁, fun x i => G i (h₁ x)⟩
    let b : TreeSample U Ω := ⟨h₂, γ₂, fun x i => G i (h₂ x)⟩
    have va : a.valid P m k θ z w := ⟨a₁.1, a₁.2.1, a₁.2.2, H.along hPr (dense_law a₁)⟩
    have vb : b.valid P m k θ z w := ⟨a₂.1, a₂.2.1, a₂.2.2, H.along hPr (dense_law a₂)⟩
    obtain ⟨F, -, hF⟩ := N31_3Fin.determination U m k θ z w
    filter_upwards [hF P a va, hF P b vb, ha] with x h1 h2 h3 i
    have h4 : a.additional w x = b.additional w x := by
      rw [← h1, ← h2]; exact congrArg F h3
    exact congrFun h4 i
  have h1 : ∀ᵐ x ∂P, ∀ (n : ℕ) (q : ℚ), 0 < (q : ℝ) → insideCompactly (ballWin (TopologicalSpace.denseSeq ℂ n) (6 * q)) U →
      (∃ c, Represents (h₁ x - h₂ x) (ball (TopologicalSpace.denseSeq ℂ n) q) fun _ => c) ∨
        ∃ p ρ, 0 < ρ ∧ ball p ρ ⊆ ball (TopologicalSpace.denseSeq ℂ n) q ∧ ForkAt w (Dif w G (h₁ x) (h₂ x)) p ρ := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q : ℝ) ∧ insideCompactly (ballWin (TopologicalSpace.denseSeq ℂ n) (6 * q)) U
    · exact (disc_or_fork hk2 hint H hw.symm a₁ a₂ ha hq.1 hq.2).mono fun x hx _ _ => hx
    · exact .of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hq
  have h2 : ∀ᵐ x ∂P, ∃ c, h₁ x = shift (h₂ x) c := by
    filter_upwards [h1, ae_no_fork H hw.symm e1 e2 hg] with x hx hx'
    obtain ⟨c, hc⟩ := glue U (h₁ x - h₂ x) hm.2.2.1.isPreconnected fun p hp => by
      obtain ⟨n, q, hq, ho, s, hs, hsub⟩ := exists_disc_near hp
      rcases hx n q hq ho with ⟨c, hc⟩ | ⟨p', ρ, hρ, h3, h4⟩
      · exact ⟨s, hs, c, fun ψ hψ => hc ψ (hψ.trans hsub)⟩
      · refine absurd h4 (hx' p' ρ hρ (h3.trans (Subset.trans ?_ ho.2)))
        rw [ball_points]
        exact (ball_subset_ball (by linarith)).trans subset_closure
    refine ⟨c, ?_⟩
    rw [shift, ← hc, add_sub_cancel]
  have h3 := Lib.N31_4.pinning P m hm _ _ (N30_2Fin.gff_mk hm.1 hm.2.2.2 e1) (N30_2Fin.gff_mk hm.1 hm.2.2.2 e2) (by
    filter_upwards [h2, e1.1.ae_eq_mk, e2.1.ae_eq_mk] with x hx hx1 hx2
    rw [← hx1, ← hx2]; exact hx)
  filter_upwards [h3, e1.1.ae_eq_mk, e2.1.ae_eq_mk] with x hx hx1 hx2
  rw [hx1, hx2]; exact hx

end IGBlueprint.Lib.N31_9Fin
