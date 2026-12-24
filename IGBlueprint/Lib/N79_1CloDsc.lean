import IGBlueprint.Lib.N79_1CloThr
import IGBlueprint.Lib.N79_1PosInsCvp

/-!
# Node 79.1, `RayStep`, the field of a disc: helpers from rational points in rational discs

`RayProp`: for one field on a window, a disc ray is simple near each time, stays in its disc, and just before each inner time a piece of it is a
piece of a disc ray with rational data in any given rational disc around the point. `ae_rayProp`: almost surely for the Gaussian free field of
a disc, from 27.3 (`ae_confined`), 28.2 (`ae_fine`) and 28.3 (`code_sample`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Pos (discRay disc_code reads_finish)
open IGBlueprint.Lib.N43_1Fin (Reads code_sample version_of flow_good ae_rg_one)
open IGBlueprint.Lib.N43_2Fin (frozen27_3 frozen28_3)
open IGBlueprint.Lib.N28_2Fin (Fine IsPath low_alive)
open IGBlueprint.Lib.N25_1Fin (Rg)

attribute [-instance] curveTopology

/-- The facts of one ray curve. -/
theorem reads_facts {U W : Window} {z : ℂ} {γ : Ray} {S : Curve} (hF : Fine (around U z) γ) (h : Reads U z γ W S) :
    LocSimple S ∧ S.finish ∉ onSphere W ∧ ∀ σ ∈ Ioo (0:ℝ) 1, S.run σ ∈ onSphere W := by
  obtain ⟨w, hw, hw'⟩ := reads_finish h
  obtain ⟨T, hT, h1, -, θ, hθ⟩ := reads_clock (k := 1) (φ := 0) hF h
  refine ⟨hθ.loc fun t ht => IsPath.arc hF.isPath t (low_alive hT ht), ?_, fun σ hσ => ?_⟩
  · rintro ⟨x, hx, e⟩
    exact hw' (OnePoint.coe_injective (e.trans hw) ▸ hx)
  · obtain ⟨t, ht, rfl⟩ := hθ.surj σ ⟨hσ.1, hσ.2.le⟩
    have : t < T := lt_of_le_of_ne ht fun e => by rw [e, hθ.top] at hσ; exact lt_irrefl _ hσ.2
    exact ⟨_, h1 t this, (hθ.run t ht).symm⟩

/-- **Helpers from rational points, for one field.** -/
def RayProp (q : ℝ) (c z : ℂ) (δ η ε : ℝ) {X : Window} (g : Fld X) : Prop :=
  LocSimple (discRay q c z δ η ε g) ∧ (∀ σ ∈ Ioo (0:ℝ) 1, (discRay q c z δ η ε g).run σ ∈ pt '' ball c δ) ∧
    ∀ (c' : ℂ) (δ' η' ε' : ℚ), ratPoint c' → (δ':ℝ) < η' → (η':ℝ) < ε' → closedBall c' (ε':ℝ) ⊆ ball c δ →
      ∀ σ ∈ Ioo (0:ℝ) 1, (discRay q c z δ η ε g).run σ ∈ pt '' ball c' (δ':ℝ) → ∀ κ < σ, ∃ z' : ℂ, ratPoint z' ∧ z' ∈ ball c' (δ':ℝ) ∧
        LocSimple (discRay q c' z' δ' η' ε' g) ∧ (discRay q c' z' δ' η' ε' g).finish ∉ pt '' ball c' (δ':ℝ) ∧
          ∃ u' v' : ℝ, κ < u' ∧ u' < v' ∧ v' < σ ∧ ((discRay q c z δ η ε g).part u' v').subarc (discRay q c' z' δ' η' ε' g)

theorem sphere_ball (c : ℂ) (r : ℝ) : onSphere (win (ball c r)) = pt '' ball c r := by
  unfold onSphere; rw [N79_1.points_disc]

theorem ball_facts (c : ℂ) {r : ℝ} (hr : 0 < r) : Greenian (win (ball c r)) ∧ IsConnected (points (win (ball c r))) ∧ win (ball c r) ≠ ⊤ := by
  have hfar : Disjoint (points (win (ball c r))) (ball (c+((2*r+1 : ℝ) : ℂ)) 1) := by
    rw [N79_1.points_disc]
    refine ball_disjoint_ball ?_
    rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hne : (ball c r).Nonempty := ⟨c, mem_ball_self hr⟩
  refine ⟨⟨by rw [N79_1.points_disc]; exact hne, N22_1.zbAdmissible_of_disjoint_ball one_pos hfar⟩, ?_, ?_⟩
  · rw [N79_1.points_disc]; exact (convex_ball c r).isConnected hne
  · intro h
    have h1 : points (win (ball c r)) = univ := by rw [h]; rfl
    rw [N79_1.points_disc] at h1
    exact NormedSpace.unbounded_univ ℝ ℂ (h1 ▸ isBounded_ball)

/-- Rational points are dense in a window. -/
theorem exists_rat_dense (W : Window) (hW : (points W).Nonempty) : ∃ z : ℕ → ℂ, denseList W z ∧ ∀ i, ratPoint (z i) := by
  set S : Set ℂ := {c | c ∈ points W ∧ ratPoint c} with hS
  have hd : points W ⊆ closure S := fun w hw => by
    refine Metric.mem_closure_iff.2 fun r hr => ?_
    obtain ⟨c, δ, η, ε, h1, h2, h3, h4, h5⟩ := N79_1Pos.exists_disc (D := points W ∩ ball w r) (W.isOpen.inter isOpen_ball) ⟨hw, mem_ball_self hr⟩
    have h6 := h5 (mem_closedBall_self ((pos_of_mem_ball h2).trans (h3.trans h4)).le)
    exact ⟨c, ⟨h6.1, h1⟩, by rw [dist_comm]; exact h6.2⟩
  have hne : S.Nonempty := by
    obtain ⟨w, hw⟩ := hW
    exact closure_nonempty_iff.1 ⟨w, hd hw⟩
  have hc : S.Countable := by
    refine (countable_range fun q : ℚ × ℚ => (q.1:ℂ) + (q.2:ℂ) * Complex.I).mono ?_
    rintro c ⟨-, u, v, e⟩
    exact ⟨(u, v), e.symm⟩
  obtain ⟨z, hz⟩ := hc.exists_eq_range hne
  exact ⟨z, ⟨by rw [← hz]; exact fun x hx => hx.1, by rw [← hz]; exact hd⟩, fun i => (hz.symm ▸ mem_range_self i : z i ∈ S).2⟩

/-- **The deterministic part.** The rays from the points `y i` help the ray from `z`. -/
theorem rayProp_of {U X : Window} {q : ℝ} {ι : Type} {z : ℂ} {γ₀ : Ray} {y : ι → ℂ} {γ : ι → Ray} {c : ℂ} {δ η ε : ℝ} {g : Fld X}
    (hF₀ : Fine (around U z) γ₀) (hF : ∀ i, Fine (around U (y i)) (γ i)) (hr : ∀ i, Rg (.flow q 0 0) (around U (y i)) (γ i))
    (hH : ∀ r u v, r < u → u < v → (Passage.ray U z γ₀ q 0).freshInterval r v → ∀ O ∈ 𝓝 ((Passage.ray U z γ₀ q 0).pos r),
      ∃ i, (Passage.ray U z γ₀ q 0).confinedHelper (Passage.ray U (y i) (γ i) q 0) q r u v O)
    (hy : ∀ i, ratPoint (y i)) (h0 : Reads U z γ₀ (win (ball c δ)) (discRay q c z δ η ε g))
    (hD : ∀ (i : ι) (c' : ℂ) (δ' η' ε' : ℚ), ratPoint c' → y i ∈ ball c' (δ':ℝ) → (δ':ℝ) < η' → (η':ℝ) < ε' →
      closedBall c' (ε':ℝ) ⊆ ball c δ → Reads U (y i) (γ i) (win (ball c' (δ':ℝ))) (discRay q c' (y i) δ' η' ε' g)) :
    RayProp q c z δ η ε g := by
  obtain ⟨e1, -, e2⟩ := reads_facts hF₀ h0
  rw [sphere_ball] at e2
  refine ⟨e1, e2, fun c' δ' η' ε' b1 b2 b3 b4 σ hσ hin κ hκ => ?_⟩
  obtain ⟨i, hi, h3⟩ := helper_before hF₀ hF hr h0 hH hσ hin hκ
  have h4 := hD i c' δ' η' ε' b1 hi b2 b3 b4
  obtain ⟨f1, f2, -⟩ := reads_facts (hF i) h4
  rw [sphere_ball] at f2
  exact ⟨y i, hy i, hi, f1, f2, h3 _ h4⟩

/-- **Almost surely helpers from rational points.** -/
theorem ae_rayProp {q : ℝ} (hq : flowing q) {c z : ℂ} {δ η ε : ℝ} (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) :
    ∀ᵐ g ∂gffLaw (win (ball c ε)) (fun _ => 0), RayProp q c z δ η ε g := by
  have hδ : 0 < δ := pos_of_mem_ball hz
  have hε : 0 < ε := hδ.trans (h1.trans h2)
  set W := win (ball c ε) with hW
  obtain ⟨hWg, hWc, hWt⟩ := ball_facts c hε
  have hpt : points W = ball c ε := N79_1.points_disc c ε
  have hmW : Harmonic (points W) (fun _ : ℂ => (0:ℝ)) := fun _ _ => InnerProductSpace.harmonicAt_const 0
  -- the list of the starting points
  obtain ⟨d, hd, hdr⟩ := exists_rat_dense W hWg.1
  let y : ℕ → ℂ := fun n => Nat.casesOn n z d
  have hy : ∀ i, y i ∈ points W := fun i => by
    rcases i with - | i
    · rw [hpt]; exact ball_subset_ball (h1.trans h2).le hz
    · exact hd.1 ⟨i, rfl⟩
  have hyd : denseList W y := ⟨by rintro _ ⟨i, rfl⟩; exact hy i, hd.2.trans (closure_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i + 1, rfl⟩))⟩
  have hdr' : ∀ i, i ≠ 0 → ratPoint (y i) := fun i hi => by
    rcases i with - | i
    · exact absurd rfl hi
    · exact hdr i
  obtain ⟨Λ, hO, -⟩ := N43_1Fin.exists_familyM N22_1Fin.n22_1_of hq hWg hWt hWc y hy 0 hmW
  have hprob : IsProbabilityMeasure Λ := hO.2.2.1
  have hs := hO.2.2.2.2.1
  have hfit := hO.2.1
  have hlaw : HasLawOn Λ Prod.fst (gffLaw W fun _ => 0) := by
    have h := hO.2.2.2.1
    rwa [show (Background.proper W fun _ => 0).law = gffLaw W fun _ => 0 from ite_eq_right hWt] at h
  have a1 : ∀ᵐ x ∂Λ, ∀ i, Fine (around W (y i)) (N28_2Fin.decR (x.2 i)) := ae_all_iff.2 fun i =>
    N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (flow_good hq) (show (Seed.flow q 0 0).q < 4 from hq.2) hfit (hs i)
  have a2 : ∀ᵐ x ∂Λ, ∀ i, Rg (.flow q 0 0) (around W (y i)) (N28_2Fin.decR (x.2 i)) := ae_all_iff.2 fun i =>
    ae_rg_one (flow_good hq) hfit (hs i)
  have a3 := N27_5Fin.ae_confined (frozen27_3 q hq).1 hO hyd 0
  -- one disc ray is the stopped ray
  have one : ∀ (i : ℕ) (c' : ℂ) (δ' η' ε' : ℝ), y i ∈ ball c' δ' → δ' < η' → η' < ε' → ball c' ε' ⊆ ball c ε → closedBall c' η' ⊆ ball c ε →
      ∀ᵐ x ∂Λ, Reads W (y i) (N28_2Fin.decR (x.2 i)) (win (ball c' δ')) (discRay q c' (y i) δ' η' ε' x.1) := by
    intro i c' δ' η' ε' b1 b2 b3 b4 b5
    have hδ' : 0 < δ' := pos_of_mem_ball b1
    have d1 := code_sample (flow_good hq) (version_of frozen28_3 hq) hfit (hs i) (W := win (ball c' δ')) (O := win (ball c' η'))
      (by rw [N79_1.points_disc]; exact b1)
      (by rw [N79_1.points_disc]; exact (convex_ball _ _).isConnected ⟨_, b1⟩)
      (by rw [N79_1.points_disc]; exact (convex_ball _ _).isConnected ⟨_, ball_subset_ball b2.le b1⟩) (N79_1.disc_compactly c' hδ' b2)
      (by
        show insideCompactly _ W
        unfold insideCompactly
        rw [N79_1.points_disc, closure_ball _ (hδ'.trans b2).ne', hpt]
        exact ⟨isCompact_closedBall _ _, b5⟩)
    have d2 := disc_code hq hWg.2 hmW b1 b2 b3 (by rw [hpt]; exact b4)
    rw [← hlaw.2] at d2
    filter_upwards [d1, ae_of_ae_map hlaw.1 d2] with x e1 e2
    rw [e2]
    rw [zero_mul] at e1
    exact e1
  have a4 := one 0 c δ η ε hz h1 h2 subset_rfl (closedBall_subset_ball h2)
  have a5 : ∀ᵐ x ∂Λ, ∀ (i : ℕ) (u v δ' η' ε' : ℚ), y i ∈ ball ((u:ℂ) + (v:ℂ) * Complex.I) (δ':ℝ) → (δ':ℝ) < η' → (η':ℝ) < ε' →
      closedBall ((u:ℂ) + (v:ℂ) * Complex.I) (ε':ℝ) ⊆ ball c ε → Reads W (y i) (N28_2Fin.decR (x.2 i))
        (win (ball ((u:ℂ) + (v:ℂ) * Complex.I) (δ':ℝ))) (discRay q ((u:ℂ) + (v:ℂ) * Complex.I) (y i) δ' η' ε' x.1) := by
    simp only [ae_all_iff]
    intro i u v δ' η' ε' b1 b2 b3 b4
    exact one i _ δ' η' ε' b1 b2 b3 (ball_subset_closedBall.trans b4) ((closedBall_subset_closedBall b3.le).trans b4)
  have key : ∀ᵐ x ∂Λ, RayProp q c z δ η ε x.1 := by
    filter_upwards [a1, a2, a3, a4, a5] with x c1 c2 c3 c4 c5
    have hsub : ball c δ ⊆ ball c ε := ball_subset_ball (h1.trans h2).le
    refine rayProp_of (ι := {i : ℕ // i ≠ 0}) (U := W) (z := z) (γ₀ := N28_2Fin.decR (x.2 0)) (y := fun i => y i.1)
      (γ := fun i => N28_2Fin.decR (x.2 i.1)) (c1 0) (fun i => c1 i.1) (fun i => c2 i.1) c3 (fun i => hdr' i.1 i.2) c4 ?_
    rintro i c' δ' η' ε' ⟨u, v, rfl⟩ b1 b2 b3 b4
    exact c5 i.1 u v δ' η' ε' b1 b2 b3 (b4.trans hsub)
  have : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  have h5 := N79_1Image.ae_map_of_standard (f := Prod.fst) hlaw.1 (P := RayProp q c z δ η ε) key
  rwa [hlaw.2] at h5

end IGBlueprint.Lib.N79_1Clo
