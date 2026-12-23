import IGBlueprint.Lib.N53_3FinKnA
import IGBlueprint.Lib.N53_3FinKnB
import IGBlueprint.Lib.N53_1FinRMea
import IGBlueprint.Lib.N23_1FinPlane

/-!
# Node 53.3: the edge of the target is thin

`glue`: two fields of `NegSobolev (1/8)` which agree inside and outside of an open set are equal if its frontier has dimension below `7/4`.
`ArmEnd`: the arms of a marked cut run to infinity (part of `N53_1Fin.ArmStep`). `edge_dim`: then the frontier of the target has dimension at most `1 + q/8`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_1Fin (Arm armSet arms_ae)

/-- The part of a test in one of two disjoint open sets. -/
theorem cut_test {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) (φ : PlaneTest) (h : tsupport φ ⊆ A ∪ B) :
    ∃ α β : PlaneTest, φ = α + β ∧ tsupport α ⊆ A ∧ tsupport β ⊆ B := by
  have key : ∀ {A B : Set ℂ}, IsOpen A → IsOpen B → Disjoint A B → tsupport φ ⊆ A ∪ B →
      ∃ α : PlaneTest, (α : ℂ → ℝ) = A.indicator φ ∧ tsupport α ⊆ A := by
    intro A B hA hB hAB h
    have h1 : tsupport (A.indicator φ) ⊆ tsupport φ := N30_2ComponentTest.tsupport_indicator_subset A φ
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (A.indicator φ) := by
      refine contDiff_iff_contDiffAt.2 fun x => ?_
      by_cases hx : x ∈ tsupport φ
      · rcases h hx with hx | hx
        · exact φ.contDiff.contDiffAt.congr_of_eventuallyEq ((show ∀ᶠ y in 𝓝 x, y ∈ A from hA.mem_nhds hx).mono fun y hy => indicator_of_mem hy _)
        · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ((show ∀ᶠ y in 𝓝 x, y ∈ B from hB.mem_nhds hx).mono fun y hy => ?_)
          exact indicator_of_notMem (fun h' => disjoint_left.1 hAB h' hy) _
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ((show ∀ᶠ y in 𝓝 x, y ∈ (tsupport φ)ᶜ from (isClosed_tsupport _).isOpen_compl.mem_nhds hx).mono fun y hy => ?_)
        exact image_eq_zero_of_notMem_tsupport fun h' => hy (h1 h')
    have h3 : HasCompactSupport (A.indicator φ) := φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) h1
    refine ⟨⟨A.indicator φ, h2, h3, subset_univ _⟩, rfl, ?_⟩
    show tsupport (A.indicator φ) ⊆ A
    have h4 : tsupport (A.indicator φ) ⊆ Bᶜ :=
      closure_minimal (fun y hy hB' => hy (indicator_of_notMem (fun h' => disjoint_left.1 hAB h' hB') _)) hB.isClosed_compl
    exact fun x hx => (h (h1 hx)).resolve_right (h4 hx)
  obtain ⟨α, h1, h2⟩ := key hA hB hAB h
  obtain ⟨β, h3, h4⟩ := key hB hA hAB.symm (union_comm A B ▸ h)
  refine ⟨α, β, ?_, h2, h4⟩
  ext x
  show φ x = α x + β x
  rw [h1, h3]
  by_cases hx : x ∈ tsupport φ
  · rcases h hx with hx | hx
    · rw [indicator_of_mem hx, indicator_of_notMem (disjoint_left.1 hAB hx), add_zero]
    · rw [indicator_of_mem hx, indicator_of_notMem (disjoint_right.1 hAB hx), zero_add]
  · have h0 := image_eq_zero_of_notMem_tsupport hx
    simp [indicator, h0]

/-- **Gluing over a thin frontier.** -/
theorem glue {U : Set ℂ} (hU : IsOpen U) (hd : dimH (frontier U) < ENNReal.ofReal (7 / 4)) {S T : PlaneField} (hS : NegSobolev (1 / 8) S)
    (hT : NegSobolev (1 / 8) T) (h1 : ∀ φ : PlaneTest, tsupport φ ⊆ U → S φ = T φ) (h2 : ∀ φ : PlaneTest, tsupport φ ⊆ interior Uᶜ → S φ = T φ) :
    S = T := by
  obtain ⟨R, -, hR⟩ := N4_7Inv.conj3 (1 / 8) ⊤ (by norm_num) (by norm_num)
  have ho : IsOpen (points (⊤ : Window) \ frontier U) := isOpen_univ.sdiff isClosed_frontier
  have hd' : dimH (frontier U) < ENNReal.ofReal (2 - 2 * (1 / 8)) := by norm_num at hd ⊢; exact hd
  rw [← hR _ (subset_univ _) ho hd' S hS, ← hR _ (subset_univ _) ho hd' T hT]
  refine congrArg R (congrArg (fun y => (⟨win (points (⊤ : Window) \ frontier U), y⟩ : Patch)) (N25_2.fld_ext fun φ => ?_))
  rw [N37_3.restrictField_apply le_top, N37_3.restrictField_apply le_top]
  have hφ : tsupport (φ : ℂ → ℝ) ⊆ U ∪ interior Uᶜ := by
    refine φ.tsupport_subset.trans ?_
    show interior _ ⊆ _
    refine interior_subset.trans fun x hx => ?_
    by_cases hxU : x ∈ U
    · exact .inl hxU
    · right
      rw [interior_compl]
      exact fun hc => hx.2 ⟨hc, by rwa [hU.interior_eq]⟩
  have key : ∀ ψ : PlaneTest, tsupport (ψ : ℂ → ℝ) ⊆ U ∪ interior Uᶜ → S ψ = T ψ := fun ψ hψ => by
    obtain ⟨α, β, e, hα, hβ⟩ := cut_test hU isOpen_interior (disjoint_left.2 fun x hx hx' => (interior_subset hx' : x ∈ Uᶜ) hx) ψ hψ
    rw [e, map_add, map_add, h1 α hα, h2 β hβ]
  exact key _ (by rw [N2_3.coe_asTest φ (subset_univ _)]; exact hφ)

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i : ℕ} {o : WPField p.r → OuterView} {M : WPField p.r → PlaneField}

/-- **The arms run to infinity.** -/
def ArmEnd : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList), Env K G p z → ∀ i, ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i,
  (cutAt K G p z i h).arms.1.toInfinity ∧ (cutAt K G p z i h).arms.2.toInfinity

theorem armEnd_of (h : N53_1Fin.ArmStep) : ArmEnd := by
  intro K G p z E i
  filter_upwards [seen_ae E i, ae_restrict_of_ae E.cone, ae_restrict_of_ae (h K G p (z i) E.inp E.sector (E.adm.2.2.2.2.2.1 i))] with h h1 h2 h3
  obtain ⟨-, -, -, h4⟩ := h2.2 ((lowVisits K G p z).pin h i)
  obtain ⟨-, -, -, h5⟩ := h4 i h1
  exact (h3 _ _ ((h5 _).2 rfl)).2

theorem frontier_dom {c : ThinCut} {u w : ℂ} (hv : N53_1Fin.valid G c) (h1 : Arm c.arms.1 u) (h2 : Arm c.arms.2 w) (i1 : c.arms.1.toInfinity)
    (i2 : c.arms.2.toInfinity) : frontier (points (dom G c)) ⊆ range c.arms.1.pos ∪ range c.arms.2.pos := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h3⟩ := hv
  have hcl : IsClosed (armSet c) := (N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)
  have h4 := N23_1Fin.frontier_component_subset hcl.isOpen_compl (pt 0)
  have h3' : connectedComponentIn (armSet c)ᶜ (pt 0) = onSphere (dom G c) := h3
  rw [h3', compl_compl] at h4
  intro x hx
  have h5 : pt x ∈ frontier (onSphere (dom G c)) := by
    refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨x, hx.1, rfl⟩, fun h => hx.2 ?_⟩
    obtain ⟨y, hy, e⟩ := interior_subset h
    rw [show interior (points (dom G c)) = points (dom G c) from (dom G c).isOpen.interior_eq]
    exact OnePoint.coe_injective e ▸ hy
  have h6 := h4 h5
  rw [N53_1Fin.armSet_plane h1 h2 i1 i2] at h6
  rcases h6 with h | ⟨y, hy, h⟩
  · exact absurd h (OnePoint.coe_ne_infty x)
  · exact OnePoint.coe_injective h ▸ hy

/-- **The edge of the target is thin.** -/
theorem edge_dim (hA : ArmEnd) (E : Env K G p z) (i : ℕ) : ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i,
    dimH (frontier (points ((lowVisits K G p z).target h i))) < ENNReal.ofReal (7 / 4) := by
  have hq := N40_2Rep.sector_q_lt E.sector
  filter_upwards [cut_ae E i, hA K G p z E i, ae_restrict_of_ae (arm_dim E.sector (N42_4Fin.r_pos E.sector) hq (z i)),
    ae_restrict_of_ae (arms_ae E.sector (z i))] with h h1 h2 h3 h4
  rw [← h1.2.2]
  refine lt_of_le_of_lt ((dimH_mono (frontier_dom h1.1 (h4 _ _).1 (h4 _ _).2 h2.1 h2.2)).trans (h3 _ _)) ?_
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

end IGBlueprint.Lib.N53_3Fin
