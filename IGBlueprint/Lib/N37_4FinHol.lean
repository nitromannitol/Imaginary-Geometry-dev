import IGBlueprint.Lib.N37_4FinRay

/-!
# Node 37.4: the step `HoleStep`

Only finitely many faces before a given face are not inside the domain. All faces before `C` are pockets of one prefix of the ray. The points
outside of the domain which are not in the exterior of this prefix form a compact set, and the pockets are open, disjoint and cover it.
A pocket without a point outside of the domain has its closure in the domain.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin

variable {e : PlaneRay} {T : ℝ} {z : ℂ} {U : Window} {a : Ray} {p : Seed}

theorem ext_open (h : Ln e) (s : ℝ) : IsOpen (e.exterior s) :=
  (((isClosed_pt_trace h.fine.gen s).isOpen_compl).connectedComponentIn).preimage OnePoint.continuous_coe

/-- The points which are not in the exterior form a compact set. -/
theorem compl_ext (h : Ln e) (s : ℝ) : IsCompact (e.exterior s)ᶜ := by
  have hO : IsOpen (e.domain s) := ((isClosed_pt_trace h.fine.gen s).isOpen_compl).connectedComponentIn
  have hp : pole ∈ e.domain s := mem_connectedComponentIn fun ⟨w, _, he⟩ => OnePoint.coe_ne_infty w he
  have h1 : ∀ᶠ w in cocompact ℂ, w ∈ e.exterior s := by
    rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty.eventually (hO.mem_nhds hp)
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 h1
  exact hK.of_isClosed_subset (ext_open h s).isClosed_compl (compl_subset_comm.1 hKs)

/-- The numbers of a pocket. -/
abbrev Quad := ℝ × ℝ × ℝ × ℝ

def rg (e : PlaneRay) (q : Quad) : Set ℂ := reg e q.1 q.2.1 q.2.2.1 q.2.2.2

def Pk (e : PlaneRay) (T : ℝ) (q : Quad) : Prop := Pck e T q.1 q.2.1 q.2.2.1 q.2.2.2

/-- **Finitely many pockets contain a point outside of the domain.** -/
theorem Rays.finite_pockets (r : Rays U a) (m : Mate U a T e) (p : Seed) : {q | Pk e T q ∧ ¬ rg e q ⊆ points U}.Finite := by
  set F := (points U)ᶜ ∩ (e.exterior T)ᶜ with hF
  have hFc : IsCompact F := (compl_ext m.ln T).inter_left U.isOpen.isClosed_compl
  have hcov : F ⊆ ⋃ q : {q // Pk e T q}, rg e q.1 := fun w hw => by
    obtain ⟨s₀, s₁, t₀, t₁, P, hz⟩ := pocket m.ln p (fun h => hw.1 (r.trace_sub m h)) hw.2
    exact mem_iUnion.2 ⟨⟨(s₀, s₁, t₀, t₁), P⟩, hz⟩
  obtain ⟨S, hS⟩ := hFc.elim_finite_subcover (fun q : {q // Pk e T q} => rg e q.1) (fun q => q.2.reg_open m.ln) hcov
  refine (S.finite_toSet.image Subtype.val).subset ?_
  rintro q ⟨hq, hn⟩
  obtain ⟨w, hw, hwU⟩ := not_subset.1 hn
  obtain ⟨q', hq', hw'⟩ := mem_iUnion₂.1 (hS ⟨hwU, hq.not_ext m.ln hw⟩)
  refine ⟨q', hq', ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := reg_inj m.ln q'.2 hq hw' hw
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-- **`HoleStep` for one ray.** -/
theorem Rays.holes (r : Rays U a) {D₀ : Window → SlitFace} (hD : SlitFace.decomposition p U a D₀) {C : Window} (hC : Face U a C) :
    {V | Face U a V ∧ (D₀ V).inOrder (D₀ C) ∧ ¬ insideCompactly V U}.Finite := by
  by_cases ho : ∃ u, (D₀ C).opens = some u
  swap
  · refine Set.finite_empty.subset ?_
    rintro V ⟨-, ⟨s, t, -, ht, -⟩, -⟩
    exact ho ⟨t, ht⟩
  obtain ⟨u, hu⟩ := ho
  obtain ⟨h1, h2, -⟩ := ((hD.1 C).1 hC).2.2.1 u hu
  obtain ⟨T, hT, hT1, hT2⟩ := Rays.exists_two h1 h2
  obtain ⟨e, m⟩ := r.mate T hT
  refine ((r.finite_pockets m p).image fun q => (⟨interior (rg e q ∩ points U), isOpen_interior⟩ : Window)).subset ?_
  rintro V ⟨hV, ⟨v, u', hv, hu', hvu⟩, hi⟩
  obtain rfl := Option.some.inj (hu.symm.trans hu')
  have h3 : v.1 ≤ u.1 ∧ v.2 ≤ u.2 := by
    rcases hvu with rfl | h
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨h.1.le, h.2.le⟩
  obtain ⟨hVe, hVv⟩ := (hD.1 V).1 hV
  obtain ⟨s₀, s₁, t₀, t₁, P, -, -, hP⟩ := r.of_valid hVv hv m (h3.1.trans hT1) (h3.2.trans hT2)
  rw [hVe] at hP
  refine ⟨(s₀, s₁, t₀, t₁), ⟨P, fun hsub => hi ?_⟩, TopologicalSpace.Opens.ext ?_⟩
  · have hVr : points V = reg e s₀ s₁ t₀ t₁ := hP.trans (inter_eq_left.2 hsub)
    obtain ⟨K, hK, h4, h5⟩ := P.reg_closure m.ln
    rw [← hVr] at h4
    exact ⟨hK.of_isClosed_subset isClosed_closure h4, h4.trans (h5.trans (union_subset hsub (r.trace_sub m)))⟩
  · show interior (reg e s₀ s₁ t₀ t₁ ∩ points U) = points V
    rw [← hP]; exact V.isOpen.interior_eq

/-- **`HoleStep`.** -/
theorem holeStep : HoleStep := by
  intro p U Ω _ d m P hd
  exact (ae_rays d m P hd).mono fun x r D₀ hD C hC => r.holes hD hC

end IGBlueprint.Lib.N37_4Fin
