import MoT.S03F2B

/-!
# F2, part C: independence of the local fields and the rest, in the plane
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovExt LQGMetric.MarkovZB
open LQGMetric.MarkovHarm LQGMetric.MarkovGauss
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace MoT.S03F2

open MoT.S03F1

/-! ## Independence of fields from independence of pairings -/

section Fields
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- the pairings generate at least the fields -/
theorem comap_fields_le {ι : Type} {U : ι → Window} (Y : ∀ i, Ω → Fld (U i)) :
    MeasurableSpace.comap (fun ω i => Y i ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (p : Σ i, Test (U i)) => Y p.1 ω p.2) MeasurableSpace.pi := by
  refine Measurable.comap_le ?_
  let _ : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω (p : Σ i, Test (U i)) => Y p.1 ω p.2) MeasurableSpace.pi
  refine measurable_pi_iff.2 fun i => Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  exact (measurable_pi_apply (X := fun _ : (Σ i, Test (U i)) => ℝ) ⟨i, φ⟩).comp (comap_measurable _)

theorem comap_field_le {U : Window} (Y : Ω → Fld U) :
    MeasurableSpace.comap Y inferInstance ≤
      MeasurableSpace.comap (fun ω (φ : Test U) => Y ω φ) MeasurableSpace.pi := by
  refine Measurable.comap_le ?_
  let _ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (φ : Test U) => Y ω φ) MeasurableSpace.pi
  exact Lib.N2_3R.measurable_fld_iff.2 fun φ => (measurable_pi_apply φ).comp (comap_measurable _)

theorem indep_fields {ι : Type} {U : ι → Window} {W : Window} {Y : ∀ i, Ω → Fld (U i)}
    {R : Ω → Fld W} (h : IndepFun (fun ω (p : Σ i, Test (U i)) => Y p.1 ω p.2)
      (fun ω (φ : Test W) => R ω φ) P) : IndepFun (fun ω i => Y i ω) R P := by
  rw [IndepFun_iff_Indep] at h ⊢
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h (comap_fields_le Y)) (comap_field_le R)

theorem iIndep_fields {ι : Type} {U : ι → Window} {Y : ∀ i, Ω → Fld (U i)}
    (h : iIndepFun (fun i ω (φ : Test (U i)) => Y i ω φ) P) : iIndepFun Y P := by
  rw [iIndepFun_iff_iIndep] at h ⊢
  exact iIndep_of_iIndep_of_le h fun i => comap_field_le (Y i)

end Fields

/-! ## The splitting in the plane -/

section Plane
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {σ : Measure ℂ} {G : Ω → PlaneField}

omit [IsProbabilityMeasure P] in
theorem gau_mem (hσ : IsPin ⊤ σ) (hG : IsGauss ⊤ (pinKer kerC σ) P G) (φ : PlaneTest) :
    MemLp (fun ω => G ω φ) 2 P := (isGauss_iff_gau.1 hG).memLp (ker_pin hσ) trivial

theorem gau_inner (hσ : IsPin ⊤ σ) (hG : IsGauss ⊤ (pinKer kerC σ) P G) (φ ψ : PlaneTest) :
    ⟪(gau_mem hσ hG φ).toLp, (gau_mem hσ hG ψ).toLp⟫ = pair (pinKer kerC σ) φ ψ := by
  have H := isGauss_iff_gau.1 hG
  rw [inner_toLp_eq_cov _ _ (H.mean (ker_pin hσ) trivial)]
  exact H.cov (ker_pin hσ) trivial trivial

/-- covariance of the local field with `G` -/
theorem inner_part (hσ : IsPin ⊤ σ) (hG : IsGauss ⊤ (pinKer kerC σ) P G) {V : Window}
    (hV : Bornology.IsBounded (V : Set ℂ)) (h0 : σ (V : Set ℂ) = 0) {Y : Ω → PlaneField}
    (hY : Part P G V Y) (φ ψ : PlaneTest) :
    ⟪(hY.memLp φ).toLp, (gau_mem hσ hG ψ).toLp⟫ = gq V φ ψ := by
  obtain ⟨f, h1, h2⟩ := hY.approx hV (gau_mem hσ hG) φ
  have h3 := h2.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (gau_mem hσ hG ψ).toLp))
  refine tendsto_nhds_unique h3 ?_
  have e : ∀ n, ⟪(gau_mem hσ hG (lp (f n))).toLp, (gau_mem hσ hG ψ).toLp⟫ =
      ⟪gradFeat V (f n).1, rz V ψ⟫ := fun n => by
    rw [gau_inner hσ hG, pair_pin_lp hσ h0, real_inner_comm, rz_inner hV ψ (f n).2]
  simp only [e]
  rw [gq_eq hV]
  exact h1.inner tendsto_const_nhds

/-- covariance of two local fields -/
theorem inner_parts (hσ : IsPin ⊤ σ) (hG : IsGauss ⊤ (pinKer kerC σ) P G) {V W : Window}
    (hV : Bornology.IsBounded (V : Set ℂ)) (h0 : σ (V : Set ℂ) = 0)
    (hW : Bornology.IsBounded (W : Set ℂ)) {Y Y' : Ω → PlaneField}
    (hY : Part P G V Y) (hY' : Part P G W Y') (φ ψ : PlaneTest) {c : ℝ}
    (hc : ∀ f : ℕ → zsSub (W : Set ℂ), Tendsto (fun n => gradFeat W (f n).1) atTop (𝓝 (rz W ψ)) →
      Tendsto (fun n => gq V φ (lp (f n))) atTop (𝓝 c)) :
    ⟪(hY.memLp φ).toLp, (hY'.memLp ψ).toLp⟫ = c := by
  obtain ⟨f, h1, h2⟩ := hY'.approx hW (gau_mem hσ hG) ψ
  have h3 := (tendsto_const_nhds (x := (hY.memLp φ).toLp)).inner (𝕜 := ℝ) h2
  refine tendsto_nhds_unique h3 ?_
  simp only [inner_part hσ hG hV h0 hY]
  exact hc f h1

theorem gauss_space (hσ : IsPin ⊤ σ) (hG : IsGauss ⊤ (pinKer kerC σ) P G) {V : Window}
    (hV : Bornology.IsBounded (V : Set ℂ)) {Y : Ω → PlaneField} (hY : Part P G V Y) (φ : PlaneTest) :
    (hY.memLp φ).toLp ∈ gaussSpace (fun (φ : PlaneTest) ω => G ω φ) (gau_mem hσ hG) := by
  obtain ⟨f, -, h2⟩ := hY.approx hV (gau_mem hσ hG) φ
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h2
    (Eventually.of_forall fun n => toLp_mem_gaussSpace (gau_mem hσ hG) _)

variable {ι : Type} [Fintype ι] {V : ι → Window} {Y : ι → Ω → PlaneField}

omit [IsProbabilityMeasure P] [MeasurableSpace Ω] in
theorem rest_apply (ω : Ω) (ψ : PlaneTest) : (G ω - ∑ i, Y i ω) ψ = G ω ψ - ∑ i, Y i ω ψ := by
  change G ω ψ - (∑ i, Y i ω) ψ = _
  rw [sum_apply]

/-- **The local fields in disjoint bounded open sets, which are not charged by the pin, and the rest
are independent.** -/
theorem parts_indep (hσ : IsPin ⊤ σ) (hG : IsGauss ⊤ (pinKer kerC σ) P G)
    (hV : ∀ i, Bornology.IsBounded (V i : Set ℂ)) (h0 : ∀ i, σ (V i : Set ℂ) = 0)
    (hd : Pairwise fun i j => Disjoint (V i : Set ℂ) (V j)) (hY : ∀ i, Part P G (V i) (Y i)) :
    iIndepFun Y P ∧ IndepFun (fun ω i => Y i ω) (fun ω => G ω - ∑ i, Y i ω) P := by
  have H := isGauss_iff_gau.1 hG
  have hK := ker_pin hσ
  have hgp : IsGaussianProcess (fun (φ : PlaneTest) ω => G ω φ) P :=
    (H.gaussian hK).comp_right fun φ : PlaneTest => (⟨φ, trivial⟩ : (⊤ : Submodule ℝ PlaneTest))
  have hc : ∀ φ : PlaneTest, P[fun ω => G ω φ] = 0 := fun φ => H.mean hK trivial
  have h2 := gau_mem hσ hG
  have hYY : ∀ i j φ ψ, ⟪((hY i).memLp φ).toLp, ((hY j).memLp ψ).toLp⟫ =
      if i = j then gq (V i) φ ψ else 0 := by
    intro i j φ ψ
    split_ifs with hij
    · subst hij
      refine inner_parts hσ hG (hV i) (h0 i) (hV i) (hY i) (hY i) φ ψ fun f hf => ?_
      simp only [gq_eq (hV i), rz_lp (hV i)]
      exact tendsto_const_nhds.inner hf
    · refine inner_parts hσ hG (hV i) (h0 i) (hV j) (hY i) (hY j) φ ψ fun f _ => ?_
      have : ∀ n, gq (V i) φ (lp (f n)) = 0 := fun n => by
        rw [gq_eq (hV i), rz_zero (φ := lp (f n)) fun x hx => ?_, inner_zero_right]
        rw [lp_eq]
        exact (cmTestOn (f n)).zero_on_compl fun hx' => (Set.disjoint_left.1 (hd hij)) hx hx'
      simp only [this]; exact tendsto_const_nhds
  let W : (Σ _ : ι, PlaneTest) ⊕ PlaneTest → Lp ℝ 2 P := Sum.elim (fun p => ((hY p.1).memLp p.2).toLp)
    fun ψ => (h2 ψ).toLp - ∑ i, ((hY i).memLp ψ).toLp
  have hW : ∀ x, W x ∈ gaussSpace (fun (φ : PlaneTest) ω => G ω φ) h2 := by
    rintro (⟨i, φ⟩ | ψ)
    · exact gauss_space hσ hG (hV i) (hY i) φ
    · exact sub_mem (toLp_mem_gaussSpace h2 ψ)
        (Submodule.sum_mem _ fun i _ => gauss_space hσ hG (hV i) (hY i) ψ)
  have hRm : ∀ ψ : PlaneTest, MemLp (fun ω => (G ω - ∑ i, Y i ω) ψ) 2 P := fun ψ => by
    have : (fun ω => (G ω - ∑ i, Y i ω) ψ) = fun ω => G ω ψ - ∑ i, Y i ω ψ := by
      funext ω; exact rest_apply ω ψ
    rw [this]
    exact (h2 ψ).sub (memLp_finsetSum _ fun i _ => (hY i).memLp ψ)
  have hRe : ∀ ψ : PlaneTest, (W (Sum.inr ψ) : Ω → ℝ) =ᵐ[P] fun ω => (G ω - ∑ i, Y i ω) ψ := by
    intro ψ
    filter_upwards [Lp.coeFn_sub (h2 ψ).toLp (∑ i, ((hY i).memLp ψ).toLp),
      Lp.coeFn_fun_finsetSum (μ := P) (p := 2) Finset.univ (fun i => ((hY i).memLp ψ).toLp),
      (h2 ψ).coeFn_toLp, ae_all_iff.2 fun i => ((hY i).memLp ψ).coeFn_toLp] with ω e1 e2 e3 e4
    rw [rest_apply]
    change ((h2 ψ).toLp - ∑ i, ((hY i).memLp ψ).toLp : Lp ℝ 2 P) ω = _
    rw [e1, Pi.sub_apply, e2, e3]
    simp only [e4]
  have hWe : ∀ x, (W x : Ω → ℝ) =ᵐ[P] Sum.elim (fun (p : Σ _ : ι, PlaneTest) ω => Y p.1 ω p.2)
      (fun (ψ : PlaneTest) ω => (G ω - ∑ i, Y i ω) ψ) x := by
    rintro (⟨i, φ⟩ | ψ)
    · exact ((hY i).memLp φ).coeFn_toLp
    · exact hRe ψ
  have hJ := (isGaussianProcess_of_mem_gaussSpace hgp hc h2 W hW).congr hWe
  have hYm : ∀ i φ, AEMeasurable (fun ω => Y i ω φ) P := fun i φ =>
    ((hY i).memLp φ).aestronglyMeasurable.aemeasurable
  have hcov : ∀ i φ {Z : Ω → ℝ} (hZ : MemLp Z 2 P), cov[fun ω => Y i ω φ, Z; P] =
      ⟪((hY i).memLp φ).toLp, hZ.toLp⟫ := fun i φ Z hZ =>
    (inner_toLp_eq_cov _ _ ((hY i).ext.centered φ)).symm
  constructor
  · refine iIndep_fields ?_
    refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (S := fun _ : ι => PlaneTest)
      (X := fun i φ ω => Y i ω φ) (hJ.comp_right Sum.inl) (fun i φ => hYm i φ) fun i j hij φ ψ => ?_
    rw [hcov i φ ((hY j).memLp ψ), hYY, ite_eq_right hij]
  · refine indep_fields ?_
    refine hJ.indepFun_of_covariance_eq_zero (fun p => hYm p.1 p.2)
      (fun ψ => (hRm ψ).aestronglyMeasurable.aemeasurable) fun p ψ => ?_
    rw [hcov p.1 p.2 (hRm ψ)]
    have e : (hRm ψ).toLp = (h2 ψ).toLp - ∑ i, ((hY i).memLp ψ).toLp :=
      Lp.ext ((hRm ψ).coeFn_toLp.trans (hRe ψ).symm)
    rw [e, inner_sub_right, inner_sum, inner_part hσ hG (hV _) (h0 _) (hY _)]
    simp only [hYY]
    simp

end Plane

end MoT.S03F2
