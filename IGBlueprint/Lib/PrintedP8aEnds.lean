/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import IGBlueprint.Boundary
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.PrintedP8aDisc
import InteractingSLE.Spec.Sec6.Prop61BExplored
import InteractingSLE.Spec.Seal.Final
import InteractingSLE.Spec.AuditFix.BoundaryContact
import InteractingSLE.Spec.Restart.ClockFlow
import InteractingSLE.Spec.Restart.FCK2BdryVisit
import InteractingSLE.Spec.Restart.FCK2TermSource
import InteractingSLE.Spec.Restart.RetEndLimit
import InteractingSLE.Spec.Supplement.GB7aCmp
import InteractingSLE.Spec.Supplement.GB7aFlow
import InteractingSLE.Spec.Supplement.RLCGJump
import InteractingSLE.Spec.Supplement.SBW5Middle
import InteractingSLE.Spec.Supplement.SBS3AsmShift
import InteractingSLE.Spec.Supplement.S9BTransfer
import InteractingSLE.Spec.Sec7.ContinuityProbCollision
import InteractingSLE.Spec.Sec7.Lemma77Sep
import InteractingSLE.Spec.Exist.StagedLawData

/-!
# Two boundary flow lines which do not cross: the prime ends of a component between them

For two flow lines of one field from points of the real line, ordered so that they do not cross, a
component of the complement of the two traces which is not a component of the complement of either one
has only finitely many exceptional prime ends: at every other prime end the chart has a limit on one of
the traces or on the real line, and near that point the union of the two traces is that one trace.

The conclusion is the geometric part of the premise of
`InteractingSLE.Sec6.ae_eqOn_component_union_of_tendsto_global`. A component which is a component of the
complement of one trace needs no prime ends (`InteractingSLE.Sec6.ae_eqOn_of_union_of_components`).

Almost surely each line is a simple trace which does not return to a region it has cut off, and each
of the two lines misses a side of the other: for different angles by the monotonicity of flow lines,
for equal angles by their merging. The boundary heights at the end point of one line forbid the other
line to pass through it from the wrong side. The rest is plane topology.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (chiC)
open QuantumZipper renaming H → uhp
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE (IsPiecewiseConstantBoundaryData sleLambda HasOrderedProperCompletions
  AgreeAsCurvesAfter IsGeneratingTrace fillH)
open InteractingSLE.PiecewiseConstantBoundaryData (leftLim rightLim)
open InteractingSLE.Supp9B (refl reflectCurve)
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

namespace P8a

/-! ## What is known almost surely about one line -/

/-- The almost sure properties of one flow line which the argument uses. -/
structure LineData (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (x θ κ : ℝ) (b : ℝ → ℝ) (J : Finset ℝ) : Prop where
  path : InteractingSLE.Restart.IsPathGood η ζ x
  far : ζ = ⊤ → Tendsto (fun t => ‖η t‖) atTop atTop
  term : ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = ζ → (η T).im = 0 ∧
    (((η T).re ≤ x ∧ sleLambda κ ≤ leftLim b (η T).re + θ * chiC κ) ∨
      (x ≤ (η T).re ∧ rightLim b (η T).re + θ * chiC κ ≤ -sleLambda κ))
  live : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ y : ℝ, η t = y →
    (y ≤ x → leftLim b y + θ * chiC κ < sleLambda κ) ∧
    (x ≤ y → -sleLambda κ < rightLim b y + θ * chiC κ)
  visit : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → ∀ y : ℝ, y ∉ J →
    (x < y → κ / 2 - 2 ≤ InteractingSLE.Sec4.cumWeightRight κ (b y + θ * chiC κ) → η t ≠ y) ∧
    (y < x → κ / 2 - 2 ≤ InteractingSLE.Sec4.cumWeightLeft κ (b y + θ * chiC κ) → η t ≠ y)
  jump : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < ζ → ∀ y ∈ J, y ≠ x → η t ≠ y

theorem transient_norm {η : ℝ≥0 → ℂ} (h : Tendsto (pt ∘ η) atTop (𝓝 pole)) :
    Tendsto (fun t => ‖η t‖) atTop atTop := by
  have h1 : Tendsto η atTop (cocompact ℂ) := by
    rw [← coclosedCompact_eq_cocompact]
    intro s hs
    have h2 : (OnePoint.some '' s ∪ {OnePoint.infty} : Set (OnePoint ℂ)) ∈ 𝓝 (OnePoint.infty) := by
      rw [OnePoint.nhds_infty_eq]
      exact mem_sup.2 ⟨mem_map.2 (mem_of_superset hs fun z hz => Or.inl ⟨z, hz, rfl⟩), Or.inr rfl⟩
    change η ⁻¹' s ∈ atTop
    refine mem_of_superset (h h2) fun t ht => ?_
    rcases ht with ⟨z, hz, e⟩ | e
    · have e' : z = η t := OnePoint.coe_injective e
      show η t ∈ s
      exact e' ▸ hz
    · exact absurd e (OnePoint.coe_ne_infty _)
  exact tendsto_norm_cocompact_atTop.comp h1

theorem ae_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : 0 < k) (hk4 : k < 4) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, LineData (η ω) (ζ ω) x θ k b.value b.changes := by
  have hb' : IsPiecewiseConstantBoundaryData b.value b.changes := hb
  filter_upwards [
    InteractingSLE.Restart.ae_isPathGood_of_isFlowLine InteractingSLE.Theorem15.aux25Statement
      hk hk4 hη,
    IGBlueprint.Lib.N5_2.ae_transient hk (IGBlueprint.Lib.N5_2.word_ordered b k x θ) hη,
    InteractingSLE.Restart.FCPlumb.ae_original_terminal_bad_incident hk hb' hη,
    InteractingSLE.Restart.FCPlumb.ae_live_real_incident_bounds hk hk4 hb' hh hη,
    InteractingSLE.Supp8.GB7aFlowStatement.ae_forall InteractingSLE.Supp8.gb7aFlowStatement
      hk hk4 hb' hh hη,
    InteractingSLE.RLC.jumpVisitStatement k hk hk4 b.value b.changes hb' x θ P h hh η ζ hη]
    with ω h1 h2 h3 h4 h5 h6
  exact ⟨h1, fun h => transient_norm (h2 h), h3, h4, h5, h6⟩

/-! ## A line of positive lifetime is a good line -/

theorem fillH_subset_of_subset {A₁ A₂ : Set ℂ} (h1 : IsClosed A₁) (h2 : IsClosed A₂)
    (h12 : A₁ ⊆ A₂) (h : A₂ ∩ uhp ⊆ fillH A₁) : fillH A₂ ⊆ fillH A₁ := by
  rintro z ⟨hzH, hz⟩
  rw [h2.closure_eq] at hz
  by_cases hz2 : z ∈ A₂
  · exact h ⟨hz2, hzH⟩
  have hb : Bornology.IsBounded (connectedComponentIn (uhp \ A₂) z) := hz.resolve_left hz2
  by_contra hcon
  have hz1 : z ∉ A₁ := fun h' => hz2 (h12 h')
  have hu : ¬ Bornology.IsBounded (connectedComponentIn (uhp \ A₁) z) := fun h' =>
    hcon ⟨hzH, Or.inr (by rwa [h1.closure_eq])⟩
  have hD : connectedComponentIn (uhp \ A₁) z ⊆ uhp \ A₂ := by
    intro w hw
    have hwm := connectedComponentIn_subset _ _ hw
    refine ⟨hwm.1, fun hw2 => ?_⟩
    obtain ⟨-, hw'⟩ := h ⟨hw2, hwm.1⟩
    rw [h1.closure_eq] at hw'
    rcases hw' with hw' | hw'
    · exact hwm.2 hw'
    · rw [← connectedComponentIn_eq hw] at hw'
      exact hu hw'
  exact hu (hb.subset (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨hzH, hz1⟩) hD))

theorem realTr_image_Icc (α : ℝ≥0 → ℂ) (t : ℝ≥0) :
    InteractingSLE.Restart.RetEnd.realTr α '' Icc 0 (t : ℝ) = α '' Icc 0 t := by
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs.2⟩,
      congrArg α Real.toNNReal_coe⟩

section Good

variable {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x θ κ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ}

theorem goodLine (h : LineData η ζ x θ κ b J) (hζ : 0 < ζ) : GoodLine η ζ x := by
  obtain ⟨hinj, w, hw, hw0, hg⟩ := h.path
  have hcont : ContinuousOn η {t | (t : ℝ≥0∞) ≤ ζ} :=
    (hg.2.1.add (continuousOn_const (c := (x : ℂ)))).congr fun t _ => (sub_add_cancel _ _).symm
  refine ⟨hζ, InteractingSLE.Sec7.IsPathGood.zero h.path, hcont, hinj, ?_, h.far, ?_⟩
  · intro t₁ t₂ h12 h2
    by_contra hcon
    push Not at hcon
    set α : ℝ≥0 → ℂ := fun t => η t - x with hα
    have hg' := InteractingSLE.IsGeneratingTrace.mono_horizon hg h2
    have hw' : ContinuousOn w {t | (t : ℝ≥0∞) < (t₂ : ℝ≥0∞)} :=
      hw.mono fun t ht => lt_of_lt_of_le ht h2
    have hsm := InteractingSLE.Restart.RetEnd.strictMonoOn_fillH_realTr hg' hw' hw0
    have hlt := hsm (a := (t₁ : ℝ)) ⟨t₁.coe_nonneg, NNReal.coe_le_coe.2 h12.le⟩
      (b := (t₂ : ℝ)) ⟨t₂.coe_nonneg, le_rfl⟩ (NNReal.coe_lt_coe.2 h12)
    simp only [realTr_image_Icc] at hlt
    have hshift : ∀ t : ℝ≥0, α '' Icc 0 t = (fun z : ℂ => z - (x : ℂ)) '' (η '' Icc 0 t) :=
      fun t => (image_image (fun z : ℂ => z - (x : ℂ)) η _).symm
    have hcl : ∀ t ≤ t₂, IsClosed (η '' Icc 0 t) := fun t ht =>
      (isCompact_Icc.image_of_continuousOn (hcont.mono fun s hs =>
        le_trans (ENNReal.coe_le_coe.2 (hs.2.trans ht)) h2)).isClosed
    have hsub : η '' Icc 0 t₂ ∩ uhp ⊆ fillH (η '' Icc 0 t₁) := by
      rintro _ ⟨⟨s, hs, rfl⟩, hH⟩
      rcases le_or_gt s t₁ with h' | h'
      · exact ⟨hH, Or.inl (subset_closure ⟨s, ⟨hs.1, h'⟩, rfl⟩)⟩
      · have := hcon s ⟨h', hs.2⟩
        by_contra hc
        exact this ⟨hH, hc⟩
    have hfill := fillH_subset_of_subset (hcl t₁ h12.le) (hcl t₂ le_rfl)
      (image_mono (Icc_subset_Icc_right h12.le)) hsub
    refine hlt.not_ge ?_
    show fillH (α '' Icc 0 t₂) ⊆ fillH (α '' Icc 0 t₁)
    rw [hshift, hshift, InteractingSLE.Theorem14.SB.S3.Asm.fillH_image_sub,
      InteractingSLE.Theorem14.SB.S3.Asm.fillH_image_sub]
    exact image_mono hfill
  · intro T hT
    refine (h.term T ?_ hT).1
    rw [← hT] at hζ
    exact_mod_cast hζ

/-! ## The end of one line is not passed by the other -/

/-- If a line `N` passes, before its end, through the end point of the line `M`, then the angles of
the two lines are ordered by the side of the seed of `M` on which that point lies. -/
theorem of_pass_end {M N : ℝ≥0 → ℂ} {ζM ζN : ℝ≥0∞} {xM xN θM θN : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4)
    (hb : IsPiecewiseConstantBoundaryData b J)
    (hM : LineData M ζM xM θM κ b J) (hN : LineData N ζN xN θN κ b J) (hζ : 0 < ζM)
    {t s : ℝ≥0} (ht : (t : ℝ≥0∞) < ζN) (hs : (s : ℝ≥0∞) = ζM) (he : N t = M s) :
    ((M s).re < xM ∧ θN < θM) ∨ (xM < (M s).re ∧ θM < θN) := by
  have hs0 : 0 < s := by rw [← hs] at hζ; exact_mod_cast hζ
  obtain ⟨him, hterm⟩ := hM.term s hs0 hs
  set w : ℝ := (M s).re with hw
  have hMw : M s = (w : ℂ) := Complex.ext (by simp [hw]) (by simp [him])
  have hNw : N t = (w : ℂ) := he.trans hMw
  have hne : w ≠ xM := fun h => by
    exact InteractingSLE.Theorem14.SB.W5Middle.terminal_ne_seed hM.path hs0 hs (by rw [hMw, h])
  have hlive := hN.live t ht w hNw
  have hχ : 0 < chiC κ := InteractingSLE.Sec4.chiC_pos hκ hκ4
  have hΛ : 0 < sleLambda κ := InteractingSLE.Sec4.sleLambda_pos hκ
  have hang : ∀ θ θ' : ℝ, θ * chiC κ < θ' * chiC κ → θ < θ' := fun θ θ' h =>
    lt_of_mul_lt_mul_right h hχ.le
  -- away from the seed of `N`, the point is not a jump
  have hjump : w ≠ xN → w ∉ J := by
    intro hwN hwJ
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [InteractingSLE.Sec7.IsPathGood.zero hN.path] at hNw
      exact hwN (by exact_mod_cast hNw.symm)
    · exact hN.jump t (pos_iff_ne_zero.2 ht0) ht w hwJ hwN hNw
  have hbound : ∀ h : ℝ, ¬ κ / 2 - 2 ≤ h / sleLambda κ - 1 → h < sleLambda κ := by
    intro h hh
    rw [not_le, sub_lt_iff_lt_add, div_lt_iff₀ hΛ] at hh
    exact lt_of_lt_of_le hh (mul_le_of_le_one_left hΛ.le (by linarith))
  rcases hterm with ⟨hle, hty⟩ | ⟨hge, hty⟩
  · have hlt : w < xM := lt_of_le_of_ne hle hne
    refine Or.inl ⟨hlt, hang _ _ ?_⟩
    rcases le_or_gt w xN with h | h
    · have := hlive.1 h
      linarith
    · have hwJ := hjump h.ne'
      have h1 := (hN.visit t ht.le w hwJ).1 h
      have h2 : b w + θN * chiC κ < sleLambda κ :=
        hbound _ fun hc => h1 hc hNw
      rw [InteractingSLE.Exist.StagedLaw.leftLim_eq_of_notMem hb hwJ] at hty
      linarith
  · have hlt : xM < w := lt_of_le_of_ne hge hne.symm
    refine Or.inr ⟨hlt, hang _ _ ?_⟩
    rcases le_or_gt xN w with h | h
    · have := hlive.2 h
      linarith
    · have hwJ := hjump h.ne
      have h1 := (hN.visit t ht.le w hwJ).2 h
      have h2 : -(b w + θN * chiC κ) < sleLambda κ :=
        hbound _ fun hc => h1 (by rwa [InteractingSLE.Sec4.cumWeightLeft]) hNw
      rw [InteractingSLE.Exist.StagedLaw.rightLim_eq_of_notMem hb hwJ] at hty
      linarith

end Good

/-! ## Reflection -/

/-- The reflection in the imaginary axis as a homeomorphism. -/
def reflHomeo : ℂ ≃ₜ ℂ where
  toFun := refl
  invFun := refl
  left_inv := InteractingSLE.Supp9B.refl_refl
  right_inv := InteractingSLE.Supp9B.refl_refl
  continuous_toFun := InteractingSLE.Supp9B.continuous_refl
  continuous_invFun := InteractingSLE.Supp9B.continuous_refl

theorem refl_mem_H {z : ℂ} : refl z ∈ uhp ↔ z ∈ uhp := by
  show 0 < (refl z).im ↔ 0 < z.im
  rw [InteractingSLE.Supp9B.refl_im]

theorem norm_refl (z : ℂ) : ‖refl z‖ = ‖z‖ := by
  rw [InteractingSLE.Supp9B.refl, norm_neg, Complex.norm_conj]

theorem refl_image_eq_preimage (A : Set ℂ) : refl '' A = refl ⁻¹' A :=
  congrFun (image_eq_preimage_of_inverse (f := refl) (g := refl)
    InteractingSLE.Supp9B.refl_refl InteractingSLE.Supp9B.refl_refl) A

theorem trace_reflect (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) :
    trace (reflectCurve η) ζ = refl '' trace η ζ :=
  (image_image refl η _).symm

/-- A point which the reflected set fills is the reflection of a point which the set fills. -/
theorem refl_mem_fillH_of {A : Set ℂ} {z : ℂ} (h : refl z ∈ fillH (refl '' A)) : z ∈ fillH A := by
  obtain ⟨hH, h⟩ := h
  have hzH : z ∈ uhp := refl_mem_H.1 hH
  have hcl : closure (refl '' A) = refl '' closure A := (reflHomeo.image_closure A).symm
  have hmem : ∀ S : Set ℂ, refl z ∈ refl '' S ↔ z ∈ S := fun S =>
    InteractingSLE.Supp9B.refl_injective.mem_set_image
  refine ⟨hzH, ?_⟩
  rw [hcl] at h
  rcases h with h | h
  · exact Or.inl ((hmem _).1 h)
  by_cases hzc : z ∈ closure A
  · exact Or.inl hzc
  refine Or.inr ?_
  have hset : uhp \ refl '' closure A = refl '' (uhp \ closure A) := by
    ext v
    rw [refl_image_eq_preimage, refl_image_eq_preimage]
    show v ∈ uhp ∧ refl v ∉ closure A ↔ refl v ∈ uhp ∧ refl v ∉ closure A
    rw [refl_mem_H]
  have hcomp : refl '' connectedComponentIn (uhp \ closure A) z =
      connectedComponentIn (uhp \ refl '' closure A) (refl z) := by
    rw [hset]
    exact reflHomeo.image_connectedComponentIn ⟨hzH, hzc⟩
  rw [← hcomp] at h
  obtain ⟨R, hR⟩ := h.exists_norm_le
  refine (isBounded_iff_forall_norm_le).2 ⟨R, fun v hv => ?_⟩
  have := hR _ (mem_image_of_mem refl hv)
  rwa [norm_refl] at this

theorem goodLine_reflect {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x : ℝ} (h : GoodLine η ζ x) :
    GoodLine (reflectCurve η) ζ (-x) := by
  refine ⟨h.pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show refl (η 0) = ((-x : ℝ) : ℂ)
    rw [h.zero, InteractingSLE.Supp9B.refl, Complex.conj_ofReal, Complex.ofReal_neg]
  · exact InteractingSLE.Supp9B.continuous_refl.comp_continuousOn h.cont
  · exact fun a ha c hc e => h.inj ha hc (InteractingSLE.Supp9B.refl_injective e)
  · intro t₁ t₂ h12 h2
    obtain ⟨s, hs, hH, hf⟩ := h.fresh t₁ t₂ h12 h2
    refine ⟨s, hs, refl_mem_H.2 hH, fun hc => hf (refl_mem_fillH_of ?_)⟩
    rwa [image_image]
  · intro htop
    exact (h.trans htop).congr fun t => (norm_refl _).symm
  · intro T hT
    show (refl (η T)).im = 0
    rw [InteractingSLE.Supp9B.refl_im]
    exact h.endReal T hT

theorem misses_of_reflect {A B : Set ℂ} (h : Misses (refl '' A) (refl '' B)) : Misses A B := by
  obtain ⟨L, R, hS, hd⟩ := h
  have hcl : ∀ S : Set ℂ, closure (refl ⁻¹' S) = refl ⁻¹' closure S := fun S =>
    (reflHomeo.preimage_closure S).symm
  have hadh : ∀ S : Set ℂ, refl '' A ∩ uhp ⊆ closure S → A ∩ uhp ⊆ closure (refl ⁻¹' S) := by
    intro S h a ha
    rw [hcl]
    exact h ⟨mem_image_of_mem _ ha.1, refl_mem_H.2 ha.2⟩
  refine ⟨refl ⁻¹' L, refl ⁻¹' R,
    ⟨hS.openL.preimage InteractingSLE.Supp9B.continuous_refl,
      hS.openR.preimage InteractingSLE.Supp9B.continuous_refl, hS.disj.preimage _, ?_,
      hadh _ hS.adhL, hadh _ hS.adhR⟩,
    Set.disjoint_left.2 fun v hv hvL => hd.notMem_of_mem_left (mem_image_of_mem _ hv) hvL⟩
  rw [← preimage_union, hS.union, refl_image_eq_preimage]
  ext v
  show refl v ∈ uhp ∧ refl (refl v) ∉ A ↔ v ∈ uhp ∧ v ∉ A
  rw [refl_mem_H, InteractingSLE.Supp9B.refl_refl]

/-! ## Each line misses a side of the other -/

/-- Two ordered lines, the left one `M` with the larger angle. -/
theorem misses_both_of_lt {M N : ℝ≥0 → ℂ} {ζM ζN : ℝ≥0∞} {xM xN θM θN κ : ℝ} {b : ℝ → ℝ}
    {J : Finset ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) (hb : IsPiecewiseConstantBoundaryData b J)
    (hM : LineData M ζM xM θM κ b J) (hN : LineData N ζN xN θN κ b J) (hζM : 0 < ζM)
    (hζN : 0 < ζN) (hx : xM ≤ xN) (hθ : θN < θM)
    (hord : ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζN → (c : ℝ≥0∞) < ζM → HasOrderedProperCompletions N a M c) :
    Misses (trace M ζM) (trace N ζN) ∧ Misses (trace N ζN) (trace M ζM) := by
  have gM := goodLine hM hζM
  have gN := goodLine hN hζN
  constructor
  · refine misses_of_ordered gM gN hx hord fun t s ht hs he => ?_
    rcases of_pass_end hκ hκ4 hb hM hN hζM ht hs he with h | h
    · exact h.1
    · exact absurd h.2 hθ.not_gt
  · apply misses_of_reflect
    rw [← trace_reflect, ← trace_reflect]
    refine misses_of_ordered (goodLine_reflect gN) (goodLine_reflect gM) (neg_le_neg hx)
      (fun a c ha hc => ?_) fun t s ht hs he => ?_
    · exact InteractingSLE.Supp9B.hasOrderedProperCompletions_reflect (hord c a hc ha)
        (by rw [gN.zero, Complex.ofReal_im]) (by rw [gM.zero, Complex.ofReal_im])
        (by rw [gM.zero, gN.zero]; simpa using hx)
    · have he' : M t = N s := InteractingSLE.Supp9B.refl_injective he
      show (refl (N s)).re < -xN
      rw [InteractingSLE.Supp9B.refl_re, neg_lt_neg_iff]
      rcases of_pass_end hκ hκ4 hb hN hM hζN ht hs he' with h | h
      · exact absurd h.2 hθ.not_gt
      · exact h.1

theorem agreeAsCurvesAfter_symm {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {s t : ℝ≥0}
    (h : AgreeAsCurvesAfter η₁ ζ₁ s η₂ ζ₂ t) : AgreeAsCurvesAfter η₂ ζ₂ t η₁ ζ₁ s := by
  obtain ⟨a, c, h1, h2, h3, h4, h5, e, he⟩ := h
  refine ⟨c, a, h3, h4, h1, h2, h5.symm, e.symm, fun u => ?_⟩
  have := he (e.symm u)
  rw [e.apply_symm_apply] at this
  exact this.symm

/-- Two lines of the same angle which merge when they meet. -/
theorem misses_of_equal {M N : ℝ≥0 → ℂ} {ζM ζN : ℝ≥0∞} {xM xN θ κ : ℝ} {b : ℝ → ℝ}
    {J : Finset ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) (hb : IsPiecewiseConstantBoundaryData b J)
    (hM : LineData M ζM xM θ κ b J) (hN : LineData N ζN xN θ κ b J) (hζM : 0 < ζM)
    (hζN : 0 < ζN)
    (hmerge : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζN → (t : ℝ≥0∞) ≤ ζM → N s = M t →
      AgreeAsCurvesAfter N ζN s M ζM t) : Misses (trace M ζM) (trace N ζN) := by
  refine misses_of_merge (goodLine hM hζM) (goodLine hN hζN) hmerge fun t s ht hs he => ?_
  rcases of_pass_end hκ hκ4 hb hM hN hζM ht hs he with h | h
  · exact lt_irrefl _ h.2
  · exact lt_irrefl _ h.2

end P8a

open P8a

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Finitely many exceptional prime ends of a component between two flow lines.** `A` and `B` are the
whole traces of the two lines. The hypothesis `hord` orders the lines so that they do not cross: the line
starting further to the left has the larger or equal angle (from a common start point the angles are
arbitrary). `z₀` lies in a component of `ℍ ∖ (A ∪ B)` which is neither a component of `ℍ ∖ A` nor of
`ℍ ∖ B`. -/
theorem two_lines_finite_exceptional_ends (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : 0 < k) (hk4 : k < 4) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (η' : Ω → ℝ≥0 → ℂ) (ζ' : Ω → ℝ≥0∞)
    (hη' : InteractingSLE.IsFlowLine k b.value b.changes y φ P h η' ζ')
    (hord : (x < y → φ ≤ θ) ∧ (y < x → θ ≤ φ)) :
    ∀ᵐ ω ∂P,
      let A : Set ℂ := η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω}
      let B : Set ℂ := η' ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ' ω}
      ∀ z₀ ∈ H \ (A ∪ B),
        connectedComponentIn (H \ (A ∪ B)) z₀ ≠ connectedComponentIn (H \ A) z₀ →
        connectedComponentIn (H \ (A ∪ B)) z₀ ≠ connectedComponentIn (H \ B) z₀ →
        ∀ f : ℂ → ℂ,
          IsConformalBijection f (ball 0 1) (connectedComponentIn (H \ (A ∪ B)) z₀) →
          ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
            ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
              ((p ∈ B ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, A ∩ ball p r ⊆ B) ∨
                (p ∈ A ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, B ∩ ball p r ⊆ A)) := by
  have hb' : IsPiecewiseConstantBoundaryData b.value b.changes := hb
  -- the almost sure facts about the pair of lines
  have hlt : θ ≠ φ →
      ∀ᵐ ω ∂P, (φ < θ → ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζ' ω → (c : ℝ≥0∞) < ζ ω →
          HasOrderedProperCompletions (η' ω) a (η ω) c) ∧
        (θ < φ → ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζ ω → (c : ℝ≥0∞) < ζ' ω →
          HasOrderedProperCompletions (η ω) a (η' ω) c) := by
    intro hne
    rcases hne.lt_or_gt with hθ | hθ
    · have hxy : y ≤ x := not_lt.1 fun h => (hord.1 h).not_gt hθ
      filter_upwards [(InteractingSLE.Seal.Final.IsFlowLine_stays_right_of_lt hk hk4 hb' hxy hθ hh
        hη hη').1] with ω hω
      exact ⟨fun h => absurd h hθ.not_gt, fun _ => hω⟩
    · have hxy : x ≤ y := not_lt.1 fun h => (hord.2 h).not_gt hθ
      filter_upwards [(InteractingSLE.Seal.Final.IsFlowLine_stays_right_of_lt hk hk4 hb' hxy hθ hh
        hη' hη).1] with ω hω
      exact ⟨fun _ => hω, fun h => absurd h hθ.not_gt⟩
  have heq : θ = φ →
      ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ ω → (t : ℝ≥0∞) ≤ ζ' ω → η ω s = η' ω t →
        AgreeAsCurvesAfter (η ω) (ζ ω) s (η' ω) (ζ' ω) t := by
    rintro rfl
    rcases le_total y x with hxy | hxy
    · exact InteractingSLE.AuditFix.mergesUponContact_holds hk hk4 b.value b.changes hb' hxy hh
        hη hη'
    · filter_upwards [InteractingSLE.AuditFix.mergesUponContact_holds hk hk4 b.value b.changes hb'
        hxy hh hη' hη] with ω hω s t hs ht he
      exact agreeAsCurvesAfter_symm (hω t s ht hs he.symm)
  have hlt' : ∀ᵐ ω ∂P, θ ≠ φ →
      (φ < θ → ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζ' ω → (c : ℝ≥0∞) < ζ ω →
          HasOrderedProperCompletions (η' ω) a (η ω) c) ∧
        (θ < φ → ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζ ω → (c : ℝ≥0∞) < ζ' ω →
          HasOrderedProperCompletions (η ω) a (η' ω) c) := by
    by_cases hne : θ ≠ φ
    · filter_upwards [hlt hne] with ω hω _ using hω
    · exact Eventually.of_forall fun _ h => absurd h hne
  have heq' : ∀ᵐ ω ∂P, θ = φ →
      ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ ω → (t : ℝ≥0∞) ≤ ζ' ω → η ω s = η' ω t →
        AgreeAsCurvesAfter (η ω) (ζ ω) s (η' ω) (ζ' ω) t := by
    by_cases he : θ = φ
    · filter_upwards [heq he] with ω hω _ using hω
    · exact Eventually.of_forall fun _ h => absurd h he
  filter_upwards [ae_line P k x θ hk hk4 b hb h hh η ζ hη,
    ae_line P k y φ hk hk4 b hb h hh η' ζ' hη', hlt', heq'] with ω hL hL' hO hE
  intro A B z₀ hz₀ hCA hCB f hf
  -- both lines have positive lifetime, since otherwise one of the two traces is a point of the line
  have hpoint : ∀ (β : ℝ≥0 → ℂ) (T : ℝ≥0∞) (u v : ℝ), LineData β T u v k b.value b.changes →
      ¬ 0 < T → ∀ X : Set ℂ, H \ (β '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T} ∪ X) = H \ X := by
    intro β T u v hβ hT X
    have hT0 : T = 0 := by simpa using hT
    have hsub : β '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T} ⊆ {(u : ℂ)} := by
      rintro _ ⟨t, ht, rfl⟩
      have : t = 0 := by
        have h' : (t : ℝ≥0∞) ≤ 0 := hT0 ▸ ht
        exact_mod_cast le_antisymm h' zero_le
      rw [this]
      exact InteractingSLE.Sec7.IsPathGood.zero hβ.path
    refine Subset.antisymm (sdiff_subset_sdiff_right subset_union_right) fun z hz => ?_
    refine ⟨hz.1, fun h' => h'.elim (fun h' => ?_) hz.2⟩
    have h1 : (0 : ℝ) < z.im := hz.1
    rw [hsub h'] at h1
    simp at h1
  have hζ : 0 < ζ ω := by
    by_contra h0
    exact hCB (congrArg (connectedComponentIn · z₀) (hpoint _ _ _ _ hL h0 B))
  have hζ' : 0 < ζ' ω := by
    by_contra h0
    refine hCA (congrArg (connectedComponentIn · z₀) ?_)
    show H \ (A ∪ B) = H \ A
    rw [union_comm]
    exact hpoint _ _ _ _ hL' h0 A
  have hmiss : Misses (trace (η ω) (ζ ω)) (trace (η' ω) (ζ' ω)) ∧
      Misses (trace (η' ω) (ζ' ω)) (trace (η ω) (ζ ω)) := by
    rcases lt_trichotomy θ φ with hθ | hθ | hθ
    · have hxy : y ≤ x := not_lt.1 fun h => (hord.1 h).not_gt hθ
      exact (misses_both_of_lt hk hk4 hb' hL' hL hζ' hζ hxy hθ ((hO hθ.ne).2 hθ)).symm
    · have hm := hE hθ
      subst hθ
      refine ⟨misses_of_equal hk hk4 hb' hL hL' hζ hζ' fun s t hs ht he => ?_,
        misses_of_equal hk hk4 hb' hL' hL hζ' hζ fun s t hs ht he => hm s t hs ht he⟩
      exact agreeAsCurvesAfter_symm (hm t s ht hs he.symm)
    · have hxy : x ≤ y := not_lt.1 fun h => (hord.2 h).not_gt hθ
      exact misses_both_of_lt hk hk4 hb' hL hL' hζ hζ' hxy hθ ((hO hθ.ne').1 hθ)
  exact finite_exceptional_ends (goodLine hL hζ) (goodLine hL' hζ') hmiss.1 hmiss.2 hz₀ hCA hCB hf

end IGBlueprint.PrintedIV
