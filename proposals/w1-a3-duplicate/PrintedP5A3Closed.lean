import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.N30_4FinEne
import IGBlueprint.Lib.PrintedP5A3ClosedRep

/-!
# IG IV, Theorem 1.7, last part: the outer boundary values off a relatively closed set (piece A3, second form)

The same statement as `offOuter_of_splitMean`, without compactness: `K x` is any subset of the proper domain `U` whose
complement in `U` is open. So `K x` is closed in `U`; its closure in the plane may meet the boundary of `U`, and `K x`
may be unbounded. This is the case of a whole line, whose closure in `U` is not compact.

**Near the points where the closure of `K x` meets the boundary of `U`.** The mean has to satisfy nothing there. In
`offOuter` the function `g` is one on an open set which contains the closure of `K x` **in the plane**, not only
`K x`. So `(1 - g) (M x - m)` is zero in a neighbourhood of every such point, and no boundary value is claimed at it.
The claim is on the rest: `(1 - g) (M x - m)` is in the zero-boundary Dirichlet space of `U \ K x`, so `M x` has the
values `m` at the boundary of `U` away from the closure of `K x`. How large the energy is may depend on `g`; nothing is
said about it as the support of `1 - g` comes near the closure of `K x`.

**At infinity.** `g` or `1 - g` has compact support. If `K x` is unbounded, `g` cannot have compact support, so `1 - g`
has, and nothing is claimed near infinity either.

**Extreme cases.** `K x = points U` is allowed: then `U \ K x` is empty and the claim is trivial. `K x` empty is allowed:
then `g = 0` is allowed, and the claim is that `M x - m` itself is in the zero-boundary Dirichlet space of `U`.

The hypothesis on `K x` is weaker than in `offOuter_of_splitMean` and the conclusion is the same, so the first form
follows from this one.

What a proof must do more than for the first form: `N30_4Fin.member_of_limits` takes a cutoff with compact support inside
`U`, so `K x` is compact there. Here the closure of `K x` and the support of `1 - g` are disjoint closed sets and one of
them is compact, but both may reach the boundary of `U`. The bound on the energy must use only the distance between them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

open IGBlueprint.Lib IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N30_2MultiplierRiesz
open IGBlueprint.Lib.N30_2CompletedMultiplier IGBlueprint.Lib.N30_2CountableCutoffs IGBlueprint.Lib.N30_4FinEne
open IGBlueprint.Lib.N30_2LocalEnergySpace IGBlueprint.Lib.N30_2BoundaryGaussian
open IGBlueprint.Lib.N30_2CompletedTruncation PrintedP5.Ene
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm Metric TopologicalSpace
open scoped RealInnerProductSpace

/-- The countably many cutoffs: inside (`true`) or outside (`false`) of a compact set. -/
def cutOf (p : CutoffIdx × Bool) (z : ℂ) : ℝ :=
  bif p.2 then (fixedCutoff p.1).ψ z else 1 - (fixedCutoff p.1).ψ z

theorem cutOf_sm (p : CutoffIdx × Bool) : Sm (cutOf p) := by
  obtain ⟨i, b⟩ := p
  cases b
  · exact contDiff_const.sub (fixedCutoff i).smooth
  · exact (fixedCutoff i).smooth

theorem cutOf_abs (p : CutoffIdx × Bool) (z : ℂ) : |cutOf p z| ≤ 1 := by
  obtain ⟨i, b⟩ := p
  have h := (fixedCutoff i).bounds z
  cases b
  · show |1 - (fixedCutoff i).ψ z| ≤ 1
    exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
  · show |(fixedCutoff i).ψ z| ≤ 1
    exact abs_le.2 ⟨by linarith [h.1], h.2⟩

theorem cutOf_grad (p : CutoffIdx × Bool) : HasCompactSupport (fderiv ℝ (cutOf p)) := by
  obtain ⟨i, b⟩ := p
  cases b
  · refine HasCompactSupport.intro (fixedCutoff i).gradCompact.isCompact fun z hz => ?_
    have h0 : fderiv ℝ (fixedCutoff i).ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
    show fderiv ℝ (fun y => 1 - (fixedCutoff i).ψ y) z = 0
    rw [fderiv_const_sub, h0, neg_zero]
  · exact (fixedCutoff i).gradCompact

/-- A closed set away from where `1 - g` lives is kept away from by one of the cutoffs. -/
theorem exists_cutOf {F : Set ℂ} (hF : IsClosed F) {g : ℂ → ℝ}
    (hc : HasCompactSupport g ∨ HasCompactSupport (fun z => 1 - g z)) {V : Set ℂ} (hFV : F ⊆ V)
    (hgV : EqOn g (fun _ => 1) V) (hV : IsOpen V) :
    ∃ p : CutoffIdx × Bool, ∃ n : ℕ, Disjoint (thickening (1 / ((n : ℝ) + 1)) (tsupport (cutOf p))) F ∧
      EqOn (cutOf p) 1 (tsupport fun z => 1 - g z) ∧ Disjoint (tsupport fun z => 1 - g z) F := by
  set E := tsupport fun z => 1 - g z with hE
  have hEV : E ⊆ Vᶜ := closure_minimal (fun z hz hzV => hz (by rw [hgV hzV, sub_self])) hV.isClosed_compl
  have hEF : Disjoint E F := disjoint_left.2 fun z hz hzF => hEV hz (hFV hzF)
  have key : ∃ p : CutoffIdx × Bool, ∃ δ : ℝ, 0 < δ ∧ Disjoint (thickening δ (tsupport (cutOf p))) F ∧
      EqOn (cutOf p) 1 E := by
    rcases hc with h | h
    · have hFc : IsCompact F := by
        refine h.isCompact.of_isClosed_subset hF fun z hz => subset_tsupport g ?_
        show g z ≠ 0
        rw [hgV (hFV hz)]; exact one_ne_zero
      obtain ⟨i, hi, hiO⟩ := exists_cutoff_index hFc (isClosed_tsupport _).isOpen_compl
        (O := Eᶜ) (fun z hz hzE => disjoint_left.1 hEF hzE hz)
      have hd : Disjoint F (tsupport (cutOf (i, true))) := disjoint_left.2 fun z hz hzt =>
        (fixedCutoff i).supported hzt (interior_subset (hi hz))
      obtain ⟨δ, hδ, hδd⟩ := hd.exists_thickenings hFc (isClosed_tsupport _)
      exact ⟨(i, true), δ, hδ, (hδd.mono_left (self_subset_thickening hδ F)).symm,
        fun z hz => (fixedCutoff i).outside fun hzO => hiO hzO hz⟩
    · have hEc : IsCompact E := h.isCompact
      obtain ⟨W, hW, hEW, hWF, hWc⟩ := exists_open_between_and_isCompact_closure hEc hF.isOpen_compl
        (fun z hz hzF => disjoint_left.1 hEF hz hzF)
      obtain ⟨i, hi, hiW⟩ := exists_cutoff_index hEc hW hEW
      have hts : tsupport (cutOf (i, false)) ⊆ closure W := by
        refine closure_minimal (fun z hz => ?_) isClosed_closure
        by_contra hzW
        refine hz ?_
        show 1 - (fixedCutoff i).ψ z = 0
        rw [(fixedCutoff i).outside fun hzO => hzW (subset_closure (hiW hzO)), Pi.one_apply, sub_self]
      have hd : Disjoint (tsupport (cutOf (i, false))) F :=
        disjoint_left.2 fun z hz hzF => hWF (hts hz) hzF
      obtain ⟨δ, hδ, hδd⟩ := hd.exists_thickenings (hWc.of_isClosed_subset (isClosed_tsupport _) hts) hF
      refine ⟨(i, false), δ, hδ, hδd.mono_right (self_subset_thickening hδ F), fun z hz => ?_⟩
      have h0 : (fixedCutoff i).ψ z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hzt => (fixedCutoff i).supported hzt (interior_subset (hi hz))
      show 1 - (fixedCutoff i).ψ z = 1
      rw [h0, sub_zero]
  obtain ⟨p, δ, hδ, hd, h1⟩ := key
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  exact ⟨p, n, hd.mono_left (thickening_mono hn.le _), h1, hEF⟩

/-- **A3, second form.** The mean off a relatively closed set has the values of the field at the part of the outer
boundary which is away from the closure of the set. -/
theorem offOuter_of_splitMean_closed {U : Window} {m : ℂ → ℝ} (hU : Greenian U) (hUt : U ≠ ⊤)
    (hm : Harmonic (points U) m) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h M : Ω → Fld U} (hh : HasLawOn P h (gffLaw U m)) {X : Type} [MeasurableSpace X] {S : Ω → X}
    {A : Ω → Window} (hM : SplitMean (Background.proper U m) P (readSigma P S) h A M) {K : Ω → Set ℂ}
    (hK : ∀ᵐ x ∂P, K x ⊆ points U ∧ points (A x) = points U \ K x) :
    ∀ᵐ x ∂P, offOuter U m (K x) (M x) := by
  classical
  obtain ⟨hne, hU⟩ := hU
  have hmi : LocallyIntegrableOn m (points U) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  have hG0 : readSigma P S ≤ ‹MeasurableSpace Ω› := N42_1Fin.readSigma_le _
  obtain ⟨-, -, -, hG⟩ := N27_3K1.green_of_split hG0 hh.1 hM
  set C : Ω → Window := fun x => A x ⊓ U with hC
  have hCU : ∀ x, C x ≤ U := fun x => inf_le_right
  have hGC : GreenGiven (P.restrict univ) (readSigma P S) h M fun x => points (C x) := by
    rw [Measure.restrict_univ]
    refine ⟨hG.1, hG.2.1, fun φ => (hG.2.2 φ).trans ?_⟩
    filter_upwards [hK] with x hx
    have e : points (C x) = points (A x) :=
      inter_eq_self_of_subset_left (show points (A x) ⊆ points U by rw [hx.2]; exact sdiff_subset)
    simp only [Function.comp_apply, e]
  -- the families
  choose f hf using fun j => exists_approx (U := U) hne hU (distGen U j)
  obtain ⟨enum, henum⟩ := exists_surjective_nat ((ℕ × ℕ) × ℕ)
  set e : ℕ → gradClosure U (zeroSpace U) :=
    gramSchmidtNormed ℝ (fun k => gradLin U (f (enum k).1 (enum k).2)) with he
  have he1 : ∀ k, e k ≠ 0 → ‖e k‖ = 1 := fun k hk => gramSchmidtNormed_unit_length' hk
  have heo : Pairwise fun i j => ⟪e i, e j⟫ = 0 := fun i j hij => by
    simp only [he, gramSchmidtNormed, real_inner_smul_left, real_inner_smul_right,
      gramSchmidt_orthogonal ℝ _ hij, mul_zero]
  have hrange : ∀ k, e k ∈ LinearMap.range (gradLin U) := by
    intro k
    have h1 : e k ∈ Submodule.span ℝ (range e) := Submodule.subset_span ⟨k, rfl⟩
    rw [he, span_gramSchmidtNormed_range, span_gramSchmidt] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_range_self _ _
  choose g hg using fun k => LinearMap.mem_range.1 (hrange k)
  -- the cut tests
  set t : CutoffIdx × Bool → ℕ → Test U := fun p k =>
    cutoffTest (cutOf p) (cutOf_sm p) (cmTestOn (g k)) - cmTestOn (testMul U (cutOf p) (cutOf_sm p) (g k)) with ht
  set O : CutoffIdx × Bool → ℕ → Opens ℂ := fun p n =>
    ⟨thickening (1 / ((n : ℝ) + 1)) (tsupport (cutOf p)), isOpen_thickening⟩ with hO
  have hθO : ∀ p n, tsupport (cutOf p) ⊆ O p n := fun p n => self_subset_thickening (by positivity) _
  have happ : ∀ p n k, ∃ h' : zsSub (U : Set ℂ), tsupport h'.1 ⊆ O p n ∧
      ‖(supportedEnergy U (O p n)).starProjection (testVector (t p k)) - gradLin U h'‖ ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
    intro p n k
    obtain ⟨a, ha, hat⟩ := exists_supported_approximation
      (⟨_, Submodule.starProjection_apply_mem (supportedEnergy U (O p n)) (testVector (t p k))⟩ :
        supportedEnergy U (O p n))
    have h1 := ((hat.const_sub ((supportedEnergy U (O p n)).starProjection (testVector (t p k)))).norm).pow 2
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at h1
    obtain ⟨j, hj⟩ := (h1.eventually (eventually_le_nhds (show (0 : ℝ) < (1 / 2) ^ k by positivity))).exists
    exact ⟨a j, ha j, hj⟩
  choose h' hh' happ' using happ
  -- square summability
  have hsum : ∀ᵐ x ∂P, ∀ p n, Summable fun k =>
      ((M x - regular U m) (t p k - cmTestOn (h' p n k))) ^ 2 := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun n => ?_
    set S' := supportedEnergy U (O p n) with hS'
    obtain ⟨c, hc0, hcb⟩ := hs_bound hne hU (O := O p n) (cutOf_sm p) (cutOf_grad p) (cutOf_abs p) (hθO p n)
      (R := 1 / (2 * ((n : ℝ) + 1))) (by positivity) (fun z hz y hy => by
        refine mem_thickening_iff.2 ⟨z, tsupport_fderiv_subset ℝ hz, (mem_closedBall.1 hy).trans_lt ?_⟩
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    set Q : ℕ → ℝ := fun k => ‖S'ᗮ.starProjection ((mulGrad U (cutOf p) (cutOf_sm p)).adjoint (e k))‖ ^ 2 with hQ
    have hQs : Summable Q := summable_of_sum_le (fun _ => sq_nonneg _) (hcb e he1 heo)
    have htv : ∀ k, ‖testVector (t p k - cmTestOn (h' p n k))‖ ^ 2 ≤ 2 * (Q k + (1 / 2 : ℝ) ^ k) := by
      intro k
      set y := testVector (t p k) with hy
      have h1 : y = (mulGrad U (cutOf p) (cutOf_sm p)).adjoint (e k) - mulGrad U (cutOf p) (cutOf_sm p) (e k) := by
        rw [hy, ht]
        simp only [tv_sub hne hU]
        rw [← adjoint_mulGrad_test hne hU (cutOf_sm p) (cutOf_grad p) zero_le_one (cutOf_abs p), tv_lap hU,
          tv_lap hU, ← actual_mulGrad_test hne hU (cutOf_sm p) (cutOf_grad p) zero_le_one (cutOf_abs p), hg k]
      have hMS : mulGrad U (cutOf p) (cutOf_sm p) (e k) ∈ S' :=
        cutoff_range_supported (B := O p n) hne hU (cutOf_sm p) (hθO p n) (cutOf_grad p) zero_le_one
          (cutOf_abs p) (e k)
      have h2 : S'ᗮ.starProjection y
          = S'ᗮ.starProjection ((mulGrad U (cutOf p) (cutOf_sm p)).adjoint (e k)) := by
        rw [h1, map_sub, sub_eq_self, Submodule.starProjection_apply_eq_zero_iff]
        exact Submodule.le_orthogonal_orthogonal S' hMS
      have h3 : testVector (t p k - cmTestOn (h' p n k))
          = S'ᗮ.starProjection y + (S'.starProjection y - gradLin U (h' p n k)) := by
        rw [tv_sub hne hU, tv_lap hU, ← hy]
        conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal S' y]
        abel
      rw [h3]
      have h4 := happ' p n k
      rw [← hS', ← hy] at h4
      have h5 := norm_add_le (S'ᗮ.starProjection y) (S'.starProjection y - gradLin U (h' p n k))
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      have h7 : Q k = ‖S'ᗮ.starProjection y‖ ^ 2 := by rw [h2]
      nlinarith [sq_nonneg (‖S'ᗮ.starProjection y‖ - ‖S'.starProjection y - gradLin U (h' p n k)‖)]
    set B : ℕ → Ω → ℝ≥0∞ := fun k x =>
      ENNReal.ofReal (((M x - regular U m) (t p k - cmTestOn (h' p n k))) ^ 2) with hB
    have hBm : ∀ k, AEMeasurable (B k) P := fun k =>
      (((N26_3Fin.apply_aemeasurable hG.1 _).sub_const (regular U m _)).pow_const 2).ennreal_ofReal
    have hb : ∀ k, ∫⁻ x, B k x ∂P ≤ ENNReal.ofReal (8 * (Q k + (1 / 2 : ℝ) ^ k)) := by
      intro k
      have h1 := second_moment_mean hU hmi hh hG0 hCU hGC (t p k - cmTestOn (h' p n k))
      rw [Measure.restrict_univ, ← tv_sq hU] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal (by linarith [htv k]))
    have hs : Summable fun k => 8 * (Q k + (1 / 2 : ℝ) ^ k) :=
      (hQs.add (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left _
    have hfin : ∫⁻ x, ∑' k, B k x ∂P ≠ ∞ := by
      rw [lintegral_tsum hBm]
      refine ((ENNReal.tsum_le_tsum hb).trans_lt ?_).ne
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by norm_num)
        (add_nonneg (sq_nonneg _) (by positivity))) hs]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hBm) hfin] with x hx
    exact (ENNReal.summable_toReal hx.ne).congr fun k => ENNReal.toReal_ofReal (sq_nonneg _)
  -- convergence along small tests
  have hlim : ∀ᵐ x ∂P, ∀ p j, Tendsto (fun n => (M x - regular U m)
      (cutoffTest (cutOf p) (cutOf_sm p) (distGen U j - cmTestOn (f j n)))) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun j => ?_
    obtain ⟨D, hD0, hD⟩ := tv_cut (U := U) hne hU (cutOf_sm p) (cutOf_grad p) zero_le_one (cutOf_abs p)
    have h1 := ae_tendsto_mean hU hmi hh hG0 hCU hGC
      (φ := fun n => cutoffTest (cutOf p) (cutOf_sm p) (distGen U j - cmTestOn (f j n))) (D := D)
      fun n => (hD _).trans (mul_le_mul_of_nonneg_left (hf j n) hD0)
    rwa [Measure.restrict_univ] at h1
  filter_upwards [hsum, hlim, hM.2.2.2.1, hK] with x h1 h2 h3 h4
  have h3' : HarmonicDist (M x) (points (A x)) := h3
  have hAU : A x ≤ U := show points (A x) ⊆ points U by rw [h4.2]; exact sdiff_subset
  refine ⟨h4.2 ▸ h3', fun _ γ hγ hc hV => ?_⟩
  obtain ⟨V, hVo, hKV, hγV⟩ := hV
  have hwin : win (points U \ K x) = A x := by
    rw [← h4.2]
    exact Opens.ext (A x).isOpen.interior_eq
  rw [hwin]
  set F := closure (K x) with hF
  have hFA : (U : Set ℂ) \ F ⊆ A x := fun z hz => by
    show z ∈ points (A x)
    rw [h4.2]
    exact ⟨hz.1, fun h => hz.2 (subset_closure h)⟩
  obtain ⟨p, n, hd, hθ1, hγF⟩ := exists_cutOf (F := F) isClosed_closure hc hKV hγV hVo
  have hOA : (O p n : Set ℂ) ∩ U ⊆ A x := fun z hz => hFA ⟨hz.2, disjoint_left.1 hd hz.1⟩
  have hθA : tsupport (cutOf p) ∩ U ⊆ A x := fun z hz => hOA ⟨hθO p n hz.1, hz.2⟩
  obtain ⟨k, hk, hkM⟩ := h3'
  set u : ℂ → ℝ := fun z => k z - m z with hu
  have huA : Harmonic (points (A x)) u := fun z hz => (hk z hz).sub (hm z (hAU hz))
  have hT : Represents (M x - regular U m) (points (A x)) u := fun φ hφ => by
    show M x φ - regular U m φ = _
    rw [hkM φ hφ, N25_2.regular_apply hmi]
    let φ' : Test (A x) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have i1 : Integrable fun z => k z * φ z := N30_2EnergyLocalRep.integrable_mul_test (U := A x)
      (fun z hz => (hk z hz).1.continuousAt.continuousWithinAt) φ'
    have i2 : Integrable fun z => m z * φ z := N30_2EnergyLocalRep.integrable_mul_test (U := U)
      (fun z hz => (hm z hz).1.continuousAt.continuousWithinAt) φ
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (ae_of_all _ fun z => (sub_mul _ _ _).symm)
  have hq : ContinuousOn (fun z => cutOf p z * u z) U := fun z hz => by
    by_cases h : z ∈ tsupport (cutOf p)
    · exact ((cutOf_sm p).continuous.continuousAt.mul
        (huA z (hθA ⟨h, hz⟩)).1.continuousAt).continuousWithinAt
    · refine ((continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with w hw
      rw [hw]; exact zero_mul _
  obtain ⟨v, hv⟩ := rep_of_data hne hU hAU huA hT (cutOf_sm p) hθA hq hf (h2 p) henum hg
    (h := h' p n) (fun k z hz => hOA ⟨hh' p n k hz, (h' p n k).2.2.2 hz⟩) (h1 p n)
  obtain ⟨c, hc0, hcb⟩ := member_of_rep_closed hne hU hAU isClosed_closure hFA hv hγ hc hγF hθ1
  refine ⟨c, hc0, fun φ => ?_⟩
  have e : ∫ z, (1 - γ z) * (hvalue (M x) z - m z) * φ z = ∫ z, (1 - γ z) * u z * φ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · have hzA : z ∈ points (A x) := φ.tsupport_subset hz
      simp only [N26_2.hvalue_eq (T := M x) (A x).isOpen hAU hk hkM hzA, hu]
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  rw [e]
  exact hcb φ

/-- The clause for the trace of `K` in the domain gives the clause for `K`: a function which is one near the closure
of `K` is one near the closure of the trace. -/
theorem offOuter_of_inter {U : Window} {m : ℂ → ℝ} {K : Set ℂ} {M : Fld U}
    (h : offOuter U m (K ∩ points U) M) : offOuter U m K M := by
  have e : points U \ (K ∩ points U) = points U \ K := by rw [inter_comm, sdiff_self_inter]
  unfold offOuter at h ⊢
  rw [e] at h
  refine ⟨h.1, fun hUt g hg hc ⟨V, hVo, hKV, hgV⟩ => h.2 hUt g hg hc ⟨V, hVo, ?_, hgV⟩⟩
  exact (closure_mono inter_subset_left).trans hKV

/-- The use for the whole set of the two lines, which need not lie in the domain. -/
theorem offOuter_of_splitMean_whole {U : Window} {m : ℂ → ℝ} (hU : Greenian U) (hUt : U ≠ ⊤)
    (hm : Harmonic (points U) m) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h M : Ω → Fld U} (hh : HasLawOn P h (gffLaw U m)) {X : Type} [MeasurableSpace X] {S : Ω → X}
    {A : Ω → Window} (hM : SplitMean (Background.proper U m) P (readSigma P S) h A M) {K : Ω → Set ℂ}
    (hK : ∀ᵐ x ∂P, points (A x) = points U \ K x) :
    ∀ᵐ x ∂P, offOuter U m (K x) (M x) := by
  have h1 := offOuter_of_splitMean_closed hU hUt hm hh hM (K := fun x => K x ∩ points U)
    (hK.mono fun x hx => ⟨inter_subset_right, by rw [hx, inter_comm, sdiff_self_inter]⟩)
  exact h1.mono fun x hx => offOuter_of_inter hx

/-- In the plane the clause is harmonicity of the mean. -/
theorem offOuter_plane {m : ℂ → ℝ} {K : Set ℂ} {M : Fld (⊤ : Window)}
    (h : HarmonicDist M (points (⊤ : Window) \ K)) : offOuter ⊤ m K M :=
  ⟨h, fun h0 => absurd rfl h0⟩

end IGBlueprint.PrintedP5
