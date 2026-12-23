import IGBlueprint.Lib.N4_1FieldGap
import IGBlueprint.Lib.N4_1FieldTests

/-! # Node 4.1, fact 7: the law on one side in the common coordinate

* `localField_apply`: the local field of a launch on the pushed tests.
* `SideAt.local_cf`: the characteristic function of the conditional law read by the launch: the variance is
  the one of the active domain plus the one of the sealed part, which is intrinsic (`closedIn_eq`).
* `Two.gap_tests`: the integrals of the gap against the cut tests converge. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open LQGMetric QuantumZipper
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Field

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Gap

variable {N : Nest} {A B : Launch}

theorem mid_diff (hN : N.valid) (hA : A.valid N) :
    DifferentiableOn ℂ (localCoord A.embed) (N.middle.inside : Set ℂ) :=
  hA.2.2.2.2.2.2.1.mono (middle_subset_outer hN)

theorem mid_inj (hN : N.valid) (hA : A.valid N) :
    InjOn (localCoord A.embed) (N.middle.inside : Set ℂ) :=
  (injOn_localCoord hA).mono (middle_subset_outer hN)

theorem mid_maps (hN : N.valid) (hA : A.valid N) :
    MapsTo (localCoord A.embed) (N.middle.inside : Set ℂ) QuantumZipper.H := fun _ hz =>
  (embed_pt hA (middle_subset_outer hN hz)).2

/-- The local field of a launch on the pushed tests. -/
theorem localField_apply (hN : N.valid) (hA : A.valid N) (q : ℝ) (h : HField)
    (φ : Test N.middle.inside) : A.localField N q h φ =
      h (pushH N.middle.inside (mid_diff hN hA) (mid_inj hN hA) φ) + ∫ z, -chi q * A.arg z * φ z := by
  have hsub := middle_subset_outer hN
  obtain ⟨-, -, -, -, -, -, hd, ⟨hac, harg⟩, -⟩ := id hA
  obtain ⟨P, -, hP, hPi, -⟩ := pullAdd_eq (V := N.middle.inside) (g := fun z => -chi q * A.arg z)
    (mid_diff hN hA) (mid_inj hN hA) (mid_maps hN hA) (fun z hz => (harg z (hsub hz)).1)
    (continuousOn_const.mul (hac.mono hsub))
  show pullAdd N.middle.inside (localCoord A.embed) (fun z => -chi q * A.arg z) h φ = _
  rw [hP, eq_push (mid_diff hN hA) (mid_inj hN hA) (mid_maps hN hA) φ fun u => hPi u φ]

/-- The points of the middle cap in the hull and off the trace. -/
def closedIn (N : Nest) (A : Launch) (a : Stage) (S : ℝ≥0) : Set ℂ :=
  {z | z ∈ points N.middle.inside ∧ localCoord A.embed z ∈ a.toDrive.hull S \ a.track S}

theorem SideAt.isOpen_closedIn {l r : ℝ} {a : Stage} {S : ℝ≥0} (H : SideAt N A l r a S) :
    IsOpen (closedIn N A a S) :=
  ((mid_diff H.hN H.hA).continuousOn).isOpen_inter_preimage N.middle.inside.isOpen
    (isOpen_sealed H.tr.frozen.1 H.tr.zero H.tr.generated H.life)

theorem SideAt.image_closedIn {l r : ℝ} {a : Stage} {S : ℝ≥0} (H : SideAt N A l r a S) :
    localCoord A.embed '' closedIn N A a S = a.toDrive.hull S \ a.track S := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  · obtain ⟨z, hz, rfl⟩ := H.hull_sub hw.1
    exact ⟨z, ⟨hz, hw⟩, rfl⟩

/-- **The characteristic function of the conditional law read by a launch.** -/
theorem SideAt.local_cf {l r : ℝ} {a : Stage} {S : ℝ≥0} (H : SideAt N A l r a S) (q : ℝ)
    {Γ : Measure HField} {M : HField} (hΓ : GaussAt Γ M a S) (φ : Test N.middle.inside) :
    ∫ T : Fld N.middle.inside, cis (T φ) ∂(Γ.map (A.localField N q)) =
      charGaussian (A.localField N q M φ)
        (greenCov (QuantumZipper.H \ a.toDrive.hull S)
          (pushH N.middle.inside (mid_diff H.hN H.hA) (mid_inj H.hN H.hA) φ)
          (pushH N.middle.inside (mid_diff H.hN H.hA) (mid_inj H.hN H.hA) φ) +
        greenCov (closedIn N A a S) φ φ) := by
  have := hΓ.1
  set F := pushH N.middle.inside (mid_diff H.hN H.hA) (mid_inj H.hN H.hA) φ with hF
  set c : ℝ := ∫ z, -chi q * A.arg z * φ z with hc
  have hm : Measurable fun T : Fld N.middle.inside => cis (T φ) := by
    unfold cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (measurable_distOn_apply φ)).mul_const _)
  have hcov : greenCov (IGBlueprint.H \ (IGBlueprint.H ∩ a.track S)) F F =
      greenCov (QuantumZipper.H \ a.toDrive.hull S) F F + greenCov (closedIn N A a S) φ φ := by
    rw [half_split H.tr.frozen.1 H.tr.zero H.tr.generated H.life]
    have h1 := cov_union (φ := F) H.isOpen_hullc
      (isOpen_sealed H.tr.frozen.1 H.tr.zero H.tr.generated H.life)
      (Set.disjoint_left.2 fun z h1 h2 => h1.2 h2.1)
      (union_subset sdiff_subset fun z hz => hz.1.1)
    refine h1.trans (congrArg _ ?_)
    have h2 := cov_push (R := ⟨closedIn N A a S, H.isOpen_closedIn⟩) (mid_diff H.hN H.hA) (mid_inj H.hN H.hA)
      (fun z hz => hz.1) φ
    rw [← coe_pushH (mid_diff H.hN H.hA) (mid_inj H.hN H.hA) (mid_maps H.hN H.hA)] at h2
    rw [← H.image_closedIn]
    exact h2
  rw [integral_map (measurable_localField H.hN H.hA q).aemeasurable hm.aestronglyMeasurable,
    localField_apply H.hN H.hA q M φ, ← hF, ← hc, ← hcov]
  have e : ∀ h : HField, cis (A.localField N q h φ) = cis c * cis (h F) := fun h => by
    rw [localField_apply H.hN H.hA q h φ, ← hF, ← hc, cis, cis, cis, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [e]
  rw [integral_const_mul, hΓ.2 F, cis, charGaussian, charGaussian, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The sealed part is the same for the two sides.** -/
theorem closedIn_eq {l r K : ℝ} (hN : N.valid) (hA : A.valid N) (hB : B.valid N) {a b : Stage}
    {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ} (h : ImageChart N A B l r K a b S s f) :
    closedIn N B b (s S) = closedIn N A a S := by
  have hinj : ∀ {L : Launch}, L.valid N → ∀ {z : ℂ}, z ∈ points N.middle.inside →
      ∀ {p : Sph}, p ∈ closure (onSphere N.inner.inside) → ∀ {w : ℂ}, localCoord L.embed z = w →
        pt w = L.embed p → pt z = p := by
    intro L hL z hz p hp w hw he
    have hzO := middle_subset_outer hN hz
    refine hL.2.2.2.1 (subset_closure ⟨z, hzO, rfl⟩) (closure_inner_subset hN hp) ?_
    rw [(embed_pt hL hzO).1, hw, he]
  ext z
  refine and_congr_right fun hz => and_congr (h.hull S le_rfl z (middle_subset_outer hN hz)).symm
    (not_congr ⟨?_, ?_⟩)
  · rintro ⟨u, hu, he⟩
    have hc : ContinuousOn s (Icc 0 S) := h.cont.mono fun t ht => ht.2
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc bot_le hc (show u ∈ Icc (s 0) (s S) from
      ⟨by rw [h.zero]; exact bot_le, hu.2⟩)
    obtain ⟨p, hp, h1, h2⟩ := h.trace t ht.2
    have hzp := hinj hB hz hp he.symm h2
    refine ⟨t, ht, pt_inj ?_⟩
    rw [h1, ← hzp, (embed_pt hA (middle_subset_outer hN hz)).1]
  · rintro ⟨t, ht, he⟩
    obtain ⟨p, hp, h1, h2⟩ := h.trace t ht.2
    have hzp := hinj hA hz hp he.symm h1
    refine ⟨s t, ⟨bot_le, h.mono.monotoneOn ht.2 (mem_Iic.2 le_rfl) ht.2⟩, pt_inj ?_⟩
    rw [h2, ← hzp, (embed_pt hB (middle_subset_outer hN hz)).1]

/-- **The integrals of the gap against cut tests.** -/
theorem Two.gap_tests {q l r : ℝ} {a b : Stage} {S u : ℝ≥0} {C : ℝ} (T : Two q N A B l r a b S u C)
    {E : Window} (hE : (E : Set ℂ) = points N.middle.inside ∩ act N A a S) {ρ : ℕ → ℂ → ℝ}
    (h1 : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n)) (h2 : ∀ n, tsupport (ρ n) ⊆ E)
    (h3 : ∀ n z, 0 ≤ ρ n z ∧ ρ n z ≤ 1) (h4 : ∀ z ∈ points E, ∀ᶠ n in atTop, ρ n z = 1)
    (χ : Test N.middle.inside) :
    (Integrable fun z => meanGap q A B a b S u z * χ z) ∧
      Tendsto (fun n => ∫ z, gapFn q A B a b S u z * cut (ρ n) (h1 n) (h2 n) χ z) atTop
        (𝓝 (∫ z, meanGap q A B a b S u z * χ z)) := by
  have hN := T.sa.hN
  obtain ⟨R, hR⟩ := local_bounded hN T.sa.hA
  have hR0 : 0 ≤ |R| := abs_nonneg _
  have hEm : ∀ z ∈ (E : Set ℂ), z ∈ points N.middle.inside ∧ z ∈ act N A a S := fun z hz => by
    rw [hE] at hz; exact hz
  have hgE : ContinuousOn (gapFn q A B a b S u) E := T.cont_gap.mono fun z hz => (hEm z hz).2
  have hgb : ∀ z ∈ (E : Set ℂ), |gapFn q A B a b S u z| ≤ |C| * |R| := by
    intro z hz
    obtain ⟨hzm, hza⟩ := hEm z hz
    have hzH : localCoord A.embed z ∈ QuantumZipper.H \ a.toDrive.hull S := ⟨mid_maps hN T.sa.hA hzm, hza.2⟩
    have h5 : (a.toDrive.centered S (localCoord A.embed z)).im ≤ (localCoord A.embed z).im :=
      QuantumZipper.RS.im_fwdMap_le_im T.sa.cont S.coe_nonneg hzH
    have h6 : 0 < (a.toDrive.centered S (localCoord A.embed z)).im :=
      N4_1Diff.im_centered_pos T.sa.tr.frozen.1 hzH.1 hzH.2
    have h7 : (localCoord A.embed z).im ≤ |R| :=
      (Complex.abs_im_le_norm _ |> (le_abs_self _).trans).trans ((hR z hzm).trans (le_abs_self _))
    calc _ ≤ C * (a.toDrive.centered S (localCoord A.embed z)).im := T.lin z hzm hza.2
      _ ≤ |C| * (a.toDrive.centered S (localCoord A.embed z)).im :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h6.le
      _ ≤ |C| * |R| := mul_le_mul_of_nonneg_left (h5.trans h7) (abs_nonneg _)
  have hχ : Integrable fun z => |C| * |R| * |χ z| :=
    ((χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).abs).const_mul _
  have hm : ∀ n, AEStronglyMeasurable
      (fun z => gapFn q A B a b S u z * cut (ρ n) (h1 n) (h2 n) χ z) volume := fun n =>
    (N4_1Diff.integrable_mul_test (cut (ρ n) (h1 n) (h2 n) χ)
      (hgE.mono (cut (ρ n) (h1 n) (h2 n) χ).tsupport_subset)).aestronglyMeasurable
  have hzero : ∀ n, ∀ z ∉ (E : Set ℂ), ρ n z = 0 := fun n z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (h2 n h)
  have hb : ∀ n z, ‖gapFn q A B a b S u z * cut (ρ n) (h1 n) (h2 n) χ z‖ ≤ |C| * |R| * |χ z| := by
    intro n z
    rw [cut_apply, Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hz : z ∈ (E : Set ℂ)
    · have h5 : |ρ n z| ≤ 1 := by rw [abs_of_nonneg (h3 n z).1]; exact (h3 n z).2
      calc _ ≤ |C| * |R| * (1 * |χ z|) := mul_le_mul (hgb z hz)
            (mul_le_mul_of_nonneg_right h5 (abs_nonneg _)) (by positivity) (by positivity)
        _ = _ := by rw [one_mul]
    · rw [hzero n z hz, abs_zero, zero_mul, mul_zero]
      positivity
  have hl : ∀ z, Tendsto (fun n => gapFn q A B a b S u z * cut (ρ n) (h1 n) (h2 n) χ z) atTop
      (𝓝 (meanGap q A B a b S u z * χ z)) := by
    intro z
    simp only [cut_apply]
    by_cases hz : z ∈ (E : Set ℂ)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h4 z hz] with n hn
      rw [hn, one_mul, meanGap, ite_eq_right (hEm z hz).2.2, gapFn]
    · have h5 : meanGap q A B a b S u z * χ z = 0 := by
        by_cases hzm : z ∈ points N.middle.inside
        · have h6 : localCoord A.embed z ∈ a.toDrive.hull S := by
            by_contra h7
            exact hz (by rw [hE]; exact ⟨hzm, middle_subset_outer hN hzm, h7⟩)
          rw [meanGap, ite_eq_left h6, zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hzm (χ.tsupport_subset h), mul_zero]
      rw [h5]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hzero n z hz, zero_mul, mul_zero]
  refine ⟨hχ.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm (Eventually.of_forall hl))
    (Eventually.of_forall fun z => le_of_tendsto (hl z).norm (Eventually.of_forall fun n => hb n z)), ?_⟩
  exact tendsto_integral_of_dominated_convergence _ hm hχ (fun n => Eventually.of_forall (hb n))
    (Eventually.of_forall hl)

end IGBlueprint.Lib.N4_1Field
