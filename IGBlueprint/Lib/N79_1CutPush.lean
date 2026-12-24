import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N22_1CutoffPatch

/-!
# A disk field pushed by a conformal map, with a cutoff

For a conformal map `G` of a window `B` of the disk into the disk, and a cutoff `χ` supported in `B`, every disk
field `φ` has a disk field `Q φ`, measurable in `φ`, whose pull back by `G` (with the correction `g`) is `φ` on
every window where `χ = 1`. Used to move the rays of the disk field with a chart which is not defined on the disk.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N79_1CutPush

open IGBlueprint SupercriticalConformalCovariance

theorem exists_cutPush {B : Window} {G : ℂ → ℂ} {g χ : ℂ → ℝ} (hd : DifferentiableOn ℂ G (points B))
    (hi : InjOn G (points B)) (hm : MapsTo G (points B) D) (hBD : points B ⊆ D) (hg : ContinuousOn g (points B))
    (hχ : smooth χ) (hχc : HasCompactSupport χ) (hχB : tsupport χ ⊆ points B) :
    ∃ Q : DiskField → DiskField, Measurable Q ∧ ∀ b : Window, points b ⊆ points B → (∀ z ∈ points b, χ z = 1) →
      ∀ φ : DiskField, restrictField b φ = pullAdd b G g (Q φ) := by
  have hDd : points dWin = D := N21_1Pair.points_diskWin
  set W : Window := ⟨G '' points B, SmallGammaGeodesics.CC.isOpen_image_conf B.isOpen hd hi⟩ with hW
  set F : ℂ → ℂ := Function.invFunOn G (points B) with hF
  have hinv : ∀ z ∈ points B, F (G z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hGF : ∀ w ∈ points W, G (F w) = w := fun w hw => Function.invFunOn_eq hw
  have hFm : ∀ w ∈ points W, F w ∈ points B := fun w hw => Function.invFunOn_mem hw
  have hne : ∀ z ∈ points B, deriv G z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn B.isOpen hd hi hz
  have hFd : DifferentiableOn ℂ F (points W) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (SmallGammaGeodesics.CC.hasDerivAt_leftInv B.isOpen hd hi hinv
      ⟨z, hz, rfl⟩).differentiableAt.differentiableWithinAt
  have hFbij : IsConformalBijection F W B := by
    refine ⟨hFd, fun w hw => hFm w hw, fun a ha b hb hab => ?_, fun z hz => ?_⟩
    · rw [← hGF a ha, ← hGF b hb, hab]
    · exact ⟨G z, ⟨z, hz, rfl⟩, hinv z hz⟩
  have hGinv : ∀ z ∈ points B, Function.invFunOn F (points W) z = G z := by
    intro z hz
    have h1 : z ∈ F '' points W := ⟨G z, ⟨z, hz, rfl⟩, hinv z hz⟩
    have h2 : Function.invFunOn F (points W) z ∈ points W := Function.invFunOn_mem h1
    calc Function.invFunOn F (points W) z = G (F (Function.invFunOn F (points W) z)) := (hGF _ h2).symm
      _ = G z := by rw [Function.invFunOn_eq h1]
  -- the cutoff on the image side
  set h : ℂ → ℝ := fun w => if w ∈ points W then χ (F w) else 0 with hh
  have hK : IsCompact (G '' tsupport χ) := hχc.isCompact.image_of_continuousOn (hd.continuousOn.mono hχB)
  have hKW : G '' tsupport χ ⊆ points W := image_mono hχB
  have hhK : ∀ w ∉ G '' tsupport χ, h w = 0 := by
    intro w hw
    by_cases hwW : w ∈ points W
    · simp only [hh, ite_eq_left hwW]
      exact image_eq_zero_of_notMem_tsupport fun hc => hw ⟨F w, hc, hGF w hwW⟩
    · simp only [hh, ite_eq_right hwW]
  have hhs : smooth h := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hwW : w ∈ points W
    · have hFs : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F w :=
        ((hFd.analyticOnNhd W.isOpen w hwW).contDiffAt (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).restrict_scalars ℝ
      refine (hχ.contDiffAt.comp w hFs).congr_of_eventuallyEq ?_
      filter_upwards [W.isOpen.mem_nhds hwW] with v hv
      simp only [hh, ite_eq_left (show v ∈ points W from hv), Function.comp_apply]
    · have h0 : w ∉ G '' tsupport χ := fun hc => hwW (hKW hc)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h0] with v hv
      exact hhK v hv
  have hts : tsupport h ⊆ G '' tsupport χ := by
    refine closure_minimal (fun w hw => ?_) hK.isClosed
    by_contra hc
    exact hw (hhK w hc)
  have hhW : points dWin ∩ tsupport h ⊆ points W := fun w hw => hKW (hts hw.2)
  -- the operator on tests
  set R : Test dWin →L[ℝ] Test W := N22_1.cutoff_test_to_window hhs hhW with hR
  have hBd : B ≤ dWin := fun z hz => by
    show z ∈ points dWin
    rw [hDd]; exact hBD hz
  set T : Test dWin →L[ℝ] Test dWin := (N2_3R.incl B dWin).comp ((confPushTest hFbij).comp R) with hT
  have hTv : ∀ (σ : Test dWin) (z : ℂ), T σ z =
      if z ∈ points B then χ z * σ (G z) * ‖deriv G z‖ ^ 2 else 0 := by
    intro σ z
    have h1 : T σ z = confPushTest hFbij (R σ) z := by
      simp [hT, N2_3R.incl, TestFunction.monoCLM_apply, hBd]
    have h2 : confPushTest hFbij (R σ) z = (points B).indicator
        (fun y => ‖deriv (Function.invFunOn F (points W)) y‖ ^ 2 * R σ (Function.invFunOn F (points W) y)) z := rfl
    rw [h1, h2]
    by_cases hz : z ∈ points B
    · have hd1 : deriv (Function.invFunOn F (points W)) z = deriv G z := by
        refine EventuallyEq.deriv_eq ?_
        filter_upwards [B.isOpen.mem_nhds hz] with v hv using hGinv v hv
      have h3 : R σ (G z) = σ (G z) * h (G z) := rfl
      have h4 : h (G z) = χ z := by
        simp only [hh, ite_eq_left (show G z ∈ points W from ⟨z, hz, rfl⟩), hinv z hz]
      rw [indicator_of_mem hz, ite_eq_left hz, hd1, hGinv z hz, h3, h4]
      ring
    · rw [indicator_of_notMem hz, ite_eq_right hz]
  -- the correction
  set gt : ℂ → ℝ := (tsupport χ).indicator g with hgt
  have hgi : LocallyIntegrableOn gt (points dWin) volume := by
    have : Integrable gt := ((hg.mono hχB).integrableOn_compact hχc.isCompact).integrable_indicator
      (isClosed_tsupport χ).measurableSet
    exact this.locallyIntegrable.locallyIntegrableOn _
  set c : DiskField := Distribution.ofFun dWin gt volume ⊤ with hc
  refine ⟨fun φ => (φ - c).comp T, ?_, fun b hbB hb1 φ => ?_⟩
  · refine measurable_comap_iff.2 (measurable_pi_iff.2 fun σ => ?_)
    show Measurable fun φ : DiskField => φ (T σ) - c (T σ)
    exact ((measurable_pi_apply (T σ)).comp (comap_measurable _)).sub_const _
  have hbD : b ≤ dWin := fun z hz => hBd (hbB hz)
  obtain ⟨P, hPs, -, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) (V := b) (f := G) (b := g)
    (hd.mono hbB) (hi.mono hbB) (fun z hz => by rw [hDd]; exact hm (hbB hz)) (hg.mono hbB)
  have hTP : ∀ τ : Test b, T (P τ) = asTest dWin τ := by
    intro τ
    ext z
    rw [hTv, N2_3R.asTest_eq hbD]
    have h1 : N2_3R.incl b dWin τ z = τ z := by
      simp [N2_3R.incl, TestFunction.monoCLM_apply, hbD]
    rw [h1]
    by_cases hz : z ∈ points B
    · rw [ite_eq_left hz]
      by_cases hzb : z ∈ points b
      · rw [hb1 z hzb, one_mul, hPj τ z hzb]
      · have h2 : P τ (G z) = 0 := by
          refine image_eq_zero_of_notMem_tsupport (f := (P τ : ℂ → ℝ)) fun hc => ?_
          obtain ⟨v, hv, hvz⟩ := hPs τ hc
          exact hzb (hi (hbB hv) hz hvz ▸ hv)
        rw [h2, image_eq_zero_of_notMem_tsupport (f := (τ : ℂ → ℝ)) fun hc => hzb (τ.tsupport_subset hc)]
        ring
    · rw [ite_eq_right hz, image_eq_zero_of_notMem_tsupport (f := (τ : ℂ → ℝ)) fun hc => hz (hbB (τ.tsupport_subset hc))]
  have hval : ∀ τ : Test b, (restrictField b φ) τ = ((φ - c).comp T) (P τ) + ∫ z, g z * τ z := by
    intro τ
    have h1 : ((φ - c).comp T) (P τ) = φ (asTest dWin τ) - c (asTest dWin τ) := by
      show φ (T (P τ)) - c (T (P τ)) = _
      rw [hTP]
    have h2 : c (asTest dWin τ) = ∫ z, g z * τ z := by
      rw [hc, Distribution.ofFun_apply hgi]
      congr 1
      funext z
      have h3 : asTest dWin τ z = τ z := by
        rw [N2_3R.asTest_eq hbD]
        simp [N2_3R.incl, TestFunction.monoCLM_apply, hbD]
      rw [smul_eq_mul, h3]
      by_cases hzb : z ∈ points b
      · have h4 : z ∈ tsupport χ := subset_tsupport _ (by rw [Function.mem_support, hb1 z hzb]; exact one_ne_zero)
        rw [hgt, indicator_of_mem h4, mul_comm]
      · rw [image_eq_zero_of_notMem_tsupport (f := (τ : ℂ → ℝ)) fun hc => hzb (τ.tsupport_subset hc)]
        ring
    rw [N2_3R.restrictField_apply hbD, h1, h2]
    ring
  have hex : PullAdd G g ((φ - c).comp T) (restrictField b φ) := fun τ => ⟨P τ, hPs τ, hPj τ, hval τ⟩
  have hspec : PullAdd G g ((φ - c).comp T) (pullAdd b G g ((φ - c).comp T)) :=
    Classical.epsilon_spec (p := PullAdd G g ((φ - c).comp T)) ⟨_, hex⟩
  show restrictField b φ = pullAdd b G g ((φ - c).comp T)
  refine ContinuousLinearMap.ext fun τ => ?_
  obtain ⟨ψ, hψs, hψ, hk⟩ := hspec τ
  have he : ψ = P τ := by
    ext y
    by_cases hy : y ∈ G '' points b
    · obtain ⟨z, hz, rfl⟩ := hy
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 (hne z (hbB hz))))
        ((hψ z hz).trans (hPj τ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hψs h)),
        image_eq_zero_of_notMem_tsupport (fun h => hy (hPs τ h))]
  rw [he] at hk
  exact (hval τ).trans hk.symm

end IGBlueprint.Lib.N79_1CutPush
