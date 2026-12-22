import IGBlueprint.Lib.N35_3DiskMean
import IGBlueprint.Lib.N7_3Pocket
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N9_5PullMeas
import IGBlueprint.Lib.N25_2TestIntegrable
import IGBlueprint.Lib.N27_4_ShiftLaw

/-!
# Node 35.3: the field seen from an interior target

* `hasLawOn_pullAdd`: conformal transport of a free field law between two windows.
* `diskField35`: the pulled field has the law of the circle word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open InteractingSLE LQGMetric
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal

/-! ### Conformal transport between windows -/

theorem hasLawOn_pullAdd {U V : Window} (hU : ZBAdmissible U) (hV : ZBAdmissible V)
    {f fInv : ℂ → ℂ} {m g : ℂ → ℝ} (hf : IsConformalBijection f (V : Set ℂ) (U : Set ℂ))
    (hcrit : ∀ z ∈ points V, deriv f z ≠ 0)
    (hInv_mem : ∀ z ∈ points U, fInv z ∈ points V)
    (hInv_left : ∀ z ∈ points V, fInv (f z) = z)
    (hInv_right : ∀ z ∈ points U, f (fInv z) = z)
    (hf_deriv : ∀ z ∈ points V, DifferentiableAt ℂ f z)
    (hInv_deriv : ∀ z ∈ points U, DifferentiableAt ℂ fInv z)
    (hm : ContinuousOn m (points U)) (hg : ContinuousOn g (points V)) :
    HasLawOn (gffLaw U m) (pullAdd V f g) (gffLaw V fun z => m (f z) + g z) := by
  have hmaps : MapsTo f (points V) (points U) := hf.2.1
  have himg : f '' points V = points U := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hmaps hz
    · intro hw; exact ⟨fInv w, hInv_mem w hw, hInv_right w hw⟩
  have hinvFun : ∀ w ∈ points U, Function.invFunOn f (points V) w = fInv w := fun w hw => by
    have hex : ∃ a ∈ points V, f a = w := ⟨fInv w, hInv_mem w hw, hInv_right w hw⟩
    have hmem : Function.invFunOn f (points V) w ∈ points V := Function.invFunOn_mem hex
    rw [← hInv_left _ hmem, Function.invFunOn_eq hex]
  have hpush : ∀ (φ : Test V) {x : ℂ}, x ∈ points V →
      confPushTest hf φ (f x) * ‖deriv f x‖ ^ 2 = φ x := by
    intro φ x hx
    have hfx : f x ∈ points U := hmaps hx
    have he : Function.invFunOn f (points V) =ᶠ[𝓝 (f x)] fInv :=
      Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hfx) fun y hy => hinvFun y hy
    change (points U).indicator (fun y => ‖deriv (Function.invFunOn f (points V)) y‖ ^ 2 *
      φ (Function.invFunOn f (points V) y)) (f x) * ‖deriv f x‖ ^ 2 = φ x
    rw [indicator_of_mem hfx, he.deriv_eq, hinvFun (f x) hfx, hInv_left x hx]
    have hcomp : HasDerivAt (fInv ∘ f) (deriv fInv (f x) * deriv f x) x :=
      (hInv_deriv (f x) hfx).hasDerivAt.comp x (hf_deriv x hx).hasDerivAt
    have hid : (fInv ∘ f) =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hx) fun y hy => hInv_left y hy
    have hmul : deriv fInv (f x) * deriv f x = 1 :=
      (hcomp.congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id x)
    calc ‖deriv fInv (f x)‖ ^ 2 * φ x * ‖deriv f x‖ ^ 2
        = ‖deriv fInv (f x) * deriv f x‖ ^ 2 * φ x := by rw [norm_mul]; ring
      _ = φ x := by rw [hmul, norm_one]; ring
  have hts : ∀ φ : Test V, tsupport (confPushTest hf φ) ⊆ f '' points V := fun φ => by
    rw [himg]
    exact (confPushTest hf φ).tsupport_subset
  have hspec : ∀ h : Fld U, PullAdd f g h (pullAdd V f g h) := fun h =>
    Classical.epsilon_spec (p := PullAdd f g h)
      ⟨distPullback hf h + Distribution.ofFun V g volume ⊤, fun φ =>
        ⟨confPushTest hf φ, hts φ, fun x hx => hpush φ hx, by
          change h _ + Distribution.ofFun V g volume ⊤ φ = _
          rw [Distribution.ofFun_apply (hg.locallyIntegrableOn V.isOpen.measurableSet)]
          congr 1; congr 1; funext x; rw [smul_eq_mul, mul_comm]⟩⟩
  have happly : ∀ (h : Fld U) (φ : Test V),
      pullAdd V f g h φ = h (confPushTest hf φ) + ∫ x, g x * φ x := fun h φ => by
    obtain ⟨ψ, hψs, hψ, he⟩ := hspec h φ
    rw [he, N9_5.push_unique hcrit φ hψs (hts φ) hψ fun x hx => hpush φ hx]
  have hmeas : Measurable (pullAdd V f g : Fld U → Fld V) :=
    N9_5.measurable_pullAdd hcrit fun h => ⟨_, hspec h⟩
  have hmf : ContinuousOn (fun z => m (f z)) (points V) :=
    hm.comp (fun z hz => (hf_deriv z hz).continuousAt.continuousWithinAt) hmaps
  have hloc : LocallyIntegrableOn (fun z => m (f z) + g z) (points V) :=
    (hmf.add hg).locallyIntegrableOn V.isOpen.measurableSet
  obtain ⟨hP, _, hZ⟩ := N25_2.gff_gffLaw hU (hm.locallyIntegrableOn U.isOpen.measurableSet)
  have hZ' := isZBGFFProcess_pullProcess hf hZ
  have hG : GFF (gffLaw U m) (pullAdd V f g) (fun z => m (f z) + g z) := by
    refine ⟨hP, hmeas, ?_⟩
    convert hZ' using 2 with φ
    funext T
    rw [happly]
    unfold pullProcess
    beta_reduce
    rw [integral_mul_confPushTest hf φ m]
    have e : ∫ z, (m (f z) + g z) * φ z = (∫ z, m (f z) * φ z) + ∫ z, g z * φ z := by
      rw [← integral_add (N25_2.integrable_mul_test hmf φ) (N25_2.integrable_mul_test hg φ)]
      congr 1; funext z; ring
    rw [e]; simp only [id_eq]; ring
  exact ⟨hmeas.aemeasurable, N27_4.link_gff_law hV hloc hG⟩

theorem diskField35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (u : ℂ) (hu : u ∈ H)
    (ha : let a := w.circular K u
          a.legal ∧ a.total = K-6 ∧ a.strength K = 0) :
    HasLawOn (w.field K) (diskTargetField K u)
      (gffLaw dWin ((w.circular K u).harmonic K (w.diskConstant K u))) := by
  have hK0 : 0 < K := by linarith
  have hD : points dWin = D := N21_1Pair.points_diskWin
  have hin : ∀ z ∈ points dWin, z ∈ D := fun z hz => hD ▸ hz
  have hout : ∀ z ∈ D, z ∈ points dWin := fun z hz => hD.symm ▸ hz
  have hord : w.ordered := hw.1.1
  have hdiff : ∀ z ∈ D, DifferentiableAt ℂ (localCoord (diskToHalf u)) z := fun z hz =>
    (hasDerivAt_disk hz).differentiableAt.congr_of_eventuallyEq (local_disk hz)
  have hmem : ∀ z ∈ D, localCoord (diskToHalf u) z ∈ H := fun z hz => by
    rw [localCoord_disk hz]
    exact diskChart_mem hu hz
  have hbo : ∀ z ∈ D, halfChart u (localCoord (diskToHalf u) z) = z := fun z hz => by
    rw [localCoord_disk hz, half_disk hu hz]
  have hob : ∀ z ∈ H, localCoord (diskToHalf u) (halfChart u z) = z := fun z hz => by
    rw [localCoord_disk (halfChart_mem hu hz), disk_half hu hz]
  have hcrit : ∀ z ∈ points dWin, deriv (localCoord (diskToHalf u)) z ≠ 0 := fun z hz => by
    have hz' : z ∈ D := hin z hz
    rw [(local_disk hz').deriv_eq, (hasDerivAt_disk hz').deriv]
    exact div_ne_zero (sub_conj_ne hu) (pow_ne_zero 2 (one_sub_ne hz'))
  have harg : ContinuousOn (fun z : ℂ => (1-z).arg) (points dWin) := fun z hz => by
    have h := (N21_3.harmonicAt_arg_one_sub (norm_one (α := ℂ)) (z := z) (hin z hz)).1.continuousAt
    simp only [mul_one] at h
    exact h.continuousWithinAt
  have hg : ContinuousOn (fun z : ℂ => -chi K*(π/2 - 2*(1-z).arg)) (points dWin) :=
    continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul harg))
  have hlaw := hasLawOn_pullAdd (U := hWin) (V := dWin)
    (zbAdmissible_of_subset_H subset_rfl) N21_1Pair.diskWin_admissible
    (f := localCoord (diskToHalf u)) (fInv := halfChart u)
    (m := w.mean K) (g := fun z => -chi K*(π/2 - 2*(1-z).arg))
    ⟨fun z hz => (hdiff z (hin z hz)).differentiableWithinAt, fun z hz => hmem z (hin z hz),
      fun a ha b hb h => by rw [← hbo a (hin a ha), ← hbo b (hin b hb), h],
      fun z hz => ⟨halfChart u z, hout _ (halfChart_mem hu hz), hob z hz⟩⟩
    hcrit (fun z hz => hout _ (halfChart_mem hu hz)) (fun z hz => hbo z (hin z hz)) hob
    (fun z hz => hdiff z (hin z hz))
    (fun z hz => differentiableAt_half hu hz)
    (N7_3Base.continuousOn_word_mean hK0 w) hg
  have hmean : ∀ z ∈ points dWin, w.mean K (localCoord (diskToHalf u) z) +
      -chi K*(π/2 - 2*(1-z).arg) =
        (w.circular K u).harmonic K (w.diskConstant K u) z := fun z hz => by
    rw [localCoord_disk (hin z hz)]
    exact mean_disk hord hK0 hu (hin z hz)
  rw [N7_3Pocket.gffLaw_congr hmean] at hlaw
  exact hlaw

end IGBlueprint.Lib.N35_3
