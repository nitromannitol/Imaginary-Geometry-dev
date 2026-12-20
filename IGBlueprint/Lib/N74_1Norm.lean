import IGBlueprint.Lib.KoebeReciprocal
import IGBlueprint.Lib.N74_1InvValue
import QuantumZipper.Proofs.Complex.KoebeBasic
import Mathlib.Analysis.Complex.RemovableSingularity
import IGBlueprint.Lib.N76_11
import IGBlueprint.Lib.SphereRiemann

/-!
# Node 74.1: normalized exterior maps

From any `f` with `Extended f disc (unboundedComp K)` (for instance the map of
`SphereRiemann.exists_extended`) and `0 ∈ K`, a normalized exterior map: precompose with the disc
automorphism sending `0` to the preimage of `pole`, and with a rotation making the derivative of
the reciprocal chart positive (`exists_reciprocalDisk`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric ComplexConjugate

namespace IGBlueprint.Lib.N74_1Norm

open IGBlueprint IGBlueprint.Lib.N74_1Ray

section General

variable {K : Set ℂ} {f : SphereMap} (hf : Extended f disc (unboundedComp K)) (hK : (0 : ℂ) ∈ K)
include hf hK

omit hf hK in
theorem pole_mem : pole ∈ unboundedComp K :=
  mem_connectedComponentIn fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz

omit hK in
theorem exists_pole : ∃ z₀ ∈ D, f (pt z₀) = pole := by
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, h⟩ := hf.1.2.2.1.surjOn pole_mem
  exact ⟨z₀, hz₀, h⟩

omit hK in
theorem mem_V {z : ℂ} (hz : z ∈ D) : f (pt z) ∈ unboundedComp K :=
  hf.1.2.2.1.mapsTo (mem_image_of_mem pt hz)

theorem injOn_recip' : InjOn (recip f) D := by
  intro z hz w hw h
  rw [recip_apply, recip_apply, inv_inj] at h
  have h0 : ∀ {y}, y ∈ unboundedComp K → y ∈ ({pt 0}ᶜ : Set Sph) := fun hy hy0 =>
    pt_zero_notMem_unboundedComp hK (mem_singleton_iff.1 hy0 ▸ hy)
  have := value_injOn (h0 (mem_V hf hz)) (h0 (mem_V hf hw)) h
  exact OnePoint.coe_injective (hf.1.2.2.1.injOn (mem_image_of_mem pt hz)
    (mem_image_of_mem pt hw) this)

theorem differentiableOn_recip' : DifferentiableOn ℂ (recip f) D := by
  obtain ⟨z₀, hz₀, hp₀⟩ := exists_pole hf
  have hD : IsOpen D := isOpen_ball
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hD.mem_nhds hz₀)]
  constructor
  · intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hzD : z ∈ D := hz.1
    have hp : f (pt z) ≠ pole := fun h => hz.2 (OnePoint.coe_injective
      (hf.1.2.2.1.injOn (mem_image_of_mem pt hzD) (mem_image_of_mem pt hz₀) (h.trans hp₀.symm)))
    have hd : DifferentiableAt ℂ (localCoord f) z := hf.1.2.2.2.2 z (mem_image_of_mem pt hzD) hp
    have hne : localCoord f z ≠ 0 := by
      intro h0
      apply pt_zero_notMem_unboundedComp hK
      have hmem := mem_V hf hzD
      induction hy : f (pt z) using OnePoint.rec with
      | infty => exact absurd hy hp
      | coe w =>
        have : w = 0 := by
          have : localCoord f z = w := by
            show value (f (pt z)) = w
            rw [hy]
            rfl
          rw [← this, h0]
        rw [hy, this] at hmem
        exact hmem
    have heq : recip f = fun w => (localCoord f w)⁻¹ := funext fun w => recip_apply f w
    rw [heq]
    exact hd.inv hne
  · have hc : ContinuousAt (f ∘ pt) z₀ := by
      have h1 : ContinuousAt f (pt z₀) :=
        hf.1.2.2.2.1.continuousAt (hf.1.1.1.mem_nhds (mem_image_of_mem pt hz₀))
      exact h1.comp OnePoint.continuous_coe.continuousAt
    have hy0 : f (pt z₀) ≠ pt 0 := by rw [hp₀]; exact (OnePoint.coe_ne_infty 0).symm
    have := ContinuousAt.comp (g := fun y : Sph => (value y)⁻¹) (f := f ∘ pt)
      (N74_1Kernel.continuousAt_invValue hy0) hc
    exact this.congr (Eventually.of_forall fun z : ℂ => (recip_apply f z).symm)

end General

/-! ### The disc automorphism -/

/-- `w ↦ diskMobius (-a) (l * w)`. -/
def mob (a l : ℂ) (w : ℂ) : ℂ := QuantumZipper.CA.diskMobius (-a) (l * w)

section Mob

variable {a l : ℂ} (ha : ‖a‖ < 1) (hl : ‖l‖ = 1)
include ha hl

omit ha in
theorem norm_mul_l (w : ℂ) : ‖l * w‖ = ‖w‖ := by rw [norm_mul, hl, one_mul]

theorem mob_mem_ball {w : ℂ} (hw : w ∈ D) : mob a l w ∈ D := by
  refine QuantumZipper.CA.diskMobius_mem_ball (by rwa [norm_neg]) ?_
  rw [mem_ball_zero_iff, norm_mul_l hl]
  exact mem_ball_zero_iff.1 hw

theorem mob_mem_closedBall {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖mob a l w‖ ≤ 1 := by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hw' : ‖l * w‖ ≤ 1 := by rw [norm_mul_l hl]; exact hw
  have h := QuantumZipper.CA.one_sub_sq_norm_diskMobius ha' hw'
  have hpos : 0 ≤ (1 - ‖-a‖ ^ 2) * (1 - ‖l * w‖ ^ 2) /
      Complex.normSq (1 - conj (-a) * (l * w)) := by
    refine div_nonneg (mul_nonneg ?_ ?_) (Complex.normSq_nonneg _)
    · nlinarith [norm_nonneg (-a)]
    · nlinarith [norm_nonneg (l * w)]
  have : ‖mob a l w‖ ^ 2 ≤ 1 := by
    unfold mob
    linarith
  nlinarith [norm_nonneg (mob a l w)]

omit ha hl in
theorem mob_zero : mob a l 0 = a := by
  simp [mob, QuantumZipper.CA.diskMobius]

theorem injOn_mob : InjOn (mob a l) (closedBall 0 1) := by
  intro z hz w hw h
  have hn : ‖-a‖ < 1 := by rwa [norm_neg]
  have h1 := QuantumZipper.CA.diskMobius_neg_diskMobius hn
    (show ‖l * z‖ ≤ 1 by rw [norm_mul_l hl]; exact mem_closedBall_zero_iff.1 hz)
  have h2 := QuantumZipper.CA.diskMobius_neg_diskMobius hn
    (show ‖l * w‖ ≤ 1 by rw [norm_mul_l hl]; exact mem_closedBall_zero_iff.1 hw)
  unfold mob at h
  rw [h] at h1
  have hl0 : l ≠ 0 := fun h0 => by rw [h0, norm_zero] at hl; exact zero_ne_one hl
  exact mul_left_cancel₀ hl0 (h1.symm.trans h2)

theorem surjOn_mob : SurjOn (mob a l) D D := by
  intro w hw
  have hl0 : l ≠ 0 := fun h0 => by rw [h0, norm_zero] at hl; exact zero_ne_one hl
  refine ⟨l⁻¹ * QuantumZipper.CA.diskMobius a w, ?_, ?_⟩
  · show _ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hl, inv_one, one_mul]
    exact mem_ball_zero_iff.1 (QuantumZipper.CA.diskMobius_mem_ball ha hw)
  · unfold mob
    rw [← mul_assoc, mul_inv_cancel₀ hl0, one_mul]
    exact QuantumZipper.CA.diskMobius_neg_diskMobius ha (mem_ball_zero_iff.1 hw).le

theorem differentiableAt_mob {w : ℂ} (hw : ‖w‖ ≤ 1) : DifferentiableAt ℂ (mob a l) w := by
  have hd : 1 - conj (-a) * (l * w) ≠ 0 := QuantumZipper.CA.diskMobius_denom_ne_zero
    (by rwa [norm_neg]) (by rw [norm_mul_l hl]; exact hw)
  unfold mob QuantumZipper.CA.diskMobius
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd

theorem continuousOn_mob : ContinuousOn (mob a l) (closedBall 0 1) := fun _ hw =>
  (differentiableAt_mob ha hl (mem_closedBall_zero_iff.1 hw)).continuousAt.continuousWithinAt

omit ha hl in
theorem deriv_mob : deriv (mob a l) 0 = l * (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) := by
  have h1 : HasDerivAt (fun w : ℂ => l * w - -a) l 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul l).sub_const (-a)
  have h2 : HasDerivAt (fun w : ℂ => 1 - conj (-a) * (l * w)) (-(conj (-a) * l)) 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).const_mul l).const_mul (conj (-a))).const_sub 1
    simpa using this
  have h3 := h1.div h2 (by simp)
  have e : ((fun w : ℂ => l * w - -a) / fun w : ℂ => 1 - conj (-a) * (l * w)) = mob a l := by
    funext w; rfl
  rw [e] at h3
  rw [h3.deriv]
  have hca : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  simp only [mul_zero, sub_zero, map_neg, neg_mul, sub_neg_eq_add, mul_one, one_pow, div_one,
    neg_neg, zero_add]
  rw [← hca]
  ring

end Mob

/-! ### The normalized exterior map -/

/-- **Normalized exterior map.** From `Extended f disc (unboundedComp K)` with `0 ∈ K`, a map
`F` with `reciprocalDisk K s F` for some `s`, equal to `pole` off the closed disc. -/
theorem exists_reciprocalDisk {K : Set ℂ} {f : SphereMap} (hf : Extended f disc (unboundedComp K))
    (hK : (0 : ℂ) ∈ K) :
    ∃ s : ℝ, ∃ F : SphereMap, reciprocalDisk K s F ∧ ∀ x ∉ closure disc, F x = pole := by
  obtain ⟨z₀, hz₀, hp₀⟩ := exists_pole hf
  have ha : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀
  have hgd := differentiableOn_recip' hf hK
  have hgi := injOn_recip' hf hK
  set c := deriv (recip f) z₀ with hcdef
  have hc : c ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hgd hgi hz₀
  set l : ℂ := (‖c‖ : ℂ) / c with hldef
  have hl : ‖l‖ = 1 := by
    rw [hldef, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hc)]
  classical
  set M := mob z₀ l with hM
  have hM0 : M 0 = z₀ := mob_zero
  have hdM : deriv M 0 = l * (1 - ((‖z₀‖ ^ 2 : ℝ) : ℂ)) := deriv_mob
  let F : SphereMap := fun x => if x ∈ closure disc then f (pt (M (value x))) else pole
  have hFpt : ∀ z : ℂ, ‖z‖ ≤ 1 → F (pt z) = f (pt (M z)) := fun z hz => by
    have : pt z ∈ closure disc := by
      rw [IGBlueprint.Lib.N76.closure_disc]
      exact ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
    simp only [F, this, ↓reduceIte]
    rfl
  have hDle : ∀ {z : ℂ}, z ∈ D → ‖z‖ ≤ 1 := fun hz => (mem_ball_zero_iff.1 hz).le
  have hpos : 0 < ‖c‖ * (1 - ‖z₀‖ ^ 2) :=
    mul_pos (norm_pos_iff.2 hc) (by nlinarith [norm_nonneg z₀])
  set s := -Real.log (‖c‖ * (1 - ‖z₀‖ ^ 2)) with hs
  have hexp : Real.exp (-s) = ‖c‖ * (1 - ‖z₀‖ ^ 2) := by rw [hs, neg_neg, Real.exp_log hpos]
  have hcl : ContinuousOn F (closure disc) := by
    rw [IGBlueprint.Lib.N76.closure_disc]
    have hv : ContinuousOn value (pt '' closedBall (0 : ℂ) 1) := by
      rintro _ ⟨z, -, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      show ContinuousAt value ((z : OnePoint ℂ))
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_id
    have hvm : MapsTo value (pt '' closedBall (0 : ℂ) 1) (closedBall 0 1) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    have h1 : ContinuousOn (fun x => pt (M (value x))) (pt '' closedBall (0 : ℂ) 1) :=
      OnePoint.continuous_coe.comp_continuousOn ((continuousOn_mob ha hl).comp hv hvm)
    have h1m : MapsTo (fun x => pt (M (value x))) (pt '' closedBall (0 : ℂ) 1) (closure disc) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [IGBlueprint.Lib.N76.closure_disc]
      exact ⟨M z, mem_closedBall_zero_iff.2 (mob_mem_closedBall ha hl
        (mem_closedBall_zero_iff.1 hz)), rfl⟩
    refine (hf.2.comp h1 h1m).congr ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hFpt z (mem_closedBall_zero_iff.1 hz)
  have hptD : ∀ {z : ℂ}, pt z ∈ disc → z ∈ D := fun h => by
    obtain ⟨z', hz', he⟩ := h
    rwa [← OnePoint.coe_injective he]
  refine ⟨s, F, ⟨⟨⟨hf.1.1, hf.1.2.1, ⟨?_, ?_, ?_⟩, hcl.mono subset_closure, ?_⟩, hcl⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hFpt z (hDle hz)]
    exact mem_V hf (mob_mem_ball ha hl hz)
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hFpt z (hDle hz), hFpt w (hDle hw)] at h
    have := OnePoint.coe_injective (hf.1.2.2.1.injOn (mem_image_of_mem pt (mob_mem_ball ha hl hz))
      (mem_image_of_mem pt (mob_mem_ball ha hl hw)) h)
    rw [injOn_mob ha hl (ball_subset_closedBall hz) (ball_subset_closedBall hw) this]
  · intro y hy
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := hf.1.2.2.1.surjOn hy
    obtain ⟨z, hz, hzu⟩ := surjOn_mob ha hl hu
    exact ⟨pt z, mem_image_of_mem pt hz, by rw [hFpt z (hDle hz), show M z = u from hzu, hyu]⟩
  · intro z hz hp
    have hzD := hptD hz
    have heq : localCoord F =ᶠ[𝓝 z] localCoord f ∘ M := by
      filter_upwards [isOpen_ball.mem_nhds hzD] with w hw
      show value (F (pt w)) = value (f (pt (M w)))
      rw [hFpt w (hDle hw)]
    have hd : DifferentiableAt ℂ (localCoord f) (M z) :=
      hf.1.2.2.2.2 (M z) (mem_image_of_mem pt (mob_mem_ball ha hl hzD))
        (by rwa [← hFpt z (hDle hzD)])
    exact (hd.comp z (differentiableAt_mob ha hl (hDle hzD))).congr_of_eventuallyEq heq
  · rw [hFpt 0 (by simp), hM0, hp₀]
  · show deriv (recip F) 0 = _
    have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
    have heq : recip F =ᶠ[𝓝 0] recip f ∘ M := by
      filter_upwards [isOpen_ball.mem_nhds h0D] with w hw
      rw [Function.comp_apply, recip_apply, recip_apply, hFpt w (hDle hw)]
    have hg0 : DifferentiableAt ℂ (recip f) (M 0) := by
      rw [hM0]
      exact hgd.differentiableAt (isOpen_ball.mem_nhds hz₀)
    rw [heq.deriv_eq, deriv_comp 0 hg0 (differentiableAt_mob ha hl (by simp)), hM0,
      hdM, ← hcdef, hexp, hldef]
    push_cast
    field_simp
  · intro x hx
    simp only [F, hx, ↓reduceIte]

/-- **Normalized exterior map of a locally connected continuum.** For `K ∋ 0` whose image in the
sphere is a compact, connected, nontrivial and locally connected set. -/
theorem exists_reciprocalDisk_of {K : Set ℂ} (hK : (0 : ℂ) ∈ K) (hKc : IsCompact (pt '' K))
    (hKconn : IsConnected (pt '' K)) (hKn : (pt '' K).Nontrivial)
    (hKl : LocallyConnectedSpace (pt '' K)) :
    ∃ s : ℝ, ∃ F : SphereMap, reciprocalDisk K s F ∧ ∀ x ∉ closure disc, F x = pole := by
  have hU : IsComp (pt '' K)ᶜ (unboundedComp K) :=
    ⟨pole, fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz, rfl⟩
  obtain ⟨f, hf⟩ := IGBlueprint.Lib.SphereRiemann.exists_extended hKc hKconn hKn hKl hU
  exact exists_reciprocalDisk hf hK

end IGBlueprint.Lib.N74_1Norm
