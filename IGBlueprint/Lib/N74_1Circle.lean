import IGBlueprint.Lib.SphereRiemann
import QuantumZipper.Proofs.Complex.TopoArcInterior
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc

/-! Plane and circle facts for extended disk uniformizations. -/
noncomputable section
open Set Filter Topology Metric
open scoped Real
namespace IGBlueprint.Lib.N74_1Full
open IGBlueprint

theorem locallyConnectedSpace_unitInterval : LocallyConnectedSpace unitInterval := by
  refine locallyConnectedSpace_of_connected_bases (fun x (ε : ℝ) => Metric.ball x ε)
    (fun _ ε => 0 < ε) (fun x => Metric.nhds_basis_ball) (fun x ε _ => ?_)
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have h : ((↑) : unitInterval → ℝ) '' Metric.ball x ε = Metric.ball (x : ℝ) ε ∩ Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.2⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy'⟩, hy, rfl⟩
  rw [h, Real.ball_eq_Ioo]
  exact (Set.ordConnected_Ioo.inter Set.ordConnected_Icc).isPreconnected

theorem pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rfl

theorem continuousAt_value' (z : ℂ) : ContinuousAt value (pt z) := by
  show ContinuousAt value ((z : OnePoint ℂ))
  rw [OnePoint.continuousAt_coe]
  exact continuousAt_id

theorem pole_mem_closure {K : Set ℂ} (hK : IsCompact K) : pole ∈ closure (pt '' Kᶜ) := by
  rw [mem_closure_iff_nhds]
  intro t ht
  have ht' : t ∈ map ((↑) : ℂ → Sph) (Filter.coclosedCompact ℂ) := by
    have : t ∈ 𝓝 (OnePoint.infty : Sph) := ht
    rw [OnePoint.nhds_infty_eq] at this
    exact this.1
  rw [Filter.coclosedCompact_eq_cocompact] at ht'
  have h2 : (((↑) : ℂ → Sph) ⁻¹' t) ∩ Kᶜ ∈ Filter.cocompact ℂ :=
    Filter.inter_mem ht' hK.compl_mem_cocompact
  obtain ⟨z, hz, hzK⟩ := Filter.nonempty_of_mem h2
  exact ⟨pt z, hz, z, hzK, rfl⟩

/-! ### Boundary values of a chart -/

section Boundary

variable {f : SphereMap} {U : Set Sph}

theorem mem_disc {z : ℂ} (hz : z ∈ D) : pt z ∈ disc := mem_image_of_mem pt hz

theorem closure_D : closure D = closedBall (0 : ℂ) 1 := by
  show closure (ball (0 : ℂ) 1) = _
  exact closure_ball _ one_ne_zero

/-- Circle points go out of the region (open mapping in the plane chart). -/
theorem notMem_of_norm_eq_one (hf : Extended f disc U) (hp : pole ∉ U) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    f (pt ζ) ∉ U := by
  intro hyU
  have hne : ∀ {z : ℂ}, z ∈ D → f (pt z) ≠ pole := fun hz h =>
    hp (h ▸ hf.1.2.2.1.mapsTo (mem_disc hz))
  set g := localCoord f with hg
  have hptg : ∀ {z : ℂ}, z ∈ D → pt (g z) = f (pt z) := fun hz => pt_value (hne hz)
  have hD : IsOpen D := isOpen_ball
  have hd : DifferentiableOn ℂ g D := fun z hz =>
    (hf.1.2.2.2.2 z (mem_disc hz) (hne hz)).differentiableWithinAt
  have hi : InjOn g D := by
    intro z hz w hw h
    have h2 := congrArg pt h
    rw [hptg hz, hptg hw] at h2
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn (mem_disc hz) (mem_disc hw) h2)
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀e⟩ := hf.1.2.2.1.surjOn hyU
  have hn₀ : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀
  set r : ℝ := (1 - ‖z₀‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hWD : ball z₀ r ⊆ D := fun z hz => by
    rw [mem_ball] at hz
    show z ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' z z₀
    rw [← dist_eq_norm] at this
    linarith
  have hO : IsOpen (g '' ball z₀ r) :=
    QuantumZipper.CA.isOpen_image_of_injOn hD hd hi isOpen_ball hWD
  have hw : g ζ ∈ g '' ball z₀ r :=
    ⟨z₀, mem_ball_self hr0, by
      show value (f (pt z₀)) = value (f (pt ζ))
      rw [hz₀e]⟩
  have hcl : MapsTo pt (closedBall 0 1) (closure disc) := by
    intro z hz
    rw [← closure_D] at hz
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩
  have hζc : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  have hc : ContinuousWithinAt g (closedBall 0 1) ζ := by
    have h1 : ContinuousWithinAt (f ∘ pt) (closedBall 0 1) ζ :=
      (hf.2 _ (hcl hζc)).comp OnePoint.continuous_coe.continuousWithinAt hcl
    have hy : f (pt ζ) ≠ pole := fun h => hp (h ▸ hyU)
    have h0 : ContinuousAt value (f (pt ζ)) := by
      rw [← pt_value hy]; exact continuousAt_value' _
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := f ∘ pt) h0 h1
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 hc _
    (Metric.isOpen_iff.1 hO _ hw).choose_spec.1
  have hεO := (Metric.isOpen_iff.1 hO _ hw).choose_spec.2
  set t : ℝ := min (min δ r) 1 / 2 with ht
  have ht0 : 0 < t := by rw [ht]; exact half_pos (lt_min (lt_min hδ hr0) one_pos)
  have htδ : t < δ := by
    rw [ht]; linarith [min_le_left (min δ r) 1, min_le_left δ r]
  have htr : t < r := by
    rw [ht]; linarith [min_le_left (min δ r) 1, min_le_right δ r]
  have ht1 : t < 1 := by rw [ht]; linarith [min_le_right (min δ r) 1]
  set z : ℂ := ((1 - t : ℝ) : ℂ) * ζ with hz
  have hnz : ‖z‖ = 1 - t := by
    rw [hz, norm_mul, Complex.norm_real, hζ, mul_one, Real.norm_of_nonneg (by linarith)]
  have hdz : dist z ζ = t := by
    rw [dist_eq_norm, hz]
    have : ((1 - t : ℝ) : ℂ) * ζ - ζ = -((t : ℂ) * ζ) := by push_cast; ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, hζ, mul_one, Real.norm_of_nonneg ht0.le]
  have hzD : z ∈ D := mem_ball_zero_iff.2 (by rw [hnz]; linarith)
  have hzO : g z ∈ g '' ball z₀ r :=
    hεO (hδc (mem_closedBall_zero_iff.2 (by rw [hnz]; linarith)) (by rw [hdz]; exact htδ))
  obtain ⟨z', hz', hzz'⟩ := hzO
  have := hi (hWD hz') hzD hzz'
  rw [this, mem_ball] at hz'
  have h3 : dist ζ z₀ ≤ dist ζ z + dist z z₀ := dist_triangle _ _ _
  have h5 : dist ζ z = t := by rw [dist_comm]; exact hdz
  have h4 : 1 - ‖z₀‖ ≤ dist ζ z₀ := by
    rw [dist_eq_norm]
    have := norm_sub_norm_le ζ z₀
    rw [hζ] at this
    linarith
  linarith

/-- Every point off a dense region is reached from the circle. -/
theorem exists_circle_preimage (hf : Extended f disc U) (hd : closure U = univ) {y : Sph}
    (hy : y ∉ U) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f (pt ζ) = y := by
  have hK : IsCompact (closure disc) := isClosed_closure.isCompact
  have hcl : IsClosed (f '' closure disc) := (hK.image_of_continuousOn hf.2).isClosed
  have hsub : U ⊆ f '' closure disc := fun u hu => by
    obtain ⟨x, hx, rfl⟩ := hf.1.2.2.1.surjOn hu
    exact ⟨x, subset_closure hx, rfl⟩
  have hy' : y ∈ f '' closure disc := hcl.closure_subset_iff.2 hsub (by rw [hd]; trivial)
  obtain ⟨x, hx, rfl⟩ := hy'
  obtain ⟨z, hz, rfl⟩ := SphereRiemann.closure_disc_subset hx
  rw [mem_closedBall_zero_iff] at hz
  refine ⟨z, le_antisymm hz (not_lt.1 fun h => hy ?_), rfl⟩
  exact hf.1.2.2.1.mapsTo (mem_disc (mem_ball_zero_iff.2 h))

end Boundary

theorem norm_cis' (x : ℝ) : ‖cis x‖ = 1 := by
  rw [cis, Complex.norm_exp_ofReal_mul_I]

theorem cis_arg {w : ℂ} (hw : ‖w‖ = 1) : cis (Complex.arg w) = w := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at h
  exact h

theorem cis_add_two_pi (x : ℝ) : cis (x + 2 * π) = cis x := by
  rw [cis, cis, Complex.ofReal_add, add_mul, Complex.exp_add]
  have : ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I, mul_one]

theorem eq_of_cis_eq {s θ : ℝ} (hs : s ∈ Ioo θ (θ + 2 * π)) : cis s ≠ cis θ := by
  intro h
  rw [cis, cis, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h2 : s = θ + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa [Complex.mul_im, Complex.ofReal_im, Complex.I_im, mul_comm] using this
  have hpi := Real.pi_pos
  have h0 : (0 : ℝ) < n := by
    by_contra h'
    push Not at h'
    nlinarith [hs.1]
  have h1 : (n : ℝ) < 1 := by
    by_contra h'
    push Not at h'
    nlinarith [hs.2]
  have h0' : (0 : ℤ) < n := by exact_mod_cast h0
  have h1' : n < (1 : ℤ) := by exact_mod_cast h1
  omega

theorem exists_cis_Ioo {ζ w : ℂ} (hζ : ‖ζ‖ = 1) (hw : ‖w‖ = 1) (hne : w ≠ ζ) :
    ∃ s ∈ Ioo (Complex.arg ζ) (Complex.arg ζ + 2 * π), cis s = w := by
  have h1 := Complex.neg_pi_lt_arg ζ
  have h2 := Complex.arg_le_pi ζ
  have h3 := Complex.neg_pi_lt_arg w
  have h4 := Complex.arg_le_pi w
  have hne' : Complex.arg w ≠ Complex.arg ζ := fun h =>
    hne (by rw [← cis_arg hw, ← cis_arg hζ, h])
  rcases lt_or_gt_of_ne hne' with h | h
  · exact ⟨Complex.arg w + 2 * π, ⟨by linarith, by linarith⟩, by rw [cis_add_two_pi, cis_arg hw]⟩
  · exact ⟨Complex.arg w, ⟨h, by linarith [Real.pi_pos]⟩, cis_arg hw⟩

end IGBlueprint.Lib.N74_1Full
