import IGBlueprint.Lib.N79_1FedRtdSpl
import IGBlueprint.Lib.N79_1RulStyBas

/-!
# `CopyRoot` of node 79.1: a curve along a turn of the path

`Copies A M j t τ`: near its time `t` the path `A`, turned back and `j` turns lower, runs along the curve `M`, which is there at its time `τ`. `Copies.trans`: then it runs
also along each curve which contains a piece of `M` around `τ`. `Copies.along`: the lift of the path runs along the proper curve of `M`. `wall_of`: near the contact the
trace of `M` is the turn of the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1FedCrt

open IGBlueprint IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1Cross (ext pt_value value_pt)
open IGBlueprint.Lib.N79_1RulBas (Fits Along back)
open IGBlueprint.Lib.N79_1RulOrd (Graph deck_eq)

attribute [-instance] curveTopology

/-- The point of the path at the time `u`, `j` turns lower, in the coordinate of the half-plane. -/
def low (A : Curve) (j : ℤ) (u : ℝ) : ℂ := back 0 (deck (-j) (ext A u))

theorem back_inj {z w : ℂ} (h : back 0 z = back 0 w) : z = w := by
  unfold back at h
  exact mul_left_cancel₀ Complex.I_ne_zero (add_right_cancel h)

theorem low_eq (A : Curve) (j : ℤ) (u : ℝ) : low A j u = Complex.I * ext A u + (fullTurn * j : ℝ) := by
  unfold low back; rw [deck_eq]; push_cast
  linear_combination (-(fullTurn * j : ℂ)) * Complex.I_mul_I

variable {A M M' : Curve} {R : ℝ} {W : ℂ} {j : ℤ} {t τ : ℝ}

theorem low_lift (g : Graph R A W) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {ζ : ℂ} : A.run u = N79_1FedPsd.lift j ζ ↔ low A j u = ζ := by
  rw [← g.pt_ext hu, low_eq]
  unfold N79_1FedPsd.lift
  constructor
  · intro h
    rw [OnePoint.coe_injective h]
    unfold fullTurn; push_cast
    linear_combination (-ζ + (j : ℂ) * (2 * π)) * Complex.I_mul_I
  · rintro rfl
    refine congrArg pt ?_
    unfold fullTurn; push_cast
    linear_combination (ext A u) * Complex.I_mul_I

/-- Near its time `t` the path, `j` turns lower, runs along `M` near the time `τ`. -/
def Copies (A M : Curve) (j : ℤ) (t τ : ℝ) : Prop := ∃ (a b : ℝ) (φ : ℝ → ℝ), 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧ ContinuousOn φ (Icc a b) ∧ StrictMonoOn φ (Icc a b) ∧
  φ t = τ ∧ MapsTo φ (Icc a b) (Icc 0 1) ∧ ∀ u ∈ Icc a b, M.run (φ u) = pt (low A j u)

theorem Copies.at_time (h : Copies A M j t τ) : M.run τ = pt (low A j t) := by
  obtain ⟨a, b, φ, -, h2, h3, -, -, -, h7, -, h9⟩ := h
  rw [← h7]; exact h9 t ⟨h2.le, h3.le⟩

/-- The two times are inner times, and the piece may be taken short. -/
theorem Copies.short (h : Copies A M j t τ) {a₀ b₀ : ℝ} (ha : a₀ < t) (hb : t < b₀) : ∃ (a b : ℝ) (φ : ℝ → ℝ), a₀ < a ∧ b < b₀ ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
    ContinuousOn φ (Icc a b) ∧ StrictMonoOn φ (Icc a b) ∧ φ t = τ ∧ MapsTo φ (Icc a b) (Icc 0 1) ∧ ∀ u ∈ Icc a b, M.run (φ u) = pt (low A j u) := by
  obtain ⟨a, b, φ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨a', a1, a2⟩ := exists_between (max_lt h2 ha)
  obtain ⟨b', b1, b2⟩ := exists_between (lt_min h3 hb)
  have hs : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ((le_max_left _ _).trans a1.le) (b2.le.trans (min_le_left _ _))
  exact ⟨a', b', φ, (le_max_right _ _).trans_lt a1, b2.trans_le (min_le_right _ _), h1.trans ((le_max_left _ _).trans_lt a1), a2, b1,
    (b2.trans_le (min_le_left _ _)).trans h4, h5.mono hs, h6.mono hs, h7, h8.mono_left hs, fun u hu => h9 u (hs hu)⟩

/-- **A curve with a common piece.** -/
theorem Copies.trans (h : Copies A M j t τ) (hM : M.Simple) (hM' : M'.Simple) {a b : ℝ} (h0 : 0 ≤ a) (ha : a < τ) (hb : τ < b) (h1 : b ≤ 1)
    (hs : (M.part a b).subarc M') : ∃ τ' ∈ Ioo (0:ℝ) 1, Copies A M' j t τ' := by
  obtain ⟨p, q, hp, hpq, hq, -, g, g1, g2, gc, gm, gt, gr, -⟩ := N79_1Nest.piece_change hM hM' h0 (ha.trans hb) h1 hs
  obtain ⟨a₁, b₁, φ, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h
  have ht : t ∈ Icc a₁ b₁ := ⟨k2.le, k3.le⟩
  have hct : ContinuousAt φ t := (k5 t ht).continuousAt (Icc_mem_nhds k2 k3)
  have hev : ∀ᶠ u in 𝓝 t, φ u ∈ Ioo a b := hct.eventually_mem (by rw [k7]; exact Ioo_mem_nhds ha hb)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨a₂, a3, a4⟩ := exists_between (show max a₁ (t - δ) < t from max_lt k2 (by linarith))
  obtain ⟨b₂, b3, b4⟩ := exists_between (show t < min b₁ (t + δ) from lt_min k3 (by linarith))
  have a5 := (le_max_left _ _).trans_lt a3
  have a6 := (le_max_right _ _).trans_lt a3
  have b5 := b4.trans_le (min_le_left _ _)
  have b6 := b4.trans_le (min_le_right _ _)
  have hsub : Icc a₂ b₂ ⊆ Icc a₁ b₁ := Icc_subset_Icc a5.le b5.le
  have hin : ∀ u ∈ Icc a₂ b₂, φ u ∈ Ioo a b := fun u hu => hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have hτ : τ ∈ Icc a b := ⟨ha.le, hb.le⟩
  refine ⟨g τ, ⟨hp.trans_lt ?_, lt_of_lt_of_le ?_ hq⟩, a₂, b₂, g ∘ φ, k1.trans a5, a4, b3, b5.trans k4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← g1]; exact gm ⟨le_rfl, (ha.trans hb).le⟩ hτ ha
  · rw [← g2]; exact gm hτ ⟨(ha.trans hb).le, le_rfl⟩ hb
  · exact gc.comp (k5.mono hsub) fun u hu => Ioo_subset_Icc_self (hin u hu)
  · exact fun u hu v hv huv => gm (Ioo_subset_Icc_self (hin u hu)) (Ioo_subset_Icc_self (hin v hv)) (k6 (hsub hu) (hsub hv) huv)
  · show g (φ t) = _; rw [k7]
  · exact fun u hu => ⟨hp.trans (gt (Ioo_subset_Icc_self (hin u hu))).1, (gt (Ioo_subset_Icc_self (hin u hu))).2.trans hq⟩
  · intro u hu
    show M'.run (g (φ u)) = _
    rw [gr _ (Ioo_subset_Icc_self (hin u hu))]; exact k9 u (hsub hu)

/-- The lift of the path runs along the proper curve of `M`. -/
theorem Copies.along (h : Copies A M j t τ) {x a : ℝ} {γ : ℝ≥0 → ℂ} (hf : Fits M x a γ) (ha : τ < a) (h1 : a < 1) :
    ∃ ν, Along (deck (-j) ∘ ext A) γ t 0 ν := by
  obtain ⟨a₁, b₁, φ, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h
  obtain ⟨f1, f2, σ, f3, f4⟩ := hf
  have hct : ContinuousAt φ t := (k5 t ⟨k2.le, k3.le⟩).continuousAt (Icc_mem_nhds k2 k3)
  have hN : Icc a₁ b₁ ∩ {u | φ u < a} ∈ 𝓝 t := inter_mem (Icc_mem_nhds k2 k3) (hct.eventually_lt_const (by rw [k7]; exact ha))
  refine ⟨σ ∘ φ, f1, by rw [f2]; exact Complex.ofReal_im _, _, hN, fun u hu v hv huv => ?_, fun u hu => ?_⟩
  · exact f3 ⟨(k8 hu.1).1, (show φ u < a from hu.2).trans h1⟩ ⟨(k8 hv.1).1, (show φ v < a from hv.2).trans h1⟩ (k6 hu.1 hv.1 huv)
  · show low A j u = γ (σ (φ u))
    rw [← f4 _ ⟨(k8 hu.1).1, (show φ u < a from hu.2).le⟩, k9 u hu.1]; rfl

/-- Near one of its points a simple curve is there only near the time of this point. -/
theorem near_time {C : Curve} (hC : C.Simple) {t₀ : ℝ} (h0 : t₀ ∈ Icc (0:ℝ) 1) {F : ℂ → Sph} (hF : Continuous F) {z : ℂ} (hz : C.run t₀ = F z) {N : Set ℝ} (hN : N ∈ 𝓝 t₀) :
    ∀ᶠ ζ in 𝓝 z, ∀ s ∈ Icc (0:ℝ) 1, C.run s = F ζ → s ∈ N := by
  have hcl : IsClosed (C.run '' (Icc 0 1 \ interior N)) := ((isCompact_Icc.diff isOpen_interior).image (N17_2Window.continuous_run C)).isClosed
  have hn : z ∈ F ⁻¹' (C.run '' (Icc 0 1 \ interior N))ᶜ := by
    rintro ⟨s, hs, e⟩
    have := hC hs.1 h0 (e.trans hz.symm)
    exact hs.2 (this ▸ mem_interior_iff_mem_nhds.2 hN)
  filter_upwards [(hcl.isOpen_compl.preimage hF).mem_nhds hn] with ζ hζ s hs e
  by_contra h
  exact hζ ⟨s, ⟨hs, fun h' => h (interior_subset h')⟩, e⟩

theorem lift_cont (j : ℤ) : Continuous (N79_1FedPsd.lift j) := OnePoint.continuous_coe.comp (by fun_prop)

/-- **Near the contact the trace of `M` is the turn of the path.** -/
theorem wall_of (g : Graph R A W) (hA : A.Simple) (hM : M.Simple) (h : Copies A M j t τ) {T : ℝ} (hT : t < T) (hT1 : T ≤ 1) :
    ∀ᶠ ζ in 𝓝 (low A j t), pt ζ ∈ M.trace ↔ N79_1FedPsd.lift j ζ ∈ A.run '' Icc 0 T := by
  obtain ⟨a, b, φ, -, hb, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h.short (sub_one_lt t) hT
  have ht : t ∈ Icc a b := ⟨k2.le, k3.le⟩
  have hab := k2.trans k3
  have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hI : ∀ u ∈ Icc a b, u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨k1.le.trans hu.1, hu.2.trans k4.le⟩
  have n1 := near_time hM (k8 ht) OnePoint.continuous_coe (z := low A j t) (k9 t ht) (Ioo_mem_nhds (k6 ma ht k2) (k6 ht mb k3))
  have n2 := near_time hA (hI t ht) (lift_cont j) (z := low A j t) ((low_lift g (hI t ht)).2 rfl) (Ioo_mem_nhds k2 k3)
  filter_upwards [n1, n2] with ζ m1 m2
  constructor
  · rintro ⟨s, hs, e⟩
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hab.le k5 (Ioo_subset_Icc_self (m1 s hs e))
    refine ⟨u, ⟨(hI u hu).1, hu.2.trans hb.le⟩, (low_lift g (hI u hu)).2 ?_⟩
    rw [k9 u hu] at e
    exact OnePoint.coe_injective e
  · rintro ⟨u, hu, e⟩
    have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans hT1⟩
    have hu2 := Ioo_subset_Icc_self (m2 u hu1 e)
    refine ⟨φ u, k8 hu2, ?_⟩
    rw [k9 u hu2, (low_lift g hu1).1 e]

end IGBlueprint.Lib.N79_1FedCrt
