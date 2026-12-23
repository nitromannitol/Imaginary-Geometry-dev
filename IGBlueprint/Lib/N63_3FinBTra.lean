import IGBlueprint.Lib.N63_3FinBVew
import IGBlueprint.Lib.N62_8FinDetFol

/-!
# Node 63.3: the transition between two charts, and clocks

`exists_tra`: the transition from the chart `M₁` at `0` to the chart `M₂` at a genuine real point. `time_agr`: a monotone clock between two curves
without double points is a homeomorphism. `active_rdg`: the field after the time `τ` is read from the field at the start.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib

variable {M₁ M₂ : SphereMap} {x₀ r : ℝ}

theorem halfDisk_open (R : ℝ) : IsOpen (halfDisk R) := N26_2.isOpen_halfDisk R

/-- **The transition.** -/
theorem exists_tra (I₁ : N63_1Fin.Inc M₁) (I₂ : N63_1Fin.Inc M₂) (hy : ∀ᶠ x in 𝓝 x₀, M₂ (realPt x) ∈ range realPt) (h0 : M₁ (pt 0) = M₂ (realPt x₀))
    (hr : 0 < r) : ∃ r₂ > 0, r₂ ≤ r ∧ InjOn M₂ (pt '' (closedBall (x₀ : ℂ) r₂ ∩ closure H)) ∧ ∃ δ > 0, ∃ T : ℂ → ℂ, T 0 = x₀ ∧
      ContinuousOn T {z | 0 ≤ z.im ∧ ‖z‖ ≤ δ} ∧ DifferentiableOn ℂ T (halfDisk δ) ∧ MapsTo T (halfDisk δ) H ∧
      ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ δ → T z ∈ closedBall (x₀ : ℂ) r₂ ∧ 0 ≤ (T z).im ∧ M₂ (pt (T z)) = M₁ (pt z) := by
  obtain ⟨⟨r', hr', h1⟩, -⟩ := I₂.near hy
  obtain ⟨δ', hδ', hre⟩ := Metric.eventually_nhds_iff_ball.1 hy
  set r₂ := min (min r r') (δ' / 2) with hr₂
  have h2 : 0 < r₂ := lt_min (lt_min hr hr') (half_pos hδ')
  have h3 : r₂ < δ' := (min_le_right _ _).trans_lt (half_lt_self hδ')
  set B : Set Sph := pt '' (closedBall (x₀ : ℂ) r₂ ∩ closure H) with hB
  obtain ⟨hc, hi, hn⟩ : ContinuousOn M₂ B ∧ InjOn M₂ B ∧ M₂ '' B ∈ 𝓝[closure half] (M₂ (realPt x₀)) :=
    h1 r₂ h2 ((min_le_left _ _).trans (min_le_right _ _))
  have hBc : IsCompact B := (((isCompact_closedBall _ _).inter_right isClosed_closure)).image OnePoint.continuous_coe
  have hNc := N14_1.continuousOn_inverseOn hBc hc hi
  have hNe : ∀ p ∈ M₂ '' B, InverseOn M₂ B p ∈ B ∧ M₂ (InverseOn M₂ B p) = p := fun p hp =>
    Classical.epsilon_spec (p := fun x => x ∈ B ∧ M₂ x = p) hp
  -- a half disc which goes into the image
  have h4 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (0 : ℂ), M₁ (pt z) ∈ M₂ '' B := by
    have h5 : Tendsto (fun z : ℂ => M₁ (pt z)) (𝓝[{z : ℂ | 0 ≤ z.im}] (0 : ℂ)) (𝓝[closure half] (M₁ (pt 0))) :=
      tendsto_nhdsWithin_iff.2 ⟨inc_cts I₁ 0 (by simp), eventually_mem_nhdsWithin.mono fun z hz => I₁.maps (cl_pt hz)⟩
    rw [h0] at h5
    exact h5 hn
  obtain ⟨δ₁, hδ₁, h5⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h4)
  have hδ : 0 < δ₁ / 2 := half_pos hδ₁
  have h6 : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ δ₁ / 2 → M₁ (pt z) ∈ M₂ '' B := fun z hz h =>
    h5 z (by rw [mem_ball_zero_iff]; linarith) hz
  set T : ℂ → ℂ := fun z => value (InverseOn M₂ B (M₁ (pt z))) with hT
  have hTe : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ δ₁ / 2 → InverseOn M₂ B (M₁ (pt z)) = pt (T z) ∧ T z ∈ closedBall (x₀ : ℂ) r₂ ∧ 0 ≤ (T z).im ∧
      M₂ (pt (T z)) = M₁ (pt z) := fun z hz h => by
    obtain ⟨⟨v, hv, e⟩, h7⟩ := hNe _ (h6 z hz h)
    have e2 : T z = v := by show value _ = v; rw [← e]; rfl
    rw [e2]
    exact ⟨e.symm, hv.1, N29_7Fin.mem_clH.1 hv.2, by rw [e]; exact h7⟩
  have hd1 : halfDisk (δ₁ / 2) ⊆ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ δ₁ / 2} := fun z hz => ⟨le_of_lt hz.1, by have := hz.2; rw [mem_ball_zero_iff] at this; exact this.le⟩
  -- the open half disc goes to the open half-plane
  have hup : MapsTo T (halfDisk (δ₁ / 2)) H := fun z hz => by
    obtain ⟨-, h7, h8, h9⟩ := hTe z (hd1 hz).1 (hd1 hz).2
    refine lt_of_le_of_ne h8 fun h10 => ?_
    have e : T z = (((T z).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h10])
    have h11 : (T z).re ∈ ball x₀ δ' := by
      rw [e, mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] at h7
      rw [mem_ball, Real.dist_eq]; exact h7.trans_lt h3
    obtain ⟨y, hy⟩ := hre _ h11
    rw [e, show M₂ (pt (((T z).re : ℝ) : ℂ)) = realPt y from hy.symm] at h9
    exact absurd (rl_of I₁ (hd1 hz).1 h9.symm) (ne_of_gt hz.1)
  refine ⟨r₂, h2, (min_le_left _ _).trans (min_le_left _ _), hi, δ₁ / 2, hδ, T, ?_, fun z hz => ?_, ?_, hup, fun z hz h => (hTe z hz h).2⟩
  · obtain ⟨-, h7, h8, h9⟩ := hTe 0 (by simp) (by simpa using hδ.le)
    rw [h0] at h9
    exact OnePoint.coe_injective (hi ⟨T 0, ⟨h7, N29_7Fin.mem_clH.2 h8⟩, rfl⟩ ⟨x₀, ⟨mem_closedBall_self h2.le, N29_7Fin.mem_clH.2 (by simp)⟩, rfl⟩ h9)
  · have h7 : ContinuousWithinAt (fun z : ℂ => InverseOn M₂ B (M₁ (pt z))) {z | 0 ≤ z.im ∧ ‖z‖ ≤ δ₁ / 2} z :=
      ContinuousOn.comp (g := InverseOn M₂ B) (f := fun z : ℂ => M₁ (pt z)) hNc ((inc_cts I₁).mono fun w hw => hw.1) (fun w hw => h6 w hw.1 hw.2) z hz
    refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ h7
    rw [(hTe z hz.1 hz.2).1]; exact N1_1.continuousAt_value _
  · -- the inverse chart is holomorphic
    set ψ := Function.invFunOn (localCoord M₂) H with hψ
    have h7 : ∀ z ∈ H, ψ (localCoord M₂ z) = z := fun z hz => (lc_inj I₂).leftInvOn_invFunOn hz
    have h8 := SmallGammaGeodesics.CC.differentiableOn_leftInv N29_7Fin.H_open I₂.diff (lc_inj I₂) h7
    have h9 : ∀ z ∈ halfDisk (δ₁ / 2), localCoord M₂ (T z) = localCoord M₁ z := fun z hz => by
      show value (M₂ (pt (T z))) = value (M₁ (pt z))
      rw [(hTe z (hd1 hz).1 (hd1 hz).2).2.2.2]
    refine (h8.comp (I₁.diff.mono fun z hz => hz.1) fun z hz => ⟨T z, hup hz, h9 z hz⟩).congr fun z hz => ?_
    show T z = ψ (localCoord M₁ z)
    rw [← h9 z hz, h7 _ (hup hz)]

/-- **A monotone clock between two curves without double points.** -/
theorem time_agr {f g : ℝ → Sph} {φ : ℝ → ℝ} {a b c d : ℝ} (hf : ContinuousOn f (Icc a b)) (hfi : InjOn f (Icc a b))
    (hg : ContinuousOn g (Icc c d)) (hgi : InjOn g (Icc c d)) (hφ : MonotoneOn φ (Icc a b)) (hm : MapsTo φ (Icc a b) (Icc c d))
    (he : ∀ r ∈ Icc a b, f r = g (φ r)) : Agr f g a b (φ a) (φ b) φ := by
  refine ⟨?_, fun r hr s hs hrs => (hφ hr hs hrs.le).lt_of_ne fun e => hrs.ne (hfi hr hs (by rw [he r hr, he s hs, e])), rfl, rfl, he⟩
  have h1 := (isCompact_Icc (a := c) (b := d)).isClosed
  -- the inverse of the second curve is continuous
  refine continuousOn_iff_isClosed.2 fun C hC => ?_
  have h2 : IsCompact (g '' (Icc c d ∩ C)) := (isCompact_Icc.inter_right hC).image_of_continuousOn (hg.mono inter_subset_left)
  obtain ⟨D, hD, hD'⟩ := continuousOn_iff_isClosed.1 hf _ h2.isClosed
  refine ⟨D, hD, ?_⟩
  rw [← hD']
  ext r
  constructor
  · rintro ⟨h3, h4⟩; exact ⟨⟨φ r, ⟨hm h4, h3⟩, (he r h4).symm⟩, h4⟩
  · rintro ⟨⟨y, ⟨h3, h4⟩, h5⟩, h6⟩
    rw [he r h6] at h5
    have := hgi h3 (hm h6) h5
    exact ⟨show φ r ∈ C from this ▸ h4, h6⟩

/-- **The field after the time `τ`.** -/
theorem active_rdg {X b : Stage} {τ : ℝ≥0} (R₀ : N43_1Fin.Rst X b τ) (k : ℝ) (g : HField) : Rdg (chi k) 0 (X.unzip τ) (X.active k g τ) g := by
  refine ⟨R₀.unzip_diff, R₀.unzip_inj, fun z hz => QuantumZipper.RS.fwdMapInv_mem_H R₀.drv.1 R₀.drv.2 τ.coe_nonneg hz, _, R₀.lift, ?_⟩
  rw [zero_mul, N25_2Pin.shift_zero]
  unfold coordField Stage.active
  refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => ?_) g
  show _ = -chi k * -N37_3.logTerm X.toDrive.realDriver τ z
  rw [neg_mul_neg]; rfl

end IGBlueprint.Lib.N63_3Fin
