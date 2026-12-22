import IGBlueprint.Lib.N59_2FinChart

/-!
# Node 59.2: transfer of a reading between two charts

`exists_transfer`: a holomorphic map `Q` between two slit half-planes, matching the tips, defined on
a connected set joining the tip to a real reference point where all arguments vanish, lifts to a
germ at the tips whose argument is the principal one (no turn). `transfer_read`: hence a reading at
the tip of `B` gives a reading at the tip of `A`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N59_2Fin

theorem arg_of_argOf {t : ℝ} {w : ℂ} (h : ArgOf t w) (ht : |t| < π) : Complex.arg w = t := by
  have h1 := abs_lt.1 ht
  rw [h.2]
  unfold cis
  rw [Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 h.1) ⟨h1.1, h1.2.le⟩

theorem Lift.differentiableOn {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ → ℝ} (h : Lift U f a) :
    DifferentiableOn ℂ f U := fun z hz =>
  (differentiableAt_of_deriv_ne_zero (h.2 z hz).1).differentiableWithinAt

variable {EA EB : Set ℂ} {a b : ℂ} {xA xB : ℝ} {fA gA fB gB : ℂ → ℂ} {θA θB : ℂ → ℝ}
  {Q : ℂ → ℂ} {α : ℂ → ℝ} {U : Set ℂ} {r q s : ℝ}

/-- The germ at the tips induced by `Q`, with no turn. -/
def Matched (xA xB : ℝ) (fA fB : ℂ → ℂ) (θA θB : ℂ → ℝ) (Q : ℂ → ℂ) (α : ℂ → ℝ) : Prop :=
  ∃ G Ψ : ℂ → ℂ, ∃ r ρ δ : ℝ, 0 < r ∧ 0 < δ ∧ Germ G Ψ xA xB r ρ ∧
    ∀ z ∈ ball (xA : ℂ) δ ∩ H, fB (G z) = Q (fA z) ∧
      α (fA z) + θA z = θB (G z) + Complex.arg (deriv G z)

theorem exists_transfer (cA : Chart EA a xA fA gA θA) (cB : Chart EB b xB fB gB θB)
    (hα : Lift H Q α) (hUo : IsOpen U) (hUc : IsPreconnected U) (hUH : U ⊆ H)
    (hUB : MapsTo (Q ∘ fA) U EB) (hinj : InjOn (Q ∘ fA) U)
    (hr : 0 < r) (hrU : ball (xA : ℂ) r ∩ H ⊆ U) (hcr : ContinuousOn (Q ∘ fA) (ball (xA : ℂ) r ∩ Hc))
    (hQa : Q a = b) (htip : ∀ y : ℝ, (y : ℂ) ∈ ball (xA : ℂ) r → Q (fA y) ∉ EB)
    (hs : 0 < s) (hsU : ball (q : ℂ) s ∩ H ⊆ U) (hcs : ContinuousOn (Q ∘ fA) (ball (q : ℂ) s ∩ Hc))
    (hfar : ∀ y : ℝ, (y : ℂ) ∈ ball (q : ℂ) s → Q (fA y) ∉ EB)
    (hθ : Tendsto θA (𝓝[H] (q : ℂ)) (𝓝 0)) (hα0 : Tendsto (fun z => α (fA z)) (𝓝[H] (q : ℂ)) (𝓝 0))
    (hw : (Q (fA q)).im = 0) (hunt : ∃ r > 0, ball (Q (fA q)) r ∩ H ⊆ EB)
    (hord : ∀ y : ℝ, fB y = Q (fA q) → 0 < (q - xA) * (y - xB)) :
    Matched xA xB fA fB θA θB Q α := by
  set Φ : ℂ → ℂ := fun z => gB (Q (fA z)) with hΦ
  have hfAH : MapsTo fA H H := cA.maps.mono_right cA.sub
  have hQd : DifferentiableOn ℂ Q H := Lift.differentiableOn hα
  have hψd : DifferentiableOn ℂ (Q ∘ fA) H := hQd.comp cA.diff hfAH
  obtain ⟨G₁, δ₁, hδ₁, hδr, hR₁, hu₁, hl₁, hv₁, hd₁⟩ := collar cB hr hcr (hψd.mono inter_subset_right)
    (hUB.mono_left hrU) (hinj.mono hrU) htip
  obtain ⟨G₂, δ₂, hδ₂, hδs, hR₂, hu₂, hl₂, hv₂, hd₂⟩ := collar cB hs hcs (hψd.mono inter_subset_right)
    (hUB.mono_left hsU) (hinj.mono hsU) hfar
  have hA : (xA : ℂ) ∈ ball (xA : ℂ) δ₁ := mem_ball_self hδ₁
  have hq : (q : ℂ) ∈ ball (q : ℂ) δ₂ := mem_ball_self hδ₂
  have e₁ : G₁ xA = ((G₁ xA).re : ℂ) := Complex.ext (by simp) (by simp [hR₁.real xA hA])
  have e₂ : G₂ q = ((G₂ q).re : ℂ) := Complex.ext (by simp) (by simp [hR₂.real q hq])
  have hx₁ : (G₁ xA).re = xB := cB.single _ (by
    rw [← e₁, hv₁ _ hA (by simp)]
    show Q (fA xA) = b
    rw [cA.tip, hQa])
  have hx₂ : fB ((G₂ q).re : ℝ) = Q (fA q) := by
    rw [← e₂]; exact hv₂ _ hq (by simp)
  have hUfA : ∀ z ∈ U, fA z ∈ H := fun z hz => hfAH (hUH hz)
  have hΦd : DifferentiableOn ℂ Φ U := cB.gdiff.comp (hψd.mono hUH) hUB
  have hΦm : MapsTo Φ U H := fun z hz => cB.gmaps (hUB hz)
  have hΦi : InjOn Φ U := fun z hz w hw h => by
    refine hinj hz hw ?_
    rw [← cB.right _ (hUB hz), ← cB.right _ (hUB hw)]
    exact congrArg fB h
  set ℓ : ℂ → ℝ := fun z => α (fA z) + θA z - θB (Φ z) with hℓ
  have hℓc : ContinuousOn ℓ U :=
    ((hα.1.comp (cA.diff.continuousOn.mono hUH) hUfA).add (cA.lift.1.mono hUH)).sub
      (cB.lift.1.comp hΦd.continuousOn hΦm)
  have hℓa : ∀ z ∈ U, ArgOf (ℓ z) (deriv Φ z) := by
    intro z hz
    have hUn := hUo.mem_nhds hz
    have h1 := (hΦd.differentiableAt hUn).hasDerivAt
    have h2 := (cB.diff.differentiableAt (isOpen_uh.mem_nhds (hΦm hz))).hasDerivAt
    have h3 := (hQd.differentiableAt (isOpen_uh.mem_nhds (hUfA z hz))).hasDerivAt
    have h4 := (cA.diff.differentiableAt (isOpen_uh.mem_nhds (hUH hz))).hasDerivAt
    have h5 : fB ∘ Φ =ᶠ[𝓝 z] Q ∘ fA := by
      filter_upwards [hUn] with w hw using cB.right _ (hUB hw)
    have h6 := ((h2.comp z h1).congr_of_eventuallyEq h5.symm).unique (h3.comp z h4)
    have h7 := cB.lift.2 _ (hΦm hz)
    have h8 : deriv Φ z = deriv Q (fA z) * deriv fA z * (deriv fB (Φ z))⁻¹ := by
      rw [← h6]; field_simp [h7.1]
    rw [h8]
    exact N25_6Fin.argOf_mul (N25_6Fin.argOf_mul (hα.2 _ (hUfA z hz)) (cA.lift.2 _ (hUH hz)))
      (N25_6Fin.argOf_inv h7)
  have hδr' : ball (xA : ℂ) δ₁ ∩ H ⊆ ball (xA : ℂ) r ∩ H := inter_subset_inter_left _ (ball_subset_ball hδr)
  have hδs' : ball (q : ℂ) δ₂ ∩ H ⊆ ball (q : ℂ) s ∩ H := inter_subset_inter_left _ (ball_subset_ball hδs)
  have im0 : ∀ {G : ℂ → ℂ} {p δ : ℝ}, 0 < δ → RH G p δ → (deriv G p).im = 0 := fun hδ h =>
    h.deriv.real _ (mem_ball_self hδ)
  have col₁ : Collar Φ G₁ xA δ₁ := ⟨hδ₁, hR₁.diff, fun z hz h => hu₁ z hz h, hR₁.real _ hA,
    im0 hδ₁ hR₁, hd₁ _ hA⟩
  have col₂ : Collar Φ G₂ q δ₂ := ⟨hδ₂, hR₂.diff, fun z hz h => hu₂ z hz h, hR₂.real _ hq,
    im0 hδ₂ hR₂, hd₂ _ hq⟩
  have hℓq : Tendsto ℓ (𝓝[H] (q : ℂ)) (𝓝 0) := by
    have h1 : Tendsto θB (𝓝[H] (((G₂ q).re : ℝ) : ℂ)) (𝓝 0) :=
      cB.flat _ (by rw [hx₂]; exact hw) (by rw [hx₂]; exact hunt)
    have h2 : Tendsto Φ (𝓝[H] (q : ℂ)) (𝓝[H] (((G₂ q).re : ℝ) : ℂ)) := by
      rw [← e₂]
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine (((hR₂.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hq)).tendsto).mono_left
          nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hq)] with z h3 h4
          using hu₂ z h4 h3
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hq)] with z h3 h4
          using hΦm (hsU (hδs' ⟨h4, h3⟩))
    have := (hα0.add hθ).sub (h1.comp h2)
    simpa using this
  have hturn : Tendsto ℓ (𝓝[H] (xA : ℂ)) (𝓝 0) :=
    turn hUo hUc hUH hΦd hΦi hΦm col₁ col₂ (hδr'.trans hrU) (hδs'.trans hsU) hℓc hℓa hℓq
      (by rw [hx₁]; exact hord _ hx₂)
  obtain ⟨Ψ, r', ρ, hr', hr'δ, hg⟩ := exists_germ hδ₁ hR₁ hl₁ hd₁
  rw [hx₁] at hg
  have h9 : ∀ᶠ z in 𝓝[H] (xA : ℂ), |ℓ z| < π := by
    have := hturn.abs
    rw [abs_zero] at this
    exact this.eventually (Iio_mem_nhds Real.pi_pos)
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhdsWithin_iff.1 h9
  refine ⟨G₁, Ψ, r', ρ, min η δ₁, hr', lt_min hη hδ₁, hg, fun z hz => ?_⟩
  have hz₁ : z ∈ ball (xA : ℂ) δ₁ := ball_subset_ball (min_le_right _ _) hz.1
  have hzi : 0 < z.im := hz.2
  have hzU : z ∈ U := hrU (hδr' ⟨hz₁, hz.2⟩)
  have h10 : |ℓ z| < π := hηs ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
  have h11 : G₁ z = Φ z := hu₁ z hz₁ hzi
  have h12 : deriv G₁ z = deriv Φ z := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds hz₁, isOpen_uh.mem_nhds hz.2] with w h h' using hu₁ w h h'
  refine ⟨hv₁ z hz₁ hzi.le, ?_⟩
  rw [h12, arg_of_argOf (hℓa z hzU) h10, h11]
  simp only [hℓ]
  ring

/-- **Transfer of a reading.** -/
theorem transfer_read (hM : Matched xA xB fA fB θA θB Q α) (hfA : MapsTo fA H H)
    {PA PB : ℂ → ℂ} {αA αB : ℂ → ℝ} (n : ℤ) (hP : ∀ z ∈ H, PA z = PB (Q z))
    (hαc : ∀ z ∈ H, αA z = αB (Q z) + α z + n * (2 * π)) {ε χ : ℝ} {h : HField} {β : Side → ℝ}
    (hε : 0 < ε) (hread : LocalRead (fun z => PB (fB z)) (fun z => αB (fB z) + θB z) xB ε χ h β) :
    ∃ ε' > 0, LocalRead (fun z => PA (fA z)) (fun z => αA (fA z) + θA z) xA ε' χ h
      (fun s => β s - χ * (n * (2 * π))) := by
  obtain ⟨G, Ψ, r, ρ, δ, hr, hδ, hg, hz⟩ := hM
  refine read_transfer hread hε hg hr hδ n (fun z hz' => ?_) fun z hz' => ?_
  · rw [(hz z hz').1, hP _ (hfA hz'.2)]
  · rw [(hz z hz').1, hαc _ (hfA hz'.2)]
    linarith [(hz z hz').2]

end IGBlueprint.Lib.N59_2Fin
