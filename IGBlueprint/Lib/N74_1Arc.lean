import IGBlueprint.Lib.N74_1Norm
import IGBlueprint.Lib.N74_1Prefix

/-!
# Node 74.1: the limit hull is an arc

For a simple proper curve `A` (from `pt 0` to `pole`) and a parameter `τ`, the prefix
`A.rep '' Iic τ` is an arc of the sphere. If its finite part `K₀ = pt ⁻¹' (A.rep '' Iic τ)` is
bounded and reaches outside `0`, then `0 < τ < 1`, `pt '' K₀` is a locally connected continuum,
`K₀` has empty interior, and the complement of `pt '' K₀` is connected (`arc_facts`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N74_1Arc

open IGBlueprint IGBlueprint.Lib.N74_1Ray

/-! ### Arcs in the plane -/

/-- The complement of an injective plane arc in the sphere is connected. -/
theorem unboundedComp_arc {g : ℝ → ℂ} (hc : ContinuousOn g (Icc 0 1)) (hi : InjOn g (Icc 0 1)) :
    unboundedComp (g '' Icc 0 1) = (pt '' (g '' Icc 0 1))ᶜ := by
  rw [unboundedComp]
  set A := g '' Icc 0 1 with hA
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨b, hb⟩ : (Aᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact NormedSpace.unbounded_univ ℝ ℂ (h ▸ hAc.isBounded)
  have hpre : IsPreconnected Aᶜ := by
    have : Aᶜ = connectedComponentIn Aᶜ b := by
      refine Subset.antisymm (fun z hz => mem_cc_of_arc hc hi hb hz) (connectedComponentIn_subset _ _)
    rw [this]
    exact isPreconnected_connectedComponentIn
  have hcompl : (pt '' A)ᶜ = insert pole (pt '' Aᶜ) := by
    ext y
    induction y using OnePoint.rec with
    | infty =>
      refine ⟨fun _ => Or.inl rfl, fun _ => ?_⟩
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    | coe z =>
      simp only [mem_compl_iff, mem_insert_iff, mem_image]
      constructor
      · intro h
        exact Or.inr ⟨z, fun hz => h ⟨z, hz, rfl⟩, rfl⟩
      · rintro (h | ⟨w, hw, hwz⟩) ⟨v, hv, hvz⟩
        · exact OnePoint.coe_ne_infty z h
        · have : w = v := OnePoint.coe_injective (hwz.trans hvz.symm)
          exact hw (this ▸ hv)
  have hpole : pole ∈ closure (pt '' Aᶜ) := by
    refine mem_closure_of_tendsto tendsto_pt_cobounded ?_
    filter_upwards [show Aᶜ ∈ Bornology.cobounded ℂ from hAc.isBounded] with z hz
    exact mem_image_of_mem pt hz
  have hP : IsPreconnected (pt '' A)ᶜ := by
    rw [hcompl]
    refine (hpre.image pt OnePoint.continuous_coe.continuousOn).subset_closure
      (subset_insert _ _) (insert_subset hpole subset_closure)
  exact hP.connectedComponentIn (by rw [hcompl]; exact mem_insert _ _)

/-! ### Prefixes of a raw curve -/

section Prefix

variable (a : RawCurve) (τ : unitInterval)

/-- The prefix up to `τ`, reparametrized by `unitInterval`. -/
def γ (σ : unitInterval) : Sph := a ⟨σ * τ, unitInterval.mul_mem σ.2 τ.2⟩

theorem continuous_γ : Continuous (γ a τ) :=
  a.continuous.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)

variable {a τ}

theorem range_γ (hτ : (0 : ℝ) < τ) : range (γ a τ) = a '' Iic τ := by
  ext y
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨_, ?_, rfl⟩
    show (σ : ℝ) * τ ≤ τ
    nlinarith [σ.2.2, τ.2.1]
  · rintro ⟨u, hu, rfl⟩
    have hu' : (u : ℝ) ≤ τ := hu
    refine ⟨⟨u / τ, div_nonneg u.2.1 hτ.le, (div_le_one hτ).2 hu'⟩, ?_⟩
    show a _ = a u
    congr 1
    apply Subtype.ext
    show (u : ℝ) / τ * τ = u
    field_simp

theorem injective_γ (ha : Function.Injective a) (hτ : (0 : ℝ) < τ) :
    Function.Injective (γ a τ) := by
  intro σ σ' h
  have := congrArg Subtype.val (ha h)
  exact Subtype.ext (mul_right_cancel₀ hτ.ne' this)

theorem locallyConnectedSpace_prefix (ha : Function.Injective a) (hτ : (0 : ℝ) < τ) :
    LocallyConnectedSpace (a '' Iic τ) := by
  have hemb := (continuous_γ a τ).isClosedEmbedding (injective_γ ha hτ)
  have h := hemb.isEmbedding.toHomeomorph
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have := h.symm.locallyConnectedSpace
  rw [range_γ hτ] at this
  exact this

end Prefix

/-! ### The limit hull -/

theorem value_injOn' : InjOn value ({pole}ᶜ : Set Sph) := by
  intro x hx y hy h
  rw [← N17_2Chart.pt_value hx, ← N17_2Chart.pt_value hy, h]

theorem continuousAt_value' {x : Sph} (hx : x ≠ pole) : ContinuousAt value x := by
  rw [← N17_2Chart.pt_value hx]
  show ContinuousAt value ((value x : OnePoint ℂ))
  rw [OnePoint.continuousAt_coe]
  exact continuousAt_id

section Limit

variable {a : RawCurve} (ha : Function.Injective a) (ha0 : a 0 = pt 0) (ha1 : a 1 = pole)
  {τ : unitInterval}
include ha ha1

theorem ne_pole {u : unitInterval} (hu : u ≠ 1) : a u ≠ pole := fun h =>
  hu (ha (h.trans ha1.symm))

/-- A bounded finite part forces `τ < 1`. -/
theorem lt_one {R : ℝ} (hR : pt ⁻¹' (a '' Iic τ) ⊆ closedBall 0 R) : (τ : ℝ) < 1 := by
  by_contra h1
  push Not at h1
  have hτ1 : τ = 1 := Subtype.ext (le_antisymm τ.2.2 h1)
  have hC : IsClosed (a ⁻¹' (pt '' closedBall (0 : ℂ) R)) :=
    (OnePoint.isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).preimage
      a.continuous
  set u : ℕ → unitInterval := fun n =>
    ⟨1 - 1 / ((n : ℝ) + 2), by
      constructor
      · have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      · have : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
        linarith⟩ with hu
  have hlim : Tendsto u atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    show Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h' : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine h.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h'
    rw [sub_zero] at h2
    exact h2
  have hmem : ∀ n, u n ∈ a ⁻¹' (pt '' closedBall (0 : ℂ) R) := fun n => by
    have hn : u n ≠ 1 := fun h => by
      have h' : (1 : ℝ) - 1 / ((n : ℝ) + 2) = 1 := congrArg Subtype.val h
      have : 1 / ((n : ℝ) + 2) = 0 := by linarith
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hp := ne_pole ha ha1 hn
    refine ⟨value (a (u n)), hR ?_, N17_2Chart.pt_value hp⟩
    show pt (value (a (u n))) ∈ a '' Iic τ
    rw [N17_2Chart.pt_value hp, hτ1]
    exact mem_image_of_mem _ (mem_Iic.2 (u n).2.2)
  have := hC.mem_of_tendsto hlim (Eventually.of_forall hmem)
  obtain ⟨z, -, hz⟩ := this
  rw [ha1] at hz
  exact OnePoint.coe_ne_infty z hz

/-- The plane arc `σ ↦ value (γ a τ σ)`. -/
def arc (a : RawCurve) (τ : unitInterval) (σ : ℝ) : ℂ :=
  value (γ a τ (Set.projIcc 0 1 zero_le_one σ))

theorem γ_ne_pole (hτ1 : (τ : ℝ) < 1) (σ : unitInterval) : γ a τ σ ≠ pole := by
  refine ne_pole ha ha1 fun h => ?_
  have := congrArg Subtype.val h
  have h2 : (σ : ℝ) * τ < 1 := by nlinarith [σ.2.2, σ.2.1, τ.2.1]
  exact absurd this (by show (σ : ℝ) * τ ≠ 1; linarith)

theorem continuousOn_arc (hτ1 : (τ : ℝ) < 1) : ContinuousOn (arc a τ) (Icc 0 1) := by
  intro σ _
  refine ContinuousAt.continuousWithinAt ?_
  exact ContinuousAt.comp (g := value)
    (f := fun σ => γ a τ (Set.projIcc 0 1 zero_le_one σ))
    (continuousAt_value' (γ_ne_pole ha ha1 hτ1 _))
    ((continuous_γ a τ).comp continuous_projIcc).continuousAt

theorem injOn_arc (hτ0 : (0 : ℝ) < τ) (hτ1 : (τ : ℝ) < 1) : InjOn (arc a τ) (Icc 0 1) := by
  intro σ hσ σ' hσ' h
  have h1 := value_injOn' (γ_ne_pole ha ha1 hτ1 _) (γ_ne_pole ha ha1 hτ1 _) h
  have h2 := injective_γ ha hτ0 h1
  rw [Set.projIcc_of_mem _ hσ, Set.projIcc_of_mem _ hσ'] at h2
  exact congrArg Subtype.val h2

theorem image_arc (hτ0 : (0 : ℝ) < τ) (hτ1 : (τ : ℝ) < 1) :
    arc a τ '' Icc 0 1 = pt ⁻¹' (a '' Iic τ) := by
  ext z
  constructor
  · rintro ⟨σ, -, rfl⟩
    show pt (value (γ a τ (Set.projIcc 0 1 zero_le_one σ))) ∈ a '' Iic τ
    rw [N17_2Chart.pt_value (γ_ne_pole ha ha1 hτ1 _), ← range_γ hτ0]
    exact mem_range_self _
  · intro hz
    have hz' : pt z ∈ range (γ a τ) := by rw [range_γ hτ0]; exact hz
    obtain ⟨σ, hσ⟩ := hz'
    refine ⟨σ, σ.2, ?_⟩
    show value (γ a τ (Set.projIcc 0 1 zero_le_one σ)) = z
    rw [Set.projIcc_val, hσ]
    rfl

theorem pt_image_eq (hτ1 : (τ : ℝ) < 1) : pt '' (pt ⁻¹' (a '' Iic τ)) = a '' Iic τ := by
  refine image_preimage_eq_of_subset ?_
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨value (a u), N17_2Chart.pt_value (ne_pole ha ha1 fun h => ?_)⟩
  have : (u : ℝ) ≤ τ := hu
  rw [h] at this
  exact absurd this (by show ¬ (1 : ℝ) ≤ τ; linarith)

include ha0 in
/-- **The limit hull is an arc.** -/
theorem arc_facts {R : ℝ} (hR : pt ⁻¹' (a '' Iic τ) ⊆ closedBall 0 R)
    (hfar : ∃ z ∈ pt ⁻¹' (a '' Iic τ), z ≠ 0) :
    IsCompact (pt '' (pt ⁻¹' (a '' Iic τ))) ∧ IsConnected (pt '' (pt ⁻¹' (a '' Iic τ))) ∧
      (pt '' (pt ⁻¹' (a '' Iic τ))).Nontrivial ∧
      LocallyConnectedSpace (pt '' (pt ⁻¹' (a '' Iic τ))) ∧
      interior (pt ⁻¹' (a '' Iic τ)) = ∅ ∧
      unboundedComp (pt ⁻¹' (a '' Iic τ)) = (pt '' (pt ⁻¹' (a '' Iic τ)))ᶜ := by
  have hτ1 := lt_one ha ha1 hR
  have hτ0 : (0 : ℝ) < τ := by
    rcases (τ.2.1 : (0 : ℝ) ≤ τ).eq_or_lt with h | h
    · exfalso
      obtain ⟨z, ⟨u, hu, hzu⟩, hz0⟩ := hfar
      have hu' : (u : ℝ) ≤ τ := hu
      have hu0 : u = 0 := Subtype.ext (show (u : ℝ) = 0 from le_antisymm (by linarith) u.2.1)
      rw [hu0, ha0] at hzu
      exact hz0 (OnePoint.coe_injective hzu).symm
    · exact h
  have hP := pt_image_eq ha ha1 hτ1
  have hc := continuousOn_arc ha ha1 hτ1
  have hi := injOn_arc ha ha1 hτ0 hτ1
  have himg := image_arc ha ha1 hτ0 hτ1
  rw [hP]
  refine ⟨?_, ?_, ?_, locallyConnectedSpace_prefix ha hτ0, ?_, ?_⟩
  · rw [← range_γ hτ0]; exact isCompact_range (continuous_γ a τ)
  · rw [← range_γ hτ0]; exact isConnected_range (continuous_γ a τ)
  · rw [← range_γ hτ0]
    exact ⟨γ a τ 0, mem_range_self _, γ a τ 1, mem_range_self _,
      fun h => zero_ne_one (congrArg Subtype.val (injective_γ ha hτ0 h))⟩
  · rw [← himg]
    exact N74_1Kernel.interior_arc_eq_empty hc hi
  · rw [← himg, unboundedComp_arc hc hi, himg, hP]

end Limit

/-! ### Interior limit of the exterior maps at cut `0` -/

/-- **Interior limit.** For simple transient rays whose paths converge in `fd` to a simple proper
curve `A`, along a subsequence the exterior maps at cut `0` converge locally uniformly on `D` (in
the reciprocal chart) to the normalized exterior map, of log capacity `0`, of an arc `K₀ ∋ 0`. -/
theorem kernel_limit {e : ℕ → PlaneRay} (hg : ∀ k, (e k).generated)
    (ht : ∀ k, Tendsto (e k).η atTop (Bornology.cobounded ℂ)) (hs : ∀ k, (e k).path.Simple)
    {A : Curve} (hAp : A ∈ properCurves) (hAs : A.Simple)
    (hA : Tendsto (fun k => (e k).path.fd A) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ : unitInterval, ∃ F₀ : SphereMap,
      reciprocalDisk (pt ⁻¹' (A.rep '' Iic τ)) 0 F₀ ∧
      unboundedComp (pt ⁻¹' (A.rep '' Iic τ)) = (pt '' (pt ⁻¹' (A.rep '' Iic τ)))ᶜ ∧
      TendstoLocallyUniformlyOn (fun k => recip ((e (φ k)).inv 0)) (recip F₀) atTop D := by
  obtain ⟨τ, φ, hφ, hup, hlow, h00, hcpt, z₁, hz₁, hz₁n⟩ :=
    N74_1Prefix.trace_limit hg ht hs hA
  set a := A.rep with hadef
  have ha : Function.Injective a := by
    intro u v h
    have h' : A.run u = A.run v := by rw [N17_2Chart.run_coe, N17_2Chart.run_coe]; exact h
    exact Subtype.ext (hAs u.2 v.2 h')
  have ha0 : a 0 = pt 0 := by
    have := hAp.1
    rw [Curve.start, show ((0 : ℝ)) = ((0 : unitInterval) : ℝ) from rfl,
      N17_2Chart.run_coe] at this
    exact this
  have ha1 : a 1 = pole := by
    have := hAp.2.1
    rw [Curve.finish, show ((1 : ℝ)) = ((1 : unitInterval) : ℝ) from rfl,
      N17_2Chart.run_coe] at this
    exact this
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall 0
  have hz₁0 : z₁ ≠ 0 := fun h => by rw [h, norm_zero] at hz₁n; linarith
  obtain ⟨hKc, hKconn, hKn, hKl, -, hU₀⟩ := arc_facts ha ha0 ha1 hR ⟨z₁, hz₁, hz₁0⟩
  obtain ⟨s₀, F₀, hF₀, -⟩ := N74_1Norm.exists_reciprocalDisk_of h00 hKc hKconn hKn hKl
  set c := QuantumZipper.CA.Koebe.koebeCovConst
  have hT := N74_1Kernel.recip_tendsto (K := fun k => (e (φ k)).trace 0) (s := fun _ => 0)
    (F := fun k => (e (φ k)).inv 0)
    (fun k => (N74_1Scale.inv_spec (hg _) 0).1) hF₀ (fun k => zero_mem_trace _ 0) h00 hcpt
    (fun k => N74_1Kernel.unboundedComp_trace (hg _) (ht _) (hs _) 0) hU₀
    (fun k => (N74_1Kernel.isCompact_trace (hg _) 0).isClosed)
    (fun k => N74_1Kernel.interior_trace (hg _) (ht _) (hs _) 0)
    (fun k => by
      obtain ⟨z, hz, hzn⟩ := N74_1Kernel.exists_far (hg (φ k)) (ht _) (hs _) 0
      refine ⟨z, hz, fun h => ?_⟩
      rw [h, norm_zero, Real.exp_zero] at hzn
      linarith)
    ⟨z₁, hz₁, hz₁0⟩
    ⟨Real.exp 0 / c, div_pos (Real.exp_pos 0) QuantumZipper.CA.Koebe.koebeCovConst_pos,
      fun k => N74_1Kernel.trace_subset (hg _) (ht _) (hs _) 0⟩
    hup hlow
  have hs₀ : s₀ = 0 := tendsto_nhds_unique hT.2 tendsto_const_nhds
  rw [hs₀] at hF₀
  exact ⟨φ, hφ, τ, F₀, hF₀, hU₀, hT.1⟩

end IGBlueprint.Lib.N74_1Arc
