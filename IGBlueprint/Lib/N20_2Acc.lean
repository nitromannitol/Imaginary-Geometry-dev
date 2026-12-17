import IGBlueprint.Lib.N20_2
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N74_1Full
import IGBlueprint.Lib.N76_11

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

/-! # Node 20.2: one active access at the first landing (IG.tex 8694-8696)

"Deleting `p` leaves the trace and original circle joined at launch, hence there is one active
access." At the first time `τ` at which the tip reaches a point `p` of the unit circle, the closed
inverse `radialInv W τ` takes the value `p` only at the driver point `cis (W τ)`
(`access_of_firstHit`).

Proof: on the sphere, let `F` be the exterior of the disc together with the trace `K` up to `τ`.
The domain at `τ` is the component of `Fᶜ = D \ K` through `0`, and the closed inverse is an
extended uniformization of it. The set `F \ {p}` is connected: the exterior minus a point of the
circle is connected (`isPreconnected_exterior_diff`), the trace before `τ` is connected and
starts on the circle at the launch point `cis (W 0) ≠ p`. So `p` has at most one access
(`SectorSeparation.accesses_le`), and the driver point is one.

Combined with `lowSep_path` this gives the low-case separation from landing, continuity of the
tip and screening (`lowSep_of_hit`). -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib

/-! ### Connectedness -/

theorem componentsOf_eq_singleton {X : Type} [TopologicalSpace X] {A : Set X}
    (hA : IsConnected A) : componentsOf A = {A} := by
  ext U
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hA.isPreconnected.connectedComponentIn hz
  · rintro rfl
    obtain ⟨z, hz⟩ := hA.nonempty
    exact ⟨z, hz, (hA.isPreconnected.connectedComponentIn hz).symm⟩

/-- The closed exterior of the unit disc minus a point of the circle is connected. -/
theorem isPreconnected_compl_D_diff {p : ℂ} (hp : ‖p‖ = 1) : IsPreconnected (Dᶜ \ {p}) := by
  have hmem : ∀ z : ℂ, z ∈ Dᶜ \ {p} ↔ 1 ≤ ‖z‖ ∧ z ≠ p := by
    intro z
    simp [D, mem_ball, dist_zero_right, not_lt]
  have hS : sphere (0 : ℂ) 2 ⊆ Dᶜ \ {p} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine (hmem z).2 ⟨by rw [hz]; norm_num, fun h => ?_⟩
    rw [h, hp] at hz; norm_num at hz
  have hSc : IsPreconnected (sphere (0 : ℂ) 2) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 (by norm_num)).2
  refine isPreconnected_of_forall (2 : ℂ) fun y hy => ?_
  obtain ⟨hy1, hyp⟩ := (hmem y).1 hy
  have hy0 : 0 < ‖y‖ := by linarith
  set k : ℝ := 2 / ‖y‖ with hk
  have hky : ‖k • y‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hk, div_mul_cancel₀ _ hy0.ne']
  refine ⟨segment ℝ y (k • y) ∪ sphere 0 2, union_subset ?_ hS, Or.inr (by simp),
    Or.inl (left_mem_segment _ _ _),
    (convex_segment _ _).isPreconnected.union (k • y) (right_mem_segment _ _ _)
      (by rw [mem_sphere_zero_iff_norm]; exact hky) hSc⟩
  rw [segment_eq_image]
  rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
  have he : (1 - θ) • y + θ • (k • y) = ((1 - θ) + θ * k) • y := by
    rw [smul_smul, ← add_smul]
  have hc : 0 ≤ (1 - θ) + θ * k := by positivity
  have hn : ‖(1 - θ) • y + θ • (k • y)‖ = (1 - θ) * ‖y‖ + 2 * θ := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, add_mul, mul_assoc, hk,
      div_mul_cancel₀ _ hy0.ne']; ring
  refine (hmem _).2 ⟨?_, fun h => ?_⟩
  · rw [hn]; nlinarith
  · beta_reduce at h
    have h1 : (1 - θ) * ‖y‖ + 2 * θ = 1 := by rw [← hn, h, hp]
    have hθ : θ = 0 := by nlinarith
    apply hyp
    rw [← h, hθ]; simp

/-- The exterior of the disc on the sphere, minus a point of the circle, is connected. -/
theorem isPreconnected_exterior_diff {p : ℂ} (hp : ‖p‖ = 1) :
    IsPreconnected ((pt '' D)ᶜ \ {pt p}) := by
  have h1 : IsPreconnected (pt '' (Dᶜ \ {p})) :=
    (isPreconnected_compl_D_diff hp).image _ OnePoint.continuous_coe.continuousOn
  refine h1.subset_closure ?_ ?_
  · rintro _ ⟨z, ⟨hz, hzp⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, he⟩
      exact hz (SphereRiemann.pt_injective he ▸ hy)
    · intro h
      exact hzp (SphereRiemann.pt_injective h)
  · intro x ⟨hxD, hxp⟩
    induction x using OnePoint.rec with
    | infty =>
      have h := N74_1Full.pole_mem_closure (isCompact_closedBall (0 : ℂ) 1)
      have hsub : (closedBall (0 : ℂ) 1)ᶜ ⊆ Dᶜ \ {p} := by
        intro z hz
        refine ⟨fun hzD => hz (ball_subset_closedBall hzD), fun hzp => hz ?_⟩
        rw [mem_singleton_iff.1 hzp, mem_closedBall_zero_iff, hp]
      exact closure_mono (image_mono hsub) h
    | coe z =>
      refine subset_closure ⟨z, ⟨fun hz => hxD ⟨z, hz, rfl⟩, fun hz => hxp ?_⟩, rfl⟩
      rw [mem_singleton_iff.1 hz]; rfl

/-! ### The sphere picture of the closed inverse -/

theorem compl_exterior_union {K : Set ℂ} :
    ((pt '' D)ᶜ ∪ pt '' K)ᶜ = pt '' (D \ K) := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    simp only [compl_union, compl_compl, mem_inter_iff, mem_compl_iff, mem_image]
    constructor
    · rintro ⟨⟨z, -, hz⟩, -⟩; exact absurd hz (SphereRiemann.pt_ne_pole z)
    · rintro ⟨z, -, hz⟩; exact absurd hz (SphereRiemann.pt_ne_pole z)
  | coe z =>
    have hinj := SphereRiemann.pt_injective
    simp only [compl_union, compl_compl, mem_inter_iff, mem_compl_iff]
    change pt z ∈ pt '' D ∧ pt z ∉ pt '' K ↔ pt z ∈ pt '' (D \ K)
    rw [hinj.mem_set_image, hinj.mem_set_image, hinj.mem_set_image]
    rfl

theorem bijOn_lift {F : ℂ → ℂ} {A B : Set ℂ} (h : BijOn F A B) :
    BijOn (N76.lift F) (pt '' A) (pt '' B) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨F z, h.mapsTo hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
    rw [N76.lift_pt, N76.lift_pt] at he
    rw [h.injOn hz hz' (SphereRiemann.pt_injective he)]
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := h.surjOn hw
    exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩

theorem closure_D_eq : closure D = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero

variable {W : Angle}

/-- **At most one access.** Let `K` be a closed set such that the domain at `τ` is the component of
`D \ K` through `0`. If `p ∈ K` is on the circle and `K \ {p}` is connected and meets the
exterior, then the closed inverse takes the value `p` at most once on the closed disc. -/
theorem eq_of_radialInv_eq {τ : ℝ≥0} (hg : diskGenerated W τ) {K : Set ℂ} (hK : IsClosed K)
    (hU : radialDomain W τ = connectedComponentIn (D \ K) 0) {p : ℂ} (hpK : p ∈ K)
    (hp1 : ‖p‖ = 1) (hconn : IsPreconnected (K \ {p})) (hout : ∃ z ∈ K \ {p}, z ∉ D)
    {ζ₁ ζ₂ : ℂ} (h1 : ζ₁ ∈ closure D) (h2 : ζ₂ ∈ closure D) (hf1 : radialInv W τ ζ₁ = p)
    (hf2 : radialInv W τ ζ₂ = p) : ζ₁ = ζ₂ := by
  obtain ⟨hcont, hdiff, hbij, -, -, -⟩ := hg
  set f := radialInv W τ with hf
  set U := radialDomain W τ with hUdef
  have hUsub : U ⊆ D \ K := by rw [hU]; exact connectedComponentIn_subset _ _
  -- the preimages lie on the circle
  have hcirc : ∀ ζ ∈ closure D, f ζ = p → ζ ∈ circle := by
    intro ζ hζ hfζ
    rw [closure_D_eq, mem_closedBall_zero_iff] at hζ
    rcases hζ.lt_or_eq with h | h
    · exfalso
      have hm := hUsub (hbij.mapsTo (show ζ ∈ D from mem_ball_zero_iff.2 h))
      rw [hfζ] at hm
      exact hm.2 hpK
    · exact mem_sphere_zero_iff_norm.2 h
  -- the sphere data
  set F : Set Sph := (pt '' D)ᶜ ∪ pt '' K with hFdef
  have hFc : Fᶜ = pt '' (D \ K) := compl_exterior_union
  have hDKo : IsOpen (D \ K) := isOpen_ball.sdiff hK
  have hFclosed : IsClosed F := by
    rw [← isOpen_compl_iff, hFc]; exact OnePoint.isOpenMap_coe _ hDKo
  have hpoleF : pole ∈ F := Or.inl fun ⟨z, _, hz⟩ => SphereRiemann.pt_ne_pole z hz
  have hUo : IsOpen U := by rw [hU]; exact hDKo.connectedComponentIn
  have hUc : IsConnected U := by
    rw [← hbij.image_eq]
    exact (isConnected_ball (by norm_num : (0 : ℝ) < 1)).image _
      (hcont.mono subset_closure)
  have h0DK : (0 : ℂ) ∈ D \ K :=
    connectedComponentIn_nonempty_iff.1 (hU ▸ hUc.nonempty)
  have hU0 : (0 : ℂ) ∈ U := by rw [hU]; exact mem_connectedComponentIn h0DK
  have hcomp : IsComp Fᶜ (pt '' U) := by
    refine ⟨pt 0, hFc ▸ ⟨0, hUsub hU0, rfl⟩, ?_⟩
    have hpole : pole ∉ connectedComponentIn Fᶜ (pt 0) := fun h =>
      connectedComponentIn_subset _ _ h hpoleF
    have hpre := SphereRiemann.preimage_pt_connectedComponentIn hpole
    have hpre' : pt ⁻¹' Fᶜ = D \ K := by
      rw [hFc]; exact SphereRiemann.pt_injective.preimage_image _
    rw [hpre', ← hU] at hpre
    rw [← hpre, image_preimage_eq_of_subset]
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx hpole
    | coe z => exact ⟨z, rfl⟩
  have hext : Extended (N76.lift f) disc (pt '' U) := by
    have hcl : ContinuousOn (N76.lift f) (closure disc) := by
      rw [N76.closure_disc, ← closure_D_eq]; exact N76.lift_contOn hcont
    refine ⟨⟨SphereRiemann.isRegion_disc, ⟨OnePoint.isOpenMap_coe _ hUo,
      hUc.image _ OnePoint.continuous_coe.continuousOn⟩, bijOn_lift hbij,
      hcl.mono subset_closure, fun z hz _ => ?_⟩, hcl⟩
    rw [N76.localCoord_lift]
    have hzD : z ∈ D := by
      obtain ⟨y, hy, he⟩ := hz; rwa [← SphereRiemann.pt_injective he]
    exact hdiff.differentiableAt (isOpen_ball.mem_nhds hzD)
  -- `F \ {p}` is connected
  have hFp : IsConnected (F \ {pt p}) := by
    refine ⟨⟨pole, hpoleF, fun h => SphereRiemann.pt_ne_pole p (mem_singleton_iff.1 h).symm⟩, ?_⟩
    obtain ⟨z, hzK, hzD⟩ := hout
    have heq : F \ {pt p} = ((pt '' D)ᶜ \ {pt p}) ∪ pt '' (K \ {p}) := by
      rw [hFdef, union_sdiff_distrib, image_diff SphereRiemann.pt_injective, image_singleton]
    rw [heq]
    refine (isPreconnected_exterior_diff hp1).union (pt z) ⟨fun ⟨y, hy, he⟩ => hzD ?_, ?_⟩
      ⟨z, hzK, rfl⟩ (hconn.image _ OnePoint.continuous_coe.continuousOn)
    · rwa [← SphereRiemann.pt_injective he]
    · exact fun h => hzK.2 (SphereRiemann.pt_injective (mem_singleton_iff.1 h))
  have hle := SectorSeparation.accesses_le hFclosed hcomp hext (pt p)
    (by rw [componentsOf_eq_singleton hFp]; exact finite_singleton _)
  rw [componentsOf_eq_singleton hFp, encard_singleton] at hle
  have hacc : ∀ ζ ∈ closure D, f ζ = p → pt ζ ∈ accesses (N76.lift f) (pt p) := fun ζ hζ hfζ =>
    ⟨⟨ζ, hcirc ζ hζ hfζ, rfl⟩, by rw [N76.lift_pt, hfζ]⟩
  exact SphereRiemann.pt_injective
    (encard_le_one_iff.1 hle _ _ (hacc ζ₁ h1 hf1) (hacc ζ₂ h2 hf2))

/-- At time `0` the closed inverse is the identity on the closed disc. -/
theorem radialInv_time_zero (hg : diskGenerated W 0) {ζ : ℂ} (hζ : ζ ∈ closure D) :
    radialInv W 0 ζ = ζ := by
  obtain ⟨hcont, -, hbij, hinv, -, -⟩ := hg
  have hD : EqOn (radialInv W 0) id D := by
    intro y hy
    have h1 := hinv.1 hy
    have hm : radialInv W 0 y ∈ radialDomain W 0 := hbij.mapsTo hy
    obtain ⟨s, hs⟩ := hm
    have h2 : radialMap W 0 (radialInv W 0 y) = radialInv W 0 y := by
      unfold radialMap
      exact (Classical.epsilon_spec (p := DiskSol W 0 (radialInv W 0 y)) ⟨s, hs⟩).1
    rw [← h2]; exact h1
  exact hD.of_subset_closure hcont continuousOn_id subset_closure subset_rfl hζ

theorem radialTip_time_zero (hg : diskGenerated W 0) : radialTip W 0 = cis (W 0) :=
  radialInv_time_zero hg (by
    rw [closure_D_eq, mem_closedBall_zero_iff]; exact (N74_1Full.norm_cis' _).le)

/-- **One active access at the first landing** (IG.tex 8694-8696). -/
theorem access_of_firstHit {τ : ℝ≥0} (hg0 : diskGenerated W 0) (hg : diskGenerated W τ)
    (hc : ContinuousOn (radialTip W) (Icc 0 τ))
    (hfirst : ∀ t < τ, radialTip W t ≠ radialTip W τ) (hp1 : ‖radialTip W τ‖ = 1)
    (h0 : cis (W 0) ≠ radialTip W τ) :
    ∀ ζ ∈ closure D, radialInv W τ ζ = radialTip W τ → ζ = cis (W τ) := by
  set p := radialTip W τ with hp
  set K := radialTip W '' Icc 0 τ with hKdef
  have hτ : 0 < τ := by
    rcases (show (0 : ℝ≥0) ≤ τ from zero_le).lt_or_eq with h | h
    · exact h
    · exfalso; apply h0; rw [hp, ← h, radialTip_time_zero hg0]
  have hKd : K \ {p} = radialTip W '' Ico 0 τ := by
    ext z
    constructor
    · rintro ⟨⟨t, ⟨ht0, htτ⟩, rfl⟩, hz⟩
      refine ⟨t, ⟨ht0, htτ.lt_of_ne fun h => hz ?_⟩, rfl⟩
      rw [h]; rfl
    · rintro ⟨t, ⟨ht0, htτ⟩, rfl⟩
      exact ⟨⟨t, ⟨ht0, htτ.le⟩, rfl⟩, hfirst t htτ⟩
  have hcd : cis (W τ) ∈ closure D := by
    rw [closure_D_eq, mem_closedBall_zero_iff]; exact (N74_1Full.norm_cis' _).le
  intro ζ hζ hfζ
  refine eq_of_radialInv_eq hg (isCompact_Icc.image_of_continuousOn hc).isClosed hg.2.2.2.2.2
    ⟨τ, ⟨zero_le, le_rfl⟩, rfl⟩ hp1 ?_ ?_ hζ hcd hfζ rfl
  · rw [hKd]; exact isPreconnected_Ico.image _ (hc.mono Ico_subset_Icc_self)
  · refine ⟨radialTip W 0, by rw [hKd]; exact ⟨0, ⟨le_rfl, hτ⟩, rfl⟩, ?_⟩
    rw [radialTip_time_zero hg0]
    intro h
    have := mem_ball_zero_iff.1 h
    rw [N74_1Full.norm_cis'] at this
    exact lt_irrefl _ this

open IGBlueprint.Lib.RadSew in
/-- **The low case, path by path, from the first landing.** If the tip is continuous and reaches
the point `p` of the circle (not the launch point), then at the first landing time there is one
active access (`access_of_firstHit`), and screening after the restart separates `p` from a later
target closure (`lowSep_path`). -/
theorem lowSep_of_hit (hW : Continuous W) (hg : ∀ t, diskGenerated W t)
    (hc : Continuous (radialTip W)) {p : ℂ} (hp1 : ‖p‖ = 1) (h0 : cis (W 0) ≠ p)
    (hhit : ∃ t, radialTip W t = p)
    (hscr : ∀ τ : ℝ≥0, radialTip W τ = p → (∀ t < τ, radialTip W t ≠ p) →
      ∃ u : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
        Disjoint (closure (radialDomain (shiftW W τ) u)) (ball (cis (W τ)) ε)) :
    ∃ t : ℝ≥0, p ∉ closure (radialDomain W t) := by
  set S := radialTip W ⁻¹' {p} with hS
  have hSc : IsClosed S := isClosed_singleton.preimage hc
  have hSn : S.Nonempty := hhit
  set τ := sInf S with hτ
  have hτS : radialTip W τ = p := hSc.csInf_mem hSn (OrderBot.bddBelow S)
  have hfirst : ∀ t < τ, radialTip W t ≠ p := fun t ht h =>
    notMem_of_lt_csInf ht (OrderBot.bddBelow S) h
  refine lowSep_path hW (hg τ) hτS ?_ (hscr τ hτS hfirst)
  refine access_of_firstHit (hg 0) (hg τ) hc.continuousOn (fun t ht => ?_) (hτS ▸ hp1)
    (hτS ▸ h0)
  rw [hτS]; exact hfirst t ht

open IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw in
/-- The driver is continuous and starts at `w`, almost surely. -/
theorem ae_W_zero {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, Continuous r.W ∧ r.W 0 = w := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  haveI := hP
  unfold OneRadial
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
  have hnull := measure_compl_Gd (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0
    RadTransfer.continuous_canonBM0 hρ hx
  have hae : ∀ᵐ f ∂P, f ∈ Gd q ρ μ π RadTransfer.canonBM0 P := by
    rw [ae_iff]; exact hnull
  filter_upwards [hae] with f hf
  refine ⟨(continuous_radProc RadTransfer.continuous_canonBM0 hρ f).1, ?_⟩
  have hgg := goodGap_of_mem (P := P) (μ := μ) RadTransfer.continuous_canonBM0 hρ hf
  have hG0 := goodGap_zero hgg (RadTransfer.canonBM0_zero f)
  rw [radProc_of_mem hf]
  simp only [build, cotInt_zero, hG0]
  ring

theorem norm_cis_add_pi (w : ℝ) : ‖cis (w + π)‖ = 1 := N74_1Full.norm_cis' _

theorem cis_ne_cis_add_pi (w : ℝ) : cis w ≠ cis (w + π) := by
  intro h
  have h2 : cis (w + π) = -cis w := by
    unfold cis
    rw [show ((w + π : ℝ) : ℂ) * Complex.I = (w : ℂ) * Complex.I + π * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [h2] at h
  have h3 : cis w = 0 := by linear_combination h / 2
  exact absurd h3 (by unfold cis; exact Complex.exp_ne_zero _)

open IGBlueprint.Lib.RadSew in
/-- **The low-case separation from landing and screening** (IG.tex 8690-8701). -/
theorem lowSep_of_landing {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hL : ∀ᵐ r ∂OneRadial q ρ μ w π, ∃ t, r.tip t = cis (w + π))
    (hS : ∀ᵐ r ∂OneRadial q ρ μ w π, ∀ τ : ℝ≥0, r.tip τ = cis (w + π) →
      (∀ t < τ, r.tip t ≠ cis (w + π)) → ∃ u : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
        Disjoint (closure (radialDomain (shiftW r.W τ) u)) (ball (cis (r.W τ)) ε)) :
    LowSep q ρ μ w := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hv := ChartInst.ae_valid_radial (μ := μ) (w := w) hq hρ hx
  unfold OneRadial at hv
  filter_upwards [hv, ae_W_zero (μ := μ) (w := w) hq hρ, hL, hS] with r hr ⟨hW, hW0⟩ hl hs
  have hg : ∀ t, diskGenerated r.W t := fun t => hr.2.2 t (by rw [hr.1]; exact ENNReal.coe_lt_top)
  have htc : Continuous r.tip := by
    have h := hr.2.1
    rw [hr.1] at h
    have hu : {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤} = univ := by
      ext t
      simp
    rw [hu] at h
    exact continuousOn_univ.1 h
  exact lowSep_of_hit hW hg htc (norm_cis_add_pi w) (by rw [hW0]; exact cis_ne_cis_add_pi w)
    hl hs

open IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.LbHit in
/-- **The first endpoint time is finite** below the avoidance weight (IG.tex 8686-8692): almost
surely the gap reaches `0`, i.e. the force point meets the driver. -/
theorem ae_gap_hits_zero {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hav : ρ < avoid q) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∃ t, r.oneGap t = 0 := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  haveI := hP
  unfold OneRadial
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
  have hH := lbHyp (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0
    RadTransfer.continuous_canonBM0 RadTransfer.canonBM0_zero hρ hx
  have hnull := measure_compl_Gd (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0
    RadTransfer.continuous_canonBM0 hρ hx
  have hae : ∀ᵐ f ∂P, f ∈ Gd q ρ μ π RadTransfer.canonBM0 P := by
    rw [ae_iff]; exact hnull
  have hhit := hH.ae_hit (μ := μ) hq rfl (by rw [neg_sq, Real.sq_sqrt hq.le])
    (by unfold avoid at hav; linarith) Real.pi_pos
  filter_upwards [hae, hhit] with f hf hhf
  obtain ⟨t, ht⟩ := hhf hf
  refine ⟨t, ?_⟩
  have hgap : (radProc q ρ μ w π RadTransfer.canonBM0 f).oneGap =
      fun t => Xg q ρ μ π RadTransfer.canonBM0 P t f := by
    funext t
    rw [radProc_of_mem hf, oneGap_build, Xg_of_mem hf]
  rw [hgap]; exact ht

end IGBlueprint.Lib.N20_2
