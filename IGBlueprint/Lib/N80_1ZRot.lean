import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N80_1ZAsyB
import IGBlueprint.Lib.N80_1ZEngC
import IGBlueprint.Lib.N80_1Diam
import IGBlueprint.Lib.N80_1ZClkB
import IGBlueprint.Lib.N80_1GreenDisk
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N80_1Hull

/-! Taken over from the other group (`80.1/Root80_1.lean`, commit 2e96c945), texts and names unchanged. -/

/-! Root of 80.1 over the released Block Q text (BlockQ.lean 7f6dd1ec8e95). Each hypothesis is an open piece. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QRoot80
open IGBlueprint

/-- G1. Capacity time against annular modulus. -/
def Asym (M : OuterObservation) : Prop :=
  ∃ c s₀ : ℝ, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
    |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time

/-- G2. Groetzsch bound for the hull in the disk chart. -/
def Diam (M : OuterObservation) : Prop :=
  ∀ I : AnnularCut, I.marked → I.outer = M →
    Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill)) ≤ 8*Real.exp (-I.modulus)

/-- G3. The modulus is the least Green energy on the hull. -/
def Energy (M : OuterObservation) : Prop :=
  ∀ I : AnnularCut, I.marked → I.outer = M →
    ENNReal.ofReal I.modulus =
      sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν (pt ⁻¹' I.fill)ᶜ = 0 ∧
        v = greenEnergy (win (pt ⁻¹' M.region)) ν}

/-- C1. A longer stub has a smaller modulus. -/
def Mono (M : OuterObservation) : Prop :=
  ∀ I J : AnnularCut, I.marked → J.marked → I.outer = M → J.outer = M →
    I.stub.StrictPrefix J.stub → J.modulus < I.modulus

/-- C2. The modulus is Lipschitz in capacity time on compact time intervals. -/
def Lip (M : OuterObservation) : Prop :=
  ∀ (C : ℝ → AnnularCut) (a b : ℝ),
    (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
    (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
    ∃ A > 0, ∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).modulus-(C u).modulus ≤ A*(u-t)

/-- 79.1, clause `grows`. -/
def Grow (p : PairParameters) (M : OuterObservation) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
    ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s)

/-- F1. At almost every level the grown cut is separated. -/
def Sep (p : PairParameters) (M : OuterObservation) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
    ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)), ∀ᵐ h ∂I.gaussian p,
      ∀ J, I.grownIn p h s J → J.separated

/-- F2. At almost every level the new tip is off the old hull. -/
def Fresh (p : PairParameters) (M : OuterObservation) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
    ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)), ∀ᵐ h ∂I.gaussian p,
      ∀ J, I.grownIn p h s J → J.stub.finish ∉ I.fill

/-- F3. At almost every level no line of the second path visits the new tip twice. -/
def Once (p : PairParameters) (M : OuterObservation) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
    ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)), ∀ᵐ h ∂I.gaussian p,
      ∀ J, I.grownIn p h s J → ∀ A, I.lineBefore p h false A →
        ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1

/-- G3a. In the disk chart the Green function of the outer region is the disk one. -/
def Chart (M : OuterObservation) : Prop :=
  InjOn (localCoord M.diskChart) (Metric.ball 0 1) ∧ ContinuousOn (localCoord M.diskChart) (Metric.ball 0 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w →
      GreenKernel (win (pt ⁻¹' M.region)) (localCoord M.diskChart z) (localCoord M.diskChart w) =
        Real.log (‖1 - z * (starRingEnd ℂ) w‖ / ‖z - w‖)

/-- T. The hull in the disk chart is a continuum of the disk which the chart carries back to the hull. -/
def Hull (M : OuterObservation) : Prop :=
  ∀ I : AnnularCut, I.marked → I.outer = M →
    let K' := (localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill)
    IsCompact K' ∧ IsPreconnected K' ∧ K' ⊆ Metric.ball 0 1 ∧ ∀ z ∈ K', localCoord M.diskChart z ∈ pt ⁻¹' I.fill

/-- What the chart of a good observation gives in the plane. -/
theorem disk_data {M : OuterObservation} (hM : M.good) :
    DifferentiableOn ℂ (localCoord M.diskChart) (Metric.ball 0 1) ∧
    BijOn (localCoord M.diskChart) (Metric.ball 0 1) (pt ⁻¹' M.region) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, pt (localCoord M.diskChart z) = M.diskChart (pt z)) ∧
    ContinuousOn M.diskChart (closure disc) ∧ BijOn M.diskChart disc M.region ∧ pole ∉ M.region := by
  obtain ⟨h1, -, -, hext, -⟩ := hM
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, hcl⟩ := hext
  set f := M.diskChart with hf
  set φ := localCoord f with hφdef
  set V : Set ℂ := pt ⁻¹' M.region with hVdef
  have hpr : pole ∉ M.region := fun h => connectedComponentIn_subset _ _ h
    (Or.inl (by rw [← h1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩))
  have hfin : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (pt z) ∈ M.region ∧ pt (φ z) = f (pt z) := by
    intro z hz
    have h2 : f (pt z) ∈ M.region := hbij.mapsTo ⟨z, hz, rfl⟩
    exact ⟨h2, IGBlueprint.Lib.N17_2Chart.pt_value fun e => hpr (e ▸ h2)⟩
  have hφ : DifferentiableOn ℂ φ (Metric.ball 0 1) := fun z hz =>
    (hdiff z ⟨z, hz, rfl⟩ fun e => hpr (e ▸ (hfin z hz).1)).differentiableWithinAt
  have hb : BijOn φ (Metric.ball 0 1) V := by
    refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun w hw => ?_⟩
    · change pt (φ z) ∈ M.region
      rw [(hfin z hz).2]; exact (hfin z hz).1
    · have h2 : f (pt z) = f (pt z') := by rw [← (hfin z hz).2, ← (hfin z' hz').2, e]
      exact OnePoint.coe_injective (hbij.injOn ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩ h2)
    · obtain ⟨p, ⟨z, hz, rfl⟩, hp⟩ := hbij.surjOn (show pt w ∈ M.region from hw)
      refine ⟨z, hz, ?_⟩
      change value (f (pt z)) = w
      rw [hp]
      rfl
  exact ⟨hφ, hb, fun z hz => (hfin z hz).2, hcl, hbij, hpr⟩

/-- The chart piece follows from the observation being good. -/
theorem chart_of_good {M : OuterObservation} (hM : M.good) : Chart M := by
  obtain ⟨hφ, hb, hpφ, hcl, hbij, hpr⟩ := disk_data hM
  set f := M.diskChart with hf
  set φ := localCoord f with hφdef
  set V : Set ℂ := pt ⁻¹' M.region with hVdef
  have hfin : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (pt z) ∈ M.region ∧ pt (φ z) = f (pt z) :=
    fun z hz => ⟨hbij.mapsTo ⟨z, hz, rfl⟩, hpφ z hz⟩
  obtain ⟨ψ, hψd, hψm, -, hψl, hVo⟩ := IGBlueprint.Lib.N80GreenDisk.inverse hφ hb
  have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hVne : V ≠ univ := by
    intro h
    have hd : Differentiable ℂ ψ := fun w =>
      hψd.differentiableAt (hVo.mem_nhds (h ▸ mem_univ w))
    have hbd : Bornology.IsBounded (Set.range ψ) := by
      refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
      rintro _ ⟨w, rfl⟩
      exact hψm (h ▸ mem_univ w)
    have h2 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have h3 := hd.apply_eq_apply_of_bounded hbd (φ 0) (φ (1 / 2))
    rw [hψl 0 h00, hψl _ h2] at h3
    norm_num at h3
  obtain ⟨w0, hw0⟩ := nonempty_frontier_iff.2 ⟨⟨φ 0, hb.mapsTo h00⟩, hVne⟩
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hcb : pt '' Metric.closedBall (0 : ℂ) 1 ⊆ closure disc := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image hpt
  have hbc : closure disc ⊆ pt '' Metric.closedBall (0 : ℂ) 1 :=
    closure_minimal (image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall _ _).image hpt).isClosed
  set g : ℂ → Sph := fun z => f (pt z) with hg
  have hgc : ContinuousOn g (Metric.closedBall 0 1) :=
    hcl.comp hpt.continuousOn fun z hz => hcb (mem_image_of_mem pt hz)
  have hw0p : pt w0 ∈ g '' Metric.closedBall 0 1 := by
    have h2 : closure M.region ⊆ g '' Metric.closedBall 0 1 := by
      refine closure_minimal ?_ ((isCompact_closedBall _ _).image_of_continuousOn hgc).isClosed
      intro y hy
      obtain ⟨p, ⟨z, hz, rfl⟩, hp⟩ := hbij.surjOn hy
      exact ⟨z, Metric.ball_subset_closedBall hz, hp⟩
    have h3 : pt w0 ∈ closure (pt '' V) := image_closure_subset_closure_image hpt (mem_image_of_mem pt hw0.1)
    exact h2 (closure_mono (image_preimage_subset pt M.region) h3)
  obtain ⟨ζ0, hζ0, hgζ⟩ := hw0p
  have hw0V : w0 ∉ V := fun h => hw0.2 (by rwa [hVo.interior_eq])
  have hζ1 : ‖ζ0‖ = 1 := by
    rcases (mem_closedBall_zero_iff.1 hζ0).lt_or_eq with h | h
    · refine absurd ?_ hw0V
      change pt w0 ∈ M.region
      rw [← hgζ]
      exact (hfin ζ0 (mem_ball_zero_iff.2 h)).1
    · exact h
  have hgp : g ζ0 ≠ pole := by rw [hgζ]; exact OnePoint.coe_ne_infty w0
  have hev : ∀ᶠ z in 𝓝[Metric.closedBall 0 1] ζ0, g z ≠ pole :=
    (hgc ζ0 hζ0).eventually_ne hgp
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have harc : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖ζ - ζ0‖ < δ → ∃ w, Tendsto φ (𝓝[Metric.ball 0 1] ζ) (𝓝 w) := by
    intro ζ h2 h3
    have hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 h2.le
    have h4 : g ζ ≠ pole := hsub ⟨by rwa [Metric.mem_ball, dist_eq_norm], hζ⟩
    have h5 : ContinuousAt value (g ζ) := by
      have h := IGBlueprint.Lib.N1_1.continuousAt_value (value (g ζ))
      rwa [IGBlueprint.Lib.N17_2Chart.pt_value h4] at h
    exact ⟨value (g ζ), h5.tendsto.comp ((hgc ζ hζ).mono Metric.ball_subset_closedBall)⟩
  have key := IGBlueprint.Lib.N80GreenDisk.green_eq hφ hb hζ1 hδ harc
  refine ⟨hb.injOn, hφ.continuousOn, fun z hz w hw hzw => ?_⟩
  change Classical.epsilon (IGBlueprint.Lib.N80GreenDisk.IsGreen (interior V)) (φ z) (φ w) = _
  rw [hVo.interior_eq]
  exact key z hz w hw hzw

/-- The hull piece follows from the observation being good. -/
theorem hull_of_good {M : OuterObservation} (hM : M.good) : Hull M := by
  intro I hI hIM
  have hfs : I.fill ⊆ M.region := hIM ▸ hI.2.1
  have hfc : IsCompact I.fill := hI.2.2.1
  obtain ⟨hφ, hb, hpφ, -, -, hpr⟩ := disk_data hM
  set f := M.diskChart with hf
  set φ := localCoord f with hφdef
  set V : Set ℂ := pt ⁻¹' M.region with hVdef
  obtain ⟨ψ, hψd, hψm, hψr, hψl, hVo⟩ := IGBlueprint.Lib.N80GreenDisk.inverse hφ hb
  set K : Set ℂ := pt ⁻¹' I.fill with hKdef
  have hKV : K ⊆ V := preimage_mono hfs
  have hemb : Topology.IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  have hpf : pole ∉ I.fill := fun h => hpr (hfs h)
  have hrange : ∀ S : Set Sph, pole ∉ S → S ⊆ range pt := by
    intro S hS y hy
    exact ⟨value y, IGBlueprint.Lib.N17_2Chart.pt_value fun e => hS (e ▸ hy)⟩
  have hKc : IsCompact K := by
    rw [hemb.isEmbedding.isCompact_iff, hKdef, image_preimage_eq_of_subset (hrange _ hpf)]
    exact hfc
  set T : Set Sph := I.stub.trace with hTdef
  set C : Set Sph := connectedComponentIn Tᶜ pole with hCdef
  have hfill : I.fill = Cᶜ := rfl
  have hTf : T ⊆ I.fill := fun y hy h => connectedComponentIn_subset _ _ h hy
  have hpT : pole ∉ T := fun h => hpf (hTf h)
  have hTc : IsCompact T := IGBlueprint.Lib.N19_2.isCompact_trace I.stub
  have hTp : IsPreconnected T := IGBlueprint.Lib.N80Hull.isPreconnected_trace I.stub
  have hTn : T.Nonempty := IGBlueprint.Lib.N80Hull.nonempty_trace I.stub
  set X : Set ℂ := pt ⁻¹' T with hXdef
  have hXT : pt '' X = T := image_preimage_eq_of_subset (hrange _ hpT)
  have hXc : IsCompact X := by
    rw [hemb.isEmbedding.isCompact_iff, hXT]; exact hTc
  have hXp : IsPreconnected X := by
    rw [← hemb.isEmbedding.isInducing.isPreconnected_image, hXT]; exact hTp
  have hXn : X.Nonempty := by
    obtain ⟨y, hy⟩ := hTn
    obtain ⟨x, hx⟩ := hrange _ hpT hy
    exact ⟨x, show pt x ∈ T from hx ▸ hy⟩
  obtain ⟨p, hp⟩ := IGBlueprint.Lib.N80Hull.preimage_unbounded hXc
  have hC : pt ⁻¹' C = connectedComponentIn Xᶜ p := by rw [hCdef, ← hXT]; exact hp
  have hKC : K = (connectedComponentIn Xᶜ p)ᶜ := by rw [← hC, hKdef, hfill, preimage_compl]
  have hKp : IsPreconnected K :=
    hKC ▸ IGBlueprint.Lib.N80Hull.preconnected_compl_of_component hXc.isClosed hXp hXn p
  have hinv : ∀ w ∈ V, localCoord (InverseOn f disc) w = ψ w := by
    intro w hw
    have hex : ∃ x, x ∈ disc ∧ f x = pt w :=
      ⟨pt (ψ w), ⟨ψ w, hψm hw, rfl⟩, by rw [← hpφ _ (hψm hw), hψr w hw]⟩
    obtain ⟨⟨z, hz, hzx⟩, hfx⟩ := Classical.epsilon_spec hex
    have h2 : φ z = w := by
      change value (f (pt z)) = w
      rw [hzx, hfx]; rfl
    change value (Classical.epsilon (fun x => x ∈ disc ∧ f x = pt w)) = ψ w
    rw [← hzx, ← h2, hψl z hz]; rfl
  have himg : (localCoord (InverseOn f disc)) '' K = ψ '' K :=
    image_congr fun w hw => hinv w (hKV hw)
  change IsCompact ((localCoord (InverseOn f disc)) '' K) ∧ IsPreconnected ((localCoord (InverseOn f disc)) '' K) ∧
    (localCoord (InverseOn f disc)) '' K ⊆ Metric.ball 0 1 ∧
    ∀ z ∈ (localCoord (InverseOn f disc)) '' K, φ z ∈ K
  rw [himg]
  have hψc : ContinuousOn ψ K := hψd.continuousOn.mono hKV
  refine ⟨hKc.image_of_continuousOn hψc, hKp.image _ hψc, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hψm (hKV hw)
  · rintro _ ⟨w, hw, rfl⟩
    rw [hψr w (hKV hw)]; exact hw

/-- G2 is no separate piece. -/
theorem diam_of_energy {M : OuterObservation} (g3 : Energy M) (ch : Chart M) (hu : Hull M) : Diam M := by
  intro I hI hM
  obtain ⟨hinj, hcont, hker⟩ := ch
  obtain ⟨hK, hc, hD, hback⟩ := hu I hI hM
  refine IGBlueprint.Lib.N80Diam.diam_le_of_energy hK hc hD fun ν hν h0 => ?_
  set f := localCoord M.diskChart with hf
  set K' := (localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill) with hK'
  have haeK : ∀ᵐ z ∂ν, z ∈ K' := by rwa [ae_iff]
  have hfm : AEMeasurable f ν := by
    have h1 : ν.restrict (Metric.ball 0 1) = ν := Measure.restrict_eq_self_of_ae_mem (haeK.mono fun z hz => hD hz)
    rw [← h1]
    exact hcont.aemeasurable measurableSet_ball
  have hprob : IsProbabilityMeasure (ν.map f) := inferInstance
  have himg : IsCompact (f '' K') := hK.image_of_continuousOn (hcont.mono hD)
  have hsupp : (ν.map f) (pt ⁻¹' I.fill)ᶜ = 0 := by
    have h1 : ∀ᵐ x ∂(ν.map f), x ∈ f '' K' :=
      (ae_map_iff hfm himg.isClosed.measurableSet).2 (haeK.mono fun z hz => mem_image_of_mem f hz)
    refine measure_mono_null ?_ (ae_iff.1 h1)
    rintro x hx ⟨z, hz, rfl⟩
    exact hx (hback z hz)
  refine le_trans ((g3 I hI hM).le.trans (csInf_le (OrderBot.bddBelow _) ⟨ν.map f, hprob, hsupp, rfl⟩)) ?_
  unfold greenEnergy IGBlueprint.Lib.N80Diam.diskEnergy
  refine (lintegral_map_le _ hfm).trans (lintegral_mono_ae (haeK.mono fun z hz => ?_))
  refine (lintegral_map_le _ hfm).trans (lintegral_mono_ae (haeK.mono fun w hw => ?_))
  by_cases h : z = w
  · rw [if_pos h, if_pos (congrArg f h)]
  · have h' : f z ≠ f w := fun e => h (hinj (hD hz) (hD hw) e)
    rw [if_neg h, if_neg h', hker z (hD hz) w (hD hw) h]

theorem clock_law {M : OuterObservation} (h1 : Mono M) (h2 : Lip M) (C : ℝ → AnnularCut) (a b : ℝ)
    (hC : ∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M)
    (hP : ∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) :
    annClockLaw M C a b ∧
      ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0 := by
  obtain ⟨A, hA, hL⟩ := h2 C a b hC hP
  have hm : ∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → 0 < (C t).modulus-(C u).modulus := by
    intro t u ht hu htu
    exact sub_pos.2 (h1 _ _ (hC t ht).1 (hC u hu).1 (hC t ht).2.2 (hC u hu).2.2 (hP t u ht hu htu))
  refine ⟨⟨hC, hP, A, hA, fun t u ht hu htu => ⟨hm t u ht hu htu, hL t u ht hu htu⟩⟩, ?_⟩
  intro E hE h0
  have key : ∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u →
      dist (C t).modulus (C u).modulus ≤ A*dist t u := by
    intro t u ht hu htu
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (hm t u ht hu htu), abs_sub_comm, abs_of_pos (sub_pos.2 htu)]
    exact hL t u ht hu htu
  have hlip : LipschitzOnWith A.toNNReal (fun t => (C t).modulus) E := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_
    rw [Real.coe_toNNReal A hA.le]
    rcases lt_trichotomy t u with h | h | h
    · exact key t u (hE ht) (hE hu) h
    · subst h; simp
    · rw [dist_comm, dist_comm t u]; exact key u t (hE hu) (hE ht) h
  have := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, h0, mul_zero] at this
  exact le_antisymm this bot_le

/-- Every piece is to be proved under `p.good`, `M.good`, `M.matched p`, the hypotheses of `n80_1`. -/
theorem n80_1_root (p : PairParameters) (_hp : p.good) (M : OuterObservation) (_hM : M.good) (_hm : M.matched p)
    (gr : Grow p M) (f1 : Sep p M) (f2 : Fresh p M) (f3 : Once p M) :
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          J.separated ∧ J.stub.finish ∉ I.fill ∧
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1 := by
  have g1 : Asym M := IGBlueprint.Piece.asym_of_good _hM
  have g3 : Energy M := IGBlueprint.PieceE.energy_of_good _hM
  refine ⟨?_, fun C a b hC hP => clock_law (IGBlueprint.QClock.mono M) (IGBlueprint.QClock.lip M) C a b hC hP, ?_⟩
  · obtain ⟨c, s₀, hc, h⟩ := g1
    exact ⟨c, s₀, hc, fun I hI hM hs => ⟨h I hI hM hs, diam_of_energy g3 (chart_of_good _hM) (hull_of_good _hM) I hI hM, g3 I hI hM⟩⟩
  · intro I hI hs hM
    filter_upwards [f1 I hI hs hM, f2 I hI hs hM, f3 I hI hs hM, ae_restrict_mem measurableSet_Ioo]
      with s h1 h2 h3 hmem
    filter_upwards [h1, h2, h3, (gr I hI hs hM s hmem).2.1] with h a b c d
    exact ⟨a _ d, b _ d, c _ d⟩


end IGBlueprint.QRoot80
