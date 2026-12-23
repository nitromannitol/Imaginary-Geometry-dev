import IGBlueprint.Lib.N78_CrossLift
import IGBlueprint.Lib.N78_Access

/-!
Lifting a path from the stub of a cut to the outer boundary into the closed logarithmic strip.
The path may touch the stub: it is enough that it is off the stub on a dense set of times and that
the domain is locally connected along it (lem:singlestub).
-/

set_option autoImplicit false

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_RingLift

open IGBlueprint
open IGBlueprint.Lib.GrownRing IGBlueprint.Lib.N78_RingMap IGBlueprint.Lib.N78_CutMap
open IGBlueprint.Lib.N78_CrossLift
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

variable {L : ℝ} {f : ℂ → ℂ} {M : OuterObservation} {S : Curve}

/-- The times at which a path is off the stub. -/
def freeTimes (M : OuterObservation) (S : Curve) (γ : ℝ → Sph) : Set ℝ :=
  {t | t ∈ Icc (0:ℝ) 1 ∧ γ t ∈ M.region \ stubFill S}

theorem lift_closed (hM : M.good) (hF : stubFill S ⊆ M.region)
    (h : RingData (chartSet M S) L f) {γ : ℝ → Sph} (hγ : ContinuousOn γ (Icc 0 1))
    (hin : ∀ t ∈ Ico (0:ℝ) 1, γ t ∈ M.region) (h1 : γ 1 ∉ M.region)
    (hd : Icc (0:ℝ) 1 ⊆ closure (freeTimes M S γ))
    (hLC : ∀ u ∈ Ico (0:ℝ) 1, γ u ∈ stubFill S → ∀ N ∈ 𝓝 (γ u),
      ∃ C ⊆ N ∩ (M.region \ stubFill S), IsPreconnected C ∧
        ∀ᶠ t in 𝓝[freeTimes M S γ] u, γ t ∈ C) :
    ∃ β : ℝ → ℂ, Continuous β ∧
      (∀ t ∈ Icc (0:ℝ) 1, cutMap M L f (pt (exp (β t - (L:ℂ)))) = γ t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, (β t).re ∈ Icc 0 L) ∧ (∀ t ∈ Ico (0:ℝ) 1, (β t).re < L) ∧
      (β 1).re = L ∧ (∀ t ∈ freeTimes M S γ, (β t).re ∈ Ioo 0 L) ∧
      (∀ t ∈ Icc (0:ℝ) 1, γ t ∈ stubFill S → (β t).re = 0) := by
  set r := Real.exp (-L) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := h.lt_one
  set G : ℂ → Sph := fun z => M.diskChart (pt (f z)) with hG
  have hcAc : IsCompact (cAnn r) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    exact fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hAc : Ann r 1 ⊆ cAnn r := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hAo : IsOpen (Ann r 1) :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hfcl : MapsTo f (cAnn r) (closedBall 0 1) := by
    intro z hz
    have hz' : z ∈ closure (Ann r 1) := by
      have h1 : pt z ∈ closure (pt '' Ann r 1) := by
        rw [closure_ring hr0 hr1]; exact mem_image_of_mem _ hz
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact h1
    have := (h.cont.mono (closure_minimal hAc hcAc.isClosed)).image_closure
      (mem_image_of_mem f hz')
    rw [← closure_ball (0:ℂ) one_ne_zero]
    exact closure_mono (image_subset_iff.2 (show Ann r 1 ⊆ f ⁻¹' ball 0 1 from
      fun w hw => (h.bij.mapsTo hw).1)) this
  have hcl : ContinuousOn M.diskChart (pt '' closedBall 0 1) := by
    refine (chart_extended hM).2.mono ?_
    rw [← closure_ball (0:ℂ) one_ne_zero]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hGc : ContinuousOn G (cAnn r) :=
    hcl.comp (OnePoint.continuous_coe.comp_continuousOn h.cont)
      fun z hz => mem_image_of_mem _ (hfcl hz)
  have hGin : ∀ z ∈ Ann r 1, G z ∈ M.region \ stubFill S := fun z hz => by
    rw [← image_chart hM hF]
    exact mem_image_of_mem _ (h.bij.mapsTo hz)
  have hGinj : InjOn G (Ann r 1) := fun x hx y hy e =>
    h.bij.injOn hx hy (chart_inj hM (h.bij.mapsTo hx).1 (h.bij.mapsTo hy).1 e)
  have hGsur : M.region \ stubFill S ⊆ G '' Ann r 1 := by
    intro w hw
    rw [← image_chart hM hF] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨z, hz, rfl⟩ := h.bij.surjOn hu
    exact ⟨z, hz, rfl⟩
  have hGout : ∀ z : ℂ, ‖z‖ = 1 → G z ∉ M.region := fun z hz =>
    circle_out hM (mem_sphere_zero_iff_norm.1 (h.circle.mapsTo (mem_sphere_zero_iff_norm.2 hz)))
  have hGinner : ∀ z : ℂ, ‖z‖ = r → G z ∈ stubFill S := fun z hz =>
    (h.inner (mem_sphere_zero_iff_norm.2 hz)).2
  have htri : ∀ z ∈ cAnn r, z ∈ Ann r 1 ∨ ‖z‖ = r ∨ ‖z‖ = 1 := by
    intro z hz
    rcases hz.1.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inl h1.symm)
    rcases hz.2.eq_or_lt with h2 | h2
    · exact Or.inr (Or.inr h2)
    exact Or.inl ⟨h1, h2⟩
  have hopen : ∀ W, IsOpen W → W ⊆ Ann r 1 → IsOpen (G '' W) := by
    intro W hW hWA
    set φ : ℂ → ℂ := fun u => value (M.diskChart (pt u)) with hφ
    have hφd : DifferentiableOn ℂ φ (ball 0 1) := fun u hu =>
      ((chart_extended hM).1.2.2.2.2 u (mem_image_of_mem _ hu)
        (chart_ne hM hu)).differentiableWithinAt
    have hfb : MapsTo f (Ann r 1) (ball 0 1) := fun z hz => (h.bij.mapsTo hz).1
    have hGφ : ∀ z ∈ Ann r 1, G z = pt (φ (f z)) := fun z hz =>
      (pt_value (chart_ne hM (hfb hz))).symm
    have hd' : DifferentiableOn ℂ (fun z => φ (f z)) (Ann r 1) := hφd.comp h.diff hfb
    have ho : IsOpen ((fun z => φ (f z)) '' W) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      have han : AnalyticAt ℂ (fun z => φ (f z)) z :=
        hd'.analyticAt (hAo.mem_nhds (hWA hz))
      rcases han.eventually_constant_or_nhds_le_map_nhds with hc | hm
      · exfalso
        have h2 : ∀ᶠ w in 𝓝 z, w = z := by
          filter_upwards [hc, hAo.mem_nhds (hWA hz)] with w hw hwA
          refine hGinj hwA (hWA hz) ?_
          rw [hGφ w hwA, hGφ z (hWA hz), hw]
        have h3 : {z} ∈ 𝓝 z := h2
        exact not_isOpen_singleton z (isOpen_singleton_iff_nhds_eq_pure z |>.2
          (le_antisymm (le_pure_iff.2 h3) (pure_le_nhds z)))
      · exact hm (image_mem_map (hW.mem_nhds hz))
    have e : G '' W = pt '' ((fun z => φ (f z)) '' W) := by
      rw [image_image]
      exact image_congr fun z hz => hGφ z (hWA hz)
    rw [e]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
  have hfill : IsClosed (stubFill S) := isClosed_stubFill S
  have hZ : freeTimes M S γ ⊆ Icc 0 1 := fun t ht => ht.1
  have hfib : ∀ u ∈ Icc (0:ℝ) 1, IsTotallyDisconnected {z | z ∈ cAnn r ∧ G z = γ u} := by
    intro u hu C hC hCp x hx y hy
    by_contra hne
    have hCv : ∀ z ∈ C, G z = γ u := fun z hz => (hC hz).2
    by_cases hreg : γ u ∈ M.region
    · by_cases hfu : γ u ∈ stubFill S
      · have hCs : C ⊆ sphere 0 r := fun z hz => by
          rw [mem_sphere_zero_iff_norm]
          rcases htri z (hC hz).1 with h' | h' | h'
          · exact absurd (hCv z hz ▸ hfu) (hGin z h').2
          · exact h'
          · exact absurd (hCv z hz ▸ hreg) (hGout z h')
        obtain ⟨a, b, hab, harc⟩ := sphere_arc hr0 hCs hCp hx hy hne
        exact inner_noarc hM h hab (γ u) fun t ht => hCv _ (harc t ht)
      · have hA : ∀ z ∈ C, z ∈ Ann r 1 := fun z hz => by
          rcases htri z (hC hz).1 with h' | h' | h'
          · exact h'
          · exact absurd (hCv z hz ▸ hGinner z h') hfu
          · exact absurd (hCv z hz ▸ hreg) (hGout z h')
        exact hne (hGinj (hA x hx) (hA y hy) ((hCv x hx).trans (hCv y hy).symm))
    · have hCs : C ⊆ sphere 0 1 := fun z hz => by
        rw [mem_sphere_zero_iff_norm]
        rcases htri z (hC hz).1 with h' | h' | h'
        · exact absurd (hCv z hz ▸ (hGin z h').1) hreg
        · exact absurd (hF (hCv z hz ▸ hGinner z h')) hreg
        · exact h'
      obtain ⟨a, b, hab, harc⟩ := sphere_arc one_pos hCs hCp hx hy hne
      refine outer_noarc hM h hab (γ u) fun t ht => ?_
      have := hCv _ (harc t ht)
      rwa [ofReal_one, one_mul] at this
  have hreg : IsOpen M.region := (chart_extended hM).1.2.1.1
  -- where the path is off the stub, its own pieces are the connected sets
  have hself : ∀ u ∈ Icc (0:ℝ) 1, γ u ∉ stubFill S → ∀ N ∈ 𝓝 (γ u),
      ∃ C ⊆ N ∩ G '' Ann r 1, IsPreconnected C ∧ ∀ᶠ t in 𝓝[freeTimes M S γ] u, γ t ∈ C := by
    intro u hu hfu N hN
    have hN' : interior N ∩ (stubFill S)ᶜ ∈ 𝓝 (γ u) :=
      inter_mem (interior_mem_nhds.2 hN) (hfill.isOpen_compl.mem_nhds hfu)
    have h2 : ∀ᶠ t in 𝓝[Icc 0 1] u, γ t ∈ interior N ∩ (stubFill S)ᶜ := (hγ u hu) hN'
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    set J : Set ℝ := Ioo (u-ε) (u+ε) ∩ Ico 0 1 with hJ
    have hJm : ∀ t ∈ J, t ∈ ball u ε ∩ Icc 0 1 := fun t ht =>
      ⟨by rw [Real.ball_eq_Ioo]; exact ht.1, Ico_subset_Icc_self ht.2⟩
    refine ⟨γ '' J, ?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      have h4 := h3 (hJm t ht)
      exact ⟨interior_subset h4.1, hGsur ⟨hin t ht.2, h4.2⟩⟩
    · have hJc : IsPreconnected J :=
        ((convex_Ioo _ _).inter (convex_Ico _ _)).isPreconnected
      exact hJc.image _ (hγ.mono fun t ht => Ico_subset_Icc_self ht.2)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hε),
        eventually_mem_nhdsWithin] with t ht htZ
      refine mem_image_of_mem γ ⟨by rwa [Real.ball_eq_Ioo] at ht, htZ.1.1, ?_⟩
      refine lt_of_le_of_ne htZ.1.2 fun e => h1 ?_
      exact e ▸ htZ.2.1
  obtain ⟨q, hqc, hq, hqZ⟩ := IGBlueprint.Lib.N78_Access.closed_lift (A := Ann r 1) (B := cAnn r)
    (G := G) hcAc hAc hGc hopen hAo hGinj hγ hZ hd (fun t ht => hGsur ht.2) hfib (by
      intro u hu N hN
      by_cases hfu : γ u ∈ stubFill S
      · have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun e => h1 (e ▸ hF hfu)
        obtain ⟨C, hC, hCc, hCt⟩ := hLC u ⟨hu.1, hu1⟩ hfu N hN
        exact ⟨C, fun w hw => ⟨(hC hw).1, hGsur (hC hw).2⟩, hCc, hCt⟩
      · exact hself u hu hfu N hN)
  have hq0 : ∀ t : unitInterval, q t ≠ 0 := fun t =>
    norm_pos_iff.1 (hr0.trans_le (hq t t.2).1.1)
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨l, hlc, hle⟩ := IGBlueprint.Lib.N27_5.exists_continuous_log
    (fun t : unitInterval => q t) hqc.domRestrict hq0
  set β : ℝ → ℂ := fun t => l (projIcc 0 1 zero_le_one t) + (L:ℂ) with hβ
  have hβe : ∀ t ∈ Icc (0:ℝ) 1, exp (β t - (L:ℂ)) = q t := fun t ht => by
    rw [hβ]
    simp only [add_sub_cancel_right]
    rw [hle, projIcc_of_mem _ ht]
  have hre : ∀ t ∈ Icc (0:ℝ) 1, (β t).re = Real.log ‖q t‖ + L := fun t ht => by
    rw [← hβe t ht, norm_exp, Real.log_exp, sub_re, ofReal_re]
    ring
  have hlr : Real.log r = -L := by rw [hr, Real.log_exp]
  have hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 < ‖q t‖ := fun t ht => hr0.trans_le (hq t ht).1.1
  have h11 := right_mem_Icc.2 (zero_le_one' ℝ)
  refine ⟨β, (hlc.comp continuous_projIcc).add continuous_const, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_, ?_, fun t ht => ?_, fun t ht hfu => ?_⟩
  · rw [hβe t ht, ← (hq t ht).2]
    have hfc : closure (pt '' AnnularCut.ring L) = pt '' cAnn r := closure_ring hr0 hr1
    unfold cutMap
    rw [ite_eq_left (hfc.symm ▸ mem_image_of_mem _ (hq t ht).1), value_pt]
  · have a := Real.log_le_log hr0 (hq t ht).1.1
    have b := Real.log_le_log (hpos t ht) (hq t ht).1.2
    rw [Real.log_one] at b
    rw [hre t ht]
    exact ⟨by linarith, by linarith⟩
  · have htI := Ico_subset_Icc_self ht
    have hn : ‖q t‖ < 1 := lt_of_le_of_ne (hq t htI).1.2 fun e =>
      hGout _ e ((hq t htI).2 ▸ hin t ht)
    have b := Real.log_neg (hpos t htI) hn
    rw [hre t htI]
    linarith
  · have hn : ‖q 1‖ = 1 := by
      rcases htri _ (hq 1 h11).1 with h' | h' | h'
      · exact absurd ((hq 1 h11).2 ▸ (hGin _ h').1) h1
      · exact absurd (hF ((hq 1 h11).2 ▸ hGinner _ h')) h1
      · exact h'
    rw [hre 1 h11, hn, Real.log_one, zero_add]
  · have htI := ht.1
    have hA := hqZ t ht
    have a := Real.log_lt_log hr0 hA.1
    have b := Real.log_neg (hpos t htI) hA.2
    rw [hre t htI]
    exact ⟨by linarith, by linarith⟩
  · have hn : ‖q t‖ = r := by
      rcases htri _ (hq t ht).1 with h' | h' | h'
      · exact absurd ((hq t ht).2 ▸ hfu) (hGin _ h').2
      · exact h'
      · exact absurd (hF hfu) ((hq t ht).2 ▸ hGout _ h')
    rw [hre t ht, hn, hlr, neg_add_cancel]

end IGBlueprint.Lib.N78_RingLift
