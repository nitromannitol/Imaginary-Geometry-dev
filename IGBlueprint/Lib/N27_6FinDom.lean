import IGBlueprint.WallArrivalData
import IGBlueprint.Lib.N27_6FinEdg
import IGBlueprint.Lib.N27_1FinCorrB
import IGBlueprint.Lib.N27_3FinTip
import IGBlueprint.Lib.N30_2FinCell
import IGBlueprint.Lib.N43_1FinTip
import IGBlueprint.Lib.N27_3K4Tip

/-!
# Node 27.6: the corridor from the tip of the past to a point of the wall

`CorW K o W x A G k₀ Q δ`: a chart at the tip of the hull `K` whose physical image is the domain `A` inside the collar of `W`,
and which near `1` is the collar map after a map `Q` flat over the wall point `x`. `exists_corW`: it exists when the component
of the collar off the hull with a half-neighbourhood of `x` is also the one at the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg

/-- The corridor to the wall. -/
structure CorW (K : Set ℂ) (o : Opening) (W : WallCollar) (x : ℝ) (A : Set ℂ) (G k₀ Q : ℂ → ℂ) (δ : ℝ) : Prop where
  tip : Tip K o G k₀ δ
  bij : BijOn (fun u => phys K o (G u)) H A
  sub : A ⊆ W.f '' halfDisk W.r
  flat1 : FlatAt Q 1 δ
  Qs : Q 1 = x
  Qm : MapsTo Q (ball 1 δ) (ball 0 W.r)
  eq1 : EqOn (fun u => phys K o (G u)) (W.f ∘ Q) (H ∩ ball 1 δ)

theorem halfDisk_simply {r : ℝ} (hr : 0 < r) : IsOpen (halfDisk r) ∧ IsConnected (halfDisk r) ∧ IsSimplyConnected (halfDisk r) := by
  have h1 : IsOpen (halfDisk r) := N27_1Fin.isOpen_H.inter isOpen_ball
  have h2 : Convex ℝ (halfDisk r) := convex_H.inter (convex_ball _ _)
  have h3 : (halfDisk r).Nonempty := by
    refine ⟨(r / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · show 0 < ((r / 2 : ℝ) * Complex.I : ℂ).im
      simp; exact hr
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have hc := h2.contractibleSpace h3
  exact ⟨h1, ⟨h3, h2.isPreconnected⟩, (inferInstance : SimplyConnectedSpace (halfDisk r))⟩

/-- A component of a simply connected domain off a connected compact set which leaves it. -/
theorem simply_off {V K : Set ℂ} (hV : IsOpen V) (hVs : IsSimplyConnected V) (hK : IsCompact K) (hKc : IsPreconnected K)
    {w : ℂ} (hw : w ∈ K) (hwV : w ∉ V) {q : ℂ} (hq : q ∈ V \ K) : IsSimplyConnected (connectedComponentIn (V \ K) q) := by
  have hcompl : (V \ K)ᶜ = Vᶜ ∪ K := by
    ext z; simp only [mem_compl_iff, Set.mem_sdiff, mem_union]; tauto
  have key : ∀ z ∉ V, ¬ Bornology.IsBounded (connectedComponentIn (Vᶜ ∪ K) z) := fun z hz hb =>
    InteractingSLE.not_isBounded_connectedComponentIn_compl_of_isSimplyConnected hV hVs hz
      (hb.subset (connectedComponentIn_mono _ subset_union_left))
  refine N30_2Fin.isSimplyConnected_component (hV.sdiff hK.isClosed) ⟨w, fun h => hwV h.1⟩ (fun z hz => ?_) hq
  rw [hcompl] at hz ⊢
  by_cases hzV : z ∈ V
  · have hzK : z ∈ K := hz.resolve_left (fun h => h hzV)
    rw [connectedComponentIn_eq (hKc.subset_connectedComponentIn hzK subset_union_right hw)]
    exact key w hwV
  · exact key z hzV

theorem exists_corW {K : Set ℂ} (h : Hull K) {o : Opening} (hz : 0 < o.z.im) {U : Window} (hKU : K ⊆ points U)
    {W : WallCollar} (hW : bankChart (points U) W.r W.f) (h0W : (0 : ℂ) ∉ W.f '' halfDisk W.r) {x : ℝ}
    (hx : x ∈ Ioo (-W.r) W.r) {q : ℂ} (hq : q ∈ W.f '' halfDisk W.r \ K) {ε : ℝ} (hε : 0 < ε)
    (hxA : ∀ z ∈ H ∩ ball (x : ℂ) ε, z ∈ halfDisk W.r → W.f z ∈ connectedComponentIn (W.f '' halfDisk W.r \ K) q)
    (hT : ∀ p ∈ H ∩ ball (0 : ℂ) ε, phys K o p ∈ connectedComponentIn (W.f '' halfDisk W.r \ K) q) :
    ∃ G k₀ Q δ, CorW K o W x (connectedComponentIn (W.f '' halfDisk W.r \ K) q) G k₀ Q δ := by
  obtain ⟨hr, hfd, hfi, hfm, hfl⟩ := hW
  obtain ⟨d1, d2, d3⟩ := halfDisk_simply hr
  set V := W.f '' halfDisk W.r with hVd
  have hVo : IsOpen V := SmallGammaGeodesics.CC.isOpen_image_conf d1 hfd hfi
  have hVs : IsSimplyConnected V :=
    InteractingSLE.isSimplyConnected_of_isConformalBijection d1 ⟨hfd, hfi.bijOn_image⟩ d3
  set A := connectedComponentIn (V \ K) q with hA
  have hAo : IsOpen A := (hVo.sdiff h.comp.isClosed).connectedComponentIn
  have hAc : IsConnected A := isConnected_connectedComponentIn_iff.2 hq
  have hAs : IsSimplyConnected A := simply_off hVo hVs h.comp h.conn.isPreconnected h.zero h0W hq
  have hAV : A ⊆ V \ K := connectedComponentIn_subset _ _
  -- the component lies in the exterior
  have hAe : A ⊆ ext K := by
    obtain ⟨p, hp⟩ : (H ∩ ball (0 : ℂ) (min ε o.z.im)).Nonempty := by
      have := mem_closure_iff_nhds.1 (by simpa using real_closure_H 0 : (0 : ℂ) ∈ closure H) _
        (ball_mem_nhds _ (lt_min hε hz))
      exact this.mono fun z hz => ⟨hz.2, hz.1⟩
    have hpA := hT p ⟨hp.1, ball_subset_ball (min_le_left _ _) hp.2⟩
    have hp0 : 0 < p.im := hp.1
    have hpe : phys K o p ∈ ext K := by
      refine h.F_mem (mem_punc.2 ⟨mem_ball_zero_iff.1 (N24_1Fin.f_mem_D hz hp0), fun h3 => ?_⟩)
      have h4 : p = o.z := by
        have h5 := N24_1Fin.inv_f hz hp0.le
        rw [h3, inv_zero o hz] at h5; exact h5.symm
      have h5 := (mem_ball_zero_iff.1 hp.2).trans_le (min_le_right _ _)
      rw [h4] at h5
      exact absurd ((le_abs_self _).trans (Complex.abs_im_le_norm o.z)) (not_le.2 h5)
    exact N27_3K4.sub_ext hAc.isPreconnected (fun w hw => (hAV hw).2) hpA hpe
  have hJD : ∀ w ∈ ext K, J K w ∈ D := fun w hw => (h.J_mem hw).1
  set σ : ℂ → ℂ := fun v => o.inv (J K v) with hσ
  have hσp : ∀ v ∈ ext K, σ v ∈ H ∧ o.f (σ v) = J K v ∧ phys K o (σ v) = v := fun v hv => by
    have h1 := N24_1Fin.f_inv_D hz (hJD _ hv)
    refine ⟨h1.2, h1.1, ?_⟩
    show F K (o.f (o.inv (J K v))) = v
    rw [h1.1, h.F_J hv]
  have hσd : DifferentiableOn ℂ σ A := (inv_diff o hz).comp (h.J_diff.mono hAe) fun v hv => hJD _ (hAe hv)
  have hσi : InjOn σ A := fun v hv w hw he => by
    rw [← (hσp v (hAe hv)).2.2, ← (hσp w (hAe hw)).2.2, he]
  set Ω := σ '' A with hΩ
  have hΩo : IsOpen Ω := SmallGammaGeodesics.CC.isOpen_image_conf hAo hσd hσi
  have hΩc : IsConnected Ω := hAc.image _ hσd.continuousOn
  have hΩs : IsSimplyConnected Ω :=
    InteractingSLE.isSimplyConnected_of_isConformalBijection hAo ⟨hσd, hσi.bijOn_image⟩ hAs
  have hΩH : Ω ⊆ H := by rintro _ ⟨v, hv, rfl⟩; exact (hσp v (hAe hv)).1
  have hne : Ω ≠ univ := fun h1 => by
    have h2 : (0 : ℂ) ∈ Ω := by rw [h1]; trivial
    have h3 : 0 < (0 : ℂ).im := hΩH h2
    simp at h3
  -- the chart at the tip
  set ε' := min ε o.z.im with hε'
  have hε'0 : 0 < ε' := lt_min hε hz
  have L₀ : Loc Ω id 0 ε' := by
    refine ⟨hε'0, differentiableOn_id, injOn_id _, fun p hp => ?_, fun t _ C hC hCc => ?_⟩
    · rw [Complex.ofReal_zero] at hp
      have h1 := hT p ⟨hp.1, ball_subset_ball (min_le_left _ _) hp.2⟩
      refine ⟨_, h1, ?_⟩
      have hp0 : 0 < p.im := hp.1
      have h2 : o.f p ∈ (N21_3.puncDisc : Set ℂ) := by
        refine mem_punc.2 ⟨mem_ball_zero_iff.1 (N24_1Fin.f_mem_D hz hp0), fun h3 => ?_⟩
        have h4 : p = o.z := by
          have h5 := N24_1Fin.inv_f hz hp0.le
          rw [h3, inv_zero o hz] at h5; exact h5.symm
        have h5 := (mem_ball_zero_iff.1 hp.2).trans_le (min_le_right _ _)
        rw [h4] at h5
        exact absurd ((le_abs_self _).trans (Complex.abs_im_le_norm o.z)) (not_le.2 h5)
      show o.inv (J K (F K (o.f p))) = p
      rw [h.J_F h2, N24_1Fin.inv_f hz hp0.le]
    · have h2 : (t : ℂ) ∉ C := fun h3 => by
        have h4 : 0 < (t : ℂ).im := hΩH (hC h3)
        simp at h4
      exact mem_nhdsWithin_of_mem_nhds (hCc.isClosed.isOpen_compl.mem_nhds h2)
  -- the chart at the wall
  obtain ⟨r₁, hr₁, hb₁⟩ : ∃ r₁ > 0, ball (x : ℂ) r₁ ⊆ ball 0 W.r := by
    refine Metric.isOpen_iff.1 isOpen_ball _ ?_
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
  have hleave : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) W.r → ∀ C ⊆ points U, IsCompact C → ∀ᶠ u in 𝓝[H] (t : ℂ), W.f u ∉ C := by
    intro t ht C hC hCc
    have h1 : t ∈ Ioo (-W.r) W.r := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at ht
    have h2 := hfl t h1 C hC hCc
    rwa [halfDisk, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht))] at h2
  set r' := min ε r₁ with hr'
  have hr'0 : 0 < r' := lt_min hε hr₁
  have hbW : ball (x : ℂ) r' ⊆ ball 0 W.r := (ball_subset_ball (min_le_right _ _)).trans hb₁
  have hm₁ : MapsTo W.f (H ∩ ball (x : ℂ) r') A := fun z hz' =>
    hxA z ⟨hz'.1, ball_subset_ball (min_le_left _ _) hz'.2⟩ ⟨hz'.1, hbW hz'.2⟩
  have hsub₁ : H ∩ ball (x : ℂ) r' ⊆ halfDisk W.r := fun z hz' => ⟨hz'.1, hbW hz'.2⟩
  have hcont : ContinuousOn (phys K o) Ω := by
    rintro _ ⟨v, hv, rfl⟩
    have h1 := N24_1Fin.f_inv_D hz (hJD _ (hAe hv))
    have h2 : o.f (σ v) ∈ (N21_3.puncDisc : Set ℂ) := by rw [(hσp v (hAe hv)).2.1]; exact h.J_mem (hAe hv)
    have h3 : ContinuousAt (F K) (o.f (σ v)) := (h.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds h2)).continuousAt
    exact (h3.comp ((N24_1Fin.continuousOn_f hz).continuousAt (by
      refine mem_of_superset (N27_1Fin.isOpen_H.mem_nhds (hσp v (hAe hv)).1) fun w hw => ?_
      exact le_of_lt (show 0 < w.im from hw)))).continuousWithinAt
  have hphA : ∀ C ⊆ Ω, phys K o '' C ⊆ A := by
    rintro C hC _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hC hw
    rw [(hσp v (hAe hv)).2.2]; exact hv
  have hAU : A ⊆ points U := fun v hv => by
    obtain ⟨z, hz', rfl⟩ := (hAV hv).1; exact hfm hz'
  have L₁ : Loc Ω (σ ∘ W.f) x r' := by
    refine ⟨hr'0, hσd.comp (hfd.mono hsub₁) hm₁, fun z hz' w hw he => ?_, fun z hz' => ⟨_, hm₁ hz', rfl⟩,
      fun t ht C hC hCc => ?_⟩
    · exact hfi (hsub₁ hz') (hsub₁ hw) (hσi (hm₁ hz') (hm₁ hw) he)
    · have htb : (t : ℂ) ∈ ball (x : ℂ) r' := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      filter_upwards [hleave t (hbW htb) _ ((hphA C hC).trans hAU) (hCc.image_of_continuousOn (hcont.mono hC)),
        self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb)] with u h1 h2 h3 h4
      exact h1 ⟨_, h4, (hσp _ (hAe (hm₁ ⟨h2, h3⟩))).2.2⟩
  -- the two ends are apart
  obtain ⟨η, hη, hd⟩ : ∃ η > 0, ∀ z ∈ H ∩ ball ((0 : ℝ) : ℂ) η, ∀ w ∈ H ∩ ball (x : ℂ) η, z ∈ ball ((0 : ℝ) : ℂ) ε' →
      w ∈ ball (x : ℂ) r' → id z ≠ (σ ∘ W.f) w := by
    obtain ⟨C, hCc, hKC, hCU⟩ := exists_compact_between h.comp U.isOpen hKU
    have h0K : phys K o 0 ∈ interior C := by
      refine hKC ?_
      have : ‖o.f 0‖ = 1 := by simpa using N24_1Fin.norm_f_real hz 0
      exact h.F_circle this
    obtain ⟨r₂, hr₂, hb₂⟩ := N43_1Fin.phys_near h hz isOpen_interior h0K
    have h1 := hleave x (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx) C hCU hCc
    obtain ⟨r₃, hr₃, hb₃⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min r₂ r₃, lt_min hr₂ hr₃, fun z hz' w hw h3 h4 he => ?_⟩
    have h5 : phys K o z = W.f w := by
      have : z = σ (W.f w) := he
      rw [this]; exact (hσp _ (hAe (hm₁ ⟨hw.1, h4⟩))).2.2
    refine hb₃ ⟨ball_subset_ball (min_le_right _ _) hw.2, hw.1⟩ ?_
    rw [← h5]
    have h6 := ball_subset_ball (min_le_left r₂ r₃) hz'.2
    rw [Complex.ofReal_zero, mem_ball_zero_iff] at h6
    exact interior_subset (hb₂ z (le_of_lt (show 0 < z.im from hz'.1)) h6)
  obtain ⟨G, k₀, k₁, δ, hδ, hGd, hGb, ⟨hk₀, hk₀0, hk₀m, hk₀e⟩, ⟨hk₁, hk₁0, hk₁m, hk₁e⟩⟩ :=
    exists_two_flat' hΩo hΩc hΩs hne L₀ L₁ hη hd (Or.inl rfl)
  have hGΩ : ∀ u ∈ H, ∃ w ∈ A, G u = σ w ∧ phys K o (G u) = w := fun u hu => by
    obtain ⟨w, hw, he⟩ := hGb.mapsTo hu
    exact ⟨w, hw, he.symm, by rw [← he]; exact (hσp w (hAe hw)).2.2⟩
  refine ⟨G, k₀, k₁, δ, ⟨⟨h, hz, ⟨hδ, hGd, hGb.injOn, fun u hu => hΩH (hGb.mapsTo hu), hk₀, by simpa using hk₀0, hk₀e⟩,
    fun u hu h1 => ?_, fun u hu => ?_⟩, ⟨fun u hu => ?_, fun u hu v hv he => ?_, fun w hw => ?_⟩,
    fun w hw => (hAV hw).1, hk₁, hk₁0, fun u hu => ?_, fun u hu => ?_⟩⟩
  · obtain ⟨w, hw, h2, -⟩ := hGΩ u hu
    rw [h2, (hσp w (hAe hw)).2.1] at h1
    exact (h.J_mem (hAe hw)).2 h1
  · have h1 := hk₀m hu
    rw [Complex.ofReal_zero] at h1
    exact (mem_ball_zero_iff.1 h1).trans_le (min_le_right _ _)
  · obtain ⟨w, hw, -, h2⟩ := hGΩ u hu
    show phys K o (G u) ∈ A
    rw [h2]; exact hw
  · obtain ⟨w, hw, h1, h2⟩ := hGΩ u hu
    obtain ⟨w', hw', h1', h2'⟩ := hGΩ v hv
    refine hGb.injOn hu hv ?_
    rw [h1, h1', ← h2, ← h2']; exact congrArg σ he
  · obtain ⟨u, hu, he⟩ := hGb.surjOn (mem_image_of_mem σ hw)
    refine ⟨u, hu, ?_⟩
    show phys K o (G u) = w
    rw [he]; exact (hσp w (hAe hw)).2.2
  · exact hbW (hk₁m (by simpa using hu))
  · have h1 : k₁ u ∈ ball (x : ℂ) r' := hk₁m (by simpa using hu.2)
    have h3 : k₁ u ∈ H := hk₁.up u (by simpa using hu.2) hu.1
    show phys K o (G u) = W.f (k₁ u)
    rw [hk₁e (by simpa using hu)]
    exact (hσp _ (hAe (hm₁ ⟨h3, h1⟩))).2.2

end IGBlueprint.Lib.N27_6Fin
