import IGBlueprint.Lib.N79_1LwcDsk

/-!
# Node 79.1, `LawCode`: the ring map of a marked cut is the coded ring map

The part of `N79_1RingMarked.exists_code` about the ring map, with the map itself in the conclusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
  IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1RingCode IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Lib.N79_1RingMarked
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

namespace IGBlueprint.Lib.N79_1Lwc

/-- The ring map of a marked cut, read in the disc, is the coded ring map. -/
theorem exists_ring {X : Type*} (a b c : X → Curve) (s : X → ℝ) (x : X) (D m : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x)) (hs : 0 < s x)
    (h0 : pt 0 ∈ (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hfill : (connectedComponentIn (c x).traceᶜ pole)ᶜ ⊆ region a b x)
    (hfc : IsCompact (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hm : Extended m (pt '' ann (Real.exp (-s x))) (region a b x \ (connectedComponentIn (c x).traceᶜ pole)ᶜ))
    (hbase : Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
      (𝓝[strip (s x)] (s x : ℂ)) (𝓝 1))
    (hfits : ∀ y ∈ Ioo 0 (2 * π), ∃ a' ∈ Ioo 0 (2 * π),
      Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
        (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 (cis a')))
    (f : Maps) (hdisk : DiskGood a b x f) (hfv : ∀ w : Ball, f w = D (pt (w : ℂ))) :
    ∃ κ : Code, AnnGood c s x f κ ∧
      EqOn (sfun κ (s x)) (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x)))))) (strip (s x)) ∧
      ∀ w ∈ strip (s x), D (pt (sfun κ (s x) w)) = m (pt (Complex.exp (w - s x))) := by
  have hedge := hdisk.edge
  have hDisc := disc_eq
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite := finite_region hp
  set r := Real.exp (-s x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set U := connectedComponentIn (c x).traceᶜ pole with hU
  have hstub : (c x).trace ⊆ Uᶜ := fun q hq hqU => (connectedComponentIn_subset _ _ hqU) hq
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  obtain ⟨⟨-, -, hmbij, -, hmd⟩, -⟩ := hm
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the ring map in disc coordinates
  set gi := Function.invFunOn g (ball (0 : ℂ) 1) with hgid
  have hgid' : DifferentiableOn ℂ gi R := hgim ▸ differentiableOn_invFunOn isOpen_ball hgd hgi
  have hgi1 : ∀ w ∈ R, gi w ∈ ball (0 : ℂ) 1 ∧ g (gi w) = w := fun w hw => by
    rw [← hgim] at hw
    exact ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  set mm : ℂ → ℂ := fun z => value (m (pt z)) with hmm
  set k : ℂ → ℂ := fun z => localCoord (InverseOn D disc) (value (m (pt z))) with hk
  have hmemA : ∀ z ∈ ann r, pt z ∈ pt '' ann r := fun z hz => mem_image_of_mem pt hz
  have hmR : ∀ z ∈ ann r, m (pt z) ∈ region a b x \ Uᶜ := fun z hz => hmbij.mapsTo (hmemA z hz)
  have hptm : ∀ z ∈ ann r, pt (mm z) = m (pt z) := fun z hz => hfinite _ (hmR z hz).1
  have hmmR : ∀ z ∈ ann r, mm z ∈ R := fun z hz => by
    show pt (mm z) ∈ region a b x
    rw [hptm z hz]
    exact (hmR z hz).1
  have hkg : ∀ z ∈ ann r, k z = gi (mm z) := by
    intro z hz
    obtain ⟨hw1, hw2⟩ := hgi1 _ (hmmR z hz)
    have hex : ∃ q, q ∈ disc ∧ D q = m (pt z) :=
      ⟨pt (gi (mm z)), hmemD _ hw1, by rw [← hptg _ hw1, hw2, hptm z hz]⟩
    have hsp : InverseOn D disc (m (pt z)) ∈ disc ∧ D (InverseOn D disc (m (pt z))) = m (pt z) :=
      Classical.epsilon_spec hex
    have he : InverseOn D disc (m (pt z)) = pt (gi (mm z)) :=
      hbij.injOn hsp.1 (hmemD _ hw1) (by rw [hsp.2, ← hptg _ hw1, hw2, hptm z hz])
    show value (InverseOn D disc (pt (mm z))) = gi (mm z)
    rw [hptm z hz, he]
    rfl
  have hkb : ∀ z ∈ ann r, k z ∈ ball (0 : ℂ) 1 := fun z hz => hkg z hz ▸ (hgi1 _ (hmmR z hz)).1
  have hDk : ∀ z ∈ ann r, D (pt (k z)) = m (pt z) := fun z hz => by
    rw [← hptg _ (hkb z hz), hkg z hz, (hgi1 _ (hmmR z hz)).2, hptm z hz]
  have hmmd : DifferentiableOn ℂ mm (ann r) := fun z hz =>
    (hmd z (hmemA z hz) fun h => hpr (h ▸ (hmR z hz).1)).differentiableWithinAt
  have hkd : DifferentiableOn ℂ k (ann r) := (hgid'.comp hmmd hmmR).congr hkg
  have hki : InjOn k (ann r) := by
    intro z hz w hw h
    have : m (pt z) = m (pt w) := by rw [← hDk z hz, ← hDk w hw, h]
    exact OnePoint.coe_injective (hmbij.injOn (hmemA z hz) (hmemA w hw) this)
  set K : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ D (pt z) ∈ Uᶜ} with hKd
  have hKc : IsCompact K := by
    have h1 : IsCompact (pt ⁻¹' Uᶜ) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun q hq => ?_
      exact ⟨value q, hfinite _ (hfill hq)⟩
    have h2 : K = gi '' (pt ⁻¹' Uᶜ) := by
      ext z
      constructor
      · rintro ⟨hz, hzU⟩
        refine ⟨g z, ?_, hgi.leftInvOn_invFunOn hz⟩
        show pt (g z) ∈ Uᶜ
        rwa [hptg z hz]
      · rintro ⟨w, hw, rfl⟩
        have hwR : w ∈ R := hfill hw
        obtain ⟨h3, h4⟩ := hgi1 w hwR
        refine ⟨h3, ?_⟩
        rw [← hptg _ h3, h4]
        exact hw
    rw [h2]
    exact h1.image_of_continuousOn (hgid'.continuousOn.mono fun w hw => hfill hw)
  have hKne : K.Nonempty := ⟨0, mem_ball_self one_pos, by rw [hD0]; exact h0⟩
  have hKb : K ⊆ ball 0 1 := fun z hz => hz.1
  have hkim : k '' ann r = ball 0 1 \ K := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hkb z hz, fun h => (hmR z hz).2 ?_⟩
      rw [← hDk z hz]
      exact h.2
    · rintro ⟨hw, hwK⟩
      have : D (pt w) ∈ region a b x \ Uᶜ := ⟨hDR w hw, fun h => hwK ⟨hw, h⟩⟩
      obtain ⟨q, ⟨z, hz, rfl⟩, hq⟩ := hmbij.surjOn this
      refine ⟨z, hz, ?_⟩
      have h1 : D (pt (k z)) = D (pt w) := by rw [hDk z hz, hq]
      exact OnePoint.coe_injective (hbij.injOn (hmemD _ (hkb z hz)) (hmemD w hw) h1)
  have hlim := fun (y : ℝ) (v : ℂ) => lim_ring hs (k := k) y v
  have hk1 : Tendsto k (𝓝[ann r] 1) (𝓝 1) := by
    have h := hlim 0 1 (by simpa using hbase)
    simpa using h
  obtain ⟨hout, hin⟩ := edges hr0 hr1 hKc hKne hKb hkd hki hkim hk1
  -- the code
  have hun : Continuous (unplace (s x)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)))).mul (continuous_subtype_val.comp continuous_snd)
  have hunA : ∀ p, unplace (s x) p ∈ ann r := fun p => (unplace_spec hs p).1
  set κ : Code := ⟨fun p => k (unplace (s x) p), hkd.continuousOn.comp_continuous hun hunA⟩ with hκ
  have hκv : ∀ p, κ p = k (unplace (s x) p) := fun _ => rfl
  have hkf : EqOn (kfun κ (s x)) k (ann r) := fun z hz => by
    show k (unplace (s x) (place (s x) z)) = k z
    rw [unplace_place hs hz]
  have hsmall : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, (p.1 : ℝ) < 1 / (n + 2) → 1 - δ < ‖unplace (s x) p‖ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / s x from div_pos hδ hs)
    refine ⟨n, fun p hp => ?_⟩
    rw [norm_unplace]
    have h1 : (p.1 : ℝ) < δ / s x :=
      hp.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn)
    rw [lt_div_iff₀ hs] at h1
    have := Real.add_one_le_exp (-s x * p.1)
    linarith
  have hsmall' : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, 1 - 1 / (n + 2) < (p.1 : ℝ) → ‖unplace (s x) p‖ < r + δ := by
    intro δ hδ
    have hc : Tendsto (fun t : ℝ => Real.exp (-s x * (1 - t))) (𝓝 0) (𝓝 r) := by
      have : Continuous fun t : ℝ => Real.exp (-s x * (1 - t)) := by fun_prop
      have h := this.tendsto 0
      rwa [sub_zero, mul_one] at h
    obtain ⟨d, hd, hdb⟩ := Metric.tendsto_nhds_nhds.1 hc δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    refine ⟨n, fun p hp => ?_⟩
    have h2 : (1 : ℝ) / (n + 2) < d :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
    have h3 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have := hdb (x := 1 / (n + 2)) (by rwa [Real.dist_eq, sub_zero, abs_of_pos h3])
    rw [Real.dist_eq] at this
    have h4 := (abs_lt.1 this).2
    rw [norm_unplace]
    have : Real.exp (-s x * p.1) ≤ Real.exp (-s x * (1 - 1 / (n + 2))) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hp.le hs.le
      linarith
    linarith
  have hnear : ∀ p : Dom, ∀ e : ℂ, ‖unplace (s x) p - e‖ ≤ 1 - ‖unplace (s x) p‖ + ‖(p.2 : ℂ) - e‖ := by
    intro p e
    have h1 : ‖unplace (s x) p - (p.2 : ℂ)‖ = 1 - ‖unplace (s x) p‖ := by
      have h2 : ‖unplace (s x) p‖ < 1 := (hunA p).2
      have : unplace (s x) p - (p.2 : ℂ) = ((‖unplace (s x) p‖ - 1 : ℝ) : ℂ) * (p.2 : ℂ) := by
        rw [norm_unplace, unplace]
        push_cast
        ring
      rw [this, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      ring
    have := norm_sub_le_norm_sub_add_norm_sub (unplace (s x) p) (p.2 : ℂ) e
    linarith
  have hfk : ∀ p, f (ret (κ p)) = m (pt (unplace (s x) p)) := by
    intro p
    have h1 : ‖κ p‖ < 1 := by
      rw [hκv]
      exact mem_ball_zero_iff.1 (hkb _ (hunA p))
    rw [hfv, ret_of_mem h1.le, hκv, hDk _ (hunA p)]
  have hann : AnnGood c s x f κ := by
    refine ⟨hs, fun z hz h => hedge z hz (hfill (hstub h)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hkd.congr hkf
    · intro p q h
      have := hki (hunA p) (hunA q) h
      rw [← (unplace_spec hs p).2, ← (unplace_spec hs q).2, this]
    · intro p
      refine ⟨?_, fun h => ?_⟩
      · rw [hκv]
        exact mem_ball_zero_iff.1 (hkb _ (hunA p))
      · rw [hfk] at h
        exact (hmR _ (hunA p)).2 (hstub h)
    · intro n
      obtain ⟨δ, hδ, h⟩ := hout (1 / (n + 1)) (by positivity)
      obtain ⟨j, hj⟩ := hsmall δ hδ
      exact ⟨j, fun p _ hp => (h _ (hunA p) (hj p hp)).le⟩
    · intro n
      -- near `K` the chart is near the third curve
      have hT : ∃ η > 0, ∀ z ∈ ball (0 : ℂ) 1 \ K, ∀ q ∈ K, ‖z - q‖ < η →
          infDist (D (pt z)) (c x).trace ≤ 1 / (n + 1) := by
        set T : Set Ball := {w | (w : ℂ) ∈ closure (ball (0 : ℂ) 1 \ K) ∧ 1 / (n + 1) ≤ infDist (f w) (c x).trace}
          with hTd
        have hTc : IsCompact T := by
          refine IsClosed.isCompact (IsClosed.inter (isClosed_closure.preimage continuous_subtype_val) ?_)
          exact isClosed_le continuous_const ((continuous_infDist_pt _).comp f.continuous)
        have hTK : ∀ w ∈ T, (w : ℂ) ∉ K := by
          rintro w ⟨hwcl, hwd⟩ hwK
          have hwb : (w : ℂ) ∈ ball (0 : ℂ) 1 := hwK.1
          have hfw : f w = pt (g w) := by rw [hfv, hptg _ hwb]
          have hns : f w ∉ (c x).trace := fun h => by
            rw [infDist_zero_of_mem h] at hwd
            exact absurd hwd (not_le.2 (by positivity))
          have h1 : (pt ⁻¹' (c x).traceᶜ) ∈ 𝓝 (g w) := by
            refine continuous_pt.continuousAt.preimage_mem_nhds ?_
            exact (trace_compact (c x)).1.isClosed.isOpen_compl.mem_nhds (hfw ▸ hns)
          obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.1 h1
          have h2 : ∀ᶠ z in 𝓝 (w : ℂ), g z ∈ ball (g w) d ∧ z ∈ ball (0 : ℂ) 1 := by
            refine Eventually.and ?_ (isOpen_ball.mem_nhds hwb)
            exact (hgd.differentiableAt (isOpen_ball.mem_nhds hwb)).continuousAt.eventually (ball_mem_nhds _ hd)
          obtain ⟨z, hzA, hz2, hz3⟩ := ((mem_closure_iff_frequently.1 hwcl).and_eventually h2).exists
          have hzU : D (pt z) ∈ U := by
            by_contra h
            exact hzA.2 ⟨hz3, h⟩
          have hball : IsPreconnected (pt '' ball (g w) d) :=
            (convex_ball (g w) d).isPreconnected.image _ continuous_pt.continuousOn
          have hsub : pt '' ball (g w) d ⊆ (c x).traceᶜ := by
            rintro _ ⟨v, hv, rfl⟩
            exact hdb hv
          have hzm : D (pt z) ∈ pt '' ball (g w) d := ⟨g z, hz2, hptg z hz3⟩
          have h3 := hball.subset_connectedComponentIn hzm hsub
          rw [← connectedComponentIn_eq hzU] at h3
          have : f w ∈ U := h3 ⟨g w, mem_ball_self hd, hfw.symm⟩
          rw [hfv] at this
          exact hwK.2 this
        rcases T.eq_empty_or_nonempty with he | hne
        · refine ⟨1, one_pos, fun z hz q _ _ => ?_⟩
          have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
          have : (⟨z, hzc⟩ : Ball) ∉ T := by rw [he]; exact notMem_empty _
          exact le_of_lt (not_le.1 fun h => this ⟨subset_closure hz, by rw [hfv]; exact h⟩)
        have hTv : IsCompact (Subtype.val '' T) := hTc.image continuous_subtype_val
        obtain ⟨η, hη, hηd⟩ : ∃ η > 0, ∀ v ∈ Subtype.val '' T, ∀ q ∈ K, η ≤ ‖v - q‖ := by
          have hpos : ∀ v ∈ Subtype.val '' T, 0 < infDist v K := by
            rintro _ ⟨w, hw, rfl⟩
            exact (hKc.isClosed.notMem_iff_infDist_pos hKne).1 (hTK w hw)
          obtain ⟨v0, hv0, hmin⟩ := hTv.exists_isMinOn (hne.image _) (continuous_infDist_pt K).continuousOn
          refine ⟨_, hpos v0 hv0, fun v hv q hq => ?_⟩
          rw [← dist_eq_norm]
          exact (show infDist v0 K ≤ infDist v K from hmin hv).trans (infDist_le_dist_of_mem hq)
        refine ⟨η, hη, fun z hz q hq hzq => ?_⟩
        have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
        refine le_of_lt (not_le.1 fun h => ?_)
        have hzT : (⟨z, hzc⟩ : Ball) ∈ T := ⟨subset_closure hz, by rw [hfv]; exact h⟩
        exact absurd hzq (not_lt.2 (hηd z ⟨_, hzT, rfl⟩ q hq))
      obtain ⟨η, hη, hηd⟩ := hT
      obtain ⟨δ, hδ, h⟩ := hin η hη
      obtain ⟨j, hj⟩ := hsmall' δ hδ
      refine ⟨j, fun p _ hp => ?_⟩
      obtain ⟨q, hq, hqd⟩ := h _ (hunA p) (hj p hp)
      have h1 := hηd (k (unplace (s x) p)) (hkim ▸ mem_image_of_mem k (hunA p)) q hq hqd
      rw [hDk _ (hunA p)] at h1
      rwa [hfk]
    · intro n
      have h1 := Metric.tendsto_nhdsWithin_nhds.1 hk1 (1 / (n + 1)) (by positivity)
      obtain ⟨δ, hδ, h⟩ := h1
      obtain ⟨j1, hj1⟩ := hsmall (δ / 2) (half_pos hδ)
      obtain ⟨j2, hj2⟩ := exists_nat_one_div_lt (half_pos hδ)
      refine ⟨max j1 j2, fun p _ hp1 hp2 => ?_⟩
      have hle : ∀ j ≤ max j1 j2, (1 : ℝ) / ((max j1 j2 : ℕ) + 2) ≤ 1 / (j + 2) := fun j hj =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 2)
      have h2 := hj1 p (hp1.trans_le (hle _ (le_max_left _ _)))
      have h3 : ‖(p.2 : ℂ) - 1‖ < δ / 2 :=
        (hp2.trans_le (hle _ (le_max_right _ _))).trans
          (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj2)
      have h4 := hnear p 1
      have h5 : dist (unplace (s x) p) 1 < δ := by
        rw [dist_eq_norm]
        linarith
      have := h (hunA p) h5
      rw [dist_eq_norm] at this
      exact this.le
    · intro j
      by_contra hcon
      push Not at hcon
      choose p _ hp1 hp2 hp3 using fun n : ℕ => hcon n n
      obtain ⟨e, -, φ, hφ, he⟩ := isCompact_univ.tendsto_subseq (x := fun n => ((p n).2 : Circle))
        fun _ => mem_univ _
      have hec : Tendsto (fun n => (((p (φ n)).2 : Circle) : ℂ)) atTop (𝓝 (e : ℂ)) :=
        (continuous_subtype_val.tendsto e).comp he
      have hen : ‖(e : ℂ)‖ = 1 := Circle.norm_coe e
      have he1 : 1 / ((j : ℝ) + 2) ≤ ‖(e : ℂ) - 1‖ :=
        ge_of_tendsto' (hec.sub_const 1).norm fun n => (hp2 (φ n)).le
      have hne1 : (e : ℂ) ≠ 1 := fun h => by
        rw [h, sub_self, norm_zero] at he1
        exact absurd he1 (not_le.2 (by positivity))
      -- the height of `e` on the right edge
      set y := toIocMod Real.two_pi_pos 0 (e : ℂ).arg with hy
      have hye : Complex.exp (y * Complex.I) = e := by
        have h1 : Circle.exp y = e := by
          have : Circle.exp y = Circle.exp (e : ℂ).arg := by
            rw [Circle.exp_eq_exp]
            refine ⟨-toIocDiv Real.two_pi_pos 0 (e : ℂ).arg, ?_⟩
            rw [hy, toIocMod, zsmul_eq_mul]
            push_cast
            ring
          rw [this, Circle.exp_arg]
        rw [← Circle.coe_exp, h1]
      have hyI : y ∈ Ioo 0 (2 * π) := by
        have h1 := toIocMod_mem_Ioc Real.two_pi_pos 0 (e : ℂ).arg
        rw [zero_add, ← hy] at h1
        refine ⟨h1.1, lt_of_le_of_ne h1.2 fun h => hne1 ?_⟩
        rw [← hye, h]
        push_cast
        exact Complex.exp_two_pi_mul_I
      obtain ⟨a', ha', hta⟩ := hfits y hyI
      have h1 := hlim y (cis a') hta
      rw [hye] at h1
      have hsn : Tendsto (fun n : ℕ => unplace (s x) (p (φ n))) atTop (𝓝[ann r] (e : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hunA _⟩
        have hu0 : Tendsto (fun n : ℕ => ((p (φ n)).1 : ℝ)) atTop (𝓝 0) :=
          squeeze_zero (fun n => (p (φ n)).1.2.1.le) (fun n => (hp1 (φ n)).le)
            (((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).comp
              hφ.tendsto_atTop |>.congr fun n => by simp only [Function.comp]; push_cast; ring_nf)
        have hr' : Tendsto (fun n : ℕ => ((Real.exp (-s x * (p (φ n)).1) : ℝ) : ℂ)) atTop (𝓝 1) := by
          have := ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto (-s x * 0)).comp
            (hu0.const_mul (-s x))
          rw [mul_zero, Function.comp_apply, Real.exp_zero, Complex.ofReal_one] at this
          exact this
        have := hr'.mul hec
        rwa [one_mul] at this
      have h2 : Tendsto (fun n => κ (p (φ n))) atTop (𝓝 1) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => (hp3 (φ n)).le) ?_)
        exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).congr fun n => rfl
      have h3 : cis a' = 1 := tendsto_nhds_unique (h1.comp hsn) h2
      have h4 : Circle.exp a' = 1 := Circle.ext (by rw [Circle.coe_exp]; exact h3)
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h4
      have h5 : (0 : ℝ) < n := by
        have := ha'.1
        rw [hn] at this
        exact pos_of_mul_pos_left this Real.two_pi_pos.le
      have h6 : (n : ℝ) < 1 := by
        have := ha'.2
        rw [hn] at this
        exact lt_of_mul_lt_mul_right (by rwa [one_mul]) Real.two_pi_pos.le
      have h7 : (0 : ℤ) < n := by exact_mod_cast h5
      have h8 : n < (1 : ℤ) := by exact_mod_cast h6
      omega
  set F : ℂ → ℂ := fun w => k (Complex.exp (w - s x)) with hF
  have hmemF : ∀ w ∈ strip (s x), Complex.exp (w - s x) ∈ ann r := by
    intro w hw
    have h1 : ‖Complex.exp (w - s x)‖ = Real.exp (w.re - s x) := by
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h1]
      exact Real.exp_lt_one_iff.2 (by linarith [hw.2])
  have heq : EqOn (sfun κ (s x)) F (strip (s x)) := fun w hw => by
    rw [sfun_eq hs]
    exact hkf (hmemF w hw)
  refine ⟨κ, hann, heq, fun w hw => ?_⟩
  rw [heq hw]
  exact hDk _ (hmemF w hw)

end IGBlueprint.Lib.N79_1Lwc
