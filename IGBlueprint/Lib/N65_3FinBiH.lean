import IGBlueprint.Lib.N65_3FinBiG

/-!
# Node 65.3, `MatchStep`: the bank near the joint is the image of the bank after a late cut

`bank_match` (deterministic): `p` is the time of the bank `Z s` at the lifted tip `lc r T`, which the path visits at `T` for the first time. Before `p` the bank is the image of a curve
`A` under the chart of the time `T`, and `A` is in the open half-plane at a dense set of times. Then near `p` the bank `Z s` runs along the image of the bank `Z' s` of the path after
the time `t < T`, and at the time `p` this bank is at the tip `lc r' (T - t)`.

Proof. Before `p` a preimage under `Ph t` is `Ph' (T - t)` of the point of `A` (`Ph_add`). It is on `Z' s` at a dense set of times (`bank_later`, and one preimage in the open
half-plane), so always. From `p` on, the points were visited before `T`; they are on no lift of the past except at `p`, so their preimages are unique, and they are tips of the later path.
So the preimages are a continuous family of points of `Z' s`; its clock is strictly increasing, since the banks run backwards in time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem Whole pre_of_ordered first_run prec_iff)
open IGBlueprint.Lib.N57_2Fin (Stp Is Ph ph wp lc liftC Str Kap exists_kap Ph_cont Ph_inj Ph_half Ph_mem half_free half_ne lift_ok lc_cont wp_cont wp_inj wp_ne wp_wc wc_wp later ph_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N64_5Fin (Trk)

local notation "I" => unitInterval

variable {r r' : Radial} {t T : ℝ≥0} {v' : ℂ} {Z Z' : BankPair}

/-- A point of a bank at a time after the visit of the tip `lc r T` was visited before. -/
theorem visited (hw : Whole r) (hA : AllGen r.W) (hZ : Is Z (liftC r)) (s : Side) {p τ : ℝ} (hp : p ∈ I) (hτ : τ ∈ I) (hle : p ≤ τ)
    (hJp : (Z s).run p = wp (lc r T)) : ∃ u ≤ T, (Z s).run τ = wp (lc r u) := by
  have hP := pre_of_ordered hZ.ord
  obtain ⟨κ, hκ⟩ := exists_kap hw hA
  have h1 := ((hP.back s).2 _ (run_mem _ hp) _ (run_mem _ hτ)).1 ((prec_iff (hP.walk s).1 hp hτ).2 hle)
  have h2 : (liftC r).firstTime {(Z s).run p} ≤ κ T := N4_1.firstTime_le ⟨hκ.zero ▸ hκ.mono.monotone zero_le, (hκ.lt T).le⟩ (by
    rw [hκ.run, ← hJp]; exact mem_singleton _)
  have h3 := N4_1.firstTime_mem (liftC r) {(Z s).run τ}
  have h4 := h1.2.2.trans h2
  obtain ⟨u, hu⟩ := hκ.surj _ ⟨h3.1, h4.trans_lt (hκ.lt T)⟩
  refine ⟨u, hκ.mono.le_iff_le.1 (hu ▸ h4), ?_⟩
  rw [← hκ.run, hu]; exact (first_run h1.1).symm

/-- **The bank near the joint is the image of the later bank.** -/
theorem bank_match (hw : Whole r) (hA : AllGen r.W) (S : Stp r t r' v' Z') (hZ : Is Z (liftC r)) (s : Side) (htT : t < T)
    (hone : ∀ u < T, lc r u ≠ lc r T) (hpre : ∀ u₁ < T, ∀ u₂ < T, ∀ j : ℤ, lc r u₁ = lc r u₂ + 2 * π * j → lc r u₁ = lc r u₂)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hJp : (Z s).run p = wp (lc r T)) {A : Curve} {χ : ℝ → ℝ} (k : Trk (Ph r.W T) A 0 1 (Z s) 0 p χ)
    (hAc : A.trace ⊆ closure half) (hA1 : A.run 1 = pole) (hden : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ τ ∈ Ioo a b, A.run τ ∈ half) :
    ∃ a b a' b' ζ x, Trk (Ph r.W t) (Z' s) a b (Z s) a' b' ζ ∧ x ∈ Ioo a b ∧ ζ x = p ∧ (Z' s).run x = wp (lc r' (T - t)) := by
  have hP := pre_of_ordered hZ.ord
  have hP' := pre_of_ordered S.is.ord
  have hJ : (Z s).Simple := (hP.walk s).1
  have hJ' : (Z' s).Simple := (hP'.walk s).1
  have hpI := Ioo_subset_Icc_self hp
  obtain ⟨κ', hκ'⟩ := exists_kap S.whole S.gen
  have L' := lift_ok S.whole S.gen v' S.start
  have hYc : (liftC r').trace ⊆ closure half := L'.2.2.2.2
  have hZc : (Z' s).trace ⊆ closure half := (hP'.back s).1.trans hYc
  have hκI : ∀ u, κ' u ∈ I := fun u => ⟨hκ'.zero ▸ hκ'.mono.monotone zero_le, (hκ'.lt u).le⟩
  have hcl' : ∀ u, wp (lc r' u) ∈ closure half := fun u => hYc (by rw [← hκ'.run]; exact run_mem _ (hκI u))
  have hcΦ := Ph_cont hA (T := t)
  have hL : ∀ u, Ph r.W t (wp (lc r' u)) = wp (lc r (t + u)) := fun u => by
    rw [later hA S.gen S.later]; unfold Ph; rw [ite_eq_right (wp_ne _), wc_wp]
  have hTt : t + (T - t) = T := add_tsub_cancel_of_le htT.le
  -- a neighbourhood off the past
  set P := (fun u => wp (lc r u)) '' Icc 0 t with hPd
  have hPc : IsClosed P := (isCompact_Icc.image (wp_cont.comp (lc_cont hA))).isClosed
  have hpP : (Z s).run p ∉ P := by
    rintro ⟨u, hu, e⟩
    exact hone u (hu.2.trans_lt htT) (wp_inj (e.trans hJp))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (((hPc.isOpen_compl.preimage (N17_2Window.continuous_run (Z s))).inter isOpen_Ioo).mem_nhds ⟨hpP, hp⟩)
  set a' := p - δ / 2 with ha'
  set b' := p + δ / 2 with hb'
  have hap : a' < p := by rw [ha']; linarith
  have hpb : p < b' := by rw [hb']; linarith
  have hnear : ∀ τ ∈ Icc a' b', (Z s).run τ ∉ P ∧ τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ => by
    have h1 : τ ∈ ball p δ := by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact hball h1
  have hnI : ∀ τ ∈ Icc a' b', τ ∈ I := fun τ hτ => Ioo_subset_Icc_self (hnear τ hτ).2
  have hlat : ∀ τ ∈ Icc a' b', ∃ y ∈ (Z' s).trace, Ph r.W t y = (Z s).run τ := fun τ hτ =>
    bank_later hw hA S hZ s (run_mem _ (hnI τ hτ)) (hnear τ hτ).1
  -- the times of the points from `p` on
  have hω : ∀ τ ∈ Icc p b', ∃ u ∈ Icc t T, (Z s).run τ = wp (lc r u) := fun τ hτ => by
    have hτ' : τ ∈ Icc a' b' := ⟨hap.le.trans hτ.1, hτ.2⟩
    obtain ⟨u, hu, e⟩ := visited hw hA hZ s hpI (hnI τ hτ') hτ.1 hJp
    exact ⟨u, ⟨not_lt.1 fun h => (hnear τ hτ').1 ⟨u, ⟨zero_le, h.le⟩, e.symm⟩, hu⟩, e⟩
  choose! ω hω1 hω2 using hω
  have hωp : ∀ u ≤ T, (Z s).run p = wp (lc r u) → u = T := fun u hu e => by
    by_contra hne
    exact hone u (lt_of_le_of_ne hu hne) (wp_inj (e.symm.trans hJp))
  have hωlt : ∀ τ ∈ Ioc p b', ω τ < T := fun τ hτ => by
    have hτ' : τ ∈ Icc p b' := ⟨hτ.1.le, hτ.2⟩
    refine lt_of_le_of_ne (hω1 τ hτ').2 fun e => hτ.1.ne ?_
    exact hJ hpI (hnI τ ⟨hap.le.trans hτ'.1, hτ'.2⟩) (hJp.trans (by rw [hω2 τ hτ', e]))
  have huniq : ∀ τ ∈ Ioc p b', ∀ y ∈ closure half, ∀ y' ∈ closure half, Ph r.W t y = (Z s).run τ → Ph r.W t y' = (Z s).run τ → y = y' := by
    intro τ hτ y hy y' hy' e e'
    have hτ' : τ ∈ Icc p b' := ⟨hτ.1.le, hτ.2⟩
    refine Ph_inj hA hy hy' (e.trans e'.symm) fun h0 => ?_
    have h1 : ph r.W t (N59_2Fin.wc y) = lc r (ω τ) := wp_inj (by
      rw [← hω2 τ hτ', ← e]; unfold Ph; rw [ite_eq_right h0])
    rw [h1]
    rintro ⟨u, hu, j, h2⟩
    refine (hnear τ ⟨hap.le.trans hτ'.1, hτ'.2⟩).1 ⟨u, ⟨zero_le, hu⟩, ?_⟩
    rw [hω2 τ hτ', hpre _ (hωlt τ hτ) u (hu.trans_lt htT) j h2]
  -- the preimages before `p`
  obtain ⟨ψ, c1, c2, c3, c4⟩ := trk_back k
  have hsubL : Icc a' p ⊆ Icc 0 p := Icc_subset_Icc_left (hnear a' ⟨le_rfl, hap.le.trans hpb.le⟩).2.1.le
  have hL2 : ∀ σ ∈ I, Ph r.W t (Ph r'.W (T - t) (A.run σ)) = Ph r.W T (A.run σ) := fun σ hσ => by
    rw [← Ph_add hA S.gen S.later _ (hAc (run_mem _ hσ)), hTt]
  have hψp : ψ p = 1 := by have := c4 1 ⟨zero_le_one, le_rfl⟩; rwa [k.right] at this
  have hσ₀ : ψ a' < 1 := by rw [← hψp]; exact c2 (hsubL ⟨le_rfl, hap.le⟩) (hsubL ⟨hap.le, le_rfl⟩) hap
  have hσ₀0 : 0 ≤ ψ a' := (c3 a' (hsubL ⟨le_rfl, hap.le⟩)).1.1
  have hG : ContinuousOn (fun σ => Ph r'.W (T - t) (A.run σ)) I :=
    (Ph_cont S.gen).comp (N17_2Window.continuous_run A).continuousOn fun σ hσ => hAc (run_mem _ hσ)
  have hmemL : ∀ σ ∈ Icc (ψ a') 1, Ph r'.W (T - t) (A.run σ) ∈ (Z' s).trace := by
    have hfree : ∀ σ ∈ Icc (ψ a') 1, A.run σ ∈ half → Ph r'.W (T - t) (A.run σ) ∈ (Z' s).trace := fun σ hσ hh => by
      have hσI : σ ∈ I := ⟨hσ₀0.trans hσ.1, hσ.2⟩
      have h1 : χ σ ∈ Icc a' b' := by
        refine ⟨?_, (k.maps hσI).2.trans hpb.le⟩
        rw [← (c3 a' (hsubL ⟨le_rfl, hap.le⟩)).2]; exact (k.le_iff (c3 a' (hsubL ⟨le_rfl, hap.le⟩)).1 hσI).2 hσ.1
      obtain ⟨y, hy, e⟩ := hlat _ h1
      have h2 := Ph_half S.gen (T := T - t) hh
      rw [Ph_inj hA (subset_closure h2) (hZc hy) (by rw [hL2 σ hσI, e, k.run σ hσI]) fun _ => half_free hA h2]
      exact hy
    intro σ hσ
    have h1 : σ ∈ closure {σ | σ ∈ Icc (ψ a') 1 ∧ A.run σ ∈ half} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      have h2 : max (ψ a') (σ - ε) < min 1 (σ + ε) := max_lt (lt_min hσ₀ (by linarith [hσ.1])) (lt_min (by linarith [hσ.2]) (by linarith))
      obtain ⟨τ, h3, h4⟩ := hden _ _ (hσ₀0.trans (le_max_left _ _)) h2 (min_le_left _ _)
      refine ⟨τ, ⟨⟨(le_max_left _ _).trans h3.1.le, h3.2.le.trans (min_le_left _ _)⟩, h4⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [h3.2.trans_le (min_le_right _ _)], by linarith [(le_max_right _ _).trans_lt h3.1]⟩
    have h2 : ContinuousWithinAt (fun σ => Ph r'.W (T - t) (A.run σ)) {σ | σ ∈ Icc (ψ a') 1 ∧ A.run σ ∈ half} σ :=
      (hG σ ⟨hσ₀0.trans hσ.1, hσ.2⟩).mono fun x hx => ⟨hσ₀0.trans hx.1.1, hx.1.2⟩
    have h3 : closure ((fun σ => Ph r'.W (T - t) (A.run σ)) '' {σ | σ ∈ Icc (ψ a') 1 ∧ A.run σ ∈ half}) ⊆ (Z' s).trace :=
      closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact hfree x hx.1 hx.2) (N9_8.isClosed_trace _)
    exact h3 (h2.mem_closure_image h1)
  have hEp : Ph r'.W (T - t) (A.run (ψ p)) = wp (lc r' (T - t)) := by
    rw [hψp, hA1]; unfold Ph; rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _), N59_2Fin.wc_pole, ph_zero S.gen]
  -- the family of the preimages
  let E : ℝ → Sph := fun τ => if τ ≤ p then Ph r'.W (T - t) (A.run (ψ τ)) else wp (lc r' (ω τ - t))
  have hEL : ∀ τ ∈ Icc a' p, E τ = Ph r'.W (T - t) (A.run (ψ τ)) := fun τ hτ => ite_eq_left hτ.2
  have hER : ∀ τ ∈ Icc p b', E τ = wp (lc r' (ω τ - t)) := fun τ hτ => by
    rcases hτ.1.eq_or_lt with rfl | h
    · rw [hEL _ ⟨hap.le, le_rfl⟩, hEp, hωp _ (hω1 _ hτ).2 (hω2 _ hτ)]
    · exact ite_eq_right (not_le.2 h)
  have hΦR : ∀ τ ∈ Icc p b', Ph r.W t (wp (lc r' (ω τ - t))) = (Z s).run τ := fun τ hτ => by
    rw [hL, add_tsub_cancel_of_le (hω1 τ hτ).1, ← hω2 τ hτ]
  have hψI : ∀ τ ∈ Icc a' p, ψ τ ∈ Icc (ψ a') 1 := fun τ hτ => ⟨c2.monotoneOn (hsubL ⟨le_rfl, hap.le⟩) (hsubL hτ) hτ.1, (c3 τ (hsubL hτ)).1.2⟩
  have hcases : ∀ τ ∈ Icc a' b', τ ∈ Icc a' p ∨ τ ∈ Ioc p b' := fun τ hτ => (le_or_gt τ p).imp (fun h => ⟨hτ.1, h⟩) fun h => ⟨h, hτ.2⟩
  have hΦ : ∀ τ ∈ Icc a' b', Ph r.W t (E τ) = (Z s).run τ := fun τ hτ => by
    rcases hcases τ hτ with h | h
    · rw [hEL τ h, hL2 _ (c3 τ (hsubL h)).1, ← k.run _ (c3 τ (hsubL h)).1, (c3 τ (hsubL h)).2]
    · rw [hER τ ⟨h.1.le, h.2⟩, hΦR τ ⟨h.1.le, h.2⟩]
  have hmem : ∀ τ ∈ Icc a' b', E τ ∈ (Z' s).trace := fun τ hτ => by
    rcases hcases τ hτ with h | h
    · rw [hEL τ h]; exact hmemL _ (hψI τ h)
    · obtain ⟨y, hy, e⟩ := hlat τ hτ
      rw [huniq τ h (E τ) (by rw [hER τ ⟨h.1.le, h.2⟩]; exact hcl' _) y (hZc hy) (hΦ τ hτ) e]; exact hy
  have hEc : ContinuousOn E (Icc a' b') := by
    rw [← Icc_union_Icc_eq_Icc hap.le hpb.le]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine (hG.comp (c1.mono hsubL) fun τ hτ => ?_).congr hEL
      exact (c3 τ (hsubL hτ)).1
    · intro τ₁ hτ₁
      refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
      have hUm : ∀ᶠ τ in (U : Filter ℝ), τ ∈ Icc p b' := hU self_mem_nhdsWithin
      obtain ⟨u, hu, hu2⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map ω) (hUm.mono fun τ hτ => hω1 τ hτ)
      have hu3 : Tendsto ω U (𝓝 u) := hu2
      have h1 : Tendsto (fun τ => (Z s).run τ) U (𝓝 (wp (lc r u))) :=
        (((wp_cont.comp (lc_cont hA)).tendsto u).comp hu3).congr' (hUm.mono fun τ hτ => (hω2 τ hτ).symm)
      have h2 : Tendsto (fun τ => (Z s).run τ) U (𝓝 ((Z s).run τ₁)) :=
        ((N17_2Window.continuous_run (Z s)).tendsto τ₁).mono_left (hU.trans nhdsWithin_le_nhds)
      have h3 := tendsto_nhds_unique h2 h1
      have h4 : Tendsto E U (𝓝 (wp (lc r' (u - t)))) :=
        (((wp_cont.comp ((lc_cont S.gen).comp (continuous_id.sub continuous_const))).tendsto u).comp hu3).congr' (hUm.mono fun τ hτ => (hER τ hτ).symm)
      have h5 : wp (lc r' (u - t)) = E τ₁ := by
        rw [hER τ₁ hτ₁]
        rcases hτ₁.1.eq_or_lt with rfl | h
        · rw [hωp u hu.2 h3, hωp _ (hω1 _ hτ₁).2 (hω2 _ hτ₁)]
        · exact huniq τ₁ ⟨h, hτ₁.2⟩ _ (hcl' _) _ (hcl' _) (by rw [hL, add_tsub_cancel_of_le hu.1, h3]) (hΦR τ₁ hτ₁)
      rw [← h5]; exact h4
  -- the clock
  have hex : ∀ τ ∈ Icc a' b', ∃ x ∈ I, (Z' s).run x = E τ := fun τ hτ => by obtain ⟨x, hx, e⟩ := hmem τ hτ; exact ⟨x, hx, e⟩
  choose! β hβ1 hβ2 using hex
  have hβc := clock_cont hJ' hEc hβ1 hβ2
  have hab := hap.trans hpb
  have mp : p ∈ Icc a' b' := ⟨hap.le, hpb.le⟩
  have mb : b' ∈ Icc a' b' := ⟨hab.le, le_rfl⟩
  have hβi : InjOn β (Icc a' b') := fun τ hτ τ' hτ' e => hJ (hnI τ hτ) (hnI τ' hτ') (by rw [← hΦ τ hτ, ← hΦ τ' hτ', ← hβ2 τ hτ, ← hβ2 τ' hτ', e])
  have hEp' : E p = wp (lc r' (T - t)) := (hEL p ⟨hap.le, le_rfl⟩).trans hEp
  have hmono : StrictMonoOn β (Icc a' b') := by
    refine (hβc.strictMonoOn_of_injOn_Icc' hab.le hβi).resolve_right fun hanti => ?_
    have h1 : β b' < β p := hanti mp mb hpb
    have h2 := ((hP'.back s).2 _ (run_mem _ (hβ1 b' mb)) _ (run_mem _ (hβ1 p mp))).1 ((prec_iff hJ' (hβ1 b' mb) (hβ1 p mp)).2 h1.le)
    rw [hβ2 b' mb, hβ2 p mp] at h2
    have mb' : b' ∈ Icc p b' := ⟨hpb.le, le_rfl⟩
    have h3 : (liftC r').firstTime {E b'} ≤ κ' (ω b' - t) := N4_1.firstTime_le (hκI _) (by rw [hκ'.run, ← hER b' mb']; exact mem_singleton _)
    have h4 := h2.2.2.trans h3
    obtain ⟨u, hu⟩ := hκ'.surj _ ⟨(N4_1.firstTime_mem (liftC r') {E p}).1, h4.trans_lt (hκ'.lt _)⟩
    have h5 : wp (lc r' u) = wp (lc r' (T - t)) := by rw [← hκ'.run, hu, first_run h2.1, hEp']
    have h6 : u ≤ ω b' - t := hκ'.mono.le_iff_le.1 (hu ▸ h4)
    have h7 : lc r (t + u) = lc r T := wp_inj (by rw [← hL, h5, hL, hTt])
    refine hone (t + u) ?_ h7
    calc t + u ≤ t + (ω b' - t) := by gcongr
      _ = ω b' := add_tsub_cancel_of_le (hω1 b' mb').1
      _ < T := hωlt b' ⟨hpb, le_rfl⟩
  obtain ⟨ζ, hζ, hζ'⟩ := trk_of_clock (Φ := Ph r.W t) hJ hab (hnI a' ⟨le_rfl, hab.le⟩) (hnI b' mb) hβc hmono hβ1 fun τ hτ => by rw [hβ2 τ hτ, hΦ τ hτ]
  exact ⟨_, _, _, _, ζ, β p, hζ, ⟨hmono ⟨le_rfl, hab.le⟩ mp hap, hmono mp mb hpb⟩, hζ' p mp, (hβ2 p mp).trans hEp'⟩

end IGBlueprint.Lib.N65_3Fin
