import IGBlueprint.Lib.N63_3FinCPic

/-!
# Node 63.3: the argument of an arc which comes to a wall

`arc_arg'`: near the contact the argument of `C` is the one of the arc `Z` plus the lift of the receiver, without a turn. This is `N62_8Fin.arc_arg` for an
arc `Z` which need not be a stage.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_3Fin (pairLift_mono pairLift_comp pairLift_add argOf_diff)
open IGBlueprint.Lib.N62_8Fin

variable {k θ v x₀ s' t' t₀ t κ : ℝ} {U : Window} {h : Fld U} {g : HField} {d : Receiver} {A C Z : Passage}
  {r₁ : ℝ} {L : ℂ → ℂ → ℝ} {ρ : ℝ → ℝ}

/-- **No turn at an earlier point.** -/
theorem no_turn' (hk : flowing k) (hG : Cmr k g Z t₀ t x₀ κ) (hP : Rcr k θ h g d v A C x₀ s' t')
    (hS : Seat d A U x₀ s' r₁ L ρ) {s₁ : ℝ} (hs₁ : t₀ ≤ s₁) (hs₁t : s₁ < t) {σ : ℝ → ℝ} (hσ : Cry d Z C s₁ t σ)
    (hz : ∀ r ∈ Icc s₁ t, Z.pos r - x₀ ∈ base r₁) (hB : ∀ r ∈ Icc s₁ t, Banked k h C (σ r)) :
    ∃ p ∈ secantDomain (Ico s₁ t), C.arg (σ p.1) (σ p.2) =
      Z.arg p.1 p.2 + L (Z.pos p.1 - x₀) (Z.pos p.2 - x₀) := by
  have hχ := chi_pos hk
  obtain ⟨r₀, hr₀, hup⟩ := hG.leaves s₁ t hs₁ hs₁t le_rfl
  have hr1 : r₀ ∈ Ioo t₀ t := ⟨by linarith [hr₀.1], hr₀.2⟩
  have hvr : Z.pos r₀ ∈ H := hup
  have hball : ∀ z : ℂ, z ∈ H ∩ ball (x₀ : ℂ) r₁ → z - x₀ ∈ halfDisk r₁ := fun z hz =>
    ⟨by have : 0 < z.im := hz.1; show 0 < (z - x₀).im; simpa using this,
      mem_ball_zero_iff.2 (by have := hz.2; rwa [mem_ball, dist_eq_norm] at this)⟩
  have hO : H ∩ ball (x₀ : ℂ) r₁ ∈ 𝓝 (Z.pos r₀) :=
    (N59_2Fin.isOpen_uh.inter isOpen_ball).mem_nhds ⟨hvr, by
      rw [mem_ball, dist_eq_norm]; exact (hz r₀ ⟨hr₀.1.le, hr₀.2.le⟩).2⟩
  obtain ⟨r, Φ, M, α, τ, hc, hα, hΦU, hτN⟩ := exists_left (hG.loc r₀ hr1) hO (Ioo_mem_nhds hr₀.1 hr₀.2)
  have hΦh : MapsTo Φ (halfDisk r) (H ∩ ball (x₀ : ℂ) r₁) := hΦU.mono_left half_sub_base
  have hadd : ∀ z : ℂ, (x₀ : ℂ) + (z - x₀) = z := fun z => by ring
  have hcap : MapsTo Φ (halfDisk r) (points d.cap) := fun z hz => by
    have := hS.cap (hball _ (hΦh hz)); dsimp only at this; rwa [hadd] at this
  have hrim : MapsTo Φ (base r) {z | pt z ∈ d.rim} := fun z hz => by
    have := hS.rim _ (half_sub_base (hball _ (hΦU hz))); rwa [hadd] at this
  have hLT : PairLift {z : ℂ | z - x₀ ∈ base r₁} (localCoord d.F) (fun z v => L (z - x₀) (v - x₀)) := by
    refine ⟨hS.chart.pair.1.comp (f := fun p : ℂ × ℂ => (p.1 - (x₀ : ℂ), p.2 - (x₀ : ℂ))) (by fun_prop)
      fun p hp => ⟨hp.1, hp.2.1, fun he => hp.2.2 (sub_left_injective he)⟩, fun z hz v hv hzv => ?_⟩
    have := hS.chart.pair.2 _ hz _ hv fun he => hzv (sub_left_injective he)
    simp only [seat, hadd, sub_sub_sub_cancel_right] at this
    exact this
  have hc' : SideChart C .left (σ r₀) r (localCoord d.F ∘ Φ) (fun z v => M z v + L (Φ z - x₀) (Φ v - x₀))
      (fun z => α z + d.arg (Φ z)) (σ ∘ τ) := by
    have hτI : MapsTo τ (Ioo (-r) r) (Icc s₁ t) := fun x hx => Ioo_subset_Icc_self (hτN hx)
    refine ⟨hc.pos, (coord_cont hP.maps hP.cont).comp hc.cont hrim, (coord_inj hP.maps hP.inj).comp hc.inj hrim,
      hP.diff.comp hc.diff hcap, pairLift_comp hc.pair hc.cont hLT fun z hz => half_sub_base (hball _ (hΦU hz)),
      fun z hz => (hc.diag z hz).add ?_, congrArg σ hc.at_, hσ.cont.comp hc.time hτI, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · have h1 := hS.chart.diag _ (hball _ (hΦh hz))
      rw [hadd] at h1
      refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : ContinuousAt (fun v => Φ v - x₀) z :=
          (hc.diff.continuousOn.continuousAt ((N26_2.isOpen_halfDisk r).mem_nhds hz)).sub continuousAt_const
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((N26_2.isOpen_halfDisk r).mem_nhds hz)] with v hv hv'
        intro he
        exact hv (hc.inj (half_sub_base hv') (half_sub_base hz) (sub_left_injective he))
    · have h1 := hc.mono hx hy hxy
      simp only [Side.opp, Side.sign, one_mul] at h1 ⊢
      exact hσ.mono (hτI hx) (hτI hy) h1
    · have h1 := hσ.mem _ (hτI hx)
      refine ⟨h1.2.1, ?_⟩
      have h2 : Φ x = Z.pos (τ x) := (hc.mem x hx).2
      show value (d.F (pt (Φ x))) = _
      rw [h2, h1.2.2]; rfl
  obtain ⟨m₁, hm₁, k1⟩ := hG.bank r₀ hr1 hup .left r Φ M α τ hc fun z hz => (hΦh hz).1
  obtain ⟨m₂, hm₂, k2⟩ := hB r₀ ⟨hr₀.1.le, hr₀.2.le⟩ .left r _ _ _ _ hc' fun z hz =>
    value_mem hP.maps (hrim (half_sub_base hz))
  set m := min m₁ m₂ with hm
  have hm0 : 0 < m := lt_min hm₁.1 hm₂.1
  have hsub : ∀ {e : ℝ}, e ≤ r → halfDisk e ⊆ halfDisk r := fun he z hz => ⟨hz.1, ball_subset_ball he hz.2⟩
  have hx : ∀ {e : ℝ}, m ≤ e → -(m / 2) ∈ Ioo (-e) e ∧ m / 2 ∈ Ioo (-e) e := fun he =>
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hxy : -(m / 2) < m / 2 := by linarith
  have hmr : m ≤ r := (min_le_left _ _).trans hm₁.2
  have j1 := bv_shrink (U := hWin) (m := m) (min_le_left _ _) (hc.diff.mono (hsub hm₁.2)) (hc.inj.mono ((hsub hm₁.2).trans half_sub_base))
    (fun z hz => (hΦh (hsub hm₁.2 hz)).1) (hα.1.mono (hsub hm₁.2))
    (k1 _ (hx (min_le_left _ _)).1 _ (hx (min_le_left _ _)).2 hxy)
  have j2 := bv_shrink (m := m) (min_le_right _ _) (hc'.diff.mono (hsub hm₂.2)) (hc'.inj.mono ((hsub hm₂.2).trans half_sub_base))
    (fun z hz => value_mem hP.maps (hrim (half_sub_base (hsub hm₂.2 hz))))
    ((hα.1.add (hP.lift.1.comp hc.diff.continuousOn hcap)).mono (hsub hm₂.2))
    (k2 _ (hx (min_le_right _ _)).1 _ (hx (min_le_right _ _)).2 hxy)
  have hsm := hsub hmr
  rw [← cap_pts m] at hsm
  rw [coord_change hP.diff ((coord_inj hP.maps hP.inj).mono (cap_rim hP.pos))
    (fun z hz => value_mem hP.maps (cap_rim hP.pos hz)) hP.lift hP.field (V := hCap m) (hc.diff.mono hsm)
    (hc.inj.mono (hsm.trans half_sub_base)) (hcap.mono_left hsm) (hα.1.mono hsm)] at j1
  have j3 := N59_2Fin.boundaryValue_unique isOpen_Ioo (nonempty_Ioo.2 (by linarith)) j1 (bv_shift (c := θ * chi k) j2)
  have ix := hx hmr
  have hlt : τ (-(m / 2)) < τ (m / 2) := by
    have := hc.mono ix.1 ix.2 hxy
    simpa only [Side.opp, Side.sign, one_mul] using this
  have hI := hτN ix.1
  have hI' := hτN ix.2
  have hσl := hσ.mono (Ioo_subset_Icc_self hI) (Ioo_subset_Icc_self hI') hlt
  refine ⟨(τ (-(m / 2)), τ (m / 2)), ⟨Ioo_subset_Ico_self hI, Ioo_subset_Ico_self hI', hlt⟩, ?_⟩
  have e1 : Φ ((-(m / 2) : ℝ) : ℂ) = Z.pos (τ (-(m / 2))) := (hc.mem _ ix.1).2
  have e2 : Φ ((m / 2 : ℝ) : ℂ) = Z.pos (τ (m / 2)) := (hc.mem _ ix.2).2
  have e3 : Z.offset = 0 := hG.off
  unfold bankHeight at j3
  simp only [Function.comp, e1, e2, e3, hP.offset, min_eq_left hlt.le, max_eq_right hlt.le, min_eq_left hσl.le,
    max_eq_right hσl.le] at j3
  have j4 : chi k * (C.arg (σ (τ (-(m / 2)))) (σ (τ (m / 2))) - (Z.arg (τ (-(m / 2))) (τ (m / 2)) +
      L (Z.pos (τ (-(m / 2))) - x₀) (Z.pos (τ (m / 2)) - x₀))) = 0 := by linarith
  have := (mul_eq_zero.1 j4).resolve_left hχ.ne'
  dsimp only
  linarith

/-- **The argument of the incoming arc.** -/
theorem arc_arg' (hk : flowing k) (hG : Cmr k g Z t₀ t x₀ κ) (hP : Rcr k θ h g d v A C x₀ s' t')
    (hS : Seat d A U x₀ s' r₁ L ρ) (hB : ∀ᶠ r in 𝓝 t', Banked k h C r) (hC : C.localArc t') {σ : ℝ → ℝ} (hσt : σ t = t')
    (hσ : Cry d Z C t₀ t σ) :
    ∃ s₁ ∈ Ico t₀ t, ∀ r ∈ Ico s₁ t,
      Z.pos r - x₀ ∈ base r₁ ∧ Z.pos r - x₀ ≠ 0 ∧ C.pos (σ r) = seat d x₀ (Z.pos r - x₀) ∧
      C.arg (σ r) t' = (Z.pos r - x₀).arg + κ + L (Z.pos r - x₀) 0 := by
  obtain ⟨e, he, -, -, -, hsec⟩ := hC
  have hst : t₀ < t := hG.lt
  have hvt : Z.pos t = x₀ := hG.at_
  have htI : t ∈ Icc t₀ t := ⟨hst.le, le_rfl⟩
  have hev : ∀ᶠ r in 𝓝[Icc t₀ t] t, ‖Z.pos r - x₀‖ < r₁ ∧ σ r ∈ Icc (t' - e) (t' + e) ∧ Banked k h C (σ r) := by
    have h1 : Tendsto (fun r => ‖Z.pos r - x₀‖) (𝓝[Icc t₀ t] t) (𝓝 0) := by
      have h2 := (hG.cont t htI).sub_const (x₀ : ℂ) |>.norm
      simp only [hvt, sub_self, norm_zero] at h2; exact h2
    have h2 := hσ.cont t htI
    rw [ContinuousWithinAt, hσt] at h2
    exact (h1.eventually (gt_mem_nhds hS.chart.pos)).and
      ((h2.eventually (Icc_mem_nhds (by linarith) (by linarith))).and (h2.eventually hB))
  obtain ⟨δ, hδ, hev⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set s₁ := max t₀ (t - δ / 2) with hs₁
  have hs₁t : s₁ < t := max_lt hst (by linarith)
  have hs₁0 : t₀ ≤ s₁ := le_max_left _ _
  have hsub : Icc s₁ t ⊆ Icc t₀ t := Icc_subset_Icc_left (le_max_left _ _)
  have hev' : ∀ r ∈ Icc s₁ t, ‖Z.pos r - x₀‖ < r₁ ∧ σ r ∈ Icc (t' - e) (t' + e) ∧ Banked k h C (σ r) := fun r hr =>
    hev ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, le_max_right t₀ (t - δ / 2)], hsub hr⟩
  have hσ₁ : Cry d Z C s₁ t σ := ⟨hσ.cont.mono hsub, hσ.mono.mono hsub, fun r hr => hσ.mem r (hsub hr)⟩
  have hz : ∀ r ∈ Icc s₁ t, Z.pos r - x₀ ∈ base r₁ := fun r hr =>
    ⟨by have := hG.up r (hsub hr); simpa using this, (hev' r hr).1⟩
  have hpos : ∀ r ∈ Icc s₁ t, C.pos (σ r) = seat d x₀ (Z.pos r - x₀) := fun r hr => by
    have h1 := (hσ₁.mem r hr).2.2
    show _ = value (d.F (pt ((x₀ : ℂ) + (Z.pos r - x₀))))
    rw [add_sub_cancel, h1]; rfl
  have hsec1 := hG.sec
  have hI1 : Ico s₁ t ⊆ Icc s₁ t := Ico_subset_Icc_self
  have hD : ∀ p ∈ secantDomain (Ico s₁ t), p ∈ secantDomain (Ico t₀ t) := fun p hp =>
    ⟨⟨hs₁0.trans hp.1.1, hp.1.2⟩, ⟨hs₁0.trans hp.2.1.1, hp.2.1.2⟩, hp.2.2⟩
  have hD' : ∀ p ∈ secantDomain (Icc s₁ t), (σ p.1, σ p.2) ∈ secantDomain (Icc (t' - e) (t' + e)) := fun p hp =>
    ⟨(hev' _ hp.1).2.1, (hev' _ hp.2.1).2.1, hσ₁.mono hp.1 hp.2.1 hp.2.2⟩
  have hdd : secantDomain (Ico s₁ t) ⊆ secantDomain (Icc s₁ t) := fun p hp => ⟨hI1 hp.1, hI1 hp.2.1, hp.2.2⟩
  have hne : ∀ p ∈ secantDomain (Icc s₁ t), Z.pos p.1 - x₀ ≠ Z.pos p.2 - x₀ := fun p hp he =>
    hp.2.2.ne (hG.inj (hsub hp.1) (hsub hp.2.1) (sub_left_injective he))
  have hv1 : ContinuousOn (fun p : ℝ × ℝ => Z.pos p.1 - (x₀ : ℂ)) (secantDomain (Icc s₁ t)) :=
    (hG.cont.comp continuousOn_fst fun p hp => hsub hp.1).sub continuousOn_const
  have hv2 : ContinuousOn (fun p : ℝ × ℝ => Z.pos p.2 - (x₀ : ℂ)) (secantDomain (Icc s₁ t)) :=
    (hG.cont.comp continuousOn_snd fun p hp => hsub hp.2.1).sub continuousOn_const
  have hCc : ContinuousOn (fun p : ℝ × ℝ => C.arg (σ p.1) (σ p.2)) (secantDomain (Icc s₁ t)) :=
    hsec.1.comp (f := fun p : ℝ × ℝ => (σ p.1, σ p.2)) ((hσ₁.cont.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hσ₁.cont.comp continuousOn_snd fun p hp => hp.2.1)) hD'
  have hLc : ContinuousOn (fun p : ℝ × ℝ => L (Z.pos p.1 - x₀) (Z.pos p.2 - x₀)) (secantDomain (Icc s₁ t)) :=
    hS.chart.pair.1.comp (f := fun p : ℝ × ℝ => (Z.pos p.1 - (x₀ : ℂ), Z.pos p.2 - (x₀ : ℂ)))
        (hv1.prodMk hv2) fun p hp => ⟨hz _ hp.1, hz _ hp.2.1, hne p hp⟩
  set K : ℝ × ℝ → ℝ := fun p => C.arg (σ p.1) (σ p.2) - (Z.arg p.1 p.2 + L (Z.pos p.1 - x₀) (Z.pos p.2 - x₀)) with hK
  have hKc : ContinuousOn K (secantDomain (Ico s₁ t)) := (hCc.mono hdd).sub ((hsec1.1.mono hD).add (hLc.mono hdd))
  have hKi : ∀ p ∈ secantDomain (Ico s₁ t), ∃ j : ℤ, K p = j * fullTurn := fun p hp => by
    have hp' := hdd hp
    have h1 := hsec.2 _ (hD' p hp')
    simp only [hpos _ hp'.1, hpos _ hp'.2.1] at h1
    have h2 := hsec1.2 p (hD p hp)
    exact argOf_diff h1 (pairLift_add hS.chart.pair (hz _ hp'.1) (hz _ hp'.2.1) (by rwa [sub_sub_sub_cancel_right]))
  obtain ⟨p, hp, hp0⟩ := no_turn' hk hG hP hS hs₁0 hs₁t hσ₁ hz fun r hr => (hev' r hr).2.2
  refine ⟨s₁, ⟨hs₁0, hs₁t⟩, fun r hr => ?_⟩
  have hrI : r ∈ Icc s₁ t := ⟨hr.1, hr.2.le⟩
  have htI' : t ∈ Icc s₁ t := ⟨hs₁t.le, le_rfl⟩
  have hrt : (r, t) ∈ secantDomain (Icc s₁ t) := ⟨hrI, htI', hr.2⟩
  refine ⟨hz r hrI, fun h0 => hne _ hrt (by rw [h0, hvt, sub_self]), hpos r hrI, ?_⟩
  have h2 : K p = 0 := by simp only [hK]; rw [hp0]; ring
  have h1 : ∀ r' ∈ Ioo r t, C.arg (σ r) (σ r') = Z.arg r r' + L (Z.pos r - x₀) (Z.pos r' - x₀) := fun r' hr' => by
    have h3 : K (r, r') = K p := N29_1.connected_turn_constant
      (N28_2Fin.convex_secant (convex_Ico _ _)).isPreconnected hKc hKi ⟨hr, ⟨hr.1.trans hr'.1.le, hr'.2⟩, hr'.1⟩ hp
    rw [h2] at h3; simp only [hK] at h3; linarith
  -- the limit at the contact
  have hin : Tendsto (fun r' : ℝ => (r, r')) (𝓝[<] t) (𝓝[secantDomain (Icc s₁ t)] (r, t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun r' : ℝ => (r, r')).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hr.2] with r' hr' using ⟨hrI, ⟨hr.1.trans hr'.1.le, hr'.2.le⟩, hr'.1⟩
  have l1 := (hCc _ hrt).tendsto.comp hin
  have l2 := (hG.fin r ⟨hs₁0.trans hr.1, hr.2⟩).add ((hLc _ hrt).tendsto.comp hin)
  have h4 := tendsto_nhds_unique (l1.congr' (by filter_upwards [Ioo_mem_nhdsLT hr.2] with r' hr' using h1 r' hr')) l2
  simp only [hσt, hvt, sub_self] at h4
  exact h4

end IGBlueprint.Lib.N63_3Fin
