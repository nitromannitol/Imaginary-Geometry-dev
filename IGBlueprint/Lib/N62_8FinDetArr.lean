import IGBlueprint.Lib.N62_8FinDetDsc
import IGBlueprint.Lib.N27_4FinClock

/-!
# Node 62.8: the incoming arc at the contact

`arc_arg`: near the contact the argument of `C` is the one of the stage plus the lift of the receiver, without a turn: the
two fields have the same flow line heights at an earlier point in the open half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N27_3Fin (pairLift_mono pairLift_comp pairLift_add argOf_diff)

variable {k θ q t x₀ s' t' : ℝ} {U : Window} {h : Fld U} {w : Word} {X : Stage} {g : HField} {d : Receiver} {A C : Passage}
  {S : Set Sample} {r₁ : ℝ} {L : ℂ → ℂ → ℝ} {ρ : ℝ → ℝ}

/-- The position of the stage. -/
def stand (X : Stage) (r : ℝ) : ℂ := value (X.path.run r)

theorem stand_pt (hG : StageGood k S w X g) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : X.path.run r = pt (stand X r) := by
  have h1 := hG.finite r hr
  unfold stand
  induction hp : X.path.run r using OnePoint.rec with
  | infty => exact absurd hp h1
  | coe z => rfl

theorem stand_cont (hG : StageGood k S w X g) : ContinuousOn (stand X) (Ico 0 1) := fun r hr => by
  have h1 := (N17_2Window.continuous_run X.path).continuousAt (x := r)
  rw [ContinuousAt, stand_pt hG hr] at h1
  have h3 : ContinuousAt value (pt (stand X r)) := OnePoint.continuousAt_coe.2 continuousAt_id
  exact (h3.tendsto.comp h1).mono_left nhdsWithin_le_nhds

theorem stand_inj (hG : StageGood k S w X g) : InjOn (stand X) (Ico 0 1) := fun r hr s hs he =>
  hG.inj hr hs (by rw [stand_pt hG hr, stand_pt hG hs, he])

theorem closed_im {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  have h1 : pt ⁻¹' closure half ⊆ closure H := by
    rw [show (closure half : Set Sph) = closure (pt '' H) from rfl]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage).trans
      (closure_mono (preimage_image_eq H OnePoint.coe_injective).subset)
  have h2 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have := h1 h
  rwa [h2] at this

theorem stand_up (hG : StageGood k S w X g) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : 0 ≤ (stand X r).im :=
  closed_im (by rw [← stand_pt hG hr]; exact hG.upper ⟨r, ⟨hr.1, hr.2.le⟩, rfl⟩)

theorem stand_zero (hG : StageGood k S w X g) : stand X 0 = 0 := by
  have h1 : X.path.run 0 = pt 0 := hG.start
  rw [stand, h1]; rfl

theorem stand_secants (hG : StageGood k S w X g) :
    liftedSecants (Ico 0 1) (stand X) (boundaryPassage k 0 X.path).arg ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, (boundaryPassage k 0 X.path).arg 0 r = (stand X r - stand X 0).arg :=
  Classical.epsilon_spec (p := fun a : ℝ → ℝ → ℝ =>
    liftedSecants (Ico 0 1) (stand X) a ∧ ∀ r ∈ Ioo (0 : ℝ) 1, a 0 r = (stand X r - stand X 0).arg)
    (N27_4Fin.exists_secants (stand_cont hG) (stand_inj hG) fun r hr => by
      rw [stand_zero hG, sub_zero]; exact stand_up hG hr)

theorem stand_local (hG : StageGood k S w X g) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (boundaryPassage k 0 X.path).localArc r := by
  set e := min r (1 - r) / 2 with he
  have h1 : e ≤ r / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
  have h2 : e ≤ (1 - r) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
  have h3 : Icc (r - e) (r + e) ⊆ Ioo 0 1 := fun x hx => ⟨by linarith [hx.1, hr.1], by linarith [hx.2, hr.2]⟩
  have h4 := h3.trans Ioo_subset_Ico_self
  exact ⟨e, half_pos (lt_min hr.1 (by linarith [hr.2])), h3, (stand_cont hG).mono h4, (stand_inj hG).mono h4,
    (stand_secants hG).1.1.mono fun p hp => ⟨h4 hp.1, h4 hp.2.1, hp.2.2⟩,
    fun p hp => (stand_secants hG).1.2 p ⟨h4 hp.1, h4 hp.2.1, hp.2.2⟩⟩

/-- **No turn at an earlier point.** -/
theorem no_turn (hk : flowing k) (hG : StageGood k S w X g) (hP : Picture k θ h w X g d q A C t x₀ s' t')
    (hS : Seat d A U x₀ s' r₁ L ρ) {s₁ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁t : s₁ < t) {σ : ℝ → ℝ} (hσ : Carried d X.path C s₁ t σ)
    (hz : ∀ r ∈ Icc s₁ t, stand X r - x₀ ∈ base r₁) (hB : ∀ r ∈ Icc s₁ t, Banked k h C (σ r)) :
    ∃ p ∈ secantDomain (Icc s₁ t), C.arg (σ p.1) (σ p.2) =
      (boundaryPassage k 0 X.path).arg p.1 p.2 + L (stand X p.1 - x₀) (stand X p.2 - x₀) := by
  have hχ := chi_pos hk
  obtain ⟨r₀, hr₀, hup⟩ := hG.leaves s₁ t hs₁ hs₁t hP.time.2
  have hr1 : r₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2, hP.time.2]⟩
  have hvr : stand X r₀ ∈ H := by
    rw [stand_pt hG ⟨hr1.1.le, hr1.2⟩] at hup
    obtain ⟨z, hz, he⟩ := hup
    rw [← pt_inj he]; exact hz
  have hball : ∀ z : ℂ, z ∈ H ∩ ball (x₀ : ℂ) r₁ → z - x₀ ∈ halfDisk r₁ := fun z hz =>
    ⟨by have : 0 < z.im := hz.1; show 0 < (z - x₀).im; simpa using this,
      mem_ball_zero_iff.2 (by have := hz.2; rwa [mem_ball, dist_eq_norm] at this)⟩
  have hO : H ∩ ball (x₀ : ℂ) r₁ ∈ 𝓝 ((boundaryPassage k 0 X.path).pos r₀) :=
    (N59_2Fin.isOpen_uh.inter isOpen_ball).mem_nhds ⟨hvr, by
      rw [mem_ball, dist_eq_norm]; exact (hz r₀ ⟨hr₀.1.le, hr₀.2.le⟩).2⟩
  obtain ⟨r, Φ, M, α, τ, hc, hα, hΦU, hτN⟩ := exists_left (stand_local (k := k) hG hr1) hO (Ioo_mem_nhds hr₀.1 hr₀.2)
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
      have h2 : Φ x = stand X (τ x) := (hc.mem x hx).2
      have h3 : τ x ∈ Ico (0 : ℝ) 1 := ⟨hs₁.trans (hτI hx).1, (hτI hx).2.trans_lt hP.time.2⟩
      show value (d.F (pt (Φ x))) = _
      rw [h2, ← stand_pt hG h3, h1.2.2]; rfl
  obtain ⟨m₁, hm₁, k1⟩ := hG.banked r₀ hr1 hup .left r Φ M α τ hc fun z hz => (hΦh hz).1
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
  refine ⟨(τ (-(m / 2)), τ (m / 2)), ⟨Ioo_subset_Icc_self hI, Ioo_subset_Icc_self hI', hlt⟩, ?_⟩
  have e1 : Φ ((-(m / 2) : ℝ) : ℂ) = stand X (τ (-(m / 2))) := (hc.mem _ ix.1).2
  have e2 : Φ ((m / 2 : ℝ) : ℂ) = stand X (τ (m / 2)) := (hc.mem _ ix.2).2
  have e3 : (boundaryPassage k 0 X.path).offset = 0 := by simp [boundaryPassage]
  unfold bankHeight at j3
  simp only [Function.comp, e1, e2, e3, hP.offset, min_eq_left hlt.le, max_eq_right hlt.le, min_eq_left hσl.le,
    max_eq_right hσl.le] at j3
  have j4 : chi k * (C.arg (σ (τ (-(m / 2)))) (σ (τ (m / 2))) - ((boundaryPassage k 0 X.path).arg (τ (-(m / 2))) (τ (m / 2)) +
      L (stand X (τ (-(m / 2))) - x₀) (stand X (τ (m / 2)) - x₀))) = 0 := by linarith
  have := (mul_eq_zero.1 j4).resolve_left hχ.ne'
  dsimp only
  linarith

/-- **The argument of the incoming arc.** -/
theorem arc_arg (hk : flowing k) (hG : StageGood k S w X g) (hP : Picture k θ h w X g d q A C t x₀ s' t')
    (hS : Seat d A U x₀ s' r₁ L ρ) (hB : ∀ᶠ r in 𝓝 t', Banked k h C r) (hC : C.localArc t') :
    ∃ s₁ ∈ Ico 0 t, ∃ σ, σ t = t' ∧ Carried d X.path C s₁ t σ ∧ ∀ r ∈ Ico s₁ t,
      stand X r - x₀ ∈ base r₁ ∧ stand X r - x₀ ≠ 0 ∧ C.pos (σ r) = seat d x₀ (stand X r - x₀) ∧
      C.arg (σ r) t' = (stand X r - x₀).arg + d.s.select π (-π) + L (stand X r - x₀) 0 := by
  obtain ⟨s₀, hs₀, σ, hσt, hσ⟩ := hP.incoming
  obtain ⟨e, he, -, -, -, hsec⟩ := hC
  have hst : s₀ < t := hs₀.2
  have ht1 := hP.time
  have h01 : ∀ r ∈ Icc s₀ t, r ∈ Ico (0 : ℝ) 1 := fun r hr => ⟨hs₀.1.trans hr.1, hr.2.trans_lt ht1.2⟩
  have hvt : stand X t = x₀ := by rw [stand, hP.at_]; rfl
  have hev : ∀ᶠ r in 𝓝[Icc s₀ t] t, ‖stand X r - x₀‖ < r₁ ∧ σ r ∈ Icc (t' - e) (t' + e) ∧ Banked k h C (σ r) := by
    have htI : t ∈ Icc s₀ t := ⟨hst.le, le_rfl⟩
    have h1 : Tendsto (fun r => ‖stand X r - x₀‖) (𝓝[Icc s₀ t] t) (𝓝 0) := by
      have h2 := ((stand_cont hG t (h01 t htI)).mono h01).sub_const (x₀ : ℂ) |>.norm
      simp only [hvt, sub_self, norm_zero] at h2; exact h2
    have h2 := hσ.cont t htI
    rw [ContinuousWithinAt, hσt] at h2
    exact (h1.eventually (gt_mem_nhds hS.chart.pos)).and
      ((h2.eventually (Icc_mem_nhds (by linarith) (by linarith))).and (h2.eventually hB))
  obtain ⟨δ, hδ, hev⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set s₁ := max s₀ (t - δ / 2) with hs₁
  have hs₁t : s₁ < t := max_lt hst (by linarith)
  have hs₁0 : 0 ≤ s₁ := hs₀.1.trans (le_max_left _ _)
  have hsub : Icc s₁ t ⊆ Icc s₀ t := Icc_subset_Icc_left (le_max_left _ _)
  have hev' : ∀ r ∈ Icc s₁ t, ‖stand X r - x₀‖ < r₁ ∧ σ r ∈ Icc (t' - e) (t' + e) ∧ Banked k h C (σ r) := fun r hr =>
    hev ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, le_max_right s₀ (t - δ / 2)], hsub hr⟩
  have hσ₁ : Carried d X.path C s₁ t σ := ⟨hσ.cont.mono hsub, hσ.mono.mono hsub, fun r hr => hσ.mem r (hsub hr)⟩
  have hz : ∀ r ∈ Icc s₁ t, stand X r - x₀ ∈ base r₁ := fun r hr =>
    ⟨by have := stand_up hG (h01 r (hsub hr)); simpa using this, (hev' r hr).1⟩
  have hpos : ∀ r ∈ Icc s₁ t, C.pos (σ r) = seat d x₀ (stand X r - x₀) := fun r hr => by
    have h1 := (hσ₁.mem r hr).2.2
    rw [stand_pt hG (h01 r (hsub hr))] at h1
    show _ = value (d.F (pt ((x₀ : ℂ) + (stand X r - x₀))))
    rw [add_sub_cancel, h1]; rfl
  have hsec1 := (stand_secants (k := k) hG).1
  set a := (boundaryPassage k 0 X.path).arg with ha
  have hD : ∀ p ∈ secantDomain (Icc s₁ t), p ∈ secantDomain (Ico (0 : ℝ) 1) := fun p hp =>
    ⟨h01 _ (hsub hp.1), h01 _ (hsub hp.2.1), hp.2.2⟩
  have hD' : ∀ p ∈ secantDomain (Icc s₁ t), (σ p.1, σ p.2) ∈ secantDomain (Icc (t' - e) (t' + e)) := fun p hp =>
    ⟨(hev' _ hp.1).2.1, (hev' _ hp.2.1).2.1, hσ₁.mono hp.1 hp.2.1 hp.2.2⟩
  have hne : ∀ p ∈ secantDomain (Icc s₁ t), stand X p.1 - x₀ ≠ stand X p.2 - x₀ := fun p hp he =>
    hp.2.2.ne (stand_inj hG (hD p hp).1 (hD p hp).2.1 (sub_left_injective he))
  have hv1 : ContinuousOn (fun p : ℝ × ℝ => stand X p.1 - (x₀ : ℂ)) (secantDomain (Icc s₁ t)) :=
    ((stand_cont hG).comp continuousOn_fst fun p hp => (hD p hp).1).sub continuousOn_const
  have hv2 : ContinuousOn (fun p : ℝ × ℝ => stand X p.2 - (x₀ : ℂ)) (secantDomain (Icc s₁ t)) :=
    ((stand_cont hG).comp continuousOn_snd fun p hp => (hD p hp).2.1).sub continuousOn_const
  set K : ℝ × ℝ → ℝ := fun p => C.arg (σ p.1) (σ p.2) - (a p.1 p.2 + L (stand X p.1 - x₀) (stand X p.2 - x₀)) with hK
  have hKc : ContinuousOn K (secantDomain (Icc s₁ t)) := by
    refine ContinuousOn.sub ?_ ((hsec1.1.mono hD).add ?_)
    · exact hsec.1.comp (f := fun p : ℝ × ℝ => (σ p.1, σ p.2)) ((hσ₁.cont.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hσ₁.cont.comp continuousOn_snd fun p hp => hp.2.1)) hD'
    · exact hS.chart.pair.1.comp (f := fun p : ℝ × ℝ => (stand X p.1 - (x₀ : ℂ), stand X p.2 - (x₀ : ℂ)))
        (hv1.prodMk hv2) fun p hp => ⟨hz _ hp.1, hz _ hp.2.1, hne p hp⟩
  have hKi : ∀ p ∈ secantDomain (Icc s₁ t), ∃ j : ℤ, K p = j * fullTurn := fun p hp => by
    have h1 := hsec.2 _ (hD' p hp)
    simp only [hpos _ hp.1, hpos _ hp.2.1] at h1
    have h2 := hsec1.2 p (hD p hp)
    exact argOf_diff h1 (pairLift_add hS.chart.pair (hz _ hp.1) (hz _ hp.2.1) (by rwa [sub_sub_sub_cancel_right]))
  obtain ⟨p, hp, hp0⟩ := no_turn hk hG hP hS hs₁0 hs₁t hσ₁ hz fun r hr => (hev' r hr).2.2
  refine ⟨s₁, ⟨hs₁0, hs₁t⟩, σ, hσt, hσ₁, fun r hr => ?_⟩
  have hrI : r ∈ Icc s₁ t := ⟨hr.1, hr.2.le⟩
  have htI : t ∈ Icc s₁ t := ⟨hs₁t.le, le_rfl⟩
  have hrt : (r, t) ∈ secantDomain (Icc s₁ t) := ⟨hrI, htI, hr.2⟩
  have h1 : K (r, t) = K p := N29_1.connected_turn_constant
    (N28_2Fin.convex_secant (convex_Icc _ _)).isPreconnected hKc hKi hrt hp
  have h2 : K p = 0 := by simp only [hK]; rw [hp0]; ring
  have h3 := arrive hsec1 (stand_secants (k := k) hG).2 (stand_zero hG) (fun u hu => stand_up hG hu) (s := d.s) ht1 hvt
    (hP.read.2.2.1 hP.base) (u := r) ⟨hs₁0.trans hr.1, hr.2⟩
  refine ⟨hz r hrI, fun h0 => hne _ hrt (by rw [h0, hvt, sub_self]), hpos r hrI, ?_⟩
  rw [h2] at h1
  simp only [hK, hσt, hvt, sub_self] at h1
  rw [h3] at h1
  linarith

end IGBlueprint.Lib.N62_8Fin
