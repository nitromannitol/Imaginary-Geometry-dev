import IGBlueprint.Lib.N27_4FinFut
import InteractingSLE.Spec.RealContact.TermK2Ends
import InteractingSLE.Foundations.Loewner.YuanCorollary13Tip
import InteractingSLE.Foundations.Loewner.Capacity
import InteractingSLE.Spec.Sec7.FanTipFiber

/-!
# Node 27.4: landings that approach a real visit

`landing_small`: for landings `r` that increase to a real visit `T`, the zipper at `r` carries one
fixed half disc into a small neighbourhood of the visited point, and the future of the strand after
`r` up to `T` is small.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.N42_1Fin
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)

variable {e : Side} {a b : Stage}

/-- A real point in the closure of the hull has been passed by a record. -/
theorem passed (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life}) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life)
    {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hc : (x : ℂ) ∈ closure (fwdHull a.toDrive.realDriver t)) :
    ∃ u ≤ t, NewRecord a s u ∧ |x| ≤ |(a.η u).re| := by
  have hwc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hdead : ¬ a.toDrive.exposed x t := fun h =>
    RealContact.Term.notMem_closure_fwdHull_of_alive hwc t.coe_nonneg h hc
  obtain ⟨r, hr⟩ : ∃ r, a.toDrive.swallows x r := by
    have hx' : 0 < s.sign * x := hx
    cases s
    · have h3 : 0 < -x := by simpa [Side.sign] using hx'
      obtain ⟨r, h4, h5, h6, h7⟩ := N2_6.exists_swallows_of_not_exposed (N15_2.negDrive a.toDrive)
        hW.neg (x := -x) (by show -a.W 0 < -x; rw [h0, neg_zero]; exact h3) (T := t)
        (fun h4 => hdead ((N15_2.exposed_negDrive _ _ _).1 h4)) ht
      exact ⟨r, h4, h5, fun h8 => h6 ((N15_2.exposed_negDrive _ _ _).2 h8),
        fun q hq => (N15_2.exposed_negDrive _ _ _).1 (h7 q hq)⟩
    · have h3 : 0 < x := by simpa [Side.sign] using hx'
      exact N2_6.exists_swallows_of_not_exposed a.toDrive hW (by rw [h0]; exact h3) hdead ht
  refine ⟨r, ?_, N2_8.swallow_record hg.1 hW h0 hi hx hr⟩
  by_contra h4
  exact hdead (hr.2.2.2 t (not_le.1 h4))

/-- On the receiving side the zipper of a landing runs along the open ray. -/
theorem Wedge.bank_real {Γ Δ : ℝ≥0 → ℂ} {xb : ℝ} {G F : ℂ → ℂ} {α β : ℂ → ℝ} {q : ℝ≥0 → ℂ}
    {ρ : ℝ≥0 → ℝ≥0} {r s₁ : ℝ≥0} {y₁ : ℝ} (hρ : Monotone ρ) (hq : ∀ τ, G (q τ) = Δ (ρ τ))
    (hm : Γ s₁ = Δ (ρ r)) (hF : LandingMap e F β q r y₁)
    (hW : Wedge e Γ Δ xb (G ∘ F) α s₁ (ρ r)) {t : ℝ} (ht : 0 < t) :
    ∃ y ≥ y₁, F ((-(e.sign * t) : ℝ) : ℂ) = ((-(e.sign * y) : ℝ) : ℂ) := by
  rcases hF.bank t ht with ⟨τ, hτ, h1⟩ | h1
  · exfalso
    obtain ⟨V, hV0, hV⟩ := hW.clock
    have h2 : V (-t) < 0 := by rw [← hV0]; exact V.strictMono (neg_lt_zero.2 ht)
    have h3 := hV (-t)
    rw [show e.sign * -t = -(e.sign * t) by ring] at h3
    have h4 : (ρ τ : ℝ) ≤ ρ r := hρ hτ.2
    have h5 : rim e Γ Δ s₁ (ρ r) xb (ρ r - ρ τ) = rim e Γ Δ s₁ (ρ r) xb (V (-t)) := by
      rw [← h3, rim_pos hm (by linarith), back_time, ← hq, h1]; rfl
    have h6 := hW.bank.simple h5
    linarith
  · exact h1

variable {w : Word}

theorem unzip_shift (h : Reg w a) (hl : a.life = ⊤) {r u : ℝ≥0} (hb : Later a r b) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) : a.unzip (r + u) z = a.unzip r (b.unzip u z) := by
  have hbl : b.life = ⊤ := by rw [hb.life, hl]; exact ENNReal.top_sub_coe
  show fwdMapInv a.toDrive.realDriver ((r + u : ℝ≥0) : ℝ) z = _
  rw [NNReal.coe_add, QuantumZipper.RS.fwdMapInv_add_shift (drv_cont h) (drv_zero h) r.coe_nonneg
    u.coe_nonneg hz]
  congr 1
  refine (Sec7.fwdMapInv_eqOn_of_eqOn (hb.drv.comp continuous_real_toNNReal) ?_ ?_ ?_ u.coe_nonneg
    (fun s hs => ?_) hz).symm
  · show b.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact hb.zero
  · exact QuantumZipper.RS.continuous_shiftDrive (drv_cont h) r
  · exact QuantumZipper.RS.shiftDrive_zero _ _
  · show b.W s.toNNReal = a.W ((r : ℝ) + s).toNNReal - a.W (r : ℝ).toNNReal
    rw [hb.shift _ (by rw [hbl]; exact ENNReal.coe_lt_top), Real.toNNReal_add r.coe_nonneg hs.1,
      Real.toNNReal_coe]

theorem Later.inj (h : Reg w a) (hl : a.life = ⊤) {r : ℝ≥0} (hr : 0 < r) (hb : Later a r b) :
    Function.Injective b.η := by
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life := fun t => by rw [hl]; exact le_top
  intro s s' hs
  have h1 := hb.tip h hr (by rw [hl]; exact ENNReal.coe_lt_top) s
  have h2 := hb.tip h hr (by rw [hl]; exact ENNReal.coe_lt_top) s'
  rw [hs, h2] at h1
  exact (add_left_cancel (h.inj (hall _)
    (hall _) h1)).symm

/-- The future of a strand that misses the ray `e` misses the ray `e`. -/
theorem Later.miss (h : Reg w a) (hl : a.life = ⊤) {r : ℝ≥0} (hr : 0 < r) (hb : Later a r b)
    (hn : NewRecord a e.opp r) (he : ∀ t, ∀ x ∈ e.ray, a.η t ≠ (x : ℂ)) (s : ℝ≥0) {x : ℝ}
    (hx : x ∈ e.ray) : b.η s ≠ (x : ℂ) := by
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life := fun t => by rw [hl]; exact le_top
  intro h1
  have h2 := hb.tip h hr (by rw [hl]; exact ENNReal.coe_lt_top) s
  obtain ⟨t, ht, rfl, -⟩ := mem_ray hx
  rw [h1] at h2
  rcases (landing_map h hr (by rw [hl]; exact le_top) hn).base t ht with ⟨τ, hτ, h3⟩ | ⟨y, hy, h3⟩
  · have h4 := h.inj (hall _) (hall _)
      (h3.trans h2)
    have h5 : s = 0 := by
      have h6 : r + s ≤ r := h4 ▸ hτ.2
      exact le_antisymm (by simpa using h6) bot_le
    rw [h5, hb.gen.1.1] at h1
    have h6 := Complex.ofReal_eq_zero.1 h1.symm
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact side_ne e h7
    · exact ht.ne' h7
  · exact he _ _ (ray_of hy) (h2.symm.trans h3)

theorem trace_small (hb : b.generated) (hW : Continuous b.W) (h0 : b.W 0 = 0) (hbl : b.life = ⊤)
    {u : ℝ≥0} {M : ℝ} (hM : ∀ s ≤ u, |b.W s| ≤ M) {s : ℝ≥0} (hs : s ≤ u) :
    ‖b.η s‖ ≤ M + 3 * Real.sqrt u := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 bot_le)
  have hs' : (s : ℝ) ≤ u := hs
  rcases eq_or_lt_of_le (bot_le : 0 ≤ s) with h1 | h1
  · subst h1
    rw [show b.η ⊥ = 0 from hb.1.1, norm_zero]; positivity
  have h2 : Tendsto (fwdMapInv b.toDrive.realDriver s) (𝓝[QuantumZipper.H] 0) (𝓝 (b.η s)) :=
    hb.1.tendsto_fwdMapInv_tip hW.continuousOn h0 (by rw [hbl]; exact ENNReal.coe_lt_top)
  have h3 := YuanCorollary13.mem_closure_fwdHull_of_tendsto (hW.comp continuous_real_toNNReal)
    (by show b.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact h0) (show (0 : ℝ) < s from h1) h2
  have h4 := QuantumZipper.CaraR.fwdHull_subset_closedBall (A := b.toDrive.realDriver)
    (hW.comp continuous_real_toNNReal) (show (0 : ℝ) < s from h1) (M := M) fun r hr =>
      hM _ (by rw [Real.toNNReal_le_iff_le_coe]; exact hr.2.trans hs')
  have h5 := closure_minimal h4 isClosed_closedBall h3
  rw [mem_closedBall_zero_iff] at h5
  linarith [Real.sqrt_le_sqrt hs']

/-- **Landings near a visit.** -/
theorem landing_small (h : Reg w a) (hl : a.life = ⊤) {T : ℝ≥0} (hT : 0 < T) (hn : NewRecord a e.opp T)
    (he : ∀ t, ∀ x ∈ e.ray, a.η t ≠ (x : ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ c > 0, ∃ r₀ < T, ∀ r, r₀ < r → r ≤ T → NewRecord a e.opp r →
      (∀ t > 0, ∃ y ≥ |(a.η r).re|, zipMap a r ((-(e.sign * t) : ℝ) : ℂ) = ((-(e.sign * y) : ℝ) : ℂ)) →
      ∀ b, Later a r b →
      (∀ z ∈ Hbar, ‖z‖ ≤ ρ → ‖zipMap a r z - a.η T‖ ≤ ε) ∧ ∀ s, r + s ≤ T → ‖b.η s‖ < c := by
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life := fun t => by rw [hl]; exact le_top
  have hallt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life := fun t => by rw [hl]; exact ENNReal.coe_lt_top
  have hLT := landing_map h hT (hall T) hn
  have h0b : (0 : ℂ) ∈ Hbar := by simpa using real_mem_Hbar 0
  obtain ⟨ρ₁, hρ₁, hFT⟩ : ∃ ρ₁ > 0, ∀ z ∈ Hbar, ‖z‖ < ρ₁ → ‖zipMap a T z - a.η T‖ < ε := by
    obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hLT.plate.cont 0 h0b) ε hε
    refine ⟨ρ₁, hρ₁, fun z hz hzn => ?_⟩
    have h2 := h1 hz (by rwa [dist_zero_right])
    rwa [dist_eq_norm, hLT.zero] at h2
  refine ⟨ρ₁ / 2, by positivity, fun c hc => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min (ρ₁ / 8) c / 100 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hm1 : 100 * m ≤ ρ₁ / 8 := by rw [hm]; linarith [min_le_left (ρ₁ / 8) c]
  have hm2 : 100 * m ≤ c := by rw [hm]; linarith [min_le_right (ρ₁ / 8) c]
  have hev : ∀ᶠ r : ℝ≥0 in 𝓝 T, |a.W r - a.W T| < m / 2 ∧ (T : ℝ) - r < m ^ 2 ∧ ‖a.η r - a.η T‖ < ε := by
    refine ((h.fr.1.tendsto T).eventually (Metric.ball_mem_nhds _ (half_pos hm0))).and
      (Eventually.and ?_ ?_)
    · have h1 : Tendsto (fun r : ℝ≥0 => (T : ℝ) - r) (𝓝 T) (𝓝 ((T : ℝ) - T)) :=
        (continuous_const.sub NNReal.continuous_coe).tendsto T
      rw [sub_self] at h1
      exact h1.eventually (gt_mem_nhds (by positivity))
    · filter_upwards [(h.cont.tendsto T).eventually (Metric.ball_mem_nhds _ hε)] with r hr
      exact (dist_eq_norm (a.η r) (a.η T)) ▸ hr
  obtain ⟨r₀, hr₀, hsub⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, hT⟩
  refine ⟨r₀, hr₀, fun r hr1 hr2 hrn hbk b hb => ?_⟩
  have hr0 : 0 < r := lt_of_le_of_lt bot_le hr1
  have hbl : b.life = ⊤ := by rw [hb.life, hl]; exact ENNReal.top_sub_coe
  have hballt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < b.life := fun t => by rw [hbl]; exact ENNReal.coe_lt_top
  have hbi : InjOn b.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ b.life} := (hb.inj h hl hr0).injOn
  obtain ⟨u, rfl⟩ : ∃ u, T = r + u := ⟨T - r, (add_tsub_cancel_of_le hr2).symm⟩
  have hM : ∀ s ≤ u, |b.W s| ≤ m := by
    intro s hs
    rw [hb.shift s (hballt s)]
    have h1 := (hsub ⟨hr1.trans_le (le_add_of_nonneg_right bot_le), add_le_add_right hs r⟩).1
    have h2 := (hsub ⟨hr1, hr2⟩).1
    have h3 : a.W (r + s) - a.W r = (a.W (r + s) - a.W (r + u)) - (a.W r - a.W (r + u)) := by ring
    rw [h3]
    linarith [abs_sub (a.W (r + s) - a.W (r + u)) (a.W r - a.W (r + u))]
  have hu : Real.sqrt u ≤ m := by
    have h1 := (hsub ⟨hr1, hr2⟩).2.1
    rw [NNReal.coe_add, add_sub_cancel_left] at h1
    exact Real.sqrt_le_iff.2 ⟨hm0.le, h1.le⟩
  refine ⟨?_, fun s hs => ?_⟩
  swap
  · have h1 := trace_small hb.gen hb.drv hb.zero hbl hM (le_of_add_le_add_left hs)
    linarith
  rcases eq_or_lt_of_le (bot_le : 0 ≤ u) with hu0 | hu0
  · subst hu0
    intro z hz hzn
    have h1 := hFT z hz (by linarith)
    rw [show r + ⊥ = r from add_zero r] at h1 ⊢
    exact h1.le
  have hp := hLT.tip.2
  have hLr := landing_map h hr0 (hall r) hrn
  have hF := hLr.plate
  have hVc : Continuous b.toDrive.realDriver := hb.drv.comp continuous_real_toNNReal
  have hV0 : b.toDrive.realDriver 0 = 0 := by
    show b.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact hb.zero
  have hVM : ∀ s ∈ Icc (0 : ℝ) u, |b.toDrive.realDriver s| ≤ m := fun s hs =>
    hM _ (Real.toNNReal_le_iff_le_coe.2 hs.2)
  have hKb : fwdHull b.toDrive.realDriver u ⊆ closedBall 0 (4 * m) :=
    (QuantumZipper.CaraR.fwdHull_subset_closedBall hVc (show (0 : ℝ) < u from hu0) hVM).trans
      (closedBall_subset_closedBall (by linarith))
  have hKH : fwdHull b.toDrive.realDriver u ⊆ QuantumZipper.H := fun z hz => hz.1
  have hHb : QuantumZipper.H ⊆ Hbar := fun z hz => (show (0 : ℝ) < z.im from hz).le
  have hclH : closure QuantumZipper.H = Hbar := QuantumZipper.CA.Car.closure_H_eq_Hbar
  have hoff : ∀ z ∈ QuantumZipper.H \ fwdHull b.toDrive.realDriver u, ‖z‖ < 3 / 4 * ρ₁ →
      ‖zipMap a r z - a.η (r + u)‖ < ε := by
    intro z hz hzn
    have h1 := norm_fwdMap_sub_self_le hVc hV0 u.coe_nonneg hVM hz ⟨u.coe_nonneg, le_rfl⟩
    have h2 : fwdMap b.toDrive.realDriver u z ∈ QuantumZipper.H :=
      Ito.im_fwdMap_pos hVc u.coe_nonneg hz ⟨u.coe_nonneg, le_rfl⟩
    have h3 : ‖fwdMap b.toDrive.realDriver u z‖ < ρ₁ := by
      linarith [norm_le_norm_add_norm_sub' (fwdMap b.toDrive.realDriver u z) z]
    have h4 := hFT _ (hHb h2) h3
    rwa [zip_eq h (hall _) h2, unzip_shift h hl hb h2,
      show b.unzip u (fwdMap b.toDrive.realDriver u z) = z from
        QuantumZipper.RS.fwdMapInv_fwdMap hVc hV0 u.coe_nonneg hz, ← zip_eq h (hall _) hz.1] at h4
  have hA : ∀ z ∈ Hbar, z ∈ closure (QuantumZipper.H \ fwdHull b.toDrive.realDriver u) →
      ‖z‖ ≤ ρ₁ / 2 → ‖zipMap a r z - a.η (r + u)‖ ≤ ε := by
    intro z hz hzc hzn
    have h1 := isOpen_ball.inter_closure (s := ball (0 : ℂ) (3 / 4 * ρ₁))
      ⟨mem_ball_zero_iff.2 (by linarith), hzc⟩
    have h2 := ((hF.cont z hz).mono fun y hy => hHb hy.2.1).mem_closure_image h1
    have h3 : zipMap a r z ∈ closedBall (a.η (r + u)) ε := by
      refine closure_minimal ?_ isClosed_closedBall h2
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_closedBall, dist_eq_norm]
      exact (hoff y hy.2 (mem_ball_zero_iff.1 hy.1)).le
    rwa [mem_closedBall, dist_eq_norm] at h3
  have hin : MapsTo (zipMap a r) (fwdHull b.toDrive.realDriver u)
      (fwdHull a.toDrive.realDriver (r + u : ℝ≥0)) := by
    intro k hk
    have hkH := hKH hk
    by_contra hcon
    have h1 := hF.up hkH
    have h2 : fwdMap a.toDrive.realDriver (r + u : ℝ≥0) (zipMap a r k) ∈ QuantumZipper.H :=
      Ito.im_fwdMap_pos (drv_cont h) (r + u).coe_nonneg ⟨h1, hcon⟩ ⟨(r + u).coe_nonneg, le_rfl⟩
    have h3 := unzip_shift h hl hb h2 (u := u)
    rw [show a.unzip (r + u) (fwdMap a.toDrive.realDriver (r + u : ℝ≥0) (zipMap a r k)) = zipMap a r k
      from QuantumZipper.RS.fwdMapInv_fwdMap (drv_cont h) (drv_zero h) (r + u).coe_nonneg ⟨h1, hcon⟩]
      at h3
    have h4 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hVc hV0 u.coe_nonneg h2
    rw [← zip_eq h (hall r) (show b.unzip u _ ∈ QuantumZipper.H from h4.1)] at h3
    exact h4.2 (hF.inj hkH h4.1 h3 ▸ hk)
  intro z hz hzn
  by_cases hzc : z ∈ closure (QuantumZipper.H \ fwdHull b.toDrive.realDriver u)
  · exact hA z hz hzc hzn
  have hzK : z ∈ closure (fwdHull b.toDrive.realDriver u) := by
    have h1 : z ∈ closure QuantumZipper.H := by rw [hclH]; exact hz
    rw [← Set.union_sdiff_cancel hKH, closure_union] at h1
    exact h1.resolve_right hzc
  have hKb' : closure (fwdHull b.toDrive.realDriver u) ⊆ Hbar := by
    rw [← hclH]; exact closure_mono hKH
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => zipMap a r z - a.η (r + u))
    (isBounded_closedBall.subset hKb)
    ⟨(hF.hol.mono hKH).sub_const _, (hF.cont.mono hKb').sub continuousOn_const⟩ (fun ζ hζ => ?_) hzK
  rw [frontier_eq_closure_inter_closure] at hζ
  have hζb := hKb' hζ.1
  by_cases hζc : ζ ∈ closure (QuantumZipper.H \ fwdHull b.toDrive.realDriver u)
  · refine hA ζ hζb hζc ?_
    have h1 := closure_minimal hKb isClosed_closedBall hζ.1
    rw [mem_closedBall_zero_iff] at h1
    linarith
  have him : ζ.im = 0 := by
    by_contra h1
    have h2 : ζ ∈ QuantumZipper.H := lt_of_le_of_ne hζb (Ne.symm h1)
    exact hζc (QuantumZipper.isOpen_H.inter_closure ⟨h2, hζ.2⟩)
  have hx : ζ = (ζ.re : ℂ) := Complex.ext (Complex.ofReal_re _).symm (him.trans (Complex.ofReal_im _).symm)
  have hrT := (hsub ⟨hr1, hr2⟩).2.2
  show ‖zipMap a r ζ - a.η (r + u)‖ ≤ ε
  rcases neg_or_pos e ζ.re with h0 | ⟨t, ht, h0⟩ | ⟨t, ht, h0⟩
  · rw [hx, h0, Complex.ofReal_zero, hLr.zero]; exact hrT.le
  · exfalso
    rw [hx, h0] at hζ
    obtain ⟨v, -, h1, -⟩ := passed hb.gen hb.drv hb.zero hbi (hballt u).le (ray_of ht) hζ.1
    refine hb.miss h hl hr0 hrn he v h1.2.1 (Complex.ext (Complex.ofReal_re _).symm ?_)
    rw [h1.1, Complex.ofReal_im]
  · obtain ⟨y, hy, h1⟩ := hbk t ht
    have h2 : zipMap a r ζ ∈ closure (fwdHull a.toDrive.realDriver (r + u : ℝ≥0)) := by
      refine closure_mono hin.image_subset ?_
      exact ((hF.cont ζ hζb).mono (hKH.trans hHb)).mem_closure_image hζ.1
    rw [hx, h0, h1] at h2 ⊢
    rcases eq_or_lt_of_le ((abs_nonneg _).trans hy) with hy0 | hy0
    · have h3 : |(a.η r).re| = 0 := le_antisymm (hy0 ▸ hy) (abs_nonneg _)
      have h4 := hLr.tip.2
      rw [h3] at h4
      rw [← hy0, ← h4]; exact hrT.le
    obtain ⟨v, hv, h3, h4⟩ := passed h.gen h.fr.1 h.zero h.inj (hall (r + u)) (opp_ray_of hy0) h2
    rw [abs_neg, side_abs, abs_of_pos hy0] at h4
    have h5 : |(a.η v).re| ≤ |(a.η (r + u)).re| := by
      rcases hv.eq_or_lt with h6 | h6
      · rw [h6]
      · have h7 := hn.2.2 v h6 h3.1
        rw [← abs_ray h3.2.1, ← abs_ray hn.2.1] at h7
        exact h7.le
    have h6 := hLr.tip.2
    rw [hp] at hrT ⊢
    rw [h6] at hrT
    have key : ∀ y y' : ℝ, ‖((-(e.sign * y) : ℝ) : ℂ) - ((-(e.sign * y') : ℝ) : ℂ)‖ = |y - y'| := by
      intro y y'
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show -(e.sign * y) - -(e.sign * y') = -(e.sign * (y - y')) by ring, abs_neg, side_abs]
    rw [key] at hrT ⊢
    have h7 := h4.trans h5
    rw [abs_of_nonpos (by linarith)]
    have h8 := (neg_le_abs _).trans_lt hrT
    linarith

end IGBlueprint.Lib.N27_4Fin
