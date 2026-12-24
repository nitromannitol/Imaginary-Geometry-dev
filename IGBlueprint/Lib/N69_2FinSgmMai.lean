import IGBlueprint.Lib.N69_2FinSgmFld
import IGBlueprint.Lib.N69_2FinSgmMat
import IGBlueprint.Lib.N69_2FinStaSea
import IGBlueprint.Lib.N69_2FinStaPla

/-!
# Node 69.2, `SeamGerm`: the left bank starts at the seam as the left walk of the first copy

**`seamGerm`**. Up to a time after the seam the two banks run along the walls of a plane field (`wall_ae`); the first copy is at the seam a half disc in a lens of the lower wall
(`seam_disc`), and its left walk runs there along the upper wall (`seam_smp`), as the left bank does (`seam_match`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.Lib.N29_8Geo (Pair)
open IGBlueprint.Lib.N60_4Fin (run_cont)
open IGBlueprint.Lib.N69_1Fin (ctr ctr_mem lo up trn)
open IGBlueprint.Lib.N69_4Fin (Qs qs_compact qs_convex qs_ctr qs_sub pair_ae side_det two_lgc seed_sector)

variable {K : ℝ} {a : Arrival} {Ψ : SphereMap} {u : ℂ} {k : ℤ} {S Z : Curve} {l T b : ℝ} {L : ℝ → ℂ} {κ : ℝ → ℝ}

theorem near_seam (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) : ∃ δ > 0, Near a δ := by
  obtain ⟨δ, hδ, h⟩ := zero_near hz
  refine ⟨δ, hδ, fun x hx hxd => ?_⟩
  obtain ⟨h1, h2⟩ := h x hx hxd
  have hm := h1.slit
  exact ⟨imR a 0 x, Rm_real h1.fin, fun h3 => ⟨by nlinarith, hm.2⟩, fun h3 => ⟨hm.1, by nlinarith⟩⟩

/-- **The bank stays in the open half-plane until a time after the seam.** -/
theorem half_long (hZ : Z.Simple) (hZc : Z.trace ⊆ closure half) (hT : T ∈ Ico (0 : ℝ) 1) (hy : Z.run T ∈ half) (hg : beforeGenuine Z (Z.run T)) :
    ∃ b ∈ Ioo T 1, ∀ r ∈ Ioc 0 b, Z.run r ∈ half := by
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1, hT.2.le⟩
  have h1 : ∀ r ∈ Ioo 0 T, Z.run r ∈ half := fun r hr => by
    have h2 : Z.run r ∈ (Z.through {Z.run T}).openTrace := by
      have hd : r / T ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hr.1 (hr.1.trans hr.2), (div_lt_one (hr.1.trans hr.2)).2 hr.2⟩
      refine ⟨r / T, hd, ?_⟩
      show (Z.part 0 (Z.firstTime {Z.run T})).run _ = _
      rw [N15_1.firstTime_run hZ hTI, N48_3Fin.part_run Z hTI (Ioo_subset_Icc_self hd), mul_div_cancel₀ _ (hr.1.trans hr.2).ne']
    by_contra hn
    refine disjoint_left.1 hg.2 h2 ?_
    rw [N1_1.isOpen_half.frontier_eq]
    exact ⟨hZc ⟨r, ⟨hr.1.le, hr.2.le.trans hT.2.le⟩, rfl⟩, hn⟩
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 ((run_cont Z).continuousAt.preimage_mem_nhds (N1_1.isOpen_half.mem_nhds hy))
  have hm : 0 < min ε (1 - T) := lt_min hε (by linarith [hT.2])
  refine ⟨T + min ε (1 - T) / 2, ⟨by linarith, by linarith [min_le_right ε (1 - T)]⟩, fun r hr => ?_⟩
  rcases lt_or_ge r T with h | h
  · exact h1 r ⟨hr.1, h⟩
  · exact h2 (by rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hr.2, min_le_left ε (1 - T)])

/-- The run of the stem from the run of the bank. -/
theorem rn_stem {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hZS : Z.part 0 σ = S) (hb1 : b ≤ 1) (h : Rn u k Z L (σ * b) κ) :
    Rn u k S L b (fun s => κ (σ * s)) := by
  have e : ∀ s ∈ Ioc 0 b, S.run s = Z.run (σ * s) := fun s hs => by
    rw [← hZS]; exact N48_3Fin.part_run Z (Ioo_subset_Icc_self hσ) ⟨hs.1.le, hs.2.trans hb1⟩
  have hm : ∀ s ∈ Ioc 0 b, σ * s ∈ Ioc 0 (σ * b) := fun s hs => ⟨mul_pos hσ.1 hs.1, mul_le_mul_of_nonneg_left hs.2 hσ.1.le⟩
  refine ⟨fun s hs => by rw [e s hs]; exact h.half _ (hm s hs), fun s hs => by rw [e s hs]; exact h.eq _ (hm s hs),
    fun s hs t ht hst => h.mono (hm s hs) (hm t ht) (mul_lt_mul_of_pos_left hst hσ.1), fun r hr => ?_⟩
  obtain ⟨s, hs, e'⟩ := h.surj r hr
  refine ⟨s / σ, ⟨div_pos hs.1 hσ.1, (div_le_iff₀ hσ.1).2 (by rw [mul_comm]; exact hs.2)⟩, ?_⟩
  rw [mul_div_cancel₀ _ hσ.1.ne']; exact e'

/-- **`SeamGerm`.** -/
theorem seamGerm (I : N68_1Fin.Inps) : SeamGerm := by
  intro K w u hK hw hu
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  have hk : flowing (dual K) := N19_1Cor.dual_flow hK.1
  obtain ⟨C, hC, hR, hrd⟩ := N62_8Fin.rigidStep hk
  have hsec := seed_sector hK
  have hσ0 : 0 < (sd (dual K)).σ := (N40_3Fin.sigma_facts hsec).1
  have hrσ : (sd (dual K)).r / (sd (dual K)).σ = 2 * π := by
    rw [div_eq_iff hσ0.ne']; exact N29_11Fin.sd_r hk
  have hA := pair_ae hK (N47_2Fin.outerSteps_valid K w) (ctr_mem hu) (ι := ℕ) (Q := Qs u) qs_compact
    (fun n => ((qs_convex n).isPathConnected ⟨_, qs_ctr hu n⟩).isConnected) (qs_ctr hu) (qs_sub hu)
  obtain ⟨E, -, hE⟩ := low_good (w := w) hK hw hu hz
  filter_upwards [N65_4Fin.out_ae w hA, (I.h66 K w u hK hw hu).1.2.2, (I.h66 K w u hK hw hu).2, bank_ctx I hK hw hu hz, hE,
    wall_ae I.h66 hK hw hu (lens_ae (p := sd (dual K)) hsec hrσ hC), low_smp hK hw hu hC] with g hg h1 h2 g5 g6 g7 g8 hgen l Ψ hS hU i hi s hi0 hs0 T hT hTy
  subst hi0; subst hs0
  obtain ⟨-, φ, B⟩ := g5 hgen .left
  obtain ⟨-, φ', B'⟩ := g5 hgen .right
  obtain ⟨σ, hσ, hZS⟩ := B'.stem rfl
  have G := g6 _ _ hS
  obtain ⟨-, hX, -, -, hO⟩ := h1.1
  rw [src_seam hS] at hTy
  set a := low K w u g with ha
  set Z := geometricBanks K w u g with hZ
  -- the left bank after the seam
  obtain ⟨b', hb', hhl⟩ : ∃ b' ∈ Ioo T 1, ∀ r ∈ Ioc 0 b', (Z .left).run r ∈ half := by
    rcases seam_ends hS hU with h | h
    · have hT0 : T = 0 := B.simple ⟨hT.1, hT.2.le⟩ ⟨le_rfl, zero_le_one⟩ (by rw [hTy, h]; exact B.start.symm)
      obtain ⟨x, V, m, E, t, κ, -, W⟩ := g7 0
      have t0 := W.left.T0
      refine ⟨t .left / 2, ⟨by rw [hT0]; linarith, by linarith [W.left.T1]⟩, fun r hr => ?_⟩
      obtain ⟨k1, k2⟩ := W.left.half r ⟨hr.1, by linarith [hr.2]⟩
      rw [k2]; exact ⟨_, k1, rfl⟩
    · refine half_long B.simple B.sub hT (hTy ▸ h) (hTy ▸ ?_)
      exact side_det hu hO hX (fun n => by
        obtain ⟨a, c, S, hS⟩ := hg n
        refine two_lgc hu hO hX S hS fun s => ?_
        have e := h2 s
        unfold outwardArrival Arrival.stem at e
        simp only [add_sub_cancel_right] at e
        exact ⟨_, N4_1.firstTime_mem _ _, e⟩) h hU.common.1 hU.common.2
  -- the stem after the seam
  obtain ⟨s₁, hs₁, s₂, hs₂, e₁, e₂⟩ := seam_times hS hU
  obtain ⟨b, hb, hb1⟩ := exists_between (max_lt hs₁.2 hs₂.2)
  have hb0 : 0 < b := hs₁.1.trans_lt ((le_max_left _ _).trans_lt hb)
  have hσb : σ * b ≤ 1 := by nlinarith [hσ.1, hσ.2]
  have hhr : ∀ r ∈ Ioc 0 (σ * b), (Z .right).run r ∈ half := fun r hr => by
    have h3 : r / σ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hr.1 hσ.1, (div_lt_one hσ.1).2 (hr.2.trans_lt (by nlinarith [hσ.1]))⟩
    have h4 : (Z .right).run r = (stm K w u g).run (r / σ) := by
      rw [← hZS, N48_3Fin.part_run _ (Ioo_subset_Icc_self hσ) (Ioo_subset_Icc_self h3), mul_div_cancel₀ _ hσ.1.ne']
    rw [h4]; exact hS.inner ⟨_, h3, rfl⟩
  have hsub : ∀ s, (Z s).trace ⊆ Z.closed := fun s z hz => N66_1Fin.rim_closed Z (by cases s; exacts [Or.inl hz, Or.inr hz])
  have hco : ∀ s, ContinuousOn (coverOut u) (Z s).trace := fun s => (N49_5Fin.toOut_cont hu).comp_continuousOn (hO.2.1.mono (hsub s))
  obtain ⟨n, ir, il'⟩ := over_two hu (X := Z .right) (Y := Z .left) B'.start B.start (hco _) (hco _) hσb hb'.2.le hhr hhl
  obtain ⟨x, V, m, E, t, κ, ⟨p₁, p₂, hP, hsw, hlen⟩, W⟩ := g7 n
  have hlo : (lo K x).pos = p₁.tipLog := by
    show (sheets (sd (dual K)) (π / 2) (sectorWalls (sd (dual K)) (sectorField (sd (dual K)) x)).1 0).pos = _
    rw [hsw]; exact N29_7Fin.sheet_zero hP.old _ _
  have hup : (up K x).pos = p₂.tipLog := by
    show (sheets (sd (dual K)) (3 * π / 2) (sectorWalls (sd (dual K)) (sectorField (sd (dual K)) x)).2 0).pos = _
    rw [hsw]; exact N29_7Fin.sheet_zero hP.new _ _
  have tr : ∀ c : Passage, (trn m c).pos = deck (-(-m)) ∘ c.pos := fun c => by rw [neg_neg]; rfl
  have Rr : Rn u (-m) (Z .right) p₁.tipLog (σ * b) (κ .right) := by
    have h3 := W.right; have h4 := W.outR
    rw [tr, hlo] at h3 h4
    exact rn_of hu h3 hP.old.cont (qs_compact n).isClosed h4 (mul_pos hσ.1 hb0) ir
  have Rl : Rn u (-m) (Z .left) p₂.tipLog b' (κ .left) := by
    have h3 := W.left; have h4 := W.outL
    rw [tr, hup] at h3 h4
    exact rn_of hu h3 hP.new.cont (qs_compact n).isClosed h4 (hT.1.trans_lt hb'.1) il'
  obtain ⟨δ₀, hδ₀, hN⟩ := near_seam hS.slit
  obtain ⟨δ, q, s, t', D⟩ := seam_disc hu hS hU hP.old.line hb1 (rn_stem hσ hZS hb1.le Rr) ⟨hs₁.1, (le_max_left _ _).trans_lt hb⟩
    ⟨hs₂.1, (le_max_right _ _).trans_lt hb⟩ e₁ e₂ hδ₀ hN
  -- the first sample of the walk
  have hbv : (stp a 0).valid := stp_valid (i := 0) hS.slit (G.eb ▸ N47_2Fin.outerSteps_valid K w) (gap_ne hS.slit.mid)
  have hrdy : (N42_1Fin.turnW (dual K) ((stp a 0).word (dual K) 0 0) Side.left.θ).ready := by
    refine N42_1Fin.ready_iff.2 ⟨N42_1Fin.turnW_ordered (N5_2.word_ordered _ _ _ _) _, fun s => ?_⟩
    have h3 := zero_wts (a := a) hk hS.slit G.eθ hbv s
    have h3' : (N42_1Fin.turnW (dual K) ((stp a 0).word (dual K) 0 0) Side.left.θ).cum s 0 = π * chi (dual K) / lam (dual K) - 2 := h3
    have h4 : 0 < π * chi (dual K) / lam (dual K) := div_pos (mul_pos Real.pi_pos hσ0) (N42_1Fin.lam_pos hk.1)
    rw [h3']; linarith
  obtain ⟨c, hcC, hcc, hc0, p, hp, r, hr, hpr⟩ := g8 hS.hit 0 hi .left hrdy
  have hyV : coverOut u (Ψ (realPt a.seam)) ∈ pt '' points V := by
    rcases hT.1.eq_or_lt with h | h
    · have h3 : Ψ (realPt a.seam) = pt 0 := by rw [← hTy, ← h]; exact B.start
      rw [h3, N69_4Fin.cov_ctr hu]; exact ⟨_, W.sub (qs_ctr hu n), rfl⟩
    · rw [← hTy]; exact image_mono W.sub (il' T ⟨h, hb'.1.le⟩)
  obtain ⟨t₀, ht₀, τ, hτ, hrun⟩ := seam_smp hK hu hS hU G.ek G.eθ hbv hP D hlen (G.eh ▸ W.agr) hyV hR hrd hcC
  obtain ⟨t₁, ht₁, T', hT', he⟩ := seam_match hu hS hU D hP.new.line B.simple B.start hb'.2.le ⟨hT.1, hb'.1⟩ hTy Rl hc0 hcc ht₀ hτ hrun
  have hti := G.tri 0 hi
  have h3 := seam_agree hS hU B.simple hti.sL hti.hL.2.2 hcc hT.1 ht₁ hT' he hp hr hpr
  show ((Z .left).part T 1).initialAgreement ((wlkV K a 0 .left).map (outF a 0 Ψ))
  rw [outF_first]; exact h3

end IGBlueprint.Lib.N69_2Fin
