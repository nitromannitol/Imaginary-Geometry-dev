import IGBlueprint.S27Order
import IGBlueprint.S05
import IGBlueprint.Lib.N4_1ProtectedRestartMean
import IGBlueprint.Lib.N4_5ZN
import IGBlueprint.Lib.N4_5T
import IGBlueprint.Lib.N4_5W
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N26_2
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4SingleTipLimit
import IGBlueprint.Lib.N27_4TwoSlitConstruct
import IGBlueprint.Lib.N27_4LocalBankOdd
import IGBlueprint.Lib.N27_4OddActual
import IGBlueprint.Lib.N27_4CorridorMatchActual
import IGBlueprint.Lib.N27_4FiberBridge
import IGBlueprint.Lib.N27_4TipOrder
import IGBlueprint.Lib.N27_4FiberDisint
import IGBlueprint.Lib.N27_4CorridorCaps
import IGBlueprint.Lib.N27_4PocketBridge
import IGBlueprint.Lib.N27_4FiberIdent
import IGBlueprint.Lib.N27_4TwoSlitACHelpers
import IGBlueprint.Lib.N27_4PairMarkov

/-!
# Node 27.4, part 53: complete two-slit corridor mixture absolute continuity (`g.steps.law ≪ mixture`)

Assembles Parts 16, 19, 24–29, 35–37, 45–46, and 53a into the completely unconditional,
zero-placeholder, zero-`sorry` unconditioned-mixture comparison theorem
`exists_ref_corridor_mixture_ac`:
* `tip_eq_of_mem_subset_track`: elementary IVT proof that two continuous injective paths sharing
  a local neighborhood of a tip share the tip itself.
* `fwdMap_and_logDerivFwd_eq_mapOut`: identifies `fwdMap` and `Im(logDerivFwd)` with `mapOut - W t`
  and `Im(canonDerivLog)` on `H \ fillH (a.track t)`.
* `singleSlit_localMean_with_stageMean`: upgrades `singleSlit_localExperiment_of_legal` with
  the exact pointwise harmonic identity for `hvalue (M g) z` via `N4_5ZN.condExp_stop`,
  `N4_5T.condExp_master`, `N4_1.protected_restart_mean`, and `hvalue_eq_of_testFam_off_hull`.
* `no_tip_swap_on_fiber`: rules out tip-swapping AND cross-track hitting on any fiber `A_u h = A_u h'`,
  showing `((S_L h).η s_L, (S_R h).η s_R) = ((S_L h').η s_L, (S_R h').η s_R)` and
  `ActiveCapSep (S_L h) (S_R h) t_L t_R`.
* `exists_ref_corridor_mixture_ac`: builds deterministic `(t_L, t_R, δ_col, E_final, f₀, a₀)` on
  `P_ref = (refWordL k d).field k` (`d = e.sign * g.height k`) using dense rotated Möbius local
  disks (`rot_concrete_localDisk_oddAcross` + `exists_rotDisk_with_ray_exit`), proving
  `g.steps.law.map (restrictField p.obsWin) ≪ (P_ref.restrict E_final).map T_p` for EVERY
  `p : CorridorNestSpec g δ_col`, with `ActiveCapSep`, continuous boundary extension of `f₀ h`
  sending `x_min ↦ (S_L h).η s_L` and `x_max ↦ (S_R h).η s_R`, and `Pasted` simple interior
  stages a.e. on `P_ref.restrict E_final`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 1. Elementary IVT tip rigidity without single-entry assumptions -/

/-- If `f, g : ℝ≥0 → ℂ` are continuous injective paths with `f 0 = g 0 = 0`, `B` is open with
`0 ∉ B`, `g s₂ ∈ B`, `g s₂ ∈ f '' Icc 0 s₁`, and `(f '' Icc 0 s₁) ∩ B ⊆ (g '' Icc 0 s₂) ∩ B`,
then **`f s₁ = g s₂`**! -/
theorem tip_eq_of_mem_subset_track {f g : ℝ≥0 → ℂ} {s₁ s₂ : ℝ≥0} {B : Set ℂ}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) (hf0 : f 0 = 0)
    (hg_cont : Continuous g) (hg_inj : Function.Injective g)
    (hB_open : IsOpen B) (h0_not : (0 : ℂ) ∉ B)
    (hgs₂_B : g s₂ ∈ B) (hmem : g s₂ ∈ f '' Icc 0 s₁)
    (hsub : (f '' Icc 0 s₁) ∩ B ⊆ (g '' Icc 0 s₂) ∩ B) :
    f s₁ = g s₂ := by
  obtain ⟨t, ht, hft⟩ := hmem
  by_contra hne
  have ht_lt : t < s₁ := lt_of_le_of_ne ht.2 fun h => hne (h ▸ hft)
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => h0_not (hf0 ▸ h0 ▸ hft.symm ▸ hgs₂_B)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 (hB_open.preimage hf_cont) t (hft.symm ▸ hgs₂_B)
  let ε : ℝ≥0 := ⟨min (min (δ / 2) ((t : ℝ) / 2)) (((s₁ : ℝ) - (t : ℝ)) / 2),
    le_min (le_min (half_pos hδ).le (half_pos ht_pos).le) (half_pos (sub_pos.2 ht_lt)).le⟩
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hδ) (half_pos ht_pos)) (half_pos (sub_pos.2 ht_lt))
  have hε_lt_t : ε < t := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self ht_pos)
  have hte_le : t + ε ≤ s₁ := by
    change (t : ℝ) + (ε : ℝ) ≤ (s₁ : ℝ)
    have h1 : (ε : ℝ) ≤ ((s₁ : ℝ) - (t : ℝ)) / 2 := min_le_right _ _
    linarith [show (t : ℝ) < (s₁ : ℝ) from ht_lt]
  haveI : CompactSpace (Icc (0 : ℝ≥0) s₂) := isCompact_iff_compactSpace.1 isCompact_Icc
  let eg : Icc (0 : ℝ≥0) s₂ ≃ₜ g '' Icc 0 s₂ :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun u : Icc (0 : ℝ≥0) s₂ => (⟨g u.1, ⟨u.1, u.2, rfl⟩⟩ : g '' Icc 0 s₂))
        ⟨fun u₁ u₂ h => Subtype.ext (hg_inj (congrArg Subtype.val h)),
         fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩⟩)
      (hg_cont.continuousOn.restrict.codRestrict _)
  have hnbhd_in : ∀ u ∈ Icc (t - ε) (t + ε), f u ∈ g '' Icc 0 s₂ := fun u hu => by
    refine (hsub ⟨⟨u, ⟨zero_le, hu.2.trans hte_le⟩, rfl⟩, hδ_sub ?_⟩).1
    rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
    have h1 : (ε : ℝ) ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : (t : ℝ) - (ε : ℝ) ≤ (u : ℝ) := by
      have := NNReal.coe_le_coe.2 hu.1; rwa [NNReal.coe_sub hε_lt_t.le] at this
    have h3 : (u : ℝ) ≤ (t : ℝ) + (ε : ℝ) := NNReal.coe_le_coe.2 hu.2
    constructor <;> linarith
  let idx : ℝ≥0 → ℝ := fun u => if h : f u ∈ g '' Icc 0 s₂ then ((eg.symm ⟨f u, h⟩).1 : ℝ) else 0
  have hidx_cont : ContinuousOn idx (Icc (t - ε) (t + ε)) := by
    have h1 : ContinuousOn (fun w => if h : w ∈ g '' Icc 0 s₂ then ((eg.symm ⟨w, h⟩).1 : ℝ) else 0)
        (g '' Icc 0 s₂) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (NNReal.continuous_coe.comp (continuous_subtype_val.comp eg.symm.continuous)).congr fun w => by simp [w.property]
    exact h1.comp hf_cont.continuousOn hnbhd_in
  have hidx_t : idx t = (s₂ : ℝ) := by
    have hm := hnbhd_in t ⟨tsub_le_self, le_self_add⟩
    simp only [idx, dif_pos hm]
    have h1 : eg ⟨s₂, ⟨zero_le, le_rfl⟩⟩ = ⟨f t, hm⟩ := Subtype.ext hft.symm
    simpa using congrArg (fun x : Icc (0 : ℝ≥0) s₂ => (x.1 : ℝ)) (eg.symm_apply_eq.2 h1.symm)
  have hidx_lt : ∀ u ∈ Icc (t - ε) (t + ε), u ≠ t → idx u < (s₂ : ℝ) := fun u hu hne_t => by
    have hm := hnbhd_in u hu
    simp only [idx, dif_pos hm]
    refine lt_of_le_of_ne (NNReal.coe_le_coe.2 (eg.symm ⟨f u, hm⟩).2.2) fun heq => hne_t (hf_inj ?_)
    have h1 : eg.symm ⟨f u, hm⟩ = ⟨s₂, ⟨zero_le, le_rfl⟩⟩ := Subtype.ext (NNReal.coe_injective heq)
    have h2 := congrArg (fun x => (eg x).1) h1
    simpa [hft] using h2
  have hlt1 := hidx_lt (t - ε) ⟨le_rfl, tsub_le_self.trans le_self_add⟩ (tsub_lt_self ht_pos hε_pos).ne
  have hlt2 := hidx_lt (t + ε) ⟨tsub_le_self.trans le_self_add, le_rfl⟩ (lt_add_of_pos_right t hε_pos).ne'
  let mid : ℝ := (max (idx (t - ε)) (idx (t + ε)) + (s₂ : ℝ)) / 2
  have hmidL : mid ∈ Icc (idx (t - ε)) (idx t) := by
    rw [hidx_t]; exact ⟨by linarith [le_max_left (idx (t - ε)) (idx (t + ε))], by linarith [max_lt hlt1 hlt2]⟩
  have hmidR : mid ∈ Icc (idx (t + ε)) (idx t) := by
    rw [hidx_t]; exact ⟨by linarith [le_max_right (idx (t - ε)) (idx (t + ε))], by linarith [max_lt hlt1 hlt2]⟩
  obtain ⟨u₁, hu₁, hgu₁⟩ := intermediate_value_Icc tsub_le_self (hidx_cont.mono (Icc_subset_Icc_right le_self_add)) hmidL
  obtain ⟨u₂, hu₂, hgu₂⟩ := intermediate_value_Icc' le_self_add (hidx_cont.mono (Icc_subset_Icc_left tsub_le_self)) hmidR
  have hu₁_ne : u₁ ≠ t := fun h => by rw [h, hidx_t] at hgu₁; linarith [max_lt hlt1 hlt2]
  have hu₂_ne : u₂ ≠ t := fun h => by rw [h, hidx_t] at hgu₂; linarith [max_lt hlt1 hlt2]
  have hu₁_lt : u₁ < u₂ := (lt_of_le_of_ne hu₁.2 hu₁_ne).trans (lt_of_le_of_ne hu₂.1 hu₂_ne.symm)
  have hm1 := hnbhd_in u₁ ⟨hu₁.1, hu₁.2.trans le_self_add⟩
  have hm2 := hnbhd_in u₂ ⟨tsub_le_self.trans hu₂.1, hu₂.2⟩
  simp only [idx, dif_pos hm1] at hgu₁
  simp only [idx, dif_pos hm2] at hgu₂
  have heq_f : f u₁ = f u₂ := by
    have h1 := congrArg (fun x => (eg x).1) (show eg.symm ⟨f u₁, hm1⟩ = eg.symm ⟨f u₂, hm2⟩ from
      Subtype.ext (NNReal.coe_injective (hgu₁.trans hgu₂.symm)))
    simpa using h1
  exact hu₁_lt.ne (hf_inj heq_f)

/-! ### 2. Single-slit `LocalMean` upgraded with exact `stageMean` / `reword.mean` pointwise identity -/

theorem fwdMap_and_logDerivFwd_eq_mapOut {a : Stage} {t : ℝ≥0}
    (hga : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0)
    (hfh : QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (t : ℝ) = Restart.fillH (a.track t)) :
    let W := fun r : ℝ => a.W r.toNNReal
    let A := Restart.fillH (a.track t)
    EqOn (fun z => QuantumZipper.fwdMap W (t : ℝ) z)
      (fun z => ConformalImage.mapOut A z - (a.W t : ℂ)) (QuantumZipper.H \ A) ∧
    EqOn (fun z => (QuantumZipper.logDerivFwd W (t : ℝ) z).im)
      (fun z => (RLC.G8Det.Late.canonDerivLog A z).im) (QuantumZipper.H \ A) := by
  intro W A
  have hWc : Continuous W := hWa.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by simp [W, h0a]
  have h0_eta : a.η 0 = 0 := by have := hga.1.2.1; rw [h0a] at this; exact this
  have hA : ConformalImage.IsHPHull A := N29_3.isHPHull hga.1.1 h0_eta t
  have hmap_fwd := QuantumZipper.isMapOut_fwdMap hWc hW0 t.coe_nonneg
  rw [hfh] at hmap_fwd
  have hW_t : W (t : ℝ) = a.W t := by simp [W]
  have hmap_eq : EqOn (ConformalImage.mapOut A) (fun z => QuantumZipper.fwdMap W (t : ℝ) z + (a.W t : ℂ))
      (QuantumZipper.H \ A) := by
    have h1 := ConformalImage.IsMapOut.eqOn hA (ConformalImage.isMapOut_mapOut hA) hmap_fwd
    intro z hz; simpa [hW_t] using h1 hz
  have hfwd_eq : EqOn (fun z => QuantumZipper.fwdMap W (t : ℝ) z)
      (fun z => ConformalImage.mapOut A z - (a.W t : ℂ)) (QuantumZipper.H \ A) := fun z hz => by
    rw [hmap_eq hz, add_sub_cancel_right]
  refine ⟨hfwd_eq, fun z hz => ?_⟩
  have hlogA := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hA
  have hlogF := QuantumZipper.isDerivLog_fwdMap hWc t.coe_nonneg
  have hderiv_eq : ∀ u ∈ QuantumZipper.H \ A,
      deriv (QuantumZipper.fwdMap W (t : ℝ)) u = deriv (ConformalImage.mapOut A) u := fun u hu => by
    have hev : QuantumZipper.fwdMap W (t : ℝ) =ᶠ[𝓝 u] fun w => ConformalImage.mapOut A w - (a.W t : ℂ) :=
      Filter.eventually_of_mem (hA.isOpen.mem_nhds hu) hfwd_eq
    rw [hev.deriv_eq, deriv_sub_const]
  let d_fn : ℂ → ℝ := fun u => (QuantumZipper.logDerivFwd W (t : ℝ) u).im - (RLC.G8Det.Late.canonDerivLog A u).im
  have hd_cont : ContinuousOn d_fn (QuantumZipper.H \ A) :=
    (Complex.continuous_im.comp_continuousOn (hfh ▸ hlogF.1.continuousOn)).sub
      (Complex.continuous_im.comp_continuousOn hlogA.1.1.continuousOn)
  have hd_int : ∀ u ∈ QuantumZipper.H \ A, ∃ n : ℤ, d_fn u = n * fullTurn := fun u hu => by
    have he1 : Complex.exp (QuantumZipper.logDerivFwd W (t : ℝ) u) =
        Complex.exp (RLC.G8Det.Late.canonDerivLog A u) := by
      rw [hlogF.2 u (hfh.symm ▸ hu), hderiv_eq u hu, ← hlogA.1.2 u hu]
    have hsub1 : Complex.exp (QuantumZipper.logDerivFwd W (t : ℝ) u - RLC.G8Det.Late.canonDerivLog A u) = 1 := by
      rw [Complex.exp_sub, he1, div_self (Complex.exp_ne_zero _)]
    have hre0 : (QuantumZipper.logDerivFwd W (t : ℝ) u - RLC.G8Det.Late.canonDerivLog A u).re = 0 :=
      Real.exp_eq_one_iff.1 (by rw [← Complex.norm_exp, hsub1, norm_one])
    have hexpI : Complex.exp ((d_fn u : ℂ) * Complex.I) = 1 := by
      have hdecomp : QuantumZipper.logDerivFwd W (t : ℝ) u - RLC.G8Det.Late.canonDerivLog A u =
          (d_fn u : ℂ) * Complex.I := by apply Complex.ext <;> simp [d_fn, hre0]
      rwa [← hdecomp]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexpI
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_mul, Complex.ofReal_ofNat] at this
    unfold fullTurn; linarith
  obtain ⟨R₀, hR₀⟩ := hA.2.1.subset_closedBall (0 : ℂ)
  have hRI_in : ∀ R : ℝ, max R₀ 0 < R → (R : ℂ) * Complex.I ∈ QuantumZipper.H \ A := fun R hR =>
    ⟨by change 0 < ((R : ℂ) * Complex.I).im; simp; linarith [le_max_right R₀ 0],
     fun hA_mem => by
       have h1 : ‖(R : ℂ) * Complex.I‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hA_mem
       have h2 : ‖(R : ℂ) * Complex.I‖ = R := by simp [abs_of_pos (lt_of_le_of_lt (le_max_right R₀ 0) hR)]
       linarith [le_max_left R₀ 0]⟩
  have hconn : IsPreconnected (QuantumZipper.H \ A) := by
    have hinv_diff := SupercriticalConformalCovariance.inverse_conformal (ConformalImage.isMapOut_mapOut hA).1
    rw [← hinv_diff.2.image_eq]
    exact (convex_halfSpace_im_gt 0).isPreconnected.image _ hinv_diff.1.continuousOn
  have hlim_d : Tendsto (fun R : ℝ => d_fn ((R : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have hnorm_top : Tendsto (fun R : ℝ => ‖(R : ℂ) * Complex.I‖) atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR => by simp [abs_of_pos hR]) tendsto_id
    have ht_inf : Tendsto (fun R : ℝ => (R : ℂ) * Complex.I) atTop (comap norm atTop ⊓ 𝓟 (QuantumZipper.H \ A)) :=
      tendsto_inf.2 ⟨tendsto_comap_iff.2 hnorm_top, tendsto_principal.2 (eventually_gt_atTop (max R₀ 0) |>.mono hRI_in)⟩
    have hl1 : Tendsto (fun R : ℝ => (QuantumZipper.logDerivFwd W (t : ℝ) ((R : ℂ) * Complex.I)).im) atTop (𝓝 0) := by
      have hF_inf := QuantumZipper.tendsto_logDerivFwd_atTop hWc t.coe_nonneg
      simpa using (Complex.continuous_im.tendsto 0).comp (hF_inf.comp (hfh ▸ ht_inf))
    have hl2 : Tendsto (fun R : ℝ => (RLC.G8Det.Late.canonDerivLog A ((R : ℂ) * Complex.I)).im) atTop (𝓝 0) := by
      simpa using (Complex.continuous_im.tendsto 0).comp (hlogA.2.comp ht_inf)
    simpa using hl1.sub hl2
  have hconst_ev : ∀ᶠ R : ℝ in atTop, d_fn ((R : ℂ) * Complex.I) = d_fn z :=
    (eventually_gt_atTop (max R₀ 0)).mono fun R hR =>
      N29_1.connected_turn_constant hconn hd_cont hd_int (hRI_in R hR) hz
  exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst_ev.mono fun _ h => h.symm)) hlim_d)

/-- Upgrades `singleSlit_localExperiment_of_legal` with the exact pointwise harmonic formula
for `hvalue (M g) z` on `H \ fillH ((S g).track t)` for `t > 0`! -/
theorem singleSlit_localMean_with_stageMean {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    {t : ℝ≥0} (ht : 0 < t) :
    let b : Background := Background.proper hWin (w.mean k)
    let P : Measure HField := w.field k
    let S : HField → Stage := fun g => N62_4.uniformStageGraph ((k, w), g)
    ∃ (A : HField → Window) (M : HField → HField),
      Measurable A ∧ Measurable M ∧
      (∀ g, points (A g) ⊆ IGBlueprint.H) ∧
      (∀ᵐ g ∂P, points (A g) = IGBlueprint.H \ (IGBlueprint.H ∩ (S g).track t)) ∧
      (∀ᵐ g ∂P, ∀ z ∈ QuantumZipper.H \ Restart.fillH ((S g).track t),
        hvalue (M g) z =
          ((S g).reword w t).mean k (ConformalImage.mapOut (Restart.fillH ((S g).track t)) z - ((S g).W t : ℂ)) -
            chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S g).track t)) z).im) ∧
      (∀ᵐ g ∂P, ∃ r > 0, ∀ u ∈ Ioo (-r) r, u ≠ 0 →
        ((S g).reword w t).heights k u = if u < 0 then -lam k else lam k) ∧
      LocalMean b P id A M ∧ LocalExperiment b P id A := by
  intro b P S
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, hG⟩, hgood⟩, -, hlaw⟩ := N4_1.coupled_spec hk hw.1
  haveI : IsProbabilityMeasure e.law := hP
  haveI : StandardBorelSpace e.space := e.std
  have hh_m : Measurable h := hC.2.1
  have hS_m : Measurable S :=
    N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)
  have hmap_h : e.law.map h = P := by
    have h1 := congrArg (Measure.map Prod.snd) hlaw
    rw [Measure.map_map measurable_snd (hXm.prodMk hh_m)] at h1
    simpa only [Function.comp_def, N4_1.coupled_snd' hk hw.1] using h1
  have hXS : ∀ᵐ ω ∂e.law, X ω = S (h ω) := by
    have hspec := N62_4.uniformStageGraph_spec hk hw.1
    rw [← hlaw] at hspec
    exact ae_of_ae_map (hXm.prodMk hh_m).aemeasurable hspec
  have hlife : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := hgood.mono fun _ hω => N61_1.life_eq_top_of_legal hw hω.2
  have htζ : ∀ᵐ ω ∂e.law, (t : ℝ≥0∞) < (X ω).life := hlife.mono fun _ hω => by rw [hω]; exact ENNReal.coe_lt_top
  let r := N2_2.recordedDrive_of_coupling hC
  let hτ := IsStoppingTime.const (driveInfo e.law w X r) (t : ℝ≥0∞)
  obtain ⟨A_Ω, M_Ω, hA_τ, hM_τ, hA_sub_Ω, hA_eq_Ω, hSplit_Ω, hLM_Ω⟩ :=
    splitMean_of_const_stop hk hw.1 hC r t htζ
  have hτ_le_read : hτ.measurableSpace ≤ readSigma e.law h :=
    const_stop_driveInfo_le_readSigma r hXm hh_m hS_m hXS t
  have hM_known : ∀ E : Set HField, MeasurableSet E → Known e.law (readSigma e.law h) (M_Ω ⁻¹' E) :=
    fun E hE => ⟨M_Ω ⁻¹' E, hτ_le_read _ (hM_τ hE), ae_of_all _ fun _ => Iff.rfl⟩
  have hM_amb : Measurable M_Ω := hM_τ.mono (N2_2Integrand.stop_le hτ) le_rfl
  obtain ⟨M, hM_m, hM_ae⟩ := N22_1.factor_known hh_m.aemeasurable hM_amb.aemeasurable hM_known
  obtain ⟨A, _, hA_m, _, hA_sub, hA_eq_P, _, _⟩ := singleSlit_localExperiment_of_legal hk hw t
  have hcf_Ω : ∀ φ : HTest, e.law[fun ω => cexp (I * (h ω φ : ℂ)) | hτ.measurableSpace] =ᵐ[e.law]
      fun ω => charGaussian (M_Ω ω φ) (greenCov (points (A_Ω ω)) φ φ) := fun φ => by
    have hMφ : Measurable[hτ.measurableSpace] (fun ω => M_Ω ω φ) :=
      (LQGMetric.measurable_distOn_apply φ).comp hM_τ
    have hrot_m : Measurable[hτ.measurableSpace] (fun ω => cis (M_Ω ω φ)) :=
      (show Continuous cis from by unfold cis; fun_prop).measurable.comp hMφ
    have hsub_int : Integrable (fun ω => cis ((h ω - M_Ω ω) φ)) e.law :=
      (integrable_const (1 : ℝ)).mono'
        ((show Continuous cis from by unfold cis; fun_prop).measurable.comp
          ((LQGMetric.measurable_distOn_apply φ).comp (hh_m.sub hM_amb))).aestronglyMeasurable
        (ae_of_all _ fun _ => (norm_cis _).le)
    have hprod_eq : (fun ω => cexp (I * (h ω φ : ℂ))) =
        fun ω => cis (M_Ω ω φ) * cis ((h ω - M_Ω ω) φ) := funext fun ω => by
      change cexp (I * (h ω φ : ℂ)) = cis (M_Ω ω φ) * cis (h ω φ - M_Ω ω φ)
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hprod_int : Integrable (fun ω => cis (M_Ω ω φ) * cis ((h ω - M_Ω ω) φ)) e.law :=
      (integrable_const (1 : ℝ)).mono'
        ((hrot_m.mono (N2_2Integrand.stop_le hτ) le_rfl).aestronglyMeasurable.mul hsub_int.aestronglyMeasurable)
        (ae_of_all _ fun ω => by rw [norm_mul, norm_cis, norm_cis, one_mul])
    rw [hprod_eq]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hrot_m.stronglyMeasurable hprod_int hsub_int,
      hSplit_Ω.2.2.2.2.2.2 φ] with ω h1 h2
    rw [h1, h2]; unfold cis charGaussian; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hMΩ_test : ∀ i : Sobolev.TestIdx hWin, ∀ᵐ ω ∂e.law,
      Disjoint (tsupport (Sobolev.testFam i)) (QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal) (t : ℝ)) →
        M_Ω ω (Sobolev.testFam i) = ∫ z, N4_5W.stageMean k w (X ω) t z * (Sobolev.testFam i) z := fun i => by
    have hstop := N4_5ZN.condExp_stop hC hk hw.1 r hτ htζ (Sobolev.testFam i)
    have hcm := N4_5T.condExp_master hC hτ htζ hM_τ
      (fun φ => by filter_upwards [hcf_Ω φ, hA_eq_Ω] with ω h1 h2; rwa [h2] at h1)
      (Sobolev.testFam i)
    filter_upwards [hstop, hcm] with ω h1 h2 hd
    have h3 : (t : ℝ≥0∞).toNNReal = t := ENNReal.toNNReal_coe
    rw [h3] at h1
    exact h2.symm.trans (h1 hd)
  have hM_stage_Ω : ∀ᵐ ω ∂e.law,
      (∀ z ∈ QuantumZipper.H \ Restart.fillH ((X ω).track t),
        hvalue (M_Ω ω) z =
          ((X ω).reword w t).mean k (ConformalImage.mapOut (Restart.fillH ((X ω).track t)) z - ((X ω).W t : ℂ)) -
            chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((X ω).track t)) z).im) ∧
      (∃ r > 0, ∀ u ∈ Ioo (-r) r, u ≠ 0 →
        ((X ω).reword w t).heights k u = if u < 0 then -lam k else lam k) := by
    filter_upwards [ae_all_iff.2 hMΩ_test, hgood, hlife, hC.1.2.2.2.2] with ω htest hgd hl hpath
    have hfh : QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal) (t : ℝ) =
        Restart.fillH ((X ω).track t) := fwdHull_eq_fillH_alive hgd.2.1 (hl ▸ ENNReal.coe_lt_top)
    have h0_eta : (X ω).η 0 = 0 := by have := hgd.2.1.1.2.1; rw [hgd.2.2.1] at this; exact this
    have hA_hull : ConformalImage.IsHPHull (Restart.fillH ((X ω).track t)) :=
      N29_3.isHPHull hgd.2.1.1.1 h0_eta t
    have hD_open : IsOpen (QuantumZipper.H \ Restart.fillH ((X ω).track t)) := hA_hull.isOpen
    have hstage_eq : EqOn (N4_5W.stageMean k w (X ω) t)
        (fun z => ((X ω).reword w t).mean k (ConformalImage.mapOut (Restart.fillH ((X ω).track t)) z - ((X ω).W t : ℂ)) -
          chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((X ω).track t)) z).im)
        (QuantumZipper.H \ Restart.fillH ((X ω).track t)) := by
      obtain ⟨hfwd, hlog⟩ := fwdMap_and_logDerivFwd_eq_mapOut hgd.2.1 hgd.1.1 hgd.2.2.1 hfh
      have hord_rw : ((X ω).reword w t).ordered :=
        (N15_1M.ready_reword_of_path hpath (hl ▸ ENNReal.coe_lt_top)).1
      intro z hz
      have hfwd_H : QuantumZipper.fwdMap (fun s : ℝ => (X ω).W s.toNNReal) (t : ℝ) z ∈ QuantumZipper.H := by
        rw [hfwd hz]
        exact Restart.sub_ofReal_mem_H ((ConformalImage.isMapOut_mapOut hA_hull).1.2.mapsTo hz) _
      have hL_le : ∀ i, (X ω).toDrive.left w i t ≤ (X ω).W t := fun i => by
        have hi := hord_rw.2.1 (Fin.cast (by simp [Stage.reword]) i)
        simpa [Stage.reword, Word.xL, sub_nonpos] using hi
      have hR_ge : ∀ j, (X ω).W t ≤ (X ω).toDrive.right w j t := fun j => by
        have hj := hord_rw.2.2.2 (Fin.cast (by simp [Stage.reword]) j)
        simpa [Stage.reword, Word.xR, sub_nonneg] using hj
      have h1 := N4_1.protected_restart_mean (X := fun _ : Unit => X ω) (w := w) (q := k) () t
        hord_rw hL_le hR_ge hfwd_H
      change N4_5W.stageMean k w (X ω) t z = _
      unfold N4_5W.stageMean
      rw [h1, hfwd hz, hlog hz]
    have hstage_harm : Harmonic (QuantumZipper.H \ Restart.fillH ((X ω).track t)) (N4_5W.stageMean k w (X ω) t) := by
      have hlogA := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hA_hull
      have hgA := ConformalImage.isMapOut_mapOut hA_hull
      have hrw_mean := N4_1.mean_spec' k ((X ω).reword w t)
      intro z hz
      have hdiff1 : DifferentiableAt ℂ (fun u => ConformalImage.mapOut (Restart.fillH ((X ω).track t)) u - ((X ω).W t : ℂ)) z :=
        (hgA.1.1.differentiableAt (hD_open.mem_nhds hz)).sub (differentiableAt_const _)
      have hvalH : ConformalImage.mapOut (Restart.fillH ((X ω).track t)) z - ((X ω).W t : ℂ) ∈ QuantumZipper.H :=
        Restart.sub_ofReal_mem_H (hgA.1.2.mapsTo hz) _
      have hh1 : InnerProductSpace.HarmonicAt
          (fun u => ((X ω).reword w t).mean k (ConformalImage.mapOut (Restart.fillH ((X ω).track t)) u - ((X ω).W t : ℂ))) z :=
        (hrw_mean.1 _ hvalH).comp_differentiableAt hdiff1
      have hh2 : InnerProductSpace.HarmonicAt
          (fun u => chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((X ω).track t)) u).im) z :=
        ((hlogA.1.1.differentiableAt (hD_open.mem_nhds hz)).harmonicAt_im).const_mul (chi k)
      exact (hh1.sub hh2).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hD_open.mem_nhds hz) fun u hu => (hstage_eq hu).symm)
    have hval_all : ∀ z ∈ QuantumZipper.H \ Restart.fillH ((X ω).track t),
        hvalue (M_Ω ω) z =
          ((X ω).reword w t).mean k (ConformalImage.mapOut (Restart.fillH ((X ω).track t)) z - ((X ω).W t : ℂ)) -
            chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((X ω).track t)) z).im := fun z hz =>
      (hvalue_eq_of_testFam_off_hull hD_open hstage_harm (fun i hi => htest i (hfh.symm ▸ hi)) hz).trans
        (hstage_eq hz)
    have hfree_rw : ∃ r > 0, ∀ u ∈ Ioo (-r) r, u ≠ 0 →
        ((X ω).reword w t).heights k u = if u < 0 then -lam k else lam k :=
      exists_free_collar_reword hgd.2.1 hpath (hl ▸ ENNReal.coe_lt_top)
        (eta_mem_H_of_pos hgd.2.1 hgd.1.1 hgd.2.2.1 hl hgd.2.2.2.1 hgd.2.2.2.2.1 hgd.2.2.2.2.2 ht)
    exact ⟨hval_all, hfree_rw⟩
  have hLM_comp : LocalMean b e.law h (A ∘ h) (M ∘ h) := by
    have hA_ae_Ω : A_Ω =ᵐ[e.law] A ∘ h := by
      have hA_eq_Ω' : ∀ᵐ ω ∂e.law, points (A (h ω)) = IGBlueprint.H \ (IGBlueprint.H ∩ (S (h ω)).track t) := by
        rw [← hmap_h] at hA_eq_P; exact ae_of_ae_map hh_m.aemeasurable hA_eq_P
      filter_upwards [hA_eq_Ω, hA_eq_Ω', hXS] with ω h1 h2 h3
      ext z; rw [h1, h2, h3]
    have hpair_ae : (fun ω => (A_Ω ω, b.gauge.pin (M_Ω ω))) =ᵐ[e.law]
        (fun ω => (A (h ω), b.gauge.pin (M (h ω)))) := by
      filter_upwards [hA_ae_Ω, hM_ae] with ω h1 h2; exact Prod.ext h1 (congrArg b.gauge.pin h2)
    have hG_eq := N21_1Pair.disk_readSigma_congr hpair_ae
    refine ⟨?_, (hM_m.comp hh_m).aemeasurable, ?_, ?_, aemeasurable_const, ?_, ?_⟩
    · rw [← hG_eq]
      refine ⟨(hA_m.comp hh_m).aemeasurable, fun B hB => ?_⟩
      obtain ⟨C, hC', hCE⟩ := hLM_Ω.1.2 B hB
      exact ⟨C, hC', by filter_upwards [hCE, hA_ae_Ω] with ω h1 h2; simpa [h2] using h1⟩
    · rw [← hG_eq]
      refine ⟨(hM_m.comp hh_m).aemeasurable, fun B hB => ?_⟩
      obtain ⟨C, hC', hCE⟩ := hLM_Ω.2.2.1.2 B hB
      exact ⟨C, hC', by filter_upwards [hCE, hM_ae] with ω h1 h2; simpa [h2] using h1⟩
    · filter_upwards [hLM_Ω.2.2.2.1, hA_ae_Ω, hM_ae] with ω h1 h2 h3; rwa [← h2, ← h3]
    · rw [← hG_eq]; exact hLM_Ω.2.2.2.2.2.1
    · intro φ
      rw [← hG_eq]
      have hf_ae : (fun ω => cis ((h ω - M_Ω ω) φ)) =ᵐ[e.law] (fun ω => cis ((h ω - M (h ω)) φ)) :=
        hM_ae.mono fun ω h1 => by rw [h1]
      have hg_ae : (fun ω => charGaussian 0 (greenCov (points (A_Ω ω)) φ φ)) =ᵐ[e.law]
          (fun ω => charGaussian 0 (greenCov (points (A (h ω))) φ φ)) :=
        hA_ae_Ω.mono fun ω h1 => by rw [h1]
      exact (condExp_congr_ae hf_ae).symm.trans ((hLM_Ω.2.2.2.2.2.2 φ).trans hg_ae)
  have hHarm_P : ∀ᵐ g ∂P, HarmonicDist (M g) (points (A g)) := by
    rw [← hmap_h]; exact AeFactor.ae_map_of_ae hh_m hLM_comp.2.2.2.1
  have hLM_P : LocalMean b P id A M := by
    rw [← hmap_h]; exact localMean_pushforward hh_m hA_m hM_m (ae_of_all _ hA_sub) (by rwa [hmap_h]) hLM_comp
  have hstage_P : ∀ᵐ g ∂P,
      (∀ z ∈ QuantumZipper.H \ Restart.fillH ((S g).track t),
        hvalue (M g) z =
          ((S g).reword w t).mean k (ConformalImage.mapOut (Restart.fillH ((S g).track t)) z - ((S g).W t : ℂ)) -
            chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S g).track t)) z).im) ∧
      (∃ r > 0, ∀ u ∈ Ioo (-r) r, u ≠ 0 →
        ((S g).reword w t).heights k u = if u < 0 then -lam k else lam k) := by
    rw [← hmap_h]
    refine AeFactor.ae_map_of_ae hh_m ?_
    filter_upwards [hM_stage_Ω, hXS, hM_ae] with ω h1 h2 h3
    rwa [← h2, ← h3]
  exact ⟨A, M, hA_m, hM_m, hA_sub, hA_eq_P, hstage_P.mono fun _ h => h.1, hstage_P.mono fun _ h => h.2,
    hLM_P, ⟨M, hLM_P⟩⟩

/-! ### 3. No tip-swap AND no cross-track hit on a fiber (`A_u h = A_u h'`) -/

theorem no_tip_swap_on_fiber {s_L s_R : ℝ≥0} (hsL : 0 < s_L) (hsR : 0 < s_R)
    {D_L D_R : SepDisk} (hDL : D_L.valid) (hDR : D_R.valid)
    {SL SR SL' SR' : Stage}
    (hgaL : SL.generated) (hWL : Continuous SL.W) (h0L : SL.W 0 = 0) (hlL : SL.life = ⊤)
    (hsaL : SL.path.Simple) (hhL : halfChord SL.path) (hintL : MapsTo SL.path.run (Ioo 0 1) half)
    (hgaR : SR.generated) (hWR : Continuous SR.W) (h0R : SR.W 0 = 0) (hlR : SR.life = ⊤)
    (hsaR : SR.path.Simple) (hhR : halfChord SR.path) (hintR : MapsTo SR.path.run (Ioo 0 1) half)
    (hLR : Pasted SL.path SR.path .right)
    (hgaL' : SL'.generated) (hWL' : Continuous SL'.W) (h0L' : SL'.W 0 = 0) (hlL' : SL'.life = ⊤)
    (hsaL' : SL'.path.Simple) (hhL' : halfChord SL'.path) (hintL' : MapsTo SL'.path.run (Ioo 0 1) half)
    (hgaR' : SR'.generated) (hWR' : Continuous SR'.W) (h0R' : SR'.W 0 = 0) (hlR' : SR'.life = ⊤)
    (hsaR' : SR'.path.Simple) (hhR' : halfChord SR'.path) (hintR' : MapsTo SR'.path.run (Ioo 0 1) half)
    (hLR' : Pasted SL'.path SR'.path .right) (hRL' : Pasted SR'.path SL'.path .left)
    {t_L t_R : ℚ} (hsL_eq : s_L = (t_L : ℝ).toNNReal) (hsR_eq : s_R = (t_R : ℝ).toNNReal)
    (hsep' : ActiveCapSep SL' SR' t_L t_R) (hzR'_off : pt (SR'.η s_R) ∉ SL'.path.trace)
    (hDL_tip : SL'.η s_L ∈ Metric.ball D_L.center ((D_L.rad : ℝ) / 4))
    (hDL_disj : Disjoint (SR'.track s_R) D_L.cball)
    (hDR_tip : SR'.η s_R ∈ Metric.ball D_R.center ((D_R.rad : ℝ) / 4))
    (hDR_disj : Disjoint (SL'.track s_L) D_R.cball)
    (hunion_eq : (H ∩ (SL.track s_L ∪ SR.track s_R)) = (H ∩ (SL'.track s_L ∪ SR'.track s_R))) :
    SL.η s_L = SL'.η s_L ∧ SR.η s_R = SR'.η s_R ∧
    SL.η s_L ∉ SR.track s_R ∧ SR.η s_R ∉ SL.track s_L := by
  have h0L_eta : SL.η 0 = 0 := by have := hgaL.1.2.1; rw [h0L] at this; exact this
  have h0R_eta : SR.η 0 = 0 := by have := hgaR.1.2.1; rw [h0R] at this; exact this
  have h0L'_eta : SL'.η 0 = 0 := by have := hgaL'.1.2.1; rw [h0L'] at this; exact this
  have h0R'_eta : SR'.η 0 = 0 := by have := hgaR'.1.2.1; rw [h0R'] at this; exact this
  have hinjL := eta_injective_of_simple hgaL hWL h0L hlL hsaL
  have hinjR := eta_injective_of_simple hgaR hWR h0R hlR hsaR
  have hinjL' := eta_injective_of_simple hgaL' hWL' h0L' hlL' hsaL'
  have hinjR' := eta_injective_of_simple hgaR' hWR' h0R' hlR' hsaR'
  have h0_notL : (0 : ℂ) ∉ D_L.ball := fun h => by
    have hH := D_L.cball_subset_H hDL (Metric.ball_subset_closedBall h); simp [H] at hH
  have h0_notR : (0 : ℂ) ∉ D_R.ball := fun h => by
    have hH := D_R.cball_subset_H hDR (Metric.ball_subset_closedBall h); simp [H] at hH
  have hDL_H : D_L.ball ⊆ H := Metric.ball_subset_closedBall.trans (D_L.cball_subset_H hDL)
  have hDR_H : D_R.ball ⊆ H := Metric.ball_subset_closedBall.trans (D_R.cball_subset_H hDR)
  have hsub_L : (SL.track s_L ∪ SR.track s_R) ∩ D_L.ball = SL'.track s_L ∩ D_L.ball := by
    ext z; constructor
    · rintro ⟨hz, hzB⟩
      have h1 : z ∈ H ∩ (SL'.track s_L ∪ SR'.track s_R) := hunion_eq ▸ ⟨hDL_H hzB, hz⟩
      rcases h1.2 with hL | hR
      · exact ⟨hL, hzB⟩
      · exact (Set.disjoint_left.1 hDL_disj hR (Metric.ball_subset_closedBall hzB)).elim
    · rintro ⟨hz, hzB⟩
      have h1 : z ∈ H ∩ (SL.track s_L ∪ SR.track s_R) := hunion_eq.symm ▸ ⟨hDL_H hzB, Or.inl hz⟩
      exact ⟨h1.2, hzB⟩
  have hsub_R : (SL.track s_L ∪ SR.track s_R) ∩ D_R.ball = SR'.track s_R ∩ D_R.ball := by
    ext z; constructor
    · rintro ⟨hz, hzB⟩
      have h1 : z ∈ H ∩ (SL'.track s_L ∪ SR'.track s_R) := hunion_eq ▸ ⟨hDR_H hzB, hz⟩
      rcases h1.2 with hL | hR
      · exact (Set.disjoint_left.1 hDR_disj hL (Metric.ball_subset_closedBall hzB)).elim
      · exact ⟨hR, hzB⟩
    · rintro ⟨hz, hzB⟩
      have h1 : z ∈ H ∩ (SL.track s_L ∪ SR.track s_R) := hunion_eq.symm ▸ ⟨hDR_H hzB, Or.inr hz⟩
      exact ⟨h1.2, hzB⟩
  have hzL'_B : SL'.η s_L ∈ D_L.ball := Metric.ball_subset_ball (by linarith [hDL.1]) hDL_tip
  have hzR'_B : SR'.η s_R ∈ D_R.ball := Metric.ball_subset_ball (by linarith [hDR.1]) hDR_tip
  have hz_ne : SL'.η s_L ≠ SR'.η s_R := fun h =>
    Set.disjoint_left.1 hDR_disj ⟨s_L, ⟨zero_le, le_rfl⟩, rfl⟩ (h ▸ Metric.ball_subset_closedBall hzR'_B)
  have hL_in_u : SL'.η s_L ∈ SL.track s_L ∪ SR.track s_R :=
    (hsub_L.symm ▸ (⟨⟨s_L, ⟨zero_le, le_rfl⟩, rfl⟩, hzL'_B⟩ : SL'.η s_L ∈ SL'.track s_L ∩ D_L.ball)).1
  have hR_in_u : SR'.η s_R ∈ SL.track s_L ∪ SR.track s_R :=
    (hsub_R.symm ▸ (⟨⟨s_R, ⟨zero_le, le_rfl⟩, rfl⟩, hzR'_B⟩ : SR'.η s_R ∈ SR'.track s_R ∩ D_R.ball)).1
  have hifL_SL : SL'.η s_L ∈ SL.track s_L → SL.η s_L = SL'.η s_L := fun h =>
    tip_eq_of_mem_subset_track hgaL.1.1 hinjL h0L_eta hgaL'.1.1 hinjL' Metric.isOpen_ball h0_notL hzL'_B h
      (fun z ⟨hz1, hz2⟩ => hsub_L ▸ ⟨Or.inl hz1, hz2⟩)
  have hifL_SR : SL'.η s_L ∈ SR.track s_R → SR.η s_R = SL'.η s_L := fun h =>
    tip_eq_of_mem_subset_track hgaR.1.1 hinjR h0R_eta hgaL'.1.1 hinjL' Metric.isOpen_ball h0_notL hzL'_B h
      (fun z ⟨hz1, hz2⟩ => hsub_L ▸ ⟨Or.inr hz1, hz2⟩)
  have hifR_SL : SR'.η s_R ∈ SL.track s_L → SL.η s_L = SR'.η s_R := fun h =>
    tip_eq_of_mem_subset_track hgaL.1.1 hinjL h0L_eta hgaR'.1.1 hinjR' Metric.isOpen_ball h0_notR hzR'_B h
      (fun z ⟨hz1, hz2⟩ => hsub_R ▸ ⟨Or.inl hz1, hz2⟩)
  have hifR_SR : SR'.η s_R ∈ SR.track s_R → SR.η s_R = SR'.η s_R := fun h =>
    tip_eq_of_mem_subset_track hgaR.1.1 hinjR h0R_eta hgaR'.1.1 hinjR' Metric.isOpen_ball h0_notR hzR'_B h
      (fun z ⟨hz1, hz2⟩ => hsub_R ▸ ⟨Or.inr hz1, hz2⟩)
  rcases hL_in_u with hLL | hLR_hit
  · have h1 := hifL_SL hLL
    have h2 : SR.η s_R = SR'.η s_R := by
      rcases hR_in_u with hRL_hit | hRR
      · exact (hz_ne (h1.symm.trans (hifR_SL hRL_hit))).elim
      · exact hifR_SR hRR
    refine ⟨h1, h2, fun hhit => hz_ne ((hifL_SR (h1 ▸ hhit)).symm.trans h2),
      fun hhit => hz_ne (h1.symm.trans (hifR_SL (h2 ▸ hhit)))⟩
  · exfalso
    have hSR_eq : SR.η s_R = SL'.η s_L := hifL_SR hLR_hit
    have hSL_eq : SL.η s_L = SR'.η s_R := by
      rcases hR_in_u with hRL_hit | hRR
      · exact hifR_SL hRL_hit
      · exact (hz_ne (hSR_eq.symm.trans (hifR_SR hRR))).elim
    have hzL'_not_SL : SL'.η s_L ∉ SL.track s_L := fun h => hz_ne ((hifL_SL h).symm.trans hSL_eq)
    have hzR'_not_SR : SR'.η s_R ∉ SR.track s_R := fun h => hz_ne (hSR_eq.symm.trans (hifR_SR h))
    obtain ⟨u_L, u_R, _, _, ψ, hu_lt, hψ_cont, hψ_bij, hgB'_ψ, hψ_uL, hψ_uR, _⟩ :=
      twoSlit_order_and_zero_winding_of_pasted (x_min := 0) (x_max := 1) zero_lt_one
        hgaL' hWL' h0L' hlL' hsaL' hhL' hintL'
        hgaR' hWR' h0R' hlR' hsaR' hhR' hintR'
        hLR' hRL' hsep' (hsR_eq ▸ hzR'_off)
    let B := Restart.fillH (Restart.prefixSet SL.η s_L SR.η s_R)
    let B' := Restart.fillH (Restart.prefixSet SL'.η s_L SR'.η s_R)
    have hB_eq : B = B' := by
      have hfill_inter : ∀ K : Set ℂ, Restart.fillH K = Restart.fillH (H ∩ K) := fun K => by
        unfold Restart.fillH; congr 1
        ext z; simp only [mem_union, mem_inter_iff]
        exact ⟨fun h1 => h1.elim (fun hk => if hzH : z ∈ H then Or.inl ⟨hzH, hk⟩ else Or.inr (not_lt.1 hzH)) Or.inr,
          fun h1 => h1.elim (fun ⟨_, hk⟩ => Or.inl hk) Or.inr⟩
      dsimp only [B, B', Restart.prefixSet]
      rw [hfill_inter, hfill_inter, hunion_eq]
    have hB' : ConformalImage.IsHPHull B' :=
      RLC.G8Det.Late.isHPHull_jointHull hgaL'.1.1 hgaR'.1.1 h0L'_eta h0R'_eta s_L s_R
    have hB : ConformalImage.IsHPHull B := hB_eq ▸ hB'
    let A_L := Restart.fillH (SL.track s_L)
    have hAL : ConformalImage.IsHPHull A_L := N29_3.isHPHull hgaL.1.1 h0L_eta s_L
    have hALB : A_L ⊆ B := Restart.fillH_mono (fun z hz => Or.inl hz)
    obtain ⟨w_L, ψ_L, hψL_cont, hψL_bij, hgL_ψL, hψL_tip, hgL_lim⟩ :=
      exists_singleSlit_retChart hsL hgaL hWL h0L hlL hsaL hhL hintL
    obtain ⟨hcomps_L, ⟨p_L, hpL, hpL_s, hpL_unb, hpL_far⟩, _⟩ :=
      exists_side_pockets_of_simple_interior hsaL hhL hintL
    have hUL_disjR : Disjoint (points p_L.dom) (SR.track s_R) := by
      have hd := N5_3.pasted_avoids_opposite hLR hpL (by rw [hpL_s]; decide)
      refine Set.disjoint_left.2 fun z hzU ⟨t, _, rfl⟩ => ?_
      have htr : pt (SR.η t) ∈ SR.path.trace :=
        ⟨StrongMarkov.cl SR t, StrongMarkov.cl_mem SR t,
          run_cl_eq_pt_eta_alive hgaR hWR h0R (hlR ▸ WithTop.zero_lt_top) (hlR ▸ ENNReal.coe_lt_top)⟩
      exact Set.disjoint_left.1 hd htr ⟨z, hzU, rfl⟩
    have htrL := fillH_track_and_tail_iff (s₁ := s_L) hgaL hWL h0L hlL hhL.2.1 hcomps_L
    have htailL_in := tail_subset_compl_fillH (s₁ := s_L) hgaL hWL h0L hlL hsaL hhL hintL
    have hUL_sub_B : points p_L.dom ⊆ QuantumZipper.H \ B := by
      refine open_unbounded_side_subset_activeDomain hgaL.1.1 hgaR.1.1 hpL.2.2.2.1.2.1 hpL_unb
        (hpL.2.2.2.1.1.1.trans diff_subset) ?_ hUL_disjR
      exact Set.disjoint_left.2 fun z hzU hztr =>
        (hpL.2.2.2.1.1.1 hzU).2 (htrL.1 (Restart.subset_fillH ⟨(hpL.2.2.2.1.1.1 hzU).1, hztr⟩))
    have hUL_far : ∀ R : ℝ, ∃ x_far r_far : ℝ, (1 : ℝ) * x_far < -R ∧ 0 < r_far ∧
        Metric.ball (x_far : ℂ) r_far ∩ QuantumZipper.H ⊆ points p_L.dom := fun R => by
      let x := -(max R 0 + 1)
      obtain ⟨r, hr, hsub⟩ := hpL_far x (by linarith [le_max_right R 0])
      exact ⟨x, r, by dsimp [x]; linarith [le_max_left R 0], hr, hsub⟩
    obtain ⟨δL0, _, U_sideL0, hδL0, _, _, _, hUsL0_o, hUsL0_sub, hUsL0_coll⟩ :=
      exists_side_collar_union_tip (σ := (1 : ℝ)) (Or.inl rfl) hgaL.1.1 hgaR.1.1 hAL hB hALB
        hψL_cont hψL_bij hgL_ψL hψL_tip (hSL_eq.symm ▸ hzR'_not_SR)
        p_L.dom.isOpen hpL.2.2.2.1.2.1 hpL_unb hUL_sub_B
        (pocket_ray_halfDisk_collar (σ := (1 : ℝ)) (Or.inl rfl) hAL hpL.2.2.2.1 htrL
          (fun y hy => notMem_closure_mapped_tail hgaL hWL h0L hlL hsaL hhL hAL hgL_lim htailL_in (by linarith))
          (exists_far_point_in_pocket_image (σ := (1 : ℝ)) (Or.inl rfl) hAL hUL_far))
    have hfree_E := free_ray_of_open_unbounded_side hAL hB hALB hUsL0_o hUsL0_sub (half_pos hδL0) (Or.inl rfl) hUsL0_coll
    have hψ_maps_B : MapsTo ψ QuantumZipper.H (QuantumZipper.H \ B) := hB_eq ▸ hψ_bij.mapsTo
    have hgB_ψ : ∀ w ∈ QuantumZipper.H, ConformalImage.mapOut B (ψ w) = w := hB_eq ▸ hgB'_ψ
    have hψ_lim_R : Tendsto ψ (𝓝[QuantumZipper.H] (u_R : ℂ)) (𝓝 (SL.η s_L)) := by
      rw [hSL_eq, ← hψ_uR]
      exact (hψ_cont (u_R : ℂ) (by change 0 ≤ ((u_R : ℂ)).im; simp)).mono QuantumZipper.H_subset_Hbar
    have hψ_lim_L : Tendsto ψ (𝓝[QuantumZipper.H] (u_L : ℂ)) (𝓝 (SL'.η s_L)) := by
      rw [← hψ_uL]
      exact (hψ_cont (u_L : ℂ) (by change 0 ≤ ((u_L : ℂ)).im; simp)).mono QuantumZipper.H_subset_Hbar
    have huR_bv : N29_3R.bv (ConformalImage.mapOut (ConformalImage.mapOut A_L '' (B \ A_L))) w_L = (u_R : ℂ) :=
      bv_eq_tip_of_free_and_lim hAL hB hALB hψ_maps_B hgB_ψ hψ_lim_R hgL_lim (hfree_E w_L (by linarith))
    have hzL'_in_HAL : SL'.η s_L ∈ QuantumZipper.H \ A_L :=
      ⟨hDL_H hzL'_B, fun hmem => hzL'_not_SL (htrL.1 hmem)⟩
    have hsep_L : ∀ x ≤ w_L + (δL0 / 2) / 2,
        ¬ Tendsto (fun w => ConformalImage.mapOut A_L (ψ w)) (𝓝[QuantumZipper.H] (u_L : ℂ)) (𝓝 (x : ℂ)) := by
      intro x _ htend
      have hgA_cont : ContinuousAt (ConformalImage.mapOut A_L) (SL'.η s_L) :=
        (ConformalImage.isMapOut_mapOut hAL).1.1.continuousOn.continuousAt (hAL.isOpen.mem_nhds hzL'_in_HAL)
      have hlim2 : Tendsto (fun w => ConformalImage.mapOut A_L (ψ w)) (𝓝[QuantumZipper.H] (u_L : ℂ))
          (𝓝 (ConformalImage.mapOut A_L (SL'.η s_L))) := hgA_cont.tendsto.comp hψ_lim_L
      haveI : (𝓝[QuantumZipper.H] (u_L : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot u_L
      have heq := tendsto_nhds_unique hlim2 htend
      have hpos : 0 < (ConformalImage.mapOut A_L (SL'.η s_L)).im :=
        (ConformalImage.isMapOut_mapOut hAL).1.2.mapsTo hzL'_in_HAL
      rw [heq, Complex.ofReal_im] at hpos; exact lt_irrefl 0 hpos
    have huR_lt_uL : u_R < u_L :=
      tip_coord_lt_of_free_ray hAL hB hALB (half_pos hδL0) hψ_maps_B hgB_ψ
        (fun x hx => hfree_E x (by simpa using hx)) huR_bv hsep_L
    linarith

/-! ### 4. Complete unconditioned two-slit corridor mixture `≪` -/

/-- **Unconditioned two-slit corridor mixture absolute continuity**:
for ANY `flowing k` and `g.ordered k e`, constructs deterministic `(t_L, t_R, δ_col, E_final, A_u, M_u, f₀, a₀)`
on `P_ref = (refWordL k d).field k` (`d = e.sign * g.height k`) such that:
1. `0 < t_L`, `0 < t_R`, `0 < δ_col`, `MeasurableSet E_final`, `0 < P_ref E_final`,
2. For EVERY rational `p : CorridorNestSpec g δ_col`, the measurable pullback
   `T_p h := coordField p.obsWin (f₀ h) (a₀ h) (chi k) (shift h c_shift)` satisfies
   **`g.steps.law.map (restrictField p.obsWin) ≪ (P_ref.restrict E_final).map T_p`**,
3. `P_ref.restrict E_final`-a.e., `(S_L h, S_R h)` are simple interior generated `Pasted` stages
   satisfying `ActiveCapSep (S_L h) (S_R h) t_L t_R`, `f₀ h` is conformal `H ≃ H \ B(h)` extending
   continuously to `Hbar` with `f₀ h x_min = (S_L h).η s_L` and `f₀ h x_max = (S_R h).η s_R`,
   and `Lift H (f₀ h) (a₀ h)`! -/
theorem exists_ref_corridor_mixture_ac {k : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) :
    let d := e.sign * g.height k
    let c_shift := e.select (-g.β * chi k) (-d - g.β * chi k)
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordL k d), h)
    let S_R : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
    ∃ (t_L t_R : ℚ) (δ_col : ℝ) (E_final : Set HField)
      (A_L A_R A_u : HField → Window) (M_u : HField → HField)
      (f₀ : HField → ℂ → ℂ) (a₀ : HField → ℂ → ℝ)
      (uL_of uR_of : HField → ℝ),
      0 < (t_L : ℝ) ∧ 0 < (t_R : ℝ) ∧ 0 < δ_col ∧
      MeasurableSet E_final ∧ 0 < P_ref E_final ∧
      Measurable A_L ∧ Measurable A_R ∧
      A_u = (fun h => leaveOpen hWin ![A_L h, A_R h]) ∧ Measurable M_u ∧
      (∀ h, A_L h ≤ hWin) ∧ (∀ h, A_R h ≤ hWin) ∧
      Containment (Background.proper hWin ((refWordL k d).mean k)) P_ref id A_L ∧
      Containment (Background.proper hWin ((refWordL k d).mean k)) P_ref id A_R ∧
      LocalMean (Background.proper hWin ((refWordL k d).mean k)) P_ref id A_u M_u ∧
      Measurable uL_of ∧ Measurable uR_of ∧
      (∀ z ∈ H, Measurable fun h => f₀ h z) ∧
      (∀ h ∈ E_final,
        points (A_L h) = H \ (H ∩ (S_L h).track (t_L : ℝ).toNNReal) ∧
        points (A_R h) = H \ (H ∩ (S_R h).track (t_R : ℝ).toNNReal)) ∧
      (∀ z : ℂ, Measurable ({h | h ∈ E_final ∧ z ∈ H \ Restart.fillH (Restart.prefixSet (S_L h).η (t_L : ℝ).toNNReal (S_R h).η (t_R : ℝ).toNNReal)}.indicator
        fun h => ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (S_L h).η (t_L : ℝ).toNNReal (S_R h).η (t_R : ℝ).toNNReal)) z)) ∧
      (∀ h₁ h₂ : HField, h₁ ∈ E_final → h₂ ∈ E_final →
        A_u h₁ = A_u h₂ → A_L h₁ = A_L h₂ → A_R h₁ = A_R h₂ →
        EqOn (f₀ h₁) (f₀ h₂) H ∧ EqOn (a₀ h₁) (a₀ h₂) H ∧
        (S_L h₁).track (t_L : ℝ).toNNReal = (S_L h₂).track (t_L : ℝ).toNNReal ∧
        (S_R h₁).track (t_R : ℝ).toNNReal = (S_R h₂).track (t_R : ℝ).toNNReal ∧
        (S_L h₁).W (t_L : ℝ).toNNReal = (S_L h₂).W (t_L : ℝ).toNNReal ∧
        (S_R h₁).W (t_R : ℝ).toNNReal = (S_R h₂).W (t_R : ℝ).toNNReal) ∧
      (∀ᵐ h ∂P_ref.restrict E_final,
        let s_L := (t_L : ℝ).toNNReal
        let s_R := (t_R : ℝ).toNNReal
        let B := Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R)
        let x_min := e.select g.y g.x
        let x_max := e.select g.x g.y
        ActiveCapSep (S_L h) (S_R h) t_L t_R ∧
        points (A_L h) = H \ (H ∩ (S_L h).track s_L) ∧
        points (A_R h) = H \ (H ∩ (S_R h).track s_R) ∧
        points (A_u h) = H \ (H ∩ ((S_L h).track s_L ∪ (S_R h).track s_R)) ∧
        ConformalImage.IsHPHull B ∧
        uL_of h < uR_of h ∧
        (∀ w ∈ H, ConformalImage.mapOut B (f₀ h w) =
          (((uR_of h - uL_of h) / (x_max - x_min) : ℝ) : ℂ) * w +
            ((uL_of h - ((uR_of h - uL_of h) / (x_max - x_min)) * x_min : ℝ) : ℂ)) ∧
        Harmonic (points (A_u h)) (hvalue (M_u h)) ∧
        DifferentiableOn ℂ (f₀ h) H ∧ BijOn (f₀ h) H (H \ B) ∧
        (∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
          f_ext (x_min : ℂ) = (S_L h).η s_L ∧ f_ext (x_max : ℂ) = (S_R h).η s_R ∧
          MapsTo f_ext (Ioo (x_min - δ_col) (x_min + δ_col) |> (fun S => (fun t : ℝ => (t : ℂ)) '' S)) H ∧
          MapsTo f_ext (Ioo (x_max - δ_col) (x_max + δ_col) |> (fun S => (fun t : ℝ => (t : ℂ)) '' S)) H) ∧
        Lift H (f₀ h) (a₀ h) ∧
        (∀ w ∈ H, a₀ h w = -(RLC.G8Det.Late.canonDerivLog B (f₀ h w)).im) ∧
        (∀ t ∈ Ioo (x_min - δ_col) (x_min + δ_col),
          Tendsto (fun z =>
            hvalue (M_u h) (f₀ h z) +
              chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_L h).track s_L)) (f₀ h z)).im -
              Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_L h).track s_L)) (f₀ h z) - ((S_L h).W s_L : ℂ)))
            (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
        (∀ t ∈ Ioo (x_max - δ_col) (x_max + δ_col),
          Tendsto (fun z =>
            hvalue (M_u h) (f₀ h z) - d +
              chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_R h).track s_R)) (f₀ h z)).im -
              Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_R h).track s_R)) (f₀ h z) - ((S_R h).W s_R : ℂ)))
            (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
        (S_L h).generated ∧ Continuous (S_L h).W ∧ (S_L h).W 0 = 0 ∧ (S_L h).life = ⊤ ∧
        (S_L h).path.Simple ∧ halfChord (S_L h).path ∧ MapsTo (S_L h).path.run (Ioo 0 1) half ∧
        (S_R h).generated ∧ Continuous (S_R h).W ∧ (S_R h).W 0 = 0 ∧ (S_R h).life = ⊤ ∧
        (S_R h).path.Simple ∧ halfChord (S_R h).path ∧ MapsTo (S_R h).path.run (Ioo 0 1) half ∧
        Pasted (S_L h).path (S_R h).path .right ∧ Pasted (S_R h).path (S_L h).path .left) ∧
      (∀ p : CorridorNestSpec g δ_col,
        let T_p : HField → Fld p.obsWin := fun h =>
          coordField p.obsWin (f₀ h) (a₀ h) (chi k) (shift h c_shift)
        AEMeasurable T_p (P_ref.restrict E_final) ∧
        g.steps.law.map (restrictField p.obsWin) ≪ (P_ref.restrict E_final).map T_p) := by
  intro d c_shift P_ref S_L S_R
  have hd : 0 < d := hg.2.2
  have hxy : g.x ≠ g.y := hg.1.2.1
  let x_min := e.select g.y g.x
  let x_max := e.select g.x g.y
  have hxmin : x_min < x_max := by
    have h1 := hg.2.1; cases e <;> simp [x_min, x_max, Side.select, Side.sign] at h1 ⊢ <;> linarith
  obtain ⟨hP, hSL, hSR, hL_path, hR_path⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P_ref := hP
  -- 1. Deterministic active cut times `(t_L, t_R)` with positive probability!
  obtain ⟨⟨t_L, t_R⟩, _, _, _, _, hdisk_pos0⟩ := exists_pos_prob_active_with_disks hk hd .left
  let s_L := (t_L : ℝ).toNNReal
  let s_R := (t_R : ℝ).toNNReal
  have htL_pos : 0 < (t_L : ℝ) := by
    obtain ⟨h0, hh0⟩ := Set.nonempty_iff_ne_empty.2 fun hem => hdisk_pos0.ne' (by rw [hem, measure_empty])
    exact hh0.1.1
  have htR_pos : 0 < (t_R : ℝ) := by
    obtain ⟨h0, hh0⟩ := Set.nonempty_iff_ne_empty.2 fun hem => hdisk_pos0.ne' (by rw [hem, measure_empty])
    exact hh0.1.2.1
  have hsL_pos : 0 < s_L := Real.toNNReal_pos.2 htL_pos
  have hsR_pos : 0 < s_R := Real.toNNReal_pos.2 htR_pos
  have hact_pos : 0 < P_ref {h | ActiveCapSep (S_L h) (S_R h) t_L t_R ∧ pt ((S_R h).η s_R) ∉ (S_L h).path.trace} :=
    lt_of_lt_of_le hdisk_pos0 (measure_mono fun _ h => ⟨h.1, h.2.1⟩)
  -- 2. Single-slit & two-slit union `LocalMean` with exact `stageMean` formulas!
  obtain ⟨A_L, M_L, hAL_m, hML_m, hAL_sub, hAL_eq, hML_val, hML_free, hLM_L, hLE_L⟩ :=
    singleSlit_localMean_with_stageMean hk.1 (refWordL_legal hk hd) hsL_pos
  obtain ⟨A_R', M_R', hAR'_m, hMR'_m, hAR'_sub, hAR'_eq, hMR'_val, hMR'_free, hLM_R', _⟩ :=
    singleSlit_localMean_with_stageMean hk.1 (refWordR_legal hk hd) hsR_pos
  have hsh_neg : Measurable (fun h : HField => shift h (-d)) := N25_2.measurable_add_fld _
  have hsh_pos : Measurable (fun h : HField => shift h d) := N25_2.measurable_add_fld _
  let A_R : HField → Window := fun h => A_R' (shift h (-d))
  let M_R : HField → HField := fun h => shift (M_R' (shift h (-d))) d
  have hAR_m : Measurable A_R := hAR'_m.comp hsh_neg
  have hMR_m : Measurable M_R := hsh_pos.comp (hMR'_m.comp hsh_neg)
  have hAR_sub : ∀ h, points (A_R h) ⊆ H := fun h => hAR'_sub (shift h (-d))
  have hshift := shift_hasLaw_refWordR hk hd
  have hAR_eq : ∀ᵐ h ∂P_ref, points (A_R h) = H \ (H ∩ (S_R h).track s_R) := by
    rw [← hshift.2] at hAR'_eq; exact ae_of_ae_map hshift.1 hAR'_eq
  have hMR_val : ∀ᵐ h ∂P_ref, ∀ z ∈ QuantumZipper.H \ Restart.fillH ((S_R h).track s_R),
      hvalue (M_R h) z =
        ((S_R h).reword (refWordR k d) s_R).mean k
          (ConformalImage.mapOut (Restart.fillH ((S_R h).track s_R)) z - ((S_R h).W s_R : ℂ)) -
        chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_R h).track s_R)) z).im + d := by
    rw [← hshift.2] at hMR'_val
    have hharmR' : ∀ᵐ h ∂P_ref, HarmonicDist (M_R' (shift h (-d))) (points (A_R h)) := by
      have h1 := hLM_R'.2.2.2.1; rw [← hshift.2] at h1; exact ae_of_ae_map hshift.1 h1
    filter_upwards [ae_of_ae_map hshift.1 hMR'_val, hAR_eq, hharmR'] with h hv hA hharm z hz
    have hzA : z ∈ points (A_R h) := by
      rw [hA]; exact ⟨hz.1, fun h1 => hz.2 (Restart.subset_fillH h1)⟩
    rw [hvalue_shift_const (A_R h).isOpen (hAR_sub h) hharm d hzA, hv z hz]
  have hMR_free : ∀ᵐ h ∂P_ref, ∃ r > 0, ∀ u ∈ Ioo (-r) r, u ≠ 0 →
      ((S_R h).reword (refWordR k d) s_R).heights k u = if u < 0 then -lam k else lam k := by
    rw [← hshift.2] at hMR'_free; exact ae_of_ae_map hshift.1 hMR'_free
  have hLM_R : LocalMean (Background.proper hWin ((refWordL k d).mean k)) P_ref id A_R M_R := by
    haveI : IsProbabilityMeasure ((refWordR k d).field k) := by
      rw [← hshift.2]; exact Measure.isProbabilityMeasure_map hshift.1
    have h1 := localMean_shift_const d hLM_R'
    have hmap_pos : ((refWordR k d).field k).map (fun h => shift h d) = P_ref := by
      rw [← hshift.2, Measure.map_map hsh_pos hsh_neg]
      have hid : (fun h : HField => shift (shift h (-d)) d) = id := funext fun h => by
        rw [N25_2Pin.shift_shift, neg_add_cancel, N25_2Pin.shift_zero]
      rw [hid, Measure.map_id]
    have hA_c : A_R ∘ (fun h => shift h d) = A_R' := funext fun h => by simp [A_R, N25_2Pin.shift_shift]
    have hM_c : M_R ∘ (fun h => shift h d) = fun h => shift (M_R' h) d := funext fun h => by simp [M_R, N25_2Pin.shift_shift]
    have hHarm_R : ∀ᵐ h ∂P_ref, HarmonicDist (M_R h) (points (A_R h)) := by
      rw [← hmap_pos]; exact AeFactor.ae_map_of_ae hsh_pos (by simpa only [hA_c, hM_c] using h1.2.2.2.1)
    have h2 := localMean_pushforward (m := fun z => (refWordR k d).mean k z + d)
      hsh_pos hAR_m hMR_m (ae_of_all _ hAR_sub) (by rwa [hmap_pos]) (by simpa only [hA_c, hM_c] using h1)
    rwa [hmap_pos] at h2
  have hne_top : hWin ≠ ⊤ := fun htop => by have : (0 : ℂ) ∈ H := htop ▸ trivial; simp [H] at this
  have hb_val : (Background.proper hWin ((refWordL k d).mean k)).valid :=
    Or.inl ⟨LQGMetric.zbAdmissible_of_subset_H subset_rfl, hne_top, (N4_1.mean_spec' k (refWordL k d)).1, rfl⟩
  have hP_eq : P_ref = (Background.proper hWin ((refWordL k d).mean k)).law := by
    unfold Background.law Background.proper; rw [if_neg hne_top]; rfl
  obtain ⟨M_u', hLM_u'⟩ := twoSlit_localExperiment hb_val hP_eq hAL_m hAR_m
    (ae_of_all _ fun h => ⟨hAL_sub h, fun ht => absurd ht hne_top⟩)
    (ae_of_all _ fun h => ⟨hAR_sub h, fun ht => absurd ht hne_top⟩)
    hLE_L ⟨M_R, hLM_R⟩
  let A_u : HField → Window := fun h => leaveOpen hWin ![A_L h, A_R h]
  have hAu_m : Measurable A_u := measurable_leaveOpen_two hAL_m hAR_m
  have hAu_sub : ∀ h, points (A_u h) ⊆ H := fun h z hz =>
    (points_leaveOpen_subset hWin ![A_L h, A_R h] hz).1
  let M_u : HField → HField := hLM_u'.2.1.mk M_u'
  have hMu_m : Measurable M_u := hLM_u'.2.1.measurable_mk
  have hMu_ae : M_u' =ᵐ[P_ref] M_u := hLM_u'.2.1.ae_eq_mk
  have hLM_u : LocalMean (Background.proper hWin ((refWordL k d).mean k)) P_ref id A_u M_u := by
    have hpair_ae : (fun h => (A_u h, (Background.proper hWin ((refWordL k d).mean k)).gauge.pin (M_u' h))) =ᵐ[P_ref]
        (fun h => (A_u h, (Background.proper hWin ((refWordL k d).mean k)).gauge.pin (M_u h))) :=
      hMu_ae.mono fun h hh => Prod.ext rfl (congrArg _ hh)
    have hG_eq := N21_1Pair.disk_readSigma_congr hpair_ae
    refine ⟨?_, hMu_m.aemeasurable, ?_, ?_, aemeasurable_const, ?_, ?_⟩
    · rw [← hG_eq]; exact hLM_u'.1
    · rw [← hG_eq]
      refine ⟨hMu_m.aemeasurable, fun B hB => ?_⟩
      obtain ⟨C, hC', hCE⟩ := hLM_u'.2.2.1.2 B hB
      exact ⟨C, hC', by filter_upwards [hCE, hMu_ae] with h h1 h2; simpa [h2] using h1⟩
    · filter_upwards [hLM_u'.2.2.2.1, hMu_ae] with h h1 h2; rwa [← h2]
    · rw [← hG_eq]; exact hLM_u'.2.2.2.2.2.1
    · intro φ; rw [← hG_eq]
      exact (condExp_congr_ae (hMu_ae.mono fun h hh => by rw [hh])).symm.trans (hLM_u'.2.2.2.2.2.2 φ)
  have hAu_eq : ∀ᵐ h ∂P_ref, points (A_u h) = H \ (H ∩ ((S_L h).track s_L ∪ (S_R h).track s_R)) := by
    filter_upwards [hAL_eq, hAR_eq] with h h1 h2
    rw [points_leaveOpen_two hWin (A_L h) (A_R h) (hAL_sub h) (hAR_sub h), h1, h2]
    ext z; simp only [mem_inter_iff, mem_diff, mem_union]; tauto
  -- 3. `P_ref`-a.s. global properties of `(S_L h, S_R h)`.
  have hconstL : ∀ s : Side, ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ s.ray, (refWordL k d).cum s |x| = r := fun s => by
    cases s with
    | left => exact ⟨0, le_rfl, fun _ _ => by simp [refWordL, Word.one, Word.cum]⟩
    | right => exact ⟨d / lam k, (div_pos hd (lam_pos hk.1)).le, fun _ _ => by simp [refWordL, Word.one, Word.cum, abs_nonneg]⟩
  have hconstR : ∀ s : Side, ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ s.ray, (refWordR k d).cum s |x| = r := fun s => by
    cases s with
    | left => exact ⟨d / lam k, (div_pos hd (lam_pos hk.1)).le, fun _ _ => by simp [refWordR, Word.one, Word.cum, abs_nonneg]⟩
    | right => exact ⟨0, le_rfl, fun _ _ => by simp [refWordR, Word.one, Word.cum]⟩
  have hgood_pair : ∀ᵐ h ∂P_ref,
      (S_L h).generated ∧ Continuous (S_L h).W ∧ (S_L h).W 0 = 0 ∧ (S_L h).life = ⊤ ∧
      (S_L h).path.Simple ∧ halfChord (S_L h).path ∧ MapsTo (S_L h).path.run (Ioo 0 1) half ∧
      (S_R h).generated ∧ Continuous (S_R h).W ∧ (S_R h).W 0 = 0 ∧ (S_R h).life = ⊤ ∧
      (S_R h).path.Simple ∧ halfChord (S_R h).path ∧ MapsTo (S_R h).path.run (Ioo 0 1) half ∧
      Pasted (S_L h).path (S_R h).path .right ∧ Pasted (S_R h).path (S_L h).path .left := by
    filter_upwards [ae_stage_simple_interior hk (refWordL_legal hk hd) hconstL hSL,
      ae_stage_simple_interior hk (refWordR_legal hk hd) hconstR hSR,
      ae_pasted_refPair hk hd] with h hL hR hp
    exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2, hp.1, hp.2⟩
  -- 4. Countable exhaustion over `(D_L, d_L, D_R, d_R, x₀L, ρL, x₀R, ρR, qδ)` (using rotated disks!).
  obtain ⟨r_gx0, hr_gx0, hgx_ht0, hgx_nm0⟩ := freeAt_word_heights hk.1 hg.1.1 hg.1.2.2.1
  obtain ⟨r_gy0, hr_gy0, hgy_ht0, hgy_nm0⟩ := freeAt_word_heights hk.1 hg.1.1 hg.1.2.2.2
  obtain ⟨r_gx, hr_gx, _, hgx_zero⟩ := word_zero_heights_eq_shift hg.1.1 hk.1 g.x g.α hr_gx0 hgx_ht0 hgx_nm0
  obtain ⟨r_gy, hr_gy, _, hgy_zero⟩ := word_zero_heights_eq_shift hg.1.1 hk.1 g.y g.β hr_gy0 hgy_ht0 hgy_nm0
  have hcal := shift_boundary_calibration hg
  let QParams := {q : (SepDisk × PythDir) × (SepDisk × PythDir) × (ℚ × ℚ × ℚ × ℚ × ℚ) //
    q.1.1.valid ∧ q.2.1.1.valid ∧
    0 < (q.2.2.2.1 : ℝ) ∧ (q.2.2.2.1 : ℝ) ≤ 1 ∧ 0 < (q.2.2.2.2.2.1 : ℝ) ∧ (q.2.2.2.2.2.1 : ℝ) ≤ 1 ∧
    0 < (q.2.2.2.2.2.2 : ℝ) ∧ (q.2.2.2.2.2.2 : ℝ) < min (min r_gx r_gy) (|g.x - g.y| / 4)}
  haveI : Countable QParams := Subtype.countable
  have hAu_leL : ∀ᵐ h ∂P_ref, A_u h ≤ A_L h := ae_of_all _ fun h z hz =>
    (points_leaveOpen_two hWin (A_L h) (A_R h) (hAL_sub h) (hAR_sub h) ▸ hz).1
  have hAu_leR : ∀ᵐ h ∂P_ref, A_u h ≤ A_R h := ae_of_all _ fun h z hz =>
    (points_leaveOpen_two hWin (A_L h) (A_R h) (hAL_sub h) (hAR_sub h) ▸ hz).2
  have hR_bdd : ∀ᵐ h ∂P_ref, ∃ R : ℝ, 0 ≤ R ∧
      (∀ z ∈ H, R < ‖z‖ → z ∈ points (A_L h)) ∧
      (∀ z ∈ H, R < ‖z‖ → z ∈ points (A_R h)) ∧
      (∀ z ∈ H, R < ‖z‖ → z ∈ points (A_u h)) := by
    filter_upwards [hgood_pair, hAL_eq, hAR_eq, hAu_eq] with h hgp h1 h2 h3
    have hK1 : IsCompact ((S_L h).track s_L) := isCompact_Icc.image hgp.1.1.1
    have hK2 : IsCompact ((S_R h).track s_R) := isCompact_Icc.image hgp.2.2.2.2.2.2.2.1.1.1
    obtain ⟨R, hR⟩ := (hK1.union hK2).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max R 0, le_max_right _ _, fun z hzH hzR => ?_, fun z hzH hzR => ?_, fun z hzH hzR => ?_⟩
    · rw [h1]; refine ⟨hzH, fun hm => ?_⟩
      have := hR (Or.inl hm.2); rw [Metric.mem_closedBall, dist_zero_right] at this; linarith [le_max_left R 0]
    · rw [h2]; refine ⟨hzH, fun hm => ?_⟩
      have := hR (Or.inr hm.2); rw [Metric.mem_closedBall, dist_zero_right] at this; linarith [le_max_left R 0]
    · rw [h3]; refine ⟨hzH, fun hm => ?_⟩
      have := hR hm.2; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith [le_max_left R 0]
  have hodd_all : ∀ q : QParams,
      let D_L := q.1.1.1; let u_L := pythUnit q.1.1.2
      let D_R := q.1.2.1.1; let u_R := pythUnit q.1.2.1.2
      let x₀L := (q.1.2.2.1 : ℝ); let ρL := (q.1.2.2.2.1 : ℝ)
      let x₀R := (q.1.2.2.2.2.1 : ℝ); let ρR := (q.1.2.2.2.2.2.1 : ℝ)
      ∃ (f_locL f_locR : Window → ℂ → ℂ) (E_gL E_gR : Set Window),
        (∀ W : Window, let K_W := rotMobiusDiskToH D_L u_L '' (rotCompactBase D_L u_L \ points W)
          IsPreconnected (K_W ∪ Restart.lowerHalf) →
          MapsTo (f_locL W) (halfDisk ρL) (Metric.closedBall D_L.center ((D_L.rad : ℝ) / 2)) → W ∈ E_gL) ∧
        (∀ W : Window, let K_W := rotMobiusDiskToH D_L u_L '' (rotCompactBase D_L u_L \ points W)
          IsPreconnected (K_W ∪ Restart.lowerHalf) → ∀ z ∈ halfDisk ρL,
            rotMobiusDiskToH D_L u_L (f_locL W z) ∈ QuantumZipper.H \ Restart.fillH K_W ∧
            ConformalImage.mapOut (Restart.fillH K_W) (rotMobiusDiskToH D_L u_L (f_locL W z)) = z + (x₀L : ℂ)) ∧
        (∀ W : Window, ∀ z ∈ halfDisk ρL, f_locL W z ∈ D_L.ball) ∧
        (∀ W : Window, let K_W := rotMobiusDiskToH D_R u_R '' (rotCompactBase D_R u_R \ points W)
          IsPreconnected (K_W ∪ Restart.lowerHalf) →
          MapsTo (f_locR W) (halfDisk ρR) (Metric.closedBall D_R.center ((D_R.rad : ℝ) / 2)) → W ∈ E_gR) ∧
        (∀ W : Window, let K_W := rotMobiusDiskToH D_R u_R '' (rotCompactBase D_R u_R \ points W)
          IsPreconnected (K_W ∪ Restart.lowerHalf) → ∀ z ∈ halfDisk ρR,
            rotMobiusDiskToH D_R u_R (f_locR W z) ∈ QuantumZipper.H \ Restart.fillH K_W ∧
            ConformalImage.mapOut (Restart.fillH K_W) (rotMobiusDiskToH D_R u_R (f_locR W z)) = z + (x₀R : ℂ)) ∧
        (∀ W : Window, ∀ z ∈ halfDisk ρR, f_locR W z ∈ D_R.ball) ∧
        (∀ᵐ h ∂P_ref,
          (points (A_L h) ∩ D_L.cball = points (A_u h) ∩ D_L.cball → A_L h ∈ E_gL →
            ∀ r' ∈ Ioo 0 ρL, oddAcross r' (hvalue (M_u h - M_L h) ∘ f_locL (A_u h))) ∧
          (points (A_R h) ∩ D_R.cball = points (A_u h) ∩ D_R.cball → A_R h ∈ E_gR →
            ∀ r' ∈ Ioo 0 ρR, oddAcross r' (hvalue (M_u h - M_R h) ∘ f_locR (A_u h)))) := fun q => by
    obtain ⟨fL, EL, hEL_in, hEL_mo, hEL_ball, hoddL⟩ := rot_concrete_localDisk_oddAcross
      hAL_m hAu_m hAL_sub hAu_sub hLM_L hLM_u hAu_leL
      (hR_bdd.mono fun _ ⟨R, hR0, h1, _, h3⟩ => ⟨R, hR0, h1, h3⟩)
      q.2.1 (norm_pythUnit q.1.1.2) q.1.2.2.1 q.1.2.2.2.1 q.2.2.2.1 q.2.2.2.2.1
    obtain ⟨fR, ER, hER_in, hER_mo, hER_ball, hoddR⟩ := rot_concrete_localDisk_oddAcross
      hAR_m hAu_m hAR_sub hAu_sub hLM_R hLM_u hAu_leR
      (hR_bdd.mono fun _ ⟨R, hR0, _, h2, h3⟩ => ⟨R, hR0, h2, h3⟩)
      q.2.2.1 (norm_pythUnit q.1.2.1.2) q.1.2.2.2.2.1 q.1.2.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1
    exact ⟨fL, fR, EL, ER, hEL_in, hEL_mo, hEL_ball, hER_in, hER_mo, hER_ball, hoddL.and hoddR⟩
  choose f_locL f_locR E_gL E_gR hEL_in hEL_mo hEL_ball hER_in hER_mo hER_ball hodd_ae using hodd_all
  -- Define `Ev_q q` of active configurations matched with rotated disks & collars `q`!
  let Ev_q (q : QParams) : Set HField :=
    let D_L := q.1.1.1; let D_R := q.1.2.1.1
    {h | ActiveCapSep (S_L h) (S_R h) t_L t_R ∧
      pt ((S_R h).η s_R) ∉ (S_L h).path.trace ∧
      (S_L h).η s_L ∈ Metric.ball D_L.center ((D_L.rad : ℝ) / 4) ∧
      Disjoint ((S_R h).track s_R) D_L.cball ∧
      (S_R h).η s_R ∈ Metric.ball D_R.center ((D_R.rad : ℝ) / 4) ∧
      Disjoint ((S_L h).track s_L) D_R.cball ∧
      points (A_u h) = H \ (H ∩ ((S_L h).track s_L ∪ (S_R h).track s_R)) ∧
      Harmonic (points (A_u h)) (hvalue (M_u h)) ∧
      ((S_L h).generated ∧ Continuous (S_L h).W ∧ (S_L h).W 0 = 0 ∧ (S_L h).life = ⊤ ∧
       (S_L h).path.Simple ∧ halfChord (S_L h).path ∧ MapsTo (S_L h).path.run (Ioo 0 1) half) ∧
      ((S_R h).generated ∧ Continuous (S_R h).W ∧ (S_R h).W 0 = 0 ∧ (S_R h).life = ⊤ ∧
       (S_R h).path.Simple ∧ halfChord (S_R h).path ∧ MapsTo (S_R h).path.run (Ioo 0 1) half) ∧
      Pasted (S_L h).path (S_R h).path .right ∧ Pasted (S_R h).path (S_L h).path .left ∧
      (∃ (u_L u_R : ℝ) (ψ : ℂ → ℂ),
        u_L < u_R ∧
        ContinuousOn ψ Hbar ∧
        BijOn ψ H (H \ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R)) ∧
        (∀ w ∈ H, ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R)) (ψ w) = w) ∧
        ψ (u_L : ℂ) = (S_L h).η s_L ∧ ψ (u_R : ℂ) = (S_R h).η s_R ∧
        Tendsto (ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R)))
          (𝓝[H \ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R)] ((S_L h).η s_L)) (𝓝 (u_L : ℂ)) ∧
        Tendsto (ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R)))
          (𝓝[H \ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R)] ((S_R h).η s_R)) (𝓝 (u_R : ℂ)) ∧
        let a_aff := (u_R - u_L) / (x_max - x_min)
        let b_aff := u_L - a_aff * x_min
        let f₀ : ℂ → ℂ := fun z => ψ ((a_aff : ℂ) * z + (b_aff : ℂ))
        let a₀ : ℂ → ℝ := fun z => -(RLC.G8Det.Late.canonDerivLog
          (Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R)) (f₀ z)).im
        (∀ t ∈ Ioo (x_min - q.1.2.2.2.2.2.2) (x_min + q.1.2.2.2.2.2.2),
          f₀ (t : ℂ) ∈ Metric.ball q.1.1.1.center ((q.1.1.1.rad : ℝ) / 2) ∧
          Tendsto (fun z =>
            hvalue (M_u h) (f₀ z) +
              chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_L h).track s_L)) (f₀ z)).im -
              Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_L h).track s_L)) (f₀ z) - ((S_L h).W s_L : ℂ)))
            (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
        (∀ t ∈ Ioo (x_max - q.1.2.2.2.2.2.2) (x_max + q.1.2.2.2.2.2.2),
          f₀ (t : ℂ) ∈ Metric.ball q.1.2.1.1.center ((q.1.2.1.1.rad : ℝ) / 2) ∧
          Tendsto (fun z =>
            hvalue (M_u h) (f₀ z) - d +
              chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_R h).track s_R)) (f₀ z)).im -
              Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_R h).track s_R)) (f₀ z) - ((S_R h).W s_R : ℂ)))
            (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
        ∀ p : CorridorNestSpec g q.1.2.2.2.2.2.2,
          (p.b.toCorridor g.x g.y f₀ a₀).fits (A_u h) ∧
          (p.b.toCorridor g.x g.y f₀ a₀).matched k (g.steps.word k 0 0)
            (fun w => hvalue (M_u h) w + c_shift))}
  -- Prove a.e. configuration in the active event belongs to `Ev_q q` for SOME `q : QParams`!
  have hcover_act : ∀ᵐ h ∂P_ref,
      (ActiveCapSep (S_L h) (S_R h) t_L t_R ∧ pt ((S_R h).η s_R) ∉ (S_L h).path.trace) →
      ∃ q : QParams, h ∈ Ev_q q := by
    filter_upwards [hAL_eq, hAR_eq, hAu_eq, hML_val, hMR_val, hML_free, hMR_free,
      hLM_L.2.2.2.1, hLM_R.2.2.2.1, hLM_u.2.2.2.1, hgood_pair, ae_all_iff.2 hodd_ae]
      with h hALe hARe hAue hMLv hMRv hMLf hMRf hMLharm hMRharm hMuharm hgp hodd ⟨hsep, hzR_off⟩
    obtain ⟨hgaL, hWL, h0L, hlL, hsaL, hhL, hintL, hgaR, hWR, h0R, hlR, hsaR, hhR, hintR, hLR, hRL⟩ := hgp
    have h0L_eta : (S_L h).η 0 = 0 := by have := hgaL.1.2.1; rw [h0L] at this; exact this
    have h0R_eta : (S_R h).η 0 = 0 := by have := hgaR.1.2.1; rw [h0R] at this; exact this
    obtain ⟨u_L, u_R, w_L, w_R, ψ, hu_lt, hψ_cont, hψ_bij, hgB_ψ, hψ_uL, hψ_uR,
      δ_tw, hδ_tw, ⟨τL_ext, hτL_eq, hτL_rbc, hτL_0⟩, hθL, ⟨τR_ext, hτR_eq, hτR_rbc, hτR_0⟩, hθR⟩ :=
      twoSlit_order_and_zero_winding_of_pasted hxmin
        hgaL hWL h0L hlL hsaL hhL hintL hgaR hWR h0R hlR hsaR hhR hintR hLR hRL hsep hzR_off
    let B := Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R)
    let A_Lh := Restart.fillH ((S_L h).track s_L)
    let A_Rh := Restart.fillH ((S_R h).track s_R)
    have hB_hull : ConformalImage.IsHPHull B :=
      RLC.G8Det.Late.isHPHull_jointHull hgaL.1.1 hgaR.1.1 h0L_eta h0R_eta s_L s_R
    have hAL_hull : ConformalImage.IsHPHull A_Lh := N29_3.isHPHull hgaL.1.1 h0L_eta s_L
    have hAR_hull : ConformalImage.IsHPHull A_Rh := N29_3.isHPHull hgaR.1.1 h0R_eta s_R
    let a_aff := (u_R - u_L) / (x_max - x_min)
    let b_aff := u_L - a_aff * x_min
    let f₀ : ℂ → ℂ := fun z => ψ ((a_aff : ℂ) * z + (b_aff : ℂ))
    let a₀ : ℂ → ℝ := fun z => -(RLC.G8Det.Late.canonDerivLog B (f₀ z)).im
    have ha_aff_pos : 0 < a_aff := div_pos (sub_pos.2 hu_lt) (sub_pos.2 hxmin)
    have hf₀_cont : ContinuousOn f₀ Hbar :=
      hψ_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn fun z hz => by
        change 0 ≤ ((a_aff : ℂ) * z + (b_aff : ℂ)).im; simp [Complex.mul_im]; exact mul_nonneg ha_aff_pos.le hz
    have hf₀_maps_B : MapsTo f₀ H (H \ B) := fun z hz =>
      hψ_bij.mapsTo (by change 0 < ((a_aff : ℂ) * z + (b_aff : ℂ)).im; simp [Complex.mul_im]; exact mul_pos ha_aff_pos hz)
    have hf₀_xmin : f₀ (x_min : ℂ) = (S_L h).η s_L := by
      have hax : (a_aff : ℂ) * (x_min : ℂ) + (b_aff : ℂ) = (u_L : ℂ) := by dsimp [b_aff]; push_cast; ring
      rw [show f₀ (x_min : ℂ) = ψ ((a_aff : ℂ) * (x_min : ℂ) + (b_aff : ℂ)) from rfl, hax, hψ_uL]
    have hf₀_xmax : f₀ (x_max : ℂ) = (S_R h).η s_R := by
      have hne : x_max - x_min ≠ 0 := (sub_pos.2 hxmin).ne'
      have hax : (a_aff : ℂ) * (x_max : ℂ) + (b_aff : ℂ) = (u_R : ℂ) := by dsimp [a_aff, b_aff]; push_cast; field_simp [hne]; ring
      rw [show f₀ (x_max : ℂ) = ψ ((a_aff : ℂ) * (x_max : ℂ) + (b_aff : ℂ)) from rfl, hax, hψ_uR]
    have hf₀_inf : ∀ x₀ : ℝ, Tendsto (fun t : ℝ => ‖f₀ ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖) atTop atTop := fun x₀ => by
      obtain ⟨MB, hMB⟩ := (ConformalImage.isMapOut_mapOut hB_hull).exists_norm_sub_le hB_hull
      refine tendsto_atTop_mono' atTop (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => ?_)
        (tendsto_atTop_add_const_right atTop (-MB) (Tendsto.const_mul_atTop ha_aff_pos tendsto_id))
      have hzH : (x₀ : ℂ) + (t : ℂ) * Complex.I ∈ H := by change 0 < ((x₀ : ℂ) + (t : ℂ) * Complex.I).im; simpa using ht
      have h1 := hMB _ (hf₀_maps_B hzH)
      have hmap : ConformalImage.mapOut B (f₀ ((x₀ : ℂ) + (t : ℂ) * Complex.I)) =
          (a_aff : ℂ) * ((x₀ : ℂ) + (t : ℂ) * Complex.I) + (b_aff : ℂ) :=
        hgB_ψ _ (by change 0 < ((a_aff : ℂ) * ((x₀ : ℂ) + (t : ℂ) * Complex.I) + (b_aff : ℂ)).im; simp [Complex.mul_im]; exact mul_pos ha_aff_pos ht)
      rw [hmap] at h1
      have him_le : a_aff * t ≤ ‖(a_aff : ℂ) * ((x₀ : ℂ) + (t : ℂ) * Complex.I) + (b_aff : ℂ)‖ := by
        have h2 := Complex.abs_im_le_norm ((a_aff : ℂ) * ((x₀ : ℂ) + (t : ℂ) * Complex.I) + (b_aff : ℂ))
        have h3 : ((a_aff : ℂ) * ((x₀ : ℂ) + (t : ℂ) * Complex.I) + (b_aff : ℂ)).im = a_aff * t := by simp [Complex.mul_im]
        rw [h3, abs_of_pos (mul_pos ha_aff_pos ht)] at h2; exact h2
      linarith [norm_sub_norm_le ((a_aff : ℂ) * ((x₀ : ℂ) + (t : ℂ) * Complex.I) + (b_aff : ℂ)) (f₀ ((x₀ : ℂ) + (t : ℂ) * Complex.I))]
    -- Construct rotated pole-connected rational disks `(D_L, d_L)` around `(S_L h).η s_L` and `(D_R, d_R)` around `(S_R h).η s_R`!
    obtain ⟨D_L, d_L, t_hitL, hDL_v, ht_hitL_pos, hDL_tip, hDL_opp, hDL_own, hrayL_in, hrayL_hit⟩ :=
      exists_rotDisk_with_ray_exit hB_hull (fun z hz => ⟨hz.1, fun hm => hz.2 (Restart.subset_fillH ⟨hz.1, Or.inl hm⟩)⟩)
        (isCompact_Icc.image hgaL.1.1).isClosed (isCompact_Icc.image hgaR.1.1).isClosed
        hf₀_cont hf₀_maps_B (hf₀_inf x_min) hf₀_xmin hsep.2.2.1 hsep.2.2.2.2.1
    obtain ⟨D_R, d_R, t_hitR, hDR_v, ht_hitR_pos, hDR_tip, hDR_opp, hDR_own, hrayR_in, hrayR_hit⟩ :=
      exists_rotDisk_with_ray_exit hB_hull (fun z hz => ⟨hz.1, fun hm => hz.2 (Restart.subset_fillH ⟨hz.1, Or.inr hm⟩)⟩)
        (isCompact_Icc.image hgaR.1.1).isClosed (isCompact_Icc.image hgaL.1.1).isClosed
        hf₀_cont hf₀_maps_B (hf₀_inf x_max) hf₀_xmax hsep.2.2.2.1 hsep.2.2.2.2.2.1
    let uL_dir := pythUnit d_L; let uR_dir := pythUnit d_R
    have huL_norm : ‖uL_dir‖ = 1 := norm_pythUnit d_L
    have huR_norm : ‖uR_dir‖ = 1 := norm_pythUnit d_R
    have hpreL : IsPreconnected ((rotMobiusDiskToH D_L uL_dir '' (rotCompactBase D_L uL_dir \ points (A_L h))) ∪ Restart.lowerHalf) := by
      have heqK : rotCompactBase D_L uL_dir \ points (A_L h) = rotCompactBase D_L uL_dir ∩ (S_L h).track s_L := by
        rw [hALe]; ext z; simp only [mem_diff, mem_inter_iff]
        exact ⟨fun ⟨hb, hn⟩ => ⟨hb, by_contra fun hnt => hn ⟨D_L.cball_subset_H hDL_v hb.1, ⟨D_L.cball_subset_H hDL_v hb.1, hnt⟩⟩⟩,
          fun ⟨hb, ht⟩ => ⟨hb, fun hm => hm.2 ⟨D_L.cball_subset_H hDL_v hb.1, ht⟩⟩⟩
      rw [heqK]; exact isPreconnected_rotMobius_track_union_lowerHalf hDL_v huL_norm hgaL.1.1 h0L_eta hDL_own
    have hpreR : IsPreconnected ((rotMobiusDiskToH D_R uR_dir '' (rotCompactBase D_R uR_dir \ points (A_R h))) ∪ Restart.lowerHalf) := by
      have heqK : rotCompactBase D_R uR_dir \ points (A_R h) = rotCompactBase D_R uR_dir ∩ (S_R h).track s_R := by
        rw [hARe]; ext z; simp only [mem_diff, mem_inter_iff]
        exact ⟨fun ⟨hb, hn⟩ => ⟨hb, by_contra fun hnt => hn ⟨D_R.cball_subset_H hDR_v hb.1, ⟨D_R.cball_subset_H hDR_v hb.1, hnt⟩⟩⟩,
          fun ⟨hb, ht⟩ => ⟨hb, fun hm => hm.2 ⟨D_R.cball_subset_H hDR_v hb.1, ht⟩⟩⟩
      rw [heqK]; exact isPreconnected_rotMobius_track_union_lowerHalf hDR_v huR_norm hgaR.1.1 h0R_eta hDR_own
    let K_Lh := rotMobiusDiskToH D_L uL_dir '' (rotCompactBase D_L uL_dir \ points (A_L h))
    let K_Rh := rotMobiusDiskToH D_R uR_dir '' (rotCompactBase D_R uR_dir \ points (A_R h))
    have hKL_cpt : IsCompact K_Lh := ((isCompact_rotCompactBase D_L uL_dir).diff (A_L h).isOpen).image_of_continuousOn
      ((continuousOn_rotMobiusDiskToH hDL_v huL_norm (rotPole_notMem_rotCompactBase hDL_v uL_dir)).mono diff_subset)
    have hKR_cpt : IsCompact K_Rh := ((isCompact_rotCompactBase D_R uR_dir).diff (A_R h).isOpen).image_of_continuousOn
      ((continuousOn_rotMobiusDiskToH hDR_v huR_norm (rotPole_notMem_rotCompactBase hDR_v uR_dir)).mono diff_subset)
    have hBL_hull : ConformalImage.IsHPHull (Restart.fillH K_Lh) :=
      Restart.isHPHull_fillH_of_isPreconnected hKL_cpt hpreL
    have hBR_hull : ConformalImage.IsHPHull (Restart.fillH K_Rh) :=
      Restart.isHPHull_fillH_of_isPreconnected hKR_cpt hpreR
    obtain ⟨δ_bL, hδ_bL, hδ_bL_sub⟩ := Metric.continuousWithinAt_iff.1
      (hf₀_cont (x_min : ℂ) (by change 0 ≤ ((x_min : ℂ)).im; simp)) ((D_L.rad : ℝ) / 8) (by linarith [hDL_v.1])
    obtain ⟨δ_bR, hδ_bR, hδ_bR_sub⟩ := Metric.continuousWithinAt_iff.1
      (hf₀_cont (x_max : ℂ) (by change 0 ≤ ((x_max : ℂ)).im; simp)) ((D_R.rad : ℝ) / 8) (by linarith [hDR_v.1])
    have hψ_diff : DifferentiableOn ℂ ψ H :=
      QuantumZipper.CA.differentiableOn_inv_of_isConformalBijection
        hB_hull.isOpen QuantumZipper.isOpen_H (ConformalImage.isMapOut_mapOut hB_hull).1 hψ_bij.mapsTo hgB_ψ
    have hf₀_diff : DifferentiableOn ℂ f₀ H :=
      hψ_diff.comp ((differentiableOn_const _).mul differentiableOn_id |>.add (differentiableOn_const _))
        fun z hz => by change 0 < ((a_aff : ℂ) * z + (b_aff : ℂ)).im; simp [Complex.mul_im]; exact mul_pos ha_aff_pos hz
    have hf₀_inj : InjOn f₀ H := fun z₁ hz₁ z₂ hz₂ heq => by
      have h1 := hψ_bij.injOn (by change 0 < ((a_aff : ℂ) * z₁ + (b_aff : ℂ)).im; simp [Complex.mul_im]; exact mul_pos ha_aff_pos hz₁)
        (by change 0 < ((a_aff : ℂ) * z₂ + (b_aff : ℂ)).im; simp [Complex.mul_im]; exact mul_pos ha_aff_pos hz₂) heq
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha_aff_pos.ne') (add_right_cancel h1)
    -- Uniform Schwarz-reflection local-collar extractor for BOTH `(D_L, uL_dir)` and `(D_R, uR_dir)`!
    have hΦ_ext : ∀ (D : SepDisk) (hDv : D.valid) (u : ℂ) (hu : ‖u‖ = 1) (W : Window)
        (hKc : IsCompact (rotMobiusDiskToH D u '' (rotCompactBase D u \ points W)))
        (hKpre : IsPreconnected ((rotMobiusDiskToH D u '' (rotCompactBase D u \ points W)) ∪ Restart.lowerHalf))
        (x₀ δ_b : ℝ) (hδb : 0 < δ_b)
        (hmaps_D : ∀ z ∈ Metric.ball (x₀ : ℂ) δ_b ∩ Hbar, f₀ z ∈ Metric.ball D.center ((D.rad : ℝ) / 2))
        (hnot_dom : ∀ t ∈ Ioo (x₀ - δ_b) (x₀ + δ_b),
          rotMobiusDiskToH D u (f₀ (t : ℂ)) ∉ QuantumZipper.H \ Restart.fillH (rotMobiusDiskToH D u '' (rotCompactBase D u \ points W)))
        (hmaps_dom : ∀ z ∈ Metric.ball (x₀ : ℂ) δ_b ∩ H,
          rotMobiusDiskToH D u (f₀ z) ∈ QuantumZipper.H \ Restart.fillH (rotMobiusDiskToH D u '' (rotCompactBase D u \ points W))),
        ∃ (qx qρ : ℚ) (δ' : ℝ), 0 < (qρ : ℝ) ∧ (qρ : ℝ) ≤ 1 ∧ 0 < δ' ∧ δ' ≤ δ_b ∧
          MapsTo (fun w => rotMobiusHToDisk D u
              (Function.invFunOn (ConformalImage.mapOut (Restart.fillH (rotMobiusDiskToH D u '' (rotCompactBase D u \ points W))))
                (QuantumZipper.H \ Restart.fillH (rotMobiusDiskToH D u '' (rotCompactBase D u \ points W))) (w + (qx : ℂ))))
            (halfDisk qρ) (Metric.closedBall D.center ((D.rad : ℝ) / 2)) ∧
          ∀ t ∈ Ioo (x₀ - δ') (x₀ + δ'),
            (∀ᶠ z in 𝓝[H] (t : ℂ),
              ConformalImage.mapOut (Restart.fillH (rotMobiusDiskToH D u '' (rotCompactBase D u \ points W)))
                (rotMobiusDiskToH D u (f₀ z)) - (qx : ℂ) ∈ halfDisk ((qρ : ℝ) / 4)) ∧
            Tendsto (fun z => (ConformalImage.mapOut (Restart.fillH (rotMobiusDiskToH D u '' (rotCompactBase D u \ points W)))
                (rotMobiusDiskToH D u (f₀ z)) - (qx : ℂ)).im) (𝓝[H] (t : ℂ)) (𝓝 0) := by
      intro D hDv u hu W hKc hKpre x₀ δ_b hδb hmaps_D hnot_dom hmaps_dom
      let K := rotMobiusDiskToH D u '' (rotCompactBase D u \ points W)
      have hBK := Restart.isHPHull_fillH_of_isPreconnected hKc hKpre
      have hgK := ConformalImage.isMapOut_mapOut hBK
      let Φ : ℂ → ℂ := fun z => ConformalImage.mapOut (Restart.fillH K) (rotMobiusDiskToH D u (f₀ z))
      obtain ⟨MK, hMK⟩ := hgK.exists_norm_sub_le hBK
      have hnotP_cb : rotPole D u ∉ Metric.closedBall D.center ((D.rad : ℝ) / 2) := fun hm => by
        have h1 : ‖rotPole D u - D.center‖ ≤ (D.rad : ℝ) / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hm
        have h2 : ‖rotPole D u - D.center‖ = (D.rad : ℝ) := by
          simp [rotPole, norm_mul, Real.norm_of_nonneg hDv.1.le, hu]
        linarith [hDv.1]
      have hmob_cpt : IsCompact (rotMobiusDiskToH D u '' Metric.closedBall D.center ((D.rad : ℝ) / 2)) :=
        (isCompact_closedBall _ _).image_of_continuousOn (continuousOn_rotMobiusDiskToH hDv hu hnotP_cb)
      obtain ⟨Mb, hMb⟩ := hmob_cpt.isBounded.subset_closedBall (0 : ℂ)
      have hΦ_bdd : ∀ z ∈ Metric.ball (x₀ : ℂ) δ_b ∩ H, ‖Φ z‖ ≤ Mb + MK := fun z hz => by
        have h2 : ‖rotMobiusDiskToH D u (f₀ z)‖ ≤ Mb := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            hMb ⟨f₀ z, Metric.ball_subset_closedBall (hmaps_D z ⟨hz.1, H_subset_Hbar hz.2⟩), rfl⟩
        calc ‖Φ z‖ ≤ ‖Φ z - rotMobiusDiskToH D u (f₀ z)‖ + ‖rotMobiusDiskToH D u (f₀ z)‖ := norm_le_add_norm_sub _ _
          _ ≤ MK + Mb := add_le_add (hMK _ (hmaps_dom z hz)) h2
          _ = Mb + MK := add_comm _ _
      have hΦ_im0 : ∀ t ∈ Ioo (x₀ - δ_b) (x₀ + δ_b), Tendsto (fun z => (Φ z).im) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
        have ht_ball : (t : ℂ) ∈ Metric.ball (x₀ : ℂ) δ_b := by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hc_mob : ContinuousAt (rotMobiusDiskToH D u) (f₀ (t : ℂ)) :=
          ((continuousOn_rotMobiusDiskToH hDv hu hnotP_cb).mono Metric.ball_subset_closedBall).continuousAt
            (Metric.isOpen_ball.mem_nhds (hmaps_D (t : ℂ) ⟨ht_ball, by change 0 ≤ ((t : ℂ)).im; simp⟩))
        have hlim_mob : Tendsto (fun z => rotMobiusDiskToH D u (f₀ z)) (𝓝[H] (t : ℂ))
            (𝓝 (rotMobiusDiskToH D u (f₀ (t : ℂ)))) :=
          hc_mob.tendsto.comp ((hf₀_cont (t : ℂ) (by change 0 ≤ ((t : ℂ)).im; simp)).mono H_subset_Hbar)
        exact tendsto_im_mapOut_zero_of_notMem_domain hKc hKpre (M := Mb + MK) (x₀ := 0) (hnot_dom t ht) hlim_mob
          (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball)) self_mem_nhdsWithin)
            fun z hz => hmaps_dom z hz)
          (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball)) self_mem_nhdsWithin)
            fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hΦ_bdd z hz)
      have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball (x₀ : ℂ) δ_b ∩ H) := by
        have hmob_d : DifferentiableOn ℂ (rotMobiusDiskToH D u) (Metric.ball D.center ((D.rad : ℝ) / 2)) := by
          have hrot_d : Differentiable ℂ (rotToNorth D u) :=
            (differentiable_const _).add ((differentiable_const _).mul (differentiable_id.sub (differentiable_const _)))
          have hm_d : DifferentiableOn ℂ (mobiusDiskToH D.center D.rad) (Metric.ball D.center ((D.rad : ℝ) / 2)) := by
            unfold mobiusDiskToH
            refine (differentiableOn_const _).mul
              (((differentiableOn_const _).add ((differentiableOn_id.sub (differentiableOn_const _)).div_const _)).div
                ((differentiableOn_const _).sub ((differentiableOn_id.sub (differentiableOn_const _)).div_const _))
                fun z hz h0 => ?_)
            have h1 : (z - D.center) / ((D.rad : ℂ) * Complex.I) = 1 := (sub_eq_zero.1 h0).symm
            have h2 : ‖z - D.center‖ = (D.rad : ℝ) := by
              have := congrArg norm h1
              rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDv.1.le, Complex.norm_I, mul_one, norm_one] at this
              exact (div_eq_one_iff_eq hDv.1.ne').1 this
            have h3 : ‖z - D.center‖ < (D.rad : ℝ) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            linarith [hDv.1]
          exact hm_d.comp hrot_d.differentiableOn fun z hz => by
            simpa [Metric.mem_ball, dist_eq_norm, norm_rotToNorth_sub D hu] using hz
        exact hgK.1.1.comp (hmob_d.comp (hf₀_diff.mono inter_subset_right) fun z hz => hmaps_D z ⟨hz.1, H_subset_Hbar hz.2⟩) hmaps_dom
      have hΦ_inj : InjOn Φ (Metric.ball (x₀ : ℂ) δ_b ∩ H) := fun z₁ hz₁ z₂ hz₂ heq => by
        have h1 := hgK.1.2.injOn (hmaps_dom z₁ hz₁) (hmaps_dom z₂ hz₂) heq
        have hne1 : f₀ z₁ ≠ rotPole D u := fun h => hnotP_cb (h ▸ Metric.ball_subset_closedBall (hmaps_D z₁ ⟨hz₁.1, H_subset_Hbar hz₁.2⟩))
        have hne2 : f₀ z₂ ≠ rotPole D u := fun h => hnotP_cb (h ▸ Metric.ball_subset_closedBall (hmaps_D z₂ ⟨hz₂.1, H_subset_Hbar hz₂.2⟩))
        have h2 : f₀ z₁ = f₀ z₂ := by
          rw [← rotMobiusHToDisk_rotMobiusDiskToH hDv hu hne1, ← rotMobiusHToDisk_rotMobiusDiskToH hDv hu hne2, h1]
        exact hf₀_inj hz₁.2 hz₂.2 h2
      obtain ⟨Φ_ext, hΦe_diff, hΦe_eq, hΦe_real, hΦe_neg, hΦe_inj⟩ :=
        exists_schwarz_inj_extension_of_im_zero hδb hΦ_diff (fun z hz => hgK.1.2.mapsTo (hmaps_dom z hz)) hΦ_inj hΦ_im0
      have hopen_img : IsOpen (Φ_ext '' Metric.ball (x₀ : ℂ) (δ_b / 2)) :=
        QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball (hΦe_diff.mono (Metric.ball_subset_ball (by linarith)))
          (hΦe_inj.mono (Metric.ball_subset_ball (by linarith))) isOpen_ball subset_rfl
      have hΦ0_real : (Φ_ext (x₀ : ℂ)).im = 0 := hΦe_real (x₀ : ℂ) (Metric.mem_ball_self hδb) (by simp)
      obtain ⟨ρ₀, hρ₀, hρ₀_ball⟩ := Metric.isOpen_iff.1 hopen_img (Φ_ext (x₀ : ℂ))
        ⟨(x₀ : ℂ), Metric.mem_ball_self (half_pos hδb), rfl⟩
      obtain ⟨qρ, hqρ_pos, hqρ_lt⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (ρ₀ / 2) by positivity)
      obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn
        (show (Φ_ext (x₀ : ℂ)).re - (qρ : ℝ) / 8 < (Φ_ext (x₀ : ℂ)).re + (qρ : ℝ) / 8 by linarith)
      have hdist_qx : dist (Φ_ext (x₀ : ℂ)) (qx : ℂ) < (qρ : ℝ) / 8 := by
        rw [dist_eq_norm, show Φ_ext (x₀ : ℂ) - (qx : ℂ) = (((Φ_ext (x₀ : ℂ)).re - (qx : ℝ) : ℝ) : ℂ) from
          Complex.ext rfl (by simp [hΦ0_real]), Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.continuousAt_iff.1
        (hΦe_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδb)))
        ((qρ : ℝ) / 8) (by positivity)
      let δ' := min (δ_b / 2) δ₁
      refine ⟨qx, qρ, δ', hqρ_pos, hqρ_lt.le.trans (min_le_left _ _), lt_min (half_pos hδb) hδ₁,
        (min_le_left _ _).trans (by linarith), fun w hw => ?_, fun t ht => ?_⟩
      · have hw_img : w + (qx : ℂ) ∈ Φ_ext '' Metric.ball (x₀ : ℂ) (δ_b / 2) := hρ₀_ball (Metric.mem_ball.2 (by
          calc dist (w + (qx : ℂ)) (Φ_ext (x₀ : ℂ))
              ≤ dist (w + (qx : ℂ)) (qx : ℂ) + dist (qx : ℂ) (Φ_ext (x₀ : ℂ)) := dist_triangle _ _ _
            _ = ‖w‖ + dist (Φ_ext (x₀ : ℂ)) (qx : ℂ) := by rw [dist_eq_norm, add_sub_cancel_right, dist_comm]
            _ < (qρ : ℝ) + (qρ : ℝ) / 8 := add_lt_add (by simpa [Metric.mem_ball, dist_zero_right] using hw.2) hdist_qx
            _ < ρ₀ := by linarith [hqρ_lt.trans_le (min_le_right 1 (ρ₀ / 2))]))
        obtain ⟨z, hzb, hΦz⟩ := hw_img
        have hz_big : z ∈ Metric.ball (x₀ : ℂ) δ_b := Metric.ball_subset_ball (by linarith) hzb
        have hz_im : 0 < z.im := by
          have hwH : 0 < (w + (qx : ℂ)).im := by simpa using hw.1
          rcases lt_trichotomy z.im 0 with hlt | h0 | hgt
          · exfalso; have := hΦe_neg z hz_big hlt; rw [hΦz] at this; linarith
          · exfalso; have := hΦe_real z hz_big h0; rw [hΦz] at this; linarith
          · exact hgt
        have hΦz_eq : Φ z = w + (qx : ℂ) := (hΦe_eq ⟨hz_big, hz_im⟩).symm.trans hΦz
        have hinv_eq : Function.invFunOn (ConformalImage.mapOut (Restart.fillH K)) (QuantumZipper.H \ Restart.fillH K)
            (w + (qx : ℂ)) = rotMobiusDiskToH D u (f₀ z) := by
          rw [← hΦz_eq]; exact hgK.1.2.leftInvOn_invFunOn (hmaps_dom z ⟨hz_big, hz_im⟩)
        rw [hinv_eq, rotMobiusHToDisk_rotMobiusDiskToH hDv hu (fun h => hnotP_cb (h ▸ Metric.ball_subset_closedBall (hmaps_D z ⟨hz_big, H_subset_Hbar hz_im⟩)))]
        exact Metric.ball_subset_closedBall (hmaps_D z ⟨hz_big, H_subset_Hbar hz_im⟩)
      · have ht_ball : (t : ℂ) ∈ Metric.ball (x₀ : ℂ) δ' := by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        refine ⟨?_, ?_⟩
        · filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin]
            with z hzb hzH
          have hz_big : z ∈ Metric.ball (x₀ : ℂ) δ_b := Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hzb
          have hz_d1 : dist z (x₀ : ℂ) < δ₁ := (Metric.mem_ball.1 hzb).trans_le (min_le_right _ _)
          refine ⟨by change 0 < (Φ z - (qx : ℂ)).im; simp; exact hgK.1.2.mapsTo (hmaps_dom z ⟨hz_big, hzH⟩), ?_⟩
          rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, ← hΦe_eq ⟨hz_big, hzH⟩]
          calc dist (Φ_ext z) (qx : ℂ) ≤ dist (Φ_ext z) (Φ_ext (x₀ : ℂ)) + dist (Φ_ext (x₀ : ℂ)) (qx : ℂ) := dist_triangle _ _ _
            _ < (qρ : ℝ) / 8 + (qρ : ℝ) / 8 := add_lt_add (hδ₁_sub hz_d1) hdist_qx
            _ = (qρ : ℝ) / 4 := by ring
        · simpa using hΦ_im0 t ⟨by linarith [ht.1, min_le_left (δ_b / 2) δ₁], by linarith [ht.2, min_le_left (δ_b / 2) δ₁]⟩
    -- Helper: `f₀ t ∉ H \ B` for ALL `t : ℝ`.
    have hf₀_real_notD : ∀ t : ℝ, f₀ (t : ℂ) ∉ H \ B := fun t hD => by
      have hc := (ConformalImage.isMapOut_mapOut hB_hull).1.1.continuousOn.continuousAt (hB_hull.isOpen.mem_nhds hD)
      have hlim1 : Tendsto (fun z => ConformalImage.mapOut B (f₀ z)) (𝓝[H] (t : ℂ)) (𝓝 (ConformalImage.mapOut B (f₀ (t : ℂ)))) :=
        hc.tendsto.comp ((hf₀_cont (t : ℂ) (by change 0 ≤ ((t : ℂ)).im; simp)).mono H_subset_Hbar)
      have hlim2 : Tendsto (fun z => ConformalImage.mapOut B (f₀ z)) (𝓝[H] (t : ℂ)) (𝓝 ((a_aff : ℂ) * (t : ℂ) + (b_aff : ℂ))) := by
        refine (((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (hgB_ψ _ (by change 0 < ((a_aff : ℂ) * z + (b_aff : ℂ)).im; simp [Complex.mul_im]; exact mul_pos ha_aff_pos hz)).symm
      haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
      have heq := tendsto_nhds_unique hlim1 hlim2
      have hpos : 0 < (ConformalImage.mapOut B (f₀ (t : ℂ))).im := (ConformalImage.isMapOut_mapOut hB_hull).1.2.mapsTo hD
      rw [heq] at hpos; simp [Complex.mul_im] at hpos
    have hnot_dom_of : ∀ (D : SepDisk) (hDv : D.valid) (u : ℂ) (hu : ‖u‖ = 1) (W : Window)
        (hW_eq : points W ∩ D.cball = points (A_u h) ∩ D.cball) (x₀ δ_b : ℝ)
        (hmaps_D : ∀ z ∈ Metric.ball (x₀ : ℂ) δ_b ∩ Hbar, f₀ z ∈ Metric.ball D.center ((D.rad : ℝ) / 2)),
        ∀ t ∈ Ioo (x₀ - δ_b) (x₀ + δ_b),
          rotMobiusDiskToH D u (f₀ (t : ℂ)) ∉
            QuantumZipper.H \ Restart.fillH (rotMobiusDiskToH D u '' (rotCompactBase D u \ points W)) := by
      intro D hDv u hu W hW_eq x₀ δ_b hmaps_D t ht hmem
      have ht_b : (t : ℂ) ∈ Metric.ball (x₀ : ℂ) δ_b := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hf_in := hmaps_D (t : ℂ) ⟨ht_b, by change 0 ≤ ((t : ℂ)).im; simp⟩
      have hf_base : f₀ (t : ℂ) ∈ rotCompactBase D u :=
        ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hDv.1]) hf_in), fun hnp => by
          have h1 : dist (f₀ (t : ℂ)) (rotPole D u) < (D.δ : ℝ) := Metric.mem_ball.1 hnp
          have h2 : dist (f₀ (t : ℂ)) D.center < (D.rad : ℝ) / 2 := Metric.mem_ball.1 hf_in
          have h3 : dist (rotPole D u) D.center = (D.rad : ℝ) := by
            rw [dist_eq_norm]; simp [rotPole, norm_mul, Real.norm_of_nonneg hDv.1.le, hu]
          linarith [dist_triangle (rotPole D u) (f₀ (t : ℂ)) D.center, dist_comm (rotPole D u) (f₀ (t : ℂ)), hDv.2.2.2]⟩
      have hf_not_W : f₀ (t : ℂ) ∉ points W := fun hW_in => by
        apply hf₀_real_notD t
        have hAu_in : f₀ (t : ℂ) ∈ points (A_u h) := (hW_eq ▸ ⟨hW_in, hf_base.1⟩).1
        have hzH : f₀ (t : ℂ) ∈ H := D.cball_subset_H hDv hf_base.1
        refine ⟨hzH, fun hB_in => ?_⟩
        have hcl_D : f₀ (t : ℂ) ∈ closure (H \ B) :=
          mem_closure_of_tendsto ((hf₀_cont (t : ℂ) (by change 0 ≤ ((t : ℂ)).im; simp)).mono H_subset_Hbar)
            (eventually_mem_nhdsWithin.mono fun z hz => hf₀_maps_B hz)
        obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 (A_u h).isOpen (f₀ (t : ℂ)) hAu_in
        obtain ⟨w, hwb, hwD⟩ := mem_closure_iff.1 hcl_D (Metric.ball (f₀ (t : ℂ)) ρ) Metric.isOpen_ball (Metric.mem_ball_self hρ)
        have hsub_c : Metric.ball (f₀ (t : ℂ)) ρ ⊆ (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R ∪ Restart.lowerHalf)ᶜ :=
          fun v hv hvK => by
            have hvU := hρ_sub hv; rw [hAue] at hvU
            rcases hvK with h1 | h2
            · exact hvU.2 ⟨hvU.1, h1⟩
            · change 0 < v.im at hvU; change v.im ≤ 0 at h2; linarith [hvU.1]
        have hce := connectedComponentIn_eq ((convex_ball (f₀ (t : ℂ)) ρ).isPreconnected.subset_connectedComponentIn
          (Metric.mem_ball_self hρ) hsub_c hwb)
        exact hwD.2 ⟨hzH, hce ▸ hB_in.2⟩
      exact hmem.2 (Restart.subset_fillH ⟨hmem.1, ⟨f₀ (t : ℂ), ⟨hf_base, hf_not_W⟩, rfl⟩⟩)
    -- Verify `hmaps_dom` for BOTH `(D_L, uL_dir)` and `(D_R, uR_dir)` via `mem_compl_fillH_rotMobius_of_pole_connected`!
    have hAL_eq_u : points (A_L h) ∩ D_L.cball = points (A_u h) ∩ D_L.cball := by
      rw [hALe, hAue]; ext z; simp only [mem_inter_iff, mem_diff, mem_union]
      exact ⟨fun ⟨⟨hzH, hnL⟩, hzC⟩ => ⟨⟨hzH, fun h1 => h1.2.elim (fun hL => hnL ⟨hzH, hL⟩)
        (fun hR => Set.disjoint_left.1 hDL_opp hR hzC)⟩, hzC⟩,
        fun ⟨⟨hzH, hnU⟩, hzC⟩ => ⟨⟨hzH, fun hL => hnU ⟨hzH, Or.inl hL.2⟩⟩, hzC⟩⟩
    have hAR_eq_u : points (A_R h) ∩ D_R.cball = points (A_u h) ∩ D_R.cball := by
      rw [hARe, hAue]; ext z; simp only [mem_inter_iff, mem_diff, mem_union]
      exact ⟨fun ⟨⟨hzH, hnR⟩, hzC⟩ => ⟨⟨hzH, fun h1 => h1.2.elim
        (fun hL => Set.disjoint_left.1 hDR_opp hL hzC) (fun hR => hnR ⟨hzH, hR⟩)⟩, hzC⟩,
        fun ⟨⟨hzH, hnU⟩, hzC⟩ => ⟨⟨hzH, fun hR => hnU ⟨hzH, Or.inr hR.2⟩⟩, hzC⟩⟩
    have hmaps_DL_half : ∀ z ∈ Metric.ball (x_min : ℂ) δ_bL ∩ Hbar, f₀ z ∈ Metric.ball D_L.center ((D_L.rad : ℝ) / 2) := fun z hz => by
      have h1 := hδ_bL_sub hz.2 hz.1
      rw [hf₀_xmin] at h1
      exact Metric.mem_ball.2 ((dist_triangle _ _ _).trans_lt (by linarith [Metric.mem_ball.1 hDL_tip]))
    have hmaps_DR_half : ∀ z ∈ Metric.ball (x_max : ℂ) δ_bR ∩ Hbar, f₀ z ∈ Metric.ball D_R.center ((D_R.rad : ℝ) / 2) := fun z hz => by
      have h1 := hδ_bR_sub hz.2 hz.1
      rw [hf₀_xmax] at h1
      exact Metric.mem_ball.2 ((dist_triangle _ _ _).trans_lt (by linarith [Metric.mem_ball.1 hDR_tip]))
    have hDL_maps : ∀ z ∈ Metric.ball (x_min : ℂ) δ_bL ∩ H,
        rotMobiusDiskToH D_L uL_dir (f₀ z) ∈ QuantumZipper.H \ Restart.fillH K_Lh := by
      let S_conn : Set ℂ := f₀ '' ((Metric.ball (x_min : ℂ) δ_bL ∩ H) ∪
        ((fun t : ℝ => (x_min : ℂ) + (t : ℂ) * Complex.I) '' Ioc 0 t_hitL))
      have hray_meet : ((Metric.ball (x_min : ℂ) δ_bL ∩ H) ∩
          ((fun t : ℝ => (x_min : ℂ) + (t : ℂ) * Complex.I) '' Ioc 0 t_hitL)).Nonempty := by
        let t0 := min (δ_bL / 2) t_hitL
        have ht0 : 0 < t0 := lt_min (half_pos hδ_bL) ht_hitL_pos
        refine ⟨(x_min : ℂ) + (t0 : ℂ) * Complex.I, ⟨⟨?_, by change 0 < _; simp [ht0]⟩, ⟨t0, ⟨ht0, min_le_right _ _⟩, rfl⟩⟩⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_bL)
      have hU_pre : IsPreconnected ((Metric.ball (x_min : ℂ) δ_bL ∩ H) ∪
          ((fun t : ℝ => (x_min : ℂ) + (t : ℂ) * Complex.I) '' Ioc 0 t_hitL)) :=
        ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.union' hray_meet
          (isPreconnected_Ioc.image _ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
      have hU_H : (Metric.ball (x_min : ℂ) δ_bL ∩ H) ∪
          ((fun t : ℝ => (x_min : ℂ) + (t : ℂ) * Complex.I) '' Ioc 0 t_hitL) ⊆ H := by
        rintro z (hz | ⟨t, ht, rfl⟩); exact hz.2; change 0 < _; simp [ht.1]
      have hS_pre : IsPreconnected S_conn := hU_pre.image f₀ (hf₀_diff.continuousOn.mono hU_H)
      have hS_sub : S_conn ⊆ D_L.ball ∩ points (A_L h) := by
        rintro _ ⟨z, hz, rfl⟩
        have hzD : f₀ z ∈ H \ B := hf₀_maps_B (hU_H hz)
        refine ⟨?_, by rw [hALe]; exact ⟨hzD.1, fun hm => hzD.2 (Restart.subset_fillH ⟨hm.1, Or.inl hm.2⟩)⟩⟩
        rcases hz with hz1 | ⟨t, ht, rfl⟩
        · exact Metric.ball_subset_ball (by linarith [hDL_v.1]) (hmaps_DL_half z ⟨hz1.1, H_subset_Hbar hz1.2⟩)
        · exact hrayL_in t ht
      have hS_hit : (S_conn ∩ (D_L.ball ∩ Metric.ball (rotPole D_L uL_dir) (D_L.δ : ℝ))).Nonempty :=
        ⟨f₀ ((x_min : ℂ) + (t_hitL : ℂ) * Complex.I),
          ⟨(x_min : ℂ) + (t_hitL : ℂ) * Complex.I, Or.inr ⟨t_hitL, ⟨ht_hitL_pos, le_rfl⟩, rfl⟩, rfl⟩,
          hrayL_in t_hitL ⟨ht_hitL_pos, le_rfl⟩, hrayL_hit⟩
      intro z hz
      exact mem_compl_fillH_rotMobius_of_pole_connected hDL_v huL_norm hS_pre hS_sub hS_hit (f₀ z) ⟨z, Or.inl hz, rfl⟩
    have hDR_maps : ∀ z ∈ Metric.ball (x_max : ℂ) δ_bR ∩ H,
        rotMobiusDiskToH D_R uR_dir (f₀ z) ∈ QuantumZipper.H \ Restart.fillH K_Rh := by
      let S_conn : Set ℂ := f₀ '' ((Metric.ball (x_max : ℂ) δ_bR ∩ H) ∪
        ((fun t : ℝ => (x_max : ℂ) + (t : ℂ) * Complex.I) '' Ioc 0 t_hitR))
      have hray_meet : ((Metric.ball (x_max : ℂ) δ_bR ∩ H) ∩
          ((fun t : ℝ => (x_max : ℂ) + (t : ℂ) * Complex.I) '' Ioc 0 t_hitR)).Nonempty := by
        let t0 := min (δ_bR / 2) t_hitR
        have ht0 : 0 < t0 := lt_min (half_pos hδ_bR) ht_hitR_pos
        refine ⟨(x_max : ℂ) + (t0 : ℂ) * Complex.I, ⟨⟨?_, by change 0 < _; simp [ht0]⟩, ⟨t0, ⟨ht0, min_le_right _ _⟩, rfl⟩⟩⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_bR)
      have hU_pre : IsPreconnected ((Metric.ball (x_max : ℂ) δ_bR ∩ H) ∪
          ((fun t : ℝ => (x_max : ℂ) + (t : ℂ) * Complex.I) '' Ioc 0 t_hitR)) :=
        ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.union' hray_meet
          (isPreconnected_Ioc.image _ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
      have hU_H : (Metric.ball (x_max : ℂ) δ_bR ∩ H) ∪
          ((fun t : ℝ => (x_max : ℂ) + (t : ℂ) * Complex.I) '' Ioc 0 t_hitR) ⊆ H := by
        rintro z (hz | ⟨t, ht, rfl⟩); exact hz.2; change 0 < _; simp [ht.1]
      have hS_pre : IsPreconnected S_conn := hU_pre.image f₀ (hf₀_diff.continuousOn.mono hU_H)
      have hS_sub : S_conn ⊆ D_R.ball ∩ points (A_R h) := by
        rintro _ ⟨z, hz, rfl⟩
        have hzD : f₀ z ∈ H \ B := hf₀_maps_B (hU_H hz)
        refine ⟨?_, by rw [hARe]; exact ⟨hzD.1, fun hm => hzD.2 (Restart.subset_fillH ⟨hm.1, Or.inr hm.2⟩)⟩⟩
        rcases hz with hz1 | ⟨t, ht, rfl⟩
        · exact Metric.ball_subset_ball (by linarith [hDR_v.1]) (hmaps_DR_half z ⟨hz1.1, H_subset_Hbar hz1.2⟩)
        · exact hrayR_in t ht
      have hS_hit : (S_conn ∩ (D_R.ball ∩ Metric.ball (rotPole D_R uR_dir) (D_R.δ : ℝ))).Nonempty :=
        ⟨f₀ ((x_max : ℂ) + (t_hitR : ℂ) * Complex.I),
          ⟨(x_max : ℂ) + (t_hitR : ℂ) * Complex.I, Or.inr ⟨t_hitR, ⟨ht_hitR_pos, le_rfl⟩, rfl⟩, rfl⟩,
          hrayR_in t_hitR ⟨ht_hitR_pos, le_rfl⟩, hrayR_hit⟩
      intro z hz
      exact mem_compl_fillH_rotMobius_of_pole_connected hDR_v huR_norm hS_pre hS_sub hS_hit (f₀ z) ⟨z, Or.inl hz, rfl⟩
    obtain ⟨qxL, qρL, δL', hqρL_pos, hqρL_1, hδL'_pos, hδL'_le, hmapsL, hlimL⟩ :=
      hΦ_ext D_L hDL_v uL_dir huL_norm (A_L h) hKL_cpt hpreL x_min δ_bL hδ_bL hmaps_DL_half
        (hnot_dom_of D_L hDL_v uL_dir huL_norm (A_L h) hAL_eq_u x_min δ_bL hmaps_DL_half) hDL_maps
    obtain ⟨qxR, qρR, δR', hqρR_pos, hqρR_1, hδR'_pos, hδR'_le, hmapsR, hlimR⟩ :=
      hΦ_ext D_R hDR_v uR_dir huR_norm (A_R h) hKR_cpt hpreR x_max δ_bR hδ_bR hmaps_DR_half
        (hnot_dom_of D_R hDR_v uR_dir huR_norm (A_R h) hAR_eq_u x_max δ_bR hmaps_DR_half) hDR_maps
    obtain ⟨rL_f, hrL_f, hfreeL⟩ := hMLf
    obtain ⟨rR_f, hrR_f, hfreeR⟩ := hMRf
    obtain ⟨δ_τL, hδ_τL, hδ_τL_sub⟩ := Metric.continuousAt_iff.1
      (hτL_rbc.differentiableOn_schwarzReflect.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_tw)))
      rL_f hrL_f
    obtain ⟨δ_τR, hδ_τR, hδ_τR_sub⟩ := Metric.continuousAt_iff.1
      (hτR_rbc.differentiableOn_schwarzReflect.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_tw)))
      rR_f hrR_f
    let δ_all := min (min (min δ_tw (min δL' δR')) (min δ_τL δ_τR)) (min (min r_gx r_gy) (|g.x - g.y| / 4))
    have hδ_all_pos : 0 < δ_all := by
      have hxy_pos : 0 < |g.x - g.y| := abs_pos.2 (sub_ne_zero.2 hxy); positivity
    obtain ⟨qδ, hqδ_pos, hqδ_lt⟩ := exists_rat_btwn hδ_all_pos
    let q : QParams := ⟨((D_L, d_L), (D_R, d_R), (qxL, qρL, qxR, qρR, qδ)),
      hDL_v, hDR_v, hqρL_pos, hqρL_1, hqρR_pos, hqρR_1, hqδ_pos, hqδ_lt.trans_le (min_le_right _ _)⟩
    -- Prove `mapOut B` tends to `u_L` at `(S_L h).η s_L` and `u_R` at `(S_R h).η s_R`!
    have hmapB_limL : Tendsto (ConformalImage.mapOut B) (𝓝[H \ B] ((S_L h).η s_L)) (𝓝 (u_L : ℂ)) := by
      -- Since `mapOut B z = g_E (mapOut A_Lh z)` and `mapOut A_Lh z → w_L` (from `exists_singleSlit_retChart`)
      -- while `g_E → u_L` at `w_L` (`N29_3R.tendsto_bv`), composition gives `mapOut B z → u_L`!
      obtain ⟨w_L', ψ_L', hψL'_c, hψL'_b, hgL'_ψ, hψL'_t, hgL'_lim⟩ :=
        exists_singleSlit_retChart hsL_pos hgaL hWL h0L hlL hsaL hhL hintL
      obtain ⟨hcomps_L, ⟨p_L, hpL, hpL_s, hpL_unb, hpL_far⟩, _⟩ :=
        exists_side_pockets_of_simple_interior hsaL hhL hintL
      have hUL_disjR : Disjoint (points p_L.dom) ((S_R h).track s_R) := by
        have hd := N5_3.pasted_avoids_opposite hLR hpL (by rw [hpL_s]; decide)
        refine Set.disjoint_left.2 fun z hzU ⟨t, _, rfl⟩ => Set.disjoint_left.1 hd
          ⟨StrongMarkov.cl (S_R h) t, StrongMarkov.cl_mem (S_R h) t,
            run_cl_eq_pt_eta_alive hgaR hWR h0R (hlR ▸ WithTop.zero_lt_top) (hlR ▸ ENNReal.coe_lt_top)⟩ ⟨z, hzU, rfl⟩
      have htrL := fillH_track_and_tail_iff (s₁ := s_L) hgaL hWL h0L hlL hhL.2.1 hcomps_L
      have htailL_in := tail_subset_compl_fillH (s₁ := s_L) hgaL hWL h0L hlL hsaL hhL hintL
      have hUL_sub_B : points p_L.dom ⊆ H \ B := open_unbounded_side_subset_activeDomain hgaL.1.1 hgaR.1.1
        hpL.2.2.2.1.2.1 hpL_unb (hpL.2.2.2.1.1.1.trans diff_subset)
        (Set.disjoint_left.2 fun z hzU hztr => (hpL.2.2.2.1.1.1 hzU).2 (htrL.1 (Restart.subset_fillH ⟨(hpL.2.2.2.1.1.1 hzU).1, hztr⟩)))
        hUL_disjR
      have hUL_far : ∀ R : ℝ, ∃ x_far r_far : ℝ, (1 : ℝ) * x_far < -R ∧ 0 < r_far ∧
          Metric.ball (x_far : ℂ) r_far ∩ H ⊆ points p_L.dom := fun R => by
        let x := -(max R 0 + 1); obtain ⟨r, hr, hsub⟩ := hpL_far x (by linarith [le_max_right R 0])
        exact ⟨x, r, by dsimp [x]; linarith [le_max_left R 0], hr, hsub⟩
      have hALB : A_Lh ⊆ B := Restart.fillH_mono (fun z hz => Or.inl hz)
      obtain ⟨δL0, _, U_sideL0, hδL0, _, _, _, hUsL0_o, hUsL0_sub, hUsL0_coll⟩ :=
        exists_side_collar_union_tip (σ := (1 : ℝ)) (Or.inl rfl) hgaL.1.1 hgaR.1.1 hAL_hull hB_hull hALB
          hψL'_c hψL'_b hgL'_ψ hψL'_t hsep.2.2.2.2.1 p_L.dom.isOpen hpL.2.2.2.1.2.1 hpL_unb hUL_sub_B
          (pocket_ray_halfDisk_collar (σ := (1 : ℝ)) (Or.inl rfl) hAL_hull hpL.2.2.2.1 htrL
            (fun y hy => notMem_closure_mapped_tail hgaL hWL h0L hlL hsaL hhL hAL_hull hgL'_lim htailL_in (by linarith))
            (exists_far_point_in_pocket_image (σ := (1 : ℝ)) (Or.inl rfl) hAL_hull hUL_far))
      have hfree_E := free_ray_of_open_unbounded_side hAL_hull hB_hull hALB hUsL0_o hUsL0_sub (half_pos hδL0) (Or.inl rfl) hUsL0_coll
      obtain ⟨ρ, hρ, hdisj⟩ := hfree_E w_L' (by linarith)
      have hbv := bv_eq_tip_of_free_and_lim hAL_hull hB_hull hALB hψ_bij.mapsTo hgB_ψ
        (hψ_uL ▸ (hψ_cont (u_L : ℂ) (by change 0 ≤ ((u_L : ℂ)).im; simp)).mono H_subset_Hbar) hgL'_lim ⟨ρ, hρ, hdisj⟩
      have hE : ConformalImage.IsHPHull (ConformalImage.mapOut A_Lh '' (B \ A_Lh)) :=
        ConformalImage.isHPHull_image_diff hAL_hull hB_hull hALB
      have hgE_bv := hbv ▸ N29_3R.tendsto_bv hE (ConformalImage.isMapOut_mapOut hE) hρ hdisj
      have hsub_dom : H \ B ⊆ H \ A_Lh := fun z hz => ⟨hz.1, fun hm => hz.2 (hALB hm)⟩
      have hcomp_lim : Tendsto (fun z => ConformalImage.mapOut A_Lh z) (𝓝[H \ B] ((S_L h).η s_L)) (𝓝[H] (w_L' : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hgL'_lim.mono_left (nhdsWithin_mono _ hsub_dom),
          eventually_mem_nhdsWithin.mono fun z hz => (ConformalImage.isMapOut_mapOut hAL_hull).1.2.mapsTo (hsub_dom hz)⟩
      exact (hgE_bv.comp hcomp_lim).congr' (eventually_mem_nhdsWithin.mono fun z hz =>
        (ConformalImage.mapOut_comp_eq hAL_hull hB_hull hALB hz).symm)
    have hmapB_limR : Tendsto (ConformalImage.mapOut B) (𝓝[H \ B] ((S_R h).η s_R)) (𝓝 (u_R : ℂ)) := by
      obtain ⟨w_R', ψ_R', hψR'_c, hψR'_b, hgR'_ψ, hψR'_t, hgR'_lim⟩ :=
        exists_singleSlit_retChart hsR_pos hgaR hWR h0R hlR hsaR hhR hintR
      obtain ⟨hcomps_R, _, ⟨p_R, hpR, hpR_s, hpR_unb, hpR_far⟩⟩ :=
        exists_side_pockets_of_simple_interior hsaR hhR hintR
      have hUR_disjL : Disjoint (points p_R.dom) ((S_L h).track s_L) := by
        have hd := N5_3.pasted_avoids_opposite hRL hpR (by rw [hpR_s]; decide)
        refine Set.disjoint_left.2 fun z hzU ⟨t, _, rfl⟩ => Set.disjoint_left.1 hd
          ⟨StrongMarkov.cl (S_L h) t, StrongMarkov.cl_mem (S_L h) t,
            run_cl_eq_pt_eta_alive hgaL hWL h0L (hlL ▸ WithTop.zero_lt_top) (hlL ▸ ENNReal.coe_lt_top)⟩ ⟨z, hzU, rfl⟩
      have htrR := fillH_track_and_tail_iff (s₁ := s_R) hgaR hWR h0R hlR hhR.2.1 hcomps_R
      have htailR_in := tail_subset_compl_fillH (s₁ := s_R) hgaR hWR h0R hlR hsaR hhR hintR
      have hcomm_B : B = Restart.fillH (Restart.prefixSet (S_R h).η s_R (S_L h).η s_L) :=
        fillH_prefixSet_comm (S_L h).η (S_R h).η s_L s_R
      have hUR_sub_B : points p_R.dom ⊆ H \ B := by
        rw [hcomm_B]
        exact open_unbounded_side_subset_activeDomain hgaR.1.1 hgaL.1.1 hpR.2.2.2.1.2.1 hpR_unb
          (hpR.2.2.2.1.1.1.trans diff_subset)
          (Set.disjoint_left.2 fun z hzU hztr => (hpR.2.2.2.1.1.1 hzU).2 (htrR.1 (Restart.subset_fillH ⟨(hpR.2.2.2.1.1.1 hzU).1, hztr⟩)))
          hUR_disjL
      have hUR_far : ∀ R : ℝ, ∃ x_far r_far : ℝ, (-1 : ℝ) * x_far < -R ∧ 0 < r_far ∧
          Metric.ball (x_far : ℂ) r_far ∩ H ⊆ points p_R.dom := fun R => by
        let x := max R 0 + 1; obtain ⟨r, hr, hsub⟩ := hpR_far x (by linarith [le_max_right R 0])
        exact ⟨x, r, by dsimp [x]; linarith [le_max_left R 0], hr, hsub⟩
      have hARB : A_Rh ⊆ B := Restart.fillH_mono (fun z hz => Or.inr hz)
      obtain ⟨δR0, _, U_sideR0, hδR0, _, _, _, hUsR0_o, hUsR0_sub', hUsR0_coll⟩ :=
        exists_side_collar_union_tip (σ := (-1 : ℝ)) (Or.inr rfl) hgaR.1.1 hgaL.1.1 hAR_hull
          (hcomm_B ▸ hB_hull) (hcomm_B ▸ hARB)
          hψR'_c hψR'_b hgR'_ψ hψR'_t hsep.2.2.2.2.2.1 p_R.dom.isOpen hpR.2.2.2.1.2.1 hpR_unb
          (hcomm_B ▸ hUR_sub_B)
          (pocket_ray_halfDisk_collar (σ := (-1 : ℝ)) (Or.inr rfl) hAR_hull hpR.2.2.2.1 htrR
            (fun y hy => notMem_closure_mapped_tail hgaR hWR h0R hlR hsaR hhR hAR_hull hgR'_lim htailR_in (by linarith))
            (exists_far_point_in_pocket_image (σ := (-1 : ℝ)) (Or.inr rfl) hAR_hull hUR_far))
      have hfree_E := free_ray_of_open_unbounded_side hAR_hull hB_hull hARB hUsR0_o (hcomm_B.symm ▸ hUsR0_sub')
        (half_pos hδR0) (Or.inr rfl) hUsR0_coll
      obtain ⟨ρ, hρ, hdisj⟩ := hfree_E w_R' (by linarith)
      have hbv := bv_eq_tip_of_free_and_lim hAR_hull hB_hull hARB hψ_bij.mapsTo hgB_ψ
        (hψ_uR ▸ (hψ_cont (u_R : ℂ) (by change 0 ≤ ((u_R : ℂ)).im; simp)).mono H_subset_Hbar) hgR'_lim ⟨ρ, hρ, hdisj⟩
      have hE : ConformalImage.IsHPHull (ConformalImage.mapOut A_Rh '' (B \ A_Rh)) :=
        ConformalImage.isHPHull_image_diff hAR_hull hB_hull hARB
      have hgE_bv := hbv ▸ N29_3R.tendsto_bv hE (ConformalImage.isMapOut_mapOut hE) hρ hdisj
      have hsub_dom : H \ B ⊆ H \ A_Rh := fun z hz => ⟨hz.1, fun hm => hz.2 (hARB hm)⟩
      have hcomp_lim : Tendsto (fun z => ConformalImage.mapOut A_Rh z) (𝓝[H \ B] ((S_R h).η s_R)) (𝓝[H] (w_R' : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hgR'_lim.mono_left (nhdsWithin_mono _ hsub_dom),
          eventually_mem_nhdsWithin.mono fun z hz => (ConformalImage.isMapOut_mapOut hAR_hull).1.2.mapsTo (hsub_dom hz)⟩
      exact (hgE_bv.comp hcomp_lim).congr' (eventually_mem_nhdsWithin.mono fun z hz =>
        (ConformalImage.mapOut_comp_eq hAR_hull hB_hull hARB hz).symm)
    refine ⟨q, hsep, hzR_off, hDL_tip, hDL_opp, hDR_tip, hDR_opp, hAue, hMuharm.harmonic,
      ⟨hgaL, hWL, h0L, hlL, hsaL, hhL, hintL⟩, ⟨hgaR, hWR, h0R, hlR, hsaR, hhR, hintR⟩,
      hLR, hRL, u_L, u_R, ψ, hu_lt, hψ_cont, hψ_bij, hgB_ψ, hψ_uL, hψ_uR, hmapB_limL, hmapB_limR, fun p => ?_⟩
    -- Prove `A_L h ∈ E_gL q` and `A_R h ∈ E_gR q` cleanly using `hEL_ball` / `hER_ball`!
    have hAL_in_Eg : A_L h ∈ E_gL q := hEL_in q (A_L h) hpreL (fun w hw => by
      have h1 := hEL_mo q (A_L h) hpreL w hw
      have hball : f_locL q (A_L h) w ∈ D_L.ball := hEL_ball q (A_L h) w hw
      have hne : f_locL q (A_L h) w ≠ rotPole D_L uL_dir := fun heq => by
        rw [heq, SepDisk.ball, Metric.mem_ball, dist_eq_norm, rotPole, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hDL_v.1.le, huL_norm, mul_one] at hball
        exact lt_irrefl _ hball
      have hinv := (ConformalImage.isMapOut_mapOut hBL_hull).1.2.leftInvOn_invFunOn h1.1
      rw [h1.2] at hinv
      have h2 := hmapsL hw
      rw [hinv, rotMobiusHToDisk_rotMobiusDiskToH hDL_v huL_norm hne] at h2
      exact h2)
    have hAR_in_Eg : A_R h ∈ E_gR q := hER_in q (A_R h) hpreR (fun w hw => by
      have h1 := hER_mo q (A_R h) hpreR w hw
      have hball : f_locR q (A_R h) w ∈ D_R.ball := hER_ball q (A_R h) w hw
      have hne : f_locR q (A_R h) w ≠ rotPole D_R uR_dir := fun heq => by
        rw [heq, SepDisk.ball, Metric.mem_ball, dist_eq_norm, rotPole, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hDR_v.1.le, huR_norm, mul_one] at hball
        exact lt_irrefl _ hball
      have hinv := (ConformalImage.isMapOut_mapOut hBR_hull).1.2.leftInvOn_invFunOn h1.1
      rw [h1.2] at hinv
      have h2 := hmapsR hw
      rw [hinv, rotMobiusHToDisk_rotMobiusDiskToH hDR_v huR_norm hne] at h2
      exact h2)
    have hAu_leL_h : points (A_u h) ⊆ points (A_L h) := fun z hz =>
      (points_leaveOpen_two hWin (A_L h) (A_R h) (hAL_sub h) (hAR_sub h) ▸ hz).1
    have hAu_leR_h : points (A_u h) ⊆ points (A_R h) := fun z hz =>
      (points_leaveOpen_two hWin (A_L h) (A_R h) (hAL_sub h) (hAR_sub h) ▸ hz).2
    have hdiff_min : ∀ t ∈ Ioo (x_min - qδ) (x_min + qδ),
        Tendsto (fun z => hvalue (M_u h) (f₀ z) - hvalue (M_L h) (f₀ z)) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
      have ht_L : t ∈ Ioo (x_min - δL') (x_min + δL') :=
        ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))],
         by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))]⟩
      have hodd_L := (hodd q).1 hAL_eq_u hAL_in_Eg ((qρL : ℝ) / 2) ⟨by positivity, half_lt_self hqρL_pos⟩
      have hlim_0 := tendsto_zero_of_oddAcross_and_im_zero (by positivity) hodd_L (hlimL t ht_L).1 (hlimL t ht_L).2
      refine hlim_0.congr' ?_
      filter_upwards [(hlimL t ht_L).1, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (show (t : ℂ) ∈ Metric.ball (x_min : ℂ) δ_bL by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht_L.1, hδL'_le], by linarith [ht_L.2, hδL'_le]⟩))] with z hzw hzH hzb
      have hdom_z := hDL_maps z ⟨hzb, hzH⟩
      have hhd_z : ConformalImage.mapOut (Restart.fillH K_Lh) (rotMobiusDiskToH D_L uL_dir (f₀ z)) - (qxL : ℂ) ∈ halfDisk qρL :=
        ⟨hzw.1, Metric.ball_subset_ball (by linarith) hzw.2⟩
      have hKeq : rotMobiusDiskToH D_L uL_dir '' (rotCompactBase D_L uL_dir \ points (A_u h)) = K_Lh := by
        congr 1; ext w; simp only [mem_diff]
        exact ⟨fun ⟨hw, hn⟩ => ⟨hw, fun h1 => hn (hAL_eq_u ▸ ⟨h1, hw.1⟩).1⟩,
          fun ⟨hw, hn⟩ => ⟨hw, fun h1 => hn (hAL_eq_u.symm ▸ ⟨h1, hw.1⟩).1⟩⟩
      have hmo := hEL_mo q (A_u h) (hKeq.symm ▸ hpreL) _ hhd_z
      rw [hKeq, sub_add_cancel] at hmo
      have hmob_eq : rotMobiusDiskToH D_L uL_dir (f_locL q (A_u h)
          (ConformalImage.mapOut (Restart.fillH K_Lh) (rotMobiusDiskToH D_L uL_dir (f₀ z)) - (qxL : ℂ))) =
          rotMobiusDiskToH D_L uL_dir (f₀ z) :=
        (ConformalImage.isMapOut_mapOut hBL_hull).1.2.injOn hmo.1 hdom_z hmo.2
      have hne1 : f_locL q (A_u h) _ ≠ rotPole D_L uL_dir := fun heq => by
        have hball := hEL_ball q (A_u h) _ hhd_z
        rw [heq, SepDisk.ball, Metric.mem_ball, dist_eq_norm, rotPole, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hDL_v.1.le, huL_norm, mul_one] at hball
        exact lt_irrefl _ hball
      have hne2 : f₀ z ≠ rotPole D_L uL_dir := fun heq => by
        have h2 := hmaps_DL_half z ⟨hzb, H_subset_Hbar hzH⟩
        rw [heq, Metric.mem_ball, dist_eq_norm, rotPole, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hDL_v.1.le, huL_norm, mul_one] at h2
        linarith [hDL_v.1]
      have hf_eq : f_locL q (A_u h)
          (ConformalImage.mapOut (Restart.fillH K_Lh) (rotMobiusDiskToH D_L uL_dir (f₀ z)) - (qxL : ℂ)) = f₀ z := by
        rw [← rotMobiusHToDisk_rotMobiusDiskToH hDL_v huL_norm hne1,
          ← rotMobiusHToDisk_rotMobiusDiskToH hDL_v huL_norm hne2, hmob_eq]
      simp only [Function.comp_apply, hf_eq]
      have hfz_Au : f₀ z ∈ points (A_u h) := by
        have hfD := hf₀_maps_B hzH; rw [hAue]; exact ⟨hfD.1, fun hm => hfD.2 (Restart.subset_fillH hm)⟩
      exact hvalue_sub (A_u h).isOpen (hAu_sub h) hMuharm (hMLharm.mono hAu_leL_h) hfz_Au
    have hdiff_max : ∀ t ∈ Ioo (x_max - qδ) (x_max + qδ),
        Tendsto (fun z => hvalue (M_u h) (f₀ z) - hvalue (M_R h) (f₀ z)) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
      have ht_R : t ∈ Ioo (x_max - δR') (x_max + δR') :=
        ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))],
         by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))]⟩
      have hodd_R := (hodd q).2 hAR_eq_u hAR_in_Eg ((qρR : ℝ) / 2) ⟨by positivity, half_lt_self hqρR_pos⟩
      have hlim_0 := tendsto_zero_of_oddAcross_and_im_zero (by positivity) hodd_R (hlimR t ht_R).1 (hlimR t ht_R).2
      refine hlim_0.congr' ?_
      filter_upwards [(hlimR t ht_R).1, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (show (t : ℂ) ∈ Metric.ball (x_max : ℂ) δ_bR by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht_R.1, hδR'_le], by linarith [ht_R.2, hδR'_le]⟩))] with z hzw hzH hzb
      have hdom_z := hDR_maps z ⟨hzb, hzH⟩
      have hhd_z : ConformalImage.mapOut (Restart.fillH K_Rh) (rotMobiusDiskToH D_R uR_dir (f₀ z)) - (qxR : ℂ) ∈ halfDisk qρR :=
        ⟨hzw.1, Metric.ball_subset_ball (by linarith) hzw.2⟩
      have hKeq : rotMobiusDiskToH D_R uR_dir '' (rotCompactBase D_R uR_dir \ points (A_u h)) = K_Rh := by
        congr 1; ext w; simp only [mem_diff]
        exact ⟨fun ⟨hw, hn⟩ => ⟨hw, fun h1 => hn (hAR_eq_u ▸ ⟨h1, hw.1⟩).1⟩,
          fun ⟨hw, hn⟩ => ⟨hw, fun h1 => hn (hAR_eq_u.symm ▸ ⟨h1, hw.1⟩).1⟩⟩
      have hmo := hER_mo q (A_u h) (hKeq.symm ▸ hpreR) _ hhd_z
      rw [hKeq, sub_add_cancel] at hmo
      have hmob_eq : rotMobiusDiskToH D_R uR_dir (f_locR q (A_u h)
          (ConformalImage.mapOut (Restart.fillH K_Rh) (rotMobiusDiskToH D_R uR_dir (f₀ z)) - (qxR : ℂ))) =
          rotMobiusDiskToH D_R uR_dir (f₀ z) :=
        (ConformalImage.isMapOut_mapOut hBR_hull).1.2.injOn hmo.1 hdom_z hmo.2
      have hne1 : f_locR q (A_u h) _ ≠ rotPole D_R uR_dir := fun heq => by
        have hball := hER_ball q (A_u h) _ hhd_z
        rw [heq, SepDisk.ball, Metric.mem_ball, dist_eq_norm, rotPole, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hDR_v.1.le, huR_norm, mul_one] at hball
        exact lt_irrefl _ hball
      have hne2 : f₀ z ≠ rotPole D_R uR_dir := fun heq => by
        have h2 := hmaps_DR_half z ⟨hzb, H_subset_Hbar hzH⟩
        rw [heq, Metric.mem_ball, dist_eq_norm, rotPole, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hDR_v.1.le, huR_norm, mul_one] at h2
        linarith [hDR_v.1]
      have hf_eq : f_locR q (A_u h)
          (ConformalImage.mapOut (Restart.fillH K_Rh) (rotMobiusDiskToH D_R uR_dir (f₀ z)) - (qxR : ℂ)) = f₀ z := by
        rw [← rotMobiusHToDisk_rotMobiusDiskToH hDR_v huR_norm hne1,
          ← rotMobiusHToDisk_rotMobiusDiskToH hDR_v huR_norm hne2, hmob_eq]
      simp only [Function.comp_apply, hf_eq]
      have hfz_Au : f₀ z ∈ points (A_u h) := by
        have hfD := hf₀_maps_B hzH; rw [hAue]; exact ⟨hfD.1, fun hm => hfD.2 (Restart.subset_fillH hm)⟩
      exact hvalue_sub (A_u h).isOpen (hAu_sub h) hMuharm (hMRharm.mono hAu_leR_h) hfz_Au
    -- Identify `w_L = (S_L h).W s_L` and `w_R = (S_R h).W s_R` via `tip_coord_eq_W`!
    have hwL_eq : (S_L h).W s_L = w_L := by
      -- `τL_ext z = mapOut A_Lh (f₀ z) - w_L` on `H` and `τL_ext x_min = 0`, so `mapOut A_Lh (f₀ z) → w_L` as `z → x_min`,
      -- while `exists_singleSlit_retChart` gives `w_L'` with `mapOut A_Lh → w_L'` at `(S_L h).η s_L`, hence `w_L' = w_L`!
      obtain ⟨w_L', _, _, _, _, _, hgL'_lim⟩ := exists_singleSlit_retChart hsL_pos hgaL hWL h0L hlL hsaL hhL hintL
      have h1 : Tendsto (fun z => ConformalImage.mapOut A_Lh (f₀ z)) (𝓝[H] (x_min : ℂ)) (𝓝 (w_L : ℂ)) := by
        have hc := (hτL_rbc.differentiableOn_schwarzReflect.continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_tw))).tendsto.mono_left nhdsWithin_le_nhds
        have h0 : QuantumZipper.CA.schwarzReflect τL_ext (x_min : ℂ) = 0 := by simp [QuantumZipper.CA.schwarzReflect, hτL_0]
        rw [h0] at hc
        simpa using (hc.add_const (w_L : ℂ)).congr' (eventually_mem_nhdsWithin.mono fun z hz => by
          have hgz : QuantumZipper.CA.schwarzReflect τL_ext z = τL_ext z := by simp [QuantumZipper.CA.schwarzReflect, hz.le]
          rw [hgz, hτL_eq hz, sub_add_cancel])
      have h2 : Tendsto (fun z => ConformalImage.mapOut A_Lh (f₀ z)) (𝓝[H] (x_min : ℂ)) (𝓝 (w_L' : ℂ)) := by
        refine hgL'_lim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => ?_⟩)
        · rw [← hf₀_xmin]; exact (hf₀_cont (x_min : ℂ) (by change 0 ≤ ((x_min : ℂ)).im; simp)).mono H_subset_Hbar
        · have hfD := hf₀_maps_B hz; exact ⟨hfD.1, fun hm => hfD.2 (Restart.fillH_mono (fun _ h1 => Or.inl h1) hm)⟩
      haveI : (𝓝[H] (x_min : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x_min
      have heq : w_L' = w_L := Complex.ofReal_injective (tendsto_nhds_unique h2 h1)
      exact (tip_coord_eq_W hgaL hWL h0L hlL hgL'_lim).trans heq
    have hwR_eq : (S_R h).W s_R = w_R := by
      obtain ⟨w_R', _, _, _, _, _, hgR'_lim⟩ := exists_singleSlit_retChart hsR_pos hgaR hWR h0R hlR hsaR hhR hintR
      have h1 : Tendsto (fun z => ConformalImage.mapOut A_Rh (f₀ z)) (𝓝[H] (x_max : ℂ)) (𝓝 (w_R : ℂ)) := by
        have hc := (hτR_rbc.differentiableOn_schwarzReflect.continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_tw))).tendsto.mono_left nhdsWithin_le_nhds
        have h0 : QuantumZipper.CA.schwarzReflect τR_ext (x_max : ℂ) = 0 := by simp [QuantumZipper.CA.schwarzReflect, hτR_0]
        rw [h0] at hc
        simpa using (hc.add_const (w_R : ℂ)).congr' (eventually_mem_nhdsWithin.mono fun z hz => by
          have hgz : QuantumZipper.CA.schwarzReflect τR_ext z = τR_ext z := by simp [QuantumZipper.CA.schwarzReflect, hz.le]
          rw [hgz, hτR_eq hz, sub_add_cancel])
      have h2 : Tendsto (fun z => ConformalImage.mapOut A_Rh (f₀ z)) (𝓝[H] (x_max : ℂ)) (𝓝 (w_R' : ℂ)) := by
        refine hgR'_lim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => ?_⟩)
        · rw [← hf₀_xmax]; exact (hf₀_cont (x_max : ℂ) (by change 0 ≤ ((x_max : ℂ)).im; simp)).mono H_subset_Hbar
        · have hfD := hf₀_maps_B hz; exact ⟨hfD.1, fun hm => hfD.2 (Restart.fillH_mono (fun _ h1 => Or.inr h1) hm)⟩
      haveI : (𝓝[H] (x_max : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x_max
      have heq : w_R' = w_R := Complex.ofReal_injective (tendsto_nhds_unique h2 h1)
      exact (tip_coord_eq_W hgaR hWR h0R hlR hgR'_lim).trans heq
    have hlim_min : ∀ t ∈ Ioo (x_min - qδ) (x_min + qδ),
        Tendsto (fun z => (hvalue (M_L h) (f₀ z) + c_shift) - chi k * a₀ z - (g.steps.word k 0 0).mean k z)
          (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
      have ht_tw : t ∈ Ioo (x_min - δ_tw) (x_min + δ_tw) :=
        ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))],
         by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))]⟩
      have hgate_free : ∀ u ∈ Ioo (x_min - min r_gx r_gy) (x_min + min r_gx r_gy), u ≠ x_min →
          (g.steps.word k 0 0).heights k u = (if u < x_min then -lam k else lam k) + c_shift := fun u hu hune => by
        cases he : e with
        | right =>
          have hcs := (hcal.1 he).1
          have hx : x_min = g.x := by simp [x_min, he, Side.select]
          rw [hx] at hu hune ⊢
          rw [hgx_zero u ⟨by linarith [hu.1, min_le_left r_gx r_gy], by linarith [hu.2, min_le_left r_gx r_gy]⟩ hune, hcs]; ring
        | left =>
          have hcs := (hcal.2 he).1
          have hy : x_min = g.y := by simp [x_min, he, Side.select]
          rw [hy] at hu hune ⊢
          rw [hgy_zero u ⟨by linarith [hu.1, min_le_right r_gx r_gy], by linarith [hu.2, min_le_right r_gx r_gy]⟩ hune, hcs]; ring
      have hτt_in : (τL_ext (t : ℂ)).re ∈ Ioo (-rL_f) rL_f := by
        have ht_b : dist (t : ℂ) (x_min : ℂ) < δ_τL := by
          rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))],
                 by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]⟩
        have h1 := hδ_τL_sub ht_b
        rw [show QuantumZipper.CA.schwarzReflect τL_ext (x_min : ℂ) = 0 from by simp [QuantumZipper.CA.schwarzReflect, hτL_0],
          show QuantumZipper.CA.schwarzReflect τL_ext (t : ℂ) = τL_ext (t : ℂ) from by simp [QuantumZipper.CA.schwarzReflect],
          dist_zero_right] at h1
        exact abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)
      have hm1 := tendsto_singleTip_mean_matched hrL_f (lt_min hr_gx hr_gy) hδ_tw hfreeL hgate_free hτL_rbc hτL_0
        ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
            hqδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))],
         by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
            hqδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))]⟩ hτt_in
      have hm2 := (tendsto_const_nhds (x := -chi k)).mul (hθL t ht_tw)
      rw [mul_zero] at hm2
      have hsum := hm1.add hm2; rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hzH
      have hf_D := hf₀_maps_B hzH
      have hf_AL : f₀ z ∈ H \ A_Lh := ⟨hf_D.1, fun hm => hf_D.2 (Restart.fillH_mono (fun w hw => Or.inl hw) hm)⟩
      rw [hMLv (f₀ z) hf_AL, ← hτL_eq hzH, hwL_eq]; dsimp only [a₀]; ring
    have hlim_max : ∀ t ∈ Ioo (x_max - qδ) (x_max + qδ),
        Tendsto (fun z => (hvalue (M_R h) (f₀ z) + c_shift) - chi k * a₀ z - (g.steps.word k 0 0).mean k z)
          (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
      have ht_tw : t ∈ Ioo (x_max - δ_tw) (x_max + δ_tw) :=
        ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))],
         by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))]⟩
      have hgate_free : ∀ u ∈ Ioo (x_max - min r_gx r_gy) (x_max + min r_gx r_gy), u ≠ x_max →
          (g.steps.word k 0 0).heights k u = (if u < x_max then -lam k else lam k) + (d + c_shift) := fun u hu hune => by
        cases he : e with
        | right =>
          have hcs := (hcal.1 he).2
          have hy : x_max = g.y := by simp [x_max, he, Side.select]
          rw [hy] at hu hune ⊢
          rw [hgy_zero u ⟨by linarith [hu.1, min_le_right r_gx r_gy], by linarith [hu.2, min_le_right r_gx r_gy]⟩ hune, hcs]; ring
        | left =>
          have hcs := (hcal.2 he).2
          have hx : x_max = g.x := by simp [x_max, he, Side.select]
          rw [hx] at hu hune ⊢
          rw [hgx_zero u ⟨by linarith [hu.1, min_le_left r_gx r_gy], by linarith [hu.2, min_le_left r_gx r_gy]⟩ hune, hcs]; ring
      have hτt_in : (τR_ext (t : ℂ)).re ∈ Ioo (-rR_f) rR_f := by
        have ht_b : dist (t : ℂ) (x_max : ℂ) < δ_τR := by
          rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))],
                 by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))]⟩
        have h1 := hδ_τR_sub ht_b
        rw [show QuantumZipper.CA.schwarzReflect τR_ext (x_max : ℂ) = 0 from by simp [QuantumZipper.CA.schwarzReflect, hτR_0],
          show QuantumZipper.CA.schwarzReflect τR_ext (t : ℂ) = τR_ext (t : ℂ) from by simp [QuantumZipper.CA.schwarzReflect],
          dist_zero_right] at h1
        exact abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)
      have hm1 := tendsto_singleTip_mean_matched hrR_f (lt_min hr_gx hr_gy) hδ_tw hfreeR hgate_free hτR_rbc hτR_0
        ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
            hqδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))],
         by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
            hqδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))]⟩ hτt_in
      have hm2 := (tendsto_const_nhds (x := -chi k)).mul (hθR t ht_tw)
      rw [mul_zero] at hm2
      have hsum := hm1.add hm2; rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hzH
      have hf_D := hf₀_maps_B hzH
      have hf_AR : f₀ z ∈ H \ A_Rh := ⟨hf_D.1, fun hm => hf_D.2 (Restart.fillH_mono (fun w hw => Or.inr hw) hm)⟩
      rw [hMRv (f₀ z) hf_AR, ← hτR_eq hzH, hwR_eq]; dsimp only [a₀]; ring
    have hU_green : Greenian (A_u h) := LQGMetric.zbAdmissible_of_subset_H (hAu_sub h)
    have hf₀_maps_Au : MapsTo f₀ H (points (A_u h)) := fun z hz => by
      have h1 := hf₀_maps_B hz; rw [hAue]; exact ⟨h1.1, fun hm => h1.2 (Restart.subset_fillH hm)⟩
    have ha₀_lift : Lift H f₀ a₀ := by
      have hlogB := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hB_hull
      refine ⟨(Complex.continuous_im.comp_continuousOn (hlogB.1.1.continuousOn.comp hf₀_diff.continuousOn hf₀_maps_B)).neg,
        fun z hz => ?_⟩
      have hD := hf₀_maps_B hz
      have hderiv_f₀ : deriv f₀ z = (a_aff : ℂ) * (deriv (ConformalImage.mapOut B) (f₀ z))⁻¹ := by
        have hd1 := ((ConformalImage.isMapOut_mapOut hB_hull).1.1.differentiableAt (hB_hull.isOpen.mem_nhds hD)).hasDerivAt
        have hd2 := (hf₀_diff.differentiableAt (N1_1.isOpen_H.mem_nhds hz)).hasDerivAt
        have hcomp := hd1.comp z hd2
        have hev : (ConformalImage.mapOut B ∘ f₀) =ᶠ[𝓝 z] fun w => (a_aff : ℂ) * w + (b_aff : ℂ) :=
          Filter.eventually_of_mem (N1_1.isOpen_H.mem_nhds hz) fun w hw =>
            hgB_ψ _ (by change 0 < ((a_aff : ℂ) * w + (b_aff : ℂ)).im; simp [Complex.mul_im]; exact mul_pos ha_aff_pos hw)
        have h3 : deriv (ConformalImage.mapOut B) (f₀ z) * deriv f₀ z = (a_aff : ℂ) := by
          have := (hcomp.congr_of_eventuallyEq hev).deriv
          have haff_d : deriv (fun w : ℂ => (a_aff : ℂ) * w + (b_aff : ℂ)) z = (a_aff : ℂ) := by
            simpa using (((hasDerivAt_id z).const_mul (a_aff : ℂ)).add_const (b_aff : ℂ)).deriv
          exact this.trans haff_d
        have hne : deriv (ConformalImage.mapOut B) (f₀ z) ≠ 0 := by rw [← hlogB.1.2 _ hD]; exact Complex.exp_ne_zero _
        exact eq_mul_inv_of_mul_eq₀ hne (by rw [mul_comm]; exact h3)
      rw [hderiv_f₀, ← hlogB.1.2 _ hD, ← Complex.exp_neg]
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 ha_aff_pos.ne') (Complex.exp_ne_zero _), ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_aff_pos.le, Complex.norm_exp,
        show (a₀ z : ℂ) = ((-RLC.G8Det.Late.canonDerivLog B (f₀ z)).im : ℂ) by simp [a₀],
        mul_assoc, ← Complex.ofReal_exp]
      congr 1
      simpa [cis, mul_comm] using (RLC.G8Det.Late.exp_eq_norm_mul_exp_im (-RLC.G8Det.Late.canonDerivLog B (f₀ z))).symm
    have hf₀_proper : ∀ t ∈ Ioo (g.x - qδ) (g.x + qδ) ∪ Ioo (g.y - qδ) (g.y + qδ),
        ∀ K ⊆ points (A_u h), IsCompact K → ∀ᶠ z in 𝓝[H] (t : ℂ), f₀ z ∉ K := fun t _ K hKU hKc => by
      have hcl_HB : IsClosed {w : ℂ | w ∈ K ∧ w ∈ H \ B} := by
        refine isClosed_iff_forall_filter.2 fun w l hl hlw => ?_
        have hwK : w ∈ K := hKc.isClosed.mem_of_tendsto hlw (hl.mono fun _ h => h.1)
        have hwU : w ∈ points (A_u h) := hKU hwK
        obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 (A_u h).isOpen w hwU
        obtain ⟨v, hvb, hvB⟩ := ((hlw (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).and hl).exists
        refine ⟨hwK, hAu_sub h hwU, fun hwB => ?_⟩
        have hsub_c : Metric.ball w ρ ⊆ (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R ∪ Restart.lowerHalf)ᶜ :=
          fun u hu huK => by
            have huU := hρ_sub hu; rw [hAue] at huU
            rcases huK with h1 | h2
            · exact huU.2 ⟨huU.1, h1⟩
            · change 0 < u.im at huU; change u.im ≤ 0 at h2; linarith [huU.1]
        have hce := connectedComponentIn_eq ((convex_ball w ρ).isPreconnected.subset_connectedComponentIn
          (Metric.mem_ball_self hρ) hsub_c hvb)
        exact hvB.2.2 ⟨hvB.2.1, hce.symm ▸ hwB.2⟩
      have hK_img : IsCompact (ConformalImage.mapOut B '' (K ∩ (H \ B))) :=
        (hKc.of_isClosed_subset hcl_HB fun _ h => h.1).image_of_continuousOn
          ((ConformalImage.isMapOut_mapOut hB_hull).1.1.continuousOn.mono fun _ h => h.2)
      have haff_not : ((a_aff : ℂ) * (t : ℂ) + (b_aff : ℂ)) ∉ ConformalImage.mapOut B '' (K ∩ (H \ B)) := by
        rintro ⟨w, ⟨_, hwD⟩, heq⟩
        have hpos : 0 < (ConformalImage.mapOut B w).im := (ConformalImage.isMapOut_mapOut hB_hull).1.2.mapsTo hwD
        rw [heq] at hpos; simp [Complex.mul_im] at hpos
      have hev := (((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hK_img.isClosed.isOpen_compl.mem_nhds haff_not)
      filter_upwards [hev, self_mem_nhdsWithin] with z hzn hzH hfzK
      exact hzn ⟨f₀ z, ⟨hfzK, hf₀_maps_B hzH⟩, hgB_ψ _ (by change 0 < ((a_aff : ℂ) * z + (b_aff : ℂ)).im; simp [Complex.mul_im]; exact mul_pos ha_aff_pos hzH)⟩
    have hbare_min : ∀ t ∈ Ioo (x_min - qδ) (x_min + qδ),
        f₀ (t : ℂ) ∈ Metric.ball D_L.center ((D_L.rad : ℝ) / 2) ∧
        Tendsto (fun z =>
          hvalue (M_u h) (f₀ z) +
            chi k * (RLC.G8Det.Late.canonDerivLog A_Lh (f₀ z)).im -
            Word.bare.mean k (ConformalImage.mapOut A_Lh (f₀ z) - ((S_L h).W s_L : ℂ)))
          (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
      have ht_ball : (t : ℂ) ∈ Metric.ball (x_min : ℂ) δ_bL := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))],
               by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))]⟩
      have hfH : f₀ (t : ℂ) ∈ Metric.ball D_L.center ((D_L.rad : ℝ) / 2) :=
        hmaps_DL (t : ℂ) ⟨ht_ball, by change 0 ≤ ((t : ℂ)).im; simp⟩
      have ht_tw : t ∈ Ioo (x_min - δ_tw) (x_min + δ_tw) :=
        ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))],
         by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))]⟩
      have hτt_in : (τL_ext (t : ℂ)).re ∈ Ioo (-rL_f) rL_f := by
        have ht_b : dist (t : ℂ) (x_min : ℂ) < δ_τL := by
          rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))],
                 by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]⟩
        have h1 := hδ_τL_sub ht_b
        rw [show QuantumZipper.CA.schwarzReflect τL_ext (x_min : ℂ) = 0 from by simp [QuantumZipper.CA.schwarzReflect, hτL_0],
          show QuantumZipper.CA.schwarzReflect τL_ext (t : ℂ) = τL_ext (t : ℂ) from by simp [QuantumZipper.CA.schwarzReflect],
          dist_zero_right] at h1
        exact abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)
      have hτ_tend : Tendsto τL_ext (𝓝[H] (t : ℂ)) (𝓝[H] (((τL_ext (t : ℂ)).re : ℝ) : ℂ)) := by
        have hreal : (τL_ext (t : ℂ)).im = 0 := hτL_rbc.2.2.2.1 (t : ℂ) ⟨by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht_tw.1], by linarith [ht_tw.2]⟩, rfl⟩
        have hteq : (((τL_ext (t : ℂ)).re : ℝ) : ℂ) = τL_ext (t : ℂ) := Complex.ext rfl (by simp [hreal])
        rw [hteq]
        exact tendsto_nhdsWithin_iff.2 ⟨(hτL_rbc.2.1 (t : ℂ) ⟨by
            rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
            exact ⟨by linarith [ht_tw.1], by linarith [ht_tw.2]⟩, by change 0 ≤ ((t : ℂ)).im; simp⟩).mono_left
            (by rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (by
              rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
              exact ⟨by linarith [ht_tw.1], by linarith [ht_tw.2]⟩)))]; exact nhdsWithin_mono _ H_subset_Hbar),
          Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (by
            rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
            exact ⟨by linarith [ht_tw.1], by linarith [ht_tw.2]⟩))) self_mem_nhdsWithin)
            fun z hz => hτL_rbc.2.2.1 z hz.1 hz.2⟩
      have hbare_free : ∀ u ∈ Ioo (-rL_f) rL_f, u ≠ 0 → Word.bare.heights k u = (if u < 0 then -lam k else lam k) + 0 :=
        fun u _ hu0 => by unfold Word.heights; by_cases hlt : u < 0 <;> simp [Word.bare, Word.cum, hlt, hu0]
      have hlim_w : Tendsto (fun w => ((S_L h).reword (refWordL k d) s_L).mean k w - Word.bare.mean k w)
          (𝓝[H] (((τL_ext (t : ℂ)).re : ℝ) : ℂ)) (𝓝 0) := by
        have h1 := tendsto_wordMean_sub_stepHarmonic_zero hrL_f (c := 0) (fun u hu hu0 => by simpa using hfreeL u hu hu0) hτt_in
        have h2 := tendsto_wordMean_sub_stepHarmonic_zero hrL_f (c := 0) hbare_free hτt_in
        have h3 := h1.sub h2; rw [sub_self] at h3
        exact h3.congr fun w => by ring
      have hsum := (hdiff_min t ht).add (hlim_w.comp hτ_tend)
      rw [add_zero] at hsum
      refine ⟨hfH, hsum.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hzH
      have hf_D := hf₀_maps_B hzH
      have hf_AL : f₀ z ∈ H \ A_Lh := ⟨hf_D.1, fun hm => hf_D.2 (Restart.fillH_mono (fun w hw => Or.inl hw) hm)⟩
      simp only [Function.comp_apply]
      rw [hMLv (f₀ z) hf_AL, hτL_eq hzH, hwL_eq]; ring
    have hbare_max : ∀ t ∈ Ioo (x_max - qδ) (x_max + qδ),
        f₀ (t : ℂ) ∈ Metric.ball D_R.center ((D_R.rad : ℝ) / 2) ∧
        Tendsto (fun z =>
          hvalue (M_u h) (f₀ z) - d +
            chi k * (RLC.G8Det.Late.canonDerivLog A_Rh (f₀ z)).im -
            Word.bare.mean k (ConformalImage.mapOut A_Rh (f₀ z) - ((S_R h).W s_R : ℂ)))
          (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
      have ht_ball : (t : ℂ) ∈ Metric.ball (x_max : ℂ) δ_bR := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))],
               by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))]⟩
      have hfH : f₀ (t : ℂ) ∈ Metric.ball D_R.center ((D_R.rad : ℝ) / 2) :=
        hmaps_DR (t : ℂ) ⟨ht_ball, by change 0 ≤ ((t : ℂ)).im; simp⟩
      have ht_tw : t ∈ Ioo (x_max - δ_tw) (x_max + δ_tw) :=
        ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))],
         by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))]⟩
      have hτt_in : (τR_ext (t : ℂ)).re ∈ Ioo (-rR_f) rR_f := by
        have ht_b : dist (t : ℂ) (x_max : ℂ) < δ_τR := by
          rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht.1, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))],
                 by linarith [ht.2, hqδ_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))]⟩
        have h1 := hδ_τR_sub ht_b
        rw [show QuantumZipper.CA.schwarzReflect τR_ext (x_max : ℂ) = 0 from by simp [QuantumZipper.CA.schwarzReflect, hτR_0],
          show QuantumZipper.CA.schwarzReflect τR_ext (t : ℂ) = τR_ext (t : ℂ) from by simp [QuantumZipper.CA.schwarzReflect],
          dist_zero_right] at h1
        exact abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)
      have hτ_tend : Tendsto τR_ext (𝓝[H] (t : ℂ)) (𝓝[H] (((τR_ext (t : ℂ)).re : ℝ) : ℂ)) := by
        have hreal : (τR_ext (t : ℂ)).im = 0 := hτR_rbc.2.2.2.1 (t : ℂ) ⟨by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht_tw.1], by linarith [ht_tw.2]⟩, rfl⟩
        have hteq : (((τR_ext (t : ℂ)).re : ℝ) : ℂ) = τR_ext (t : ℂ) := Complex.ext rfl (by simp [hreal])
        rw [hteq]
        exact tendsto_nhdsWithin_iff.2 ⟨(hτR_rbc.2.1 (t : ℂ) ⟨by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht_tw.1], by linarith [ht_tw.2]⟩, by change 0 ≤ ((t : ℂ)).im; simp⟩).mono_left
            (by rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (by
              rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
              exact ⟨by linarith [ht_tw.1], by linarith [ht_tw.2]⟩)))]; exact nhdsWithin_mono _ H_subset_Hbar),
          Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (by
            rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
            exact ⟨by linarith [ht_tw.1], by linarith [ht_tw.2]⟩))) self_mem_nhdsWithin)
            fun z hz => hτR_rbc.2.2.1 z hz.1 hz.2⟩
      have hbare_free : ∀ u ∈ Ioo (-rR_f) rR_f, u ≠ 0 → Word.bare.heights k u = (if u < 0 then -lam k else lam k) + 0 :=
        fun u _ hu0 => by unfold Word.heights; by_cases hlt : u < 0 <;> simp [Word.bare, Word.cum, hlt, hu0]
      have hlim_w : Tendsto (fun w => ((S_R h).reword (refWordR k d) s_R).mean k w - Word.bare.mean k w)
          (𝓝[H] (((τR_ext (t : ℂ)).re : ℝ) : ℂ)) (𝓝 0) := by
        have h1 := tendsto_wordMean_sub_stepHarmonic_zero hrR_f (c := 0) (fun u hu hu0 => by simpa using hfreeR u hu hu0) hτt_in
        have h2 := tendsto_wordMean_sub_stepHarmonic_zero hrR_f (c := 0) hbare_free hτt_in
        have h3 := h1.sub h2; rw [sub_self] at h3
        exact h3.congr fun w => by ring
      have hsum := (hdiff_max t ht).add (hlim_w.comp hτ_tend)
      rw [add_zero] at hsum
      refine ⟨hfH, hsum.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hzH
      have hf_D := hf₀_maps_B hzH
      have hf_AR : f₀ z ∈ H \ A_Rh := ⟨hf_D.1, fun hm => hf_D.2 (Restart.fillH_mono (fun w hw => Or.inr hw) hm)⟩
      simp only [Function.comp_apply]
      rw [hMRv (f₀ z) hf_AR, hτR_eq hzH, hwR_eq]; ring
    refine ⟨hbare_min, hbare_max, fun p => ?_⟩
    cases he : e with
    | right =>
      have hx : x_min = g.x := by simp [x_min, he, Side.select]
      have hy : x_max = g.y := by simp [x_max, he, Side.select]
      exact bridgeCorridor_fits_and_matched hxy hqδ_pos p.hb hU_green
        (hf₀_diff.mono (p.b.outerSet_subset_H p.hb)) (hf₀_inj.mono (p.b.outerSet_subset_H p.hb))
        (hf₀_maps_Au.mono_left (p.b.outerSet_subset_H p.hb))
        ⟨ha₀_lift.1.mono (p.b.outerSet_subset_H p.hb), fun z hz => ha₀_lift.2 z (p.b.outerSet_subset_H p.hb hz)⟩
        hf₀_proper (hx ▸ hdiff_min) (hy ▸ hdiff_max) (hx ▸ hlim_min) (hy ▸ hlim_max)
    | left =>
      have hy : x_min = g.y := by simp [x_min, he, Side.select]
      have hx : x_max = g.x := by simp [x_max, he, Side.select]
      exact bridgeCorridor_fits_and_matched hxy hqδ_pos p.hb hU_green
        (hf₀_diff.mono (p.b.outerSet_subset_H p.hb)) (hf₀_inj.mono (p.b.outerSet_subset_H p.hb))
        (hf₀_maps_Au.mono_left (p.b.outerSet_subset_H p.hb))
        ⟨ha₀_lift.1.mono (p.b.outerSet_subset_H p.hb), fun z hz => ha₀_lift.2 z (p.b.outerSet_subset_H p.hb hz)⟩
        hf₀_proper (hx ▸ hdiff_max) (hy ▸ hdiff_min) (hx ▸ hlim_max) (hy ▸ hlim_min)
  -- 5. Pick ONE deterministic `q₀ : QParams` with `0 < P_ref (Ev_q q₀)`!
  have hex_q₀ : ∃ q₀ : QParams, 0 < P_ref (Ev_q q₀) := by
    by_contra hno; push_neg at hno
    have h0 : P_ref (⋃ q : QParams, Ev_q q) = 0 :=
      measure_iUnion_null fun q => le_antisymm (hno q) (zero_le _)
    have hsub : {h | ActiveCapSep (S_L h) (S_R h) t_L t_R ∧ pt ((S_R h).η s_R) ∉ (S_L h).path.trace} ⊆
        {h | ¬ ((ActiveCapSep (S_L h) (S_R h) t_L t_R ∧ pt ((S_R h).η s_R) ∉ (S_L h).path.trace) →
          ∃ q : QParams, h ∈ Ev_q q)} ∪ ⋃ q : QParams, Ev_q q := by
      intro h hh; by_cases h1 : ∃ q : QParams, h ∈ Ev_q q
      · exact Or.inr (mem_iUnion.2 h1)
      · exact Or.inl fun himp => h1 (himp hh)
    exact hact_pos.ne' (measure_mono_null hsub (measure_union_null (ae_iff.1 hcover_act) h0))
  obtain ⟨q₀, hq₀_pos⟩ := hex_q₀
  let D_L0 := q₀.1.1.1; let D_R0 := q₀.1.2.1.1
  let δ_col : ℝ := (q₀.1.2.2.2.2.2.2 : ℝ)
  let F : HField → Window × (ℕ → ℝ) × Window × Window :=
    fun h => (A_u h, harmCodeOf (A_u h) (M_u h), A_L h, A_R h)
  obtain ⟨hFm, hdisint_pair⟩ := disintegrate_pair_gffLaw
    (N4_1.mean_spec' k (refWordL k d)).1 hP_eq hAL_m hAR_m hMu_m hAL_sub hAR_sub hLE_L ⟨M_R, hLM_R⟩ hLM_u
  -- 6. Build strictly measurable `B_of`, `uL_of`, `uR_of`, `E_final`, `f₀`, `a₀` using ONLY past slits!
  have hSL_m : Measurable S_L := N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)
  have hSR_m : Measurable S_R := N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk hsh_neg)
  let B_of : HField → Set ℂ := fun h => Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R)
  let N_good := toMeasurable P_ref {h | ¬ ((S_L h).generated ∧ Continuous (S_L h).W ∧ (S_L h).W 0 = 0 ∧ (S_L h).life = ⊤ ∧
      (S_L h).path.Simple ∧ halfChord (S_L h).path ∧ MapsTo (S_L h).path.run (Ioo 0 1) half ∧
      (S_R h).generated ∧ Continuous (S_R h).W ∧ (S_R h).W 0 = 0 ∧ (S_R h).life = ⊤ ∧
      (S_R h).path.Simple ∧ halfChord (S_R h).path ∧ MapsTo (S_R h).path.run (Ioo 0 1) half ∧
      Pasted (S_L h).path (S_R h).path .right ∧ Pasted (S_R h).path (S_L h).path .left ∧
      points (A_u h) = H \ (H ∩ ((S_L h).track s_L ∪ (S_R h).track s_R)) ∧
      Harmonic (points (A_u h)) (hvalue (M_u h)) ∧
      points (A_L h) = H \ (H ∩ (S_L h).track s_L) ∧
      points (A_R h) = H \ (H ∩ (S_R h).track s_R) ∧
      HarmonicDist (M_u h) (points (A_u h)))}
  have hN_good_m : MeasurableSet N_good := measurableSet_toMeasurable _ _
  have hN_good0 : P_ref N_good = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 (by filter_upwards [hgood_pair, hAu_eq, hLM_u.2.2.2.1, hAL_eq, hAR_eq] with h h1 h2 h3 h4 h5
                       exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
                         h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1,
                         h1.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                         h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, h2, h3.harmonic, h4, h5, h3⟩)
  let G_full : Set HField := N_goodᶜ
  have hGf_m : MeasurableSet G_full := hN_good_m.compl
  let S_good : Set (Window × (ℕ → ℝ) × Window × Window) := F '' (Ev_q q₀ ∩ G_full)
  let S_m : Set (Window × (ℕ → ℝ) × Window × Window) := toMeasurable (P_ref.map F) S_good
  let E_m : Set HField := F ⁻¹' S_m
  have hEm_m : MeasurableSet E_m := hFm (measurableSet_toMeasurable _ _)
  have hEv_Gf_pos : 0 < P_ref (Ev_q q₀ ∩ G_full) := by
    have hle : P_ref (Ev_q q₀) ≤ P_ref (Ev_q q₀ ∩ G_full) + P_ref N_good :=
      (measure_mono fun h hh => by by_cases hg : h ∈ G_full; exact Or.inl ⟨hh, hg⟩; exact Or.inr (not_not.1 hg)).trans (measure_union_le _ _)
    rw [hN_good0, add_zero] at hle; exact lt_of_lt_of_le hq₀_pos hle
  have hEm_pos : 0 < P_ref E_m :=
    lt_of_lt_of_le hEv_Gf_pos (measure_mono (fun h hh => subset_toMeasurable _ _ ⟨h, hh, rfl⟩))
  have hGf_prop : ∀ h ∈ G_full,
      (S_L h).generated ∧ Continuous (S_L h).W ∧ (S_L h).W 0 = 0 ∧ (S_L h).life = ⊤ ∧
      (S_L h).path.Simple ∧ halfChord (S_L h).path ∧ MapsTo (S_L h).path.run (Ioo 0 1) half ∧
      (S_R h).generated ∧ Continuous (S_R h).W ∧ (S_R h).W 0 = 0 ∧ (S_R h).life = ⊤ ∧
      (S_R h).path.Simple ∧ halfChord (S_R h).path ∧ MapsTo (S_R h).path.run (Ioo 0 1) half ∧
      Pasted (S_L h).path (S_R h).path .right ∧ Pasted (S_R h).path (S_L h).path .left ∧
      points (A_u h) = H \ (H ∩ ((S_L h).track s_L ∪ (S_R h).track s_R)) ∧
      Harmonic (points (A_u h)) (hvalue (M_u h)) ∧
      points (A_L h) = H \ (H ∩ (S_L h).track s_L) ∧
      points (A_R h) = H \ (H ∩ (S_R h).track s_R) ∧
      HarmonicDist (M_u h) (points (A_u h)) := fun h hh => by
    by_contra hnot; exact hh (subset_toMeasurable _ _ hnot)
  have hB_hull_Gf : ∀ h ∈ G_full, ConformalImage.IsHPHull (B_of h) := fun h hh => by
    have hp := hGf_prop h hh
    have h0L : (S_L h).η 0 = 0 := by have := hp.1.1.2.1; rw [hp.2.2.1] at this; exact this
    have h0R : (S_R h).η 0 = 0 := by have := hp.2.2.2.2.2.2.2.1.1.2.1; rw [hp.2.2.2.2.2.2.2.2.2.1] at this; exact this
    exact RLC.G8Det.Late.isHPHull_jointHull hp.1.1.1 hp.2.2.2.2.2.2.2.1.1.1 h0L h0R s_L s_R
  -- Measurability of `{h ∈ G_full ∧ z ∈ H \ B_of h}` and `G_full`-indicated `mapOut (B_of h) z`!
  -- Because `B_of h = Restart.fillH (H \ points (A_u h))` for `h ∈ G_full` (and `A_u` is measurable!),
  -- use `Restart.measurable_indicator_mapOut` on `G_full` (with safe fallback `0` off `G_full`)!
  let fL_safe : HField → ℝ≥0 → ℂ := fun h t => if h ∈ G_full then (S_L h).η t else 0
  let fR_safe : HField → ℝ≥0 → ℂ := fun h t => if h ∈ G_full then (S_R h).η t else 0
  have hfL_c : ∀ h, Continuous (fL_safe h) ∧ fL_safe h 0 = 0 := fun h => by
    dsimp [fL_safe]; split_ifs with hh
    · have hp := hGf_prop h hh; exact ⟨hp.1.1.1, by have := hp.1.1.2.1; rwa [hp.2.2.1] at this⟩
    · exact ⟨continuous_const, rfl⟩
  have hfR_c : ∀ h, Continuous (fR_safe h) ∧ fR_safe h 0 = 0 := fun h => by
    dsimp [fR_safe]; split_ifs with hh
    · have hp := hGf_prop h hh; exact ⟨hp.2.2.2.2.2.2.2.1.1.1, by have := hp.2.2.2.2.2.2.2.1.1.2.1; rwa [hp.2.2.2.2.2.2.2.2.2.1] at this⟩
    · exact ⟨continuous_const, rfl⟩
  have hfL_m : ∀ t, Measurable fun h => fL_safe h t := fun t =>
    Measurable.ite hGf_m ((PathMeasurable.measurable_eta_at t).comp hSL_m) measurable_const
  have hfR_m : ∀ t, Measurable fun h => fR_safe h t := fun t =>
    Measurable.ite hGf_m ((PathMeasurable.measurable_eta_at t).comp hSR_m) measurable_const
  let K_safe : HField → Set ℂ := fun h => Restart.prefixSet (fL_safe h) s_L (fR_safe h) s_R
  let B_safe : HField → Set ℂ := fun h => Restart.fillH (K_safe h)
  have hBs_eq : ∀ h ∈ G_full, B_safe h = B_of h := fun h hh => by
    simp only [B_safe, K_safe, B_of, Restart.prefixSet, fL_safe, fR_safe, if_pos hh]
  have hKs_dyad : Restart.IsDyadicHitMeasurable K_safe := fun n k_idx => by
    let Q := Restart.dyadicSquare n k_idx
    have hQ : IsClosed Q := Restart.isClosed_dyadicSquare n k_idx
    have hQne : Q.Nonempty := Restart.dyadicSquare_nonempty n k_idx
    have heq : {h | (Q ∩ K_safe h).Nonempty} =
        (univ ∩ {h | ∃ s ≤ s_L, fL_safe h s ∈ Q}) ∪ (univ ∩ {h | ∃ t ≤ s_R, fR_safe h t ∈ Q}) := by
      ext h
      simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_univ, true_and, K_safe, Restart.prefixSet]
      constructor
      · rintro ⟨z, hzQ, ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩⟩
        · exact Or.inl ⟨s, hs.2, hzQ⟩
        · exact Or.inr ⟨t, ht.2, hzQ⟩
      · rintro (⟨s, hs, hsQ⟩ | ⟨t, ht, htQ⟩)
        · exact ⟨_, hsQ, Or.inl ⟨s, ⟨zero_le, hs⟩, rfl⟩⟩
        · exact ⟨_, htQ, Or.inr ⟨t, ⟨zero_le, ht⟩, rfl⟩⟩
    rw [heq]
    exact (Restart.measurableSet_inter_exists_mem MeasurableSet.univ hfL_m measurable_const
        (fun h _ => (hfL_c h).1.continuousOn) hQ hQne).union
      (Restart.measurableSet_inter_exists_mem MeasurableSet.univ hfR_m measurable_const
        (fun h _ => (hfR_c h).1.continuousOn) hQ hQne)
  have hKs_comp : ∀ h, IsCompact (K_safe h) := fun h =>
    (isCompact_Icc.image (hfL_c h).1).union (isCompact_Icc.image (hfR_c h).1)
  have hKs_prec : ∀ h, IsPreconnected (K_safe h ∪ Restart.lowerHalf) := fun h => by
    have h1 : IsPreconnected (fL_safe h '' Icc 0 s_L ∪ Restart.lowerHalf) :=
      (isPreconnected_Icc.image _ (hfL_c h).1.continuousOn).union'
        ⟨0, ⟨0, ⟨le_rfl, zero_le⟩, (hfL_c h).2⟩, by change (0 : ℂ).im ≤ 0; simp⟩
        (convex_halfSpace_im_le 0).isPreconnected
    have h2 : IsPreconnected (fR_safe h '' Icc 0 s_R ∪ Restart.lowerHalf) :=
      (isPreconnected_Icc.image _ (hfR_c h).1.continuousOn).union'
        ⟨0, ⟨0, ⟨le_rfl, zero_le⟩, (hfR_c h).2⟩, by change (0 : ℂ).im ≤ 0; simp⟩
        (convex_halfSpace_im_le 0).isPreconnected
    have heq : K_safe h ∪ Restart.lowerHalf =
        (fL_safe h '' Icc 0 s_L ∪ Restart.lowerHalf) ∪ (fR_safe h '' Icc 0 s_R ∪ Restart.lowerHalf) := by
      ext z; simp only [K_safe, Restart.prefixSet, mem_union]; tauto
    rw [heq]
    exact h1.union' ⟨0, Or.inr (by change (0 : ℂ).im ≤ 0; simp), Or.inr (by change (0 : ℂ).im ≤ 0; simp)⟩ h2
  have hdom_m : ∀ z : ℂ, MeasurableSet {h | h ∈ G_full ∧ z ∈ H \ B_of h} := fun z => by
    have h1 := Restart.measurableSet_mem_H_diff_fillH hKs_dyad hKs_comp z
    have heq : {h | h ∈ G_full ∧ z ∈ H \ B_of h} = G_full ∩ {h | z ∈ H \ B_safe h} := by
      ext h; simp only [mem_setOf_eq, mem_inter_iff]; exact ⟨fun ⟨hg, hz⟩ => ⟨hg, hBs_eq h hg ▸ hz⟩,
        fun ⟨hg, hz⟩ => ⟨hg, hBs_eq h hg ▸ hz⟩⟩
    rw [heq]; exact hGf_m.inter h1
  have hmap_m : ∀ z : ℂ, Measurable ({h | h ∈ G_full ∧ z ∈ H \ B_of h}.indicator fun h => ConformalImage.mapOut (B_of h) z) := fun z => by
    have h1 := Restart.measurable_indicator_mapOut hKs_dyad hKs_comp hKs_prec z
    have heq : {h | h ∈ G_full ∧ z ∈ H \ B_of h}.indicator (fun h => ConformalImage.mapOut (B_of h) z) =
        G_full.indicator ({h | z ∈ H \ B_safe h}.indicator fun h => ConformalImage.mapOut (B_safe h) z) := by
      funext h; by_cases hg : h ∈ G_full
      · simp only [indicator_of_mem hg, hBs_eq h hg]
        by_cases hz : z ∈ H \ B_of h <;> simp [hg, hz]
      · simp [hg]
    rw [heq]; exact h1.indicator hGf_m
  -- Past-only measurable tip coordinates `uL_of h, uR_of h` via dense points in `H \ B_of h` near `(S_L h).η s_L, (S_R h).η s_R`!
  let tipNear (z_tip : HField → ℂ) (n m : ℕ) : Set HField :=
    {h | h ∈ G_full ∧ denseHPt m ∈ H \ B_of h} ∩ {h | ‖denseHPt m - z_tip h‖ < 1 / ((n : ℝ) + 1)}
  have htipNear_m : ∀ (z_tip : HField → ℂ), Measurable z_tip → ∀ n m, MeasurableSet (tipNear z_tip n m) := fun z_tip hm n m =>
    (hdom_m (denseHPt m)).inter (measurableSet_lt (measurable_const.sub hm).norm measurable_const)
  let tipIdx (z_tip : HField → ℂ) (n : ℕ) (h : HField) : ℕ :=
    if hx : ∃ m, h ∈ tipNear z_tip n m then Nat.find hx else 0
  have htipIdx_m : ∀ (z_tip : HField → ℂ), Measurable z_tip → ∀ n, Measurable (tipIdx z_tip n) := fun z_tip hm n => by
    refine measurable_to_countable fun k => ?_
    by_cases hk0 : k = 0
    · subst hk0
      have heq : tipIdx z_tip n ⁻¹' {0} = tipNear z_tip n 0 ∪ (⋃ m, tipNear z_tip n m)ᶜ := by
        ext h; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion, tipIdx]
        by_cases hx : ∃ m, h ∈ tipNear z_tip n m
        · simp only [dif_pos hx, Nat.find_eq_zero, not_true_eq_false, or_false]
        · simp [hx]
      rw [heq]; exact (htipNear_m z_tip hm n 0).union (MeasurableSet.iUnion (htipNear_m z_tip hm n)).compl
    · have heq : tipIdx z_tip n ⁻¹' {k} = tipNear z_tip n k ∩ ⋂ j < k, (tipNear z_tip n j)ᶜ := by
        ext h; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff, tipIdx]
        by_cases hx : ∃ m, h ∈ tipNear z_tip n m
        · rw [dif_pos hx, Nat.find_eq_iff]; rfl
        · simp only [dif_neg hx, Ne.symm hk0, false_iff, not_and]; intro hkS; exact (hx ⟨k, hkS⟩).elim
      rw [heq]; exact (htipNear_m z_tip hm n k).inter (MeasurableSet.biInter (to_countable _) fun j _ => (htipNear_m z_tip hm n j).compl)
  let zTipL : HField → ℂ := fun h => (S_L h).η s_L
  let zTipR : HField → ℂ := fun h => (S_R h).η s_R
  have hzTipL_m : Measurable zTipL := (PathMeasurable.measurable_eta_at s_L).comp hSL_m
  have hzTipR_m : Measurable zTipR := (PathMeasurable.measurable_eta_at s_R).comp hSR_m
  let uStep (z_tip : HField → ℂ) (n : ℕ) (h : HField) : ℝ :=
    ({h' | h' ∈ G_full ∧ denseHPt (tipIdx z_tip n h) ∈ H \ B_of h'}.indicator
      (fun h' => ConformalImage.mapOut (B_of h') (denseHPt (tipIdx z_tip n h))) h).re
  have huStep_m : ∀ (z_tip : HField → ℂ), Measurable z_tip → ∀ n, Measurable (uStep z_tip n) := fun z_tip hm n => by
    have hcomp : Measurable fun h =>
        ({h' | h' ∈ G_full ∧ denseHPt (tipIdx z_tip n h) ∈ H \ B_of h'}.indicator
          (fun h' => ConformalImage.mapOut (B_of h') (denseHPt (tipIdx z_tip n h))) h) := by
      refine measurable_of_measurable_on_compl_finite (s := ∅) (by simp) ?_ |> fun _ => ?_
      · exact measurable_const
      · -- Split over the countable range `m : ℕ` of `tipIdx z_tip n h`!
        intro B hB
        have heq : (fun h => ({h' | h' ∈ G_full ∧ denseHPt (tipIdx z_tip n h) ∈ H \ B_of h'}.indicator
            (fun h' => ConformalImage.mapOut (B_of h') (denseHPt (tipIdx z_tip n h))) h)) ⁻¹' B =
            ⋃ m : ℕ, (tipIdx z_tip n ⁻¹' {m}) ∩
              ({h' | h' ∈ G_full ∧ denseHPt m ∈ H \ B_of h'}.indicator
                (fun h' => ConformalImage.mapOut (B_of h') (denseHPt m))) ⁻¹' B := by
          ext h; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
          exact ⟨fun hh => ⟨tipIdx z_tip n h, rfl, hh⟩, fun ⟨m, hm, hh⟩ => hm ▸ hh⟩
        rw [heq]
        exact MeasurableSet.iUnion fun m => (htipIdx_m z_tip hm n (measurableSet_singleton m)).inter (hmap_m (denseHPt m) hB)
    exact Complex.continuous_re.measurable.comp hcomp
  let uL_of : HField → ℝ := fun h => limUnder atTop fun n => uStep zTipL n h
  let uR_of : HField → ℝ := fun h => limUnder atTop fun n => uStep zTipR n h
  have huL_m : Measurable uL_of := (StronglyMeasurable.limUnder fun n => (huStep_m zTipL hzTipL_m n).stronglyMeasurable).measurable
  have huR_m : Measurable uR_of := (StronglyMeasurable.limUnder fun n => (huStep_m zTipR hzTipR_m n).stronglyMeasurable).measurable
  -- Measurable active-separation set `E_act_m`: `h ∈ G_full` with `ActiveCapSep (S_L h) (S_R h) t_L t_R`!
  let Q_sL := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (s_L : ℝ)}
  let Q_sR := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (s_R : ℝ)}
  let E_act_m : Set HField :=
    G_full ∩
    {h | zTipL h ∈ H} ∩ {h | zTipR h ∈ H} ∩
    (⋃ n : ℕ, ⋂ q : Q_sR, {h | 1 / ((n : ℝ) + 1) < dist (zTipL h) ((S_R h).η (q.1 : ℝ).toNNReal)}) ∩
    (⋃ n : ℕ, ⋂ q : Q_sL, {h | 1 / ((n : ℝ) + 1) < dist (zTipR h) ((S_L h).η (q.1 : ℝ).toNNReal)}) ∩
    (⋂ n : ℕ, ⋃ m : ℕ, tipNear zTipL n m) ∩
    (⋂ n : ℕ, ⋃ m : ℕ, tipNear zTipR n m)
  have hEact_m : MeasurableSet E_act_m :=
    ((((((hGf_m.inter (hzTipL_m N1_1.isOpen_H.measurableSet)).inter
      (hzTipR_m N1_1.isOpen_H.measurableSet)).inter
      (MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
        measurableSet_lt measurable_const (hzTipL_m.dist ((PathMeasurable.measurable_eta_at _).comp hSR_m)))).inter
      (MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
        measurableSet_lt measurable_const (hzTipR_m.dist ((PathMeasurable.measurable_eta_at _).comp hSL_m)))).inter
      (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => htipNear_m zTipL hzTipL_m n m)).inter
      (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => htipNear_m zTipR hzTipR_m n m))
  have hEact_iff : ∀ h ∈ G_full, h ∈ E_act_m ↔ ActiveCapSep (S_L h) (S_R h) t_L t_R := fun h hGf => by
    have hp := hGf_prop h hGf
    have htrack_disj : ∀ (a : Stage) (ha : Continuous a.η) (s : ℝ≥0) (z : ℂ),
        z ∉ a.track s ↔ ∃ n : ℕ, ∀ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (s : ℝ)},
          1 / ((n : ℝ) + 1) < dist z (a.η (q.1 : ℝ).toNNReal) := fun a ha s z => by
      constructor
      · intro hnot
        have hcpt : IsCompact (a.track s) := isCompact_Icc.image ha
        obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 hcpt.isClosed.isOpen_compl z hnot
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
        refine ⟨n, fun q => lt_of_lt_of_le hn (not_lt.1 fun hlt => hρsub (Metric.mem_ball.2 (by rw [dist_comm]; exact hlt)) ?_)⟩
        exact ⟨(q.1 : ℝ).toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 q.2.2⟩, rfl⟩
      · rintro ⟨n, hq⟩ ⟨t, ht, rfl⟩
        obtain ⟨δ, hδ, hδsub⟩ := Metric.continuousAt_iff.1 (ha.continuousAt (x := t)) (1 / ((n : ℝ) + 1)) (by positivity)
        have hex_q : ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (s : ℝ) ∧ |(q : ℝ) - (t : ℝ)| < δ := by
          rcases eq_or_lt_of_le ht.1 with h0 | hpos
          · refine ⟨0, by simp, s.coe_nonneg, by rw [← h0]; simp [hδ]⟩
          · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((t : ℝ) - δ) < (t : ℝ) from max_lt hpos (by linarith))
            exact ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans ht.2, abs_lt.2 ⟨by linarith [le_max_right 0 ((t : ℝ) - δ)], by linarith⟩⟩
        obtain ⟨q, hq0, hqs, hqd⟩ := hex_q
        have h1 := hq ⟨q, hq0, hqs⟩
        have h2 := hδsub (show dist (q : ℝ).toNNReal t < δ by
          rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0]; exact hqd)
        rw [dist_comm] at h2; linarith
    have hcl_iff : ∀ (z_tip : HField → ℂ),
        (∀ n : ℕ, ∃ m : ℕ, h ∈ tipNear z_tip n m) ↔ z_tip h ∈ closure (H \ B_of h) := fun z_tip => by
      constructor
      · intro hall
        rw [Metric.mem_closure_iff]
        intro ε hε; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨m, hm1, hm2⟩ := hall n
        exact ⟨denseHPt m, hm1.2, by rw [dist_comm, dist_eq_norm]; exact lt_trans hm2 hn⟩
      · intro hcl n
        obtain ⟨w, hwD, hwd⟩ := Metric.mem_closure_iff.1 hcl (1 / (2 * ((n : ℝ) + 1))) (by positivity)
        obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (hB_hull_Gf h hGf).isOpen w hwD
        obtain ⟨m, hm⟩ := dense_range_denseHPt w hwD.1 (min ρ (1 / (2 * ((n : ℝ) + 1)))) (lt_min hρ (by positivity))
        refine ⟨m, ⟨hGf, hρsub (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hm.trans_le (min_le_left _ _)))⟩, ?_⟩
        calc ‖denseHPt m - z_tip h‖ ≤ ‖denseHPt m - w‖ + ‖w - z_tip h‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) :=
              add_lt_add (hm.trans_le (min_le_right _ _)) (by rw [← dist_eq_norm, dist_comm]; exact hwd)
          _ = 1 / ((n : ℝ) + 1) := by ring
    simp only [E_act_m, ActiveCapSep, activeDomain, Restart.fillH_eq_compl_unboundedPart, mem_inter_iff,
      mem_setOf_eq, mem_iUnion, mem_iInter]
    -- Note `activeDomain (S_L h).η s_L (S_R h).η s_R = H \ B_of h` (`Restart.compl_fillH_eq_unboundedPart`)!
    have hact_eq : activeDomain (S_L h).η s_L (S_R h).η s_R = H \ B_of h := by
      unfold activeDomain B_of Restart.prefixSet Restart.fillH
      rfl
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨_, hL_H⟩, hR_H⟩, hL_off⟩, hR_off⟩, hL_cl⟩, hR_cl⟩
      exact ⟨htL_pos, htR_pos, hL_H, hR_H,
        (htrack_disj (S_R h) hp.2.2.2.2.2.2.2.1.1.1 s_R (zTipL h)).2 hL_off,
        (htrack_disj (S_L h) hp.1.1.1 s_L (zTipR h)).2 hR_off,
        hact_eq.symm ▸ (hcl_iff zTipL).1 hL_cl, hact_eq.symm ▸ (hcl_iff zTipR).1 hR_cl⟩
    · rintro ⟨_, _, hL_H, hR_H, hL_off, hR_off, hL_cl, hR_cl⟩
      exact ⟨⟨⟨⟨⟨⟨hGf, hL_H⟩, hR_H⟩,
        (htrack_disj (S_R h) hp.2.2.2.2.2.2.2.1.1.1 s_R (zTipL h)).1 hL_off⟩,
        (htrack_disj (S_L h) hp.1.1.1 s_L (zTipR h)).1 hR_off⟩,
        (hcl_iff zTipL).2 (hact_eq ▸ hL_cl)⟩,
        (hcl_iff zTipR).2 (hact_eq ▸ hR_cl)⟩
  -- Define `E_final := E_m ∩ E_act_m ∩ {h | uL_of h < uR_of h}` and `f₀, a₀` on `E_final`!
  let E_final : Set HField := E_m ∩ E_act_m ∩ {h | uL_of h < uR_of h}
  have hEf_m : MeasurableSet E_final := (hEm_m.inter hEact_m).inter (measurableSet_lt huL_m huR_m)
  let f₀ : HField → ℂ → ℂ := fun h z =>
    if h ∈ E_final then
      let a_aff := (uR_of h - uL_of h) / (x_max - x_min)
      let b_aff := uL_of h - a_aff * x_min
      Function.invFunOn (ConformalImage.mapOut (B_of h)) (H \ B_of h) ((a_aff : ℂ) * z + (b_aff : ℂ))
    else z
  let a₀ : HField → ℂ → ℝ := fun h z =>
    if h ∈ E_final then -(RLC.G8Det.Late.canonDerivLog (B_of h) (f₀ h z)).im else 0
  -- Check pointwise conformal / lift / boundary properties for EVERY `h ∈ E_final`!
  have hf₀_props : ∀ h ∈ E_final,
      DifferentiableOn ℂ (f₀ h) H ∧ InjOn (f₀ h) H ∧ BijOn (f₀ h) H (H \ B_of h) ∧
      Lift H (f₀ h) (a₀ h) ∧
      (∀ z ∈ H, Tendsto (fun m : ℕ => a₀ h (z + ((m + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0)) := by
    intro h hh
    have hGf : h ∈ G_full := hh.1.2.1.1.1.1.1.1
    have hBh := hB_hull_Gf h hGf
    have hu_lt : uL_of h < uR_of h := hh.2
    let a_aff := (uR_of h - uL_of h) / (x_max - x_min)
    let b_aff := uL_of h - a_aff * x_min
    have ha_pos : 0 < a_aff := div_pos (sub_pos.2 hu_lt) (sub_pos.2 hxmin)
    have hconf := (ConformalImage.isMapOut_mapOut hBh).1
    have hinv_c := SupercriticalConformalCovariance.inverse_conformal hconf
    have haff_d : DifferentiableOn ℂ (fun z : ℂ => (a_aff : ℂ) * z + (b_aff : ℂ)) H :=
      ((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _)
    have haff_bij : BijOn (fun z : ℂ => (a_aff : ℂ) * z + (b_aff : ℂ)) H H := by
      refine ⟨fun z hz => by change 0 < _; simp [Complex.mul_im]; exact mul_pos ha_pos hz,
        fun z₁ _ z₂ _ heq => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha_pos.ne') (add_right_cancel heq),
        fun w hw => ⟨(w - (b_aff : ℂ)) / (a_aff : ℂ), ?_, ?_⟩⟩
      · change 0 < ((w - (b_aff : ℂ)) / (a_aff : ℂ)).im
        rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]; exact div_pos hw ha_pos
      · field_simp [Complex.ofReal_ne_zero.2 ha_pos.ne']; ring
    have hf_eq : ∀ z, f₀ h z = Function.invFunOn (ConformalImage.mapOut (B_of h)) (H \ B_of h)
        ((a_aff : ℂ) * z + (b_aff : ℂ)) := fun z => if_pos hh
    have hf_d : DifferentiableOn ℂ (f₀ h) H :=
      (hinv_c.1.comp haff_d haff_bij.mapsTo).congr fun z _ => hf_eq z
    have hf_bij : BijOn (f₀ h) H (H \ B_of h) :=
      (hinv_c.2.comp haff_bij).congr fun z _ => (hf_eq z).symm
    have hgB_f : ∀ z ∈ H, ConformalImage.mapOut (B_of h) (f₀ h z) = (a_aff : ℂ) * z + (b_aff : ℂ) := fun z hz => by
      rw [hf_eq z]; exact hconf.2.rightInvOn_invFunOn (haff_bij.mapsTo hz)
    have hlogB := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hBh
    have ha_lift : Lift H (f₀ h) (a₀ h) := by
      have ha_eq : EqOn (a₀ h) (fun z => -(RLC.G8Det.Late.canonDerivLog (B_of h) (f₀ h z)).im) H :=
        fun z _ => if_pos hh
      refine ⟨((Complex.continuous_im.comp_continuousOn (hlogB.1.1.continuousOn.comp hf_d.continuousOn hf_bij.mapsTo)).neg).congr ha_eq,
        fun z hz => ?_⟩
      have hD := hf_bij.mapsTo hz
      have hderiv_f : deriv (f₀ h) z = (a_aff : ℂ) * (deriv (ConformalImage.mapOut (B_of h)) (f₀ h z))⁻¹ := by
        have hd1 := (hconf.1.differentiableAt (hBh.isOpen.mem_nhds hD)).hasDerivAt
        have hd2 := (hf_d.differentiableAt (N1_1.isOpen_H.mem_nhds hz)).hasDerivAt
        have hev : (ConformalImage.mapOut (B_of h) ∘ f₀ h) =ᶠ[𝓝 z] fun w => (a_aff : ℂ) * w + (b_aff : ℂ) :=
          Filter.eventually_of_mem (N1_1.isOpen_H.mem_nhds hz) fun w hw => hgB_f w hw
        have h3 : deriv (ConformalImage.mapOut (B_of h)) (f₀ h z) * deriv (f₀ h) z = (a_aff : ℂ) := by
          have := ((hd1.comp z hd2).congr_of_eventuallyEq hev).deriv
          have haff_d' : deriv (fun w : ℂ => (a_aff : ℂ) * w + (b_aff : ℂ)) z = (a_aff : ℂ) := by
            simpa using (((hasDerivAt_id z).const_mul (a_aff : ℂ)).add_const (b_aff : ℂ)).deriv
          exact this.trans haff_d'
        have hne : deriv (ConformalImage.mapOut (B_of h)) (f₀ h z) ≠ 0 := by rw [← hlogB.1.2 _ hD]; exact Complex.exp_ne_zero _
        exact eq_mul_inv_of_mul_eq₀ hne (by rw [mul_comm]; exact h3)
      rw [hderiv_f, ← hlogB.1.2 _ hD, ← Complex.exp_neg]
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 ha_pos.ne') (Complex.exp_ne_zero _), ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, Complex.norm_exp,
        show (a₀ h z : ℂ) = ((-RLC.G8Det.Late.canonDerivLog (B_of h) (f₀ h z)).im : ℂ) by simp [a₀, hh],
        mul_assoc, ← Complex.ofReal_exp]
      congr 1
      simpa [cis, mul_comm] using (RLC.G8Det.Late.exp_eq_norm_mul_exp_im (-RLC.G8Det.Late.canonDerivLog (B_of h) (f₀ h z))).symm
    have ha_inf : ∀ z ∈ H, Tendsto (fun m : ℕ => a₀ h (z + ((m + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := fun z hz => by
      obtain ⟨MB, hMB⟩ := (ConformalImage.isMapOut_mapOut hBh).exists_norm_sub_le hBh
      have hnorm_inf : Tendsto (fun m : ℕ => ‖f₀ h (z + ((m + 1 : ℝ) : ℂ) * Complex.I)‖) atTop atTop := by
        refine tendsto_atTop_mono' atTop (Eventually.of_forall fun m => ?_)
          (tendsto_atTop_add_const_right atTop (a_aff * z.im - MB)
            (Tendsto.const_mul_atTop ha_pos (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
        have hzm : z + ((m + 1 : ℝ) : ℂ) * Complex.I ∈ H := by change 0 < _; simp; linarith [hz]
        have h1 := hMB _ (hf_bij.mapsTo hzm)
        rw [hgB_f _ hzm] at h1
        have h2 := Complex.abs_im_le_norm ((a_aff : ℂ) * (z + ((m + 1 : ℝ) : ℂ) * Complex.I) + (b_aff : ℂ))
        have h3 : ((a_aff : ℂ) * (z + ((m + 1 : ℝ) : ℂ) * Complex.I) + (b_aff : ℂ)).im = a_aff * (z.im + ((m : ℝ) + 1)) := by
          simp [Complex.mul_im]; ring
        rw [h3, abs_of_pos (mul_pos ha_pos (by linarith [hz]))] at h2
        linarith [norm_sub_norm_le ((a_aff : ℂ) * (z + ((m + 1 : ℝ) : ℂ) * Complex.I) + (b_aff : ℂ)) (f₀ h (z + ((m + 1 : ℝ) : ℂ) * Complex.I))]
      have hfilt : Tendsto (fun m : ℕ => f₀ h (z + ((m + 1 : ℝ) : ℂ) * Complex.I)) atTop
          (comap norm atTop ⊓ 𝓟 (H \ B_of h)) :=
        tendsto_inf.2 ⟨tendsto_comap_iff.2 hnorm_inf, tendsto_principal.2 (Eventually.of_forall fun m =>
          hf_bij.mapsTo (by change 0 < _; simp; linarith [hz]))⟩
      have hlim := ((Complex.continuous_im.tendsto 0).comp (hlogB.2.comp hfilt)).neg
      simpa only [a₀, if_pos hh, neg_zero] using hlim
    exact ⟨hf_d, hf_bij.injOn, hf_bij, ha_lift, ha_inf⟩
  -- For EVERY `h ∈ E_final`, `exists_twoSlit_retChart_both` gives the continuous extension `f_ext` on `Hbar`!
  -- WAIT: for `h ∈ E_final`, does `f_ext x_min = (S_L h).η s_L` AND `f_ext x_max = (S_R h).η s_R` hold?
  -- YES!! Because `h ∈ E_final` has `ActiveCapSep (S_L h) (S_R h) t_L t_R`, so `exists_twoSlit_retChart_both`
  -- gives `(u₁, u₂, ψ)` with `ψ u₁ = (S_L h).η s_L` and `ψ u₂ = (S_R h).η s_R`, AND by `mapOut_tendsto_tip`
  -- we only need `uL_of h = u₁` and `uR_of h = u₂`! To guarantee `uL_of h = u₁` and `uR_of h = u₂` on ALL of `E_final`
  -- (not just `F ⁻¹' S_good`), intersect `E_final` with the measurable convergence check that `f₀ h (x_min + i/(n+1)) → (S_L h).η s_L`
  -- and `f₀ h (x_max + i/(n+1)) → (S_R h).η s_R`!
  have hf₀_m_H : ∀ z ∈ H, Measurable fun h => f₀ h z := fun z hz => by
    let w_aff : HField → ℂ := fun h =>
      if h ∈ E_final then
        let a_aff := (uR_of h - uL_of h) / (x_max - x_min)
        let b_aff := uL_of h - a_aff * x_min
        (a_aff : ℂ) * z + (b_aff : ℂ)
      else Complex.I
    have hw_m : Measurable w_aff := by
      refine Measurable.ite hEf_m ?_ measurable_const
      have ha_m : Measurable fun h => (uR_of h - uL_of h) / (x_max - x_min) := (huR_m.sub huL_m).div_const _
      have hb_m : Measurable fun h => uL_of h - ((uR_of h - uL_of h) / (x_max - x_min)) * x_min :=
        huL_m.sub (ha_m.mul_const _)
      exact ((Complex.measurable_ofReal.comp ha_m).mul measurable_const).add (Complex.measurable_ofReal.comp hb_m)
    have h1 := measurable_var_inv_mapOut_of_hull hEf_m
      (fun h hh => hB_hull_Gf h hh.1.2.1.1.1.1.1.1)
      (fun w => by
        have : {h | h ∈ E_final ∧ w ∈ H \ B_of h} = E_final ∩ {h | h ∈ G_full ∧ w ∈ H \ B_of h} := by
          ext h; simp only [mem_setOf_eq, mem_inter_iff]
          exact ⟨fun ⟨he, hw⟩ => ⟨he, he.1.2.1.1.1.1.1.1, hw⟩, fun ⟨he, _, hw⟩ => ⟨he, hw⟩⟩
        rw [this]; exact hEf_m.inter (hdom_m w))
      (fun w => by
        have : {h | h ∈ E_final ∧ w ∈ H \ B_of h}.indicator (fun h => ConformalImage.mapOut (B_of h) w) =
            E_final.indicator ({h | h ∈ G_full ∧ w ∈ H \ B_of h}.indicator fun h => ConformalImage.mapOut (B_of h) w) := by
          funext h; by_cases he : h ∈ E_final
          · simp only [indicator_of_mem he]; by_cases hw : w ∈ H \ B_of h <;> simp [he, he.1.2.1.1.1.1.1.1, hw]
          · simp [he]
        rw [this]; exact (hmap_m w).indicator hEf_m)
      hw_m (fun h hh => by
        simp only [w_aff, if_pos hh]; change 0 < _; simp [Complex.mul_im]
        exact mul_pos (div_pos (sub_pos.2 hh.2) (sub_pos.2 hxmin)) hz)
    have heq : (fun h => f₀ h z) = fun h => if h ∈ E_final then
        (E_final.indicator (fun h' => Function.invFunOn (ConformalImage.mapOut (B_of h')) (H \ B_of h') (w_aff h')) h)
      else z := funext fun h => by by_cases hh : h ∈ E_final <;> simp [f₀, w_aff, hh]
    rw [heq]; exact Measurable.ite hEf_m h1 measurable_const
  let E_tip_m : Set HField := E_final ∩
    (⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, {h | N ≤ n → ‖f₀ h ((x_min : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I) - zTipL h‖ < 1 / ((k : ℝ) + 1)}) ∩
    (⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, {h | N ≤ n → ‖f₀ h ((x_max : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I) - zTipR h‖ < 1 / ((k : ℝ) + 1)})
  have hEtip_m : MeasurableSet E_tip_m := by
    have hpt_m : ∀ (x₀ : ℝ) (z_tip : HField → ℂ), Measurable z_tip →
        MeasurableSet (⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ,
          {h | N ≤ n → ‖f₀ h ((x₀ : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I) - z_tip h‖ < 1 / ((k : ℝ) + 1)}) := fun x₀ z_tip hm =>
      MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => by
        by_cases hNn : N ≤ n
        · simp only [hNn, forall_true_left]
          exact measurableSet_lt ((hf₀_m_H _ (by change 0 < _; simp; positivity)).sub hm).norm measurable_const
        · simp [hNn]
    exact (hEf_m.inter (hpt_m x_min zTipL hzTipL_m)).inter (hpt_m x_max zTipR hzTipR_m)
  -- 7. Build measurable `E_cor_m ⊆ E_tip_m` enforcing `(D_L0, D_R0)` disk separation and
  -- exposed-bank bare-mean limits on BOTH collars, and prove fiber-agreement on `F ⁻¹' S_good`!
  have hdisk_disj_m : ∀ (S_fn : HField → Stage) (s_cut : ℝ≥0) (D : SepDisk),
      Measurable S_fn →
      MeasurableSet (⋃ n : ℕ, ⋂ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (s_cut : ℝ)},
        {h | (D.rad : ℝ) + 1 / ((n : ℝ) + 1) < dist ((S_fn h).η (q.1 : ℝ).toNNReal) D.center}) := fun S_fn s_cut D hSm =>
    MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
      measurableSet_lt measurable_const (((PathMeasurable.measurable_eta_at _).comp hSm).dist measurable_const)
  let E_disk_m : Set HField :=
    {h | zTipL h ∈ Metric.ball D_L0.center ((D_L0.rad : ℝ) / 4)} ∩
    {h | zTipR h ∈ Metric.ball D_R0.center ((D_R0.rad : ℝ) / 4)} ∩
    (⋃ n : ℕ, ⋂ q : Q_sR, {h | (D_L0.rad : ℝ) + 1 / ((n : ℝ) + 1) < dist ((S_R h).η (q.1 : ℝ).toNNReal) D_L0.center}) ∩
    (⋃ n : ℕ, ⋂ q : Q_sL, {h | (D_R0.rad : ℝ) + 1 / ((n : ℝ) + 1) < dist ((S_L h).η (q.1 : ℝ).toNNReal) D_R0.center})
  have hEdisk_m : MeasurableSet E_disk_m :=
    (((hzTipL_m Metric.isOpen_ball.measurableSet).inter (hzTipR_m Metric.isOpen_ball.measurableSet)).inter
      (hdisk_disj_m S_R s_R D_L0 hSR_m)).inter (hdisk_disj_m S_L s_L D_R0 hSL_m)
  have hdisk_iff : ∀ h ∈ G_full, h ∈ E_disk_m ↔
      (S_L h).η s_L ∈ Metric.ball D_L0.center ((D_L0.rad : ℝ) / 4) ∧
      (S_R h).η s_R ∈ Metric.ball D_R0.center ((D_R0.rad : ℝ) / 4) ∧
      Disjoint ((S_R h).track s_R) D_L0.cball ∧ Disjoint ((S_L h).track s_L) D_R0.cball := fun h hGf => by
    have hp := hGf_prop h hGf
    have hdisj_iff : ∀ (a : Stage) (ha : Continuous a.η) (s : ℝ≥0) (D : SepDisk),
        (∃ n : ℕ, ∀ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (s : ℝ)},
          (D.rad : ℝ) + 1 / ((n : ℝ) + 1) < dist (a.η (q.1 : ℝ).toNNReal) D.center) ↔
        Disjoint (a.track s) D.cball := fun a ha s D => by
      constructor
      · rintro ⟨n, hq⟩; refine Set.disjoint_left.2 fun _ ⟨t, ht, rfl⟩ hD => ?_
        obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.1 (ha.continuousAt (x := t)) (1 / (2 * ((n : ℝ) + 1))) (by positivity)
        have hex_q : ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (s : ℝ) ∧ |(q : ℝ) - (t : ℝ)| < δ := by
          rcases eq_or_lt_of_le ht.1 with h0 | hpos
          · exact ⟨0, by simp, s.coe_nonneg, by rw [← h0]; simp [hδ]⟩
          · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((t : ℝ) - δ) < (t : ℝ) from max_lt hpos (by linarith))
            exact ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans ht.2, abs_lt.2 ⟨by linarith [le_max_right 0 ((t : ℝ) - δ)], by linarith⟩⟩
        obtain ⟨q, hq0, hqs, hqd⟩ := hex_q
        have h1 := hq ⟨q, hq0, hqs⟩
        have h2 := hδs (show dist (q : ℝ).toNNReal t < δ by rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0]; exact hqd)
        have h3 : dist (a.η t) D.center ≤ (D.rad : ℝ) := Metric.mem_closedBall.1 hD
        linarith [dist_triangle (a.η (q : ℝ).toNNReal) (a.η t) D.center]
      · intro hdisj
        have hcpt : IsCompact (a.track s) := isCompact_Icc.image ha
        have hne : (a.track s).Nonempty := ⟨a.η 0, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩
        obtain ⟨w₀, hw₀, hmin⟩ := hcpt.exists_isMinOn hne (continuous_id.dist continuous_const).continuousOn
        have hgt : (D.rad : ℝ) < dist w₀ D.center := not_le.1 fun hle => Set.disjoint_left.1 hdisj hw₀ (Metric.mem_closedBall.2 hle)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hgt)
        refine ⟨n, fun q => lt_of_lt_of_le (by linarith) (hmin ⟨(q.1 : ℝ).toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 q.2.2⟩, rfl⟩)⟩
    simp only [E_disk_m, mem_inter_iff, mem_setOf_eq, mem_iUnion, mem_iInter]
    rw [hdisj_iff (S_R h) hp.2.2.2.2.2.2.2.1.1.1 s_R D_L0, hdisj_iff (S_L h) hp.1.1.1 s_L D_R0]
    tauto
  -- Measurability of `h ↦ hvalue (M_u h) (f₀ h z)`, `h ↦ mapOut A_Lh (f₀ h z) - (S_L h).W s_L`, and `canonDerivLog` on `E_final`!
  have hval_Mu_m : ∀ z ∈ H, Measurable (E_final.indicator fun h => hvalue (M_u h) (f₀ h z)) := fun z hz => by
    let pickB (n : ℕ) (h : HField) : ℕ :=
      if hx : ∃ k : ℕ, ratBallClosed k ⊆ points (A_u h) ∧ ‖(ratBallEnum k).1 - f₀ h z‖ < 1 / ((n : ℝ) + 1) then Nat.find hx else 0
    have hBL_m : ∀ k : ℕ, MeasurableSet {h | ratBallClosed k ⊆ points (A_u h)} := fun k =>
      hAu_m (measurableSet_compact_subset_points (isCompact_closedBall _ _))
    have hcond_m : ∀ n k : ℕ, MeasurableSet {h | ratBallClosed k ⊆ points (A_u h) ∧ ‖(ratBallEnum k).1 - f₀ h z‖ < 1 / ((n : ℝ) + 1)} := fun n k =>
      (hBL_m k).inter (measurableSet_lt (measurable_const.sub (hf₀_m_H z hz)).norm measurable_const)
    have hpick_m : ∀ n : ℕ, Measurable (pickB n) := fun n => measurable_to_countable fun k => by
      by_cases hk0 : k = 0
      · subst hk0
        have heq : pickB n ⁻¹' {0} = {h | ratBallClosed 0 ⊆ points (A_u h) ∧ ‖(ratBallEnum 0).1 - f₀ h z‖ < 1 / ((n : ℝ) + 1)} ∪
            (⋃ j : ℕ, {h | ratBallClosed j ⊆ points (A_u h) ∧ ‖(ratBallEnum j).1 - f₀ h z‖ < 1 / ((n : ℝ) + 1)})ᶜ := by
          ext h; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion, pickB]
          by_cases hx : ∃ j, ratBallClosed j ⊆ points (A_u h) ∧ ‖(ratBallEnum j).1 - f₀ h z‖ < 1 / ((n : ℝ) + 1)
          · simp only [dif_pos hx, Nat.find_eq_zero, not_true_eq_false, or_false]; rfl
          · simp [hx]
        rw [heq]; exact (hcond_m n 0).union (MeasurableSet.iUnion (hcond_m n)).compl
      · have heq : pickB n ⁻¹' {k} = {h | ratBallClosed k ⊆ points (A_u h) ∧ ‖(ratBallEnum k).1 - f₀ h z‖ < 1 / ((n : ℝ) + 1)} ∩
            ⋂ j < k, {h | ratBallClosed j ⊆ points (A_u h) ∧ ‖(ratBallEnum j).1 - f₀ h z‖ < 1 / ((n : ℝ) + 1)}ᶜ := by
          ext h; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff, pickB]
          by_cases hx : ∃ j, ratBallClosed j ⊆ points (A_u h) ∧ ‖(ratBallEnum j).1 - f₀ h z‖ < 1 / ((n : ℝ) + 1)
          · rw [dif_pos hx, Nat.find_eq_iff]; rfl
          · simp only [dif_neg hx, Ne.symm hk0, false_iff, not_and]; intro h1; exact (hx ⟨k, h1⟩).elim
        rw [heq]; exact (hcond_m n k).inter (MeasurableSet.biInter (to_countable _) fun j _ => (hcond_m n j).compl)
    let approx : ℕ → HField → ℝ := fun n h => E_final.indicator (fun h' => M_u h' (ratBumpH (pickB n h'))) h
    have happ_m : ∀ n, Measurable (approx n) := fun n => by
      refine Measurable.indicator ?_ hEf_m
      intro B hB
      have heq : (fun h => M_u h (ratBumpH (pickB n h))) ⁻¹' B =
          ⋃ k : ℕ, (pickB n ⁻¹' {k}) ∩ ((fun h => M_u h (ratBumpH k)) ⁻¹' B) := by
        ext h; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
        exact ⟨fun hh => ⟨pickB n h, rfl, hh⟩, fun ⟨k, hk, hh⟩ => hk ▸ hh⟩
      rw [heq]
      exact MeasurableSet.iUnion fun k => (hpick_m n (measurableSet_singleton k)).inter
        (((measurable_distOn_apply (ratBumpH k)).comp hMu_m) hB)
    have hlim_app : ∀ h, Tendsto (fun n => approx n h) atTop (𝓝 (E_final.indicator (fun h' => hvalue (M_u h') (f₀ h' z)) h)) := fun h => by
      by_cases hh : h ∈ E_final
      · simp only [approx, indicator_of_mem hh]
        have hGf : h ∈ G_full := hh.1.2.1.1.1.1.1.1
        have hp := hGf_prop h hGf
        have hfD := (hf₀_props h hh).2.2.1.mapsTo hz
        have hfAu : f₀ h z ∈ points (A_u h) := by
          rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨hfD.1, fun hm => hfD.2 (Restart.subset_fillH hm)⟩
        have hcont : ContinuousAt (hvalue (M_u h)) (f₀ h z) :=
          (N25_2.continuousOn_of_harmonic hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).continuousAt ((A_u h).isOpen.mem_nhds hfAu)
        obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (A_u h).isOpen (f₀ h z) hfAu
        have hex_n : ∀ n, ∃ k : ℕ, ratBallClosed k ⊆ points (A_u h) ∧ ‖(ratBallEnum k).1 - f₀ h z‖ < 1 / ((n : ℝ) + 1) := fun n => by
          obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show (f₀ h z).re - min (ρ / 8) (1 / (4 * ((n : ℝ) + 1))) < (f₀ h z).re by linarith [lt_min (by positivity : 0 < ρ / 8) (by positivity : 0 < 1 / (4 * ((n : ℝ) + 1)))])
          obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show (f₀ h z).im - min (ρ / 8) (1 / (4 * ((n : ℝ) + 1))) < (f₀ h z).im by linarith [lt_min (by positivity : 0 < ρ / 8) (by positivity : 0 < 1 / (4 * ((n : ℝ) + 1)))])
          obtain ⟨r, hra, hrb⟩ := exists_rat_btwn (show (0 : ℝ) < min (ρ / 4) (1 / (4 * ((n : ℝ) + 1))) by positivity)
          have hr_pos : (0 : ℚ) < r := by exact_mod_cast hra
          obtain ⟨k, hk⟩ := ratBallEnum_surj ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I, ⟨r, hr_pos⟩)
          refine ⟨k, fun w hw => hρsub (Metric.mem_ball.2 ?_), ?_⟩
          · have h1 : dist w (ratBallEnum k).1 ≤ (ratBallEnum k).2 := Metric.mem_closedBall.1 hw
            have h2 : dist (ratBallEnum k).1 (f₀ h z) < ρ / 2 := by
              rw [hk, dist_eq_norm]
              have hre : |((q₁ : ℝ) - (f₀ h z).re)| < min (ρ / 8) (1 / (4 * ((n : ℝ) + 1))) := abs_lt.2 ⟨by linarith, by linarith⟩
              have him : |((q₂ : ℝ) - (f₀ h z).im)| < min (ρ / 8) (1 / (4 * ((n : ℝ) + 1))) := abs_lt.2 ⟨by linarith, by linarith⟩
              calc ‖((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - f₀ h z‖
                  ≤ |((q₁ : ℝ) - (f₀ h z).re)| + |((q₂ : ℝ) - (f₀ h z).im)| := by
                    have hsub : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - f₀ h z =
                        (((q₁ : ℝ) - (f₀ h z).re : ℝ) : ℂ) + (((q₂ : ℝ) - (f₀ h z).im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
                    rw [hsub]; exact (norm_add_le _ _).trans (by simp)
                _ < ρ / 8 + ρ / 8 := add_lt_add (hre.trans_le (min_le_left _ _)) (him.trans_le (min_le_left _ _))
                _ < ρ / 2 := by linarith
            have hr_lt : ((ratBallEnum k).2 : ℝ) < ρ / 4 := by rw [hk]; exact hrb.trans_le (min_le_left _ _)
            linarith [dist_triangle w (ratBallEnum k).1 (f₀ h z)]
          · rw [hk]
            have hre : |((q₁ : ℝ) - (f₀ h z).re)| < 1 / (4 * ((n : ℝ) + 1)) := (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (min_le_right _ _)
            have him : |((q₂ : ℝ) - (f₀ h z).im)| < 1 / (4 * ((n : ℝ) + 1)) := (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (min_le_right _ _)
            calc ‖((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - f₀ h z‖
                ≤ |((q₁ : ℝ) - (f₀ h z).re)| + |((q₂ : ℝ) - (f₀ h z).im)| := by
                  have hsub : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - f₀ h z =
                      (((q₁ : ℝ) - (f₀ h z).re : ℝ) : ℂ) + (((q₂ : ℝ) - (f₀ h z).im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
                  rw [hsub]; exact (norm_add_le _ _).trans (by simp)
              _ < 1 / (4 * ((n : ℝ) + 1)) + 1 / (4 * ((n : ℝ) + 1)) := add_lt_add hre him
              _ < 1 / ((n : ℝ) + 1) := by ring_nf; positivity
        have hlim_pt : Tendsto (fun n => (ratBallEnum (pickB n h)).1) atTop (𝓝 (f₀ h z)) := by
          rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          refine Filter.eventually_atTop.2 ⟨N, fun n hNn => ?_⟩
          have hs := Nat.find_spec (hex_n n)
          rw [dist_eq_norm, show pickB n h = Nat.find (hex_n n) from dif_pos (hex_n n)]
          exact hs.2.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNn 1)) hN)
        refine (hcont.tendsto.comp hlim_pt).congr fun n => ?_
        have hs := Nat.find_spec (hex_n n)
        have hsub_k : ratBallClosed (pickB n h) ⊆ points (A_u h) := by
          rw [show pickB n h = Nat.find (hex_n n) from dif_pos (hex_n n)]; exact hs.1
        obtain ⟨gM, hgM, hgMe⟩ := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hvalM : EqOn (hvalue (M_u h)) gM (points (A_u h)) := fun u hu =>
          N26_2.hvalue_eq (A_u h).isOpen (hAu_sub h) ⟨gM, hgM, hgMe⟩ hu
        have hkH : ratBallClosed (pickB n h) ⊆ H := hsub_k.trans (hAu_sub h)
        rw [Function.comp_apply, hgMe (ratBumpH (pickB n h)) ((tsupport_ratBumpH_subset _).trans hsub_k),
          hvalM (hsub_k (Metric.mem_closedBall_self (ratBallEnum_rad_pos _).le))]
        simp only [ratBumpH, dif_pos hkH]
        exact (LQGMetric.HarmLoc.integral_mul_unitBump hgM hsub_k (ratBallEnum_rad_pos _)).symm
      · simp only [approx, indicator_of_notMem hh]; exact tendsto_const_nhds
    exact measurable_of_tendsto_metrizable happ_m (tendsto_pi_nhds.2 hlim_app)
  -- Measurability of single-slit `mapOut (fillH (track s)) (f₀ h z) - W s` and `canonDerivLog` via `gridPt` + `measurable_vertRay_derivArg`!
  have hsingle_map_m : ∀ (f_safe : HField → ℝ≥0 → ℂ) (S_fn : HField → Stage) (s_cut : ℝ≥0)
      (hfs_c : ∀ h, Continuous (f_safe h) ∧ f_safe h 0 = 0)
      (hfs_m : ∀ t, Measurable fun h => f_safe h t)
      (hfs_eq : ∀ h ∈ G_full, ∀ t, f_safe h t = (S_fn h).η t)
      (hS_m : Measurable S_fn)
      (hS_subB : ∀ h ∈ G_full, Restart.fillH ((S_fn h).track s_cut) ⊆ B_of h)
      (hS_hull : ∀ h ∈ G_full, ConformalImage.IsHPHull (Restart.fillH ((S_fn h).track s_cut))),
      (∀ z ∈ H, Measurable (E_final.indicator fun h =>
        ConformalImage.mapOut (Restart.fillH ((S_fn h).track s_cut)) (f₀ h z) - ((S_fn h).W s_cut : ℂ))) ∧
      (∀ z ∈ H, Measurable (E_final.indicator fun h =>
        (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_fn h).track s_cut)) (f₀ h z)).im)) := by
    intro f_safe S_fn s_cut hfs_c hfs_m hfs_eq hS_m hS_subB hS_hull
    let K_s : HField → Set ℂ := fun h => f_safe h '' Icc 0 s_cut
    let A_s : HField → Set ℂ := fun h => Restart.fillH (K_s h)
    have hAs_eq : ∀ h ∈ G_full, A_s h = Restart.fillH ((S_fn h).track s_cut) := fun h hh => by
      congr 1; ext z; simp only [K_s, Stage.track, mem_image]
      exact ⟨fun ⟨t, ht, he⟩ => ⟨t, ht, (hfs_eq h hh t) ▸ he⟩, fun ⟨t, ht, he⟩ => ⟨t, ht, (hfs_eq h hh t).symm ▸ he⟩⟩
    have hKs_dyad : Restart.IsDyadicHitMeasurable K_s := fun n k_idx => by
      let Q := Restart.dyadicSquare n k_idx
      have heq : {h | (Q ∩ K_s h).Nonempty} = univ ∩ {h | ∃ t ≤ s_cut, f_safe h t ∈ Q} := by
        ext h; simp only [mem_setOf_eq, mem_inter_iff, mem_univ, true_and, K_s]
        exact ⟨fun ⟨_, hzQ, t, ht, rfl⟩ => ⟨t, ht.2, hzQ⟩, fun ⟨t, ht, htQ⟩ => ⟨_, htQ, t, ⟨zero_le, ht⟩, rfl⟩⟩
      rw [heq]
      exact Restart.measurableSet_inter_exists_mem MeasurableSet.univ hfs_m measurable_const
        (fun h _ => (hfs_c h).1.continuousOn) (Restart.isClosed_dyadicSquare n k_idx) (Restart.dyadicSquare_nonempty n k_idx)
    have hKs_comp : ∀ h, IsCompact (K_s h) := fun h => isCompact_Icc.image (hfs_c h).1
    have hKs_prec : ∀ h, IsPreconnected (K_s h ∪ Restart.lowerHalf) := fun h =>
      (isPreconnected_Icc.image _ (hfs_c h).1.continuousOn).union'
        ⟨0, ⟨0, ⟨le_rfl, zero_le⟩, (hfs_c h).2⟩, by change (0 : ℂ).im ≤ 0; simp⟩ (convex_halfSpace_im_le 0).isPreconnected
    have hmo_pt_m : ∀ w : ℂ, Measurable ({h | w ∈ H \ A_s h}.indicator fun h => ConformalImage.mapOut (A_s h) w) :=
      Restart.measurable_indicator_mapOut hKs_dyad hKs_comp hKs_prec
    let gridIdx : ℕ → ℂ → ℤ × ℤ := fun n w => (⌊w.re * (2 : ℝ) ^ n⌋, ⌊w.im * (2 : ℝ) ^ n⌋)
    let gridPt : ℕ → ℤ × ℤ → ℂ := fun n p => ((p.1 : ℝ) / (2 : ℝ) ^ n : ℂ) + ((p.2 : ℝ) / (2 : ℝ) ^ n : ℂ) * Complex.I
    have hW_m : Measurable fun h => ((S_fn h).W s_cut : ℂ) :=
      Complex.continuous_ofReal.measurable.comp ((StageLaw.measurable_W_at s_cut).comp hS_m)
    have hτ_m : ∀ z ∈ H, Measurable (E_final.indicator fun h =>
        ConformalImage.mapOut (Restart.fillH ((S_fn h).track s_cut)) (f₀ h z) - ((S_fn h).W s_cut : ℂ)) := fun z hz => by
      let approx : ℕ → HField → ℂ := fun n h => E_final.indicator (fun h' =>
        ({h'' | gridPt n (gridIdx n (f₀ h' z)) ∈ H \ A_s h''}.indicator
          (fun h'' => ConformalImage.mapOut (A_s h'') (gridPt n (gridIdx n (f₀ h' z)))) h') - ((S_fn h').W s_cut : ℂ)) h
      have hidx_m : ∀ n, Measurable fun h => gridIdx n (f₀ h z) := fun n =>
        (Int.measurable_floor.comp ((Complex.continuous_re.measurable.comp (hf₀_m_H z hz)).mul_const _)).prodMk
          (Int.measurable_floor.comp ((Complex.continuous_im.measurable.comp (hf₀_m_H z hz)).mul_const _))
      have happ_m : ∀ n, Measurable (approx n) := fun n => by
        refine Measurable.indicator (Measurable.sub ?_ hW_m) hEf_m
        intro B hB
        have heq : (fun h' => ({h'' | gridPt n (gridIdx n (f₀ h' z)) ∈ H \ A_s h''}.indicator
            (fun h'' => ConformalImage.mapOut (A_s h'') (gridPt n (gridIdx n (f₀ h' z)))) h')) ⁻¹' B =
            ⋃ p : ℤ × ℤ, ((fun h' => gridIdx n (f₀ h' z)) ⁻¹' {p}) ∩
              (({h'' | gridPt n p ∈ H \ A_s h''}.indicator fun h'' => ConformalImage.mapOut (A_s h'') (gridPt n p)) ⁻¹' B) := by
          ext h'; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
          exact ⟨fun hh => ⟨gridIdx n (f₀ h' z), rfl, hh⟩, fun ⟨p, hp, hh⟩ => hp ▸ hh⟩
        rw [heq]
        exact MeasurableSet.iUnion fun p => (hidx_m n (measurableSet_singleton p)).inter (hmo_pt_m (gridPt n p) hB)
      have hlim : ∀ h, Tendsto (fun n => approx n h) atTop (𝓝 (E_final.indicator (fun h' =>
          ConformalImage.mapOut (Restart.fillH ((S_fn h').track s_cut)) (f₀ h' z) - ((S_fn h').W s_cut : ℂ)) h)) := fun h => by
        by_cases hh : h ∈ E_final
        · simp only [approx, indicator_of_mem hh]
          have hGf : h ∈ G_full := hh.1.2.1.1.1.1.1.1
          have hfD := (hf₀_props h hh).2.2.1.mapsTo hz
          have hfA : f₀ h z ∈ H \ A_s h := by rw [hAs_eq h hGf]; exact ⟨hfD.1, fun hm => hfD.2 (hS_subB h hGf hm)⟩
          have hA_hull := hS_hull h hGf
          have hopen : IsOpen (H \ A_s h) := by rw [hAs_eq h hGf]; exact hA_hull.isOpen
          have hcont : ContinuousAt (ConformalImage.mapOut (A_s h)) (f₀ h z) := by
            rw [hAs_eq h hGf]; exact (ConformalImage.isMapOut_mapOut hA_hull).1.1.continuousOn.continuousAt
              (hA_hull.isOpen.mem_nhds (by rwa [← hAs_eq h hGf]))
          have hgrid_tend : Tendsto (fun n => gridPt n (gridIdx n (f₀ h z))) atTop (𝓝 (f₀ h z)) := by
            rw [Metric.tendsto_nhds]; intro ε hε
            obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
            refine Filter.eventually_atTop.2 ⟨N, fun n hNn => ?_⟩
            have h1 : |(gridPt n (gridIdx n (f₀ h z))).re - (f₀ h z).re| ≤ (1 / 2 : ℝ) ^ n := by
              have hfl := Int.floor_le ((f₀ h z).re * (2 : ℝ) ^ n)
              have hlt := Int.lt_floor_add_one ((f₀ h z).re * (2 : ℝ) ^ n)
              simp only [gridPt, gridIdx, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
                Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, one_div, inv_pow]
              rw [abs_le]; constructor
              · have := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).2 (by linarith : (f₀ h z).re * (2 : ℝ) ^ n - 1 ≤ (⌊(f₀ h z).re * (2 : ℝ) ^ n⌋ : ℝ))
                field_simp at this ⊢; linarith
              · have := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).2 hfl
                field_simp at this ⊢; linarith
            have h2 : |(gridPt n (gridIdx n (f₀ h z))).im - (f₀ h z).im| ≤ (1 / 2 : ℝ) ^ n := by
              have hfl := Int.floor_le ((f₀ h z).im * (2 : ℝ) ^ n)
              have hlt := Int.lt_floor_add_one ((f₀ h z).im * (2 : ℝ) ^ n)
              simp only [gridPt, gridIdx, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
                Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero, one_div, inv_pow]
              rw [abs_le]; constructor
              · have := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).2 (by linarith : (f₀ h z).im * (2 : ℝ) ^ n - 1 ≤ (⌊(f₀ h z).im * (2 : ℝ) ^ n⌋ : ℝ))
                field_simp at this ⊢; linarith
              · have := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).2 hfl
                field_simp at this ⊢; linarith
            have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by positivity) (by norm_num) hNn
            rw [dist_eq_norm]
            have hsub : gridPt n (gridIdx n (f₀ h z)) - f₀ h z =
                (((gridPt n (gridIdx n (f₀ h z))).re - (f₀ h z).re : ℝ) : ℂ) +
                  (((gridPt n (gridIdx n (f₀ h z))).im - (f₀ h z).im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
            rw [hsub]
            calc ‖(((gridPt n (gridIdx n (f₀ h z))).re - (f₀ h z).re : ℝ) : ℂ) +
                    (((gridPt n (gridIdx n (f₀ h z))).im - (f₀ h z).im : ℝ) : ℂ) * Complex.I‖
                ≤ |(gridPt n (gridIdx n (f₀ h z))).re - (f₀ h z).re| + |(gridPt n (gridIdx n (f₀ h z))).im - (f₀ h z).im| :=
                  (norm_add_le _ _).trans (by simp)
              _ ≤ (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n := add_le_add h1 h2
              _ < ε := by linarith
          refine ((hcont.tendsto.comp hgrid_tend).sub_const _).congr' ?_
          filter_upwards [hgrid_tend (hopen.mem_nhds hfA)] with n hn
          simp only [Function.comp_apply, indicator_of_mem hn, hAs_eq h hGf]
        · simp only [approx, indicator_of_notMem hh]; exact tendsto_const_nhds
      exact measurable_of_tendsto_metrizable happ_m (tendsto_pi_nhds.2 hlim)
    refine ⟨hτ_m, fun z hz => ?_⟩
    -- Use `measurable_vertRay_derivArg` on `τ_h(w) = mapOut A_s (f₀ h w) - W s_cut` (whose lift is `a₀ h w + Im(canonDerivLog A_s (f₀ h w))`)!
    have hθ_m : Measurable (E_final.indicator fun h =>
        a₀ h z + (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_fn h).track s_cut)) (f₀ h z)).im) := by
      refine measurable_vertRay_derivArg hEf_m hτ_m ?_ ?_ ?_ ?_ hz
      · intro h hh
        have hGf : h ∈ G_full := hh.1.2.1.1.1.1.1.1
        exact ((ConformalImage.isMapOut_mapOut (hS_hull h hGf)).1.1.comp (hf₀_props h hh).1
          fun w hw => ⟨((hf₀_props h hh).2.2.1.mapsTo hw).1, fun hm => ((hf₀_props h hh).2.2.1.mapsTo hw).2 (hS_subB h hGf hm)⟩).sub
          (differentiableOn_const _)
      · intro h hh
        have hGf : h ∈ G_full := hh.1.2.1.1.1.1.1.1
        exact (hf₀_props h hh).2.2.2.1.1.add (Complex.continuous_im.comp_continuousOn
          ((RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog (hS_hull h hGf)).1.1.continuousOn.comp
            (hf₀_props h hh).1.continuousOn fun w hw => ⟨((hf₀_props h hh).2.2.1.mapsTo hw).1, fun hm => ((hf₀_props h hh).2.2.1.mapsTo hw).2 (hS_subB h hGf hm)⟩))
      · intro h hh w hw
        have hGf : h ∈ G_full := hh.1.2.1.1.1.1.1.1
        have hA_hull := hS_hull h hGf
        have hlogA := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hA_hull
        have hwD := (hf₀_props h hh).2.2.1.mapsTo hw
        have hwA : f₀ h w ∈ H \ Restart.fillH ((S_fn h).track s_cut) := ⟨hwD.1, fun hm => hwD.2 (hS_subB h hGf hm)⟩
        have hd_comp : deriv (fun u => ConformalImage.mapOut (Restart.fillH ((S_fn h).track s_cut)) (f₀ h u) - ((S_fn h).W s_cut : ℂ)) w =
            deriv (ConformalImage.mapOut (Restart.fillH ((S_fn h).track s_cut))) (f₀ h w) * deriv (f₀ h) w := by
          have hd1 := ((ConformalImage.isMapOut_mapOut hA_hull).1.1.differentiableAt (hA_hull.isOpen.mem_nhds hwA)).hasDerivAt
          have hd2 := ((hf₀_props h hh).1.differentiableAt (N1_1.isOpen_H.mem_nhds hw)).hasDerivAt
          exact ((hd1.comp w hd2).sub_const _).deriv
        rw [hd_comp]
        have h1 := (hf₀_props h hh).2.2.2.1.2 w hw
        have h2 := hlogA.1.2 (f₀ h w) hwA
        refine ⟨mul_ne_zero (h2 ▸ Complex.exp_ne_zero _) h1.1, ?_⟩
        rw [norm_mul, Complex.ofReal_add, cis_add]
        have he := RLC.G8Det.Late.exp_eq_norm_mul_exp_im (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_fn h).track s_cut)) (f₀ h w))
        rw [h2] at he
        calc deriv (ConformalImage.mapOut (Restart.fillH ((S_fn h).track s_cut))) (f₀ h w) * deriv (f₀ h) w
            = (‖deriv (ConformalImage.mapOut (Restart.fillH ((S_fn h).track s_cut))) (f₀ h w)‖ : ℂ) *
                cis (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_fn h).track s_cut)) (f₀ h w)).im *
                ((‖deriv (f₀ h) w‖ : ℂ) * cis (a₀ h w)) := by rw [← h1.2]; congr 1; simpa [cis, mul_comm] using he
          _ = (‖deriv (ConformalImage.mapOut (Restart.fillH ((S_fn h).track s_cut))) (f₀ h w)‖ * ‖deriv (f₀ h) w‖ : ℝ) *
                (cis (a₀ h w) * cis (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_fn h).track s_cut)) (f₀ h w)).im) := by
              push_cast; ring
      · intro h hh w hw
        have hGf : h ∈ G_full := hh.1.2.1.1.1.1.1.1
        have hA_hull := hS_hull h hGf
        have hlogA := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hA_hull
        have hlim1 := (hf₀_props h hh).2.2.2.2 w hw
        have hB_hull := hB_hull_Gf h hGf
        obtain ⟨MB, hMB⟩ := (ConformalImage.isMapOut_mapOut hB_hull).exists_norm_sub_le hB_hull
        let a_aff := (uR_of h - uL_of h) / (x_max - x_min)
        let b_aff := uL_of h - a_aff * x_min
        have ha_pos : 0 < a_aff := div_pos (sub_pos.2 hh.2) (sub_pos.2 hxmin)
        have hnorm_inf : Tendsto (fun m : ℕ => ‖f₀ h (w + ((m + 1 : ℝ) : ℂ) * Complex.I)‖) atTop atTop := by
          refine tendsto_atTop_mono' atTop (Eventually.of_forall fun m => ?_)
            (tendsto_atTop_add_const_right atTop (a_aff * w.im - MB)
              (Tendsto.const_mul_atTop ha_pos (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
          have hwm : w + ((m + 1 : ℝ) : ℂ) * Complex.I ∈ H := by change 0 < _; simp; linarith [hw]
          have h1 := hMB _ ((hf₀_props h hh).2.2.1.mapsTo hwm)
          have hmo : ConformalImage.mapOut (B_of h) (f₀ h (w + ((m + 1 : ℝ) : ℂ) * Complex.I)) =
              (a_aff : ℂ) * (w + ((m + 1 : ℝ) : ℂ) * Complex.I) + (b_aff : ℂ) := by
            simp only [f₀, if_pos hh]
            exact (ConformalImage.isMapOut_mapOut hB_hull).1.2.rightInvOn_invFunOn
              (by change 0 < _; simp [Complex.mul_im]; exact mul_pos ha_pos hwm)
          rw [hmo] at h1
          have h2 := Complex.abs_im_le_norm ((a_aff : ℂ) * (w + ((m + 1 : ℝ) : ℂ) * Complex.I) + (b_aff : ℂ))
          have h3 : ((a_aff : ℂ) * (w + ((m + 1 : ℝ) : ℂ) * Complex.I) + (b_aff : ℂ)).im = a_aff * (w.im + ((m : ℝ) + 1)) := by
            simp [Complex.mul_im]; ring
          rw [h3, abs_of_pos (mul_pos ha_pos (by linarith [hw]))] at h2
          linarith [norm_sub_norm_le ((a_aff : ℂ) * (w + ((m + 1 : ℝ) : ℂ) * Complex.I) + (b_aff : ℂ)) (f₀ h (w + ((m + 1 : ℝ) : ℂ) * Complex.I))]
        have hfilt : Tendsto (fun m : ℕ => f₀ h (w + ((m + 1 : ℝ) : ℂ) * Complex.I)) atTop
            (comap norm atTop ⊓ 𝓟 (H \ Restart.fillH ((S_fn h).track s_cut))) :=
          tendsto_inf.2 ⟨tendsto_comap_iff.2 hnorm_inf, tendsto_principal.2 (Eventually.of_forall fun m => by
            have hD := (hf₀_props h hh).2.2.1.mapsTo (by change 0 < _; simp; linarith [hw])
            exact ⟨hD.1, fun hm => hD.2 (hS_subB h hGf hm)⟩)⟩
        have hlim2 := (Complex.continuous_im.tendsto 0).comp (hlogA.2.comp hfilt)
        simpa using hlim1.add hlim2
    have ha₀_z : Measurable (E_final.indicator fun h => a₀ h z) := by
      have h1 := measurable_vertRay_derivArg hEf_m (fun w hw => (hf₀_m_H w hw).indicator hEf_m)
        (fun h hh => (hf₀_props h hh).1) (fun h hh => (hf₀_props h hh).2.2.2.1.1)
        (fun h hh w hw => (hf₀_props h hh).2.2.2.1.2 w hw) (fun h hh w hw => (hf₀_props h hh).2.2.2.2 w hw) hz
      exact h1
    have heq : (E_final.indicator fun h => (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_fn h).track s_cut)) (f₀ h z)).im) =
        fun h => (E_final.indicator (fun h' => a₀ h' z + (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_fn h').track s_cut)) (f₀ h' z)).im) h) -
          (E_final.indicator (fun h' => a₀ h' z) h) := funext fun h => by by_cases hh : h ∈ E_final <;> simp [hh]
    rw [heq]; exact hθ_m.sub ha₀_z
  have hL_meas := hsingle_map_m fL_safe S_L s_L hfL_c hfL_m (fun h hh _ => if_pos hh) hSL_m
    (fun h _ => Restart.fillH_mono fun _ hw => Or.inl hw)
    (fun h hh => N29_3.isHPHull (hGf_prop h hh).1.1.1 (by have := (hGf_prop h hh).1.1.2.1; rwa [(hGf_prop h hh).2.2.1] at this) s_L)
  have hR_meas := hsingle_map_m fR_safe S_R s_R hfR_c hfR_m (fun h hh _ => if_pos hh) hSR_m
    (fun h _ => Restart.fillH_mono fun _ hw => Or.inr hw)
    (fun h hh => N29_3.isHPHull (hGf_prop h hh).2.2.2.2.2.2.2.1.1.1 (by have := (hGf_prop h hh).2.2.2.2.2.2.2.1.1.2.1; rwa [(hGf_prop h hh).2.2.2.2.2.2.2.2.2.1] at this) s_R)
  have hbare_cont : ContinuousOn (Word.bare.mean k) H := fun z hz => ((N4_1.mean_spec' k Word.bare).1 z hz).1.continuousAt.continuousWithinAt
  have hbare_m_H : ∀ (τ : HField → ℂ), Measurable τ → (∀ h ∈ E_final, τ h ∈ H) →
      Measurable (E_final.indicator fun h => Word.bare.mean k (τ h)) := fun τ hτm hτH => by
    have hm : Measurable (H.indicator (Word.bare.mean k)) := hbare_cont.measurable_indicator N1_1.isOpen_H.measurableSet
    have heq : E_final.indicator (fun h => Word.bare.mean k (τ h)) =
        E_final.indicator (fun h => H.indicator (Word.bare.mean k) (τ h)) := funext fun h => by
      by_cases hh : h ∈ E_final; · simp [hh, hτH h hh]; · simp [hh]
    rw [heq]; exact (hm.comp hτm).indicator hEf_m
  let StripOf (x₀ : ℝ) (m N : ℕ) : Set ℕ :=
    {idx | x₀ - δ_col + 1 / ((m : ℝ) + 1) < (denseHPt idx).re ∧
      (denseHPt idx).re < x₀ + δ_col - 1 / ((m : ℝ) + 1) ∧
      (denseHPt idx).im < 1 / ((N : ℝ) + 1)}
  let E_limL_bare : Set HField :=
    ⋂ m : ℕ, ⋃ N : ℕ, ⋂ idx ∈ StripOf x_min m N,
      {h | |E_final.indicator (fun h' => hvalue (M_u h') (f₀ h' (denseHPt idx))) h +
            chi k * E_final.indicator (fun h' => (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_L h').track s_L)) (f₀ h' (denseHPt idx))).im) h -
            E_final.indicator (fun h' => Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_L h').track s_L)) (f₀ h' (denseHPt idx)) - ((S_L h').W s_L : ℂ))) h| <
            1 / ((m : ℝ) + 1) ∧
          f₀ h (denseHPt idx) ∈ Metric.ball D_L0.center ((D_L0.rad : ℝ) * 3 / 4)}
  let E_limR_bare : Set HField :=
    ⋂ m : ℕ, ⋃ N : ℕ, ⋂ idx ∈ StripOf x_max m N,
      {h | |E_final.indicator (fun h' => hvalue (M_u h') (f₀ h' (denseHPt idx))) h - d +
            chi k * E_final.indicator (fun h' => (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_R h').track s_R)) (f₀ h' (denseHPt idx))).im) h -
            E_final.indicator (fun h' => Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_R h').track s_R)) (f₀ h' (denseHPt idx)) - ((S_R h').W s_R : ℂ))) h| <
            1 / ((m : ℝ) + 1) ∧
          f₀ h (denseHPt idx) ∈ Metric.ball D_R0.center ((D_R0.rad : ℝ) * 3 / 4)}
  have hElimL_m : MeasurableSet E_limL_bare :=
    MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N => MeasurableSet.biInter (to_countable _) fun idx _ => by
      have hzH : denseHPt idx ∈ H := denseHPt_mem_H idx
      have hτH : ∀ h ∈ E_final, (E_final.indicator (fun h' => ConformalImage.mapOut (Restart.fillH ((S_L h').track s_L)) (f₀ h' (denseHPt idx)) - ((S_L h').W s_L : ℂ)) h) ∈ H := fun h hh => by
        rw [indicator_of_mem hh]
        have hGf : h ∈ G_full := hh.1.2.1.1.1.1.1.1
        have hA_hull := N29_3.isHPHull (hGf_prop h hGf).1.1.1 (by have := (hGf_prop h hGf).1.1.2.1; rwa [(hGf_prop h hGf).2.2.1] at this) s_L
        have hfD := (hf₀_props h hh).2.2.1.mapsTo hzH
        exact Restart.sub_ofReal_mem_H ((ConformalImage.isMapOut_mapOut hA_hull).1.2.mapsTo ⟨hfD.1, fun hm => hfD.2 (Restart.fillH_mono (fun _ hw => Or.inl hw) hm)⟩) _
      have hbm : Measurable (E_final.indicator fun h' => Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_L h').track s_L)) (f₀ h' (denseHPt idx)) - ((S_L h').W s_L : ℂ))) := by
        have h1 := hbare_m_H _ (hL_meas.1 _ hzH) hτH
        refine h1.congr fun h => ?_; by_cases hh : h ∈ E_final <;> simp [hh]
      exact (measurableSet_lt ((((hval_Mu_m _ hzH).add (measurable_const.mul (hL_meas.2 _ hzH))).sub hbm).abs) measurable_const).inter
        ((hf₀_m_H _ hzH) Metric.isOpen_ball.measurableSet)
  have hElimR_m : MeasurableSet E_limR_bare :=
    MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N => MeasurableSet.biInter (to_countable _) fun idx _ => by
      have hzH : denseHPt idx ∈ H := denseHPt_mem_H idx
      have hτH : ∀ h ∈ E_final, (E_final.indicator (fun h' => ConformalImage.mapOut (Restart.fillH ((S_R h').track s_R)) (f₀ h' (denseHPt idx)) - ((S_R h').W s_R : ℂ)) h) ∈ H := fun h hh => by
        rw [indicator_of_mem hh]
        have hGf : h ∈ G_full := hh.1.2.1.1.1.1.1.1
        have hA_hull := N29_3.isHPHull (hGf_prop h hGf).2.2.2.2.2.2.2.1.1.1 (by have := (hGf_prop h hGf).2.2.2.2.2.2.2.1.1.2.1; rwa [(hGf_prop h hGf).2.2.2.2.2.2.2.2.2.1] at this) s_R
        have hfD := (hf₀_props h hh).2.2.1.mapsTo hzH
        exact Restart.sub_ofReal_mem_H ((ConformalImage.isMapOut_mapOut hA_hull).1.2.mapsTo ⟨hfD.1, fun hm => hfD.2 (Restart.fillH_mono (fun _ hw => Or.inr hw) hm)⟩) _
      have hbm : Measurable (E_final.indicator fun h' => Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_R h').track s_R)) (f₀ h' (denseHPt idx)) - ((S_R h').W s_R : ℂ))) := by
        have h1 := hbare_m_H _ (hR_meas.1 _ hzH) hτH
        refine h1.congr fun h => ?_; by_cases hh : h ∈ E_final <;> simp [hh]
      exact (measurableSet_lt (((((hval_Mu_m _ hzH).sub measurable_const).add (measurable_const.mul (hR_meas.2 _ hzH))).sub hbm).abs) measurable_const).inter
        ((hf₀_m_H _ hzH) Metric.isOpen_ball.measurableSet)
  let E_cor_m : Set HField := E_tip_m ∩ E_disk_m ∩ E_limL_bare ∩ E_limR_bare
  have hEcor_m : MeasurableSet E_cor_m := ((hEtip_m.inter hEdisk_m).inter hElimL_m).inter hElimR_m
  -- Fiber-agreement on `F ⁻¹' S_good` via `no_tip_swap_on_fiber`!
  have h_fiber_ex : ∀ z ∈ S_good, ∃ h' : HField, h' ∈ Ev_q q₀ ∩ G_full ∧ F h' = z := fun z ⟨h', hh', heq⟩ => ⟨h', hh', heq⟩
  let f_of : Window × (ℕ → ℝ) × Window × Window → ℂ → ℂ := fun z =>
    if hz : z ∈ S_good then
      let h' := (h_fiber_ex z hz).choose
      let hw := (h_fiber_ex z hz).choose_spec.1.1.2.2.2.2.2.2.2.2.2.2.2.2
      let u_L := hw.choose; let u_R := hw.choose_spec.choose; let ψ := hw.choose_spec.choose_spec.choose
      let a_aff := (u_R - u_L) / (x_max - x_min); let b_aff := u_L - a_aff * x_min
      fun w => ψ ((a_aff : ℂ) * w + (b_aff : ℂ))
    else id
  let a_of : Window × (ℕ → ℝ) × Window × Window → ℂ → ℝ := fun z =>
    if hz : z ∈ S_good then
      let h' := (h_fiber_ex z hz).choose
      fun w => -(RLC.G8Det.Late.canonDerivLog (B_of h') (f_of z w)).im
    else fun _ => 0
  -- Helper: two good stages with equal `A_i` have equal `track s` and (when tips match) equal `W s`!
  have htrack_eq_of_A : ∀ {a₁ a₂ : Stage} {s : ℝ≥0} {W₁ W₂ : Window},
      a₁.generated → a₁.W 0 = 0 → a₁.life = ⊤ → a₁.path.Simple → halfChord a₁.path → MapsTo a₁.path.run (Ioo 0 1) half →
      a₂.generated → a₂.W 0 = 0 → a₂.life = ⊤ → a₂.path.Simple → halfChord a₂.path → MapsTo a₂.path.run (Ioo 0 1) half →
      points W₁ = H \ (H ∩ a₁.track s) → points W₂ = H \ (H ∩ a₂.track s) → W₁ = W₂ →
      a₁.track s = a₂.track s := by
    intro a₁ a₂ s W₁ W₂ hg1 h01 hl1 hs1 hc1 hi1 hg2 h02 hl2 hs2 hc2 hi2 hW1 hW2 hWeq
    have hH_eq : H ∩ a₁.track s = H ∩ a₂.track s := by
      have hp : H \ (H ∩ a₁.track s) = H \ (H ∩ a₂.track s) := by rw [← hW1, ← hW2, hWeq]
      ext z; constructor
      · rintro ⟨hzH, hm⟩; refine ⟨hzH, by_contra fun hn => ?_⟩
        have : z ∈ H \ (H ∩ a₂.track s) := ⟨hzH, fun h1 => hn h1.2⟩; rw [← hp] at this; exact this.2 ⟨hzH, hm⟩
      · rintro ⟨hzH, hm⟩; refine ⟨hzH, by_contra fun hn => ?_⟩
        have : z ∈ H \ (H ∩ a₁.track s) := ⟨hzH, fun h1 => hn h1.2⟩; rw [hp] at this; exact this.2 ⟨hzH, hm⟩
    have h0_1 : a₁.η 0 = 0 := by have := hg1.1.2.1; rwa [h01] at this
    have h0_2 : a₂.η 0 = 0 := by have := hg2.1.2.1; rwa [h02] at this
    have hint1 : ∀ r ∈ Ioc 0 s, a₁.η r ∈ H := fun r hr => by
      obtain ⟨u, hu, heq⟩ := exists_run_eq_eta_of_pos hg1 h01 hl1 hs1 hc1 hr.1
      have hmem := hi1 hu; rw [heq] at hmem; exact hmem
    have hint2 : ∀ r ∈ Ioc 0 s, a₂.η r ∈ H := fun r hr => by
      obtain ⟨u, hu, heq⟩ := exists_run_eq_eta_of_pos hg2 h02 hl2 hs2 hc2 hr.1
      have hmem := hi2 hu; rw [heq] at hmem; exact hmem
    ext z; constructor
    · rintro ⟨r, hr, rfl⟩
      rcases eq_or_lt_of_le hr.1 with rfl | hpos
      · exact ⟨0, ⟨le_rfl, zero_le⟩, h0_2.trans h0_1.symm⟩
      · exact (hH_eq ▸ ⟨hint1 r ⟨hpos, hr.2⟩, ⟨r, hr, rfl⟩⟩).2
    · rintro ⟨r, hr, rfl⟩
      rcases eq_or_lt_of_le hr.1 with rfl | hpos
      · exact ⟨0, ⟨le_rfl, zero_le⟩, h0_1.trans h0_2.symm⟩
      · exact (hH_eq.symm ▸ ⟨hint2 r ⟨hpos, hr.2⟩, ⟨r, hr, rfl⟩⟩).2
  have hW_eq_of_track_tip : ∀ {a₁ a₂ : Stage} {s : ℝ≥0}, 0 < s →
      a₁.generated → Continuous a₁.W → a₁.W 0 = 0 → a₁.life = ⊤ → a₁.path.Simple →
      a₂.generated → Continuous a₂.W → a₂.W 0 = 0 → a₂.life = ⊤ → a₂.path.Simple →
      a₁.track s = a₂.track s → a₁.η s = a₂.η s → a₁.η s ∈ H → a₁.W s = a₂.W s := by
    intro a₁ a₂ s hs hg1 hW1 h01 hl1 hs1 hg2 hW2 h02 hl2 hs2 htr htip htipH
    obtain ⟨w₀, _, _, _, _, _, hg_lim⟩ := exists_singleSlit_retChart hg1 hW1 h01 hl1 hs1 hs htipH
    have hg_lim2 : Tendsto (ConformalImage.mapOut (Restart.fillH (a₂.track s)))
        (𝓝[QuantumZipper.H \ Restart.fillH (a₂.track s)] (a₂.η s)) (𝓝 (w₀ : ℂ)) := by
      rwa [← htr, ← htip]
    exact (tip_coord_eq_W hg1 hW1 h01 hl1 hg_lim).trans (tip_coord_eq_W hg2 hW2 h02 hl2 hg_lim2).symm
  -- Helper: pointwise continuity + compactness converts `Ev_q` limits into `E_limL_bare` / `E_limR_bare`!
  have hstrip_of_lim : ∀ (x₀ : ℝ) (D : SepDisk) (g_fn : ℂ → ℝ) (f_fn : ℂ → ℂ),
      ContinuousOn g_fn H → ContinuousOn f_fn Hbar →
      (∀ t ∈ Ioo (x₀ - δ_col) (x₀ + δ_col),
        f_fn (t : ℂ) ∈ Metric.ball D.center ((D.rad : ℝ) / 2) ∧ Tendsto g_fn (𝓝[H] (t : ℂ)) (𝓝 0)) →
      ∀ m : ℕ, ∃ N : ℕ, ∀ idx ∈ StripOf x₀ m N,
        |g_fn (denseHPt idx)| < 1 / ((m : ℝ) + 1) ∧ f_fn (denseHPt idx) ∈ Metric.ball D.center ((D.rad : ℝ) * 3 / 4) := by
    intro x₀ D g_fn f_fn _ hf_cont hlim m
    let a := x₀ - δ_col + 1 / ((m : ℝ) + 1)
    let b := x₀ + δ_col - 1 / ((m : ℝ) + 1)
    by_cases hab : a ≤ b
    · have hcov : ∀ t ∈ Icc a b, ∃ r > 0, ∀ z ∈ Metric.ball (t : ℂ) r ∩ H,
          |g_fn z| < 1 / ((m : ℝ) + 1) ∧ f_fn z ∈ Metric.ball D.center ((D.rad : ℝ) * 3 / 4) := fun t ht => by
        have ht_in : t ∈ Ioo (x₀ - δ_col) (x₀ + δ_col) :=
          ⟨lt_of_lt_of_le (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]) ht.1,
           lt_of_le_of_lt ht.2 (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])⟩
        obtain ⟨hf_b, hg_l⟩ := hlim t ht_in
        obtain ⟨r₁, hr₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 hg_l (1 / ((m : ℝ) + 1)) (by positivity)
        have hf_t := (hf_cont (t : ℂ) (by change 0 ≤ ((t : ℂ)).im; simp)).tendsto
        have hopen : Metric.ball D.center ((D.rad : ℝ) * 3 / 4) ∈ 𝓝 (f_fn (t : ℂ)) :=
          Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith [Metric.mem_ball.1 hf_b, dist_nonneg (x := f_fn (t : ℂ)) (y := D.center)]) hf_b)
        obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhdsWithin_iff.1 (hf_t hopen)
        refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z ⟨hzb, hzH⟩ => ?_⟩
        refine ⟨by simpa [Real.dist_eq, sub_zero] using h1 hzH (lt_of_lt_of_le (Metric.mem_ball.1 hzb) (min_le_left _ _)),
                h2 (lt_of_lt_of_le (Metric.mem_ball.1 hzb) (min_le_right _ _)) (H_subset_Hbar hzH)⟩
      choose r_t hr_t hrt_spec using hcov
      obtain ⟨F_fin, hF_sub_Icc, hF_sub⟩ := isCompact_Icc.elim_finite_subcover_image
        (U := fun t : ℝ => Metric.ball t (if ht : t ∈ Icc a b then r_t t ht / 2 else 1))
        (fun t _ => Metric.isOpen_ball)
        (fun t ht => mem_iUnion₂.2 ⟨t, ht, Metric.mem_ball_self (by simp [ht, hr_t t ht])⟩)
      have hF_ne : F_fin.Nonempty := by
        by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
        have : a ∈ ⋃ t ∈ F_fin, Metric.ball t (if ht : t ∈ Icc a b then r_t t ht / 2 else 1) := hF_sub ⟨le_rfl, hab⟩
        simp [hne] at this
      let r_min := F_fin.inf' hF_ne (fun t => if ht : t ∈ Icc a b then r_t t ht / 2 else 1)
      have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff _).2 fun t _ => by split_ifs with ht; exact half_pos (hr_t t ht); exact one_pos
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_min_pos
      refine ⟨N, fun idx hidx => ?_⟩
      have hre_in : (denseHPt idx).re ∈ Icc a b := ⟨hidx.1.le, hidx.2.1.le⟩
      obtain ⟨t, htF, htb⟩ := mem_iUnion₂.1 (hF_sub hre_in)
      have ht_ab : t ∈ Icc a b := hF_sub_Icc htF
      simp only [dif_pos ht_ab] at htb
      have hr_le : r_min ≤ r_t t ht_ab / 2 := by
        have := Finset.inf'_le (f := fun s => if hs : s ∈ Icc a b then r_t s hs / 2 else 1) htF
        simpa [ht_ab] using this
      refine hrt_spec t ht_ab (denseHPt idx) ⟨Metric.mem_ball.2 ?_, denseHPt_mem_H idx⟩
      rw [dist_eq_norm]
      have hsub : denseHPt idx - (t : ℂ) = (((denseHPt idx).re - t : ℝ) : ℂ) + ((denseHPt idx).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hsub]
      have hre_lt : |(denseHPt idx).re - t| < r_t t ht_ab / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using htb
      have him_lt : |(denseHPt idx).im| < r_t t ht_ab / 2 := by
        rw [abs_of_pos (denseHPt_mem_H idx)]; exact hidx.2.2.trans (hN.trans_le hr_le)
      calc ‖(((denseHPt idx).re - t : ℝ) : ℂ) + ((denseHPt idx).im : ℂ) * Complex.I‖
          ≤ |(denseHPt idx).re - t| + |(denseHPt idx).im| := (norm_add_le _ _).trans (by simp)
        _ < r_t t ht_ab / 2 + r_t t ht_ab / 2 := add_lt_add hre_lt him_lt
        _ = r_t t ht_ab := add_halves _
    · refine ⟨0, fun idx hidx => ?_⟩; exfalso; linarith [hidx.1, hidx.2.1]
  have hae_agree_Sgood : ∀ᵐ h ∂P_ref, F h ∈ S_good →
      h ∈ E_cor_m ∧ EqOn (f₀ h) (f_of (F h)) H ∧ EqOn (a₀ h) (a_of (F h)) H := by
    filter_upwards [ae_iff.2 hN_good0] with h hGf hFS
    have hgp := hGf_prop h hGf
    have hspec := (h_fiber_ex (F h) hFS).choose_spec
    let h'' := (h_fiber_ex (F h) hFS).choose
    have hh'' := hspec.1.1
    have hAu_eq2 : points (A_u h) = points (A_u h'') := congrArg (fun p : Window × (ℕ → ℝ) × Window × Window => points p.1) hspec.2.symm
    have hAL_eq2 : A_L h = A_L h'' := congrArg (fun p : Window × (ℕ → ℝ) × Window × Window => p.2.2.1) hspec.2.symm
    have hAR_eq2 : A_R h = A_R h'' := congrArg (fun p : Window × (ℕ → ℝ) × Window × Window => p.2.2.2) hspec.2.symm
    have hcode_eq2 : harmCodeOf (A_u h) (M_u h) = harmCodeOf (A_u h'') (M_u h'') :=
      congrArg (fun p : Window × (ℕ → ℝ) × Window × Window => p.2.1) hspec.2.symm
    have hunion2 : H ∩ ((S_L h).track s_L ∪ (S_R h).track s_R) = H ∩ ((S_L h'').track s_L ∪ (S_R h'').track s_R) := by
      rw [hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hh''.2.2.2.2.2.2.1] at hAu_eq2
      ext z; constructor
      · rintro ⟨hzH, hm⟩; refine ⟨hzH, by_contra fun hn => ?_⟩
        have : z ∈ H \ (H ∩ _) := ⟨hzH, fun h1 => hn h1.2⟩; rw [← hAu_eq2] at this; exact this.2 ⟨hzH, hm⟩
      · rintro ⟨hzH, hm⟩; refine ⟨hzH, by_contra fun hn => ?_⟩
        have : z ∈ H \ (H ∩ _) := ⟨hzH, fun h1 => hn h1.2⟩; rw [hAu_eq2] at this; exact this.2 ⟨hzH, hm⟩
    have htips := no_tip_swap_on_fiber hsL_pos hsR_pos q₀.2.1 q₀.2.2.1
      hgp.1 hgp.2.1 hgp.2.2.1 hgp.2.2.2.1 hgp.2.2.2.2.1 hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1
      hgp.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.2.1
      hgp.2.2.2.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hh''.2.2.2.2.2.2.2.2.1.1 hh''.2.2.2.2.2.2.2.2.1.2.1 hh''.2.2.2.2.2.2.2.2.1.2.2.1
      hh''.2.2.2.2.2.2.2.2.1.2.2.2.1 hh''.2.2.2.2.2.2.2.2.1.2.2.2.2.1 hh''.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 hh''.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2
      hh''.2.2.2.2.2.2.2.2.2.1.1 hh''.2.2.2.2.2.2.2.2.2.1.2.1 hh''.2.2.2.2.2.2.2.2.2.1.2.2.1
      hh''.2.2.2.2.2.2.2.2.2.1.2.2.2.1 hh''.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 hh''.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 hh''.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2
      hh''.2.2.2.2.2.2.2.2.2.2.1 hh''.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl
      hh''.1 hh''.2.1 hh''.2.2.1 hh''.2.2.2.1 hh''.2.2.2.2.1 hh''.2.2.2.2.2.1 hunion2
    have hB_eq : B_of h = B_of h'' := by
      have hfill_i : ∀ K : Set ℂ, Restart.fillH K = Restart.fillH (H ∩ K) := fun K => by
        unfold Restart.fillH; congr 1; ext z; simp only [mem_union, mem_inter_iff]
        exact ⟨fun h1 => h1.elim (fun hk => if hzH : z ∈ H then Or.inl ⟨hzH, hk⟩ else Or.inr (not_lt.1 hzH)) Or.inr,
          fun h1 => h1.elim (fun ⟨_, hk⟩ => Or.inl hk) Or.inr⟩
      dsimp only [B_of, Restart.prefixSet]; rw [hfill_i, hfill_i, hunion2]
    have hact_h : ActiveCapSep (S_L h) (S_R h) t_L t_R := by
      have hact_eq1 : activeDomain (S_L h).η s_L (S_R h).η s_R = H \ B_of h := rfl
      have hact_eq2 : activeDomain (S_L h'').η s_L (S_R h'').η s_R = H \ B_of h'' := rfl
      exact ⟨htL_pos, htR_pos, htips.1.symm ▸ hh''.1.2.2.1, htips.2.1.symm ▸ hh''.1.2.2.2.1,
        htips.2.2.1, htips.2.2.2,
        by rw [hact_eq1, hB_eq, htips.1]; exact hh''.1.2.2.2.2.2.2.1,
        by rw [hact_eq1, hB_eq, htips.2.1]; exact hh''.1.2.2.2.2.2.2.2⟩
    have hEact_h : h ∈ E_act_m := (hEact_iff h hGf).2 hact_h
    have hw := hh''.2.2.2.2.2.2.2.2.2.2.2.2
    let u_L'' := hw.choose; let u_R'' := hw.choose_spec.choose; let ψ'' := hw.choose_spec.choose_spec.choose
    have hψ''_s := hw.choose_spec.choose_spec.choose_spec
    have huL_eq : uL_of h = u_L'' := by
      have hseq_tend : Tendsto (fun n => denseHPt (tipIdx zTipL n h)) atTop (𝓝[H \ B_of h''] ((S_L h'').η s_L)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.2 fun ε hε => ?_, Eventually.of_forall fun n => ?_⟩
        · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          filter_upwards [eventually_ge_atTop N] with n hn
          have hex : ∃ m, h ∈ tipNear zTipL n m := mem_iUnion.1 (mem_iInter.1 hEact_h.1.2 n)
          have hs := Nat.find_spec hex
          have h1 : ‖denseHPt (tipIdx zTipL n h) - zTipL h‖ < 1 / ((n : ℝ) + 1) := by
            simpa only [tipIdx, dif_pos hex] using hs.2
          rw [dist_eq_norm, ← htips.1]
          exact h1.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)
        · have hex : ∃ m, h ∈ tipNear zTipL n m := mem_iUnion.1 (mem_iInter.1 hEact_h.1.2 n)
          have hs := Nat.find_spec hex
          rw [← hB_eq]; simpa only [tipIdx, dif_pos hex] using hs.1.2
      have hlim := (Complex.continuous_re.tendsto (u_L'' : ℂ)).comp (hψ''_s.2.2.2.2.2.2.1.comp hseq_tend)
      have hcongr : ∀ n, uStep zTipL n h = (ConformalImage.mapOut (B_of h'') (denseHPt (tipIdx zTipL n h))).re := fun n => by
        have hex : ∃ m, h ∈ tipNear zTipL n m := mem_iUnion.1 (mem_iInter.1 hEact_h.1.2 n)
        have hm : h ∈ {h' | h' ∈ G_full ∧ denseHPt (tipIdx zTipL n h) ∈ H \ B_of h'} := by
          simpa only [tipIdx, dif_pos hex] using (Nat.find_spec hex).1
        simp only [uStep, indicator_of_mem hm, hB_eq]
      simpa only [uL_of, Complex.ofReal_re] using (hlim.congr fun n => (hcongr n).symm).limUnder_eq
    have huR_eq : uR_of h = u_R'' := by
      have hseq_tend : Tendsto (fun n => denseHPt (tipIdx zTipR n h)) atTop (𝓝[H \ B_of h''] ((S_R h'').η s_R)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.2 fun ε hε => ?_, Eventually.of_forall fun n => ?_⟩
        · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          filter_upwards [eventually_ge_atTop N] with n hn
          have hex : ∃ m, h ∈ tipNear zTipR n m := mem_iUnion.1 (mem_iInter.1 hEact_h.2 n)
          have hs := Nat.find_spec hex
          have h1 : ‖denseHPt (tipIdx zTipR n h) - zTipR h‖ < 1 / ((n : ℝ) + 1) := by
            simpa only [tipIdx, dif_pos hex] using hs.2
          rw [dist_eq_norm, ← htips.2.1]
          exact h1.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)
        · have hex : ∃ m, h ∈ tipNear zTipR n m := mem_iUnion.1 (mem_iInter.1 hEact_h.2 n)
          have hs := Nat.find_spec hex
          rw [← hB_eq]; simpa only [tipIdx, dif_pos hex] using hs.1.2
      have hlim := (Complex.continuous_re.tendsto (u_R'' : ℂ)).comp (hψ''_s.2.2.2.2.2.2.2.1.comp hseq_tend)
      have hcongr : ∀ n, uStep zTipR n h = (ConformalImage.mapOut (B_of h'') (denseHPt (tipIdx zTipR n h))).re := fun n => by
        have hex : ∃ m, h ∈ tipNear zTipR n m := mem_iUnion.1 (mem_iInter.1 hEact_h.2 n)
        have hm : h ∈ {h' | h' ∈ G_full ∧ denseHPt (tipIdx zTipR n h) ∈ H \ B_of h'} := by
          simpa only [tipIdx, dif_pos hex] using (Nat.find_spec hex).1
        simp only [uStep, indicator_of_mem hm, hB_eq]
      simpa only [uR_of, Complex.ofReal_re] using (hlim.congr fun n => (hcongr n).symm).limUnder_eq
    have hEf_h : h ∈ E_final := ⟨⟨subset_toMeasurable _ _ hFS, hEact_h⟩, huL_eq.symm ▸ huR_eq.symm ▸ hψ''_s.1⟩
    have hf_eq_H : EqOn (f₀ h) (f_of (F h)) H := fun z hz => by
      simp only [f₀, if_pos hEf_h, f_of, dif_pos hFS, hB_eq, huL_eq, huR_eq]
      have hwH : (((u_R'' - u_L'') / (x_max - x_min) : ℝ) : ℂ) * z + ((u_L'' - (u_R'' - u_L'') / (x_max - x_min) * x_min : ℝ) : ℂ) ∈ H := by
        change 0 < _; simp [Complex.mul_im]; exact mul_pos (div_pos (sub_pos.2 hψ''_s.1) (sub_pos.2 hxmin)) hz
      have hB''_h : ConformalImage.IsHPHull (B_of h'') := hB_eq ▸ hB_hull_Gf h hGf
      have hconf := (ConformalImage.isMapOut_mapOut hB''_h).1
      obtain ⟨w, hw, hweq⟩ := hconf.2.surjOn hwH
      exact hconf.2.injOn (by rwa [← hweq, hconf.2.injOn.leftInvOn_invFunOn hw]) (hψ''_s.2.2.1.mapsTo hwH)
        ((hconf.2.rightInvOn_invFunOn hwH).trans (hψ''_s.2.2.2.1 _ hwH).symm)
    have hconv_L : h ∈ ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ,
        {h' | N ≤ n → ‖f₀ h' ((x_min : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I) - zTipL h'‖ < 1 / ((k : ℝ) + 1)} := by
      rw [mem_iInter]; intro k
      have hcont_f : ContinuousOn (f_of (F h)) Hbar := by
        simp only [f_of, dif_pos hFS]
        exact hψ''_s.2.1.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn fun z hz => by
          change 0 ≤ _; simp [Complex.mul_im]; exact mul_nonneg (div_pos (sub_pos.2 hψ''_s.1) (sub_pos.2 hxmin)).le hz
      have hval_min : f_of (F h) (x_min : ℂ) = zTipL h := by
        simp only [f_of, dif_pos hFS, zTipL, htips.1]
        have hax : (((u_R'' - u_L'') / (x_max - x_min) : ℝ) : ℂ) * (x_min : ℂ) +
            ((u_L'' - (u_R'' - u_L'') / (x_max - x_min) * x_min : ℝ) : ℂ) = (u_L'' : ℂ) := by push_cast; ring
        rw [hax, hψ''_s.2.2.2.2.1]
      have htend : Tendsto (fun n : ℕ => f_of (F h) ((x_min : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I)) atTop (𝓝 (zTipL h)) := by
        rw [← hval_min]
        refine (hcont_f (x_min : ℂ) (by change 0 ≤ ((x_min : ℂ)).im; simp)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => by change 0 ≤ _; simp; positivity⟩)
        simpa using (tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat |>.mul tendsto_const_nhds))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 htend (1 / ((k : ℝ) + 1)) (by positivity))
      exact mem_iUnion.2 ⟨N, mem_iInter.2 fun n hNn => by
        rw [hf_eq_H (by change 0 < _; simp; positivity), ← dist_eq_norm]; exact hN n hNn⟩
    have hconv_R : h ∈ ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ,
        {h' | N ≤ n → ‖f₀ h' ((x_max : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I) - zTipR h'‖ < 1 / ((k : ℝ) + 1)} := by
      rw [mem_iInter]; intro k
      have hcont_f : ContinuousOn (f_of (F h)) Hbar := by
        simp only [f_of, dif_pos hFS]
        exact hψ''_s.2.1.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn fun z hz => by
          change 0 ≤ _; simp [Complex.mul_im]; exact mul_nonneg (div_pos (sub_pos.2 hψ''_s.1) (sub_pos.2 hxmin)).le hz
      have hval_max : f_of (F h) (x_max : ℂ) = zTipR h := by
        simp only [f_of, dif_pos hFS, zTipR, htips.2.1]
        have hne : x_max - x_min ≠ 0 := (sub_pos.2 hxmin).ne'
        have hax : (((u_R'' - u_L'') / (x_max - x_min) : ℝ) : ℂ) * (x_max : ℂ) +
            ((u_L'' - (u_R'' - u_L'') / (x_max - x_min) * x_min : ℝ) : ℂ) = (u_R'' : ℂ) := by
          push_cast; field_simp [hne]; ring
        rw [hax, hψ''_s.2.2.2.2.2.1]
      have htend : Tendsto (fun n : ℕ => f_of (F h) ((x_max : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I)) atTop (𝓝 (zTipR h)) := by
        rw [← hval_max]
        refine (hcont_f (x_max : ℂ) (by change 0 ≤ ((x_max : ℂ)).im; simp)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => by change 0 ≤ _; simp; positivity⟩)
        simpa using (tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat |>.mul tendsto_const_nhds))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 htend (1 / ((k : ℝ) + 1)) (by positivity))
      exact mem_iUnion.2 ⟨N, mem_iInter.2 fun n hNn => by
        rw [hf_eq_H (by change 0 < _; simp; positivity), ← dist_eq_norm]; exact hN n hNn⟩
    have htrL_eq : (S_L h).track s_L = (S_L h'').track s_L :=
      htrack_eq_of_A hgp.1 hgp.2.2.1 hgp.2.2.2.1 hgp.2.2.2.2.1 hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1
        hh''.2.2.2.2.2.2.2.2.1.1 hh''.2.2.2.2.2.2.2.2.1.2.2.1 hh''.2.2.2.2.2.2.2.2.1.2.2.2.1
        hh''.2.2.2.2.2.2.2.2.1.2.2.2.2.1 hh''.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 hh''.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2
        hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hGf_prop h'' hspec.1.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hAL_eq2
    have htrR_eq : (S_R h).track s_R = (S_R h'').track s_R :=
      htrack_eq_of_A hgp.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.2.1
        hgp.2.2.2.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hh''.2.2.2.2.2.2.2.2.2.1.1 hh''.2.2.2.2.2.2.2.2.2.1.2.2.1 hh''.2.2.2.2.2.2.2.2.2.1.2.2.2.1
        hh''.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 hh''.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 hh''.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2
        hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hGf_prop h'' hspec.1.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hAR_eq2
    have hWL_eq2 : (S_L h).W s_L = (S_L h'').W s_L :=
      hW_eq_of_track_tip hsL_pos hgp.1 hgp.2.1 hgp.2.2.1 hgp.2.2.2.1 hgp.2.2.2.2.1
        hh''.2.2.2.2.2.2.2.2.1.1 hh''.2.2.2.2.2.2.2.2.1.2.1 hh''.2.2.2.2.2.2.2.2.1.2.2.1
        hh''.2.2.2.2.2.2.2.2.1.2.2.2.1 hh''.2.2.2.2.2.2.2.2.1.2.2.2.2.1 htrL_eq htips.1 (htips.1.symm ▸ hh''.1.2.2.1)
    have hWR_eq2 : (S_R h).W s_R = (S_R h'').W s_R :=
      hW_eq_of_track_tip hsR_pos hgp.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.1
        hgp.2.2.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.2.2.1
        hh''.2.2.2.2.2.2.2.2.2.1.1 hh''.2.2.2.2.2.2.2.2.2.1.2.1 hh''.2.2.2.2.2.2.2.2.2.1.2.2.1
        hh''.2.2.2.2.2.2.2.2.2.1.2.2.2.1 hh''.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 htrR_eq htips.2.1 (htips.2.1.symm ▸ hh''.1.2.2.2.1)
    have hMu_val_eq : EqOn (hvalue (M_u h)) (hvalue (M_u h'')) (points (A_u h)) := by
      -- Equal `harmCodeOf (A_u h) (M_u h) = harmCodeOf (A_u h'') (M_u h'')` + `HarmonicDist` ⇒ equal `hvalue` on `points (A_u h)`!
      have hAu_same : A_u h = A_u h'' := congrArg Prod.fst hspec.2.symm
      obtain ⟨g1, hg1, hM1⟩ := hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨g2, hg2, hM2⟩ := (hGf_prop h'' hspec.1.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      intro w hw
      have hcont1 : ContinuousAt (hvalue (M_u h)) w := (N25_2.continuousOn_of_harmonic hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).continuousAt ((A_u h).isOpen.mem_nhds hw)
      have hcont2 : ContinuousAt (hvalue (M_u h'')) w := (N25_2.continuousOn_of_harmonic (hGf_prop h'' hspec.1.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).continuousAt
        ((A_u h'').isOpen.mem_nhds (hAu_same ▸ hw))
      obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 (A_u h).isOpen w hw
      have hrat_eq : ∀ k : ℕ, ratBallClosed k ⊆ points (A_u h) → hvalue (M_u h) (ratBallEnum k).1 = hvalue (M_u h'') (ratBallEnum k).1 := fun k hk => by
        have hkH : ratBallClosed k ⊆ H := hk.trans (hAu_sub h)
        have h1 : M_u h (ratBumpH k) = hvalue (M_u h) (ratBallEnum k).1 := by
          rw [hM1 (ratBumpH k) ((tsupport_ratBumpH_subset k).trans hk),
            N26_2.hvalue_eq (A_u h).isOpen (hAu_sub h) ⟨g1, hg1, hM1⟩ (hk (Metric.mem_closedBall_self (ratBallEnum_rad_pos k).le))]
          simp only [ratBumpH, dif_pos hkH]
          exact LQGMetric.HarmLoc.integral_mul_unitBump hg1 hk (ratBallEnum_rad_pos k)
        have h2 : M_u h'' (ratBumpH k) = hvalue (M_u h'') (ratBallEnum k).1 := by
          have hk' : ratBallClosed k ⊆ points (A_u h'') := hAu_same ▸ hk
          rw [hM2 (ratBumpH k) ((tsupport_ratBumpH_subset k).trans hk'),
            N26_2.hvalue_eq (A_u h'').isOpen (hAu_sub h'') ⟨g2, hg2, hM2⟩ (hk' (Metric.mem_closedBall_self (ratBallEnum_rad_pos k).le))]
          simp only [ratBumpH, dif_pos hkH]
          exact LQGMetric.HarmLoc.integral_mul_unitBump hg2 hk' (ratBallEnum_rad_pos k)
        have hc := congrFun hcode_eq2 k
        simp only [harmCodeOf, if_pos hk, if_pos (hAu_same ▸ hk)] at hc
        rw [← h1, ← h2, hc]
      have hseq : ∀ n : ℕ, ∃ k : ℕ, ratBallClosed k ⊆ points (A_u h) ∧ ‖(ratBallEnum k).1 - w‖ < 1 / ((n : ℝ) + 1) := fun n => by
        obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show w.re - min (ρ / 8) (1 / (4 * ((n : ℝ) + 1))) < w.re by linarith [lt_min (by positivity : 0 < ρ / 8) (by positivity : 0 < 1 / (4 * ((n : ℝ) + 1)))])
        obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show w.im - min (ρ / 8) (1 / (4 * ((n : ℝ) + 1))) < w.im by linarith [lt_min (by positivity : 0 < ρ / 8) (by positivity : 0 < 1 / (4 * ((n : ℝ) + 1)))])
        obtain ⟨r, hra, hrb⟩ := exists_rat_btwn (show (0 : ℝ) < min (ρ / 4) (1 / (4 * ((n : ℝ) + 1))) by positivity)
        obtain ⟨k, hk⟩ := ratBallEnum_surj ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I, ⟨r, by exact_mod_cast hra⟩)
        refine ⟨k, fun u hu => hρs (Metric.mem_ball.2 ?_), ?_⟩
        · have h1 : dist u (ratBallEnum k).1 ≤ (ratBallEnum k).2 := Metric.mem_closedBall.1 hu
          have h2 : dist (ratBallEnum k).1 w < ρ / 2 := by
            rw [hk, dist_eq_norm]
            have hre : |(q₁ : ℝ) - w.re| < ρ / 8 := (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (min_le_left _ _)
            have him : |(q₂ : ℝ) - w.im| < ρ / 8 := (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (min_le_left _ _)
            have hsub : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - w = (((q₁ : ℝ) - w.re : ℝ) : ℂ) + (((q₂ : ℝ) - w.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
            rw [hsub]; calc _ ≤ |(q₁ : ℝ) - w.re| + |(q₂ : ℝ) - w.im| := (norm_add_le _ _).trans (by simp)
              _ < ρ / 2 := by linarith
          have hr_lt : ((ratBallEnum k).2 : ℝ) < ρ / 4 := by rw [hk]; exact hrb.trans_le (min_le_left _ _)
          linarith [dist_triangle u (ratBallEnum k).1 w]
        · rw [hk]
          have hre : |(q₁ : ℝ) - w.re| < 1 / (4 * ((n : ℝ) + 1)) := (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (min_le_right _ _)
          have him : |(q₂ : ℝ) - w.im| < 1 / (4 * ((n : ℝ) + 1)) := (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (min_le_right _ _)
          have hsub : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - w = (((q₁ : ℝ) - w.re : ℝ) : ℂ) + (((q₂ : ℝ) - w.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
          rw [hsub]; calc _ ≤ |(q₁ : ℝ) - w.re| + |(q₂ : ℝ) - w.im| := (norm_add_le _ _).trans (by simp)
            _ < 1 / ((n : ℝ) + 1) := by ring_nf; positivity
      choose k_n hk_sub hk_dist using hseq
      have hlim_k : Tendsto (fun n => (ratBallEnum (k_n n)).1) atTop (𝓝 w) := by
        rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        exact Filter.eventually_atTop.2 ⟨N, fun n hNn => by
          rw [dist_eq_norm]; exact (hk_dist n).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNn 1)) hN)⟩
      exact tendsto_nhds_unique (hcont1.tendsto.comp hlim_k)
        ((hcont2.tendsto.comp hlim_k).congr fun n => (hrat_eq (k_n n) (hk_sub n)).symm)
    have hdisk_h : h ∈ E_disk_m := (hdisk_iff h hGf).2 ⟨htips.1.symm ▸ hh''.2.2.1, htips.2.1.symm ▸ hh''.2.2.2.2.1,
      htrR_eq.symm ▸ hh''.2.2.2.1, htrL_eq.symm ▸ hh''.2.2.2.2.2.1⟩
    have hcont_f_h : ContinuousOn (f_of (F h)) Hbar := by
      simp only [f_of, dif_pos hFS]
      exact hψ''_s.2.1.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn fun z hz => by
        change 0 ≤ _; simp [Complex.mul_im]; exact mul_nonneg (div_pos (sub_pos.2 hψ''_s.1) (sub_pos.2 hxmin)).le hz
    have hlimL_h : h ∈ E_limL_bare := by
      rw [mem_iInter]; intro m
      obtain ⟨N, hN⟩ := hstrip_of_lim x_min D_L0
        (fun z => hvalue (M_u h'') (f_of (F h) z) +
          chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_L h'').track s_L)) (f_of (F h) z)).im -
          Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_L h'').track s_L)) (f_of (F h) z) - ((S_L h'').W s_L : ℂ)))
        (f_of (F h))
        (fun _ _ => continuousWithinAt_const) hcont_f_h
        (fun t ht => by
          have hbm := hψ''_s.2.2.2.2.2.2.2.2.1 t ht
          have hfeq : f_of (F h) = fun z => ψ'' ((((u_R'' - u_L'') / (x_max - x_min) : ℝ) : ℂ) * z + ((u_L'' - (u_R'' - u_L'') / (x_max - x_min) * x_min : ℝ) : ℂ)) := by
            funext z; simp only [f_of, dif_pos hFS]
          simpa only [hfeq] using hbm) m
      refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun idx hidx => ?_⟩
      have h1 := hN idx hidx
      have hzH : denseHPt idx ∈ H := denseHPt_mem_H idx
      have hfD := (hf₀_props h hEf_h).2.2.1.mapsTo hzH
      have hfAu : f₀ h (denseHPt idx) ∈ points (A_u h) := by
        rw [hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨hfD.1, fun hm => hfD.2 (Restart.subset_fillH hm)⟩
      simpa only [indicator_of_mem hEf_h, ← hf_eq_H hzH, hMu_val_eq hfAu, htrL_eq, hWL_eq2] using h1
    have hlimR_h : h ∈ E_limR_bare := by
      rw [mem_iInter]; intro m
      obtain ⟨N, hN⟩ := hstrip_of_lim x_max D_R0
        (fun z => hvalue (M_u h'') (f_of (F h) z) - d +
          chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_R h'').track s_R)) (f_of (F h) z)).im -
          Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_R h'').track s_R)) (f_of (F h) z) - ((S_R h'').W s_R : ℂ)))
        (f_of (F h))
        (fun _ _ => continuousWithinAt_const) hcont_f_h
        (fun t ht => by
          have hbm := hψ''_s.2.2.2.2.2.2.2.2.2.1 t ht
          have hfeq : f_of (F h) = fun z => ψ'' ((((u_R'' - u_L'') / (x_max - x_min) : ℝ) : ℂ) * z + ((u_L'' - (u_R'' - u_L'') / (x_max - x_min) * x_min : ℝ) : ℂ)) := by
            funext z; simp only [f_of, dif_pos hFS]
          simpa only [hfeq] using hbm) m
      refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun idx hidx => ?_⟩
      have h1 := hN idx hidx
      have hzH : denseHPt idx ∈ H := denseHPt_mem_H idx
      have hfD := (hf₀_props h hEf_h).2.2.1.mapsTo hzH
      have hfAu : f₀ h (denseHPt idx) ∈ points (A_u h) := by
        rw [hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨hfD.1, fun hm => hfD.2 (Restart.subset_fillH hm)⟩
      simpa only [indicator_of_mem hEf_h, ← hf_eq_H hzH, hMu_val_eq hfAu, htrR_eq, hWR_eq2] using h1
    exact ⟨⟨⟨⟨⟨hEf_h, hconv_L⟩, hconv_R⟩, hdisk_h⟩, hlimL_h⟩, hlimR_h⟩, hf_eq_H, fun z hz => by
      simp only [a₀, if_pos hEf_h, a_of, dif_pos hFS, hB_eq, hf_eq_H hz]⟩
  -- 8. Prove `AEMeasurable T_p` and `g.steps.law.map (restrictField p.obsWin) ≪ (P_ref.restrict E_cor_m).map T_p`!
  have ha₀_m_H : ∀ z ∈ H, Measurable fun h => a₀ h z := fun z hz => by
    have h1 := measurable_vertRay_derivArg hEf_m (fun w hw => (hf₀_m_H w hw).indicator hEf_m)
      (fun h hh => (hf₀_props h hh).1) (fun h hh => (hf₀_props h hh).2.2.2.1.1)
      (fun h hh w hw => (hf₀_props h hh).2.2.2.1.2 w hw)
      (fun h hh w hw => (hf₀_props h hh).2.2.2.2 w hw) hz
    have heq : (fun h => a₀ h z) = E_final.indicator (fun h => a₀ h z) := funext fun h => by
      by_cases hh : h ∈ E_final <;> simp [a₀, hh]
    rw [heq]; exact h1
  have hTp_all : ∀ p : CorridorNestSpec g δ_col,
      let T_p : HField → Fld p.obsWin := fun h =>
        coordField p.obsWin (f₀ h) (a₀ h) (chi k) (shift h c_shift)
      AEMeasurable T_p (P_ref.restrict E_cor_m) ∧
      g.steps.law.map (restrictField p.obsWin) ≪ (P_ref.restrict E_cor_m).map T_p := by
    intro p T_p
    have hf_d_all : ∀ h, DifferentiableOn ℂ (f₀ h) (points p.obsWin) := fun h => by
      by_cases hh : h ∈ E_final
      · exact (hf₀_props h hh).1.mono p.obsWin_sub_H
      · exact differentiableOn_id.congr fun z _ => if_neg hh
    have hf_i_all : ∀ h, InjOn (f₀ h) (points p.obsWin) := fun h => by
      by_cases hh : h ∈ E_final
      · exact (hf₀_props h hh).2.1.mono p.obsWin_sub_H
      · exact injOn_id.congr fun z _ => (if_neg hh).symm
    have hf_m_all : ∀ h, MapsTo (f₀ h) (points p.obsWin) H := fun h => by
      by_cases hh : h ∈ E_final
      · exact fun z hz => ((hf₀_props h hh).2.2.1.mapsTo (p.obsWin_sub_H hz)).1
      · exact fun z hz => by simpa [f₀, if_neg hh] using p.obsWin_sub_H hz
    have ha_c_all : ∀ h, ContinuousOn (a₀ h) (points p.obsWin) := fun h => by
      by_cases hh : h ∈ E_final
      · exact (hf₀_props h hh).2.2.2.1.1.mono p.obsWin_sub_H
      · exact continuousOn_const.congr fun z _ => if_neg hh
    have hTp_m : Measurable T_p :=
      measurable_corridor_pullback p.obsWin_sub_H hf_d_all hf_i_all hf_m_all
        (fun z hz => hf₀_m_H z (p.obsWin_sub_H hz)) ha_c_all (fun z hz => ha₀_m_H z (p.obsWin_sub_H hz))
    refine ⟨hTp_m.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_⟩
    have hpre0 : P_ref (E_cor_m ∩ T_p ⁻¹' A) = 0 := by
      rw [Measure.map_apply hTp_m hA, Measure.restrict_apply' hEcor_m, Set.inter_comm] at hA0; exact hA0
    have hcomp := compProd_map_condDistrib (μ := P_ref) hFm.aemeasurable aemeasurable_id
    have hSm_m : MeasurableSet S_m := measurableSet_toMeasurable _ _
    have hint0 : ∫⁻ z in S_m, condDistrib id F P_ref z (E_cor_m ∩ T_p ⁻¹' A) ∂(P_ref.map F) = 0 := by
      have h1 := Measure.compProd_apply_prod (μ := P_ref.map F) (κ := condDistrib id F P_ref) hSm_m (hEcor_m.inter (hTp_m hA))
      rw [← h1, ← hcomp, Measure.map_apply (hFm.prodMk measurable_id) (hSm_m.prod (hEcor_m.inter (hTp_m hA)))]
      have hpre : (fun h => (F h, h)) ⁻¹' (S_m ×ˢ (E_cor_m ∩ T_p ⁻¹' A)) = E_cor_m ∩ T_p ⁻¹' A := by
        ext h; simp only [mem_preimage, mem_prod, mem_inter_iff]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.1.1.1.1.1.1.1, h1, h2⟩⟩
      rw [hpre, hpre0]
    have hker_A0 : ∀ᵐ z ∂P_ref.map F, z ∈ S_m → condDistrib id F P_ref z (E_cor_m ∩ T_p ⁻¹' A) = 0 :=
      (ae_restrict_iff' hSm_m).1 ((setLIntegral_eq_zero_iff' hSm_m (Kernel.measurable_coe _ (hEcor_m.inter (hTp_m hA)))).1 hint0)
    let N_bad := toMeasurable P_ref {h | F h ∈ S_good ∧ ¬ (h ∈ E_cor_m ∧ EqOn (f₀ h) (f_of (F h)) H ∧ EqOn (a₀ h) (a_of (F h)) H)}
    have hN_bad0 : P_ref N_bad = 0 := by
      rw [measure_toMeasurable]
      exact measure_mono_null (fun h hh himp => hh.2 (himp hh.1)) (ae_iff.1 hae_agree_Sgood)
    have hker_ag : ∀ᵐ z ∂P_ref.map F, ∀ᵐ h ∂condDistrib id F P_ref z, h ∉ N_bad :=
      ae_condDistrib_of_ae hFm.aemeasurable (measurableSet_toMeasurable P_ref _).compl
        (measure_eq_zero_iff_ae_notMem.1 hN_bad0)
    have hker_Fz : ∀ᵐ z ∂P_ref.map F, ∀ᵐ h ∂condDistrib id F P_ref z, F h = z := by
      have hdiag : MeasurableSet {q : (Window × (ℕ → ℝ) × Window × Window) × HField | F q.2 = q.1} :=
        (measurable_fst.prodMk (hFm.comp measurable_snd)) (MeasurableSet.diagonal _)
      have hint : ∫⁻ z, condDistrib id F P_ref z {h | F h ≠ z} ∂(P_ref.map F) = 0 := by
        have h1 := Measure.compProd_apply (μ := P_ref.map F) (κ := condDistrib id F P_ref) hdiag.compl
        have hpre : (fun h => (F h, h)) ⁻¹' {q : (Window × (ℕ → ℝ) × Window × Window) × HField | F q.2 = q.1}ᶜ = ∅ := by ext h; simp
        have h0 : ((P_ref.map F) ⊗ₘ condDistrib id F P_ref) {q | F q.2 = q.1}ᶜ = 0 := by
          rw [← hcomp, Measure.map_apply (hFm.prodMk measurable_id) hdiag.compl, hpre, measure_empty]
        rwa [h1] at h0
      exact ((lintegral_eq_zero_iff (Measure.measurable_measure_prodMk_left hdiag.compl)).1 hint).mono
        fun z hz => ae_iff.2 (by simpa using hz)
    have hSgood_pos : 0 < (P_ref.map F) S_good := by
      rw [← measure_toMeasurable S_good, Measure.map_apply hFm hSm_m]; exact hEm_pos
    obtain ⟨z₀, hz₀_good, ⟨m_z0, hm_z0_harm, hm_z0_ae, hz₀_disint⟩, hz₀_A0, hz₀_ag, hz₀_F⟩ :=
      exists_mem_of_pos_measure_and_ae hSgood_pos (hdisint_pair.and (hker_A0.and (hker_ag.and hker_Fz)))
    let ν₀ := condDistrib id F P_ref z₀
    have hA0_z₀ : ν₀ (T_p ⁻¹' A) = 0 := by
      have hEt_ae : ∀ᵐ h ∂ν₀, h ∈ E_cor_m := by
        filter_upwards [hz₀_ag, hz₀_F] with h hnotN hFz
        by_contra hbad
        exact hnotN (subset_toMeasurable P_ref _ ⟨hFz.symm ▸ hz₀_good, fun hk => hbad hk.1⟩)
      have hsub : T_p ⁻¹' A ⊆ (E_cor_m ∩ T_p ⁻¹' A) ∪ E_cor_mᶜ := fun h hh => by
        by_cases he : h ∈ E_cor_m; exact Or.inl ⟨he, hh⟩; exact Or.inr he
      exact measure_mono_null hsub (measure_union_null (hz₀_A0 (subset_toMeasurable _ _ hz₀_good)) (ae_iff.1 hEt_ae))
    have hspec := (h_fiber_ex z₀ hz₀_good).choose_spec
    let h_rep := (h_fiber_ex z₀ hz₀_good).choose
    have hfm := hspec.1.1.2.2.2.2.2.2.2.2.2.2.2.2.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2 p
    have hfits₀ : (p.b.toCorridor g.x g.y (f_of z₀) (a_of z₀)).fits z₀.1 := by
      have hUeq : A_u h_rep = z₀.1 := congrArg Prod.fst hspec.2
      simpa only [f_of, a_of, dif_pos hz₀_good, hUeq] using hfm.1
    have hmz0_eq : EqOn m_z0 (hvalue (M_u h_rep)) (points z₀.1) := by
      -- Pick any `h_ok` in the `ν₀`-full-measure set where `F h_ok = z₀`, `h_ok ∈ G_full`, `EqOn (hvalue (M_u h_ok)) m_z0 (points z₀.1)`!
      have hGf_ae : ∀ᵐ h ∂ν₀, h ∈ E_cor_m := by
        filter_upwards [hz₀_ag, hz₀_F] with h hnotN hFz
        by_contra hbad; exact hnotN (subset_toMeasurable P_ref _ ⟨hFz.symm ▸ hz₀_good, fun hk => hbad hk.1⟩)
      obtain ⟨h_ok, hok_E, hok_F, hok_mz⟩ := (hGf_ae.and (hz₀_F.and hm_z0_ae)).exists
      have hok_Gf : h_ok ∈ G_full := hok_E.1.1.1.1.1.1.2.1.1.1.1.1.1
      have hAu_ok : A_u h_ok = z₀.1 := congrArg Prod.fst hok_F
      have hAu_rep : A_u h_rep = z₀.1 := congrArg Prod.fst hspec.2
      have hcode_eq : harmCodeOf (A_u h_ok) (M_u h_ok) = harmCodeOf (A_u h_rep) (M_u h_rep) :=
        (congrArg (fun q => q.2.1) hok_F).trans (congrArg (fun q => q.2.1) hspec.2).symm
      obtain ⟨g1, hg1, hM1⟩ := (hGf_prop h_ok hok_Gf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨g2, hg2, hM2⟩ := (hGf_prop h_rep hspec.1.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      intro w hw
      rw [← hok_mz hw]
      have hw_ok : w ∈ points (A_u h_ok) := hAu_ok.symm ▸ hw
      have hcont1 : ContinuousAt (hvalue (M_u h_ok)) w :=
        (N25_2.continuousOn_of_harmonic (hGf_prop h_ok hok_Gf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).continuousAt ((A_u h_ok).isOpen.mem_nhds hw_ok)
      have hcont2 : ContinuousAt (hvalue (M_u h_rep)) w :=
        (N25_2.continuousOn_of_harmonic (hGf_prop h_rep hspec.1.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).continuousAt ((A_u h_rep).isOpen.mem_nhds (hAu_rep.symm ▸ hw))
      obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 (A_u h_ok).isOpen w hw_ok
      have hrat_eq : ∀ k : ℕ, ratBallClosed k ⊆ points (A_u h_ok) → hvalue (M_u h_ok) (ratBallEnum k).1 = hvalue (M_u h_rep) (ratBallEnum k).1 := fun k hk => by
        have hkH : ratBallClosed k ⊆ H := hk.trans (hAu_sub h_ok)
        have h1 : M_u h_ok (ratBumpH k) = hvalue (M_u h_ok) (ratBallEnum k).1 := by
          rw [hM1 (ratBumpH k) ((tsupport_ratBumpH_subset k).trans hk),
            N26_2.hvalue_eq (A_u h_ok).isOpen (hAu_sub h_ok) ⟨g1, hg1, hM1⟩ (hk (Metric.mem_closedBall_self (ratBallEnum_rad_pos k).le))]
          simp only [ratBumpH, dif_pos hkH]; exact LQGMetric.HarmLoc.integral_mul_unitBump hg1 hk (ratBallEnum_rad_pos k)
        have h2 : M_u h_rep (ratBumpH k) = hvalue (M_u h_rep) (ratBallEnum k).1 := by
          have hk' : ratBallClosed k ⊆ points (A_u h_rep) := hAu_rep.symm ▸ hAu_ok ▸ hk
          rw [hM2 (ratBumpH k) ((tsupport_ratBumpH_subset k).trans hk'),
            N26_2.hvalue_eq (A_u h_rep).isOpen (hAu_sub h_rep) ⟨g2, hg2, hM2⟩ (hk' (Metric.mem_closedBall_self (ratBallEnum_rad_pos k).le))]
          simp only [ratBumpH, dif_pos hkH]; exact LQGMetric.HarmLoc.integral_mul_unitBump hg2 hk' (ratBallEnum_rad_pos k)
        have hc := congrFun hcode_eq k
        simp only [harmCodeOf, if_pos hk, if_pos (hAu_rep.symm ▸ hAu_ok ▸ hk)] at hc
        rw [← h1, ← h2, hc]
      have hseq : ∀ n : ℕ, ∃ k : ℕ, ratBallClosed k ⊆ points (A_u h_ok) ∧ ‖(ratBallEnum k).1 - w‖ < 1 / ((n : ℝ) + 1) := fun n => by
        obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show w.re - min (ρ / 8) (1 / (4 * ((n : ℝ) + 1))) < w.re by linarith [lt_min (by positivity : 0 < ρ / 8) (by positivity : 0 < 1 / (4 * ((n : ℝ) + 1)))])
        obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show w.im - min (ρ / 8) (1 / (4 * ((n : ℝ) + 1))) < w.im by linarith [lt_min (by positivity : 0 < ρ / 8) (by positivity : 0 < 1 / (4 * ((n : ℝ) + 1)))])
        obtain ⟨r, hra, hrb⟩ := exists_rat_btwn (show (0 : ℝ) < min (ρ / 4) (1 / (4 * ((n : ℝ) + 1))) by positivity)
        obtain ⟨k, hk⟩ := ratBallEnum_surj ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I, ⟨r, by exact_mod_cast hra⟩)
        refine ⟨k, fun u hu => hρs (Metric.mem_ball.2 ?_), ?_⟩
        · have h1 : dist u (ratBallEnum k).1 ≤ (ratBallEnum k).2 := Metric.mem_closedBall.1 hu
          have h2 : dist (ratBallEnum k).1 w < ρ / 2 := by
            rw [hk, dist_eq_norm]
            have hre : |(q₁ : ℝ) - w.re| < ρ / 8 := (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (min_le_left _ _)
            have him : |(q₂ : ℝ) - w.im| < ρ / 8 := (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (min_le_left _ _)
            have hsub : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - w = (((q₁ : ℝ) - w.re : ℝ) : ℂ) + (((q₂ : ℝ) - w.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
            rw [hsub]; calc _ ≤ |(q₁ : ℝ) - w.re| + |(q₂ : ℝ) - w.im| := (norm_add_le _ _).trans (by simp)
              _ < ρ / 2 := by linarith
          have hr_lt : ((ratBallEnum k).2 : ℝ) < ρ / 4 := by rw [hk]; exact hrb.trans_le (min_le_left _ _)
          linarith [dist_triangle u (ratBallEnum k).1 w]
        · rw [hk]
          have hre : |(q₁ : ℝ) - w.re| < 1 / (4 * ((n : ℝ) + 1)) := (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (min_le_right _ _)
          have him : |(q₂ : ℝ) - w.im| < 1 / (4 * ((n : ℝ) + 1)) := (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le (min_le_right _ _)
          have hsub : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - w = (((q₁ : ℝ) - w.re : ℝ) : ℂ) + (((q₂ : ℝ) - w.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
          rw [hsub]; calc _ ≤ |(q₁ : ℝ) - w.re| + |(q₂ : ℝ) - w.im| := (norm_add_le _ _).trans (by simp)
            _ < 1 / ((n : ℝ) + 1) := by ring_nf; positivity
      choose k_n hk_sub hk_dist using hseq
      have hlim_k : Tendsto (fun n => (ratBallEnum (k_n n)).1) atTop (𝓝 w) := by
        rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        exact Filter.eventually_atTop.2 ⟨N, fun n hNn => by
          rw [dist_eq_norm]; exact (hk_dist n).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNn 1)) hN)⟩
      exact tendsto_nhds_unique (hcont1.tendsto.comp hlim_k)
        ((hcont2.tendsto.comp hlim_k).congr fun n => (hrat_eq (k_n n) (hk_sub n)).symm)
    have hmatched₀ : (p.b.toCorridor g.x g.y (f_of z₀) (a_of z₀)).matched k (g.steps.word k 0 0)
        (fun w => m_z0 w + c_shift) := by
      intro x hx
      obtain ⟨r, hr, hlim⟩ := hfm.2 x hx
      obtain ⟨r', hr', hball_out, _⟩ := hfits₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx
      refine ⟨min r r', lt_min hr hr', fun t ht => ?_⟩
      refine (hlim t ⟨by linarith [ht.1, min_le_left r r'], by linarith [ht.2, min_le_left r r']⟩).congr' ?_
      have ht_b : (t : ℂ) ∈ Metric.ball (x : ℂ) r' := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [ht.1, min_le_right r r'], by linarith [ht.2, min_le_right r r']⟩
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_b), self_mem_nhdsWithin] with w hwb hwH
      have hw_out : w ∈ points (p.b.toCorridor g.x g.y (f_of z₀) (a_of z₀)).outer := hball_out ⟨hwb, hwH⟩
      have hfw : f_of z₀ w ∈ points z₀.1 := hfits₀.2.2.2.2.2.2.2.2.2.2.2.2.1 hw_out
      have hfeq : f_of z₀ w = _ := rfl
      simp only [f_of, a_of, dif_pos hz₀_good] at hfw ⊢
      rw [hmz0_eq hfw]
    let φ₀ : Fld z₀.1 → Fld p.obsWin := fun u => coordField p.obsWin (f_of z₀) (a_of z₀) (chi k) (shift u c_shift)
    have hsub_z0 : points z₀.1 ⊆ H := (congrArg Prod.fst hspec.2) ▸ hAu_sub _
    have hmaps0 : MapsTo (f_of z₀) (points p.obsWin) (points z₀.1) := fun w hw =>
      hfits₀.2.2.2.2.2.2.2.2.2.2.2.2.1 (hfits₀.2.2.2.2.2.2.1 (p.obsWin_points ▸ hw))
    have hTp_ae_φ₀ : T_p =ᵐ[ν₀] fun h => φ₀ (restrictField z₀.1 h) := by
      filter_upwards [hz₀_ag, hz₀_F] with h hnotN hFz
      have hok : h ∈ E_cor_m ∧ EqOn (f₀ h) (f_of z₀) H ∧ EqOn (a₀ h) (a_of z₀) H := by
        by_contra hbad
        exact hnotN (subset_toMeasurable P_ref _ ⟨hFz.symm ▸ hz₀_good, by simpa [hFz] using hbad⟩)
      exact coordField_congr_restrict hsub_z0
        (hfits₀.2.2.2.2.2.2.2.2.2.2.1.mono (p.obsWin_points ▸ hfits₀.2.2.2.2.2.2.1))
        (hfits₀.2.2.2.2.2.2.2.2.2.2.2.1.mono (p.obsWin_points ▸ hfits₀.2.2.2.2.2.2.1))
        (fun z hz => (hfits₀.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 z (hfits₀.2.2.2.2.2.2.1 (p.obsWin_points ▸ hz))).1)
        (hfits₀.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.mono (p.obsWin_points ▸ hfits₀.2.2.2.2.2.2.1))
        hmaps0 (hok.2.1.mono p.obsWin_sub_H) (hok.2.2.mono p.obsWin_sub_H) h
    have hm_coord : Measurable (coordField p.obsWin (f_of z₀) (a_of z₀) (chi k) : Fld z₀.1 → Fld p.obsWin) :=
      N4_1.measurable_pullAdd (hfits₀.2.2.2.2.2.2.2.2.2.2.1.mono (p.obsWin_points ▸ hfits₀.2.2.2.2.2.2.1))
        (hfits₀.2.2.2.2.2.2.2.2.2.2.2.1.mono (p.obsWin_points ▸ hfits₀.2.2.2.2.2.2.1))
        hmaps0
        (fun z hz => (hfits₀.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 z (hfits₀.2.2.2.2.2.2.1 (p.obsWin_points ▸ hz))).1)
        (continuousOn_const.mul (hfits₀.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.mono (p.obsWin_points ▸ hfits₀.2.2.2.2.2.2.1)))
    have hm_shift : Measurable (fun u : Fld z₀.1 => shift u c_shift) := N25_2.measurable_add_fld _
    have hm_res : Measurable (restrictField (U := hWin) z₀.1) := N25_2.measurable_restrictField hsub_z0
    have hmap_shift := gffLaw_map_shift hfits₀.1 hm_z0_harm c_shift
    have hgff_A0 : ((gffLaw z₀.1 (fun w => m_z0 w + c_shift)).map
        (coordField p.obsWin (f_of z₀) (a_of z₀) (chi k))) A = 0 := by
      rw [← hmap_shift, Measure.map_map hm_coord hm_shift, ← hz₀_disint, Measure.map_map (hm_coord.comp hm_shift) hm_res]
      change (ν₀.map (fun h => φ₀ (restrictField z₀.1 h))) A = 0
      rw [← Measure.map_congr hTp_ae_φ₀, Measure.map_apply hTp_m hA]
      exact hA0_z₀
    exact (corridor_field_equiv hk hg.1.1 hfits₀
      (fun w hw => (hm_z0_harm w hw).add (InnerProductSpace.harmonicOnNhd_const c_shift w hw)) hmatched₀).2 hgff_A0
  -- 9. Deterministic fiber-determinacy `hEcor_det`, positivity, and a.e. properties on `E_cor_m`!
  have hEcor_pos : 0 < P_ref E_cor_m := by
    have hpos_g : 0 < P_ref (Ev_q q₀ ∩ G_full) := by
      have : P_ref (Ev_q q₀) ≤ P_ref (Ev_q q₀ ∩ G_full) + P_ref N_good :=
        (measure_mono fun h hh => by by_cases hg : h ∈ G_full; exact Or.inl ⟨hh, hg⟩; exact Or.inr (not_not.1 hg)).trans (measure_union_le _ _)
      rw [hN_good0, add_zero] at this; exact lt_of_lt_of_le hq₀_pos this
    exact lt_of_lt_of_le hpos_g (measure_mono_ae (hae_agree_Sgood.mono fun h hh hEv => (hh ⟨h, hEv, rfl⟩).1))
  have hEcor_det : ∀ h₁ h₂ : HField, h₁ ∈ E_cor_m → h₂ ∈ E_cor_m →
      A_u h₁ = A_u h₂ → A_L h₁ = A_L h₂ → A_R h₁ = A_R h₂ →
      EqOn (f₀ h₁) (f₀ h₂) H ∧ EqOn (a₀ h₁) (a₀ h₂) H ∧
      (S_L h₁).track s_L = (S_L h₂).track s_L ∧ (S_R h₁).track s_R = (S_R h₂).track s_R ∧
      (S_L h₁).W s_L = (S_L h₂).W s_L ∧ (S_R h₁).W s_R = (S_R h₂).W s_R := by
    intro h₁ h₂ hh₁ hh₂ hAu_eq' hAL_eq' hAR_eq'
    have hEf₁ := hh₁.1.1.1.1.1; have hEf₂ := hh₂.1.1.1.1.1
    have hGf₁ : h₁ ∈ G_full := hEf₁.1.2.1.1.1.1.1.1
    have hGf₂ : h₂ ∈ G_full := hEf₂.1.2.1.1.1.1.1.1
    have hp₁ := hGf_prop h₁ hGf₁; have hp₂ := hGf_prop h₂ hGf₂
    have hact₂ : ActiveCapSep (S_L h₂) (S_R h₂) t_L t_R := (hEact_iff h₂ hGf₂).1 hEf₂.1.2
    have hdisk₂ := (hdisk_iff h₂ hGf₂).1 hh₂.1.1.2
    have htrL : (S_L h₁).track s_L = (S_L h₂).track s_L :=
      htrack_eq_of_A hp₁.1 hp₁.2.2.1 hp₁.2.2.2.1 hp₁.2.2.2.2.1 hp₁.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.1
        hp₂.1 hp₂.2.2.1 hp₂.2.2.2.1 hp₂.2.2.2.2.1 hp₂.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.1
        hp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hAL_eq'
    have htrR : (S_R h₁).track s_R = (S_R h₂).track s_R :=
      htrack_eq_of_A hp₁.2.2.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.2.2.2.2.1
        hp₁.2.2.2.2.2.2.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.2.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hp₂.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.2.1
        hp₂.2.2.2.2.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hAR_eq'
    have h0L1 : (S_L h₁).η 0 = 0 := by have := hp₁.1.1.2.1; rwa [hp₁.2.2.1] at this
    have h0R1 : (S_R h₁).η 0 = 0 := by have := hp₁.2.2.2.2.2.2.2.1.1.2.1; rwa [hp₁.2.2.2.2.2.2.2.2.2.1] at this
    have htipL : (S_L h₁).η s_L = (S_L h₂).η s_L :=
      tip_eq_of_mem_subset_track hp₁.1.1.1 (eta_inj_of_simple hp₁.1 hp₁.2.2.1 hp₁.2.2.2.1 hp₁.2.2.2.2.1 hp₁.2.2.2.2.2.1) h0L1
        hp₂.1.1.1 (eta_inj_of_simple hp₂.1 hp₂.2.2.1 hp₂.2.2.2.1 hp₂.2.2.2.2.1 hp₂.2.2.2.2.2.1)
        N1_1.isOpen_H (by simp [H]) hact₂.2.2.1 (htrL.symm ▸ ⟨s_L, ⟨zero_le, le_rfl⟩, rfl⟩)
        (fun w hw => ⟨htrL ▸ hw.1, hw.2⟩)
    have htipR : (S_R h₁).η s_R = (S_R h₂).η s_R :=
      tip_eq_of_mem_subset_track hp₁.2.2.2.2.2.2.2.1.1.1
        (eta_inj_of_simple hp₁.2.2.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.2.2.2.2.2.2.1) h0R1
        hp₂.2.2.2.2.2.2.2.1.1.1
        (eta_inj_of_simple hp₂.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.2.2.2.1)
        N1_1.isOpen_H (by simp [H]) hact₂.2.2.2.1 (htrR.symm ▸ ⟨s_R, ⟨zero_le, le_rfl⟩, rfl⟩)
        (fun w hw => ⟨htrR ▸ hw.1, hw.2⟩)
    have hB_eq' : B_of h₁ = B_of h₂ := by
      dsimp only [B_of, Restart.prefixSet]; change Restart.fillH ((S_L h₁).track s_L ∪ (S_R h₁).track s_R) = _; rw [htrL, htrR]; rfl
    have hWL' : (S_L h₁).W s_L = (S_L h₂).W s_L :=
      hW_eq_of_track_tip hsL_pos hp₁.1 hp₁.2.1 hp₁.2.2.1 hp₁.2.2.2.1 hp₁.2.2.2.2.1
        hp₂.1 hp₂.2.1 hp₂.2.2.1 hp₂.2.2.2.1 hp₂.2.2.2.2.1 htrL htipL (htipL.symm ▸ hact₂.2.2.1)
    have hWR' : (S_R h₁).W s_R = (S_R h₂).W s_R :=
      hW_eq_of_track_tip hsR_pos hp₁.2.2.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.2.2.2.1
        hp₁.2.2.2.2.2.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.2.2.2.2.2.1
        hp₂.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.1
        hp₂.2.2.2.2.2.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.2.2.1 htrR htipR (htipR.symm ▸ hact₂.2.2.2.1)
    have huL' : uL_of h₁ = uL_of h₂ := by
      congr 1; funext n
      have htn : ∀ m, h₁ ∈ tipNear zTipL n m ↔ h₂ ∈ tipNear zTipL n m := fun m => by
        simp only [tipNear, mem_inter_iff, mem_setOf_eq, hGf₁, hGf₂, true_and, hB_eq', zTipL, htipL]
      have hidx : tipIdx zTipL n h₁ = tipIdx zTipL n h₂ := by simp only [tipIdx, htn]
      simp only [uStep, hidx, hB_eq', hGf₁, hGf₂, true_and]
    have huR' : uR_of h₁ = uR_of h₂ := by
      congr 1; funext n
      have htn : ∀ m, h₁ ∈ tipNear zTipR n m ↔ h₂ ∈ tipNear zTipR n m := fun m => by
        simp only [tipNear, mem_inter_iff, mem_setOf_eq, hGf₁, hGf₂, true_and, hB_eq', zTipR, htipR]
      have hidx : tipIdx zTipR n h₁ = tipIdx zTipR n h₂ := by simp only [tipIdx, htn]
      simp only [uStep, hidx, hB_eq', hGf₁, hGf₂, true_and]
    have hf₀' : EqOn (f₀ h₁) (f₀ h₂) H := fun z _ => by
      simp only [f₀, if_pos hEf₁, if_pos hEf₂, hB_eq', huL', huR']
    have ha₀' : EqOn (a₀ h₁) (a₀ h₂) H := fun z hz => by
      simp only [a₀, if_pos hEf₁, if_pos hEf₂, hB_eq', hf₀' hz]
    exact ⟨hf₀', ha₀', htrL, htrR, hWL', hWR'⟩
  have hEcor_props : ∀ᵐ h ∂P_ref.restrict E_cor_m,
      ActiveCapSep (S_L h) (S_R h) t_L t_R ∧
      points (A_L h) = H \ (H ∩ (S_L h).track s_L) ∧
      points (A_R h) = H \ (H ∩ (S_R h).track s_R) ∧
      points (A_u h) = H \ (H ∩ ((S_L h).track s_L ∪ (S_R h).track s_R)) ∧
      ConformalImage.IsHPHull (B_of h) ∧
      uL_of h < uR_of h ∧
      (∀ w ∈ H, ConformalImage.mapOut (B_of h) (f₀ h w) =
        (((uR_of h - uL_of h) / (x_max - x_min) : ℝ) : ℂ) * w +
          ((uL_of h - ((uR_of h - uL_of h) / (x_max - x_min)) * x_min : ℝ) : ℂ)) ∧
      Harmonic (points (A_u h)) (hvalue (M_u h)) ∧
      DifferentiableOn ℂ (f₀ h) H ∧ BijOn (f₀ h) H (H \ B_of h) ∧
      (∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
        f_ext (x_min : ℂ) = (S_L h).η s_L ∧ f_ext (x_max : ℂ) = (S_R h).η s_R ∧
        MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (x_min - δ_col) (x_min + δ_col)) H ∧
        MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (x_max - δ_col) (x_max + δ_col)) H) ∧
      Lift H (f₀ h) (a₀ h) ∧
      (∀ w ∈ H, a₀ h w = -(RLC.G8Det.Late.canonDerivLog (B_of h) (f₀ h w)).im) ∧
      (∀ t ∈ Ioo (x_min - δ_col) (x_min + δ_col),
        Tendsto (fun z =>
          hvalue (M_u h) (f₀ h z) +
            chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_L h).track s_L)) (f₀ h z)).im -
            Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_L h).track s_L)) (f₀ h z) - ((S_L h).W s_L : ℂ)))
          (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      (∀ t ∈ Ioo (x_max - δ_col) (x_max + δ_col),
        Tendsto (fun z =>
          hvalue (M_u h) (f₀ h z) - d +
            chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_R h).track s_R)) (f₀ h z)).im -
            Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_R h).track s_R)) (f₀ h z) - ((S_R h).W s_R : ℂ)))
          (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      (S_L h).generated ∧ Continuous (S_L h).W ∧ (S_L h).W 0 = 0 ∧ (S_L h).life = ⊤ ∧
      (S_L h).path.Simple ∧ halfChord (S_L h).path ∧ MapsTo (S_L h).path.run (Ioo 0 1) half ∧
      (S_R h).generated ∧ Continuous (S_R h).W ∧ (S_R h).W 0 = 0 ∧ (S_R h).life = ⊤ ∧
      (S_R h).path.Simple ∧ halfChord (S_R h).path ∧ MapsTo (S_R h).path.run (Ioo 0 1) half ∧
      Pasted (S_L h).path (S_R h).path .right ∧ Pasted (S_R h).path (S_L h).path .left := by
    refine ae_restrict_of_forall_mem hEcor_m fun h hh => ?_
    have htip_m := hh.1.1.1
    have hEf := htip_m.1.1
    have hGf : h ∈ G_full := hEf.1.2.1.1.1.1.1.1
    have hp := hGf_prop h hGf
    have hact : ActiveCapSep (S_L h) (S_R h) t_L t_R := (hEact_iff h hGf).1 hEf.1.2
    have hfp := hf₀_props h hEf
    have hB_h := hB_hull_Gf h hGf
    have hmo_f₀ : ∀ w ∈ H, ConformalImage.mapOut (B_of h) (f₀ h w) =
        (((uR_of h - uL_of h) / (x_max - x_min) : ℝ) : ℂ) * w +
          ((uL_of h - ((uR_of h - uL_of h) / (x_max - x_min)) * x_min : ℝ) : ℂ) := fun w hw => by
      simp only [f₀, if_pos hEf]
      exact (ConformalImage.isMapOut_mapOut hB_h).1.2.rightInvOn_invFunOn
        (by change 0 < _; simp [Complex.mul_im]; exact mul_pos (div_pos (sub_pos.2 hEf.2) (sub_pos.2 hxmin)) hw)
    -- Extract `Tendsto` from dense-strip inequalities `E_limL_bare` / `E_limR_bare`!
    have hlim_from_strip : ∀ (x₀ : ℝ) (D : SepDisk) (hDv : D.valid) (g_fn : ℂ → ℝ) (f_ext : ℂ → ℂ),
        ContinuousOn g_fn H → ContinuousOn f_ext Hbar → EqOn f_ext (f₀ h) H →
        (∀ m : ℕ, ∃ N : ℕ, ∀ idx ∈ StripOf x₀ m N, |g_fn (denseHPt idx)| < 1 / ((m : ℝ) + 1) ∧
          f₀ h (denseHPt idx) ∈ Metric.ball D.center ((D.rad : ℝ) * 3 / 4)) →
        (∀ t ∈ Ioo (x₀ - δ_col) (x₀ + δ_col), f_ext (t : ℂ) ∈ H ∧ Tendsto g_fn (𝓝[H] (t : ℂ)) (𝓝 0)) := by
      intro x₀ D hDv g_fn f_ext hg_cont hfext_c hfext_eq hstrip t ht
      have ht_dist : 0 < min (t - (x₀ - δ_col)) ((x₀ + δ_col) - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
      have hball_t : f_ext (t : ℂ) ∈ H := by
        obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (show 0 < min (t - (x₀ - δ_col)) ((x₀ + δ_col) - t) / 2 by positivity)
        obtain ⟨N₀, hN₀⟩ := hstrip m₀
        have hseq : ∀ j : ℕ, ∃ idx, idx ∈ StripOf x₀ m₀ N₀ ∧ ‖denseHPt idx - (t : ℂ)‖ < 1 / ((j : ℝ) + 1) := fun j => by
          let r_j := min (min (t - (x₀ - δ_col)) ((x₀ + δ_col) - t) / 4) (min (1 / (2 * ((N₀ : ℝ) + 1))) (1 / (2 * ((j : ℝ) + 1))))
          have hr_j : 0 < r_j := lt_min (by positivity) (lt_min (by positivity) (by positivity))
          obtain ⟨idx, hidx⟩ := dense_range_denseHPt ((t : ℂ) + (r_j / 2 : ℂ) * Complex.I) (by change 0 < _; simp; positivity) (r_j / 4) (by positivity)
          refine ⟨idx, ?_, ?_⟩
          · have hre_d : |(denseHPt idx).re - t| < r_j / 4 := by
              have h1 := Complex.abs_re_le_norm (denseHPt idx - ((t : ℂ) + (r_j / 2 : ℂ) * Complex.I))
              simpa using h1.trans_lt hidx
            have him_d : |(denseHPt idx).im - r_j / 2| < r_j / 4 := by
              have h1 := Complex.abs_im_le_norm (denseHPt idx - ((t : ℂ) + (r_j / 2 : ℂ) * Complex.I))
              simpa using h1.trans_lt hidx
            have hr1 : r_j ≤ (t - (x₀ - δ_col)) / 4 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
            have hr2 : r_j ≤ ((x₀ + δ_col) - t) / 4 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
            have hr3 : r_j ≤ 1 / (2 * ((N₀ : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
            exact ⟨by linarith [(abs_lt.1 hre_d).1, hm₀.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))],
                   by linarith [(abs_lt.1 hre_d).2, hm₀.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))],
                   by linarith [(abs_lt.1 him_d).2]⟩
          · calc ‖denseHPt idx - (t : ℂ)‖ ≤ ‖denseHPt idx - ((t : ℂ) + (r_j / 2 : ℂ) * Complex.I)‖ + ‖((r_j / 2 : ℂ) * Complex.I)‖ := by
                  simpa [sub_sub] using norm_sub_le_norm_sub_add_norm_sub (denseHPt idx) ((t : ℂ) + (r_j / 2 : ℂ) * Complex.I) (t : ℂ)
              _ < r_j / 4 + r_j / 2 := add_lt_add_of_lt_of_le hidx (by simp [abs_of_pos hr_j])
              _ ≤ 1 / ((j : ℝ) + 1) := by have : r_j ≤ 1 / (2 * ((j : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _); linarith
        choose idx_j hidx_in hidx_d using hseq
        have hlim_z : Tendsto (fun j => denseHPt (idx_j j)) atTop (𝓝[Hbar] (t : ℂ)) :=
          tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.2 fun ε hε => by
            obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
            exact Filter.eventually_atTop.2 ⟨J, fun j hJj => by
              rw [dist_eq_norm]; exact (hidx_d j).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hJj 1)) hJ)⟩,
            Eventually.of_forall fun j => H_subset_Hbar (denseHPt_mem_H (idx_j j))⟩
        have hlim_f := (hfext_c (t : ℂ) (by change 0 ≤ ((t : ℂ)).im; simp)).tendsto.comp hlim_z
        have hmem_cb : f_ext (t : ℂ) ∈ Metric.closedBall D.center ((D.rad : ℝ) * 3 / 4) :=
          Metric.isClosed_closedBall.mem_of_tendsto hlim_f (Eventually.of_forall fun j => by
            rw [Function.comp_apply, hfext_eq (denseHPt_mem_H (idx_j j))]
            exact Metric.ball_subset_closedBall (hN₀ (idx_j j) (hidx_in j)).2)
        exact D.cball_subset_H hDv (Metric.closedBall_subset_closedBall (by linarith [hDv.1]) hmem_cb)
      refine ⟨hball_t, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (show 0 < ε / 2 by positivity) (show 0 < min (t - (x₀ - δ_col)) ((x₀ + δ_col) - t) / 2 by positivity))
      obtain ⟨N, hN⟩ := hstrip m
      let r_loc := min (min (t - (x₀ - δ_col)) ((x₀ + δ_col) - t) / 4) (1 / (2 * ((N : ℝ) + 1)))
      have hr_loc : 0 < r_loc := lt_min (by positivity) (by positivity)
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_loc)), self_mem_nhdsWithin] with z hzb hzH
      rw [Real.dist_eq, sub_zero]
      -- By continuity of `g_fn` at `z ∈ H` and density of `denseHPt` in `H`, `|g_fn z| ≤ 1 / (m + 1) < ε`!
      have hre_l : x₀ - δ_col + 1 / ((m : ℝ) + 1) < z.re := by
        have h1 : |z.re - t| < r_loc := (Complex.abs_re_le_norm (z - (t : ℂ))).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hzb)
        have h2 : 1 / ((m : ℝ) + 1) < (t - (x₀ - δ_col)) / 2 := hm.trans_le ((min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
        have h3 : r_loc ≤ (t - (x₀ - δ_col)) / 4 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        linarith [(abs_lt.1 h1).1]
      have hre_r : z.re < x₀ + δ_col - 1 / ((m : ℝ) + 1) := by
        have h1 : |z.re - t| < r_loc := (Complex.abs_re_le_norm (z - (t : ℂ))).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hzb)
        have h2 : 1 / ((m : ℝ) + 1) < ((x₀ + δ_col) - t) / 2 := hm.trans_le ((min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
        have h3 : r_loc ≤ ((x₀ + δ_col) - t) / 4 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
        linarith [(abs_lt.1 h1).2]
      have him_u : z.im < 1 / ((N : ℝ) + 1) := by
        have h1 : |z.im| < r_loc := (Complex.abs_im_le_norm (z - (t : ℂ))).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hzb)
        have h2 : r_loc ≤ 1 / (2 * ((N : ℝ) + 1)) := min_le_right _ _
        linarith [(abs_lt.1 h1).2, show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
      have hle : |g_fn z| ≤ 1 / ((m : ℝ) + 1) := by
        have hopen_s : IsOpen {w : ℂ | w ∈ H ∧ x₀ - δ_col + 1 / ((m : ℝ) + 1) < w.re ∧ w.re < x₀ + δ_col - 1 / ((m : ℝ) + 1) ∧ w.im < 1 / ((N : ℝ) + 1)} :=
          N1_1.isOpen_H.inter ((isOpen_lt continuous_const Complex.continuous_re).inter
            ((isOpen_lt Complex.continuous_re continuous_const).inter (isOpen_lt Complex.continuous_im continuous_const)))
        obtain ⟨ρz, hρz, hρz_sub⟩ := Metric.isOpen_iff.1 hopen_s z ⟨hzH, hre_l, hre_r, him_u⟩
        have hcont_z := (hg_cont z hzH).continuousAt (N1_1.isOpen_H.mem_nhds hzH)
        by_contra hgt; push_neg at hgt
        obtain ⟨ρc, hρc, hρc_sub⟩ := Metric.continuousAt_iff.1 hcont_z (|g_fn z| - 1 / ((m : ℝ) + 1)) (sub_pos.2 hgt)
        obtain ⟨idx, hidx⟩ := dense_range_denseHPt z hzH (min ρz ρc) (lt_min hρz hρc)
        have hmem_s := hρz_sub (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hidx.trans_le (min_le_left _ _)))
        have hlt_m := (hN idx ⟨hmem_s.2.1, hmem_s.2.2.1, hmem_s.2.2.2⟩).1
        have hdist_g := hρc_sub (show dist (denseHPt idx) z < ρc by rw [dist_eq_norm]; exact hidx.trans_le (min_le_right _ _))
        rw [Real.dist_eq] at hdist_g
        linarith [abs_sub_abs_le_abs_sub (g_fn z) (g_fn (denseHPt idx)), abs_sub_comm (g_fn (denseHPt idx)) (g_fn z)]
      exact hle.trans_lt (hm.trans_le ((min_le_left _ _).trans (by linarith)))
    have hex_ext : ∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
        f_ext (x_min : ℂ) = (S_L h).η s_L ∧ f_ext (x_max : ℂ) = (S_R h).η s_R := by
      have h0L_e : (S_L h).η 0 = 0 := by have := hp.1.1.2.1; rw [hp.2.2.1] at this; exact this
      have h0R_e : (S_R h).η 0 = 0 := by have := hp.2.2.2.2.2.2.2.1.1.2.1; rw [hp.2.2.2.2.2.2.2.2.2.1] at this; exact this
      obtain ⟨_, _, _, _, ψ_h, _, _, hψ_cont, hψ_bij, hgB_ψ, _⟩ :=
        exists_twoSlit_retChart_both hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
          hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.1 hact
      let a_aff := (uR_of h - uL_of h) / (x_max - x_min)
      let b_aff := uL_of h - a_aff * x_min
      have ha_pos : 0 < a_aff := div_pos (sub_pos.2 hEf.2) (sub_pos.2 hxmin)
      let f_ext : ℂ → ℂ := fun z => ψ_h ((a_aff : ℂ) * z + (b_aff : ℂ))
      have hfext_cont : ContinuousOn f_ext Hbar :=
        hψ_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn fun z hz => by
          change 0 ≤ _; simp [Complex.mul_im]; exact mul_nonneg ha_pos.le hz
      have hfext_eq : EqOn f_ext (f₀ h) H := fun z hz => by
        have hwH : (a_aff : ℂ) * z + (b_aff : ℂ) ∈ H := by change 0 < _; simp [Complex.mul_im]; exact mul_pos ha_pos hz
        have hconf := (ConformalImage.isMapOut_mapOut hB_h).1
        have h1 : ConformalImage.mapOut (B_of h) (f_ext z) = (a_aff : ℂ) * z + (b_aff : ℂ) := hgB_ψ _ hwH
        have h2 : ConformalImage.mapOut (B_of h) (f₀ h z) = (a_aff : ℂ) * z + (b_aff : ℂ) := hmo_f₀ z hz
        exact hconf.2.injOn (hψ_bij.mapsTo hwH) (hfp.2.2.1.mapsTo hz) (h1.trans h2.symm)
      have hlim_seq_L : Tendsto (fun n : ℕ => f₀ h ((x_min : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I)) atTop (𝓝 ((S_L h).η s_L)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := mem_iUnion.1 (mem_iInter.1 htip_m.1.2 k)
        exact Filter.eventually_atTop.2 ⟨N, fun n hNn => by rw [dist_eq_norm]; exact (mem_iInter.1 hN n hNn).trans hk⟩
      have hlim_seq_R : Tendsto (fun n : ℕ => f₀ h ((x_max : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I)) atTop (𝓝 ((S_R h).η s_R)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := mem_iUnion.1 (mem_iInter.1 htip_m.2 k)
        exact Filter.eventually_atTop.2 ⟨N, fun n hNn => by rw [dist_eq_norm]; exact (mem_iInter.1 hN n hNn).trans hk⟩
      have hlim_ext_L : Tendsto (fun n : ℕ => f₀ h ((x_min : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I)) atTop (𝓝 (f_ext (x_min : ℂ))) := by
        have h1 : Tendsto (fun n : ℕ => f_ext ((x_min : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I)) atTop (𝓝 (f_ext (x_min : ℂ))) :=
          (hfext_cont (x_min : ℂ) (by change 0 ≤ ((x_min : ℂ)).im; simp)).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds.add
              ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat |>.mul tendsto_const_nhds)),
              Eventually.of_forall fun n => by change 0 ≤ _; simp; positivity⟩)
        exact h1.congr fun n => hfext_eq (by change 0 < _; simp; positivity)
      have hlim_ext_R : Tendsto (fun n : ℕ => f₀ h ((x_max : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I)) atTop (𝓝 (f_ext (x_max : ℂ))) := by
        have h1 : Tendsto (fun n : ℕ => f_ext ((x_max : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I)) atTop (𝓝 (f_ext (x_max : ℂ))) :=
          (hfext_cont (x_max : ℂ) (by change 0 ≤ ((x_max : ℂ)).im; simp)).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds.add
              ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat |>.mul tendsto_const_nhds)),
              Eventually.of_forall fun n => by change 0 ≤ _; simp; positivity⟩)
        exact h1.congr fun n => hfext_eq (by change 0 < _; simp; positivity)
      exact ⟨f_ext, hfext_cont, hfext_eq, tendsto_nhds_unique hlim_ext_L hlim_seq_L, tendsto_nhds_unique hlim_ext_R hlim_seq_R⟩
    obtain ⟨f_ext, hfext_c, hfext_eq, hfext_L, hfext_R⟩ := hex_ext
    have hAL_hull := N29_3.isHPHull hp.1.1.1 (by have := hp.1.1.2.1; rwa [hp.2.2.1] at this) s_L
    have hAR_hull := N29_3.isHPHull hp.2.2.2.2.2.2.2.1.1.1 (by have := hp.2.2.2.2.2.2.2.1.1.2.1; rwa [hp.2.2.2.2.2.2.2.2.2.1] at this) s_R
    have hlimL_res := hlim_from_strip x_min D_L0 q₀.2.1
      (fun z => hvalue (M_u h) (f₀ h z) +
        chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_L h).track s_L)) (f₀ h z)).im -
        Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_L h).track s_L)) (f₀ h z) - ((S_L h).W s_L : ℂ)))
      f_ext
      (by
        have hc1 := (N25_2.continuousOn_of_harmonic hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).comp hfp.1.continuousOn
          (fun z hz => by rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hfp.2.2.1.mapsTo hz).1, fun hm => (hfp.2.2.1.mapsTo hz).2 (Restart.subset_fillH hm)⟩)
        have hc2 := continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
          ((RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hAL_hull).1.1.continuousOn.comp hfp.1.continuousOn
            fun z hz => ⟨(hfp.2.2.1.mapsTo hz).1, fun hm => (hfp.2.2.1.mapsTo hz).2 (Restart.fillH_mono (fun _ hw => Or.inl hw) hm)⟩))
        have hc3 := hbare_cont.comp (((ConformalImage.isMapOut_mapOut hAL_hull).1.1.continuousOn.comp hfp.1.continuousOn
            fun z hz => ⟨(hfp.2.2.1.mapsTo hz).1, fun hm => (hfp.2.2.1.mapsTo hz).2 (Restart.fillH_mono (fun _ hw => Or.inl hw) hm)⟩).sub continuousOn_const)
            fun z hz => Restart.sub_ofReal_mem_H ((ConformalImage.isMapOut_mapOut hAL_hull).1.2.mapsTo
              ⟨(hfp.2.2.1.mapsTo hz).1, fun hm => (hfp.2.2.1.mapsTo hz).2 (Restart.fillH_mono (fun _ hw => Or.inl hw) hm)⟩) _
        exact (hc1.add hc2).sub hc3)
      hfext_c hfext_eq (fun m => by
        obtain ⟨N, hN⟩ := mem_iUnion.1 (mem_iInter.1 hh.1.2 m)
        exact ⟨N, fun idx hidx => by simpa only [indicator_of_mem hEf] using mem_iInter₂.1 hN idx hidx⟩)
    have hlimR_res := hlim_from_strip x_max D_R0 q₀.2.2.1
      (fun z => hvalue (M_u h) (f₀ h z) - d +
        chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_R h).track s_R)) (f₀ h z)).im -
        Word.bare.mean k (ConformalImage.mapOut (Restart.fillH ((S_R h).track s_R)) (f₀ h z) - ((S_R h).W s_R : ℂ)))
      f_ext
      (by
        have hc1 := ((N25_2.continuousOn_of_harmonic hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).comp hfp.1.continuousOn
          (fun z hz => by rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hfp.2.2.1.mapsTo hz).1, fun hm => (hfp.2.2.1.mapsTo hz).2 (Restart.subset_fillH hm)⟩)).sub continuousOn_const
        have hc2 := continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
          ((RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hAR_hull).1.1.continuousOn.comp hfp.1.continuousOn
            fun z hz => ⟨(hfp.2.2.1.mapsTo hz).1, fun hm => (hfp.2.2.1.mapsTo hz).2 (Restart.fillH_mono (fun _ hw => Or.inr hw) hm)⟩))
        have hc3 := hbare_cont.comp (((ConformalImage.isMapOut_mapOut hAR_hull).1.1.continuousOn.comp hfp.1.continuousOn
            fun z hz => ⟨(hfp.2.2.1.mapsTo hz).1, fun hm => (hfp.2.2.1.mapsTo hz).2 (Restart.fillH_mono (fun _ hw => Or.inr hw) hm)⟩).sub continuousOn_const)
            fun z hz => Restart.sub_ofReal_mem_H ((ConformalImage.isMapOut_mapOut hAR_hull).1.2.mapsTo
              ⟨(hfp.2.2.1.mapsTo hz).1, fun hm => (hfp.2.2.1.mapsTo hz).2 (Restart.fillH_mono (fun _ hw => Or.inr hw) hm)⟩) _
        exact (hc1.add hc2).sub hc3)
      hfext_c hfext_eq (fun m => by
        obtain ⟨N, hN⟩ := mem_iUnion.1 (mem_iInter.1 hh.2 m)
        exact ⟨N, fun idx hidx => by simpa only [indicator_of_mem hEf] using mem_iInter₂.1 hN idx hidx⟩)
    exact ⟨hact, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB_h, hEf.2, hmo_f₀, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hfp.1, hfp.2.2.1,
      ⟨f_ext, hfext_c, hfext_eq, hfext_L, hfext_R,
        fun _ ⟨t, ht, rfl⟩ => (hlimL_res t ht).1, fun _ ⟨t, ht, rfl⟩ => (hlimR_res t ht).1⟩,
      hfp.2.2.2.1, fun _ _ => if_pos hEf, fun t ht => (hlimL_res t ht).2, fun t ht => (hlimR_res t ht).2,
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hmap_cor_m : ∀ z : ℂ, Measurable ({h | h ∈ E_cor_m ∧ z ∈ H \ B_of h}.indicator fun h => ConformalImage.mapOut (B_of h) z) := fun z => by
    have heq : {h | h ∈ E_cor_m ∧ z ∈ H \ B_of h}.indicator (fun h => ConformalImage.mapOut (B_of h) z) =
        E_cor_m.indicator ({h | h ∈ G_full ∧ z ∈ H \ B_of h}.indicator fun h => ConformalImage.mapOut (B_of h) z) := funext fun h => by
      by_cases hc : h ∈ E_cor_m
      · simp only [indicator_of_mem hc]; have hg : h ∈ G_full := hc.1.1.1.1.1.1.2.1.1.1.1.1.1
        by_cases hz : z ∈ H \ B_of h <;> simp [hc, hg, hz]
      · simp [hc]
    rw [heq]; exact (hmap_m z).indicator hEcor_m
  have hALR_cor_eq : ∀ h ∈ E_cor_m,
      points (A_L h) = H \ (H ∩ (S_L h).track s_L) ∧
      points (A_R h) = H \ (H ∩ (S_R h).track s_R) := fun h hc => by
    have hp := hGfull_props h hc.1.1.1.1.1.1.2.1.1.1.1.1.1
    exact ⟨hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  exact ⟨t_L, t_R, δ_col, E_cor_m, A_L, A_R, A_u, M_u, f₀, a₀, uL_of, uR_of,
    htL_pos, htR_pos, q₀.2.2.2.2.2.2.2.1, hEcor_m, hEcor_pos,
    hAL_m, hAR_m, rfl, hMu_m, hAL_sub, hAR_sub, hLE_L, ⟨M_R, hLM_R⟩, hLM_u,
    huL_m, huR_m, hf₀_m_H, hALR_cor_eq, hmap_cor_m, hEcor_det, hEcor_props, hTp_all⟩

end IGBlueprint.Lib.N27_4
