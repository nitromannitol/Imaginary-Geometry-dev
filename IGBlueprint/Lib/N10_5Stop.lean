import IGBlueprint.Lib.N10_5Power
import IGBlueprint.Lib.N2_6NoLeft

/-!
# Node 10.5: optional stopping for the weighted power test

The localization of node 2.6 (`N2_6.Proc.sig`, keep sets, announcing times) is reused with the
weighted test `wobs D ε a = G^ε (obs D + a)` of `N10_5Power`, whose left offset weights and clock
weight are zero (`D.l = 0`, `D.k = 0`); the coordinate density keeps the actual left weights.

* `ae_itoGen_wobs_le`: the generator is nonpositive for almost every time up to `sig`, when the
  left mark `jM` is the nearest one and the effective left weight is at least `q/2 - 2` along the
  path (`EffLeft`);
* `measurable_wobs`, `integral_wobs_le`: optional stopping, `E[wobs(σ)] ≤ wobs(z₀)`;
* `eventually_le_sig`: before the lifetime, a time with ratio above `η` up to it is eventually
  below the localizing times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open N2_6

variable {nL nR : ℕ} {Ω : Type*} {S : Proc Ω nL nR} {G : Set Ω} {T : ℕ → Ω → ℝ≥0}
  {D : ObsData nL nR} {ε : ℝ} {n m : ℕ}

/-- The effective left weight condition along a path, for the nearest left mark `jM`. -/
def EffLeft (S : Proc Ω nL nR) (jM : Fin nL) : Prop :=
  ∀ ω, S.Path ω → ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω → S.VL jM t ω < S.W t ω →
    S.q / 2 - 2 ≤ (S.W t ω - S.VL jM t ω) * ∑ j, S.ρL j / (S.W t ω - S.VL j t ω)

/-- **The generator of the weighted test is nonpositive** for almost every time up to `sig`. -/
theorem ae_itoGen_wobs_le {ew a : ℝ} (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hX0 : ((((0 : ℝ), S.xL, S.xR), 0) : Co nL nR × ℝ) ∉
      InteractingSLE.Zhan.exitSet (obsRegion D) (gauge D) (-ε) n)
    (hDq : D.q = S.q) (hDl : D.l = 0) (hDk : D.k = 0) (hDρ : D.ρ = S.ρR) (hDη : D.η = ε)
    (hiP : ∀ i, i ≤ D.iP) (hjM : ∀ j, D.jM ≤ j) (hE : EffLeft S D.jM)
    (hp : 0 < D.p) (hp1 : D.p < 1) (hη : 0 < D.η) (hη1 : D.η ≤ 1) (hθ : 0 < D.θ)
    (hc : ∑ i, D.ρ i ≤ -2) (ha : 0 ≤ a) (hew : 0 ≤ ew)
    (hεY : ew * (1 + ∑ i, |D.ρ i| + a) * 4 ≤ D.q * D.p * (1 - D.p)) (ω : Ω) :
    ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (S.sig D G T ε n m ω))),
      InteractingSLE.Ito.itoGen (wobs D ew a) (S.Lam G (T m) s.toNNReal ω, S.Bg G s.toNNReal ω)
        (S.lamG G s ω) ≤ 0 := by
  by_cases hω : ω ∈ G
  swap
  · rw [Proc.sig_of_not hω]
    have h0 : volume (Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ)) = 0 := by simp
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with s hs h
    exact absurd h hs
  obtain ⟨hpath, -, hTm⟩ := hG ω hω
  have hpath' := hpath
  obtain ⟨-, -, -, -, -, -, hanti, hLw, hwR, hmono, -, -, -, -, -, hcolL, hcolR, -⟩ := hpath
  have hnull : ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
      (∀ j, S.W s.toNNReal ω ≠ S.VL j s.toNNReal ω) ∧
        ∀ i, S.W s.toNNReal ω ≠ S.VR i s.toNNReal ω := by
    have hL : ∀ j, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
        S.W s.toNNReal ω ≠ S.VL j s.toNNReal ω := fun j => by
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) (hcolL j)
      simp only [mem_setOf_eq, not_forall, not_not] at hs
      obtain ⟨h0, hζ, he⟩ := hs
      exact ⟨h0, hζ, he⟩
    have hR : ∀ i, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
        S.W s.toNNReal ω ≠ S.VR i s.toNNReal ω := fun i => by
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) (hcolR i)
      simp only [mem_setOf_eq, not_forall, not_not] at hs
      obtain ⟨h0, hζ, he⟩ := hs
      exact ⟨h0, hζ, he⟩
    filter_upwards [ae_all_iff.2 hL, ae_all_iff.2 hR] with s h1 h2 h0 hζ
    exact ⟨fun j => h1 j h0 hζ, fun i => h2 i h0 hζ⟩
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [hnull] with s hs hsI
  set t := s.toNNReal with htdef
  have hts : t ≤ S.sig D G T ε n m ω := Real.toNNReal_le_iff_le_coe.2 hsI.2
  have htT : t ≤ T m ω := hts.trans (Proc.sig_le_T D ε n m ω)
  have htζ : (t : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 htT) (hTm m)
  have hs' := hs hsI.1 htζ
  have hkeep := Proc.mem_keepSet_of_le_sig D ε n m hq hG hX0 hts
  have hU : (S.Lam G (T m) t ω, S.Bg G t ω) ∈ obsRegion D :=
    InteractingSLE.Zhan.mem_of_one_div_le_infDist hkeep.1
  have hWz : oW D (S.Lam G (T m) t ω, S.Bg G t ω) = S.W t ω := by
    rw [Proc.Lam_of_le hω htT]
    simp only [oW, Proc.cof, Proc.Bg, hω, ↓reduceIte, hDq, sub_add_cancel]
  have eR : ∀ i, (S.Lam G (T m) t ω).2.2 i = S.VR i t ω := fun i => by
    rw [Proc.Lam_of_le hω htT]; rfl
  have eL : ∀ j, (S.Lam G (T m) t ω).2.1 j = S.VL j t ω := fun j => by
    rw [Proc.Lam_of_le hω htT]; rfl
  have hlam : S.lamG G s ω = lamA D S.ρL (S.Lam G (T m) t ω, S.Bg G t ω) := by
    simp only [Proc.lamG, hω, ↓reduceIte, lamA, Proc.lamc]
    simp only [← htdef, hWz, eR, eL, hDρ]
  have hMW : oM D (S.Lam G (T m) t ω, S.Bg G t ω) < oW D (S.Lam G (T m) t ω, S.Bg G t ω) := by
    simp only [oM, hWz, eL]
    have h : S.VL D.jM t ω ≤ S.W t ω := hLw t htζ D.jM
    exact lt_of_le_of_ne h (Ne.symm (hs'.1 D.jM))
  have hηx : D.η ≤ oN D (S.Lam G (T m) t ω, S.Bg G t ω) /
      oG D (S.Lam G (T m) t ω, S.Bg G t ω) := by
    rw [hDη]
    exact Proc.le_ratio_of_mem_keepSet D ε n hkeep
  have hR : ∀ i, oW D (S.Lam G (T m) t ω, S.Bg G t ω) < (S.Lam G (T m) t ω, S.Bg G t ω).1.2.2 i ∧
      (S.Lam G (T m) t ω, S.Bg G t ω).1.2.2 i ≤ oP D (S.Lam G (T m) t ω, S.Bg G t ω) := by
    intro i
    simp only [oP, hWz, eR]
    have h1 : S.W t ω ≤ S.VR i t ω := hwR t htζ i
    have h2 : S.VR i t ω ≤ S.VR D.iP t ω := hmono t htζ (hiP i)
    exact ⟨lt_of_le_of_ne h1 (hs'.2 i), h2⟩
  have ho : D.q / 2 - 2 ≤ (oW D (S.Lam G (T m) t ω, S.Bg G t ω) -
      oM D (S.Lam G (T m) t ω, S.Bg G t ω)) * ∑ j, S.ρL j /
        (oW D (S.Lam G (T m) t ω, S.Bg G t ω) - (S.Lam G (T m) t ω, S.Bg G t ω).1.2.1 j) := by
    have hM' : S.VL D.jM t ω < S.W t ω := by
      have := hMW
      simp only [oM, hWz, eL] at this
      exact this
    simp only [oM, hWz, eL, hDq]
    exact hE ω hpath' t htζ hM'
  rw [hlam]
  exact itoGen_wobs_le D S.ρL hDl hDk (by rw [hDq]; exact hq) hp hp1 hη hη1 hθ hc ha hew hεY hU
    hMW hηx hR ho

theorem measurable_wobs (ew a : ℝ) : Measurable (wobs D ew a) := by
  have hG : Measurable (oG D) := (contDiff_oG D (n := 0)).continuous.measurable
  exact (hG.pow_const _).mul ((measurable_obs D).add_const _)

/-- **Optional stopping for the weighted test.** -/
theorem integral_wobs_le {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓖 : Filtration ℝ≥0 mΩ} {ew a : ℝ}
    (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω) (hGm : MeasurableSet[𝓖 0] G)
    (hW : InteractingSLE.AdaptedBefore 𝓖 S.ζ S.W)
    (hVL : ∀ j, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VL j))
    (hVR : ∀ i, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VR i))
    (hBm : ∀ t, Measurable[𝓖 t] (S.B t))
    (hBg : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hT : ∀ m, IsStoppingTime 𝓖 fun ω => (T m ω : WithTop ℝ≥0))
    (hX0 : S.z0 ∉ InteractingSLE.Zhan.exitSet (obsRegion D) (gauge D) (-ε) n)
    (hDq : D.q = S.q) (hDl : D.l = 0) (hDk : D.k = 0) (hDρ : D.ρ = S.ρR) (hDη : D.η = ε)
    (hiP : ∀ i, i ≤ D.iP) (hjM : ∀ j, D.jM ≤ j) (hE : EffLeft S D.jM)
    (hp : 0 < D.p) (hp1 : D.p < 1) (hη : 0 < D.η) (hη1 : D.η ≤ 1) (hθ : 0 < D.θ)
    (hc : ∑ i, D.ρ i ≤ -2) (ha : 0 ≤ a) (hew : 0 ≤ ew)
    (hεY : ew * (1 + ∑ i, |D.ρ i| + a) * 4 ≤ D.q * D.p * (1 - D.p)) :
    Integrable (fun ω => wobs D ew a (S.Zs D G T ε n ω)) P ∧
      ∫ ω, wobs D ew a (S.Zs D G T ε n ω) ∂P ≤ wobs D ew a S.z0 := by
  have hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T n) t) :=
    Proc.measurable_Lam hW hVL hVR hBm hGm hG (hT n)
  have hσ : IsStoppingTime 𝓖 fun ω => (S.sig D G T ε n n ω : WithTop ℝ≥0) :=
    Proc.isStoppingTime_sig D ε n n hBg hG hGm hΛm (hT n)
  have hZm : Measurable (S.Zs D G T ε n) :=
    Proc.measurable_Zs hG hGm hW hVL hVR hBm hBg hT
  have hwm : Measurable fun ω => wobs D ew a (S.Zs D G T ε n ω) :=
    (measurable_wobs ew a).comp hZm
  have hcd : ContDiffOn ℝ 3 (wobs D ew a) (obsRegion D) := fun z hz =>
    (((contDiff_oG D).contDiffAt.rpow_const_of_ne hz.1.ne').mul
      ((contDiffAt_obs D hθ hz).add contDiffAt_const)).contDiffWithinAt
  have hOS := integral_stopped_le_of_drift (P := P) (𝓖 := 𝓖) (B := S.Bg G) (U := obsRegion D)
    (Φ := wobs D ew a) (Kc := InteractingSLE.Zhan.keepSet (obsRegion D) (gauge D) (-ε) n)
    (σ := fun ω => S.sig D G T ε n n ω) (N := (n : ℝ≥0)) (Λ := S.Lam G (T n)) (lam := S.lamG G)
    (z₀ := S.z0)
    hBg (Proc.continuous_Bg hG) (isOpen_obsRegion D) hcd
    (InteractingSLE.Zhan.isCompact_keepSet (continuousOn_gauge D))
    InteractingSLE.Zhan.keepSet_subset hσ (fun ω => Proc.sig_le_n D ε n n ω)
    (Proc.measurable_Lam_stopped hG hσ n hΛm)
    (fun ω => Proc.intervalIntegrable_lamG hG n ω (Proc.sig_le_T D ε n n ω))
    (fun ω t ht => Proc.Lam_eq hq hG n ω t (ht.trans (Proc.sig_le_T D ε n n ω)))
    (Proc.integral_norm_lamG_le (m := n) hq hG hX0)
    (fun ω t ht => Proc.mem_keepSet_of_le_sig D ε n n hq hG hX0 ht)
    (fun ω => Prod.ext (Proc.Lam_zero hq hG n ω) (Proc.Bg_zero hq hG ω))
    (ae_itoGen_wobs_le (m := n) hq hG hX0 hDq hDl hDk hDρ hDη hiP hjM hE hp hp1 hη hη1 hθ hc ha
      hew hεY)
    hwm
  obtain ⟨Cb, hCb⟩ := (InteractingSLE.Zhan.isCompact_keepSet (L := -ε) (n := n)
    (continuousOn_gauge D)).exists_bound_of_continuousOn
    (hcd.continuousOn.mono InteractingSLE.Zhan.keepSet_subset)
  exact ⟨Integrable.of_bound hwm.aestronglyMeasurable Cb (Eventually.of_forall fun ω =>
    hCb _ (Proc.mem_keepSet_of_le_sig D ε n n hq hG hX0 (ω := ω) le_rfl)), hOS⟩

/-- **Before the lifetime the outer right force process is right of the driver** when the right
total is at most `-2`: otherwise every right force process meets the driver, a threshold. -/
theorem gap_pos {ω : Ω} (h : S.Path ω) {iP : Fin nR} (hiP : ∀ i, i ≤ iP)
    (hc : ∑ i, S.ρR i ≤ -2) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < S.ζ ω) :
    S.W t ω < S.VR iP t ω := by
  obtain ⟨-, -, -, -, -, -, -, -, hwR, hmono, -, -, -, -, -, -, -, hnth, -⟩ := h
  refine lt_of_le_of_ne (hwR t ht iP) fun he => hnth t ht ?_
  right
  have hall : ∀ i, S.VR i t ω = S.W t ω := fun i =>
    le_antisymm ((hmono t ht (hiP i)).trans he.ge) (hwR t ht i)
  beta_reduce
  rw [Finset.filter_true_of_mem fun i _ => hall i]
  exact hc

/-- **The localizing times eventually pass a time before the lifetime** up to which the ratio
stays above the level. -/
theorem eventually_le_sig (hG : ∀ ω ∈ G, S.Good T ω) (hDq : D.q = S.q) (hDη : D.η = ε)
    (hε : 0 < ε) (hiP : ∀ i, i ≤ D.iP) {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0}
    (htζ : (t : ℝ≥0∞) < S.ζ ω) (hTev : ∃ k, t ≤ T k ω) (hTm : Monotone fun k => T k ω)
    (hgap : ∀ s ≤ t, 0 < S.VR D.iP s ω - S.VL D.jM s ω)
    (hrat : ∀ s ≤ t, ε < (S.VR D.iP s ω - S.W s ω) / (S.VR D.iP s ω - S.VL D.jM s ω)) :
    ∀ᶠ k in atTop, t ≤ S.sig D G T ε k k ω := by
  obtain ⟨hp, hBc, -⟩ := hG ω hω
  have hpc := hp
  have hlt : ∀ s, s ≤ t → (s : ℝ≥0∞) < S.ζ ω := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) htζ
  obtain ⟨-, -, -, -, -, -, -, hLw, hwR, hmono, -⟩ := hp
  have hYc : ContinuousOn (fun s => ((S.cof s ω, S.B s ω) : Co nL nR × ℝ)) (Icc 0 t) :=
    ((Proc.continuousOn_cof hpc hBc).mono fun s hs => hlt s hs.2).prodMk
      hBc.continuousOn
  have hWY : ∀ s, oW D ((S.cof s ω, S.B s ω) : Co nL nR × ℝ) = S.W s ω := fun s => by
    simp only [oW, Proc.cof, hDq, sub_add_cancel]
  have hYU : ∀ s, s ≤ t → ((S.cof s ω, S.B s ω) : Co nL nR × ℝ) ∈ obsRegion D := by
    intro s hs
    have hr := hrat s hs
    have hg := hgap s hs
    have hN : 0 < S.VR D.iP s ω - S.W s ω := by
      have h := (lt_div_iff₀ hg).1 hr
      nlinarith
    refine ⟨?_, ?_, fun i => ?_, fun j => ?_⟩
    · show 0 < S.VR D.iP s ω - S.VL D.jM s ω
      exact hg
    · show 0 < S.VR D.iP s ω - oW D ((S.cof s ω, S.B s ω) : Co nL nR × ℝ)
      rw [hWY]
      exact hN
    · show 0 < S.VR D.iP s ω - S.VR i s ω + D.η * (S.VR D.iP s ω - S.VL D.jM s ω)
      have h1 : S.VR i s ω ≤ S.VR D.iP s ω := hmono s (hlt s hs) (hiP i)
      rw [hDη]
      nlinarith [mul_pos hε hg]
    · show 0 < S.VR D.iP s ω - S.VL j s ω
      have h1 : S.VL j s ω ≤ S.W s ω := hLw s (hlt s hs) j
      linarith
  set K := (fun s => ((S.cof s ω, S.B s ω) : Co nL nR × ℝ)) '' Icc 0 t with hKdef
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hYc
  have hKne : K.Nonempty := ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hUc : (obsRegion D)ᶜ.Nonempty := compl_obsRegion_nonempty D
  have hpos : ∀ p ∈ K, 0 < infDist p (obsRegion D)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    exact ((isOpen_obsRegion D).isClosed_compl.notMem_iff_infDist_pos hUc).1
      (fun h => h (hYU s hs.2))
  obtain ⟨p0, hp0K, hmin⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt _).continuousOn
  have hδ := hpos p0 hp0K
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N2, hN2⟩ := exists_nat_gt R
  obtain ⟨N3, hN3⟩ := exists_nat_ge (t : ℝ)
  obtain ⟨k0, hk0⟩ := hTev
  filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2, eventually_ge_atTop N3,
    eventually_ge_atTop k0] with k hk1 hk2 hk3 hk4
  have htk : t ≤ T k ω := hk0.trans (hTm hk4)
  have htk' : (t : ℝ) ≤ k := hN3.trans (by exact_mod_cast hk3)
  unfold Proc.sig
  refine le_min ?_ htk
  unfold InteractingSLE.Zhan.locStop
  simp only [hω, ↓reduceIte]
  refine le_hittingBtwn_of_not (by exact_mod_cast htk') fun s hst => ?_
  have hsT : s ≤ T k ω := hst.le.trans htk
  have hX : InteractingSLE.Zhan.pathX (S.Lam G (T k)) (S.Bg G) s ω =
      ((S.cof s ω, S.B s ω) : Co nL nR × ℝ) := by
    simp only [InteractingSLE.Zhan.pathX, Proc.Lam_of_le hω hsT, Proc.Bg, hω, ↓reduceIte]
  rw [hX]
  have hYK : ((S.cof s ω, S.B s ω) : Co nL nR × ℝ) ∈ K := ⟨s, ⟨zero_le, hst.le⟩, rfl⟩
  rintro (h | h | ⟨-, h⟩)
  · have h5 : infDist p0 (obsRegion D)ᶜ ≤
        infDist ((S.cof s ω, S.B s ω) : Co nL nR × ℝ) (obsRegion D)ᶜ := hmin hYK
    have h6 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N1 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (N1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith)
    linarith
  · have h5 : ‖((S.cof s ω, S.B s ω) : Co nL nR × ℝ)‖ ≤ R := hR _ hYK
    have h6 : (N2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  · have hg : gauge D ((S.cof s ω, S.B s ω) : Co nL nR × ℝ) =
        -((S.VR D.iP s ω - S.W s ω) / (S.VR D.iP s ω - S.VL D.jM s ω)) := by
      simp only [N2_6.gauge, oN, oG, oP, oM, oW, Proc.cof, hDq, sub_add_cancel]
    rw [hg] at h
    have := hrat s hst.le
    linarith

/-! ### The tail of the width -/

/-- The exponent of the weighted test. -/
def ewF (q : ℝ) (ρR : Fin nR → ℝ) : ℝ := q / (16 * (2 + ∑ i, |ρR i|))

/-- The data of the weighted test at level `η` (`p = 1/2`, `θ = 1`, no left offsets, no clock). -/
def DW (q : ℝ) (ρR : Fin nR → ℝ) (iP : Fin nR) (jM : Fin nL) (η : ℝ) : ObsData nL nR :=
  ⟨q, 1 / 2, η, 1, 0, ρR, 0, iP, jM⟩

theorem obs_nonneg {z : Co nL nR × ℝ} (hz : z ∈ obsRegion D) (hl : D.l = 0) (hk : D.k = 0) :
    0 ≤ obs D z := by
  have hx : 0 ≤ (oN D z / oG D z) ^ D.p := Real.rpow_nonneg (div_pos hz.2.1 hz.1).le _
  have hR : 0 ≤ ∑ i, |D.ρ i| / 2 * (2 * (((oP D z - z.1.2.2 i) / oG D z + D.η) / 2) ^ D.p) :=
    Finset.sum_nonneg fun i _ => by
      have hb : 0 < ((oP D z - z.1.2.2 i) / oG D z + D.η) / 2 := by
        have e : (oP D z - z.1.2.2 i) / oG D z + D.η =
            (oP D z - z.1.2.2 i + D.η * oG D z) / oG D z := by
          field_simp [hz.1.ne']
        rw [e]
        exact half_pos (div_pos (hz.2.2.1 i) hz.1)
      have := Real.rpow_nonneg hb.le D.p
      positivity
  simp only [obs, hl, hk, Pi.zero_apply, abs_zero, zero_div, zero_mul, Finset.sum_const_zero,
    sub_zero, add_zero]
  linarith

/-- **The tail of the width of the outer images** for a killing right total, on an evolution
whose nearest left mark sits at `0` and whose effective left weight is at least `q/2 - 2`. -/
theorem tail_ev {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (S : Proc Ω nL nR)
    (hE : InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR P F S.W S.VL S.VR
      S.B S.ζ)
    (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR)
    (hthr : ¬ InteractingSLE.ForceWord.ThresholdCondition S.ρL S.ρR 0 S.xL S.xR)
    (hq : 0 < S.q) (hc : ∑ i, S.ρR i ≤ -2)
    (iP : Fin nR) (hiP : ∀ i, i ≤ iP) (jM : Fin nL) (hjM : ∀ j, jM ≤ j) (hxM : S.xL jM = 0)
    (hN0 : 0 < S.xR iP) (hEL : EffLeft S jM) {L : ℝ} (hL : 0 < L) :
    P {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧ L ≤ S.VR iP t ω - S.VL jM t ω} ≤
      ENNReal.ofReal ((2 + ∑ i, |S.ρR i|) * (S.xR iP / L) ^ ewF S.q S.ρR) := by
  have hX := InteractingSLE.Coupling.isMeasurableKilledDriving_of_adaptedBefore hE.2.1 hE.2.2.1
    hE.2.2.2.1
  obtain ⟨T, ⟨hTs, hTm, hTlt, hTex⟩, -⟩ :=
    hE.exists_isAnnouncingSeq_drivingFiltration hq hthr hX
  have hTG : ∀ m, IsStoppingTime (InteractingSLE.usualAugmentation F P)
      fun ω => (T m ω : WithTop ℝ≥0) := fun m =>
    InteractingSLE.Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hE hX (hTs m)
  have hgood : ∀ᵐ ω ∂P, S.Good T ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω → ∃ k, t ≤ T k ω := by
    filter_upwards [hE.2.2.2.2, hE.1.1.cont, ae_all_iff.2 hTlt, hTex] with ω h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  obtain ⟨G, hGmeas, hGae, hGgood⟩ := OnGood.exists_good hgood
  have hG : ∀ ω ∈ G, S.Good T ω := fun ω hω => (hGgood ω hω).1
  have hGc : P Gᶜ = 0 := ae_iff.1 hGae
  have hGm0 : MeasurableSet[InteractingSLE.usualAugmentation F P 0] G := by
    have h := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGmeas.compl
      hGc 0
    simpa only [compl_compl] using h.compl
  have hBA := InteractingSLE.Ito.isFilteredBrownianReal_usualAugmentation hE.1
  have hBg : InteractingSLE.IsFilteredBrownianReal (InteractingSLE.usualAugmentation F P)
      (S.Bg G) P := by
    have h := (InteractingSLE.Ito.isFilteredBrownianReal_modify hBA hGmeas hGc
      (fun ω hω => (hG ω hω).2.1)).1
    rw [InteractingSLE.Ito.nullAugmented_usualAugmentation] at h
    exact h
  have hle := InteractingSLE.Ito.le_usualAugmentation F P
  have hWA : InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ S.W :=
    InteractingSLE.Ito.adaptedBefore_mono hle hE.2.1
  have hVLA : ∀ j, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ
      (S.VL j) := fun j => InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.1 j)
  have hVRA : ∀ i, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ
      (S.VR i) := fun i => InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.2.1 i)
  have hBm : ∀ t, Measurable[InteractingSLE.usualAugmentation F P t] (S.B t) :=
    fun t => hBA.2.1 t
  -- constants
  set ew := ewF S.q S.ρR with hewdef
  have hSg : 0 < 2 + ∑ i, |S.ρR i| := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (S.ρR i)
    linarith
  have hew : 0 ≤ ew := div_nonneg hq.le (by positivity)
  have hεY : ew * (1 + ∑ i, |S.ρR i| + 1) * 4 ≤ S.q * (1 / 2) * (1 - 1 / 2) := by
    rw [hewdef, ewF]
    have e : 1 + ∑ i, |S.ρR i| + 1 = 2 + ∑ i, |S.ρR i| := by ring
    rw [e]
    field_simp
    ring_nf
    rfl
  set C0 := (2 + ∑ i, |S.ρR i|) * S.xR iP ^ ew with hC0
  have hxL0 : ∀ j, S.xL j ≤ 0 := hord.2.1
  have hxR0 : ∀ i, 0 ≤ S.xR i := hord.2.2.2
  have hxRP : ∀ i, S.xR i ≤ S.xR iP := fun i => hord.2.2.1 (hiP i)
  -- the bound at a fixed level
  have hlevel : ∀ η : ℝ, 0 < η → η < 1 →
      P {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧
        (∀ s ≤ t, 0 < S.VR iP s ω - S.VL jM s ω ∧
          η < (S.VR iP s ω - S.W s ω) / (S.VR iP s ω - S.VL jM s ω)) ∧
        L ≤ S.VR iP t ω - S.VL jM t ω} ≤ ENNReal.ofReal (C0 / L ^ ew) := by
    intro η hη hη1
    set D := DW S.q S.ρR iP jM η with hD
    have hz0U : S.z0 ∈ obsRegion D := by
      refine ⟨?_, ?_, fun i => ?_, fun j => ?_⟩
      · show 0 < S.xR iP - S.xL jM
        rw [hxM, sub_zero]; exact hN0
      · show 0 < S.xR iP - (0 + Real.sqrt S.q * 0)
        simp only [mul_zero, add_zero, sub_zero]
        exact hN0
      · show 0 < S.xR iP - S.xR i + η * (S.xR iP - S.xL jM)
        have h1 := hxRP i
        rw [hxM, sub_zero]
        nlinarith [mul_pos hη hN0]
      · show 0 < S.xR iP - S.xL j
        have h1 := hxL0 j
        linarith
    have hgauge : N2_6.gauge D S.z0 < -η := by
      show -((S.xR iP - (0 + Real.sqrt S.q * 0)) / (S.xR iP - S.xL jM)) < -η
      simp only [mul_zero, add_zero, sub_zero, hxM, div_self hN0.ne']
      linarith
    obtain ⟨k0, hk0⟩ := eventually_atTop.1
      (eventually_notMem_exitSet (isOpen_obsRegion D) (compl_obsRegion_nonempty D) hz0U hgauge)
    set f : ℕ → Ω → ℝ := fun k ω => wobs D ew 1 (S.Zs D G T η k ω) with hf
    have hZU : ∀ k, k0 ≤ k → ∀ ω, S.Zs D G T η k ω ∈ obsRegion D := fun k hk ω =>
      InteractingSLE.Zhan.mem_of_one_div_le_infDist
        (Proc.mem_keepSet_of_le_sig D η k k hq hG (hk0 k hk) (ω := ω) le_rfl).1
    have hfm : ∀ k, Measurable (f k) := fun k => (measurable_wobs ew 1).comp
      (Proc.measurable_Zs hG hGm0 hWA hVLA hVRA hBm hBg hTG)
    have hz0b : wobs D ew 1 S.z0 ≤ C0 := by
      have hG0 : oG D S.z0 = S.xR iP := by
        show S.xR iP - S.xL jM = S.xR iP
        rw [hxM, sub_zero]
      have hobs0 : obs D S.z0 ≤ 1 + ∑ i, |S.ρR i| := by
        have hN : oN D S.z0 = S.xR iP := by
          show S.xR iP - (0 + Real.sqrt S.q * 0) = S.xR iP
          simp
        have hDl : D.l = 0 := rfl
        have hDk : D.k = 0 := rfl
        have hDp : D.p = 1 / 2 := rfl
        have hDρ : D.ρ = S.ρR := rfl
        have hDη : D.η = η := rfl
        have hP : oP D S.z0 = S.xR iP := rfl
        have hz : ∀ i, S.z0.1.2.2 i = S.xR i := fun i => rfl
        simp only [obs, hDl, hDk, Pi.zero_apply, abs_zero, zero_div, zero_mul,
          Finset.sum_const_zero, sub_zero, add_zero, hN, hG0, hP, hz, hDp, hDρ, hDη,
          div_self hN0.ne', Real.one_rpow]
        have : ∑ i, |S.ρR i| / 2 * (2 * (((S.xR iP - S.xR i) / S.xR iP + η) / 2) ^ (1 / 2 : ℝ))
            ≤ ∑ i, |S.ρR i| := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hb0 : 0 ≤ ((S.xR iP - S.xR i) / S.xR iP + η) / 2 := by
            have := div_nonneg (sub_nonneg.2 (hxRP i)) hN0.le
            linarith
          have hb1 : ((S.xR iP - S.xR i) / S.xR iP + η) / 2 ≤ 1 := by
            have : (S.xR iP - S.xR i) / S.xR iP ≤ 1 :=
              (div_le_one hN0).2 (by linarith [hxR0 i])
            linarith
          have := Real.rpow_le_one hb0 hb1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          nlinarith [abs_nonneg (S.ρR i)]
        linarith
      have hpow : 0 ≤ oG D S.z0 ^ ew := Real.rpow_nonneg (by rw [hG0]; exact hN0.le) _
      calc wobs D ew 1 S.z0 = oG D S.z0 ^ ew * (obs D S.z0 + 1) := rfl
        _ ≤ oG D S.z0 ^ ew * (2 + ∑ i, |S.ρR i|) :=
          mul_le_mul_of_nonneg_left (by linarith) hpow
        _ = C0 := by rw [hG0, hC0]; ring
    have hmom : ∀ k, k0 ≤ k → ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P ≤ ENNReal.ofReal C0 := by
      intro k hk
      obtain ⟨hint, hle'⟩ := integral_wobs_le (D := D) (ε := η) (n := k) (a := 1) (ew := ew)
        hq hG hGm0 hWA hVLA hVRA hBm hBg hTG (hk0 k hk) rfl rfl rfl rfl rfl hiP hjM hEL
        (by show (0 : ℝ) < 1 / 2; norm_num) (by show (1 / 2 : ℝ) < 1; norm_num) hη hη1.le
        one_pos hc zero_le_one hew hεY
      have hf0 : ∀ ω, 0 ≤ f k ω := fun ω => by
        have hz := hZU k hk ω
        exact mul_nonneg (Real.rpow_nonneg hz.1.le _)
          (by linarith [obs_nonneg hz rfl rfl])
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf0)]
      exact ENNReal.ofReal_le_ofReal (hle'.trans hz0b)
    have hLp : 0 < L ^ ew := Real.rpow_pos_of_pos hL _
    set A : ℕ → Set Ω := fun N => {ω | ∀ k, max N k0 ≤ k → L ^ ew ≤ f k ω} with hA
    have hmono : Monotone A := fun N N' hNN' ω hω k hk =>
      hω k ((max_le_max hNN' le_rfl).trans hk)
    have hsub : P {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧
        (∀ s ≤ t, 0 < S.VR iP s ω - S.VL jM s ω ∧
          η < (S.VR iP s ω - S.W s ω) / (S.VR iP s ω - S.VL jM s ω)) ∧
        L ≤ S.VR iP t ω - S.VL jM t ω} ≤ P (⋃ N, A N) := by
      refine measure_mono_ae ?_
      filter_upwards [hGae] with ω hω
      rintro ⟨t, htζ, hst, hLt⟩
      obtain ⟨hgω, hex⟩ := hGgood ω hω
      have hpath := hgω.1
      have hL4 := eventually_le_sig (S := S) (D := D) (G := G) (T := T) hG rfl rfl hη hiP hω
        htζ (hex t htζ) (hTm ω) (fun s hs => (hst s hs).1) (fun s hs => (hst s hs).2)
      obtain ⟨N, hN⟩ := eventually_atTop.1 hL4
      refine mem_iUnion.2 ⟨N, fun k hk => ?_⟩
      have hkN : N ≤ k := (le_max_left _ _).trans hk
      have hkk : k0 ≤ k := (le_max_right _ _).trans hk
      have hσ : t ≤ S.sig D G T η k k ω := hN k hkN
      set σ := S.sig D G T η k k ω with hσdef
      have hσT : σ ≤ T k ω := Proc.sig_le_T D η k k ω
      have hσζ : (σ : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσT) (hgω.2.2 k)
      have eZ : oG D (S.Zs D G T η k ω) = S.VR iP σ ω - S.VL jM σ ω := by
        unfold Proc.Zs
        rw [Proc.Lam_of_le hω hσT]
        rfl
      have hGσ : L ≤ oG D (S.Zs D G T η k ω) := by
        rw [eZ]
        linarith [Proc.VR_mono hpath iP hσ hσζ, Proc.VL_anti hpath jM hσ hσζ]
      have hz := hZU k hkk ω
      show L ^ ew ≤ wobs D ew 1 (S.Zs D G T η k ω)
      have h1 : L ^ ew ≤ oG D (S.Zs D G T η k ω) ^ ew := Real.rpow_le_rpow hL.le hGσ hew
      have h2 : oG D (S.Zs D G T η k ω) ^ ew ≤ wobs D ew 1 (S.Zs D G T η k ω) := by
        have h3 := obs_nonneg hz rfl rfl
        have h4 : 0 ≤ oG D (S.Zs D G T η k ω) ^ ew := Real.rpow_nonneg hz.1.le _
        show _ ≤ oG D (S.Zs D G T η k ω) ^ ew * (obs D (S.Zs D G T η k ω) + 1)
        nlinarith
      linarith
    refine hsub.trans ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun N => ?_
    have hAN : A N ⊆ {ω | L ^ ew ≤ f (max N k0) ω} := fun ω hω => hω _ le_rfl
    exact (measure_mono hAN).trans (tail_of_moment (hfm _).aemeasurable hLp
      (hmom _ (le_max_right _ _)))
  -- the levels tend to zero
  set B : ℕ → Set Ω := fun n => {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧
      (∀ s ≤ t, 0 < S.VR iP s ω - S.VL jM s ω ∧
        1 / ((n : ℝ) + 2) < (S.VR iP s ω - S.W s ω) / (S.VR iP s ω - S.VL jM s ω)) ∧
      L ≤ S.VR iP t ω - S.VL jM t ω} with hB
  have hBmono : Monotone B := by
    intro n n' hnn' ω ⟨t, htζ, hst, hLt⟩
    refine ⟨t, htζ, fun s hs => ⟨(hst s hs).1, lt_of_le_of_lt ?_ (hst s hs).2⟩, hLt⟩
    exact one_div_le_one_div_of_le (by positivity) (by
      have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
      linarith)
  have hsubB : P {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧ L ≤ S.VR iP t ω - S.VL jM t ω} ≤
      P (⋃ n, B n) := by
    refine measure_mono_ae ?_
    filter_upwards [hGae] with ω hω
    rintro ⟨t, htζ, hLt⟩
    obtain ⟨hgω, -⟩ := hGgood ω hω
    have hpath := hgω.1
    have hlt : ∀ s, s ≤ t → (s : ℝ≥0∞) < S.ζ ω := fun s hs =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) htζ
    have hpath' := hpath
    obtain ⟨-, -, -, hcW, hcL, hcR, -, hLw, -⟩ := hpath'
    have hNp : ∀ s, s ≤ t → 0 < S.VR iP s ω - S.W s ω := fun s hs =>
      sub_pos.2 (gap_pos hpath hiP hc (hlt s hs))
    have hGp : ∀ s, s ≤ t → 0 < S.VR iP s ω - S.VL jM s ω := fun s hs => by
      have := hLw s (hlt s hs) jM
      linarith [hNp s hs]
    have hsub' : Icc 0 t ⊆ {s : ℝ≥0 | (s : ℝ≥0∞) < S.ζ ω} := fun s hs => hlt s hs.2
    have hrc : ContinuousOn (fun s => (S.VR iP s ω - S.W s ω) / (S.VR iP s ω - S.VL jM s ω))
        (Icc 0 t) :=
      (((hcR iP).mono hsub').sub (hcW.mono hsub')).div (((hcR iP).mono hsub').sub
        ((hcL jM).mono hsub')) fun s hs => (hGp s hs.2).ne'
    obtain ⟨s0, hs0, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le⟩ hrc
    have hpos0 : 0 < (S.VR iP s0 ω - S.W s0 ω) / (S.VR iP s0 ω - S.VL jM s0 ω) :=
      div_pos (hNp s0 hs0.2) (hGp s0 hs0.2)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos0
    refine mem_iUnion.2 ⟨n, t, htζ, fun s hs => ⟨hGp s hs, ?_⟩, hLt⟩
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h2 := hmin (show s ∈ Icc 0 t from ⟨zero_le, hs⟩)
    simp only [Set.mem_ofPred] at h2
    linarith
  refine hsubB.trans ?_
  rw [hBmono.measure_iUnion]
  refine iSup_le fun n => ?_
  have h := hlevel (1 / ((n : ℝ) + 2)) (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith))
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hC0, Real.div_rpow hN0.le hL.le]
  ring

/-! ### The effective left weight along a path -/

/-- **Equal starts give equal left force processes** before the lifetime. -/
theorem left_eq_of_same_start {ω : Ω} (h : S.Path ω) {i j : Fin nL} (hij : i ≤ j)
    (hx : S.xL i = S.xL j) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < S.ζ ω) :
    S.VL i t ω = S.VL j t ω := by
  obtain ⟨-, -, -, -, -, -, hanti, hLw, -, -, hintL, -, -, hvLeq, -, hcolL, -⟩ := h
  have hlt : ∀ u : ℝ, u ∈ Icc (0 : ℝ) t → (u.toNNReal : ℝ≥0∞) < S.ζ ω := fun u hu =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)) ht
  have hgi : ∀ k : Fin nL, IntervalIntegrable
      (fun u : ℝ => 2 / (S.VL k u.toNNReal ω - S.W u.toNNReal ω)) volume 0 t := by
    intro k
    have h1 := (hintL t ht k).const_mul (-2)
    have hfun : (fun u : ℝ => 2 / (S.VL k u.toNNReal ω - S.W u.toNNReal ω)) =
        fun u => -2 * (S.W u.toNNReal ω - S.VL k u.toNNReal ω)⁻¹ := by
      funext u
      rw [div_eq_mul_inv, ← neg_sub, inv_neg]
      ring
    rw [hfun]
    exact h1
  have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {s : ℝ | 0 ≤ s ∧
      (s.toNNReal : ℝ≥0∞) < S.ζ ω ∧ S.W s.toNNReal ω = S.VL i s.toNNReal ω} :=
    measure_eq_zero_iff_ae_notMem.1 (hcolL i)
  have hle : S.VL j t ω ≤ S.VL i t ω := hanti t ht hij
  have hint : ∫ u in (0 : ℝ)..t, 2 / (S.VL i u.toNNReal ω - S.W u.toNNReal ω) ≤
      ∫ u in (0 : ℝ)..t, 2 / (S.VL j u.toNNReal ω - S.W u.toNNReal ω) := by
    refine intervalIntegral.integral_mono_ae_restrict (NNReal.coe_nonneg t) (hgi i) (hgi j) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnull] with u hu hn
    have hζ := hlt u hu
    have hne : S.W u.toNNReal ω ≠ S.VL i u.toNNReal ω := fun h => hn ⟨hu.1, hζ, h⟩
    have hiW : S.VL i u.toNNReal ω < S.W u.toNNReal ω := lt_of_le_of_ne (hLw _ hζ i) hne.symm
    have hji : S.VL j u.toNNReal ω ≤ S.VL i u.toNNReal ω := hanti _ hζ hij
    have h1 : 2 / (S.W u.toNNReal ω - S.VL j u.toNNReal ω) ≤
        2 / (S.W u.toNNReal ω - S.VL i u.toNNReal ω) :=
      div_le_div_of_nonneg_left zero_le_two (sub_pos.2 hiW) (by linarith)
    have e1 : 2 / (S.VL i u.toNNReal ω - S.W u.toNNReal ω) =
        -(2 / (S.W u.toNNReal ω - S.VL i u.toNNReal ω)) := by
      rw [← neg_sub, div_neg]
    have e2 : 2 / (S.VL j u.toNNReal ω - S.W u.toNNReal ω) =
        -(2 / (S.W u.toNNReal ω - S.VL j u.toNNReal ω)) := by
      rw [← neg_sub, div_neg]
    rw [e1, e2]
    linarith
  have e1 := hvLeq t ht i
  have e2 := hvLeq t ht j
  linarith

/-- **The effective left weight condition** from the cumulative weights of the left marks: every
sum of the weights at or right of a left mark, and `0`, are at least `q/2 - 2`. -/
theorem effLeft_of (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR) {jM : Fin nL}
    (hjM : ∀ j, jM ≤ j) (hq4 : S.q / 2 - 2 ≤ 0)
    (hcum : ∀ j, S.q / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => S.xL j ≤ S.xL i), S.ρL i) :
    EffLeft S jM := by
  intro ω hp t ht hMW
  have hp' := hp
  obtain ⟨-, -, -, -, -, -, hanti, -⟩ := hp'
  have hM : 0 < S.W t ω - S.VL jM t ω := sub_pos.2 hMW
  have hD : ∀ j, S.W t ω - S.VL jM t ω ≤ S.W t ω - S.VL j t ω := fun j => by
    have := hanti t ht (hjM j)
    linarith
  have hsub : ∀ r : ℝ, S.q / 2 - 2 ≤
      ∑ j ∈ Finset.univ.filter (fun j => S.W t ω - S.VL j t ω ≤ r), S.ρL j := by
    intro r
    set Sr := Finset.univ.filter (fun j => S.W t ω - S.VL j t ω ≤ r) with hSr
    rcases Sr.eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty]
      exact hq4
    obtain ⟨j0, hj0, hmin⟩ := Sr.exists_min_image S.xL hne
    have hj0r : S.W t ω - S.VL j0 t ω ≤ r := (Finset.mem_filter.1 hj0).2
    have e : Sr = Finset.univ.filter (fun i => S.xL j0 ≤ S.xL i) := by
      ext j
      simp only [hSr, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        exact hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
      · intro hx
        have hV : S.VL j0 t ω ≤ S.VL j t ω := by
          rcases le_or_gt j j0 with hjj | hjj
          · exact hanti t ht hjj
          · have hx' : S.xL j ≤ S.xL j0 := hord.1 hjj.le
            exact (left_eq_of_same_start hp hjj.le (le_antisymm hx hx') ht).le
        linarith
    rw [e]
    exact hcum j0
  have h := effLeft_ge S.ρL (fun j => S.W t ω - S.VL j t ω) hq4 hM hD hsub
  have e : ∑ j, S.ρL j * ((S.W t ω - S.VL jM t ω) / (S.W t ω - S.VL j t ω)) =
      (S.W t ω - S.VL jM t ω) * ∑ j, S.ρL j / (S.W t ω - S.VL j t ω) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [← e]
  exact h

end IGBlueprint.Lib.N10_5
