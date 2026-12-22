import IGBlueprint.Lib.N5_4FinLog
import IGBlueprint.Lib.N5_4FinStab

/-!
# Node 5.4, unforced launch: the two scales near the landing

At a rational time shortly before the landing of the crosscut, the part of the pocket off the tube
is seen in a small disk around a point `L > 0`, while everything outside is seen at distance
`≥ M L` from the origin (`Slit.scales`). The same picture persists for every driver close to the
driver of the crosscut (`exists_reach`).
-/

set_option autoImplicit false
noncomputable section

open Set Metric Bornology Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N5_4Fin

open QuantumZipper (H Hbar IsForwardSol fwdHull fwdMap fwdMapInv)

/-- On a compact set of alive points the trajectories stay away from the origin. -/
theorem lower_of_compact {W : ℝ → ℝ} (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T) {K : Set ℂ}
    (hK : IsCompact K) (h : ∀ z ∈ K, Alive W z T) :
    ∃ m > 0, ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) T, m ≤ ‖fwdMap W t z‖ := by
  refine hK.induction_on (p := fun K => ∃ m > 0, ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) T,
    m ≤ ‖fwdMap W t z‖) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun z hz => absurd hz (notMem_empty z)⟩
  · exact fun A B hAB ⟨m, hm, hB⟩ => ⟨m, hm, fun z hz => hB z (hAB hz)⟩
  · rintro A B ⟨m, hm, hA⟩ ⟨m', hm', hB⟩
    refine ⟨min m m', lt_min hm hm', fun z hz t ht => ?_⟩
    rcases hz with hz | hz
    · exact (min_le_left _ _).trans (hA z hz t ht)
    · exact (min_le_right _ _).trans (hB z hz t ht)
  · intro z hz
    obtain ⟨u, hu⟩ := h z hz
    obtain ⟨δ, hδ, hl⟩ := InteractingSLE.exists_two_mul_le_norm_of_isForwardSol hT hu
    exact ⟨ball z (InteractingSLE.ZhanGT4.aliveRad T δ),
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (InteractingSLE.ZhanGT4.aliveRad_pos hδ)),
      δ, hδ, fun w hw t ht => InteractingSLE.ZhanGT4.le_norm_fwdMap_aliveDisc hW hu hδ hl hw ht⟩

/-- The centered map moves alive points by a bounded amount. -/
theorem norm_sub_le_alive {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {T M : ℝ} (hT : 0 ≤ T)
    (hM : ∀ r ∈ Icc (0 : ℝ) T, |W r| ≤ M) {z : ℂ} (hz : 0 ≤ z.im) (h : Alive W z T) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) : ‖fwdMap W t z - z‖ ≤ 24 * M + 8 * Real.sqrt T := by
  rcases mem_H_or_real hz with hH | hr
  · exact InteractingSLE.norm_fwdMap_sub_self_le hW hW0 hT hM ⟨hH, h.notMem hW hT⟩ ht
  · obtain ⟨u, hu⟩ := h
    have hut := QuantumZipper.isForwardSol_restrict hu ht.1 ht.2
    have h1 := InteractingSLE.tendsto_fwdMap_of_isForwardSol hW ht.1 hut
    have h2 : Tendsto (fun w => ‖fwdMap W t w - w‖) (𝓝[H] z) (𝓝 ‖u t - z‖) :=
      (h1.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
    rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hu ht]
    have : (𝓝[H] z).NeBot := by
      rw [hr]
      exact mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [show H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]; simp)
    refine le_of_tendsto h2 ?_
    filter_upwards [InteractingSLE.ZhanGT4.eventually_not_mem_fwdHull hW hT hu] with w hw
    exact InteractingSLE.norm_fwdMap_sub_self_le hW hW0 hT hM hw ht

namespace Slit

variable {U : ℝ → ℝ} {τ x₀ : ℝ} {η : ℝ → ℂ} {D : Set ℂ} (S : Slit U τ η x₀ D)
include S

/-- Outside the pocket and the tube, all points are alive at the landing time, uniformly. -/
theorem outer_lower {T' : Set ℂ} (hT' : IsOpen T') (hsub : η '' Icc 0 τ ⊆ T') :
    ∃ c > 0, ∀ z : ℂ, 0 ≤ z.im → z ∉ D → z ∉ T' →
      Alive U z τ ∧ ∀ t ∈ Icc 0 τ, c ≤ ‖fwdMap U t z‖ := by
  obtain ⟨M, -, hM⟩ := InteractingSLE.exists_abs_le_of_continuous S.hU τ
  set C := 24 * M + 8 * Real.sqrt τ with hC
  have hal : ∀ z : ℂ, 0 ≤ z.im → z ∉ D → z ∉ T' → Alive U z τ := fun z hz hD hz' =>
    S.alive_out hz hD fun h => hz' (hsub h)
  set K : Set ℂ := {z | 0 ≤ z.im} ∩ (D ∪ T')ᶜ ∩ closedBall 0 (C + 1) with hK
  have hKc : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_left ?_
    exact (isClosed_le continuous_const continuous_im).inter (S.hDo.union hT').isClosed_compl
  obtain ⟨m, hm, hl⟩ := lower_of_compact S.hU S.hτ.le hKc fun z hz =>
    hal z hz.1.1 (fun h => hz.1.2 (Or.inl h)) (fun h => hz.1.2 (Or.inr h))
  refine ⟨min m 1, lt_min hm one_pos, fun z hz hD hz' => ⟨hal z hz hD hz', fun t ht => ?_⟩⟩
  by_cases hzC : ‖z‖ ≤ C + 1
  · exact (min_le_left _ _).trans (hl z ⟨⟨hz, fun h => h.elim hD hz'⟩,
      mem_closedBall_zero_iff.2 hzC⟩ t ht)
  · have h1 := norm_sub_le_alive S.hU S.hU0 S.hτ.le hM hz (hal z hz hD hz') ht
    have h2 := norm_sub_norm_le z (fwdMap U t z)
    rw [norm_sub_rev] at h2
    exact (min_le_right _ _).trans (by linarith [not_le.1 hzC])

/-- **The two scales near the landing.** -/
theorem scales {T' : Set ℂ} (hT' : IsOpen T') (hsub : η '' Icc 0 τ ⊆ T') {M ε : ℝ} (hM : 0 < M)
    (hε : 0 < ε) : ∀ᶠ s in 𝓝[<] τ, s ∈ Ioo 0 τ ∧ ∃ L : ℝ, 0 < L ∧ ∃ m : ℝ, 0 < m ∧
      (∀ z : ℂ, 0 ≤ z.im → z ∉ T' → Alive U z s ∧ ∀ t ∈ Icc 0 s, m ≤ ‖fwdMap U t z‖) ∧
      (∀ z ∈ D, 0 ≤ z.im → z ∉ T' → ‖fwdMap U s z - L‖ ≤ ε * L) ∧
      ∀ z : ℂ, z ∉ D → 0 ≤ z.im → z ∉ T' → M * L ≤ ‖fwdMap U s z‖ := by
  obtain ⟨c, hc, hout⟩ := S.outer_lower hT' hsub
  set C : Set ℂ := closure D ∩ ({z | 0 ≤ z.im} ∩ T'ᶜ) with hCdef
  have hCc : IsCompact C := (S.hDb.isCompact_closure).inter_right
    ((isClosed_le continuous_const continuous_im).inter hT'.isClosed_compl)
  have hCD : C ⊆ D := fun z hz => (S.hDcl z hz.1 hz.2.1).resolve_right fun h => hz.2.2 (hsub h)
  have hx : x₀ / 2 ∈ Ioo 0 x₀ := ⟨by linarith [S.hx₀], by linarith [S.hx₀]⟩
  have hlim : Tendsto (fun s => (fwdMap U s ((x₀ / 2 : ℝ) : ℂ)).re) (𝓝[<] τ) (𝓝 0) := by
    have := (continuous_re.tendsto _).comp
      (InteractingSLE.tendsto_fwdMap_of_realSwallowAt S.hU S.hU0 hx.1 (S.swallow hx))
    simpa [Function.comp_def] using this
  filter_upwards [Ioo_mem_nhdsLT S.hτ, S.pocket_tendsto hx hCc hCD hε,
    hlim.eventually (gt_mem_nhds (show 0 < c / M by positivity))] with s hs hpk hLs
  have hsI : s ∈ Ico 0 τ := ⟨hs.1.le, hs.2⟩
  obtain ⟨hL0, hLe⟩ := S.map_real_pos hx hsI
  obtain ⟨m, hm, hlow⟩ := lower_of_compact S.hU hs.1.le hCc fun z hz =>
    S.alive_pocket (hCD hz) hsI
  refine ⟨hs, _, hL0, min m c, lt_min hm hc, fun z hz hzT => ?_, fun z hzD hz hzT => ?_,
    fun z hzD hz hzT => ?_⟩
  · by_cases hzD : z ∈ D
    · exact ⟨S.alive_pocket hzD hsI, fun t ht => (min_le_left _ _).trans
        (hlow z ⟨subset_closure hzD, hz, hzT⟩ t ht)⟩
    · obtain ⟨h1, h2⟩ := hout z hz hzD hzT
      exact ⟨h1.mono hs.1.le hs.2.le, fun t ht => (min_le_right _ _).trans
        (h2 t ⟨ht.1, ht.2.trans hs.2.le⟩)⟩
  · rw [← hLe]
    exact hpk z ⟨subset_closure hzD, hz, hzT⟩
  · have h1 := (hout z hz hzD hzT).2 s ⟨hs.1.le, hs.2.le⟩
    refine le_trans ?_ h1
    rw [lt_div_iff₀ hM] at hLs
    linarith

end Slit

/-- **The picture at time `s`**: off the tube `T'`, all points are alive with trajectories away
from the origin; the pocket part is seen near `L`, the outer part at distance `≥ M L`. -/
structure Reach (W : ℝ → ℝ) (D T' : Set ℂ) (s L m M ε : ℝ) : Prop where
  alive : ∀ z : ℂ, 0 ≤ z.im → z ∉ T' → Alive W z s
  low : ∀ z : ℂ, 0 ≤ z.im → z ∉ T' → ∀ t ∈ Icc 0 s, m ≤ ‖fwdMap W t z‖
  pocket : ∀ z ∈ D, 0 ≤ z.im → z ∉ T' → ‖fwdMap W s z - L‖ ≤ ε * L
  outer : ∀ z : ℂ, z ∉ D → 0 ≤ z.im → z ∉ T' → M * L ≤ ‖fwdMap W s z‖

/-- **Steering along a crosscut.** For every tube around the crosscut there are a rational time,
a continuous driver and a tolerance such that every driver within the tolerance shows the pocket
and the outside at two well separated scales. -/
theorem exists_reach {γ : ℝ → ℂ} {x₀ : ℝ} (h : Arc γ x₀) {T' : Set ℂ} (hT' : IsOpen T')
    (hsub : γ '' Icc 0 1 ⊆ T') {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ s : ℚ, 0 < s ∧ ∃ U : ℝ → ℝ, Continuous U ∧ U 0 = 0 ∧
      ∃ L : ℝ, 0 < L ∧ ∃ m : ℝ, 0 < m ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ W : ℝ → ℝ, Continuous W → (∀ t ∈ Icc (0 : ℝ) s, |U t - W t| ≤ ε₁) →
        Reach W (pocket γ) T' s L m M ε := by
  obtain ⟨U, τ, η, S, himg⟩ := exists_slit h
  have hev := S.scales hT' (by rwa [himg]) (show 0 < 2 * M by linarith)
    (show 0 < ε / 2 by linarith)
  obtain ⟨a, ha, hall⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hev
  obtain ⟨s, has, hsτ⟩ := exists_rat_btwn (max_lt (show a < τ from ha) S.hτ)
  obtain ⟨hs, L, hL, m, hm, h1, h2, h3⟩ := hall ⟨(le_max_left _ _).trans_lt has, hsτ⟩
  set δ := m / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  -- the tolerance
  obtain ⟨ε₁, hε₁, hε₁δ, hcmp, hcmp', hcmp2⟩ : ∃ ε₁ > 0, ε₁ ≤ δ ∧ cmpErr δ s 0 ε₁ < 2 * δ ∧
      cmpErr δ s 0 ε₁ ≤ ε / 2 * L ∧ cmpErr δ s 0 ε₁ ≤ M * L := by
    have hc : Continuous fun e : ℝ => cmpErr δ s 0 e := by unfold cmpErr; fun_prop
    have h0 : cmpErr δ s 0 0 = 0 := by simp [cmpErr]
    have hpos : 0 < min (min (2 * δ) (ε / 2 * L)) (M * L) := by positivity
    have hev : ∀ᶠ e in 𝓝 (0 : ℝ), cmpErr δ s 0 e < min (min (2 * δ) (ε / 2 * L)) (M * L) :=
      hc.continuousAt.eventually (gt_mem_nhds (h0.trans_lt hpos))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (r / 2) δ, by positivity, min_le_right _ _, ?_, ?_, ?_⟩
    all_goals
      have hh := hball (show dist (min (r / 2) δ) 0 < r by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        exact (min_le_left _ _).trans_lt (by linarith))
    · exact hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · exact (hh.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    · exact (hh.trans_le (min_le_right _ _)).le
  have hs0 : (0 : ℝ) ≤ s := hs.1.le
  refine ⟨s, by exact_mod_cast hs.1, U, S.hU, S.hU0, L, hL, 2 * δ, by linarith, ε₁, hε₁,
    fun W hW hWU => ?_⟩
  have key : ∀ z : ℂ, 0 ≤ z.im → z ∉ T' → Alive W z s ∧ ∀ t ∈ Icc (0 : ℝ) s,
      ‖fwdMap U t z - fwdMap W t z‖ ≤ cmpErr δ s 0 ε₁ := by
    intro z hz hzT
    obtain ⟨⟨u, hu⟩, hl⟩ := h1 z hz hzT
    have hl' : ∀ t ∈ Icc (0 : ℝ) s, 4 * δ ≤ ‖u t‖ := fun t ht => by
      rw [← InteractingSLE.fwdMap_eq_of_isForwardSol S.hU hu ht]
      exact (by linarith : 4 * δ ≤ m).trans (hl t ht)
    obtain ⟨v, hv, hclose⟩ := transfer S.hU hW hz hu hs0 hδ0 hl' hWU hε₁δ hcmp
    refine ⟨⟨v, hv⟩, fun t ht => ?_⟩
    rw [InteractingSLE.fwdMap_eq_of_isForwardSol S.hU hu ht,
      InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ht]
    exact hclose t ht
  refine ⟨fun z hz hzT => (key z hz hzT).1, fun z hz hzT t ht => ?_, fun z hzD hz hzT => ?_,
    fun z hzD hz hzT => ?_⟩
  · have a1 := (key z hz hzT).2 t ht
    have a2 := (h1 z hz hzT).2 t ht
    have a3 := norm_sub_norm_le (fwdMap U t z) (fwdMap W t z)
    linarith
  · have a1 := (key z hz hzT).2 s ⟨hs0, le_rfl⟩
    have a2 := h2 z hzD hz hzT
    rw [norm_sub_rev] at a1
    calc _ ≤ ‖fwdMap W s z - fwdMap U s z‖ + ‖fwdMap U s z - L‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε * L := by linarith
  · have a1 := (key z hz hzT).2 s ⟨hs0, le_rfl⟩
    have a2 := h3 z hzD hz hzT
    have a3 := norm_sub_norm_le (fwdMap U s z) (fwdMap W s z)
    linarith

end IGBlueprint.Lib.N5_4Fin
