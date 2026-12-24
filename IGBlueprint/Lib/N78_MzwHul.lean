import IGBlueprint.Lib.N78_MvpWal
import IGBlueprint.Lib.N78_MvpRun
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N65_1FinCut

/-!
# Node 78.1, `PathFarStep`, 3: the inverse Loewner map on the line

`in_past`: between `bL` and `bR` the inverse at the time `T` has its values on the past of the path. `far_free`: outside it has free real values. `off_future`, `flat`: next to a closed
interval of `[bL, bR]` without the tip `0` the inverse has no values on the later part of the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzw

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mvp
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_eq zip_plate)
open IGBlueprint.Lib.N78_Kmv (drv)
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol logDerivFwd Hbar)
open InteractingSLE InteractingSLE.MartChar.RealFlow

local notation "QH" => QuantumZipper.H

variable {k : ℝ} {w : Word} {a : Stage} {G : ℂ → ℝ} {T : ℝ≥0}

/-- The past is in the closed hull. -/
theorem past_cl (E : Env k w a G) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life) {r : ℝ≥0} (hr : r ≤ T) : a.η r ∈ closure (fwdHull (drv a) T) := by
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  have h1 : a.η ⁻¹' U ∈ 𝓝 r := E.reg.cont.continuousAt.preimage_mem_nhds hU
  have fin : ∀ r₁ r₂ : ℝ≥0, r₁ < r₂ → r₂ ≤ T → Ioo r₁ r₂ ⊆ a.η ⁻¹' U → (U ∩ fwdHull (drv a) T).Nonempty := fun r₁ r₂ h2 h3 h4 => by
    obtain ⟨q, hq, hq'⟩ := N42_4Fin.strand_int E.reg h2 ((ENNReal.coe_le_coe.2 h3).trans hT.le)
    exact ⟨a.η q, h4 hq, N4_5ZD.mem_hull_of_trace E.facts.gen hT ⟨q, ⟨bot_le, hq.2.le.trans h3⟩, rfl⟩ hq'⟩
  rcases hr.lt_or_eq with h2 | rfl
  · obtain ⟨b, hb, h3⟩ := (mem_nhdsGE_iff_exists_Ico_subset' h2).1 (nhdsWithin_le_nhds h1)
    exact fin r (min b T) (lt_min hb h2) (min_le_right _ _) fun q hq => h3 ⟨hq.1.le, hq.2.trans_le (min_le_left _ _)⟩
  · obtain ⟨b, hb, h3⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hT0).1 (nhdsWithin_le_nhds h1)
    exact fin b r hb le_rfl fun q hq => h3 ⟨hq.1, hq.2.le⟩

section
variable (h : Reg w a) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life)
include h hT0 hT

theorem zip_lim {y : ℂ} (hy : y ∈ Hbar) : Tendsto (zipMap a T) (𝓝[QH] y) (𝓝 (zipMap a T y)) :=
  ((zip_plate h hT0 hT).cont y hy).mono_left (nhdsWithin_mono _ QuantumZipper.H_subset_Hbar)

omit hT0 in
theorem zip_out' {v : ℂ} (hv : v ∈ QH) : zipMap a T v ∈ QH \ fwdHull (drv a) T ∧ fwdMap (drv a) T (zipMap a T v) = v := by
  rw [zip_eq h hT hv]
  exact ⟨QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (drv_c h) (drv_z h) T.coe_nonneg hv, QuantumZipper.RS.fwdMap_fwdMapInv (drv_c h) (drv_z h) T.coe_nonneg hv⟩

/-- A free real value is taken outside `(bL, bR)`. -/
theorem free_place {p y : ℝ} (hp : (p : ℂ) ∉ closure (fwdHull (drv a) T)) (hy : zipMap a T y = p) : (0 < p → bR (drv a) T ≤ y) ∧ (p < 0 → y ≤ bL (drv a) T) := by
  have : (𝓝[QH] (y : ℂ)).NeBot := Exist.StagedLaw.neBot_nhdsWithin_H_real y
  have h1 := zip_lim h hT0 hT (N27_4Fin.real_mem_Hbar y)
  rw [hy] at h1
  have h2 : Tendsto (zipMap a T) (𝓝[QH] (y : ℂ)) (𝓝[QH] (p : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨h1, by
    filter_upwards [self_mem_nhdsWithin] with v hv using (zip_out' h hT hv).1.1⟩
  have key : ∀ m : ℝ, Tendsto (fwdMap (drv a) T) (𝓝[QH] (p : ℂ)) (𝓝 (m : ℂ)) → y = m := fun m hm => by
    have h3 : Tendsto (fun v : ℂ => v) (𝓝[QH] (y : ℂ)) (𝓝 (m : ℂ)) := (hm.comp h2).congr' (by
      filter_upwards [self_mem_nhdsWithin] with v hv using (zip_out' h hT hv).2)
    exact Complex.ofReal_injective (tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) h3)
  constructor
  · intro h0
    obtain ⟨m, h3, h4⟩ := wall_right h h0 hp
    rwa [key m h4]
  · intro h0
    obtain ⟨m, h3, h4⟩ := wall_left h h0 hp
    rwa [key m h4]

/-- **Outside `[bL, bR]` the values are free real points.** -/
theorem far_free {m : ℝ} (hm : bR (drv a) T < m ∨ m < bL (drv a) T) : ∃ y : ℝ, (y : ℂ) ∉ closure (fwdHull (drv a) T) ∧ zipMap a T m = y := by
  rcases hm with hm | hm
  · obtain ⟨y, hy, hal, he⟩ := N16_1Fin.attain (drv_c h) T.coe_nonneg (x := 0) (c := m + drv a T) (by unfold bR at hm; linarith)
    have hs := (Certify2426.exists_isForwardSol_iff_alive (drv_c h) (by rw [drv_z h]; exact hy)).2 hal
    have h1 := (N4_1Gap.right_flow (drv_c h) (drv_z h) T.coe_nonneg hy hs).2
    have h2 : (fwdMap (drv a) T y).re = m := by linarith
    have h3 := (zip_free h hT0 hT hs).1
    rw [re_eq h, h2] at h3
    obtain ⟨u, hu⟩ := hs
    exact ⟨y, Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol (drv_c h) T.coe_nonneg hu, h3⟩
  · obtain ⟨y, hy, hal, he⟩ := N16_1Fin.attain (V := fun s => -drv a s) (drv_c h).neg T.coe_nonneg (x := 0) (c := -m - drv a T) (by unfold bL at hm; linarith)
    have hs' := (Certify2426.exists_isForwardSol_iff_alive (W := fun s => -drv a s) (drv_c h).neg (by show -drv a 0 < y; rw [drv_z h, neg_zero]; exact hy)).2 hal
    have hs : ∃ u, IsForwardSol (drv a) ((-y : ℝ) : ℂ) T u := by
      refine Certify2426.exists_isForwardSol_neg_iff.2 ?_
      simpa using hs'
    have h1 := (N4_1Gap.left_flow (drv_c h) (drv_z h) T.coe_nonneg (neg_neg_iff_pos.2 hy) hs).2
    rw [neg_neg, he] at h1
    have h2 : (fwdMap (drv a) T ((-y : ℝ) : ℂ)).re = m := by linarith
    have h3 := (zip_free h hT0 hT hs).1
    rw [re_eq h, h2] at h3
    obtain ⟨u, hu⟩ := hs
    exact ⟨-y, Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol (drv_c h) T.coe_nonneg hu, h3⟩

/-- At such points the argument of the inverse tends to `0`. -/
theorem far_arg {m : ℝ} (hm : bR (drv a) T < m ∨ m < bL (drv a) T) : Tendsto (zipArg a T) (𝓝[QH] (m : ℂ)) (𝓝 0) := by
  obtain ⟨y, h1, h2⟩ := far_free h hT0 hT hm
  have h3 := Supp8.BHMean.tendsto_im_logDerivFwd_of_notMem_closure (drv_c h) (drv_z h) T.coe_nonneg h1
  have h4 := zip_lim h hT0 hT (N27_4Fin.real_mem_Hbar m)
  rw [h2] at h4
  have h5 := (h3.comp (tendsto_nhdsWithin_iff.2 ⟨h4, by filter_upwards [self_mem_nhdsWithin] with v hv using (zip_out' h hT hv).1.1⟩)).neg
  rw [neg_zero] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  show -(logDerivFwd (drv a) T (zipMap a T v)).im = zipArg a T v
  rw [zip_eq h hT hv]; rfl

end

/-- **Between `bL` and `bR` the values are on the past.** -/
theorem in_past (E : Env k w a G) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life) {y : ℝ} (hy : y ∈ Ioo (bL (drv a) T) (bR (drv a) T)) : zipMap a T y ∈ a.η '' Icc 0 T := by
  by_contra hp
  have h := E.reg
  have : (𝓝[QH] (y : ℂ)).NeBot := Exist.StagedLaw.neBot_nhdsWithin_H_real y
  have h0 : (zipMap a T y).im = 0 := by
    have h1 := N27_4Fin.pt_zip (h.geo hT0 hT.le) (N27_4Fin.real_mem_Hbar y)
    exact (N62_4.zip_boundary_real_or_track h.gen h.fr.1 h.zero hT0 hT h1.symm).resolve_right hp
  obtain ⟨p, e⟩ : ∃ p : ℝ, zipMap a T y = p := ⟨(zipMap a T y).re, Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact h0)⟩
  rw [e] at hp
  have hcl : IsClosed (a.η '' Icc 0 T) := (N79_1Rul.Lau.path_compact h T).isClosed
  obtain ⟨ε, hε, h7⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hp
  have h1 := zip_lim h hT0 hT.le (N27_4Fin.real_mem_Hbar y)
  rw [e] at h1
  obtain ⟨v, h8, h9⟩ := ((h1.eventually (ball_mem_nhds (p : ℂ) hε)).and self_mem_nhdsWithin).exists
  have h9' := (zip_out' h hT.le h9).1
  have hoff : ball (p : ℂ) ε ∩ QH ⊆ N4_5L.offAt a T := by
    rw [N4_5ZP.offAt_eq, ENNReal.toNNReal_coe]
    exact fun q hq => ⟨hq.2, h7 hq.1⟩
  have hc : (p : ℂ) ∉ closure (fwdHull (drv a) T) := fun h10 => by
    obtain ⟨q, h11, h12⟩ := mem_closure_iff.1 h10 _ isOpen_ball (mem_ball_self hε)
    exact N78_Kmv.conn_open E.facts hT ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected hoff ⟨h8, h9'.1⟩ h9'.2 ⟨h11, h12.1⟩ h12
  have h10 := free_place h hT0 hT.le hc e
  rcases lt_trichotomy p 0 with h2 | h2 | h2
  · exact not_lt.2 (h10.2 h2) hy.1
  · exact hp ⟨0, ⟨le_rfl, bot_le⟩, by rw [h2, Complex.ofReal_zero]; exact E.facts.gen.1.1⟩
  · exact not_lt.2 (h10.1 h2) hy.2

theorem in_past_cl (E : Env k w a G) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life) (hne : bL (drv a) T < bR (drv a) T) {y : ℝ} (hy : y ∈ Icc (bL (drv a) T) (bR (drv a) T)) :
    zipMap a T y ∈ a.η '' Icc 0 T := by
  have hc : Continuous fun y : ℝ => zipMap a T y := (zip_plate E.reg hT0 hT.le).cont.comp_continuous Complex.continuous_ofReal N27_4Fin.real_mem_Hbar
  have hcl : IsClosed ((fun y : ℝ => zipMap a T y) ⁻¹' (a.η '' Icc 0 T)) := (N79_1Rul.Lau.path_compact E.reg T).isClosed.preimage hc
  rw [← closure_Ioo hne.ne] at hy
  exact hcl.closure_subset_iff.2 (fun v hv => in_past E hT0 hT hv) hy

/-- A value on the past which is not taken at the tip is not on the later path. -/
theorem off_future (E : Env k w a G) (hX : a.path.Simple) {κ : ℝ → ℝ≥0} (hκ : StrictMonoOn κ (Ico 0 1)) (hon : ∀ r : ℝ≥0, (r : ℝ≥0∞) < a.life → ∃ ρ ∈ Ico (0 : ℝ) 1, κ ρ = r)
    (hrun : ∀ r ∈ Ico (0 : ℝ) 1, a.path.run r = pt (a.η (κ r))) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (hT : κ ρ = T) (hT0 : 0 < T) (hl : (T : ℝ≥0∞) < a.life) {z : ℂ} (hz : z ∈ Hbar)
    (hz0 : z ≠ 0) (hp : zipMap a T z ∈ a.η '' Icc 0 T) : pt (zipMap a T z) ∉ a.path.run '' Icc ρ 1 := by
  rintro ⟨v, hv, e⟩
  obtain ⟨σ, hσ, e2⟩ := hp
  obtain ⟨ρ', hρ', rfl⟩ := hon σ ((ENNReal.coe_le_coe.2 hσ.2).trans_lt hl)
  rw [← e2, ← hrun ρ' hρ'] at e
  have h1 := hX ⟨hρ.1.trans hv.1, hv.2⟩ ⟨hρ'.1, hρ'.2.le⟩ e
  have h2 : κ ρ' = T := le_antisymm hσ.2 (hT ▸ hκ.monotoneOn hρ hρ' (h1 ▸ hv.1))
  rw [h2] at e2
  exact hz0 (N72_7Fin.Fot.Tu.Ffl.tip_only E.reg hT0 hl.le hz e2.symm)

/-- **Next to an interval of `[bL, bR]` without the tip** the inverse has no values on the later path `F`. -/
theorem flat (h : Reg w a) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) {F : Set Sph} (hF : IsClosed F) {c d : ℝ} (hcd : c ≤ d) (hoff : ∀ y ∈ Icc c d, pt (zipMap a T (y : ℝ)) ∉ F) :
    ∃ δ > 0, ∀ z ∈ Hbar, z.re ∈ Ioo (c - δ) (d + δ) → z.im < δ → pt (zipMap a T z) ∉ F := by
  have hc : ContinuousOn (fun z => pt (zipMap a T z)) Hbar := OnePoint.continuous_coe.comp_continuousOn (zip_plate h hT0 hT).cont
  obtain ⟨O, hO, e⟩ := continuousOn_iff'.1 hc Fᶜ hF.isOpen_compl
  have hK : IsCompact ((fun y : ℝ => (y : ℂ)) '' Icc c d) := isCompact_Icc.image Complex.continuous_ofReal
  have hKO : (fun y : ℝ => (y : ℂ)) '' Icc c d ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    exact (e.subset ⟨hoff y hy, N27_4Fin.real_mem_Hbar y⟩).1
  obtain ⟨δ, hδ, h1⟩ := hK.exists_thickening_subset_open hO hKO
  refine ⟨δ / 2, half_pos hδ, fun z hz h2 h3 => ?_⟩
  refine (e.symm.subset ⟨h1 (mem_thickening_iff.2 ⟨((max c (min z.re d) : ℝ) : ℂ), ⟨_, ⟨le_max_left _ _, max_le hcd (min_le_right _ _)⟩, rfl⟩, ?_⟩), hz⟩).1
  have h4 : |z.re - max c (min z.re d)| < δ / 2 := by
    rw [abs_lt]
    rcases le_total z.re d with h5 | h5 <;> rcases le_total c z.re with h6 | h6 <;>
      simp only [min_eq_left h5, min_eq_right h5, max_eq_right h6, max_eq_left h6, max_eq_right hcd] <;> constructor <;> linarith [h2.1, h2.2]
  have h5 : |z.im| < δ / 2 := by rwa [abs_of_nonneg (show 0 ≤ z.im from hz)]
  have h6 := Complex.norm_le_abs_re_add_abs_im (z - ((max c (min z.re d) : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h6
  rw [dist_eq_norm]; linarith

end IGBlueprint.Lib.N78_Mzw
