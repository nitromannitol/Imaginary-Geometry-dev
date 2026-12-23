import IGBlueprint.Lib.N62_5FinVal
import IGBlueprint.Lib.N62_1FinJmp
import IGBlueprint.Lib.N43_3FinRstEnd
import IGBlueprint.Lib.N62_7FinWrd

/-!
# Node 62.5: the mean in the slit

`mean_slit`: the mean of the field given the ray, carried to the hydrodynamic chart and corrected by the argument, is the mean of the
data of the slit. Both are harmonic, they have the same boundary values off the changes, and the growth is logarithmic.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N62_2Fin
open IGBlueprint.Lib.N62_1Fin (value_left value_right out_im out_arg out_notMem)
open IGBlueprint.Lib.N62_7Fin (Slit slit_valid old_eq)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg)
open IGBlueprint.Lib.N27_1Fin (Reads)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N43_3Fin.Rst (zero_of_charts lift_harm arg_log bank_add bank_neg inv_H inv_top)
open SupercriticalConformalCovariance (IsConformalBijection)
local notation "QH" => QuantumZipper.H

/-- A chart at the boundary of the exterior of a compact set is one at the boundary of the set. -/
theorem bank_ext {T : Set ℂ} (hT : IsCompact T) {g : ℂ → ℂ} {r : ℝ} (h1 : bankChart (QH \ fillH T) r g) : bankChart (H \ T) r g := by
  have hsub : QH \ fillH T ⊆ H \ T := InteractingSLE.HalfPlaneSep.H_diff_fillH_subset_H_diff hT.isClosed
  refine ⟨h1.1, h1.2.1, h1.2.2.1, fun w hw => hsub (h1.2.2.2.1 hw), fun x hx L hL hLc => ?_⟩
  have h2 : L ∩ closure (QH \ fillH T) = L ∩ (QH \ fillH T) := by
    refine subset_antisymm (fun w hw => ⟨hw.1, (hL hw.1).1, fun h3 => ?_⟩) (inter_subset_inter_right _ subset_closure)
    have h4 := InteractingSLE.mem_closure_of_mem_fillH_of_mem_closure h3 hw.2
    rw [hT.isClosed.closure_eq] at h4
    exact (hL hw.1).2 h4
  have h3 : IsCompact (L ∩ (QH \ fillH T)) := by rw [← h2]; exact hLc.inter_right isClosed_closure
  filter_upwards [h1.2.2.2.2 x hx _ inter_subset_right h3, self_mem_nhdsWithin] with w hw hw' hwL
  exact hw ⟨hwL, h1.2.2.2.1 hw'⟩

/-- The difference of the two means. -/
def gap (a : Arrival) (m : ℂ → ℝ) (y : ℂ) : ℝ :=
  m (hf a.stem y) + (a.θ * chi a.k - chi a.k * a.stem.hydroArg y) - a.slitData.mean y

section Mean

variable {a : Arrival} {m : ℂ → ℝ}

/-- **The limits on the banks.** -/
theorem bank_lim (hk : flowing a.k) (S : Slit a.stem a.z a.x a.port a.seam)
    (h : Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2) (hB : Banked a.z a.ray a.stem a.corners.1 a.corners.2 a.seam)
    (hpl : ∀ q : ℚ, Ray.live (around hWin a.z) a.ray q →
      ∃ e : PlaneRay, Fine e ∧ Reads hWin a.z a.ray e q ∧ Bnk a.k a.θ a.z (H \ a.stem.finiteTrace) m e q)
    (hj : (pas a).terminalIndex a.x a.index) (s : Side) {t : ℝ} (ht : t ∈ bankOf a.corners.1 a.corners.2 a.seam s) :
    Tendsto (fun y => m (hf a.stem y) + (a.θ * chi a.k - chi a.k * a.stem.hydroArg y)) (𝓝[H] (t : ℂ))
      (𝓝 (arriveHeight a.k a.index s)) := by
  have hm : a.corners.1 < a.seam ∧ a.seam < a.corners.2 := S.mid
  obtain ⟨Λ, hΛ⟩ := h.near.exists_secArg
  have hS : MapsTo (hf a.stem) QH (H \ a.stem.finiteTrace) := fun y hy => N59_2Fin.ext_sub h.sub (h.bij.mapsTo hy)
  have hdiag : ∀ {v : ℝ}, Tendsto (fun y => m (hf a.stem y) + a.θ * chi a.k - chi a.k * Λ (y, y)) (𝓝[QH] (t : ℂ)) (𝓝 v) →
      Tendsto (fun w => m (hf a.stem w) + (a.θ * chi a.k - chi a.k * a.stem.hydroArg w)) (𝓝[H] (t : ℂ)) (𝓝 v) := fun ht => by
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [N43_3Fin.Rst.diag_eq hΛ h.lift.1 h.lift.2 y hy]; ring
  have hinj : InjOn (fun t : ℝ => hf a.stem t) (bankOf a.corners.1 a.corners.2 a.seam s) := fun u hu v hv' huv => by
    have h6 := S.inj s
    have h7 : ∀ {u}, u ∈ bankOf a.corners.1 a.corners.2 a.seam s → u ∈ uIoo a.seam (a.port s) := fun {u} hu => by
      cases s
      · show u ∈ uIoo a.seam a.corners.1; rw [uIoo_of_gt hm.1]; exact hu
      · show u ∈ uIoo a.seam a.corners.2; rw [uIoo_of_lt hm.2]; exact hu
    have h8 := h6 ⟨u, h7 hu, rfl⟩ ⟨v, h7 hv', rfl⟩ (by rw [S.f_real, S.f_real]; exact congrArg _ huv)
    exact_mod_cast OnePoint.coe_injective h8
  have hP : period a.k = 2 * π * chi a.k := rfl
  cases s
  · obtain ⟨b', hb', hL⟩ := value_left hk h.lnd hpl h.crn ((h.tip_iff _).2 (Or.inl rfl)) hS hΛ hj
    obtain ⟨t₀, ht₀, ht₀'⟩ := exists_between (lt_min hb' hm.1)
    have h6 := bank_all (a := a.corners.1) (b := a.seam) (fun t₁ ht₁ => by
      obtain ⟨δ, hδ, n, hn⟩ := bank_near hk h hpl hS hΛ hB (s := .left) hinj ht₁
      exact ⟨δ, hδ, _, hn⟩) ⟨ht₀, ht₀'.trans_le (min_le_right _ _)⟩ (hL t₀ ⟨ht₀, ht₀'.trans_le (min_le_left _ _)⟩) t ht
    have h7 : arriveHeight a.k a.index .left = lam a.k - 2 * π * chi a.k + a.index * (2 * π * chi a.k) := by
      show lam a.k - period a.k + (a.index : ℝ) * period a.k = _
      rw [hP]
    rw [h7]
    exact hdiag h6
  · obtain ⟨a', ha', hR⟩ := value_right hk h.lnd hpl h.crn hS hΛ hj
    obtain ⟨t₀, ht₀, ht₀'⟩ := exists_between (max_lt ha' hm.2)
    have h6 := bank_all (a := a.seam) (b := a.corners.2) (fun t₁ ht₁ => by
      obtain ⟨δ, hδ, n, hn⟩ := bank_near hk h hpl hS hΛ hB (s := .right) hinj ht₁
      exact ⟨δ, hδ, _, hn⟩) ⟨(le_max_right _ _).trans_lt ht₀, ht₀'⟩ (hR t₀ ⟨(le_max_left _ _).trans_lt ht₀, ht₀'⟩) t ht
    have h7 : arriveHeight a.k a.index .right = -lam a.k + a.index * (2 * π * chi a.k) := by
      show -lam a.k + (a.index : ℝ) * period a.k = _
      rw [hP]
    rw [h7]
    exact hdiag h6

/-- **The boundary values.** -/
theorem gap_lim (hk : flowing a.k) (hb : a.b.valid) (S : Slit a.stem a.z a.x a.port a.seam)
    (h : Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2) (hB : Banked a.z a.ray a.stem a.corners.1 a.corners.2 a.seam)
    (hpl : ∀ q : ℚ, Ray.live (around hWin a.z) a.ray q →
      ∃ e : PlaneRay, Fine e ∧ Reads hWin a.z a.ray e q ∧ Bnk a.k a.θ a.z (H \ a.stem.finiteTrace) m e q)
    (hj : (pas a).terminalIndex a.x a.index)
    (hline : ∀ y : ℝ, y ∉ a.b.changes → (y : ℂ) ∉ a.stem.finiteTrace → Tendsto m (𝓝[H] (y : ℂ)) (𝓝 (a.b.value y)))
    {t : ℝ} (ht : t ∉ a.slitData.changes) : Tendsto (gap a m) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hv := (N25_6Fin.mean_spec (slit_valid S hb)).2.2 t ht
  have hy' : t ∉ insert a.corners.1 (insert a.seam (insert a.corners.2 (a.angleData.changes.image a.oldVertex))) := ht
  simp only [Finset.mem_insert, not_or] at hy'
  obtain ⟨h1, h2, h3, h4⟩ := hy'
  have hm : a.corners.1 < a.seam ∧ a.seam < a.corners.2 := S.mid
  suffices h5 : Tendsto (fun y => m (hf a.stem y) + (a.θ * chi a.k - chi a.k * a.stem.hydroArg y)) (𝓝[H] (t : ℂ))
      (𝓝 (a.slitData.value t)) by
    have := h5.sub hv
    rw [sub_self] at this
    exact this
  by_cases ho : t < a.corners.1 ∨ a.corners.2 < t
  · -- outside the corners
    have h7 : t ∉ Icc (a.port .left) (a.port .right) := fun h => by
      rcases ho with h6 | h6
      · exact absurd h.1 (not_le.2 h6)
      · exact absurd h.2 (not_le.2 h6)
    have hre : (value (a.stem.hydroChart (realPt t))).re = (hf a.stem t).re := by rw [S.f_real]; rfl
    have h8 : (hf a.stem t).re ∉ a.b.changes := fun h =>
      h4 (Finset.mem_image.2 ⟨_, h, old_eq S h7 hre⟩)
    have e : hf a.stem t = (((hf a.stem t).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [out_im h ho]; simp)
    have h9 := hline _ h8 (by rw [← e]; exact out_notMem h ho)
    rw [← e] at h9
    have h10 : Tendsto (hf a.stem) (𝓝[H] (t : ℂ)) (𝓝[H] (hf a.stem t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(h.near.cont t (by simp)).tendsto.mono_left (nhdsWithin_mono _ N59_2Fin.H_sub), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw using (h.bij.mapsTo hw).1
    have h11 := (h9.comp h10).add (tendsto_const_nhds (x := a.θ * chi a.k) |>.sub ((out_arg h ho).const_mul (chi a.k)))
    rw [mul_zero, sub_zero] at h11
    have h12 : a.slitData.value t = a.b.value (hf a.stem t).re + a.θ * chi a.k := by
      show (if t < a.corners.1 ∨ a.corners.2 < t then _ else _) = _
      rw [ite_eq_left ho]
      show a.b.value _ + _ = _
      rw [hre]
    rw [h12]
    exact h11
  · -- on the banks
    push Not at ho
    have hl : a.corners.1 < t := lt_of_le_of_ne ho.1 fun h0 => h1 h0.symm
    have hr : t < a.corners.2 := lt_of_le_of_ne ho.2 h3
    have hval : a.slitData.value t = arriveHeight a.k a.index (if t < a.seam then .left else .right) :=
      ite_eq_right (not_or.2 ⟨not_lt.2 hl.le, not_lt.2 hr.le⟩)
    rcases lt_or_gt_of_ne h2 with h5 | h5
    · rw [hval, ite_eq_left h5]
      exact bank_lim hk S h hB hpl hj .left ⟨hl, h5⟩
    · rw [hval, ite_eq_right (not_lt.2 h5.le)]
      exact bank_lim hk S h hB hpl hj .right ⟨h5, hr⟩

/-- The growth in a chart. -/
theorem gap_grow (hv : a.slitData.valid) {g : ℂ → ℂ} {r : ℝ} (hg : MapsTo g (halfDisk r) H)
    (h1 : chartBound (m ∘ (hf a.stem ∘ g)) r)
    (h2 : ∃ C : ℝ, 0 < C ∧ ∀ w ∈ halfDisk r, |a.stem.hydroArg (g w)| ≤ C * (1 + max 0 (-Real.log w.im))) :
    chartBound (fun w => gap a m (g w)) r := by
  intro u hu
  obtain ⟨C, hC, hCb⟩ := h1 u hu
  obtain ⟨C', hC', hCb'⟩ := h2
  obtain ⟨Cs, hCs⟩ := (N25_6Fin.mean_spec hv).2.1
  refine ⟨C + |a.θ * chi a.k| + |chi a.k| * C' + |Cs|, by positivity, fun w hw => ?_⟩
  have hwr : w ∈ halfDisk r := ⟨hw.1, ball_subset_ball hu.2.le hw.2⟩
  have e1 : |m (hf a.stem (g w))| ≤ C * (1 + max 0 (-Real.log w.im)) := hCb w hw
  have e2 := hCb' w hwr
  have e3 := (hCs _ (hg hwr)).trans (le_abs_self _)
  set M := 1 + max 0 (-Real.log w.im) with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith [le_max_left 0 (-Real.log w.im)]
  have e5 : |chi a.k * a.stem.hydroArg (g w)| ≤ |chi a.k| * (C' * M) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
  have e7 : |a.θ * chi a.k| ≤ |a.θ * chi a.k| * M := le_mul_of_one_le_right (abs_nonneg _) hM1
  have e9 : |Cs| ≤ |Cs| * M := le_mul_of_one_le_right (abs_nonneg _) hM1
  show |gap a m (g w)| ≤ _
  unfold gap
  have f1 := abs_sub (m (hf a.stem (g w)) + (a.θ * chi a.k - chi a.k * a.stem.hydroArg (g w))) (a.slitData.mean (g w))
  have f2 := abs_add_le (m (hf a.stem (g w))) (a.θ * chi a.k - chi a.k * a.stem.hydroArg (g w))
  have f3 := abs_sub (a.θ * chi a.k) (chi a.k * a.stem.hydroArg (g w))
  linarith

/-- **The mean in the slit.** -/
theorem mean_slit (hk : flowing a.k) (hb : a.b.valid) (S : Slit a.stem a.z a.x a.port a.seam)
    (h : Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2) (hB : Banked a.z a.ray a.stem a.corners.1 a.corners.2 a.seam)
    (hpl : ∀ q : ℚ, Ray.live (around hWin a.z) a.ray q →
      ∃ e : PlaneRay, Fine e ∧ Reads hWin a.z a.ray e q ∧ Bnk a.k a.θ a.z (H \ a.stem.finiteTrace) m e q)
    (hj : (pas a).terminalIndex a.x a.index)
    (hline : ∀ y : ℝ, y ∉ a.b.changes → (y : ℂ) ∉ a.stem.finiteTrace → Tendsto m (𝓝[H] (y : ℂ)) (𝓝 (a.b.value y)))
    (hgrow : ∀ g r, bankChart (H \ a.stem.finiteTrace) r g → chartBound (m ∘ g) r) (hharm : Harmonic (H \ a.stem.finiteTrace) m) :
    ∀ v ∈ H, m (hf a.stem v) + (a.θ * chi a.k - chi a.k * a.stem.hydroArg v) = a.slitData.mean v := by
  have hv := slit_valid S hb
  have hF : IsConformalBijection (hf a.stem) H (ext a.stem) := ⟨h.near.diff, h.bij⟩
  have hsub : ext a.stem ⊆ H \ a.stem.finiteTrace := N59_2Fin.ext_sub h.sub
  have hgrow' : ∀ g r, bankChart (ext a.stem) r (hf a.stem ∘ g) → chartBound (m ∘ (hf a.stem ∘ g)) r := fun g r hg => by
    exact hgrow _ r (bank_ext (N59_2Fin.isCompact_slit h.sub) hg)
  have hD : InnerProductSpace.HarmonicOnNhd (gap a m) H := by
    have h1 : InnerProductSpace.HarmonicOnNhd (fun y => m (hf a.stem y)) H := fun y hy =>
      N4_1.harmonicAt_comp (hharm _ (hsub (hF.2.mapsTo hy))) (hF.1.analyticAt (H_open.mem_nhds hy))
    have h2 : InnerProductSpace.HarmonicOnNhd a.stem.hydroArg H := lift_harm hF.1 h.lift.1
    exact (h1.add ((InnerProductSpace.harmonicOnNhd_const _).sub (h2.const_smul (c := chi a.k)))).sub (N25_6Fin.mean_spec hv).1
  intro v hvH
  refine sub_eq_zero.1 (zero_of_charts hD (S := (a.slitData.changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht => ?_) ?_ ?_ v hvH)
  · exact gap_lim hk hb S h hB hpl hj hline ht
  · intro x₀ r hr0
    have hm : MapsTo (fun w : ℂ => (x₀ : ℂ) + w) (halfDisk r) H := fun w hw => by
      have : 0 < w.im := hw.1
      show 0 < ((x₀ : ℂ) + w).im
      simpa using this
    refine gap_grow hv hm (hgrow' _ r (bank_add hF x₀ hr0)) ?_
    obtain ⟨C, hC, h1⟩ := arg_log hF.1 hF.2.injOn h.lift.1 (|x₀| + r)
    refine ⟨C, hC, fun w hw => ?_⟩
    have h2 := h1 _ (hm hw) ((norm_add_le _ _).trans (by
      have hwn : ‖w‖ < r := by have := hw.2; rwa [mem_ball_zero_iff] at this
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith))
    simpa using h2
  · obtain ⟨r, hr0, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((h.lift.2.comp inv_top).eventually (ball_mem_nhds 0 one_pos))
    refine ⟨r, hr0, gap_grow hv (g := fun w => -w⁻¹) (fun w hw => inv_H hw.1) (hgrow' _ r (bank_neg hF hr0)) ⟨1, one_pos, fun w hw => ?_⟩⟩
    have h2 : a.stem.hydroArg (-w⁻¹) ∈ ball (0 : ℝ) 1 := h1 ⟨by rw [Complex.ofReal_zero]; exact hw.2, hw.1⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at h2
    show |a.stem.hydroArg (-w⁻¹)| ≤ _
    linarith [le_max_left 0 (-Real.log w.im)]

end Mean

end IGBlueprint.Lib.N62_5Fin
