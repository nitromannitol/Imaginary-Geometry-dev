import IGBlueprint.Lib.N2_2Green4
import InteractingSLE.WangWu.BridgeTrace
import IGBlueprint.Couplings

/-!
# Node 2.2, item 3: the Green identity for a stage, in the node's terms

For a stage whose driver is continuous before its lifetime, starts at `0` and has a generating trace,
and a time `t` before the lifetime, the integral over `[0, t]` of the products of the tested chordal
Poisson kernels is `G_ℍ(φ, ψ) − G_A(φ, ψ)`, `A = ℍ \ (ℍ ∩ η[0, t])` (`green_stage`), the second clause
of `FieldMartAt`. The stage is continued after `t` (Leo's `exists_genTrace`); hulls and maps up to `t` only
see the driver on `[0, t']` for any `t' > t` (`fwdHull_congr`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Green

open QuantumZipper QuantumZipper.K3

theorem isForwardSol_mono {W : ℝ → ℝ} {z : ℂ} {T T'' : ℝ} {u : ℝ → ℂ} (hu : IsForwardSol W z T u)
    (h : T'' ≤ T) : IsForwardSol W z T'' u :=
  ⟨hu.1.mono (Icc_subset_Icc_right h), fun s hs => hu.2 s ⟨hs.1, hs.2.trans h⟩⟩

theorem swallowTime_le_iff {W : ℝ → ℝ} {z : ℂ} {t : ℝ} (ht : 0 ≤ t) :
    swallowTime W z ≤ ENNReal.ofReal t ↔ ∀ T, 0 ≤ T → (∃ u, IsForwardSol W z T u) → T ≤ t := by
  unfold swallowTime
  rw [sSup_le_iff]
  constructor
  · intro h T hT hex
    exact (ENNReal.ofReal_le_ofReal_iff ht).1 (h _ ⟨T, ⟨hT, hex⟩, rfl⟩)
  · rintro h _ ⟨T, ⟨hT, hex⟩, rfl⟩
    exact ENNReal.ofReal_le_ofReal (h T hT hex)

theorem swallowTime_le_congr {W W' : ℝ → ℝ} {T' t : ℝ} (ht : 0 ≤ t) (htT : t < T')
    (h : EqOn W W' (Icc 0 T')) (z : ℂ) :
    swallowTime W z ≤ ENNReal.ofReal t → swallowTime W' z ≤ ENNReal.ofReal t := by
  rw [swallowTime_le_iff ht, swallowTime_le_iff ht]
  rintro hW T hT ⟨u, hu⟩
  by_cases hTT : T ≤ T'
  · exact hW T hT ⟨u, (InteractingSLE.Ito.isForwardSol_iff_of_eqOn
      (fun s hs => h ⟨hs.1, hs.2.trans hTT⟩) u).2 hu⟩
  · exfalso
    have hu' := isForwardSol_mono hu (le_of_not_ge hTT)
    have := hW T' (ht.trans htT.le) ⟨u, (InteractingSLE.Ito.isForwardSol_iff_of_eqOn h u).2 hu'⟩
    linarith

/-- Hulls up to `t` only see the driver on `[0, T']`, `T' > t`. -/
theorem fwdHull_congr {W W' : ℝ → ℝ} {T' t : ℝ} (ht : 0 ≤ t) (htT : t < T')
    (h : EqOn W W' (Icc 0 T')) : fwdHull W t = fwdHull W' t := by
  ext z
  exact ⟨fun hz => ⟨hz.1, swallowTime_le_congr ht htT h z hz.2⟩,
    fun hz => ⟨hz.1, swallowTime_le_congr ht htT h.symm z hz.2⟩⟩

theorem im_two_div (w : ℂ) : (2 / w).im = 2 * (w⁻¹).im := by
  rw [div_eq_mul_inv, Complex.mul_im]; simp

/-- The chordal Poisson kernel of a drive is minus the cut Poisson factor of a continued driver. -/
theorem chordPoisson_eq {a : Drive} {W' : ℝ → ℝ} {T' : ℝ}
    (heq : EqOn (InteractingSLE.Ito.rpath a.W) W' (Icc 0 T')) {s : ℝ} (hs : 0 ≤ s) (hsT : s < T')
    (hlife : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    chordPoisson a s.toNNReal z = -pk W' s z := by
  have hcs : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs
  have hhull : a.hull s.toNNReal = fwdHull W' s := by
    rw [Drive.hull, hcs]
    exact fwdHull_congr hs hsT heq
  have hmap : a.centered s.toNNReal z = fwdMap W' s z := by
    rw [Drive.centered, hcs]
    exact InteractingSLE.Ito.fwdMap_congr_of_eqOn_of_le heq hsT.le
  unfold chordPoisson pk
  have hiff : z ∈ IGBlueprint.H \ a.hull s.toNNReal ↔ ENNReal.ofReal s < swallowTime W' z := by
    rw [hhull]
    constructor
    · intro h; exact not_le.1 fun h' => h.2 ⟨hz, h'⟩
    · intro h; exact ⟨hz, fun h' => not_le.2 h h'.2⟩
  by_cases h : ENNReal.ofReal s < swallowTime W' z
  · rw [if_pos ⟨hlife, hiff.2 h⟩, if_pos h, hmap, im_two_div]; ring
  · rw [if_neg fun h' => h (hiff.1 h'.2), if_neg h, neg_zero]

/-- A test function of the half-plane window as a QuantumZipper test function. -/
def toTF (φ : HTest) : TestFun QuantumZipper.H :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩

theorem against_chordPoisson {a : Drive} {W' : ℝ → ℝ} {T' : ℝ}
    (heq : EqOn (InteractingSLE.Ito.rpath a.W) W' (Icc 0 T')) {s : ℝ} (hs : 0 ≤ s) (hsT : s < T')
    (hlife : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life) (φ : HTest) :
    against (chordPoisson a s.toNNReal) φ = -∫ z, pk W' s z * φ z := by
  rw [against, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ QuantumZipper.H
  · simp only [chordPoisson_eq heq hs hsT hlife hz]; ring
  · have h0 : φ z = 0 := zero_of_notMem_H (toTF φ) hz
    simp [h0]

/-- **The Green identity for a stage** (second clause of `FieldMartAt`). -/
theorem green_stage (a : Stage) (hgen : InteractingSLE.IsGeneratingTrace a.W a.life a.η)
    (hw : ContinuousOn a.W {s | (s : ℝ≥0∞) < a.life}) (hw0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (φ ψ : HTest) :
    IntervalIntegrable (fun s : ℝ => against (chordPoisson a.toDrive s.toNNReal) φ *
        against (chordPoisson a.toDrive s.toNNReal) ψ) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, against (chordPoisson a.toDrive s.toNNReal) φ *
          against (chordPoisson a.toDrive s.toNNReal) ψ =
        greenCov (points hWin) φ ψ - greenCov (IGBlueprint.H \ (IGBlueprint.H ∩ a.track t)) φ ψ := by
  obtain ⟨W', η', T', htT', hg, heq, himg⟩ :=
    InteractingSLE.IsGeneratingTrace.exists_genTrace hgen hw hw0 ht
  have hcp : ∀ s ∈ Icc (0 : ℝ) t, ∀ χ : HTest,
      against (chordPoisson a.toDrive s.toNNReal) χ = -∫ z, pk W' s z * χ z := by
    intro s hs χ
    have hle : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ t := by
      exact_mod_cast (Real.toNNReal_le_iff_le_coe.2 hs.2)
    exact against_chordPoisson heq hs.1 (lt_of_le_of_lt hs.2 htT') (lt_of_le_of_lt hle ht) χ
  have heqOn : EqOn (fun s : ℝ => against (chordPoisson a.toDrive s.toNNReal) φ *
        against (chordPoisson a.toDrive s.toNNReal) ψ)
      (fun s => (∫ z, pk W' s z * (toTF φ).1 z) * ∫ z, pk W' s z * (toTF ψ).1 z) (Icc 0 t) := by
    intro s hs
    simp only [hcp s hs φ, hcp s hs ψ, neg_mul_neg]
    rfl
  have hTG := tested_green hg (T := (t : ℝ)) t.2 (toTF φ) (toTF ψ)
  have h0t : (0 : ℝ) ≤ t := t.2
  refine ⟨?_, ?_⟩
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le h0t).2 ?_
    exact IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0t).1 hTG.1)
      (fun s hs => (heqOn ⟨hs.1.le, hs.2⟩).symm) measurableSet_Ioc
  · rw [intervalIntegral.integral_congr (fun s hs => heqOn (by rwa [uIcc_of_le h0t] at hs)), hTG.2]
    have hA : IGBlueprint.H \ (IGBlueprint.H ∩ a.track t) = QuantumZipper.H \ η' '' Icc 0 (t : ℝ) := by
      rw [himg, Stage.track]
      exact diff_self_inter
    rw [hA]
    rfl

/-- The tested Green energy of the stage up to `t` is at most the half-plane Green energy. -/
theorem green_stage_le (a : Stage) (hgen : InteractingSLE.IsGeneratingTrace a.W a.life a.η)
    (hw : ContinuousOn a.W {s | (s : ℝ≥0∞) < a.life}) (hw0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (φ : HTest) :
    ∫ s in (0 : ℝ)..t, against (chordPoisson a.toDrive s.toNNReal) φ ^ 2 ≤
      greenCov (points hWin) φ φ := by
  have h := (green_stage a hgen hw hw0 ht φ φ).2
  simp only [← sq] at h
  rw [h]
  obtain ⟨W', η', T', htT', hg, heq, himg⟩ :=
    InteractingSLE.IsGeneratingTrace.exists_genTrace hgen hw hw0 ht
  have hA : IGBlueprint.H \ (IGBlueprint.H ∩ a.track t) = QuantumZipper.H \ η' '' Icc 0 (t : ℝ) := by
    rw [himg, Stage.track]
    exact diff_self_inter
  have hpsd := zeroGFFTestCov_psd (hg.isOpen_compl_image t) diff_subset (n := 1)
    (fun _ => toTF φ) (fun _ => 1)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul] at hpsd
  rw [hA]
  have : 0 ≤ greenCov (QuantumZipper.H \ η' '' Icc 0 (t : ℝ)) φ φ := hpsd
  linarith

end IGBlueprint.Lib.N2_2Green
