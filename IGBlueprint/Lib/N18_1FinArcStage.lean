import IGBlueprint.Lib.N18_1FinStepB
import IGBlueprint.Lib.N18_1FinAng
import IGBlueprint.Lib.N18_1FinEnds
import IGBlueprint.Lib.N9_5FinGeo
import IGBlueprint.Lib.N4_5ZL
import IGBlueprint.Lib.N4_5MeanObserveCorrect
import IGBlueprint.Lib.ChartChoice
import IGBlueprint.Lib.N5_2FinM

/-!
# Node 18.1: the marked stage of a simple chord and the limits of its means

`marked b`: the stage `b` with the images of `0⁻` and `0⁺` as marks. For every word `adjacent l r` it
satisfies the hypotheses of the frozen value (`N4_5ZL.frozen_good`); a pocket of a simple chord closes at
time infinity, so the stage means converge there (`mean_lim`). `mean_eq`: the means in terms of angles.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin.Arc

open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.StrongMarkov (GoodSt ContStage continuous_realDriver realDriver_zero)
open QuantumZipper (fwdHull fwdMap logDerivFwd)
open IGBlueprint.Lib.N5_4Fin (Alive)
open InteractingSLE.Certify2426 (isLeftForceImage_iff isRightForceImage_iff)

/-- The stage with the images of `0⁻` and `0⁺` as its marks. -/
def marked (b : Stage) : Stage where
  W := b.W
  V s i t := if i = 0 then s.select (b.W t + lEnd b.toDrive.realDriver t) (b.W t + rEnd b.toDrive.realDriver t) else 0
  life := b.life
  η := b.η

theorem left_image {W : ℝ≥0 → ℝ} (hW : Continuous W) (h0 : W 0 = 0) :
    IsLeftForceImage W 0 (fun t => W t + lEnd (fun s : ℝ => W s.toNNReal) t) :=
  ⟨hW, h0, le_rfl, fun _ => rfl⟩

theorem right_image {W : ℝ≥0 → ℝ} (hW : Continuous W) (h0 : W 0 = 0) :
    IsRightForceImage W 0 (fun t => W t + rEnd (fun s : ℝ => W s.toNNReal) t) :=
  ⟨hW, h0, le_rfl, fun _ => rfl⟩

theorem cont_left {W : ℝ≥0 → ℝ} (hW : Continuous W) (h0 : W 0 = 0) :
    Continuous fun t : ℝ≥0 => W t + lEnd (fun s : ℝ => W s.toNNReal) t := by
  have h := (isLeftForceImage_iff.1 (left_image hW h0)).2.2.2
  refine Continuous.congr ?_ fun t => (h t).symm
  exact ((continuousOn_rightImg (hW.comp continuous_real_toNNReal).neg _).comp_continuous
    NNReal.continuous_coe fun t => t.coe_nonneg).neg

theorem cont_right {W : ℝ≥0 → ℝ} (hW : Continuous W) (h0 : W 0 = 0) :
    Continuous fun t : ℝ≥0 => W t + rEnd (fun s : ℝ => W s.toNNReal) t := by
  have h := (isRightForceImage_iff.1 (right_image hW h0)).2.2.2
  refine Continuous.congr ?_ fun t => (h t).symm
  exact (continuousOn_rightImg (hW.comp continuous_real_toNNReal) _).comp_continuous
    NNReal.continuous_coe fun t => t.coe_nonneg

variable {b : Stage} (hb : b ∈ GoodSt)
include hb

theorem marked_frozen (l r : ℝ) : (marked b).toDrive.frozen (.adjacent l r) := by
  have hW := hb.2.2.1.1
  have h0 := hb.2.2.2
  refine ⟨hW, fun s i => ?_, fun s i hi => ?_, fun t ht => ?_⟩
  · by_cases h : i = 0
    · cases s
      · exact (cont_left hW h0).congr fun t => by simp [marked, h, Side.select]; rfl
      · exact (cont_right hW h0).congr fun t => by simp [marked, h, Side.select]; rfl
    · exact continuous_const.congr (f := fun _ => (0 : ℝ)) fun t => by simp [marked, h]
  · have h : i ≠ 0 := by
      rintro rfl
      cases s <;> simp [Word.atSide, Word.adjacent, Side.select] at hi
    funext t
    simp [marked, h]
  · have : (marked b).life = ⊤ := hb.2.1
    rw [this] at ht
    exact absurd ht (by simp)

theorem marked_transports (l r : ℝ) : (marked b).toDrive.transports (.adjacent l r) := by
  have hW := hb.2.2.1.1
  have h0 := hb.2.2.2
  have hcW := hW.comp continuous_real_toNNReal
  intro t _
  have hstop : Continuous (b.stopW t) := hW.comp (continuous_const.min continuous_id)
  have hzero : b.stopW t 0 = 0 := by simp [Drive.stopW, h0]
  have hag : ∀ q : ℝ≥0, q ≤ t → EqOn (fun s : ℝ => b.stopW t s.toNNReal) (fun s : ℝ => b.W s.toNNReal) (Icc 0 (q : ℝ)) :=
    fun q hq s hs => (N4_5ZH.stop_agree b t s ⟨hs.1, hs.2.trans (by exact_mod_cast hq)⟩).symm
  constructor
  · intro i
    have hi : i = ⟨0, one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    refine ⟨_, left_image hstop hzero, fun q hq => ?_⟩
    have e1 := (isLeftForceImage_iff.1 (left_image hstop hzero)).2.2.2 q
    have e2 := (isLeftForceImage_iff.1 (left_image hW h0)).2.2.2 q
    show b.W q + lEnd (fun s : ℝ => b.W s.toNNReal) q = _
    refine e2.trans (Eq.trans (congrArg Neg.neg ?_) e1.symm)
    exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr hcW.neg q.coe_nonneg
      (fun s hs => congrArg Neg.neg (hag q hq.2 hs)) _).symm
  · intro i
    have hi : i = ⟨0, one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    refine ⟨_, right_image hstop hzero, fun q hq => ?_⟩
    have e1 := (isRightForceImage_iff.1 (right_image hstop hzero)).2.2.2 q
    have e2 := (isRightForceImage_iff.1 (right_image hW h0)).2.2.2 q
    show b.W q + rEnd (fun s : ℝ => b.W s.toNNReal) q = _
    refine e2.trans (Eq.trans ?_ e1.symm)
    exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr hcW q.coe_nonneg (hag q hq.2) _).symm

omit hb in
theorem exit_pole {c : Curve} {p : Pocket} (hp : p.ofChord c) (ho : c.openTrace ⊆ half) (h1 : c.run 1 = pole) :
    p.exit = pole := by
  show p.chart pole = _
  rw [hp.2.2.2.2.1.1.2.2, (ChartChoice.ends_of_ofChord hp ho).2, h1]

section
variable (hinj : Function.Injective b.η) (hpos : ∀ t, 0 < t → 0 < (b.η t).im)
include hinj

theorem marked_simple : N2_8.SimpleStage (marked b) :=
  N2_8.simpleStage_of (a := marked b) hb.1.1 hb.2.2.1.1 hb.2.2.2 hinj.injOn

include hpos

theorem marked_open : b.path.openTrace ⊆ half ∧ b.path.run 1 = pole := by
  obtain ⟨φ, -, hsurj, hφ0, hφ1, hrun, hlt⟩ :=
    N5_2Fin.path_clock hb.1 (N2_8.simpleStage_of hb.1.1 hb.2.2.1.1 hb.2.2.2 hinj.injOn)
      (by rw [hb.2.1]; exact ENNReal.zero_lt_top)
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu⟩ := hsurj ⟨s, hs.1.le, hs.2.le⟩
    have hus : (φ u : ℝ) = s := congrArg Subtype.val hu
    have hu1 := (hlt u (by rw [hus]; exact hs.2)).1
    have hu0 : 0 < (u : ℝ) := by
      refine lt_of_le_of_ne u.2.1 fun h => ?_
      have : u = 0 := Subtype.ext h.symm
      rw [this, hφ0] at hus
      exact hs.1.ne hus
    rw [← hus, hrun, Stage.fromTime, ite_eq_left hu1]
    exact ⟨_, hpos _ (Real.toNNReal_pos.2 (div_pos hu0 (by linarith))), rfl⟩
  · have h := hrun 1
    rw [hφ1] at h
    have e : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [e] at h
    rw [h, Stage.fromTime, ite_eq_right (lt_irrefl _), Stage.endPoint, ite_eq_left hb.2.1]

variable {p : Pocket} (hp : p.ofChord b.path)
include hp

theorem marked_froz (k l r : ℝ) :
    N4_5ZE.closeTime (marked b) p = ⊤ ∧ N4_5ZL.Frozen k (.adjacent l r) (marked b) p := by
  obtain ⟨ho, h1⟩ := marked_open hb hinj hpos
  constructor
  · unfold N4_5ZE.closeTime
    rw [ite_eq_left (exit_pole hp ho h1)]
  · exact N4_5ZL.frozen_good (a := marked b) k (.adjacent l r) hb.1 (marked_frozen hb l r) (marked_simple hb hinj) hb.2.2.2
      (marked_transports hb l r) hp (Or.inl (Or.inl hb.2.1))

omit hb hinj hpos hp in
theorem top_le : (atTop : Filter ℝ≥0) ≤ comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] ⊤) := by
  refine tendsto_iff_comap.1 (tendsto_nhdsWithin_iff.2 ⟨ENNReal.tendsto_coe_nhds_top.2 tendsto_id, ?_⟩)
  exact Eventually.of_forall fun s => ENNReal.coe_lt_top

/-- A pocket of a simple chord is never swallowed. -/
theorem pocket_out {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) {t : ℝ} (_ : 0 ≤ t) :
    localCoord p.chart ζ ∈ QuantumZipper.H \ fwdHull b.toDrive.realDriver t := by
  refine ⟨N9_5Fin.pocket_H hp hζ, fun h => ?_⟩
  obtain ⟨h1, -, h2, -⟩ := marked_froz hb hinj hpos hp 4 0 0
  rw [h1] at h2
  obtain ⟨s, hs, hts⟩ := ((h2.filter_mono top_le).and (eventually_ge_atTop t.toNNReal)).exists
  exact hs ζ hζ (QuantumZipper.fwdHull_mono.1 (Real.toNNReal_le_iff_le_coe.1 hts) h)

/-- The means converge at infinity. -/
theorem mean_lim (k l r : ℝ) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) :
    Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k (.adjacent l r) (marked b) s (localCoord p.chart ζ)) atTop
      (𝓝 (p.side.select (N9_5Fin.two (-lam k) (-(lam k * (1 + l))) ζ) (N9_5Fin.two (lam k * (1 + r)) (lam k) ζ) +
        chi k * p.arg ζ)) := by
  obtain ⟨h1, -, -, u, hu, hl⟩ := marked_froz hb hinj hpos hp k l r
  rw [h1] at hl
  have h2 := (hl.tendsto_at hζ).mono_left top_le
  refine h2.trans (le_of_eq ?_)
  congr 2
  cases hs : p.side with
  | left =>
    refine N9_5Fin.two_mean (N4_5J.changes_finite hp _) hu (fun x hx => ?_) (fun x hx => ?_) hζ
    · have h1 : x ∉ p.side.ray := by rw [hs]; simpa [Side.ray, Side.sign] using hx.le
      rw [Pocket.pocketHeights, ite_eq_right h1, hs]; simp [Side.sign]
    · have h1 : x ∈ p.side.ray := by rw [hs]; simpa [Side.ray, Side.sign] using hx
      have h2 := N14_1.pocket_atReal_mem_ray hp h1
      rw [hs] at h2
      rw [Pocket.pocketHeights, ite_eq_left h1, N9_5Fin.heights_left h2]
  | right =>
    refine N9_5Fin.two_mean (N4_5J.changes_finite hp _) hu (fun x hx => ?_) (fun x hx => ?_) hζ
    · have h1 : x ∈ p.side.ray := by rw [hs]; simpa [Side.ray, Side.sign] using hx
      have h2 := N14_1.pocket_atReal_mem_ray hp h1
      rw [hs] at h2
      rw [Pocket.pocketHeights, ite_eq_left h1, N9_5Fin.heights_right h2]
    · have h1 : x ∉ p.side.ray := by rw [hs]; simpa [Side.ray, Side.sign] using hx.le
      rw [Pocket.pocketHeights, ite_eq_right h1, hs]; simp [Side.sign]

end

omit hb in
theorem mean_one (k : ℝ) (ρL ρR vL vR : Fin 1 → ℝ) (w : ℂ) : InteractingSLE.Ito.meanHarmonic k ρL ρR vL vR w =
    1 / √k * (π * (1 + ρR 0) - 2 * w.arg - ρL 0 * (w - vL 0).arg - ρR 0 * (w - vR 0).arg) := by
  simp only [InteractingSLE.Ito.meanHarmonic, Fin.sum_univ_one]

/-- The means of the marked stage in terms of angles. -/
theorem mean_eq (k l r : ℝ) (s : ℝ≥0) {z : ℂ} (hz : z ∈ QuantumZipper.H \ fwdHull b.toDrive.realDriver s) :
    let W := b.toDrive.realDriver
    N4_5W.stageMean k (.adjacent l r) (marked b) s z =
      1 / √k * (π * (1 + r) - 2 * (fwdMap W s z).arg - l * (fwdMap W s z - lEnd W s).arg -
        r * (fwdMap W s z - rEnd W s).arg) - chi k * (logDerivFwd W s z).im := by
  intro W
  obtain ⟨h1, h2⟩ := N4_5MeanObserveCorrect.mark_order (marked_transports hb l r) (t := s)
    (by rw [show (marked b).life = ⊤ from hb.2.1]; exact ENNReal.coe_lt_top)
  have h := InteractingSLE.Ito.couplingMean_eq_meanHarmonic (fun i => sub_nonpos.2 (h1 i))
    (fun i => sub_nonneg.2 (h2 i)) (N2_2Integrand.uExt_spec k (.adjacent l r) (fun _ : Unit => marked b) () s)
    (w := W) (t := s) (z := z) (QuantumZipper.FwdHolo.mapsTo_fwdMap (continuous_realDriver hb) s.coe_nonneg hz)
  have e : InteractingSLE.Ito.meanHarmonic k (Word.adjacent l r).ρL (Word.adjacent l r).ρR
      (fun i => (marked b).toDrive.left (.adjacent l r) i s - (marked b).W s)
      (fun i => (marked b).toDrive.right (.adjacent l r) i s - (marked b).W s) (fwdMap W s z) =
      1 / √k * (π * (1 + r) - 2 * (fwdMap W s z).arg -
        l * (fwdMap W s z - ((b.W s + lEnd W s - b.W s : ℝ) : ℂ)).arg -
        r * (fwdMap W s z - ((b.W s + rEnd W s - b.W s : ℝ) : ℂ)).arg) := mean_one k _ _ _ _ _
  rw [add_sub_cancel_left, add_sub_cancel_left] at e
  exact h.trans (congrArg (· - chi k * (logDerivFwd W s z).im) e)

end IGBlueprint.Lib.N18_1Fin.Arc
