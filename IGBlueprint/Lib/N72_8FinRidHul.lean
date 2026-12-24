import IGBlueprint.Lib.N43_1FinFut
import IGBlueprint.Lib.N42_1FinState
import InteractingSLE.Spec.ZhanGT4.A2ImgEndTrace
import InteractingSLE.Spec.Sec4.SpecialSimple
import InteractingSLE.Foundations.Loewner.YuanCorollary13Slit

/-!
# Node 72.8, `Goi.TwinStep`: the hulls of a strand over the half-plane

After a restart at the time `r`, while the strand stays in the open half-plane, the hulls grow only by the strand itself (`hull_back`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst)
open QuantumZipper (fwdHull fwdMapInv)
open QuantumZipper.RS (shiftDrive)

variable {v : Word} {X Z : Stage} {r s u : ℝ≥0}

/-- The hull of a strand. -/
abbrev hul (X : Stage) (s : ℝ≥0) : Set ℂ := fwdHull X.toDrive.realDriver s

theorem hul_H : hul X s ⊆ H := (QuantumZipper.fwdHull_mono (W := X.toDrive.realDriver)).2 s

theorem hul_mono (h : r ≤ s) : hul X r ⊆ hul X s := (QuantumZipper.fwdHull_mono (W := X.toDrive.realDriver)).1 (NNReal.coe_le_coe.2 h)

/-- The hull of the rest. -/
theorem hul_rest (R : Rst X Z r) (hu : ((r + u : ℝ≥0) : ℝ≥0∞) < X.life) {z : ℂ} (hz : z ∈ H) : X.unzip r z ∈ hul X (r + u) ↔ z ∈ hul Z u := by
  obtain ⟨hW, hW0⟩ := R.drv
  have hZ : Continuous Z.toDrive.realDriver := R.Wb.comp continuous_real_toNNReal
  have h1 : fwdHull (shiftDrive X.toDrive.realDriver r) u = hul Z u := by
    refine InteractingSLE.YuanCorollary13.fwdHull_eq_of_eqOn_Icc (QuantumZipper.RS.continuous_shiftDrive hW _) hZ u.coe_nonneg fun q hq => ?_
    have h2 : ((q.toNNReal : ℝ≥0) : ℝ≥0∞) < Z.life := by
      rw [R.life]
      refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hq.2)) ?_
      rw [ENNReal.coe_add, add_comm] at hu; exact lt_tsub_iff_right.2 hu
    show X.W ((r : ℝ) + q).toNNReal - X.W (r : ℝ).toNNReal = Z.W q.toNNReal
    rw [R.shift _ h2, Real.toNNReal_add r.coe_nonneg hq.1, Real.toNNReal_coe]
  rw [← h1]
  have h3 := InteractingSLE.ZhanGT4.A2ImgEnd.mem_fwdHull_add_iff hW hW0 r.coe_nonneg u.coe_nonneg hz
  rwa [← NNReal.coe_add] at h3

/-- The hull of the rest is the rest itself. -/
theorem hul_slit (R : Rst X Z r) (hi : InjOn Z.η {t : ℝ≥0 | (t : ℝ≥0∞) < Z.life}) (hu : ((r + u : ℝ≥0) : ℝ≥0∞) < X.life) (hH : ∀ q ∈ Ioc 0 u, X.η (r + q) ∈ H) :
    ∀ z, z ∈ hul Z u ↔ ∃ q ∈ Ioc 0 u, z = Z.η q := by
  have hul : (u : ℝ≥0∞) < Z.life := by rw [R.life]; rw [ENNReal.coe_add, add_comm] at hu; exact lt_tsub_iff_right.2 hu
  have h1 : ∀ q ∈ Ioc 0 u, Z.η q ∈ H := fun q hq => (R.future hq.1 ((ENNReal.coe_le_coe.2 (add_le_add_right hq.2 r)).trans_lt hu) (hH q hq)).1
  have h2 := InteractingSLE.Sec4.fwdHull_inter_H_eq_image_inter_H R.gb.1 hul (hi.mono fun q hq => (ENNReal.coe_le_coe.2 hq.2).trans_lt hul) h1
  intro z
  constructor
  · intro hz
    have h3 : z ∈ Z.η '' Icc 0 u ∩ H := h2 ▸ ⟨hz, hul_H hz⟩
    obtain ⟨⟨q, hq, rfl⟩, h4⟩ := h3
    refine ⟨q, ⟨lt_of_le_of_ne hq.1 fun h5 => ?_, hq.2⟩, rfl⟩
    rw [← h5, R.gb.1.1] at h4
    exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < (0 : ℂ).im from h4))
  · rintro ⟨q, hq, rfl⟩
    have h3 : Z.η q ∈ fwdHull (fun s : ℝ => Z.W s.toNNReal) u ∩ H := h2.symm ▸ ⟨⟨q, ⟨hq.1.le, hq.2⟩, rfl⟩, h1 q hq⟩
    exact h3.1

/-- **The hull grows only by the strand.** -/
theorem hull_back (R : Rst X Z r) (hi : InjOn Z.η {t : ℝ≥0 | (t : ℝ≥0∞) < Z.life}) (hrs : r ≤ s) (hs : (s : ℝ≥0∞) < X.life) (hH : ∀ q ∈ Ioc r s, X.η q ∈ H) {w : ℂ}
    (hw : w ∈ hul X s) (hn : w ∉ hul X r) : ∃ q ∈ Ioc r s, w = X.η q := by
  obtain ⟨u, rfl⟩ := exists_add_of_le hrs
  have h1 : w ∈ X.unzip r '' H := by rw [R.unzip_image]; exact ⟨hul_H hw, hn⟩
  obtain ⟨z, hz, rfl⟩ := h1
  have hH' : ∀ q ∈ Ioc 0 u, X.η (r + q) ∈ H := fun q hq => hH _ ⟨lt_add_of_pos_right r hq.1, add_le_add_right hq.2 r⟩
  obtain ⟨q, hq, rfl⟩ := (hul_slit R hi hs hH' z).1 ((hul_rest R hs hz).1 hw)
  exact ⟨r + q, ⟨lt_add_of_pos_right r hq.1, add_le_add_right hq.2 r⟩, (R.future hq.1 ((ENNReal.coe_le_coe.2 (add_le_add_right hq.2 r)).trans_lt hs) (hH' q hq)).2⟩

/-- The strand is in its hulls. -/
theorem trace_hul (hg : X.generated) (hs : (s : ℝ≥0∞) < X.life) (hrs : r ≤ s) (hH : X.η r ∈ H) : X.η r ∈ hul X s := by
  have hA : IsCompact (X.η '' Icc 0 s) := isCompact_Icc.image_of_continuousOn (hg.1.2.1.mono fun q hq => (ENNReal.coe_le_coe.2 hq.2).trans hs.le)
  have h1 := (InteractingSLE.isFilling_iff_inter_H_eq_fillH hA.isBounded hA.isClosed).1 (hg.1.2.2 s hs)
  have h2 : X.η r ∈ fwdHull (fun s : ℝ => X.W s.toNNReal) s ∩ H := h1 ▸ InteractingSLE.mem_fillH_of_mem_closure hH (subset_closure ⟨r, ⟨bot_le, hrs⟩, rfl⟩)
  exact h2.1

/-- The strand is off its earlier hulls. -/
theorem later_off (R : Rst X Z r) (hrs : r < s) (hs : (s : ℝ≥0∞) < X.life) (hH : X.η s ∈ H) : X.η s ∉ hul X r := by
  obtain ⟨u, rfl⟩ := exists_add_of_le hrs.le
  have hu : 0 < u := by simpa using hrs
  obtain ⟨h1, h2⟩ := R.future hu hs hH
  have h3 : X.η (r + u) ∈ X.unzip r '' H := ⟨_, h1, h2⟩
  rw [R.unzip_image] at h3; exact h3.2

/-- **The hulls near a point of the strand** over the half-plane, after a restart at the time `r`. -/
theorem exists_disc (R : Rst X Z r) (hrs : r < s) (hs : (s : ℝ≥0∞) < X.life) (hH : X.η s ∈ H) : ∃ δ > 0, ball (X.η s) δ ⊆ H ∧ Disjoint (ball (X.η s) δ) (hul X r) := by
  have h1 : IsOpen (H \ hul X r) := QuantumZipper.FwdHolo.isOpen_compl_fwdHull R.drv.1 r.coe_nonneg
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 h1 _ ⟨hH, later_off R hrs hs hH⟩
  exact ⟨δ, hδ, fun z hz => (h2 hz).1, disjoint_left.2 fun z hz => (h2 hz).2⟩

end IGBlueprint.Lib.N72_8Fin.Rid
