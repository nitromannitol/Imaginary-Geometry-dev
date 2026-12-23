import IGBlueprint.Lib.N48_2FinMen
import IGBlueprint.Lib.N11_1FinStpRun
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N29_4FinNext
import IGBlueprint.Lib.N4_6FieldCompose

/-!
# Node 50.2: a cut with the hull of a stage

`Fits A b T`: the hull of the cut `A` is the hull of the complete stage `b` at the time `T`; no simplicity is asked of `b`. Then the capacity of
`A` is `T`, the two edges are the images of the marks at `0`, the chart of `A` is the chart of the restart, and the field in the exterior of `A` is
the active field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_2Fin
open IGBlueprint.Lib.N29_4Fin (Kf Gf Lf)
open IGBlueprint.Lib.N29_8Fin (Fi)
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open IGBlueprint.Lib.N11_1FinStpHull (Rmax Lmin Blob hi lo)
open IGBlueprint.Lib.N4_1Chain (bv IsFree)
open InteractingSLE.MartChar.RealFlow (rightImg)
open QuantumZipper (fwdHull fwdMap)

/-- The cut `A` has the hull of the stage `b` at the time `T`. -/
structure Fits (A : Curve) (b : Stage) (T : ℝ≥0) : Prop where
  cut : Cut A
  good : b ∈ GoodSt
  pos : 0 < T
  hull : Kf (vp A) 1 = fwdHull b.toDrive.realDriver T

namespace Fits
variable {A : Curve} {b : Stage} {T : ℝ≥0} (F : Fits A b T)
include F

theorem dc : Continuous b.toDrive.realDriver := F.good.2.2.1.1.comp continuous_real_toNNReal
theorem dz : b.toDrive.realDriver 0 = 0 := by
  show b.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero]; exact F.good.2.2.2

theorem etaC : Continuous b.η := N2_5.continuous_eta_of_generated F.good.1

theorem hullT {t : ℝ≥0} (ht : 0 < t) : fwdHull b.toDrive.realDriver t = InteractingSLE.fillH (b.track t) :=
  N4_1Chain.trace_hull F.good.2.2.1.1 F.good.2.2.2 F.etaC F.good.1 (S := t) (by rw [F.good.2.1]; exact le_top) le_rfl (Or.inr ht)

/-- The extreme real points of the trace of the stage. -/
theorem exists_max : ∃ l r S, Rmax b.toDrive.realDriver (fun s => b.η s.toNNReal) S T r ∧
    Lmin b.toDrive.realDriver (fun s => b.η s.toNNReal) S T l := by
  have hg := F.good.1
  have h00 : b.η 0 = 0 := hg.1.1
  have h0 : (0 : ℂ) ∈ b.track T := ⟨0, ⟨le_rfl, zero_le⟩, h00⟩
  have hup : ∀ z ∈ b.track T, 0 ≤ z.im := by
    rintro _ ⟨t, -, rfl⟩
    exact hg.2.1 t (by rw [F.good.2.1]; exact le_top)
  obtain ⟨l, r, B⟩ := Blob.exist (isCompact_Icc.image F.etaC) (isPreconnected_Icc.image _ F.etaC.continuousOn) hup h0
  have hE := B.edge
  have hlt : T < T + 1 := lt_add_one T
  have hS' : (T : ℝ) < ((T + 1 : ℝ≥0) : ℝ) := by exact_mod_cast hlt
  have htr : InteractingSLE.IsLoewnerTraceLT b.toDrive.realDriver ((T + 1 : ℝ≥0) : ℝ) (fun s => b.η s.toNNReal) := by
    refine ⟨by simpa using h00, (F.etaC.comp continuous_real_toNNReal).continuousOn, fun t ht htS => ?_⟩
    lift t to ℝ≥0 using ht
    rw [N11_1FinStpHull.track_eq]
    exact N4_1Chain.trace_hull F.good.2.2.1.1 F.good.2.2.2 F.etaC hg (S := T + 1) (by rw [F.good.2.1]; exact le_top)
      (by exact_mod_cast htS.le) (Or.inl (by exact_mod_cast htS))
  have hT : (0 : ℝ) < T := NNReal.coe_pos.2 F.pos
  have vis : ∀ q : ℝ, (q : ℂ) ∈ b.track T → q ≠ 0 → ∃ u : ℝ, 0 < u ∧ u ≤ T ∧ b.η u.toNNReal = q ∧ ∀ v ∈ Ico 0 u, b.η v.toNNReal ≠ q := by
    intro q hq hq0
    have hc : IsCompact (Icc 0 T ∩ b.η ⁻¹' {(q : ℂ)}) := isCompact_Icc.inter_right (isClosed_singleton.preimage F.etaC)
    obtain ⟨u, hu, hmin⟩ := hc.exists_isLeast (by obtain ⟨u, hu, e⟩ := hq; exact ⟨u, hu, e⟩)
    have hu0 : u ≠ 0 := by
      rintro rfl
      have : b.η 0 = q := hu.2
      rw [h00] at this
      exact hq0 (by exact_mod_cast this.symm)
    refine ⟨u, NNReal.coe_pos.2 (pos_iff_ne_zero.2 hu0), by exact_mod_cast hu.1.2, by simpa using hu.2, fun v hv e => ?_⟩
    have hvu : v.toNNReal < u := (Real.toNNReal_lt_iff_lt_coe hv.1).2 hv.2
    exact absurd (hmin ⟨⟨zero_le, hvu.le.trans hu.1.2⟩, e⟩) (not_le.2 hvu)
  have hfr : ∀ q, q < l ∨ r < q → IsFree (fwdHull b.toDrive.realDriver T) q := fun q hq => by rw [F.hullT F.pos]; exact hE.free q hq
  have hl := B.bd 0 (by rw [Complex.ofReal_zero]; exact h0)
  exact ⟨l, r, _, ⟨F.dc, F.dz, htr, hT, hS', hl.2, fun h => vis r B.memR h.ne', fun q hq => hfr q (Or.inr hq)⟩,
    ⟨F.dc, F.dz, htr, hT, hS', hl.1, fun h => vis l B.memL h.ne, fun q hq => hfr q (Or.inl hq)⟩⟩

/-- An extreme point of the cut is not free. -/
theorem ext_not_free (s : Side) (h : (vp A).extent s 1 ≠ 0) : ¬ IsFree (Kf (vp A) 1) (s.sign * (vp A).extent s 1) := by
  rintro ⟨ρ, hρ, hd⟩
  obtain ⟨t, ht, e⟩ := F.cut.ext_mem s
  have hv := F.cut.valid
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun h0 => h ?_
    have h1 : (vp A).η t = 0 := by rw [h0]; exact hv.2.1
    rw [h1] at e
    have h2 : s.sign * (vp A).extent s 1 = 0 := by exact_mod_cast e.symm
    exact (mul_eq_zero.1 h2).resolve_left (by cases s <;> simp [Side.sign])
  have hn : (vp A).η ⁻¹' ball ((s.sign * (vp A).extent s 1 : ℝ) : ℂ) ρ ∈ 𝓝 t :=
    hv.1.continuousAt.preimage_mem_nhds (by rw [e]; exact ball_mem_nhds _ hρ)
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hn ⟨0, ht0⟩
  obtain ⟨v, hv1, hv2⟩ := hv.2.2.2.2.exists_between hl
  have h3 : (vp A).η v ∈ Kf (vp A) 1 := ⟨hv1, Or.inl (subset_closure ⟨v, ⟨zero_le, hv2.2.le.trans ht.2⟩, rfl⟩)⟩
  exact disjoint_left.1 hd (hsub ⟨hv2.1, hv2.2.le⟩) h3

theorem bv_eq {s : Side} {y : ℝ} (hy : (vp A).extent s 1 < s.sign * y) : (N29_3R.bv (Gf (vp A) 1) y).re = bv (Kf (vp A) 1) y := by
  have hv := F.cut.valid
  obtain ⟨ρ, hρ, hd⟩ := N29_4Fin.free hv hy
  have h1 := N29_3R.tendsto_bv (N29_4Fin.hull hv 1) (N29_4Fin.mapOut hv 1) hρ hd
  have h2 := N4_1Chain.tendsto_bv (N29_4Fin.hull hv 1) (x := y) ⟨ρ, hρ, hd⟩
  have := N29_3R.neBot y
  rw [tendsto_nhds_unique h1 h2]; exact Complex.ofReal_re _

/-- **The right edge.** -/
theorem right : A.endImage .right = rightImg b.toDrive.realDriver 0 T := by
  have hv := F.cut.valid
  obtain ⟨l, r, S, R, -⟩ := F.exists_max
  have hs : Side.right.sign = 1 := rfl
  have h0 := N29_4Fin.extent_nonneg hv .right 1
  have e : (vp A).extent .right 1 = r := by
    refine le_antisymm ?_ ?_
    · by_contra hn
      refine F.ext_not_free .right (fun h => ?_) ?_
      · rw [h] at hn; exact hn R.nn
      · rw [hs, one_mul, F.hull]; exact R.free _ (not_le.1 hn)
    · by_contra hn
      have h2 := N29_4Fin.free hv (s := .right) (t := 1) (y := r) (by rw [hs, one_mul]; exact not_le.1 hn)
      rw [F.hull] at h2
      exact R.not_free (h0.trans_lt (not_le.1 hn)) le_rfl h2
  rw [R.low R.nn, ← vp_edge]
  have h1 := (N29_4Fin.edge_sInf (s := .right) (t := 1) hv).2
  rw [hs, one_mul, e] at h1
  rw [h1, hi, ← F.hull]
  congr 1
  refine image_congr fun y hy => ?_
  show 1 * (N29_3R.bv (Gf (vp A) 1) (1 * y)).re = _
  rw [one_mul]
  have : (((1 * y : ℝ)) : ℝ) = y := one_mul y
  rw [show ((1:ℝ) * y) = y from one_mul y]
  exact F.bv_eq (s := .right) (by rw [hs, one_mul, e]; exact hy)

/-- **The left edge.** -/
theorem left : A.endImage .left = -rightImg (-b.toDrive.realDriver) (-0) T := by
  have hv := F.cut.valid
  obtain ⟨l, r, S, -, R⟩ := F.exists_max
  have hs : Side.left.sign = -1 := rfl
  have h0 := N29_4Fin.extent_nonneg hv .left 1
  have e : (vp A).extent .left 1 = -l := by
    refine le_antisymm ?_ ?_
    · by_contra hn
      refine F.ext_not_free .left (fun h => ?_) ?_
      · rw [h] at hn; exact hn (neg_nonneg.2 R.nn)
      · rw [hs, F.hull]; exact R.free _ (by linarith [not_le.1 hn])
    · by_contra hn
      have h2 := N29_4Fin.free hv (s := .left) (t := 1) (y := l) (by rw [hs]; linarith [not_le.1 hn])
      rw [F.hull] at h2
      exact R.not_free (by linarith [not_le.1 hn]) le_rfl h2
  rw [R.low R.nn, ← vp_edge]
  have h1 := (N29_4Fin.edge_sInf (s := .left) (t := 1) hv).2
  rw [hs, e] at h1
  have h2 : (vp A).edge .left 1 = -sInf (N29_3M.F (Gf (vp A) 1) (-1) '' Ioi (-l)) := by rw [← h1]; ring
  rw [h2, lo, ← F.hull, ← Real.sSup_neg]
  congr 1
  ext g
  have key : ∀ y : ℝ, y < l → N29_3M.F (Gf (vp A) 1) (-1) (-y) = -bv (Kf (vp A) 1) y := fun y hy => by
    show -1 * (N29_3R.bv (Gf (vp A) 1) ((-1 * -y : ℝ) : ℝ)).re = _
    rw [show (-1 * -y : ℝ) = y by ring, F.bv_eq (s := .left) (by rw [hs, e]; linarith)]; ring
  constructor
  · rintro ⟨y, hy, e1⟩
    have hy' : -y < l := by have : -l < y := hy; linarith
    refine ⟨-y, hy', ?_⟩
    have := key _ hy'
    rw [neg_neg] at this
    linarith
  · rintro ⟨y, hy, rfl⟩
    exact ⟨-y, neg_lt_neg (show y < l from hy), key y hy⟩

end Fits

end IGBlueprint.Lib.N50_2Fin
