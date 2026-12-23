import IGBlueprint.Lib.N40_4FinGen
import IGBlueprint.Lib.N8_2FinRst

/-!
# Node 40.4: a half path up to a finite time as a stage

`Rdr X W T c`: the stage `c` of infinite lifetime has the values and the driver of the half path `X` up to the time `T`, in the
clock of the capacity. `exists_rdr`: such a stage exists for each valid injective half path, also if its capacity is bounded.
`Rdr.fi`, `Rdr.al`: the hydrodynamic chart and the argument of its derivative are those of the stage.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open InteractingSLE (IsGeneratingTrace fillH)
open InteractingSLE InteractingSLE.ConformalImage
open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd)

local notation "QH" => QuantumZipper.H

variable {X : HalfPath} {W : ℝ≥0 → ℝ} {T t : ℝ≥0} {c : Stage}

structure Rdr (X : HalfPath) (W : ℝ≥0 → ℝ) (T : ℝ≥0) (c : Stage) : Prop where
  good : c ∈ GoodSt
  η : ∀ t ≤ T, c.η (X.cap t) = X.η t
  W : ∀ t ≤ T, c.W (X.cap t) = W t

theorem Wc_real (u : ℝ) : Wc X W T ((u.toNNReal : ℝ≥0) : ℝ) = Wc X W T u := by
  unfold Wc
  congr 2
  rcases le_total 0 u with h | h
  · rw [Real.coe_toNNReal _ h]
  · rw [Real.toNNReal_of_nonpos h, NNReal.coe_zero, max_eq_left (min_le_left _ _), max_eq_left ((min_le_left _ _).trans h)]

theorem exists_rdr (ha : X.valid) (hi : Function.Injective X.η) (hW : X.driven W) (T : ℝ≥0) : ∃ c, Rdr X W T c := by
  have hcs := cap_strict ha hi
  have hinv : ∀ r, inv X (X.cap r) = r := fun r => hcs.injective (cap_inv (t := r) ha le_rfl)
  have hc := driven_cont ha hW
  have hf := driven_flat hW
  set L := X.cap T with hL
  let S : Stage := ⟨⟨fun r => Wc X W T r, fun _ _ _ => 0, L⟩, fun r => X.η (inv X (min r L))⟩
  have hSW : (fun s : ℝ => S.W s.toNNReal) = Wc X W T := funext fun s => Wc_real s
  have hSη : ∀ t ≤ T, S.η (X.cap t) = X.η t := fun t ht => by
    show X.η (inv X (min (X.cap t) L)) = _
    rw [min_eq_left (cap_mono ha ht), hinv]
  have ex : ∀ r : ℝ≥0, r ≤ L → ∃ s ≤ T, r = X.cap s := fun r hr => by
    obtain ⟨s, h1, h2⟩ := exists_time ha (T := T) (u := r) ⟨r.2, by exact_mod_cast hr⟩
    exact ⟨s, h1, by exact_mod_cast h2⟩
  have hηc : Continuous S.η := by
    have h1 := hat_cont (T := T) ha (fun s t h => congrArg X.η (hcs.injective h)) ha.1.continuousOn
    have h2 := h1.comp_continuous (f := fun r : ℝ≥0 => ((min r L : ℝ≥0) : ℝ)) (by fun_prop) fun r =>
      ⟨NNReal.coe_nonneg _, by exact_mod_cast min_le_right _ _⟩
    refine h2.congr fun r => ?_
    show X.η (inv X (Real.toNNReal ((min r L : ℝ≥0) : ℝ))) = _
    rw [Real.toNNReal_coe]
  have hpre : N8_2Fin.Pre S := by
    refine ⟨⟨⟨?_, hηc.continuousOn, fun r hr => ?_⟩, fun r _ => ha.2.2.1 _, fun r hr => ?_, fun h => absurd h ENNReal.coe_ne_top⟩, ?_, ?_, ?_, ?_⟩
    · have := hSη 0 zero_le
      rwa [cap_zero ha, ha.2.1] at this
    · have hr' : r < L := ENNReal.coe_lt_coe.1 hr
      obtain ⟨s, hs, rfl⟩ := ex r hr'.le
      have hsT : s < T := hcs.lt_iff_lt.1 hr'
      rw [hSW, ← driven_hull ha hi hW hsT]
      have e : S.η '' Icc 0 (X.cap s) = X.η '' Icc 0 s := by
        ext z
        constructor
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨q', hq', rfl⟩ := ex q (hq.2.trans hr'.le)
          exact ⟨q', ⟨zero_le, hcs.le_iff_le.1 hq.2⟩, (hSη q' hq').symm⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨X.cap q, ⟨zero_le, cap_mono ha hq.2⟩, hSη q (hq.2.trans hs)⟩
      rw [e]
      exact InteractingSLE.isFilling_fillH (N29_3.isCompact_image ha.1 s)
    · have hr' : L ≤ r := ENNReal.coe_le_coe.1 hr
      show X.η (inv X (min r L)) = X.η (inv X (min ((L : ℝ≥0∞).toNNReal) L))
      rw [min_eq_right hr', ENNReal.toNNReal_coe, min_self]
    · intro r hr r' hr' h
      obtain ⟨s, hs, rfl⟩ := ex r (ENNReal.coe_lt_coe.1 hr).le
      obtain ⟨s', hs', rfl⟩ := ex r' (ENNReal.coe_lt_coe.1 hr').le
      rw [hSη s hs, hSη s' hs'] at h
      rw [hi h]
    · exact (Wc_cont ha hc hf).comp NNReal.continuous_coe
    · exact Wc_zero ha hf hW.1
    · intro r hr
      have hr' : (L : ℝ) ≤ r := by exact_mod_cast ENNReal.coe_le_coe.1 hr
      show Wc X W T r = Wc X W T ((L : ℝ≥0∞).toNNReal)
      unfold Wc
      rw [ENNReal.toNNReal_coe, min_eq_right hr', min_self]
  obtain ⟨c, h1, h2, h3⟩ := hpre.exists_full
  refine ⟨c, h1, fun t ht => ?_, fun t ht => ?_⟩
  · rw [h3 _ (ENNReal.coe_le_coe.2 (cap_mono ha ht)), hSη t ht]
  · rw [h2]; exact Wc_cap ha hf ht

section
variable (h : Rdr X W T c) (ha : X.valid) (hi : Function.Injective X.η) (ht : t ≤ T)
include h ha hi ht

/-- The track in the clock of the capacity. -/
theorem Rdr.track : c.η '' Icc 0 (X.cap t) = X.η '' Icc 0 t := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨q', hq', he⟩ := exists_time ha (T := t) (u := q) ⟨q.2, by exact_mod_cast hq.2⟩
    obtain rfl : q = X.cap q' := by exact_mod_cast he
    exact ⟨q', ⟨zero_le, hq'⟩, (h.η q' (hq'.trans ht)).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨X.cap q, ⟨zero_le, cap_mono ha hq.2⟩, h.η q (hq.2.trans ht)⟩

theorem Rdr.hull : fwdHull c.toDrive.realDriver (X.cap t) = Kf X t := by
  rw [StrongMarkov.hull_eq_fillH h.good, h.track ha hi ht]; rfl

omit ha hi in
theorem Rdr.drv : c.toDrive.realDriver (X.cap t) = W t := by
  show c.W (((X.cap t : ℝ≥0) : ℝ).toNNReal) = _
  rw [Real.toNNReal_coe, h.W t ht]

theorem Rdr.mapE : EqOn (Gf X t) (fun z => fwdMap c.toDrive.realDriver (X.cap t) z + W t) (QH \ Kf X t) := by
  have hc := StrongMarkov.continuous_realDriver h.good
  have h0 := StrongMarkov.realDriver_zero h.good
  have h1 := isMapOut_fwdMap hc h0 (NNReal.coe_nonneg (X.cap t))
  rw [h.hull ha hi ht, h.drv ht] at h1
  exact IsMapOut.eqOn (N29_4Fin.hull ha t) (mapOut ha t) h1

omit h ha hi ht in
theorem mem_shift {y : ℂ} (hy : y ∈ H) (r : ℝ) : y + r ∈ H := by
  show 0 < (y + (r : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hy

/-- **The hydrodynamic chart**, moved by the driver, is the chart of the stage. -/
theorem Rdr.fi {y : ℂ} (hy : y ∈ H) : Fi X t (y + W t) = c.unzip (X.cap t) y := by
  have hc := StrongMarkov.continuous_realDriver h.good
  have h0 := StrongMarkov.realDriver_zero h.good
  have hy' := mem_shift hy (W t)
  have h3 := (Fi_conf ha t).2.mapsTo hy'
  have h4 := h.mapE ha hi ht h3
  rw [Gf_Fi ha hy'] at h4
  have h6 : fwdMap c.toDrive.realDriver (X.cap t) (Fi X t (y + W t)) = y := (add_right_cancel h4).symm
  unfold Stage.unzip
  rw [← h.hull ha hi ht] at h3
  rw [← QuantumZipper.RS.fwdMapInv_fwdMap hc h0 (NNReal.coe_nonneg _) h3, h6]

/-- **The argument of the derivative.** -/
theorem Rdr.al {y : ℂ} (hy : y ∈ H) :
    al X t (y + W t) = (logDerivFwd c.toDrive.realDriver (X.cap t) (c.unzip (X.cap t) y)).im := by
  have hc := StrongMarkov.continuous_realDriver h.good
  have h0 := StrongMarkov.realDriver_zero h.good
  have h3 := (Fi_conf ha t).2.mapsTo (mem_shift hy (W t))
  unfold N29_8Fin.al alc
  rw [← h.fi ha hi ht hy]
  congr 1
  have h1 := InteractingSLE.Sec7.ReverseArc.isCanonicalDerivLog_logDerivFwd hc h0 (NNReal.coe_nonneg (X.cap t))
  rw [h.hull ha hi ht] at h1
  have h2 := h.mapE ha hi ht
  rw [← h.drv ht] at h2
  exact (canon ha t).eqOn (h1.congr (N29_4Fin.hull ha t) h2.symm) (N29_4Fin.hull ha t) (mapOut ha t) h3

end

end IGBlueprint.Lib.N40_4Fin
