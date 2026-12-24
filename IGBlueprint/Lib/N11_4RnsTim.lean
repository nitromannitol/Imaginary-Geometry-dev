import IGBlueprint.Lib.N11_4RnsFlw
import QuantumZipper.Proofs.Complex.BasicsReflection

/-! # Node 11.4, `StandStep`: the times of the points on the two sides of the path

`times`: for an injective trace the points of `[bm, bp]` have times, continuous in the point, strictly increasing to the left of the tip and strictly decreasing to the
right. `dense_H`: on each side the points in the open half-plane are dense. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N11_1Rep

namespace IGBlueprint.Lib.N11_4Rns

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {q r u s : ℝ}

/-- **The boundary value is constant on no interval.** -/
theorem not_const (hη : IsLoewnerTrace W η) (hW : Continuous W) (h0 : W 0 = 0) (hr : 0 ≤ r) {x y : ℝ} (hxy : x < y) (c : ℂ) :
    ¬ ∀ u ∈ Ioo x y, Tendsto (fwdMapInv W r) (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 c) := fun h => by
  have hb := hη.hasBdryLimits hW h0 hr
  set g : ℂ → ℂ := fun z => extendFrom QuantumZipper.H (fwdMapInv W r) z - c with hg
  set m : ℝ := (x + y) / 2 with hm
  set ρ : ℝ := (y - x) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hin : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (m : ℂ) ρ ↔ t ∈ Ioo x y := fun t => by
    rw [Metric.mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq, abs_lt, mem_Ioo, Complex.ofReal_re, Complex.ofReal_re]
    constructor <;> rintro ⟨a1, a2⟩ <;> constructor <;> linarith
  have hgH : EqOn g (fun z => fwdMapInv W r z - c) QuantumZipper.H := fun z hz => by
    have h1 : ContinuousAt (fwdMapInv W r) z := ((isConformalBijection_fwdMapInv hW h0 hr).1.differentiableAt
      (QuantumZipper.isOpen_H.mem_nhds hz)).continuousAt
    simp only [hg]
    rw [extendFrom_eq (subset_closure hz) (h1.tendsto.mono_left nhdsWithin_le_nhds)]
  have hg0 : ∀ t ∈ Ioo x y, g t = 0 := fun t ht => by
    have : (𝓝[QuantumZipper.H] (t : ℂ)).NeBot := ne_bot t
    have := tendsto_nhds_unique (hb.tendsto (ofReal_mem_Hbar t)) (h t ht)
    simp only [hg, this, sub_self]
  have key := QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo (g := g) (x := m) (r := ρ)
    (((isConformalBijection_fwdMapInv hW h0 hr).1.sub_const c |>.congr hgH).mono inter_subset_left)
    ((hb.continuousOn.sub continuousOn_const).mono inter_subset_left)
    (fun z hz hz0 => by
      have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hz0)
      rw [e] at hz ⊢
      rw [hg0 _ ((hin _).1 hz)]; simp) hxy (c := 0) fun t ht => ⟨(hin t).2 ht, hg0 t ht⟩
  have hv : ∀ a ∈ Ioo 0 ρ, fwdMapInv W r ((m : ℂ) + a * Complex.I) = c := fun a ha => by
    have hH : (m : ℂ) + a * Complex.I ∈ QuantumZipper.H := by
      show 0 < ((m : ℂ) + a * Complex.I).im
      simpa using ha.1
    have h1 := key _ ⟨QuantumZipper.H_subset_Hbar hH, by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa [abs_of_pos ha.1] using ha.2⟩
    rw [hgH hH] at h1
    exact sub_eq_zero.1 h1
  have hH : ∀ a : ℝ, 0 < a → (m : ℂ) + a * Complex.I ∈ QuantumZipper.H := fun a ha => by
    show 0 < ((m : ℂ) + a * Complex.I).im
    simpa using ha
  have e1 := hv (ρ / 2) ⟨by linarith, by linarith⟩
  have e2 := hv (ρ / 3) ⟨by linarith, by linarith⟩
  have e3 := congrArg (fwdMap W r) (e1.trans e2.symm)
  rw [QuantumZipper.RS.fwdMap_fwdMapInv hW h0 hr (hH _ (by linarith)), QuantumZipper.RS.fwdMap_fwdMapInv hW h0 hr (hH _ (by linarith))] at e3
  have e4 := congrArg Complex.im e3
  simp at e4
  linarith

/-- **The times of the points on the path.** -/
theorem times (hη : IsLoewnerTrace W η) (hW : Continuous W) (h0 : W 0 = 0) (hs : 0 < s) (hi : InjOn η (Icc 0 s)) :
    ∃ t : ℝ → ℝ, (∀ q ∈ Icc (bm W s) (bp W s), t q ∈ Icc 0 s ∧ Tendsto (fwdMapInv W s) (𝓝[QuantumZipper.H] (q : ℂ)) (𝓝 (η (t q)))) ∧
      StrictMonoOn t (Ioo (bm W s) 0) ∧ StrictAntiOn t (Ioo 0 (bp W s)) ∧ ContinuousOn t (Icc (bm W s) (bp W s)) := by
  have hlo := bm_nonpos hW hs.le
  have hhi := bp_nonneg hW hs.le
  have h1 : ∀ q : ℝ, ∃ t : ℝ, q ∈ Icc (bm W s) (bp W s) → t ∈ Icc 0 s ∧ Tendsto (fwdMapInv W s) (𝓝[QuantumZipper.H] (q : ℂ)) (𝓝 (η t)) := fun q => by
    by_cases hq : q ∈ Icc (bm W s) (bp W s)
    · obtain ⟨t, ht, hl⟩ := land_cl hη hW h0 hs hq
      exact ⟨t, fun _ => ⟨ht, hl⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose t ht using h1
  have uniq : ∀ q ∈ Icc (bm W s) (bp W s), ∀ t' ∈ Icc 0 s, Tendsto (fwdMapInv W s) (𝓝[QuantumZipper.H] (q : ℂ)) (𝓝 (η t')) → t q = t' :=
    fun q hq t' ht' hl => by
      have : (𝓝[QuantumZipper.H] (q : ℂ)).NeBot := ne_bot q
      exact hi (ht q hq).1 ht' (tendsto_nhds_unique (ht q hq).2 hl)
  have sL : Ioo (bm W s) 0 ⊆ Icc (bm W s) (bp W s) := fun q hq => ⟨hq.1.le, hq.2.le.trans hhi⟩
  have sR : Ioo 0 (bp W s) ⊆ Icc (bm W s) (bp W s) := fun q hq => ⟨hlo.trans hq.1.le, hq.2.le⟩
  -- a point hidden after `u` has a time after `u`
  have late : ∀ u ∈ Icc 0 s, ∀ q ∈ Icc (bm W s) (bp W s), q ∈ Ioo (bm (shiftDrive W u) (s - u)) (bp (shiftDrive W u) (s - u)) → u ≤ t q :=
    fun u hu q hq h => by
      obtain ⟨t', h2, h3⟩ := land_shift hη hW h0 hu.1 hu.2 h
      rw [uniq q hq t' ⟨hu.1.trans h2.1, h2.2⟩ h3]
      exact h2.1
  have earlyR : ∀ u ∈ Icc 0 s, ∀ q ∈ Ioo 0 (bp W s), bp (shiftDrive W u) (s - u) < q → t q ≤ u := fun u hu q hq h => by
    obtain ⟨y, a1, a2, v, a3, a4⟩ := back_R hW hu.1 hu.2 h hq.2
    obtain ⟨t', h2, h3⟩ := comb hη hW h0 hu.1 hu.2 ⟨(bm_nonpos hW hu.1).trans a1.le, a2⟩ a3 a4 a1.ne'
    rw [uniq q (sR hq) t' ⟨h2.1, h2.2.trans hu.2⟩ h3]
    exact h2.2
  have earlyL : ∀ u ∈ Icc 0 s, ∀ q ∈ Ioo (bm W s) 0, q < bm (shiftDrive W u) (s - u) → t q ≤ u := fun u hu q hq h => by
    obtain ⟨y, a1, a2, v, a3, a4⟩ := back_L hW hu.1 hu.2 h hq.1
    obtain ⟨t', h2, h3⟩ := comb hη hW h0 hu.1 hu.2 ⟨a2, a1.le.trans (bp_nonneg hW hu.1)⟩ a3 a4 a1.ne
    rw [uniq q (sL hq) t' ⟨h2.1, h2.2.trans hu.2⟩ h3]
    exact h2.2
  have hV := fun u => QuantumZipper.RS.continuous_shiftDrive hW u
  have mL : MonotoneOn t (Ioo (bm W s) 0) := fun q hq q' hq' hqq => by
    rcases hqq.eq_or_lt with rfl | hqq
    · exact le_rfl
    by_contra hlt
    obtain ⟨u, hu1, hu2⟩ := exists_between (not_le.1 hlt)
    have hu : u ∈ Icc 0 s := ⟨(ht q' (sL hq')).1.1.trans hu1.le, hu2.le.trans (ht q (sL hq)).1.2⟩
    rcases lt_or_ge (bm (shiftDrive W u) (s - u)) q' with h | h
    · exact absurd (late u hu q' (sL hq') ⟨h, hq'.2.trans_le (bp_nonneg (hV u) (sub_nonneg.2 hu.2))⟩) (not_le.2 hu1)
    · exact absurd (earlyL u hu q hq (hqq.trans_le h)) (not_le.2 hu2)
  have mR : AntitoneOn t (Ioo 0 (bp W s)) := fun q hq q' hq' hqq => by
    rcases hqq.eq_or_lt with rfl | hqq
    · exact le_rfl
    by_contra hlt
    obtain ⟨u, hu1, hu2⟩ := exists_between (not_le.1 hlt)
    have hu : u ∈ Icc 0 s := ⟨(ht q (sR hq)).1.1.trans hu1.le, hu2.le.trans (ht q' (sR hq')).1.2⟩
    rcases lt_or_ge q (bp (shiftDrive W u) (s - u)) with h | h
    · exact absurd (late u hu q (sR hq) ⟨(bm_nonpos (hV u) (sub_nonneg.2 hu.2)).trans_lt hq.1, h⟩) (not_le.2 hu1)
    · exact absurd (earlyR u hu q' hq' (h.trans_lt hqq)) (not_le.2 hu2)
  refine ⟨t, ht, fun q hq q' hq' hqq => (mL hq hq' hqq.le).lt_of_ne fun he => ?_, fun q hq q' hq' hqq => (mR hq hq' hqq.le).lt_of_ne fun he => ?_, ?_⟩
  · refine not_const hη hW h0 hs.le hqq (η (t q)) fun x hx => ?_
    have hx' : x ∈ Ioo (bm W s) 0 := ⟨hq.1.trans hx.1, hx.2.trans hq'.2⟩
    rw [le_antisymm (mL hq hx' hx.1.le) ((mL hx' hq' hx.2.le).trans he.ge)]
    exact (ht x (sL hx')).2
  · refine not_const hη hW h0 hs.le hqq (η (t q)) fun x hx => ?_
    have hx' : x ∈ Ioo 0 (bp W s) := ⟨hq.1.trans hx.1, hx.2.trans hq'.2⟩
    rw [← le_antisymm (mR hq hx' hx.1.le) (he.ge.trans (mR hx' hq' hx.2.le))]
    exact (ht x (sR hx')).2
  -- continuity
  have hf : IsInducing fun x : Icc 0 s => η x := ((hη.2.1.mono fun _ h => h.1).domRestrict.isClosedEmbedding
    (injOn_iff_injective.1 hi)).isInducing
  have hc : Continuous fun x : ℝ => extendFrom QuantumZipper.H (fwdMapInv W s) (x : ℂ) :=
    (hη.hasBdryLimits hW h0 hs.le).continuousOn.comp_continuous Complex.continuous_ofReal fun x => ofReal_mem_Hbar x
  rw [continuousOn_iff_continuous_domRestrict]
  have h2 : Continuous fun x : Icc (bm W s) (bp W s) => (⟨t x, (ht x x.2).1⟩ : Icc 0 s) := by
    rw [hf.continuous_iff]
    refine (hc.comp continuous_subtype_val).congr fun x => ?_
    have : (𝓝[QuantumZipper.H] ((x : ℝ) : ℂ)).NeBot := ne_bot x
    exact tendsto_nhds_unique ((hη.hasBdryLimits hW h0 hs.le).tendsto (ofReal_mem_Hbar x)) (ht x x.2).2
  exact continuous_subtype_val.comp h2

/-- **Points of the path in the open half-plane** between two different times. -/
theorem dense_H (hη : IsLoewnerTrace W η) (hW : Continuous W) (h0 : W 0 = 0) {t : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hc : ContinuousOn t (Ioo x y)) (hm : ∀ u ∈ Ioo x y, t u ∈ Icc 0 s) (hi : InjOn t (Ioo x y)) :
    ∃ u ∈ Ioo x y, η (t u) ∈ QuantumZipper.H := by
  by_contra h
  push Not at h
  obtain ⟨a, ha1, ha2⟩ := exists_between hxy
  obtain ⟨b, hb1, hb2⟩ := exists_between ha2
  have haI : a ∈ Ioo x y := ⟨ha1, ha2⟩
  have hbI : b ∈ Ioo x y := ⟨ha1.trans hb1, hb2⟩
  have hsub : uIcc a b ⊆ Ioo x y := ordConnected_Ioo.uIcc_subset haI hbI
  have h1 : uIcc (t a) (t b) ⊆ {t | t ∈ Icc 0 s ∧ η t ∉ QuantumZipper.H} := by
    refine (intermediate_value_uIcc (hc.mono hsub)).trans ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hm u (hsub hu), h u (hsub hu)⟩
  have h2 := measure_mono_null h1 (Lemma25.volume_Icc_notMem_H (toLT hη (s + 1)) hW h0 (lt_add_one s))
  rw [uIcc, Real.volume_Icc, ENNReal.ofReal_eq_zero, max_sub_min_eq_abs] at h2
  have h3 : t b = t a := sub_eq_zero.1 (abs_nonpos_iff.1 h2)
  exact hb1.ne' (hi hbI haI h3)

end IGBlueprint.Lib.N11_4Rns
