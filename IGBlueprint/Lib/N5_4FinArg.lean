import IGBlueprint.Lib.N5_4FinPt
import InteractingSLE.Foundations.Harmonic.MaxPrinciple

/-!
# Node 5.4, unforced launch: the pocket is seen under a small angle

In the chart at a time `s` before the landing `τ`, the pocket `D ∩ ℍ` is attached to the positive
axis only, up to the boundary piece `η [s, τ]`. The angle of a point of the pocket is therefore
bounded by a logarithmic barrier at `x₀` (`Slit.arg_le`): if `η [s, τ]` lies in the disk of radius
`δ` around `x₀` and the pocket in the disk of radius `R`, the angle at `z` is at most
`π log (R / |z - x₀|) / log (R / δ)`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Bornology Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N5_4Fin

open QuantumZipper (H Hbar IsForwardSol fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt IsLoewnerTraceLT)
open InnerProductSpace (HarmonicOnNhd HarmonicAt)

theorem fwdMapInv_mem {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) {w : ℂ}
    (hw : w ∈ H) : fwdMapInv W t w ∈ H \ fwdHull W t :=
  (InteractingSLE.isConformalBijection_fwdMapInv hW hW0 ht).2.mapsTo hw

theorem fwdMapInv_fwdMap {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z ∈ H \ fwdHull W t) : fwdMapInv W t (fwdMap W t z) = z := by
  have hw := QuantumZipper.FwdHolo.mapsTo_fwdMap hW ht hz
  exact QuantumZipper.FwdHolo.injOn_fwdMap hW ht (fwdMapInv_mem hW hW0 ht hw) hz
    (QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht hw)

namespace Slit

variable {U : ℝ → ℝ} {τ x₀ : ℝ} {η : ℝ → ℂ} {D : Set ℂ} (S : Slit U τ η x₀ D)
include S

/-- The crosscut is a continuous Loewner trace before the landing. -/
theorem isTrace : IsLoewnerTraceLT U τ η := by
  refine ⟨S.zero, S.cont.mono Ico_subset_Icc_self, fun t h0 ht => ?_⟩
  rw [S.hull t ⟨h0, ht⟩]
  exact (InteractingSLE.YuanCharacterisation.fillH_image_eq h0
    (S.cont.mono (Icc_subset_Icc_right ht.le)) (S.inj.mono (Icc_subset_Icc_right ht.le))
    (by rw [S.zero]; simp) fun u hu => S.mem ⟨hu.1, hu.2.trans_lt ht⟩).symm

theorem notMem_hull {z : ℂ} (hz : z ∈ D) {s : ℝ} (hs : s ∈ Ico 0 τ) : z ∉ fwdHull U s := fun h => by
  rw [S.hull s hs] at h
  exact S.notMem_img_of_mem hz hs.2.le (image_mono Ioc_subset_Icc_self h)

/-- In the chart at time `s` the pocket is swallowed by time `τ - s`. -/
theorem map_mem_hull {z : ℂ} (hz : z ∈ D ∩ H) {s : ℝ} (hs : s ∈ Ico 0 τ) :
    fwdMap U s z ∈ fwdHull (shiftDrive U s) (τ - s) := by
  have h1 : z ∈ fwdHull U (s + (τ - s)) \ fwdHull U s := by
    rw [add_sub_cancel, S.hull_end]
    exact ⟨Or.inr hz, S.notMem_hull hz.1 hs⟩
  rw [QuantumZipper.fwdHull_add_diff S.hU hs.1 (sub_pos.2 hs.2).le] at h1
  exact h1.2

/-- The angle tends to `0` at a boundary point of the pocket on the curve before time `s`. -/
theorem arg_small_curve {s t : ℝ} (hs : s ∈ Ico 0 τ) (ht : t ∈ Ico 0 s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[D ∩ H] (η t), arg (fwdMap U s y) ≤ ε := by
  by_contra hcon
  have hne : (𝓝[D ∩ H] (η t) ⊓ 𝓟 {y | ε < arg (fwdMap U s y)}).NeBot := by
    rw [← frequently_mem_iff_neBot]
    exact (not_eventually.1 hcon).mono fun y hy => not_le.1 hy
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (𝓝[D ∩ H] (η t) ⊓ 𝓟 {y | ε < arg (fwdMap U s y)})
  have h1 : (𝒰 : Filter ℂ) ≤ 𝓝 (η t) := h𝒰.trans (inf_le_left.trans nhdsWithin_le_nhds)
  have h2 : ∀ᶠ y in (𝒰 : Filter ℂ), y ∈ D ∩ H :=
    h𝒰.trans (inf_le_left.trans inf_le_right) (mem_principal_self _)
  have h3 : ∀ᶠ y in (𝒰 : Filter ℂ), ε < arg (fwdMap U s y) :=
    h𝒰.trans inf_le_right (mem_principal_self _)
  have hdom : ∀ y ∈ D ∩ H, y ∈ H \ fwdHull U s := fun y hy => ⟨hy.2, S.notMem_hull hy.1 hs⟩
  have hmap : ∀ y ∈ D ∩ H, fwdMap U s y ∈ H := fun y hy =>
    QuantumZipper.FwdHolo.mapsTo_fwdMap S.hU hs.1 (hdom y hy)
  -- the images are bounded
  obtain ⟨M, -, hM⟩ := InteractingSLE.exists_abs_le_of_continuous S.hU s
  obtain ⟨R, hR⟩ := S.hDb.subset_closedBall 0
  set C := R + (24 * M + 8 * Real.sqrt s) with hC
  have hbd : ∀ y ∈ D ∩ H, fwdMap U s y ∈ closedBall (0 : ℂ) C ∩ Hbar := by
    intro y hy
    refine ⟨?_, (show 0 < (fwdMap U s y).im from hmap y hy).le⟩
    have e1 := InteractingSLE.norm_fwdMap_sub_self_le S.hU S.hU0 hs.1 hM (hdom y hy) ⟨hs.1, le_rfl⟩
    have e2 := hR hy.1
    rw [mem_closedBall, dist_zero_right] at e2 ⊢
    have e3 := norm_sub_norm_le (fwdMap U s y) y
    linarith
  have hKc : IsCompact (closedBall (0 : ℂ) C ∩ Hbar) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  obtain ⟨ξ, hξK, hξ⟩ := hKc.ultrafilter_le_nhds (𝒰.map (fwdMap U s))
    (le_principal_iff.2 (h2.mono hbd))
  have hξ' : Tendsto (fwdMap U s) 𝒰 (𝓝 ξ) := hξ
  have hinv : ∀ᶠ y in (𝒰 : Filter ℂ), fwdMapInv U s (fwdMap U s y) = y :=
    h2.mono fun y hy => fwdMapInv_fwdMap S.hU S.hU0 hs.1 (hdom y hy)
  have htτ : t ∈ Icc 0 τ := ⟨ht.1, (ht.2.trans hs.2).le⟩
  have hξim : 0 ≤ ξ.im := hξK.2
  have hin : Tendsto (fwdMap U s) 𝒰 (𝓝[H] ξ) :=
    tendsto_nhdsWithin_iff.2 ⟨hξ', h2.mono hmap⟩
  rcases mem_H_or_real hξim with hξH | hξr
  · have hc := (QuantumZipper.RS.continuousAt_fwdMapInv S.hU S.hU0 hs.1 hξH).tendsto.comp hξ'
    have h1' : Tendsto (fun y : ℂ => y) 𝒰 (𝓝 (η t)) := h1
    have h4 : η t = fwdMapInv U s ξ := tendsto_nhds_unique h1' (hc.congr' hinv)
    have h5 := fwdMapInv_mem S.hU S.hU0 hs.1 hξH
    rw [← h4, S.hull s hs] at h5
    rcases ht.1.eq_or_lt with h0 | h0
    · have : 0 < (η t).im := h5.1
      rw [← h0, S.zero] at this; simp at this
    · exact h5.2 ⟨t, ⟨h0, ht.2.le⟩, rfl⟩
  · set x := ξ.re with hx
    rw [hξr] at hin hξ'
    rcases lt_trichotomy x 0 with hneg | hzero | hpos
    · obtain ⟨v, hv⟩ := S.neg_alive hs hneg
      have h4 := hin.eventually (InteractingSLE.ZhanGT4.eventually_not_mem_fwdHull
        (S.cont_shift s) (sub_pos.2 hs.2).le hv)
      obtain ⟨y, hy, hy'⟩ := (h4.and h2).exists
      exact hy.2 (S.map_mem_hull hy' hs)
    · rw [hzero, ofReal_zero] at hin
      have h4 := (S.isTrace.tendsto_fwdMapInv_tip S.hU S.hU0 hs.1 hs.2).comp hin
      have h1' : Tendsto (fun y : ℂ => y) 𝒰 (𝓝 (η t)) := h1
      have h5 : η t = η s := tendsto_nhds_unique h1' (h4.congr' hinv)
      have := S.inj htτ ⟨hs.1, hs.2.le⟩ h5
      exact ht.2.ne this
    · have h4 : Tendsto (fun y => arg (fwdMap U s y)) 𝒰 (𝓝 (arg (x : ℂ))) :=
        (continuousAt_arg (Or.inl (by simpa using hpos))).tendsto.comp hξ'
      rw [arg_ofReal_of_nonneg hpos.le] at h4
      exact absurd (ge_of_tendsto h4 (h3.mono fun _ h => h.le)) (not_le.2 hε)

/-- The angle tends to `0` at the real points of the pocket. -/
theorem arg_small_real {s x : ℝ} (hs : s ∈ Ico 0 τ) (hx : x ∈ Ioo 0 x₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[D ∩ H] (x : ℂ), arg (fwdMap U s y) ≤ ε := by
  obtain ⟨v, hv⟩ := S.alive_pocket ((S.hDreal x).2 hx) hs
  have hsI : s ∈ Icc 0 s := ⟨hs.1, le_rfl⟩
  have e := InteractingSLE.fwdMap_eq_of_isForwardSol S.hU hv hsI
  have hr := InteractingSLE.fwdMap_eq_ofReal_re S.hU hv hsI
  have hpos := InteractingSLE.re_fwdMap_pos S.hU S.hU0 hx.1 hv hsI
  have h1 := InteractingSLE.tendsto_fwdMap_of_isForwardSol S.hU hs.1 hv
  rw [← e, hr] at h1
  have h2 := (continuousAt_arg (x := (((fwdMap U s x).re : ℝ) : ℂ))
    (Or.inl (by simpa using hpos))).tendsto.comp h1
  rw [arg_ofReal_of_nonneg hpos.le] at h2
  exact ((h2.mono_left (nhdsWithin_mono _ inter_subset_right)).eventually
    (gt_mem_nhds hε)).mono fun y hy => le_of_lt hy

theorem notMem_x₀ : (x₀ : ℂ) ∉ D := fun h => absurd ((S.hDreal x₀).1 h).2 (lt_irrefl _)

/-- **The angle bound in the pocket.** -/
theorem arg_le {s δ R : ℝ} (hs : s ∈ Ico 0 τ) (hδ : 0 < δ) (hδR : δ < R)
    (hδη : ∀ t ∈ Icc s τ, ‖η t - x₀‖ < δ) (hR : ∀ z ∈ D, ‖z - x₀‖ ≤ R) :
    ∀ z ∈ D ∩ H, arg (fwdMap U s z) ≤
      Real.pi / Real.log (R / δ) * (Real.log R - Real.log ‖z - x₀‖) := by
  have hR0 : 0 < R := hδ.trans hδR
  have hL : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).2 hδR)
  set c := Real.pi / Real.log (R / δ) with hc
  have hc0 : 0 < c := div_pos Real.pi_pos hL
  have hne : ∀ z ∈ D, 0 < ‖z - x₀‖ := fun z hz => norm_pos_iff.2 (sub_ne_zero.2 fun e =>
    S.notMem_x₀ (e ▸ hz))
  have hbar : ∀ z ∈ D, 0 ≤ c * (Real.log R - Real.log ‖z - x₀‖) := fun z hz =>
    mul_nonneg hc0.le (sub_nonneg.2 (Real.log_le_log (hne z hz) (hR z hz)))
  have hdom : ∀ y ∈ D ∩ H, y ∈ H \ fwdHull U s := fun y hy => ⟨hy.2, S.notMem_hull hy.1 hs⟩
  have hopen : IsOpen (D ∩ H) := S.hDo.inter QuantumZipper.isOpen_H
  have key := InteractingSLE.harmonic_le_zero_of_barrier (U := D ∩ H)
    (f := fun z => arg (fwdMap U s z) - c * (Real.log R - Real.log ‖z - x₀‖)) (b := fun _ => 0) ∅
    hopen ?_ ?_ ?_ ?_ (fun _ _ => le_rfl) ?_
  · intro z hz
    have := key z hz
    linarith
  · -- harmonicity
    intro z hz
    have hzU := hdom z hz
    have hfH := QuantumZipper.FwdHolo.mapsTo_fwdMap S.hU hs.1 hzU
    have hO := QuantumZipper.FwdHolo.isOpen_compl_fwdHull S.hU hs.1
    have ha : AnalyticAt ℂ (fwdMap U s) z :=
      (QuantumZipper.FwdHolo.differentiableOn_fwdMap S.hU hs.1).analyticAt (hO.mem_nhds hzU)
    have h1 : HarmonicAt (fun z => arg (fwdMap U s z)) z := by
      have := (ha.clog (Or.inr (ne_of_gt (show 0 < (fwdMap U s z).im from hfH)))).harmonicAt_im
      simpa [Complex.log_im] using this
    have h2 : HarmonicAt (fun z : ℂ => Real.log ‖z - x₀‖) z :=
      AnalyticAt.harmonicAt_log_norm (f := fun z : ℂ => z - x₀) (by fun_prop)
        (norm_pos_iff.1 (hne z hz.1))
    have h3 : HarmonicAt (fun _ : ℂ => c * Real.log R) z :=
      InnerProductSpace.harmonicAt_const _
    have h4 := (h1.sub h3).add (h2.const_smul (c := c))
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun w => ?_)).1 h4
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · refine ⟨Real.pi, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have := hbar z hz.1
    have := arg_le_pi (fwdMap U s z)
    simp only
    linarith
  · intro w hw _ ε hε
    have hwcl : w ∈ closure (D ∩ H) := frontier_subset_closure hw
    have hwP : w ∉ D ∩ H := by
      rw [hopen.frontier_eq] at hw; exact hw.2
    have hwim : 0 ≤ w.im := closure_minimal (fun z hz => (show (0 : ℝ) < z.im from hz.2).le)
      (isClosed_le continuous_const continuous_im) hwcl
    have hfrom : (∀ᶠ y in 𝓝[D ∩ H] w, arg (fwdMap U s y) ≤ ε) →
        ∀ᶠ y in 𝓝[D ∩ H] w, arg (fwdMap U s y) - c * (Real.log R - Real.log ‖y - x₀‖) ≤ ε := by
      intro h
      filter_upwards [h, self_mem_nhdsWithin] with y hy hyP
      linarith [hbar y hyP.1]
    rcases S.hDcl w (closure_mono inter_subset_left hwcl) hwim with hwD | ⟨t, ht, rfl⟩
    · rcases mem_H_or_real hwim with h | h
      · exact absurd ⟨hwD, h⟩ hwP
      · have h5 := S.arg_small_real hs ((S.hDreal _).1 (h ▸ hwD)) hε
        rw [← h] at h5
        exact hfrom h5
    · by_cases hts : t < s
      · exact hfrom (S.arg_small_curve hs ⟨ht.1, hts⟩ hε)
      · have hcn : Continuous fun y : ℂ => ‖y - x₀‖ := by fun_prop
        have hnear : ∀ᶠ y : ℂ in 𝓝[D ∩ H] (η t), ‖y - x₀‖ < δ :=
          nhdsWithin_le_nhds (hcn.continuousAt.eventually
            (gt_mem_nhds (hδη t ⟨not_lt.1 hts, ht.2⟩)))
        filter_upwards [hnear, self_mem_nhdsWithin] with y hy hyP
        have h1 : Real.log ‖y - x₀‖ ≤ Real.log δ := Real.log_le_log (hne y hyP.1) hy.le
        have h2 : Real.pi ≤ c * (Real.log R - Real.log ‖y - x₀‖) := by
          have : Real.pi = c * Real.log (R / δ) := by rw [hc]; field_simp
          rw [this, Real.log_div hR0.ne' hδ.ne']
          exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
        have := arg_le_pi (fwdMap U s y)
        linarith
  · exact fun z _ => InnerProductSpace.harmonicAt_const _
  · intro M
    obtain ⟨R', hR'⟩ := (S.hDb.subset inter_subset_left : IsBounded (D ∩ H)).subset_closedBall 0
    refine ⟨R' + 1, fun y hy h => ?_⟩
    have := hR' hy
    rw [mem_closedBall, dist_zero_right] at this
    linarith

end Slit

end IGBlueprint.Lib.N5_4Fin
