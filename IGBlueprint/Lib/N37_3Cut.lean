import IGBlueprint.Lib.N37_3CM

/-!
# Node 37.3, item 1, first step: the cut-off of `δ = u − u₀` and the shifted law

IG.tex 16957-16966: write `δ = u − u₀`, cut it off smoothly to `v` equal to `δ` on a larger cap with
compact support meeting `ℝ` only in `I`; odd reflection gives `v ∈ H¹₀(ℍ)`; subtracting `δ − v`
gives a field whose law is equivalent (Cameron–Martin) to the law with mean `u₀`.
* `oddExt g`: `g` above the axis, `−g ∘ conj` below, `0` on it;
* `realDom I`: the open set `ℂ \ (ℝ \ I)`;
* **`contDiffAt_oddExt`**: if `g` is harmonic on `ℍ` and reflects oddly across `I`, then `oddExt g`
  is smooth at every point of `realDom I`;
* **`exists_cut`**: for a compact `K ⊆ realDom I`, a smooth compactly supported `G` with `G = 0` on
  `ℝ` and `G = oddExt g` on `K`;
* **`equivalent_cap_shift`**: `(gffLaw u).map (· − regular (u − m − G))` is equivalent to
  `gffLaw m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3

/-! ### The odd extension -/

/-- The odd extension of a function on the upper half plane. -/
def oddExt (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  if 0 < z.im then g z else if z.im < 0 then -g (starRingEnd ℂ z) else 0

/-- The complement in `ℂ` of the real points outside `I`. -/
def realDom (I : Set ℝ) : Set ℂ := {z | z.im = 0 → z.re ∈ I}

theorem isOpen_realDom {I : Set ℝ} (hI : IsOpen I) : IsOpen (realDom I) := by
  have e : realDom I = (Complex.im ⁻¹' {0} ∩ Complex.re ⁻¹' Iᶜ)ᶜ := by
    ext z
    simp only [realDom, mem_setOf_eq, mem_compl_iff, mem_inter_iff, mem_preimage,
      mem_singleton_iff, not_and, not_not]
  rw [e]
  exact ((isClosed_singleton.preimage Complex.continuous_im).inter
    (hI.isClosed_compl.preimage Complex.continuous_re)).isOpen_compl

theorem oddExt_real {g : ℂ → ℝ} (x : ℝ) : oddExt g x = 0 := by
  simp [oddExt]

theorem oddExt_of_pos {g : ℂ → ℝ} {z : ℂ} (hz : 0 < z.im) : oddExt g z = g z := by
  simp [oddExt, hz]

theorem contDiffAt_of_harmonicAt {f : ℂ → ℝ} {z : ℂ} (hf : InnerProductSpace.HarmonicAt f z) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z :=
  (_root_.HarmonicAt.analyticAt hf).contDiffAt.of_le le_top

/-- **The odd extension is smooth on `ℂ \ (ℝ \ I)`.** -/
theorem contDiffAt_oddExt {g : ℂ → ℝ} {I : Set ℝ}
    (hg : InnerProductSpace.HarmonicOnNhd g QuantumZipper.H) (hr : reflectsOn I g) {z : ℂ}
    (hz : z ∈ realDom I) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (oddExt g) z := by
  rcases lt_trichotomy z.im 0 with hneg | h0 | hpos
  · have hev : oddExt g =ᶠ[𝓝 z] fun y => -g (Complex.conjCLE y) := by
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg] with y hy
      have hy' : y.im < 0 := hy
      simp [oddExt, hy', not_lt.2 hy'.le]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hc : Complex.conjCLE z ∈ QuantumZipper.H := by
      show 0 < (starRingEnd ℂ z).im
      simp only [Complex.conj_im]
      linarith
    exact ((contDiffAt_of_harmonicAt (hg _ hc)).comp z
      Complex.conjCLE.contDiff.contDiffAt).neg
  · have hx : z.re ∈ I := hz h0
    obtain ⟨r, hr0, u, hu, huEq, huodd⟩ := hr z.re hx
    have hzx : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [h0]
    have hev : oddExt g =ᶠ[𝓝 z] fun y => u (y - z.re) := by
      have hball : Metric.ball z r ∈ 𝓝 z := Metric.ball_mem_nhds z hr0
      filter_upwards [hball] with y hy
      have hyb : y - z.re ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, ← dist_eq_norm]
        rw [hzx] at hy
        exact hy
      rcases lt_trichotomy y.im 0 with hyn | hy0 | hyp
      · have hsb : star (y - z.re) ∈ Metric.ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, norm_star]
          exact mem_ball_zero_iff.1 hyb
        have hodd := huodd _ hsb
        rw [star_star] at hodd
        have hhd : star (y - (z.re : ℂ)) ∈ halfDisk r := by
          refine ⟨?_, hsb⟩
          show 0 < (star (y - (z.re : ℂ))).im
          simp only [Complex.star_def, Complex.conj_im, Complex.sub_im, Complex.ofReal_im,
            sub_zero]
          linarith
        have he := huEq hhd
        simp only at he
        rw [hodd, he]
        have : star (y - (z.re : ℂ)) + (z.re : ℂ) = starRingEnd ℂ y := by
          simp [Complex.star_def, map_sub]
        rw [this]
        simp [oddExt, hyn, not_lt.2 hyn.le]
      · have hst : star (y - (z.re : ℂ)) = y - (z.re : ℂ) := by
          apply Complex.ext <;> simp [Complex.star_def, hy0]
        have hodd := huodd _ hyb
        rw [hst] at hodd
        have hu0 : u (y - z.re) = 0 := by linarith
        rw [hu0]
        simp [oddExt, hy0]
      · have hhd : y - (z.re : ℂ) ∈ halfDisk r := by
          refine ⟨?_, hyb⟩
          show 0 < (y - (z.re : ℂ)).im
          simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
          exact hyp
        have he := huEq hhd
        simp only [sub_add_cancel] at he
        rw [he, oddExt_of_pos hyp]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h0b : z - (z.re : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [← hzx, sub_self]
      exact Metric.mem_ball_self hr0
    exact (contDiffAt_of_harmonicAt (hu _ h0b)).comp z
      (contDiffAt_id.sub contDiffAt_const)
  · have hev : oddExt g =ᶠ[𝓝 z] g := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos] with y hy
      exact oddExt_of_pos hy
    exact (contDiffAt_of_harmonicAt (hg z hpos)).congr_of_eventuallyEq hev

/-! ### The cut-off -/

/-- **The smooth cut-off of the odd extension.** -/
theorem exists_cut {g : ℂ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hg : InnerProductSpace.HarmonicOnNhd g QuantumZipper.H) (hr : reflectsOn I g)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ realDom I) :
    ∃ G : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ HasCompactSupport G ∧
      (∀ x : ℝ, G x = 0) ∧ ∀ z ∈ K, G z = oddExt g z := by
  obtain ⟨V, hVo, hKV, hVD, hVc⟩ :=
    exists_open_between_and_isCompact_closure hK (isOpen_realDom hI) hKD
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hVo hK.isClosed hKV
  have hts : tsupport χ = closure V := by rw [tsupport, hχs]
  refine ⟨fun z => χ z * oddExt g z, ?_, ?_, fun x => ?_, fun z hz => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · rw [hts] at hz
      exact hχ.contDiffAt.mul (contDiffAt_oddExt hg hr (hVD hz))
    · have hev : (fun z => χ z * oddExt g z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
        simp only [Pi.zero_apply] at hy
        rw [hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hc : HasCompactSupport χ := by
      rw [HasCompactSupport, hts]
      exact hVc
    exact hc.mul_right
  · show χ x * oddExt g x = 0
    rw [oddExt_real, mul_zero]
  · show χ z * oddExt g z = oddExt g z
    rw [(hχ1 z).1 hz, one_mul]

/-! ### The shifted law -/

/-- **The law of the field with `δ − v` removed is equivalent to the law with mean `m`.** -/
theorem equivalent_cap_shift {u m G : ℂ → ℝ} (hu : LocallyIntegrableOn u (points hWin))
    (hm : LocallyIntegrableOn m (points hWin)) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (hG0 : ∀ x : ℝ, G x = 0) :
    Equivalent ((gffLaw hWin u).map fun T => T - regular hWin (u - m - G)) (gffLaw hWin m) := by
  have hGl : LocallyIntegrableOn G (points hWin) :=
    hG.continuous.locallyIntegrable.locallyIntegrableOn _
  have hd : LocallyIntegrableOn (u - m - G) (points hWin) := (hu.sub hm).sub hGl
  have hmG : LocallyIntegrableOn (m + G) (points hWin) := hm.add hGl
  have hreg : regular hWin u = regular hWin (u - m - G) + regular hWin (m + G) :=
    N25_2.fld_ext fun φ => by
      rw [N25_2.regular_apply hu, ContinuousLinearMap.add_apply, N25_2.regular_apply hd,
        N25_2.regular_apply hmG, ← integral_add (integrable_mul_test_of_loc hd φ)
          (integrable_mul_test_of_loc hmG φ)]
      congr 1
      funext z
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
  have e : (gffLaw hWin u).map (fun T => T - regular hWin (u - m - G)) = gffLaw hWin (m + G) := by
    rw [gffLaw_eq_map_add hu, gffLaw_eq_map_add hmG,
      Measure.map_map (N25_2.measurable_sub_fld _) (N25_2.measurable_add_fld _)]
    congr 1
    funext T
    simp only [Function.comp_apply, hreg]
    abel
  rw [e]
  exact equivalent_gffLaw_add hm hG hGc hG0

/-- **Almost sure properties pass from the reference law to the cap field.** Whatever holds almost
surely under `gffLaw m` holds almost surely for `h − regular (u − m − G)` under `gffLaw u`. -/
theorem ae_cap_of_ae {u m G : ℂ → ℝ} (hu : LocallyIntegrableOn u (points hWin))
    (hm : LocallyIntegrableOn m (points hWin)) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (hG0 : ∀ x : ℝ, G x = 0) {p : HField → Prop}
    (hp : ∀ᵐ h ∂gffLaw hWin m, p h) :
    ∀ᵐ h ∂gffLaw hWin u, p (h - regular hWin (u - m - G)) := by
  have hE := equivalent_cap_shift hu hm hG hGc hG0
  have h1 : ∀ᵐ h ∂(gffLaw hWin u).map fun T => T - regular hWin (u - m - G), p h :=
    hE.1.ae_le hp
  exact ae_of_ae_map (N25_2.measurable_sub_fld _).aemeasurable h1

/-- **The cut-off of `δ = u − u₀` for a valid root datum**, on a compact set of `ℂ \ (ℝ \ I)`:
smooth, compactly supported, zero on `ℝ`, equal to `u − u₀` on the part of `K` in `ℍ`. -/
theorem exists_cut_valid {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ realDom d.I) :
    ∃ G : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ HasCompactSupport G ∧
      (∀ x : ℝ, G x = 0) ∧ ∀ z ∈ K, 0 < z.im → G z = u z - d.word.mean d.k z := by
  have hg : InnerProductSpace.HarmonicOnNhd (u - d.word.mean d.k) QuantumZipper.H :=
    fun z hz => (hd.2.2.2.2.2.2.1 z hz).sub ((mean_spec d.k d.word).1 z hz)
  obtain ⟨G, h1, h2, h3, h4⟩ := exists_cut hd.2.1 hg hd.2.2.2.2.2.2.2 hK hKD
  exact ⟨G, h1, h2, h3, fun z hz hpos => by rw [h4 z hz, oddExt_of_pos hpos]; rfl⟩

end IGBlueprint.Lib.N37_3
