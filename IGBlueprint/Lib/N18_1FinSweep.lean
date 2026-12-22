import IGBlueprint.Lib.N18_1FinClear

/-!
# Node 18.1: a missed real point is cleared

`Appr.clear`: if the trace after `q`, in the chart of `q`, misses the real point `x`, then the tails of
the approximations stay out of a fixed ball around `x`.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.YuanCharacterisation

namespace IGBlueprint.Lib.N18_1Fin

namespace Appr

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {Wn : ℕ → ℝ → ℝ} {ηn : ℕ → ℝ → ℂ} (A : Appr W η Wn ηn)
include A

/-- During intervals where the tails are lower and lower, the time shrinks. -/
theorem shrink (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q)
    {nj : ℕ → ℕ} (hnj : Tendsto nj atTop atTop) {aj Uj δj : ℕ → ℝ} {a U : ℝ} (ha0 : 0 ≤ a)
    (haj : Tendsto aj atTop (𝓝 a)) (hUj : Tendsto Uj atTop (𝓝 U)) (hδj : Tendsto δj atTop (𝓝 0))
    (hlow : ∀ j, ∀ u ∈ Icc (aj j) (Uj j), (tail (Wn (nj j)) q u).im < δj j) : U ≤ a := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨s, hs1, hs2⟩ := exists_between hcon
  obtain ⟨t, ht1, ht2⟩ := exists_between hs2
  obtain ⟨v, hv, hvK⟩ := tr.exists_mem_diff hW hW0 (show 0 ≤ q + s by linarith) (show q + s < q + t by linarith)
  set u := v - q with hu
  have hvu : v = q + u := by rw [hu]; ring
  have hu1 : s < u := by rw [hu]; linarith [hv.1]
  have hu2 : u ≤ t := by rw [hu]; linarith [hv.2]
  rw [hvu] at hvK
  have hout : η (q + u) ∈ H \ fwdHull W q := ⟨hvK.1.1, fun h =>
    hvK.2 (QuantumZipper.fwdHull_mono.1 (show q ≤ q + s by linarith) h)⟩
  have hu0 : 0 < u := by linarith
  have h1 := (A.tail_tendsto tr hW hW0 hq hu0 hout).comp hnj
  have h2 : Tendsto (fun j => (tail (Wn (nj j)) q u).im) atTop (𝓝 (tail W q u).im) :=
    (continuous_im.tendsto _).comp h1
  have hpos : 0 < (tail W q u).im := by
    have hF := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hq hout
    have e : tail W q u = fwdMap W q (η (q + u)) := by
      refine tail_eq tr hW hW0 hq hu0.le hF ?_
      rw [tr_bext_eq tr hW hW0 hq hF]
      exact QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hq hout
    rw [e]; exact hF
  have h3 : (tail W q u).im ≤ 0 := by
    refine le_of_tendsto_of_tendsto h2 hδj ?_
    filter_upwards [haj.eventually (gt_mem_nhds (show a < u by linarith)),
      hUj.eventually (lt_mem_nhds (show u < U by linarith))] with j h4 h5
    exact (hlow j u ⟨h4.le, h5.le⟩).le
  linarith

/-- **No thin sweeps**: the tails cannot sweep out a fixed real interval at heights tending to zero. -/
theorem no_sweep (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q)
    {α β' R₀ : ℝ} (hαβ : α < β') (hR₀ : ∀ s ∈ Icc α β', |s| ≤ R₀) (h0 : (0 : ℝ) ∉ Icc α β')
    {nj : ℕ → ℕ} (hnj : Tendsto nj atTop atTop) {aj Uj δj : ℕ → ℝ} {a : ℝ} (ha0 : 0 ≤ a)
    (haj0 : ∀ j, 0 ≤ aj j)
    (haj : Tendsto aj atTop (𝓝 a)) (hUj : Tendsto Uj atTop (𝓝 a)) (hδj : Tendsto δj atTop (𝓝 0))
    (hlow : ∀ j, ∀ u ∈ Icc (aj j) (Uj j), (tail (Wn (nj j)) q u).im < δj j)
    (hsweep : ∃ᶠ j in atTop, ∀ s ∈ Icc α β', ∃ u ∈ Icc (aj j) (Uj j), (tail (Wn (nj j)) q u).re = s) : False := by
  set p := η (q + a) with hp
  have hcF := tr_bext_cont tr hW hW0 hq
  have hdF : DifferentiableOn ℂ (bext W q) H :=
    (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 hq).congr fun ζ hζ => tr_bext_eq tr hW hW0 hq hζ
  have hiF : InjOn (bext W q) H := (QuantumZipper.RS.injOn_fwdMapInv_H hW hW0 hq).congr
    fun ζ hζ => (tr_bext_eq tr hW hW0 hq hζ).symm
  obtain ⟨m, hm, hmp⟩ := exists_ne_of_injOn hdF hcF hiF hαβ p
  set d := ‖bext W q m - p‖ / 3 with hd
  have hd0 : 0 < d := by have := norm_pos_iff.2 (sub_ne_zero.2 hmp); positivity
  have hcm := hcF m (mem_Hbar_of_im_eq_zero (by simp))
  rw [Metric.continuousWithinAt_iff] at hcm
  obtain ⟨e, he0, hed⟩ := hcm d hd0
  obtain ⟨e', he', he'e, hI⟩ : ∃ e' > 0, e' ≤ e / 2 ∧ Ioo (m - e') (m + e') ⊆ Icc α β' := by
    refine ⟨min (e / 2) (min (m - α) (β' - m)), lt_min (by positivity) (lt_min (by linarith [hm.1]) (by linarith [hm.2])),
      min_le_left _ _, fun s hs => ?_⟩
    have h1 : min (e / 2) (min (m - α) (β' - m)) ≤ m - α := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : min (e / 2) (min (m - α) (β' - m)) ≤ β' - m := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨M, hM0, hM, hMn⟩ := A.bound hW hq
  have hR0 : 0 ≤ R₀ := (abs_nonneg _).trans (hR₀ α ⟨le_rfl, hαβ.le⟩)
  set R := R₀ + 1 + (24 * M + 8 * Real.sqrt q) with hR
  have hR' : 0 ≤ R := by positivity
  set h := min (min (e / 2) 1) (e' * d ^ 2 / (π * R ^ 2 + 1)) with hh
  have hp0 := Real.pi_pos
  have hh0 : 0 < h := by positivity
  have hhe : h ≤ e / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hh1 : h ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hhd : h * (π * R ^ 2 + 1) ≤ e' * d ^ 2 := by
    have := min_le_right (min (e / 2) 1) (e' * d ^ 2 / (π * R ^ 2 + 1))
    rwa [← hh, le_div_iff₀ (by positivity)] at this
  -- the trace is close to `p` during the short intervals
  have hη : ContinuousWithinAt η (Ici 0) (q + a) := tr.2.1 (q + a) (show (0 : ℝ) ≤ q + a by positivity)
  rw [Metric.continuousWithinAt_iff] at hη
  obtain ⟨τ, hτ, hητ⟩ := hη (d / 4) (by positivity)
  have hE : 0 < Real.exp (2 * q / h ^ 2) := Real.exp_pos _
  have hev : ∀ᶠ j in atTop, (∀ s ∈ Icc α β', ∃ u ∈ Icc (aj j) (Uj j), (tail (Wn (nj j)) q u).re = s) → False := by
    filter_upwards [hnj.eventually hMn, hnj.eventually (A.close hq (ε := d / (4 * Real.exp (2 * q / h ^ 2)))
        (by positivity)),
      hnj.eventually ((Metric.tendstoUniformlyOn_iff.1 (A.conv (q + a + 1) (by positivity))) (d / 4) (by positivity)),
      haj.eventually (lt_mem_nhds (show a - min τ 1 < a by have := lt_min hτ one_pos; linarith)),
      hUj.eventually (gt_mem_nhds (show a < a + min τ 1 by have := lt_min hτ one_pos; linarith)),
      hδj.eventually (gt_mem_nhds hh0)] with j e1 e2 e3 e4 e5 e6 hsw
    set n := nj j with hn
    have hdfn : DifferentiableOn ℂ (fwdMapInv (Wn n) q) H :=
      QuantumZipper.RS.differentiableOn_fwdMapInv (A.hW n) (A.hW0 n) hq
    have hifn := QuantumZipper.RS.injOn_fwdMapInv_H (A.hW n) (A.hW0 n) hq
    have key := fat_strip hdfn hifn (a := m - e') (b := m + e') (h := h) (d := d) (R := R) hh0 hd0.le hR' ?_ ?_
    · nlinarith
    · intro z hz hzr hzi
      rw [← tr_bext_eq (A.tr n) (A.hW n) (A.hW0 n) hq hz]
      have h1 := tr_bext_norm (A.tr n) (A.hW n) (A.hW0 n) hq e1 (QuantumZipper.H_subset_Hbar hz)
      have h2 := norm_sub_norm_le (bext (Wn n) q z) z
      have h3 : ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im z
      have h4 := hR₀ z.re (hI hzr)
      have h5 : |z.im| ≤ 1 := by rw [abs_of_pos hz]; linarith
      linarith
    · intro s hs
      obtain ⟨u, hu, hus⟩ := hsw s (hI hs)
      have hu0 : 0 < u := by
        rcases ((haj0 j).trans hu.1).eq_or_lt with h1 | h1
        · exfalso
          rw [← h1, tail_zero (Wn n) (A.hW n), zero_re] at hus
          exact h0 (hus ▸ hI hs)
        · exact h1
      have hT := A.tail_H n hq hu0
      set y := (tail (Wn n) q u).im with hy
      have hy0 : 0 < y := hT
      have hyh : y < h := (hlow j u hu).trans e6
      have ez : (s : ℂ) + y * I = tail (Wn n) q u := Complex.ext (by simp [hus]) (by simp [hy])
      refine ⟨y, ⟨hy0, hyh⟩, ?_⟩
      -- the value on the tail
      have h1 : ‖fwdMapInv (Wn n) q (s + y * I) - p‖ ≤ d / 2 := by
        rw [ez, ← tr_bext_eq (A.tr n) (A.hW n) (A.hW0 n) hq hT,
          tail_bext (A.tr n) (A.hW n) (A.hW0 n) hq hu0.le]
        have hm1 := min_le_left τ 1
        have hm2 := min_le_right τ 1
        have h2 := e3 (q + u) ⟨by positivity, by linarith [hu.2]⟩
        have h3 := hητ (show q + u ∈ Ici 0 from (by positivity : (0 : ℝ) ≤ q + u)) (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
        rw [dist_comm] at h2
        have h4 := dist_triangle (ηn n (q + u)) (η (q + u)) (η (q + a))
        rw [dist_eq_norm] at h4
        linarith
      -- the value at the height `h`
      have hsh : (s : ℂ) + h * I ∈ H := by show 0 < ((s : ℂ) + h * I).im; simpa using hh0
      have h5 : ‖fwdMapInv W q (s + h * I) - fwdMapInv (Wn n) q (s + h * I)‖ ≤ d / 2 := by
        refine (inv_close hW hW0 (A.hW n) (A.hW0 n) hq hh0 e2 (by simp)).trans (le_of_eq ?_)
        field_simp; ring
      have h6 : ‖bext W q (s + h * I) - bext W q m‖ < d := by
        rw [← dist_eq_norm]
        refine hed (QuantumZipper.H_subset_Hbar hsh) ?_
        rw [dist_eq_norm]
        have h7 : ‖(s : ℂ) + h * I - m‖ ≤ |s - m| + h := by
          calc ‖(s : ℂ) + h * I - m‖ = ‖((s - m : ℝ) : ℂ) + h * I‖ := by push_cast; ring_nf
            _ ≤ ‖((s - m : ℝ) : ℂ)‖ + ‖(h : ℂ) * I‖ := norm_add_le _ _
            _ = |s - m| + h := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, norm_I, mul_one,
                Real.norm_eq_abs, abs_of_pos hh0]
        have h8 : |s - m| < e' := by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
        linarith
      rw [tr_bext_eq tr hW hW0 hq hsh] at h6
      have h9 : ‖bext W q m - p‖ = 3 * d := by rw [hd]; ring
      have h10 : ‖bext W q m - p‖ ≤ ‖fwdMapInv W q (s + h * I) - bext W q m‖ +
          ‖fwdMapInv W q (s + h * I) - fwdMapInv (Wn n) q (s + h * I)‖ +
          ‖fwdMapInv (Wn n) q (s + h * I) - fwdMapInv (Wn n) q (s + y * I)‖ +
          ‖fwdMapInv (Wn n) q (s + y * I) - p‖ := by
        set A₁ := fwdMapInv W q (s + h * I)
        set A₂ := fwdMapInv (Wn n) q (s + h * I)
        set A₃ := fwdMapInv (Wn n) q (s + y * I)
        calc ‖bext W q m - p‖ = ‖-(A₁ - bext W q m) + (A₁ - A₂) + (A₂ - A₃) + (A₃ - p)‖ := by ring_nf
          _ ≤ _ := by
            refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left
              ((norm_add_le _ _).trans ?_) _)) _)
            rw [norm_neg]
      linarith
  exact hsweep (hev.mono fun j hj h => hj h)

/-- **A missed real point is cleared.** -/
theorem clear (tr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q) {x : ℝ}
    (hx : ∀ u, 0 ≤ u → tail W q u ≠ x) :
    ∃ ρ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ u, 0 ≤ u → tail (Wn n) q u ∉ closedBall (x : ℂ) ρ := by
  obtain ⟨r, hr, hgap⟩ := A.gap_pos tr hW hW0 hq hx
  have hx0 : 2 * r ≤ |x| := by
    have := hgap 0 le_rfl
    rwa [tail_zero W hW, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at this
  refine ⟨r / 2, by positivity, ?_⟩
  by_contra hcon
  have hfr : ∃ᶠ n in atTop, ∃ u, 0 ≤ u ∧ tail (Wn n) q u ∈ closedBall (x : ℂ) (r / 2) := by
    intro h
    refine hcon (h.mono fun n hn u hu hmem => hn ⟨u, hu, hmem⟩)
  obtain ⟨S, hS, hSn⟩ := A.tail_time hW hq (|x| + r)
  -- the upper part of the box is avoided
  have hbox : ∀ δ, 0 < δ → ∀ᶠ n in atTop, ∀ u, 0 ≤ u → tail (Wn n) q u ∉ Icc (x - r) (x + r) ×ℂ Icc δ r := by
    intro δ hδ
    refine A.avoid tr hW hW0 hq (isCompact_Icc.reProdIm isCompact_Icc) (fun ζ hζ => hδ.trans_le hζ.2.1) ?_
    intro ζ hζ u hu he
    have h1 := hgap u hu
    rw [he] at h1
    have h2 := norm_le_abs_re_add_abs_im (ζ - x)
    have h3 : |(ζ - (x : ℂ)).re| ≤ r := by
      simp only [sub_re, ofReal_re]; rw [abs_le]; constructor <;> linarith [hζ.1.1, hζ.1.2]
    have h4 : |(ζ - (x : ℂ)).im| ≤ r := by
      simp only [sub_im, ofReal_im, sub_zero]; rw [abs_of_nonneg (hδ.le.trans hζ.2.1)]; exact hζ.2.2
    -- equality would force the corner
    have h5 : ‖ζ - (x : ℂ)‖ ^ 2 ≤ r ^ 2 + r ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      nlinarith [abs_le.1 h3, abs_le.1 h4, abs_nonneg (ζ - (x : ℂ)).re, abs_nonneg (ζ - (x : ℂ)).im,
        sq_abs (ζ - (x : ℂ)).re, sq_abs (ζ - (x : ℂ)).im]
    nlinarith
  have hstep : ∀ j : ℕ, ∃ n ≥ j, ∃ a U : ℝ, 0 ≤ a ∧ a ≤ U ∧ U ≤ S ∧
      (∀ u ∈ Icc a U, (tail (Wn n) q u).im < r / ((j : ℝ) + 1)) ∧
      ((∀ s ∈ Icc (x + r / 2) (x + r), ∃ u ∈ Icc a U, (tail (Wn n) q u).re = s) ∨
       ∀ s ∈ Icc (x - r) (x - r / 2), ∃ u ∈ Icc a U, (tail (Wn n) q u).re = s) := by
    intro j
    have hδ : 0 < r / ((j : ℝ) + 1) := by positivity
    obtain ⟨n, ⟨u, hu, hmem⟩, h1, h2, h3⟩ := (hfr.and_eventually
      ((hbox _ hδ).and (hSn.and (eventually_ge_atTop j)))).exists
    have hball : ‖tail (Wn n) q u - x‖ ≤ r / 2 := by rwa [mem_closedBall, dist_eq_norm] at hmem
    have hre : |(tail (Wn n) q u).re - x| ≤ r / 2 := by
      have := abs_re_le_norm (tail (Wn n) q u - x); simp only [sub_re, ofReal_re] at this; linarith
    have him : (tail (Wn n) q u).im ≤ r := by
      have := abs_im_le_norm (tail (Wn n) q u - x); simp only [sub_im, ofReal_im, sub_zero] at this
      linarith [le_abs_self (tail (Wn n) q u).im]
    obtain ⟨a, ha, h4, h5⟩ := cross (g := tail (Wn n) q) (x := x) (r := r) (δ := r / ((j : ℝ) + 1)) hu
      ((tail_trace (A.tr n) (A.hW n) (A.hW0 n) hq).2.1.mono Icc_subset_Ici_self) hr
      (by rw [tail_zero (Wn n) (A.hW n), zero_re, zero_sub, abs_neg]; linarith) hre
      (fun v hv hv1 hv2 => by
        by_contra hc
        refine h1 v hv.1 ⟨?_, not_lt.1 hc, hv2⟩
        have := abs_le.1 hv1
        exact ⟨by linarith [this.1], by linarith [this.2]⟩) him
      (div_le_self hr.le (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith))
    refine ⟨n, h3, a, u, ha.1, ha.2, h2 u hu ?_, fun v hv => (h4 v hv).1, h5⟩
    have := norm_sub_norm_le (tail (Wn n) q u) (x : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  choose nj hnj aj Uj h0 h1 h2 h3 h4 using hstep
  have hnjT : Tendsto nj atTop atTop := tendsto_atTop_mono hnj tendsto_id
  obtain ⟨⟨a, U⟩, haU, φ, hφ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := S)) |>.tendsto_subseq (x := fun j => (aj j, Uj j))
    fun j => ⟨⟨h0 j, (h1 j).trans (h2 j)⟩, ⟨(h0 j).trans (h1 j), h2 j⟩⟩
  have hla : Tendsto (fun j => aj (φ j)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have hlU : Tendsto (fun j => Uj (φ j)) atTop (𝓝 U) := (continuous_snd.tendsto _).comp hlim
  have hδ : Tendsto (fun j => r / ((φ j : ℝ) + 1)) atTop (𝓝 0) := by
    have h5 : Tendsto (fun j : ℕ => r / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h5.comp hφ.tendsto_atTop
  have hnjφ := hnjT.comp hφ.tendsto_atTop
  have hUa : U = a := le_antisymm
    (A.shrink tr hW hW0 hq hnjφ haU.1.1 hla hlU hδ fun j => h3 (φ j))
    (le_of_tendsto_of_tendsto' hla hlU fun j => h1 (φ j))
  rw [hUa] at hlU
  have hside : (∃ᶠ j in atTop, ∀ s ∈ Icc (x + r / 2) (x + r), ∃ u ∈ Icc (aj (φ j)) (Uj (φ j)),
      (tail (Wn (nj (φ j))) q u).re = s) ∨ ∃ᶠ j in atTop, ∀ s ∈ Icc (x - r) (x - r / 2),
      ∃ u ∈ Icc (aj (φ j)) (Uj (φ j)), (tail (Wn (nj (φ j))) q u).re = s := by
    rw [← frequently_or_distrib]
    exact Frequently.of_forall fun j => h4 (φ j)
  have hxr : ∀ s : ℝ, |s - x| ≤ r → |s| ≤ |x| + r ∧ s ≠ 0 := fun s hs => by
    constructor
    · have := abs_sub_abs_le_abs_sub s x; linarith
    · rintro rfl; rw [zero_sub, abs_neg] at hs; linarith
  rcases hside with h | h
  · refine A.no_sweep tr hW hW0 hq (R₀ := |x| + r) (by linarith) (fun s hs => (hxr s ?_).1) (fun h' => (hxr 0 ?_).2 rfl)
      hnjφ haU.1.1 (fun j => h0 (φ j)) hla hlU hδ (fun j => h3 (φ j)) h
    · rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    · rw [abs_le]; constructor <;> linarith [h'.1, h'.2]
  · refine A.no_sweep tr hW hW0 hq (R₀ := |x| + r) (by linarith) (fun s hs => (hxr s ?_).1) (fun h' => (hxr 0 ?_).2 rfl)
      hnjφ haU.1.1 (fun j => h0 (φ j)) hla hlU hδ (fun j => h3 (φ j)) h
    · rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    · rw [abs_le]; constructor <;> linarith [h'.1, h'.2]

end Appr

end IGBlueprint.Lib.N18_1Fin
