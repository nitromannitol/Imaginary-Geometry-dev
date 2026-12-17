import IGBlueprint.Lib.N29_3M
import InteractingSLE.Foundations.Loewner.HullKernel

/-!
# Node 29.3: the two support ends at positive capacity, and right continuity

(IG.tex, Lemma "Real marks on a growing hull", lines 12218-12275.)

* `le_bv`: on an outer ray the boundary values of a mapping-out function move outward from the
  identity (`N29_3R.outward` with the empty hull).
* `eq_empty_of_bv`: if the boundary values are the identity on a real segment beyond the hull,
  the hull is empty (reflection and the identity theorem).
* `lt_edge`: for a nonempty hull, `L < R`. Indeed `R ≥ B ≥ 0 ≥ -A ≥ L`; if `L = R` then
  `B = R = 0`, and `x ↦ Re bv g x - x` is antitone on `(0, ∞)` (derivative at most `1`),
  nonnegative and tends to `0` at `0⁺`, so it vanishes there.
-/

noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_3C

open IGBlueprint InteractingSLE IGBlueprint.Lib.N29_3R IGBlueprint.Lib.N29_3M

local notation "QH" => QuantumZipper.H

variable {E : Set ℂ} {g : ℂ → ℂ}

theorem bv_id (x : ℝ) : bv id x = x := by
  have := neBot x
  exact (tendsto_id.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- **Outward from the identity.** -/
theorem le_bv (hE : IsHPHull E) (hg : IsMapOut E g) {σ x₀ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hfree : ∀ x : ℝ, σ * x₀ ≤ σ * x → ∃ ρ > 0, Disjoint (ball (x : ℂ) ρ) E) :
    0 ≤ σ * ((bv g x₀).re - x₀) := by
  have hh : IsMapOut (id '' (E \ ∅)) g := by rw [sdiff_empty, image_id]; exact hg
  have := outward isHPHull_empty hE (empty_subset _) isMapOut_empty_id hg hh hσ hfree
  rwa [bv_id, Complex.ofReal_re] at this

/-- **Identity boundary values on a segment force an empty hull.** -/
theorem eq_empty_of_bv (hE : IsHPHull E) (hg : IsMapOut E g) {x₀ ρ : ℝ} (hρ : 0 < ρ)
    (hd : Disjoint (ball (x₀ : ℂ) ρ) E)
    (h : ∀ y : ℝ, x₀ ≤ y → y < x₀ + ρ / 2 → (bv g y).re = y) : E = ∅ := by
  obtain ⟨G, hGd, hGg, -, -, -, -, -, -, hreal⟩ :=
    ConformalImageFull.IsMapOut.exists_reflection_full hE hg hρ hd
  set B := ball (x₀ : ℂ) (ρ / 2) with hB
  have hρ2 : 0 < ρ / 2 := by positivity
  have hGy : ∀ y : ℝ, (y : ℂ) ∈ B → bv g y = G y := by
    intro y hy
    have := neBot y
    have hc : ContinuousAt G y := hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds hy)
    have hev : G =ᶠ[𝓝[QH] (y : ℂ)] g := by
      filter_upwards [inter_mem_nhdsWithin QH (isOpen_ball.mem_nhds hy)] with z hz
      exact hGg ⟨hz.2, hz.1⟩
    exact ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' hev).limUnder_eq
  have hGid : ∀ y : ℝ, x₀ ≤ y → y < x₀ + ρ / 2 → G y = y := by
    intro y hy1 hy2
    have hyB : (y : ℂ) ∈ B := by
      rw [hB, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_lt]
      constructor <;> linarith
    apply Complex.ext
    · rw [← hGy y hyB, h y hy1 hy2, Complex.ofReal_re]
    · rw [hreal (y : ℂ) hyB (by simp), Complex.ofReal_im]
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), (G - id : ℂ → ℂ) z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    set a : ℝ := min ε (ρ / 2) / 2 with ha
    have ha0 : 0 < a := by positivity
    have haε : a < ε := by have := min_le_left ε (ρ / 2); rw [ha]; linarith
    have haρ : a < ρ / 2 := by have := min_le_right ε (ρ / 2); rw [ha]; linarith
    refine ⟨((x₀ + a : ℝ) : ℂ), hεU ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show x₀ + a - x₀ = a by ring, abs_of_pos ha0]; exact haε
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]; linarith
    · show G _ - id _ = 0
      rw [hGid _ (by linarith) (by linarith), id, sub_self]
  have hG0 := ((hGd.analyticOnNhd isOpen_ball).sub analyticOnNhd_id).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected (mem_ball_self hρ2) hfreq
  -- `g` is the identity on `ℍ \ E`
  have hBE : B ⊆ (E)ᶜ := fun z hz hzE =>
    hd.le_bot ⟨ball_subset_ball (by linarith) hz, hzE⟩
  set z₀ : ℂ := (x₀ : ℂ) + ((ρ / 4 : ℝ) : ℂ) * Complex.I with hz₀
  have hz₀B : z₀ ∈ B := by
    rw [hB, mem_ball, dist_eq_norm, hz₀, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hz₀H : z₀ ∈ QH := by
    show 0 < z₀.im
    simp [hz₀]; positivity
  have heq : EqOn g id (QH \ E) := by
    refine (hg.1.1.analyticOnNhd hE.isOpen).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      hE.isConnected.isPreconnected ⟨hz₀H, hBE hz₀B⟩ ?_
    filter_upwards [(isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds ⟨hz₀B, hz₀H⟩] with z hz
    have h1 := hG0 hz.1
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h1
    rw [← hGg ⟨hz.1, hz.2⟩, h1]; rfl
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨w, hw, hwz⟩ := hg.1.2.surjOn (hE.1 hz)
  rw [heq hw] at hwz
  exact hw.2 (by rw [show w = z from hwz]; exact hz)

/-- **`L < R` for a nonempty hull.** -/
theorem lt_edge (hE : IsHPHull E) (hg : IsMapOut E g) (hne : E.Nonempty) {Bl Br : ℝ}
    (hBl : 0 ≤ Bl) (hBr : 0 ≤ Br)
    (hfl : ∀ y : ℝ, Bl < -1 * y → ∃ ρ > 0, Disjoint (ball (y : ℂ) ρ) E)
    (hfr : ∀ y : ℝ, Br < 1 * y → ∃ ρ > 0, Disjoint (ball (y : ℂ) ρ) E) :
    limUnder (𝓝[>] Bl) (fun r => (bv g (-1 * r)).re) <
      limUnder (𝓝[>] Br) (fun r => (bv g (1 * r)).re) := by
  have hσr : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hσl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  obtain ⟨-, -, htr⟩ := tendsto_edge hE hg hσr hfr
  obtain ⟨-, -, htl⟩ := tendsto_edge hE hg hσl hfl
  rw [htr.limUnder_eq, htl.limUnder_eq]
  set Rr := 1 * sInf (F g 1 '' Ioi Br) with hRr
  set Ll := -1 * sInf (F g (-1) '' Ioi Bl) with hLl
  have hR : ∀ r, Br < r → r ≤ (bv g r).re := fun r hr => by
    have := le_bv hE hg hσr (x₀ := r) (fun x hx => hfr x (by linarith))
    linarith
  have hL : ∀ r, Bl < r → (bv g (-1 * r)).re ≤ -1 * r := fun r hr => by
    have := le_bv hE hg hσl (x₀ := -1 * r) (fun x hx => hfl x (by linarith))
    linarith
  have hRB : Br ≤ Rr := ge_of_tendsto htr (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have := hR r hr
    rw [one_mul]; linarith [mem_Ioi.1 hr])
  have hLB : Ll ≤ -Bl := le_of_tendsto htl (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have := hL r hr
    linarith [mem_Ioi.1 hr])
  by_contra hcon
  push Not at hcon
  have hBr0 : Br = 0 := by linarith
  have hRr0 : Rr = 0 := by linarith
  have hfree0 : ∀ r : ℝ, 0 < r → ∃ ρ > 0, Disjoint (ball (r : ℂ) ρ) E := fun r hr =>
    hfr r (by linarith)
  have hd : ∀ r ∈ Ioi (0 : ℝ), ∃ b ≤ (1 : ℝ),
      HasDerivAt (fun r : ℝ => (bv g r).re - r) (b - 1) r := by
    intro r hr
    obtain ⟨ρ, hρ, hdr⟩ := hfree0 r hr
    obtain ⟨b, -, hb1, hb⟩ := hasDerivAt_bv hE hg hρ hdr
    exact ⟨b, hb1, hb.sub (hasDerivAt_id' r)⟩
  have hanti : AntitoneOn (fun r : ℝ => (bv g r).re - r) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun r hr => ?_) (fun r hr => ?_)
      (fun r hr => ?_)
    · obtain ⟨b, -, hb⟩ := hd r hr; exact hb.continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hr
      obtain ⟨b, -, hb⟩ := hd r hr; exact hb.differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hr
      obtain ⟨b, hb1, hb⟩ := hd r hr; rw [hb.deriv]; linarith
  have ht : Tendsto (fun s : ℝ => (bv g s).re - s) (𝓝[>] 0) (𝓝 0) := by
    have h1 := htr
    rw [hBr0] at h1
    simp only [one_mul] at h1
    have := h1.sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))))
    rwa [hRr0, sub_zero] at this
  have hzero : ∀ r : ℝ, 0 < r → (bv g r).re = r := by
    intro r hr
    have h1 := hR r (by linarith)
    have h2 : (bv g r).re - r ≤ 0 := by
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      exact hanti hs.1 hr hs.2.le
    linarith
  obtain ⟨ρ, hρ, hd1⟩ := hfree0 1 one_pos
  have := eq_empty_of_bv hE hg hρ hd1 fun y hy _ => hzero y (by linarith)
  rw [this] at hne
  exact hne.ne_empty rfl

/-! ### Convergence of boundary values along the track -/

section Track

open IGBlueprint.Lib.N29_3

variable {η : ℝ≥0 → ℂ}

/-- **Kernel convergence of the fillings** along any convergent sequence of times. -/
theorem kernel_seq (hc : Continuous η) {t T : ℝ≥0} (htT : t ≤ T) {s : ℕ → ℝ≥0}
    (hs : Tendsto s atTop (𝓝 t)) (hsT : ∀ n, s n ≤ T) :
    ∃ R > 0, ∃ w₀ : ℂ, (∀ n, fillH (η '' Icc 0 (s n)) ⊆ ball 0 R) ∧
      QuantumZipper.CA.Kernel.KernelConvergesTo (fun n => QH \ fillH (η '' Icc 0 (s n)))
        (QH \ fillH (η '' Icc 0 t)) w₀ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_ext hc).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, T.coe_nonneg⟩)
  set R := M + 1 with hR
  have hRpos : 0 < R := by linarith
  have hsle : ∀ n, ((s n : ℝ≥0) : ℝ) ≤ T := fun n => by exact_mod_cast hsT n
  have htle : (t : ℝ) ≤ T := by exact_mod_cast htT
  have hbd : ∀ c : ℝ≥0, (c : ℝ) ≤ T → ∀ u ∈ Icc (0 : ℝ) 1, ‖ext η (u * c)‖ < R := by
    intro c hc' u hu
    have := hM (u * c) ⟨mul_nonneg hu.1 c.coe_nonneg,
      (mul_le_of_le_one_left c.coe_nonneg hu.2).trans hc'⟩
    linarith
  have hcont : ∀ c : ℝ≥0, ContinuousOn (fun u : ℝ => ext η (u * c)) (Icc 0 1) := fun c =>
    ((continuous_ext hc).comp (continuous_id.mul continuous_const)).continuousOn
  have hconv : TendstoUniformlyOn (fun n (u : ℝ) => ext η (u * s n)) (fun u => ext η (u * t))
      atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous
        (continuous_ext hc).continuousOn) ε hε
    have hst' : Tendsto (fun n => ((s n : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) :=
      (NNReal.continuous_coe.tendsto _).comp hs
    filter_upwards [hst'.eventually (Metric.ball_mem_nhds _ hδ)] with n hn u hu
    refine hU _ ⟨mul_nonneg hu.1 t.coe_nonneg, (mul_le_of_le_one_left t.coe_nonneg hu.2).trans
      htle⟩ _ ⟨mul_nonneg hu.1 (s n).coe_nonneg,
        (mul_le_of_le_one_left (s n).coe_nonneg hu.2).trans (hsle n)⟩ ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hu.1]
    rw [Real.dist_eq, abs_sub_comm] at hn
    calc u * |(t : ℝ) - (s n : ℝ)| ≤ 1 * |(t : ℝ) - (s n : ℝ)| :=
          mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)
      _ < δ := by rw [one_mul]; exact hn
  have hker := YuanCharacterisation.kernelConvergesTo_fillH hRpos (hcont t)
    (fun u hu => hbd t htle u hu) (fun n => hcont (s n))
    (fun n u hu => hbd (s n) (hsle n) u hu) hconv
  have himg : ∀ c : ℝ≥0, (fun u : ℝ => ext η (u * c)) '' Icc 0 1 = η '' Icc 0 c := image_scale
  simp only [himg] at hker
  refine ⟨R, hRpos, _, fun n => ?_, hker⟩
  refine fillH_subset_ball hRpos ?_
  rw [(isCompact_image hc (s n)).isClosed.closure_eq]
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_ball_zero_iff, ← ext_coe (η := η) v]
  have := hM v ⟨v.coe_nonneg, (show (v : ℝ) ≤ s n from hv.2).trans (hsle n)⟩
  linarith

end Track

/-- **Boundary values converge** at a real point with a common free disc. -/
theorem tendsto_bv_seq {A : ℕ → Set ℂ} {B : Set ℂ} {gs : ℕ → ℂ → ℂ} {g₀ : ℂ → ℂ} {R : ℝ} {w₀ : ℂ}
    (hA : ∀ n, IsHPHull (A n)) (hB : IsHPHull B) (hAR : ∀ n, A n ⊆ ball 0 R)
    (hg : ∀ n, IsMapOut (A n) (gs n)) (hg₀ : IsMapOut B g₀)
    (hker : QuantumZipper.CA.Kernel.KernelConvergesTo (fun n => QH \ A n) (QH \ B) w₀)
    {x ρ : ℝ} (hρ : 0 < ρ)
    (hdA : ∀ n, Disjoint (ball (x : ℂ) ρ) (A n)) (hdB : Disjoint (ball (x : ℂ) ρ) B) :
    Tendsto (fun n => bv (gs n) x) atTop (𝓝 (bv g₀ x)) := by
  choose G hG using fun n => ConformalImageFull.IsMapOut.exists_reflection_full (hA n) (hg n) hρ (hdA n)
  obtain ⟨G₀, hG₀⟩ := ConformalImageFull.IsMapOut.exists_reflection_full hB hg₀ hρ hdB
  have hsub : ball (x : ℂ) (ρ / 2) ⊆ ball (x : ℂ) ρ := ball_subset_ball (by linarith)
  have h := (tendstoLocallyUniformlyOn_extension_of_kernelConvergesTo_H hA hB hAR hg hg₀ hker
    (fun n => Set.disjoint_of_subset_left hsub (hdA n)) (Set.disjoint_of_subset_left hsub hdB)
    (fun n => (hG n).1) (fun n => (hG n).2.1) hG₀.1 hG₀.2.1).1
  have h2 := h.tendsto_at (mem_ball_self (by positivity))
  have e1 : ∀ n, G n x = bv (gs n) x := fun n => (hG n).2.2.2.1
  have e0 : G₀ x = bv g₀ x := hG₀.2.2.2.1
  simp only [e1, e0] at h2
  exact h2

/-! ### Upper semicontinuity of the edges -/

section Edge

open IGBlueprint.Lib.N29_3

variable {η : ℝ≥0 → ℂ} (hc : Continuous η) (h0 : η 0 = 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
include hc h0 hσ

/-- **The extent is right continuous** (in the form needed). -/
theorem extent_eventually_lt (t : ℝ≥0) {c : ℝ} (hcB : sSup (S η σ t) < c) :
    ∀ᶠ u in 𝓝 t, sSup (S η σ u) < c := by
  set B := sSup (S η σ t) with hB
  set c' := (B + c) / 2 with hc'
  set Z := {v : ℝ≥0 | (η v).im = 0 ∧ c' ≤ σ * (η v).re} with hZ
  have hZc : IsClosed Z := (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul (Complex.continuous_re.comp hc)))
  have hB0 : 0 ≤ B := extent_nonneg hc h0 hσ t
  have hσσ := sign_mul_self hσ
  have hmem : ∀ {u v : ℝ≥0}, v ≤ u → (η v).im = 0 → 0 ≤ σ * (η v).re →
      σ * (η v).re ∈ S η σ u := by
    intro u v hvu him hre
    refine ⟨hre, v, ⟨bot_le, hvu⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.ofReal_re]; rw [← mul_assoc, hσσ, one_mul]
    · simp only [Complex.ofReal_im]; exact him
  have htZ : t ∉ Z := by
    rintro ⟨him, hre⟩
    have := le_csSup (bddAbove_S hc hσ t) (hmem le_rfl him (by linarith))
    linarith
  obtain ⟨δ, hδ, hδZ⟩ := Metric.mem_nhds_iff.1 (hZc.isOpen_compl.mem_nhds htZ)
  filter_upwards [Metric.ball_mem_nhds t hδ] with u hu
  refine lt_of_le_of_lt (b := c') (csSup_le ⟨0, zero_mem_S h0 u⟩ fun r hr => ?_) (by linarith)
  obtain ⟨hr0, v, hv, hvr⟩ := hr
  have him : (η v).im = 0 := by rw [hvr, Complex.ofReal_im]
  have hre : σ * (η v).re = r := by rw [hvr, Complex.ofReal_re, ← mul_assoc, hσσ, one_mul]
  by_cases hvt : v ≤ t
  · have := le_csSup (bddAbove_S hc hσ t) (hmem hvt him (by rw [hre]; exact hr0))
    rw [hre] at this; linarith
  · push Not at hvt
    have hvb : v ∈ ball t δ := by
      rw [mem_ball, NNReal.dist_eq]
      rw [mem_ball, NNReal.dist_eq] at hu
      have h1 : (t : ℝ) < v := by exact_mod_cast hvt
      have h2 : (v : ℝ) ≤ u := by exact_mod_cast hv.2
      rw [abs_lt] at hu ⊢; constructor <;> linarith
    by_contra hlt
    exact hδZ hvb ⟨him, by rw [hre]; linarith⟩

omit hσ in
/-- **Boundary values converge** at a real point free at a later time. -/
theorem tendsto_bv_at {gK : ℝ≥0 → ℂ → ℂ} (hgK : ∀ t, IsMapOut (fillH (η '' Icc 0 t)) (gK t))
    {t t' : ℝ≥0} (ht' : t < t') {y ρ : ℝ} (hρ : 0 < ρ)
    (hd : Disjoint (ball (y : ℂ) ρ) (fillH (η '' Icc 0 t'))) :
    Tendsto (fun u => bv (gK u) y) (𝓝 t) (𝓝 (bv (gK t) y)) := by
  rw [tendsto_iff_seq_tendsto]
  intro s hs
  set s' : ℕ → ℝ≥0 := fun n => min (s n) t' with hs'def
  have hs' : Tendsto s' atTop (𝓝 t) := by
    have := hs.min (tendsto_const_nhds (x := t')); rwa [min_eq_left ht'.le] at this
  have hev : ∀ᶠ n in atTop, s' n = s n := by
    filter_upwards [hs.eventually (gt_mem_nhds ht')] with n hn; exact min_eq_left hn.le
  obtain ⟨R, -, w₀, hAR, hker⟩ := kernel_seq hc ht'.le hs' (fun n => min_le_right _ _)
  have hsub : ∀ {u : ℝ≥0}, u ≤ t' → fillH (η '' Icc 0 u) ⊆ fillH (η '' Icc 0 t') := fun hu =>
    fillH_mono (image_mono (Icc_subset_Icc le_rfl hu))
  have h := tendsto_bv_seq (fun n => isHPHull hc h0 (s' n)) (isHPHull hc h0 t) hAR
    (fun n => hgK (s' n)) (hgK t) hker hρ
    (fun n => Set.disjoint_of_subset_right (hsub (min_le_right _ _)) hd)
    (Set.disjoint_of_subset_right (hsub ht'.le) hd)
  exact h.congr' (hev.mono fun n hn => by simp only [Function.comp, hn])

/-- The signed edge as an infimum. -/
def Esg (η : ℝ≥0 → ℂ) (gK : ℝ≥0 → ℂ → ℂ) (σ : ℝ) (u : ℝ≥0) : ℝ :=
  sInf (F (gK u) σ '' Ioi (sSup (S η σ u)))

variable {gK : ℝ≥0 → ℂ → ℂ} (hgK : ∀ t, IsMapOut (fillH (η '' Icc 0 t)) (gK t))
include hgK

theorem bdd_Esg (u : ℝ≥0) : BddBelow (F (gK u) σ '' Ioi (sSup (S η σ u))) :=
  (tendsto_edge (isHPHull hc h0 u) (hgK u) hσ (free_of_extent hc h0 hσ u)).2.1

theorem edge_eq_Esg (u : ℝ≥0) :
    limUnder (𝓝[>] (sSup (S η σ u))) (fun r => (bv (gK u) (σ * r)).re) = σ * Esg η gK σ u :=
  limUnder_edge (isHPHull hc h0 u) (hgK u) hσ (free_of_extent hc h0 hσ u)

theorem monotone_Esg : Monotone (Esg η gK σ) := by
  intro t u htu
  have h := edge_mono (isHPHull hc h0 t) (isHPHull hc h0 u)
    (fillH_mono (image_mono (Icc_subset_Icc le_rfl htu))) (hgK t) (hgK u) hσ
    (extent_mono hc h0 hσ htu) (free_of_extent hc h0 hσ t) (free_of_extent hc h0 hσ u)
  rw [edge_eq_Esg hc h0 hσ hgK, edge_eq_Esg hc h0 hσ hgK, ← mul_assoc, ← mul_assoc,
    sign_mul_self hσ, one_mul, one_mul] at h
  exact h

/-- **Upper semicontinuity of the signed edge.** -/
theorem eventually_Esg_lt (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 t, Esg η gK σ u < Esg η gK σ t + ε := by
  obtain ⟨_, ⟨r, hr, rfl⟩, hrlt⟩ := exists_lt_of_csInf_lt
    ((nonempty_Ioi).image _) (lt_add_of_pos_right (Esg η gK σ t) (half_pos hε))
  have hσσ := sign_mul_self hσ
  obtain ⟨t', ht', hBt'⟩ := (extent_eventually_lt hc h0 hσ t hr).exists_gt
  obtain ⟨ρ, hρ, hd⟩ := free_of_extent hc h0 hσ t' (σ * r)
    (by rw [← mul_assoc, hσσ, one_mul]; exact hBt')
  have hF : Tendsto (fun u => F (gK u) σ r) (𝓝 t) (𝓝 (F (gK t) σ r)) :=
    ((Complex.continuous_re.tendsto _).comp (tendsto_bv_at hc h0 hgK ht' hρ hd)).const_mul σ
  filter_upwards [hF.eventually (gt_mem_nhds (show F (gK t) σ r < F (gK t) σ r + ε / 2 by
    linarith)), extent_eventually_lt hc h0 hσ t hr] with u hu hBu
  calc Esg η gK σ u ≤ F (gK u) σ r := csInf_le (bdd_Esg hc h0 hσ hgK u) ⟨r, hBu, rfl⟩
    _ < F (gK t) σ r + ε / 2 := hu
    _ < Esg η gK σ t + ε := by linarith

/-- **Right continuity of the signed edge.** -/
theorem tendsto_Esg_right (t : ℝ≥0) : Tendsto (Esg η gK σ) (𝓝[≥] t) (𝓝 (Esg η gK σ t)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact ha.trans_le (monotone_Esg hc h0 hσ hgK hu)
  · exact nhdsWithin_le_nhds (eventually_Esg_lt hc h0 hσ hgK t (sub_pos.2 ha) |>.mono
      fun u hu => by linarith)

end Edge

/-! ### Marks, and the passage to the clock -/

section Mark

open IGBlueprint.Lib.N29_3

variable {η : ℝ≥0 → ℂ} (hc : Continuous η) (h0 : η 0 = 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
  {gK : ℝ≥0 → ℂ → ℂ} (hgK : ∀ t, IsMapOut (fillH (η '' Icc 0 t)) (gK t))
include hc h0 hσ hgK

/-- **Continuity of a mark** where the signed edge is continuous. -/
theorem tendsto_mark {t : ℝ≥0} (hEc : ContinuousAt (Esg η gK σ) t) {x : ℝ} {m : ℝ≥0 → ℝ}
    (hm : ∀ v, (σ * x ≤ sSup (S η σ v) → m v = σ * Esg η gK σ v) ∧
      (sSup (S η σ v) < σ * x → m v = (bv (gK v) x).re))
    (hmono : Monotone (fun v => σ * m v)) : Tendsto m (𝓝 t) (𝓝 (m t)) := by
  have hσσ := sign_mul_self hσ
  by_cases hxt : σ * x ≤ sSup (S η σ t)
  · have hmt : σ * m t = Esg η gK σ t := by rw [(hm t).1 hxt, ← mul_assoc, hσσ, one_mul]
    have hlow : ∀ v, min (Esg η gK σ v) (Esg η gK σ t) ≤ σ * m v := by
      intro v
      by_cases hv : σ * x ≤ sSup (S η σ v)
      · rw [(hm v).1 hv, ← mul_assoc, hσσ, one_mul]; exact min_le_left _ _
      · push Not at hv
        rw [(hm v).2 hv]
        refine (min_le_left _ _).trans (csInf_le (bdd_Esg hc h0 hσ hgK v) ⟨σ * x, hv, ?_⟩)
        simp only [F, ← mul_assoc, hσσ, one_mul]
    have hup : ∀ v, σ * m v ≤ max (Esg η gK σ v) (Esg η gK σ t) := by
      intro v
      rcases le_total v t with hvt | htv
      · rw [← hmt]; exact (hmono hvt).trans (le_max_right _ _)
      · have hv : σ * x ≤ sSup (S η σ v) := hxt.trans (extent_mono hc h0 hσ htv)
        rw [(hm v).1 hv, ← mul_assoc, hσσ, one_mul]; exact le_max_left _ _
    have h1 : Tendsto (fun v => min (Esg η gK σ v) (Esg η gK σ t)) (𝓝 t) (𝓝 (Esg η gK σ t)) := by
      have := hEc.tendsto.min (tendsto_const_nhds (x := Esg η gK σ t)); rwa [min_self] at this
    have h2 : Tendsto (fun v => max (Esg η gK σ v) (Esg η gK σ t)) (𝓝 t) (𝓝 (Esg η gK σ t)) := by
      have := hEc.tendsto.max (tendsto_const_nhds (x := Esg η gK σ t)); rwa [max_self] at this
    have h3 := (tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 hlow hup).const_mul σ
    rw [← hmt] at h3
    simp only [← mul_assoc, hσσ, one_mul] at h3
    exact h3
  · push Not at hxt
    obtain ⟨t', ht', hBt'⟩ := (extent_eventually_lt hc h0 hσ t hxt).exists_gt
    obtain ⟨ρ, hρ, hd⟩ := free_of_extent hc h0 hσ t' x hBt'
    have h := (Complex.continuous_re.tendsto _).comp (tendsto_bv_at hc h0 hgK ht' hρ hd)
    rw [(hm t).2 hxt]
    refine h.congr' ?_
    filter_upwards [extent_eventually_lt hc h0 hσ t hxt] with v hv
    exact ((hm v).2 hv).symm

/-- **Continuity of the signed edge** from its left continuity. -/
theorem continuousAt_Esg {t : ℝ≥0} (hl : Tendsto (Esg η gK σ) (𝓝[<] t) (𝓝 (Esg η gK σ t))) :
    ContinuousAt (Esg η gK σ) t := by
  rw [continuousAt_iff_continuous_left_right]
  exact ⟨continuousWithinAt_Iio_iff_Iic.1 hl, tendsto_Esg_right hc h0 hσ hgK t⟩

end Mark

/-- **From time to clock**: a monotone process, continuous in time and constant on the flats
of a monotone continuous clock, is continuous in the clock. -/
theorem tendsto_comap_of_monotone {κ : ℝ≥0 → ℝ≥0} (hκm : Monotone κ) (hκc : Continuous κ)
    {b : ℝ≥0 → ℝ} (hbm : Monotone b) (hbc : Continuous b) (hfl : ∀ t u, κ t = κ u → b t = b u)
    (t : ℝ≥0) : Tendsto b (comap κ (𝓝 (κ t))) (𝓝 (b t)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- from below
    set Q := {v : ℝ≥0 | κ t ≤ κ v} with hQ
    have hQc : IsClosed Q := isClosed_le continuous_const hκc
    have htQ : t ∈ Q := show κ t ≤ κ t from le_rfl
    set t₁ := sInf Q with ht₁
    have ht₁Q : t₁ ∈ Q := hQc.csInf_mem ⟨t, htQ⟩ (OrderBot.bddBelow Q)
    have ht₁t : t₁ ≤ t := csInf_le (OrderBot.bddBelow Q) htQ
    have hb₁ : b t₁ = b t := hfl _ _ (le_antisymm (hκm ht₁t) ht₁Q)
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t₁) with h0 | hpos
    · exact Eventually.of_forall fun u => ha.trans_le (by rw [← hb₁, ← h0]; exact hbm (bot_le : (0 : ℝ≥0) ≤ u))
    · have hs : {v | a < b v} ∈ 𝓝 t₁ := hbc.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (by rw [hb₁]; exact ha))
      obtain ⟨l, hl, hlS⟩ := exists_Ioc_subset_of_mem_nhds hs ⟨0, hpos⟩
      obtain ⟨v₁, hv₁l, hv₁t⟩ := exists_between hl
      have hv₁ : κ v₁ < κ t := by
        by_contra h; push Not at h
        exact absurd (csInf_le (OrderBot.bddBelow Q) h) (not_le.2 hv₁t)
      rw [Filter.eventually_comap]
      filter_upwards [Ioi_mem_nhds hv₁] with w hw u hu
      have hvu : v₁ ≤ u := by
        by_contra h; push Not at h
        exact absurd (hκm h.le) (by rw [hu]; exact not_le.2 hw)
      exact lt_of_lt_of_le (hlS ⟨hv₁l, hv₁t.le⟩) (hbm hvu)
  · -- from above
    by_cases hall : ∀ v, κ v ≤ κ t
    · refine Eventually.of_forall fun u => ?_
      rcases le_total u t with hut | htu
      · exact (hbm hut).trans_lt ha
      · rw [hfl u t (le_antisymm (hall u) (hκm htu))]; exact ha
    push Not at hall
    obtain ⟨v₀, hv₀⟩ := hall
    set P := {v : ℝ≥0 | κ v ≤ κ t} with hP
    have hPc : IsClosed P := isClosed_le hκc continuous_const
    have hPb : BddAbove P := ⟨v₀, fun v hv => by
      by_contra h; push Not at h
      exact absurd ((hκm h.le).trans hv) (not_le.2 hv₀)⟩
    have htP : t ∈ P := show κ t ≤ κ t from le_rfl
    set t₂ := sSup P with ht₂
    have ht₂P : t₂ ∈ P := hPc.csSup_mem ⟨t, htP⟩ hPb
    have htt₂ : t ≤ t₂ := le_csSup hPb htP
    have hb₂ : b t₂ = b t := hfl _ _ (le_antisymm ht₂P (hκm htt₂))
    obtain ⟨v₂, hv₂, hbv₂⟩ := (hbc.continuousAt.eventually (gt_mem_nhds
      (show b t₂ < a by rw [hb₂]; exact ha))).exists_gt
    have hκv₂ : κ t < κ v₂ := by
      by_contra h; push Not at h
      exact absurd (le_csSup hPb h) (not_le.2 hv₂)
    rw [Filter.eventually_comap]
    filter_upwards [Iio_mem_nhds hκv₂] with w hw u hu
    have huv : u ≤ v₂ := by
      by_contra h; push Not at h
      exact absurd (hκm h.le) (by rw [hu]; exact not_le.2 hw)
    exact (hbm huv).trans_lt hbv₂

end IGBlueprint.Lib.N29_3C
