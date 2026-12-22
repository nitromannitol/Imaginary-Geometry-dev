import IGBlueprint.Lib.N11_1FinPair

/-! # Node 11.1: matching boundary data in two charts -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open IGBlueprint.Lib.N11_1FinCov
open QuantumZipper (H)

namespace IGBlueprint.Lib.N11_1FinRail

variable {D D' : Set ℂ} {N N' F P P' : ℂ → ℂ}

/-- A bounded harmonic function in the chart with its boundary values off a finite set. -/
structure Dat (b : ℂ → ℝ) (B : ℝ) (Bad : Finset ℝ) (h : ℝ → ℝ) : Prop where
  harm : HarmonicOnNhd b H
  le : ∀ ζ ∈ H, |b ζ| ≤ B
  lim : ∀ x ∉ Bad, Tendsto b (𝓝[H] (x : ℂ)) (𝓝 (h x))

/-- The function with the correction for the pole at the rail. -/
def be (c : ℝ) (P : ℂ → ℂ) (b : ℂ → ℝ) (ζ : ℂ) : ℝ := b ζ - 2 * c * (ζ - P q).arg

/-- The boundary value of the corrected function. -/
def bv (c : ℝ) (P : ℂ → ℂ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  h x - if x < (P q).re then 2 * c * Real.pi else 0

theorem Pq_real (h : Rail P) : P q = ((P q).re : ℂ) :=
  Complex.ext (by simp) (by
    rw [Complex.ofReal_im]
    exact h.real0 q (by simpa [q] using q_mem) (by simp [q]))

variable {b b' : ℂ → ℝ} {B c : ℝ} {Bad Bad' : Finset ℝ} {h h' : ℝ → ℝ}

theorem be_harm (hP : Rail P) (hb : Dat b B Bad h) : HarmonicOnNhd (be c P b) H := fun ζ hζ => by
  have h1 : 0 < (ζ - P q).im := by
    rw [Pq_real hP, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hζ
  have h2 : AnalyticAt ℂ (fun w : ℂ => Complex.log (w - P q)) ζ :=
    (analyticAt_id.sub analyticAt_const).clog (Complex.mem_slitPlane_iff.2 (Or.inr h1.ne'))
  have h3 := (hb.harm ζ hζ).sub (h2.harmonicAt_im.const_smul (c := 2 * c))
  have h4 : be c P b = b - (2 * c) • fun w => (Complex.log (w - P q)).im := by
    funext w
    simp [be, Complex.log_im]
  rw [h4]
  exact h3

theorem be_le (hP : Rail P) (hb : Dat b B Bad h) {ζ : ℂ} (hζ : ζ ∈ H) :
    |be c P b ζ| ≤ B + 2 * |c| * Real.pi := by
  have h1 := hb.le ζ hζ
  have h2 : |(ζ - P q).arg| ≤ Real.pi := Complex.abs_arg_le_pi _
  rw [be]
  refine (abs_sub _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_mul, abs_two]
  gcongr

theorem be_lim (hP : Rail P) (hb : Dat b B Bad h) {x : ℝ} (hx : x ∉ Bad) (hxq : x ≠ (P q).re) :
    Tendsto (be c P b) (𝓝[H] (x : ℂ)) (𝓝 (bv c P h x)) := by
  refine (hb.lim x hx).sub ?_
  have h1 : Tendsto (fun ζ : ℂ => ζ - P q) (𝓝[H] (x : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im}] ((x : ℂ) - P q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto _).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have h2 : 0 < ζ.im := hζ
    show 0 ≤ (ζ - P q).im
    rw [Pq_real hP, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact h2.le
  have h3 : (x : ℂ) - P q = ((x - (P q).re : ℝ) : ℂ) := by
    conv_lhs => rw [Pq_real hP]
    push_cast
    ring
  have key : Tendsto (fun ζ : ℂ => (ζ - P q).arg) (𝓝[H] (x : ℂ))
      (𝓝 (if x < (P q).re then Real.pi else 0)) := by
    rcases lt_or_gt_of_ne hxq with h4 | h4
    · rw [ite_eq_left h4]
      have h5 : ((x : ℂ) - P q).re < 0 := by
        rw [h3, Complex.ofReal_re]
        linarith
      have h6 : ((x : ℂ) - P q).im = 0 := by rw [h3, Complex.ofReal_im]
      have := (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h5 h6).tendsto.comp h1
      rwa [Complex.arg_eq_pi_iff.2 ⟨h5, h6⟩] at this
    · rw [ite_eq_right (not_lt.2 h4.le)]
      have h5 : 0 < ((x : ℂ) - P q).re := by
        rw [h3, Complex.ofReal_re]
        linarith
      have h6 : ((x : ℂ) - P q).im = 0 := by rw [h3, Complex.ofReal_im]
      have := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl h5))).tendsto.comp
        (tendsto_nhds_of_tendsto_nhdsWithin h1)
      rwa [Complex.arg_eq_zero_iff.2 ⟨h5.le, h6⟩] at this
  have h4 := key.const_mul (2 * c)
  have h5 : (if x < (P q).re then 2 * c * Real.pi else 0) =
      2 * c * (if x < (P q).re then Real.pi else 0) := by split_ifs <;> simp
  rw [h5]
  exact h4

/-- Matching readings at a boundary point of the common part. -/
def Match (O : Set ℂ) (N N' P P' : ℂ → ℂ) (c : ℝ) (Bad Bad' : Finset ℝ) (h h' : ℝ → ℝ) (p : ℂ) : Prop :=
  ∀ 𝒰 : Ultrafilter ℂ, (𝒰 : Filter ℂ) ≤ 𝓝[O] p → ∀ x y : ℝ, Tendsto N 𝒰 (𝓝 (x : ℂ)) →
    Tendsto N' 𝒰 (𝓝 (y : ℂ)) → x ∉ Bad → y ∉ Bad' → x ≠ (P q).re → y ≠ (P' q).re →
    h x = h' y ∧ (c ≠ 0 → (x < (P q).re ↔ y < (P' q).re))

theorem Match.bv {O : Set ℂ} {p : ℂ} (hm : Match O N N' P P' c Bad Bad' h h' p) (𝒰 : Ultrafilter ℂ)
    (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[O] p) {x y : ℝ} (hx : Tendsto N 𝒰 (𝓝 (x : ℂ)))
    (hy : Tendsto N' 𝒰 (𝓝 (y : ℂ))) (h1 : x ∉ Bad) (h2 : y ∉ Bad') (h3 : x ≠ (P q).re)
    (h4 : y ≠ (P' q).re) : bv c P h x = bv c P' h' y := by
  obtain ⟨e1, e2⟩ := hm 𝒰 h𝒰 x y hx hy h1 h2 h3 h4
  rw [N11_1FinRail.bv, N11_1FinRail.bv, e1]
  by_cases hc : c = 0
  · simp [hc]
  · simp only [e2 hc]

/-- An ultrafilter in the plane converges or leaves. -/
theorem ultra_dich (𝒰 : Ultrafilter ℂ) (f : ℂ → ℂ) :
    Tendsto (fun z => ‖f z‖) 𝒰 atTop ∨ ∃ ζ, Tendsto f 𝒰 (𝓝 ζ) := by
  by_cases h : ∃ R : ℝ, ∀ᶠ z in (𝒰 : Filter ℂ), ‖f z‖ ≤ R
  · obtain ⟨R, hR⟩ := h
    right
    have h1 : closedBall (0 : ℂ) R ∈ 𝒰.map f := by
      rw [Ultrafilter.mem_map]
      filter_upwards [hR] with z hz
      simpa using hz
    obtain ⟨ζ, -, hζ⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds' _ h1
    exact ⟨ζ, hζ⟩
  · left
    push Not at h
    refine tendsto_atTop.2 fun R => ?_
    filter_upwards [h R] with z hz using hz.le

theorem Cht.lim_real (hN : Cht D N) {O : Set ℂ} (hO : O ⊆ D) {p : ℂ} (hp : p ∉ D) {𝒰 : Ultrafilter ℂ}
    (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[O] p) {ζ : ℂ} (hζ : Tendsto N 𝒰 (𝓝 ζ)) : ζ = (ζ.re : ℂ) := by
  have h1 : (𝒰 : Filter ℂ) ≤ 𝓝[D] p := h𝒰.trans (nhdsWithin_mono _ hO)
  have hD : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ D := h1 self_mem_nhdsWithin
  have h2 : 0 ≤ ζ.im := by
    refine ge_of_tendsto ((Complex.continuous_im.tendsto ζ).comp hζ) ?_
    filter_upwards [hD] with z hz using (hN.up z hz).le
  refine Complex.ext (by simp) ?_
  rw [Complex.ofReal_im]
  refine le_antisymm (not_lt.1 fun h3 => ?_) h2
  have hK : closedBall ζ (ζ.im / 2) ⊆ H := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    have h4 := (Complex.abs_im_le_norm _).trans hw
    rw [Complex.sub_im, abs_le] at h4
    show 0 < w.im
    linarith [h4.1]
  have h4 := h1 (hN.leave hp hK (isCompact_closedBall _ _))
  have h5 := hζ.eventually (closedBall_mem_nhds ζ (half_pos h3))
  obtain ⟨z, hz1, hz2⟩ := (h5.and h4).exists
  exact hz2 hz1

/-- **The boundary values of the difference of the corrected functions.** -/
theorem v2_bd (hN : Gt D N F P) (hN' : Gt D' N' F P') (hb : Dat b B Bad h) (hb' : Dat b' B Bad' h')
    {O : Set ℂ} (hO : O ⊆ D ∩ D') {p : ℂ} (hp : p ∉ D) (hp' : p ∉ D')
    (hm : Match O N N' P P' c Bad Bad' h h' p) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[O] p, |be c P b (N z) - be c P' b' (N' z)| ≤
      ε * (bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z)) + η := by
  by_contra hcon
  have h1 : ∃ᶠ z in 𝓝[O] p, ¬|be c P b (N z) - be c P' b' (N' z)| ≤
      ε * (bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z)) + η :=
    not_eventually.1 hcon
  rw [frequently_iff_neBot] at h1
  set 𝒰 := Ultrafilter.of (𝓝[O] p ⊓ 𝓟 {z | ¬|be c P b (N z) - be c P' b' (N' z)| ≤
      ε * (bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z)) + η}) with h𝒰
  have hle : (𝒰 : Filter ℂ) ≤ 𝓝[O] p := (Ultrafilter.of_le _).trans inf_le_left
  have hbad : ∀ᶠ z in (𝒰 : Filter ℂ), ¬|be c P b (N z) - be c P' b' (N' z)| ≤
      ε * (bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z)) + η :=
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)
  have hOe : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ O := hle self_mem_nhdsWithin
  have hu : ∀ᶠ z in (𝒰 : Filter ℂ), 0 < (N z).im := hOe.mono fun z hz => hN.ch.up z (hO hz).1
  have hu' : ∀ᶠ z in (𝒰 : Filter ℂ), 0 < (N' z).im := hOe.mono fun z hz => hN'.ch.up z (hO hz).2
  set C := (B + 2 * |c| * Real.pi) + (B + 2 * |c| * Real.pi) with hC
  have hbound : ∀ᶠ z in (𝒰 : Filter ℂ), |be c P b (N z) - be c P' b' (N' z)| ≤ C := by
    filter_upwards [hu, hu'] with z hz hz'
    exact (abs_sub _ _).trans (add_le_add (be_le hN.rail hb hz) (be_le hN'.rail hb' hz'))
  -- the barrier excludes the bad points and infinity
  have hno : ¬Tendsto (fun z => bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z))
      𝒰 atTop := fun ht => by
    have h2 := (ht.const_mul_atTop hε).eventually_ge_atTop C
    obtain ⟨z, hz1, hz2, hz3⟩ := (h2.and (hbound.and hbad)).exists
    exact hz3 (hz2.trans (hz1.trans (by linarith)))
  have n1 : ∀ x : ℝ, Tendsto N 𝒰 (𝓝 (x : ℂ)) → x ∉ insert (P q).re Bad := fun x hx hm => by
    refine hno (tendsto_atTop_mono' _ ?_ (bars_blow hu (Or.inl ⟨x, hm, hx⟩)))
    filter_upwards [hu'] with z hz
    have := bars_nonneg (insert (P' q).re Bad') hz
    linarith
  have n2 : ∀ x : ℝ, Tendsto N' 𝒰 (𝓝 (x : ℂ)) → x ∉ insert (P' q).re Bad' := fun x hx hm => by
    refine hno (tendsto_atTop_mono' _ ?_ (bars_blow hu' (Or.inl ⟨x, hm, hx⟩)))
    filter_upwards [hu] with z hz
    have := bars_nonneg (insert (P q).re Bad) hz
    linarith
  have hlim : ∃ x : ℝ, Tendsto N 𝒰 (𝓝 (x : ℂ)) := by
    rcases ultra_dich 𝒰 N with h2 | ⟨ζ, h2⟩
    · refine absurd (tendsto_atTop_mono' _ ?_ (bars_blow (B := insert (P q).re Bad) hu
        (Or.inr h2))) hno
      filter_upwards [hu'] with z hz
      have := bars_nonneg (insert (P' q).re Bad') hz
      linarith
    · refine ⟨ζ.re, ?_⟩
      rwa [← hN.ch.lim_real (fun z hz => (hO hz).1) hp hle h2]
  have hlim' : ∃ y : ℝ, Tendsto N' 𝒰 (𝓝 (y : ℂ)) := by
    rcases ultra_dich 𝒰 N' with h2 | ⟨ζ, h2⟩
    · refine absurd (tendsto_atTop_mono' _ ?_ (bars_blow (B := insert (P' q).re Bad') hu'
        (Or.inr h2))) hno
      filter_upwards [hu] with z hz
      have := bars_nonneg (insert (P q).re Bad) hz
      linarith
    · refine ⟨ζ.re, ?_⟩
      rwa [← hN'.ch.lim_real (fun z hz => (hO hz).2) hp' hle h2]
  obtain ⟨x, hx⟩ := hlim
  obtain ⟨y, hy⟩ := hlim'
  have hx1 := n1 x hx
  have hy1 := n2 y hy
  rw [Finset.mem_insert, not_or] at hx1 hy1
  have e1 := (be_lim (c := c) hN.rail hb hx1.2 hx1.1).comp (tendsto_nhdsWithin_iff.2 ⟨hx, hu⟩)
  have e2 := (be_lim (c := c) hN'.rail hb' hy1.2 hy1.1).comp (tendsto_nhdsWithin_iff.2 ⟨hy, hu'⟩)
  have e3 := (e1.sub e2).abs
  rw [hm.bv 𝒰 hle hx hy hx1.2 hy1.2 hx1.1 hy1.1, sub_self, abs_zero] at e3
  obtain ⟨z, hz1, hz2, hz3, hz4⟩ := ((e3.eventually (gt_mem_nhds hη)).and
    (hbad.and (hu.and hu'))).exists
  refine hz2 ((show |be c P b (N z) - be c P' b' (N' z)| ≤ η from le_of_lt hz1).trans ?_)
  have h5 := bars_nonneg (insert (P q).re Bad) hz3
  have h6 := bars_nonneg (insert (P' q).re Bad') hz4
  have : 0 ≤ ε * (bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z)) := by
    positivity
  linarith

end IGBlueprint.Lib.N11_1FinRail
