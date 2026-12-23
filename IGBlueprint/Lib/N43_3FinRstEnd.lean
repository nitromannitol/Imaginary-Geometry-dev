import IGBlueprint.Lib.N43_3FinRstVal
import IGBlueprint.Lib.N29_8FinForce
import IGBlueprint.Lib.N6_3Iso

/-!
# Node 43.3, the restart: the mean in the slit chart

`valueStep`: the mean of the field given the first arc, carried to the slit chart, is the mean of the outgoing steps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin.Cho
open IGBlueprint.Lib.N25_6Fin (Alive)
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N29_8Fin (im_neg_inv compact_low zero_of_limits)

theorem inv_H {w : ℂ} (hw : w ∈ H) : -w⁻¹ ∈ H := by
  have h3 : w ≠ 0 := fun h => by rw [h] at hw; exact absurd (show 0 < (0 : ℂ).im from hw) (by simp)
  show 0 < (-w⁻¹).im
  rw [im_neg_inv]; exact div_pos hw (Complex.normSq_pos.2 h3)

theorem inv_lim : Tendsto (fun y : ℂ => -y⁻¹) (cocompact ℂ ⊓ 𝓟 H) (𝓝[H] ((0 : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (tendsto_inv₀_cobounded (α := ℂ)).neg
    rw [neg_zero, Metric.cobounded_eq_cocompact] at this
    rw [Complex.ofReal_zero]; exact this.mono_left inf_le_left
  · filter_upwards [mem_inf_of_right (mem_principal_self H)] with y hy using inv_H hy

/-- Near `0` the values of `-1/w` are large. -/
theorem inv_top : Tendsto (fun w : ℂ => -w⁻¹) (𝓝[H] ((0 : ℝ) : ℂ)) (cocompact ℂ ⊓ 𝓟 H) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
  · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h2 : Tendsto (fun w : ℂ => ‖w‖⁻¹) (𝓝[H] ((0 : ℝ) : ℂ)) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have := (continuous_norm (E := ℂ)).tendsto ((0 : ℝ) : ℂ)
        rw [Complex.ofReal_zero, norm_zero] at this
        rw [Complex.ofReal_zero]; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        refine norm_pos_iff.2 fun h => ?_
        have h1 : 0 < w.im := hw
        rw [h] at h1; simp at h1
    refine h2.congr fun w => ?_
    rw [norm_neg, norm_inv]
  · filter_upwards [self_mem_nhdsWithin] with w hw using inv_H hw

/-- **A harmonic function with zero values off a finite set** and logarithmic growth at all points of the line and at infinity
vanishes. -/
theorem zero_of_charts {D : ℂ → ℝ} (hD : InnerProductSpace.HarmonicOnNhd D H) {S : Set ℝ} (hS : S.Finite)
    (hl : ∀ x ∉ S, Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0)) (h1 : ∀ (x₀ : ℝ) (r : ℝ), 0 < r → chartBound (fun w => D ((x₀ : ℂ) + w)) r)
    (h2 : ∃ r > 0, chartBound (fun w => D (-w⁻¹)) r) : ∀ y ∈ H, D y = 0 := by
  refine zero_of_limits hD (fun x₀ => ?_) ?_
  · obtain ⟨r, hr, hfr⟩ : ∃ r > 0, ∀ x ∈ Ioo (-r) r, x ≠ 0 → x₀ + x ∉ S := by
      have h3 : (S \ {x₀})ᶜ ∈ 𝓝 x₀ := ((hS.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds (by simp)
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 h3
      refine ⟨r, hr, fun x hx hx0 hmem => hsub (a := x₀ + x) ?_ ⟨hmem, by simpa using hx0⟩⟩
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]; exact ⟨hx.1, hx.2⟩
    have hsh : ∀ x : ℝ, Tendsto (fun w : ℂ => (x₀ : ℂ) + w) (𝓝[H] (x : ℂ)) (𝓝[H] ((x₀ + x : ℝ) : ℂ)) := fun x => by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [Complex.ofReal_add]
        exact ((continuous_const.add continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have : 0 < w.im := hw
        show 0 < ((x₀ : ℂ) + w).im
        simpa using this
    have hharm' : Harmonic (halfDisk r) (fun w => D ((x₀ : ℂ) + w)) := fun w hw => by
      have hwH' : (x₀ : ℂ) + w ∈ H := by
        have : 0 < w.im := hw.1
        show 0 < ((x₀ : ℂ) + w).im; simpa using this
      exact N4_1.harmonicAt_comp (hD _ hwH') (analyticAt_const.add analyticAt_id)
    have h3 := (N26_2.removable_access r hr _ hharm' (h1 x₀ r hr) 0 ⟨by linarith, hr⟩ fun x hx hx0 =>
      (hl (x₀ + x) (hfr x hx hx0)).comp (hsh x)).1
    have h4 : Tendsto (fun y : ℂ => y - x₀) (𝓝[H] (x₀ : ℂ)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun y : ℂ => y - x₀) (𝓝 (x₀ : ℂ)) (𝓝 ((x₀ : ℂ) - x₀)) :=
          (continuous_id.sub (continuous_const (y := (x₀ : ℂ)))).tendsto (x₀ : ℂ)
        rw [sub_self] at this
        rw [Complex.ofReal_zero]; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have : 0 < y.im := hy
        show 0 < (y - (x₀ : ℂ)).im
        simpa using this
    refine (h3.comp h4).congr fun y => ?_
    simp only [Function.comp_apply, add_sub_cancel]
  · obtain ⟨r₀, hr₀, hb⟩ := h2
    obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ x ∈ S, |x| ≤ R₁ := by obtain ⟨R₁, h⟩ := hS.isBounded.exists_norm_le; exact ⟨R₁, h⟩
    set r : ℝ := min r₀ (|R₁| + 1)⁻¹ with hr
    have hr0 : 0 < r := by positivity
    have hbd : chartBound (fun w => D (-w⁻¹)) r := fun u hu => hb u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
    have hmne : ∀ w ∈ H, w ≠ 0 := fun w hw h => by
      rw [h] at hw; exact absurd (show 0 < (0 : ℂ).im from hw) (by simp)
    have hharm' : Harmonic (halfDisk r) (fun w => D (-w⁻¹)) := fun w hw =>
      N4_1.harmonicAt_comp (f := fun w : ℂ => -w⁻¹) (hD _ (inv_H hw.1)) (analyticAt_id.inv (hmne w hw.1)).neg
    have h3 := (N26_2.removable_access r hr0 _ hharm' hbd 0 ⟨by linarith, hr0⟩ fun x hx hx0 => by
      have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
      have h5 : -x⁻¹ ∉ S := fun h => by
        have h6 := hR₁ _ h
        rw [abs_neg, abs_inv] at h6
        have h7 : |x| < (|R₁| + 1)⁻¹ := (abs_lt.2 hx).trans_le (min_le_right _ _)
        have h8 := (lt_inv_comm₀ (abs_pos.2 hx0) (by positivity)).1 h7
        linarith [le_abs_self R₁]
      refine (hl (-x⁻¹) h5).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h7 : Tendsto (fun w : ℂ => -w⁻¹) (𝓝 (x : ℂ)) (𝓝 (-(x : ℂ)⁻¹)) := (tendsto_inv₀ hxc).neg
        have h8 : -(x : ℂ)⁻¹ = ((-x⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [h8] at h7
        exact h7.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using inv_H hw).1
    refine (h3.comp inv_lim).congr fun y => ?_
    simp only [Function.comp_apply, inv_neg, inv_inv, neg_neg]

/-- A chart of the half-plane at the line, followed by a conformal map. -/
theorem bank_comp {F : ℂ → ℂ} {U : Set ℂ} (hF : IsConformalBijection F H U) {r : ℝ} (hr : 0 < r)
    {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (halfDisk r)) (hi : InjOn g (halfDisk r)) (hm : MapsTo g (halfDisk r) H)
    (hp : ∀ x ∈ Ioo (-r) r, ∀ L ⊆ H, IsCompact L → ∀ᶠ w in 𝓝[halfDisk r] (x : ℂ), g w ∉ L) : bankChart U r (F ∘ g) := by
  refine ⟨hr, hF.1.comp hd hm, fun u hu v hv h => hi hu hv (hF.2.injOn (hm hu) (hm hv) h), fun u hu => hF.2.mapsTo (hm hu),
    fun x hx L hL hLc => ?_⟩
  have hinv := (InteractingSLE.isConformalBijection_invFunOn H_open hF).1.continuousOn
  have h1 : IsCompact (Function.invFunOn F H '' L) := hLc.image_of_continuousOn (hinv.mono hL)
  filter_upwards [hp x hx _ (by rintro _ ⟨v, hv, rfl⟩; exact Function.invFunOn_mem (hF.2.surjOn (hL hv))) h1,
    self_mem_nhdsWithin] with w hw hwr hwL
  exact hw ⟨_, hwL, hF.2.injOn.leftInvOn_invFunOn (hm hwr)⟩

theorem bank_add {F : ℂ → ℂ} {U : Set ℂ} (hF : IsConformalBijection F H U) (y₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    bankChart U r (F ∘ fun w => (y₀ : ℂ) + w) := by
  refine bank_comp hF hr (by fun_prop) (fun u _ v _ h => add_left_cancel h) (fun w hw => ?_) fun x hx L hL hLc => ?_
  · show 0 < ((y₀ : ℂ) + w).im
    have : 0 < w.im := hw.1
    simpa using this
  · obtain ⟨ε, hε, R, h⟩ := compact_low hL hLc
    have h1 : ∀ᶠ w in 𝓝 (x : ℂ), w.im < ε :=
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by show (x : ℂ).im < ε; simpa using hε)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with w hw hwL
    have := (h _ hwL).1
    simp at this; linarith

theorem bank_neg {F : ℂ → ℂ} {U : Set ℂ} (hF : IsConformalBijection F H U) {r : ℝ} (hr : 0 < r) :
    bankChart U r (F ∘ fun w => -w⁻¹) := by
  have h0 : ∀ w ∈ halfDisk r, w ≠ 0 := fun w hw h => by
    have : 0 < w.im := hw.1
    rw [h] at this; simp at this
  refine bank_comp hF hr (fun w hw => ((differentiableAt_id.inv (h0 w hw)).neg).differentiableWithinAt)
    (fun u _ v _ h => inv_injective (neg_injective h)) (fun w hw => inv_H hw.1) fun x hx L hL hLc => ?_
  by_cases hx0 : x = 0
  · subst hx0
    exact ((tendsto_inf.1 inv_top).1.mono_left (nhdsWithin_mono _ inter_subset_left)).eventually hLc.compl_mem_cocompact
  · have h1 : Tendsto (fun w : ℂ => -w⁻¹) (𝓝 (x : ℂ)) (𝓝 (-(x : ℂ)⁻¹)) := (tendsto_inv₀ (Complex.ofReal_ne_zero.2 hx0)).neg
    have h2 : -(x : ℂ)⁻¹ ∉ L := fun h => by
      have h3 : 0 < (-(x : ℂ)⁻¹).im := hL h
      rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_im] at h3; exact lt_irrefl _ h3
    exact (h1.mono_left nhdsWithin_le_nhds).eventually (hLc.isClosed.isOpen_compl.mem_nhds h2)

/-- The map of the slit chart in the plane. -/
theorem invM_eq (l : ArmSlit) {v : ℂ} (hv : v ∈ H) : localCoord l.invM v = l.opening + (l.q - v)⁻¹ := by
  have h1 : v - l.q ≠ 0 := fun h => by
    have h2 : 0 < v.im := hv
    rw [sub_eq_zero.1 h] at h2; simp at h2
  show value (translate l.opening (exchange (translate (-(l.q : ℂ)) (pt v)))) = _
  have h2 : translate (-(l.q : ℂ)) (pt v) = pt (v - l.q) := by show pt (v + -(l.q : ℂ)) = _; rw [sub_eq_add_neg]
  have h3 : exchange (pt (v - l.q)) = pt (-(v - l.q)⁻¹) := by
    exact N6_3.exchange_pt h1
  rw [h2, h3]
  show -(v - l.q)⁻¹ + (l.opening : ℂ) = _
  rw [← neg_sub (l.q : ℂ) v, inv_neg]; ring

theorem invM_H (l : ArmSlit) {v : ℂ} (hv : v ∈ H) : localCoord l.invM v ∈ H := by
  rw [invM_eq l hv]
  have h1 : 0 < v.im := hv
  show 0 < (l.opening + (l.q - v)⁻¹ : ℂ).im
  have h2 : (l.q : ℂ) - v ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; linarith
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.inv_im]
  exact div_pos (by simpa using h1) (Complex.normSq_pos.2 h2)

/-! ### The identity -/

variable {a : ArmInput} {l : ArmSlit} {m : ℂ → ℝ}

theorem slit_conf (h : Arc a) (hl : l.valid a) : IsConformalBijection (localCoord l.f) H (H \ a.first.finiteTrace) := by
  obtain ⟨Φ, τ', P, hf⟩ := pln_of_valid h hl
  have hF : EqOn (localCoord l.f) Φ H := fun y hy => by
    show value (l.f (pt y)) = _
    rw [hf y (le_of_lt (show 0 < y.im from hy))]; rfl
  exact ⟨P.conf.1.congr hF, (hF.bijOn_iff).2 P.conf.2⟩

/-- The chart `M` in the plane. -/
def MC (l : ArmSlit) (y : ℂ) : ℂ := l.q - (y - l.opening)⁻¹

theorem sub_ne {o : ℝ} {y : ℂ} (hy : y ∈ H) : y - o ≠ 0 := fun h => by
  have h1 : 0 < y.im := hy
  rw [sub_eq_zero.1 h] at h1; simp at h1

theorem MC_H {y : ℂ} (hy : y ∈ H) : MC l y ∈ H := by
  have h1 : 0 < y.im := hy
  show 0 < ((l.q : ℂ) - (y - l.opening)⁻¹).im
  rw [Complex.sub_im, Complex.ofReal_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
  exact div_pos (by simpa using h1) (Complex.normSq_pos.2 (sub_ne hy))

/-- The difference of the two means, on the half-plane of the slit map. -/
def dif (l : ArmSlit) (a : ArmInput) (m : ℂ → ℝ) (y : ℂ) : ℝ :=
  m (localCoord l.f y) + π / 2 * chi a.k - chi a.k * l.arg y - 2 * chi a.k * (y - l.opening).arg - (l.steps a).mean (MC l y)

theorem dif_eq {v : ℂ} (hv : v ∈ H) : pulled l a.k m v - (l.steps a).mean v = dif l a m (localCoord l.invM v) := by
  have hN := invM_eq l hv
  have h1 : 0 < v.im := hv
  have h2 : localCoord l.invM v - l.opening = (l.q - v)⁻¹ := by rw [hN]; ring
  have h3 : MC l (localCoord l.invM v) = v := by unfold MC; rw [h2, inv_inv]; ring
  have h4 : ((l.q : ℂ) - v).arg ≠ π := fun h => by
    have := (Complex.arg_eq_pi_iff.1 h).2
    simp at this; linarith
  unfold pulled dif
  rw [h3, h2, Complex.arg_inv, ite_eq_right h4]; ring

theorem dif_harm (h : Arc a) (hl : l.valid a) (hs : (l.steps a).valid) (hm : Harmonic (H \ a.first.finiteTrace) m) :
    InnerProductSpace.HarmonicOnNhd (dif l a m) H := by
  have hF := slit_conf h hl
  have h1 : InnerProductSpace.HarmonicOnNhd (fun y => m (localCoord l.f y)) H := fun y hy =>
    N4_1.harmonicAt_comp (hm _ (hF.2.mapsTo hy)) (hF.1.analyticAt (H_open.mem_nhds hy))
  have h2 : InnerProductSpace.HarmonicOnNhd l.arg H := lift_harm hF.1 hl.2.2.2.1
  have h3 : InnerProductSpace.HarmonicOnNhd (fun y : ℂ => (y - l.opening).arg) H := fun y hy => by
    have h4 : AnalyticAt ℂ (fun y : ℂ => Complex.log (y - l.opening)) y :=
      (analyticAt_id.sub analyticAt_const).clog (Or.inr (by
        have : 0 < y.im := hy
        simpa using this.ne'))
    have h5 := h4.harmonicAt_im
    simp only [Complex.log_im] at h5
    exact h5
  have h4 : InnerProductSpace.HarmonicOnNhd (fun y => (l.steps a).mean (MC l y)) H := fun y hy =>
    N4_1.harmonicAt_comp ((N25_6Fin.mean_spec hs).1 _ (MC_H hy))
      (analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).inv (sub_ne hy)))
  exact (((h1.add (InnerProductSpace.harmonicOnNhd_const _)).sub (h2.const_smul (c := chi a.k))).sub
    (h3.const_smul (c := 2 * chi a.k))).sub h4

/-- The growth of the difference in a chart. -/
theorem dif_grow (hs : (l.steps a).valid) {g : ℂ → ℂ} {r : ℝ} (hg : MapsTo g (halfDisk r) H)
    (h1 : chartBound (m ∘ (localCoord l.f ∘ g)) r)
    (h2 : ∃ C : ℝ, 0 < C ∧ ∀ w ∈ halfDisk r, |l.arg (g w)| ≤ C * (1 + max 0 (-Real.log w.im))) :
    chartBound (fun w => dif l a m (g w)) r := by
  intro u hu
  obtain ⟨C, hC, hCb⟩ := h1 u hu
  obtain ⟨C', hC', hCb'⟩ := h2
  obtain ⟨Cs, hCs⟩ := (N25_6Fin.mean_spec hs).2.1
  refine ⟨C + |π / 2 * chi a.k| + |chi a.k| * C' + |2 * chi a.k| * π + |Cs|, by positivity, fun w hw => ?_⟩
  have hwr : w ∈ halfDisk r := ⟨hw.1, ball_subset_ball hu.2.le hw.2⟩
  have e1 : |m (localCoord l.f (g w))| ≤ C * (1 + max 0 (-Real.log w.im)) := hCb w hw
  have e2 := hCb' w hwr
  have e3 := (hCs _ (MC_H (l := l) (hg hwr))).trans (le_abs_self _)
  have e4 := Complex.abs_arg_le_pi (g w - l.opening)
  set M := 1 + max 0 (-Real.log w.im) with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith [le_max_left 0 (-Real.log w.im)]
  have e5 : |chi a.k * l.arg (g w)| ≤ |chi a.k| * (C' * M) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
  have e6 : |2 * chi a.k * (g w - l.opening).arg| ≤ |2 * chi a.k| * π := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e4 (abs_nonneg _)
  have e7 : |π / 2 * chi a.k| ≤ |π / 2 * chi a.k| * M := le_mul_of_one_le_right (abs_nonneg _) hM1
  have e8 : |2 * chi a.k| * π ≤ |2 * chi a.k| * π * M := le_mul_of_one_le_right (by positivity) hM1
  have e9 : |Cs| ≤ |Cs| * M := le_mul_of_one_le_right (abs_nonneg _) hM1
  show |dif l a m (g w)| ≤ _
  unfold dif
  have f1 := abs_sub (m (localCoord l.f (g w)) + π / 2 * chi a.k - chi a.k * l.arg (g w) - 2 * chi a.k * (g w - l.opening).arg)
    ((l.steps a).mean (MC l (g w)))
  have f2 := abs_sub (m (localCoord l.f (g w)) + π / 2 * chi a.k - chi a.k * l.arg (g w)) (2 * chi a.k * (g w - l.opening).arg)
  have f3 := abs_sub (m (localCoord l.f (g w)) + π / 2 * chi a.k) (chi a.k * l.arg (g w))
  have f4 := abs_add_le (m (localCoord l.f (g w))) (π / 2 * chi a.k)
  linarith

/-- **The mean in the slit chart** is the mean of the outgoing steps. -/
theorem valueStep : ValueStep := by
  intro a l m hK hw h hneg hl hs hg hr hP v hv
  have hF := slit_conf h hl
  refine sub_eq_zero.1 ((dif_eq hv).trans (zero_of_charts (dif_harm h hl hs hP.harm) (S := l.M ⁻¹' (l.switches a : Set ℝ)) ?_ ?_ ?_ ?_ _
    (invM_H l hv)))
  · refine (Finset.finite_toSet _).preimage fun x _ y _ hxy => ?_
    have h1 : pre l (l.M x) = pre l (l.M y) := congrArg (pre l) hxy
    rwa [pre_M, pre_M] at h1
  · intro t ht
    have ht' : l.M t ∉ l.switches a := ht
    have h1 := arc_lim hK hw h hneg hl hg hr hP ht'
    have hto : t ≠ l.opening := fun h => (switch_marks l a ht').2.2.2 (by rw [h]; unfold ArmSlit.M; simp)
    have h2 : Tendsto (MC l) (𝓝[H] (t : ℂ)) (𝓝[H] ((l.M t : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : (t : ℂ) - l.opening ≠ 0 := by exact_mod_cast sub_ne_zero.2 hto
        have h4 : ((l.M t : ℝ) : ℂ) = MC l t := by unfold ArmSlit.M MC; push_cast; rfl
        rw [h4]
        exact (tendsto_const_nhds.sub (((continuous_id.sub continuous_const).tendsto (t : ℂ)).inv₀ h3)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy using MC_H hy
    have h3 := h1.sub (((N25_6Fin.mean_spec hs).2.2 (l.M t) ht).comp h2)
    rw [sub_self] at h3
    exact h3
  · intro x₀ r hr0
    have hm : MapsTo (fun w : ℂ => (x₀ : ℂ) + w) (halfDisk r) H := fun w hw => by
      have : 0 < w.im := hw.1
      show 0 < ((x₀ : ℂ) + w).im
      simpa using this
    refine dif_grow hs hm (hP.grow _ r (bank_add hF x₀ hr0)) ?_
    obtain ⟨C, hC, h1⟩ := arg_log hF.1 hF.2.injOn hl.2.2.2.1 (|x₀| + r)
    refine ⟨C, hC, fun w hw => ?_⟩
    have h2 := h1 _ (hm hw) ((norm_add_le _ _).trans (by
      have hwn : ‖w‖ < r := by have := hw.2; rwa [mem_ball_zero_iff] at this
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith))
    simpa using h2
  · obtain ⟨r, hr0, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((hl.2.2.2.2.1.comp inv_top).eventually (ball_mem_nhds 0 one_pos))
    refine ⟨r, hr0, dif_grow hs (g := fun w => -w⁻¹) (fun w hw => inv_H hw.1) (hP.grow _ r (bank_neg hF hr0)) ⟨1, one_pos, fun w hw => ?_⟩⟩
    have h2 : l.arg (-w⁻¹) ∈ ball (0 : ℝ) 1 := h1 ⟨by rw [Complex.ofReal_zero]; exact hw.2, hw.1⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at h2
    show |l.arg (-w⁻¹)| ≤ _
    linarith [le_max_left 0 (-Real.log w.im)]

end IGBlueprint.Lib.N43_3Fin.Rst
