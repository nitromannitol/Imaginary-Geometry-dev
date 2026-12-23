import IGBlueprint.Lib.N81_2FinGmkD
import IGBlueprint.Lib.N81_2FinGmkE

/-!
# `EdgeOnce`: on each half of the inner edge of the grown cut no point of the old strip is read twice

Paper proof. Let `y < y'` on one half with the same limit `z`. A half ellipse `γ` in the grown strip from `iy` to `iy'`
is carried by `Φ` to a loop through `z`, with an outer side `O` (the one with the point at infinity) and an inner side `U`.
The points outside the ellipse have unbounded connected image, so they go to `O`; hence exactly the points inside the
ellipse go to `U`. `Φ` is not constant on `(y, y')`, so some limit `x ≠ z` there lies in `U`. `x` is on the base or on
the line; the base without `z` runs to infinity, so `x = a t` on the line, `z = a t_z` with `t_z < t`, and the line after
`t_z` lies in `U`, with its tip. But the tip is the limit at the driver, which is not inside `(y, y')`; so the driver is `y`
or `y'`, and the tip is `z`.
Taken over from the other group (`OP81_2_GrownMark`, 81.2), texts and names unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.GrownStub

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N4_3Rep IGBlueprint.QGrown IGBlueprint.Lib
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

local notation "𝕀" => unitInterval

/-- A loop in the sphere given on `[0, 1]` has two sides (proof of group L, `N77_4FinTipCrs.loop_jordan`). -/
theorem loop_jordan {u : ℝ → Sph} (hu : ContinuousOn u (Icc 0 1)) (hi : InjOn u (Ico 0 1)) (h01 : u 0 = u 1)
    {z : Sph} (hz : z ∉ u '' Icc 0 1) :
    ∃ A B : Set Sph, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ (u '' Icc 0 1)ᶜ = A ∪ B ∧
      u '' Icc 0 1 ⊆ closure A ∧ u '' Icc 0 1 ⊆ closure B := by
  obtain ⟨h, hh⟩ := SectorSeparation.exists_homeo_pole z
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, h (u s) ≠ pole := fun s hs he =>
    hz ⟨s, hs, h.injective (he.trans hh.symm)⟩
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, pt (value (h (u s))) = h (u s) := fun s hs =>
    SectorSeparation.pt_value_of_ne (hne s hs)
  have hJ : LQGMetric.JordanMap.IsJordanCurve ((fun s => value (h (u s))) '' Icc 0 1) := by
    refine N74_1Jordan.jordan_of_loop (fun s hs => ?_) (fun s hs t ht e => hi hs ht (h.injective ?_))
      (by simp only [h01])
    · have h1 : ContinuousAt value (h (u s)) := by
        rw [← hv s hs]; exact N1_1.continuousAt_value _
      exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun s => h (u s)) h1
        (h.continuous.comp_continuousOn hu s hs)
    · rw [← hv s ⟨hs.1, hs.2.le⟩, ← hv t ⟨ht.1, ht.2.le⟩]; exact congrArg pt e
  obtain ⟨γ, hγc, hγi, hγ⟩ := hJ
  have e : (fun w => h.symm (pt (γ w))) '' Metric.sphere (0 : ℂ) 1 = u '' Icc 0 1 := by
    rw [← image_image (fun x => h.symm (pt x)) γ, hγ, image_image]
    exact image_congr fun s hs => by rw [hv s hs, h.symm_apply_apply]
  have := SectorSeparation.sph_jordan (γ := fun w => h.symm (pt (γ w)))
    ((h.symm.continuous.comp OnePoint.continuous_coe).comp_continuousOn hγc)
    (fun x hx y hy hxy => hγi hx hy (OnePoint.coe_injective (h.symm.injective hxy))) (z := z) (by rwa [e])
  rwa [e] at this

/-- An unbounded set of the plane has the point at infinity in its closure. -/
lemma pole_mem_closure {C : Set ℂ} (h : ∀ M : ℝ, ∃ w ∈ C, M < ‖w‖) : pole ∈ closure (pt '' C) := by
  refine mem_closure_iff.2 fun V hV hpV => ?_
  have h1 := (OnePoint.isOpen_def.1 hV).1 hpV
  obtain ⟨M, hM⟩ := h1.isBounded.exists_norm_le
  obtain ⟨w, hw, hMw⟩ := h M
  refine ⟨pt w, ?_, w, hw, rfl⟩
  by_contra hc
  exact absurd (hM w hc) (not_le.2 hMw)

/-- A point of the imaginary axis other than `z` is joined to infinity on the axis without meeting `z`. -/
lemma axis_ray {p z : ℂ} (hp : p.re = 0) (hz : p ≠ z) : ∃ C : Set ℂ, IsPreconnected C ∧ p ∈ C ∧
    (∀ w ∈ C, w.re = 0 ∧ w ≠ z) ∧ ∀ M : ℝ, ∃ w ∈ C, M < ‖w‖ := by
  obtain ⟨σ, hσ, hav⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t : ℝ, 0 ≤ t → p + ((σ * t : ℝ) : ℂ) * Complex.I ≠ z := by
    by_cases h : z.re = 0 ∧ p.im < z.im
    · refine ⟨-1, Or.inr rfl, fun t ht e => ?_⟩
      have h1 := congrArg Complex.im e
      simp at h1
      linarith [h.2]
    · refine ⟨1, Or.inl rfl, fun t ht e => ?_⟩
      have h1 := congrArg Complex.im e
      have h2 := congrArg Complex.re e
      simp at h1 h2
      have h3 : z.re = 0 := by rw [← h2, hp]
      have h4 : ¬ p.im < z.im := fun hc => h ⟨h3, hc⟩
      have ht0 : t = 0 := by linarith [not_lt.1 h4]
      exact hz (Complex.ext (h2) (by linarith))
  refine ⟨(fun t : ℝ => p + ((σ * t : ℝ) : ℂ) * Complex.I) '' Ici 0, ?_, ⟨0, self_mem_Ici, by simp⟩, ?_, ?_⟩
  · exact isPreconnected_Ici.image _ (by fun_prop)
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨by simp [hp], hav t ht⟩
  · intro M
    set t : ℝ := |M| + |p.im| + 1 with ht
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    refine ⟨_, ⟨t, ht0, rfl⟩, ?_⟩
    have h1 : (p + ((σ * t : ℝ) : ℂ) * Complex.I).im = p.im + σ * t := by simp
    have h2 := Complex.abs_im_le_norm (p + ((σ * t : ℝ) : ℂ) * Complex.I)
    rw [h1] at h2
    have h3 : |M| + 1 ≤ |p.im + σ * t| := by
      rcases hσ with rfl | rfl
      · rw [one_mul]
        refine le_trans ?_ (le_abs_self _)
        linarith [neg_abs_le p.im]
      · rw [neg_one_mul]
        refine le_trans ?_ (neg_le_abs _)
        linarith [le_abs_self p.im]
    linarith [le_abs_self M]

lemma nebot_edge {s : ℝ} (hs : 0 < s) (η : ℝ) : (𝓝[{w : ℂ | w.re ∈ Ioo 0 s}] ((η : ℂ) * Complex.I)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [closure_strip s hs]
  show ((η : ℂ) * Complex.I).re ∈ Icc 0 s
  simp [hs.le]

/-- The core of `EdgeOnce`. `a` is the line up to time `T`, `d` the height of the grown edge where the tip is read. -/
theorem edge_core {s : ℝ} (hs : 0 < s) (Φ : ℂ → ℂ) (a : ℝ → ℂ) (T d y y' : ℝ) (z : ℂ)
    (hdiff : DifferentiableOn ℂ Φ {w : ℂ | w.re ∈ Ioo 0 s}) (hinj : InjOn Φ {w : ℂ | w.re ∈ Ioo 0 s})
    (hre : ∀ w : ℂ, w.re ∈ Ioo 0 s → 0 < (Φ w).re)
    (hturn : ∀ w : ℂ, w.re ∈ Ioo 0 s → Φ (w + fullTurn * Complex.I) = Φ w + fullTurn * Complex.I)
    (ha : ContinuousOn a (Icc 0 T)) (hai : InjOn a (Icc 0 T)) (ha0 : (a 0).re = 0)
    (hmiss : ∀ t ∈ Icc (0 : ℝ) T, ∀ w : ℂ, w.re ∈ Ioo 0 s → Φ w ≠ a t)
    (hyy : y < y') (hz : Tendsto Φ (𝓝[{w : ℂ | w.re ∈ Ioo 0 s}] ((y : ℂ) * Complex.I)) (𝓝 z))
    (hz' : Tendsto Φ (𝓝[{w : ℂ | w.re ∈ Ioo 0 s}] ((y' : ℂ) * Complex.I)) (𝓝 z))
    (hlim : ∀ η ∈ Icc y y', ∃ x, Tendsto Φ (𝓝[{w : ℂ | w.re ∈ Ioo 0 s}] ((η : ℂ) * Complex.I)) (𝓝 x) ∧
      (x.re = 0 ∨ x ∈ a '' Icc 0 T))
    (htip : Tendsto Φ (𝓝[{w : ℂ | w.re ∈ Ioo 0 s}] ((d : ℂ) * Complex.I)) (𝓝 (a T)))
    (hd : d ≤ y ∨ y' ≤ d) : False := by
  set S : Set ℂ := {w : ℂ | w.re ∈ Ioo 0 s} with hS
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hSc : IsPreconnected S := ((convex_Ioo (0 : ℝ) s).linear_preimage Complex.reLm).isPreconnected
  have hne : ∀ η : ℝ, (𝓝[S] ((η : ℂ) * Complex.I)).NeBot := fun η => nebot_edge hs η
  -- a limit value on the edge is not read in the strip
  have hnr : ∀ x : ℂ, (x.re = 0 ∨ x ∈ a '' Icc 0 T) → ∀ w ∈ S, Φ w ≠ x := by
    rintro x (h | ⟨t, ht, rfl⟩) w hw e
    · have h1 := hre w hw
      rw [e, h] at h1
      exact lt_irrefl _ h1
    · exact hmiss t ht w hw e
  have hzon : z.re = 0 ∨ z ∈ a '' Icc 0 T := by
    obtain ⟨x, hx, h⟩ := hlim y (left_mem_Icc.2 hyy.le)
    haveI := hne y
    rwa [tendsto_nhds_unique hz hx]
  have hzm : ∀ w ∈ S, Φ w ≠ z := hnr z hzon
  -- the half ellipse
  set μ : ℝ := (y + y') / 2 with hμ
  set h : ℝ := (y' - y) / 2 with hh
  set δ : ℝ := s / 2 with hδ
  have hh0 : 0 < h := by rw [hh]; linarith
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set Q : ℂ → ℝ := fun w => (w.re / δ) ^ 2 + ((w.im - μ) / h) ^ 2 with hQ
  have hQc : Continuous Q :=
    ((Complex.continuous_re.div_const _).pow 2).add (((Complex.continuous_im.sub continuous_const).div_const _).pow 2)
  set D : Set ℂ := {w | 0 < w.re ∧ Q w < 1} with hD
  set E : Set ℂ := {w | w ∈ S ∧ 1 < Q w} with hE
  have hfar : ∀ w : ℂ, δ < w.re → 1 < Q w := by
    intro w hw
    have h1 : 1 < w.re / δ := (one_lt_div hδ0).2 hw
    have h2 : 1 < (w.re / δ) ^ 2 := one_lt_pow₀ h1 two_ne_zero
    show 1 < (w.re / δ) ^ 2 + ((w.im - μ) / h) ^ 2
    linarith [sq_nonneg ((w.im - μ) / h)]
  have hDS : D ⊆ S := by
    intro w hw
    refine ⟨hw.1, ?_⟩
    by_contra hc
    exact lt_asymm hw.2 (hfar w (by rw [hδ]; linarith [not_lt.1 hc]))
  set γ : ℝ → ℂ := fun t => ⟨δ * Real.sin (π * t), μ - h * Real.cos (π * t)⟩ with hγ
  have hγc : Continuous γ := by
    have e : γ = fun t : ℝ => ((δ * Real.sin (π * t) : ℝ) : ℂ) + ((μ - h * Real.cos (π * t) : ℝ) : ℂ) * Complex.I :=
      funext fun t => Complex.mk_eq_add_mul_I _ _
    rw [e]
    fun_prop
  have hγ0 : γ 0 = (y : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hγ]
    · simp [hγ, hμ, hh]; ring
  have hγ1 : γ 1 = (y' : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hγ]
    · simp [hγ, hμ, hh]; ring
  have hsin : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (π * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
  have hγS : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ S := by
    intro t ht
    refine ⟨mul_pos hδ0 (hsin t ht), ?_⟩
    have h1 : δ * Real.sin (π * t) ≤ δ := mul_le_of_le_one_right hδ0.le (Real.sin_le_one _)
    show δ * Real.sin (π * t) < s
    rw [hδ] at h1 ⊢; linarith
  have hγQ : ∀ t : ℝ, Q (γ t) = 1 := by
    intro t
    show (δ * Real.sin (π * t) / δ) ^ 2 + ((μ - h * Real.cos (π * t) - μ) / h) ^ 2 = 1
    have e1 : δ * Real.sin (π * t) / δ = Real.sin (π * t) := by field_simp
    have e2 : (μ - h * Real.cos (π * t) - μ) / h = -Real.cos (π * t) := by field_simp; ring
    rw [e1, e2, neg_sq, Real.sin_sq_add_cos_sq]
  have hγi : InjOn γ (Icc 0 1) := by
    intro p hp r hr e
    have h1 : μ - h * Real.cos (π * p) = μ - h * Real.cos (π * r) := congrArg Complex.im e
    have h2 : Real.cos (π * p) = Real.cos (π * r) := mul_left_cancel₀ hh0.ne' (by linarith)
    have hm : ∀ x ∈ Icc (0 : ℝ) 1, π * x ∈ Icc 0 π := fun x hx =>
      ⟨mul_nonneg Real.pi_pos.le hx.1, mul_le_of_le_one_right Real.pi_pos.le hx.2⟩
    exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (hm p hp) (hm r hr) h2)
  have hγsurj : ∀ w ∈ S, Q w = 1 → ∃ t ∈ Ioo (0 : ℝ) 1, γ t = w := by
    intro w hw hq
    have hq' : (w.re / δ) ^ 2 + ((w.im - μ) / h) ^ 2 = 1 := hq
    have hx : 0 < w.re / δ := div_pos hw.1 hδ0
    set c : ℝ := -((w.im - μ) / h) with hc
    have hc2 : c ^ 2 < 1 := by
      have : 0 < (w.re / δ) ^ 2 := pow_pos hx 2
      rw [hc, neg_sq]; linarith
    have hc1 : -1 < c ∧ c < 1 := by
      have h1 : |c| < 1 := by
        rwa [← one_pow 2, sq_lt_sq, abs_one] at hc2
      exact abs_lt.1 h1
    set θ : ℝ := Real.arccos c with hθ
    have hθ0 : 0 < θ := Real.arccos_pos.2 hc1.2
    have hθπ : θ < π := by
      refine lt_of_le_of_ne (Real.arccos_le_pi _) fun e => ?_
      exact absurd (Real.arccos_eq_pi.1 e) (not_le.2 hc1.1)
    have hcos : Real.cos θ = c := Real.cos_arccos hc1.1.le hc1.2.le
    have hsinθ : Real.sin θ = w.re / δ := by
      rw [hθ, Real.sin_arccos]
      have : 1 - c ^ 2 = (w.re / δ) ^ 2 := by rw [hc, neg_sq]; linarith
      rw [this, Real.sqrt_sq hx.le]
    refine ⟨θ / π, ⟨div_pos hθ0 Real.pi_pos, (div_lt_one Real.pi_pos).2 hθπ⟩, ?_⟩
    have e : π * (θ / π) = θ := mul_div_cancel₀ _ Real.pi_ne_zero
    apply Complex.ext
    · show δ * Real.sin (π * (θ / π)) = w.re
      rw [e, hsinθ, mul_div_cancel₀ _ hδ0.ne']
    · show μ - h * Real.cos (π * (θ / π)) = w.im
      rw [e, hcos, hc]
      field_simp
      ring
  -- the loop
  set v : ℝ → ℂ := fun t => if t ∈ Ioo (0 : ℝ) 1 then Φ (γ t) else z with hv
  set u : ℝ → Sph := fun t => pt (v t) with hu
  have hvin : ∀ t ∈ Ioo (0 : ℝ) 1, v t = Φ (γ t) := fun t ht => if_pos ht
  have hvout : ∀ t ∉ Ioo (0 : ℝ) 1, v t = z := fun t ht => if_neg ht
  have hγT : ∀ e : ℝ, γ e = (e * (y' - y) + y : ℝ) * Complex.I → Tendsto Φ (𝓝[S] (γ e)) (𝓝 z) →
      Tendsto v (𝓝[Ioo (0 : ℝ) 1] e) (𝓝 z) := by
    intro e _ hl
    have h1 : Tendsto γ (𝓝[Ioo (0 : ℝ) 1] e) (𝓝[S] (γ e)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hγc.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall hγS⟩
    exact (hl.comp h1).congr' (eventually_nhdsWithin_of_forall fun t ht => (hvin t ht).symm)
  have hvc : ContinuousOn v (Icc 0 1) := by
    intro t ht
    by_cases hti : t ∈ Ioo (0 : ℝ) 1
    · have h1 : ContinuousAt (fun r => Φ (γ r)) t :=
        (hdiff.continuousOn.continuousAt (hSo.mem_nhds (hγS t hti))).comp hγc.continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [isOpen_Ioo.mem_nhds hti] with r hr
      exact (hvin r hr).symm
    · have hend : ∀ e : ℝ, (e = 0 ∨ e = 1) → Tendsto v (𝓝[Ioo (0 : ℝ) 1] e) (𝓝 z) →
          ContinuousWithinAt v (Icc 0 1) e := by
        intro e he hl
        have h0 : v e = z := hvout e (by rcases he with rfl | rfl <;> simp)
        have h1 : ContinuousWithinAt v (insert e (Ioo (0 : ℝ) 1)) e := by
          rw [continuousWithinAt_insert_self]
          show Tendsto v _ (𝓝 (v e))
          rw [h0]; exact hl
        refine h1.mono_of_mem_nhdsWithin ?_
        rcases he with rfl | rfl
        · refine mem_nhdsWithin.2 ⟨Iio (1 / 2), isOpen_Iio, by norm_num, fun r hr => ?_⟩
          rcases hr.2.1.lt_or_eq with h | h
          · exact Or.inr ⟨h, lt_trans hr.1 (by norm_num)⟩
          · exact Or.inl h.symm
        · refine mem_nhdsWithin.2 ⟨Ioi (1 / 2), isOpen_Ioi, by norm_num, fun r hr => ?_⟩
          rcases hr.2.2.lt_or_eq with h | h
          · exact Or.inr ⟨lt_trans (show (0 : ℝ) < 1 / 2 by norm_num) hr.1, h⟩
          · exact Or.inl h
      have h01 : t = 0 ∨ t = 1 := by
        rcases ht.1.lt_or_eq with h1 | h1
        · rcases ht.2.lt_or_eq with h2 | h2
          · exact absurd ⟨h1, h2⟩ hti
          · exact Or.inr h2
        · exact Or.inl h1.symm
      refine hend t h01 ?_
      rcases h01 with rfl | rfl
      · exact hγT 0 (by rw [hγ0]; congr 2; ring) (by rw [hγ0]; exact hz)
      · exact hγT 1 (by rw [hγ1]; congr 2; ring) (by rw [hγ1]; exact hz')
  have huc : ContinuousOn u (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn hvc
  have hui : InjOn u (Ico 0 1) := by
    intro p hp r hr e
    have e' : v p = v r := OnePoint.coe_injective e
    have h0 : ∀ x ∈ Ico (0 : ℝ) 1, x ∉ Ioo (0 : ℝ) 1 → x = 0 := by
      intro x hx hxi
      rcases hx.1.lt_or_eq with h | h
      · exact absurd ⟨h, hx.2⟩ hxi
      · exact h.symm
    by_cases hpi : p ∈ Ioo (0 : ℝ) 1 <;> by_cases hri : r ∈ Ioo (0 : ℝ) 1
    · rw [hvin p hpi, hvin r hri] at e'
      exact hγi (Ioo_subset_Icc_self hpi) (Ioo_subset_Icc_self hri) (hinj (hγS p hpi) (hγS r hri) e')
    · rw [hvin p hpi, hvout r hri] at e'
      exact absurd e' (hzm _ (hγS p hpi))
    · rw [hvout p hpi, hvin r hri] at e'
      exact absurd e'.symm (hzm _ (hγS r hri))
    · rw [h0 p hp hpi, h0 r hr hri]
  have hu01 : u 0 = u 1 := by
    show pt (v 0) = pt (v 1)
    rw [hvout 0 (by simp), hvout 1 (by simp)]
  set Γ : Set Sph := u '' Icc 0 1 with hΓ
  have hΓpt : ∀ w : ℂ, w ≠ z → (∀ t ∈ Ioo (0 : ℝ) 1, Φ (γ t) ≠ w) → pt w ∉ Γ := by
    rintro w hwz hw ⟨t, ht, e⟩
    have e' : v t = w := OnePoint.coe_injective e
    by_cases hti : t ∈ Ioo (0 : ℝ) 1
    · rw [hvin t hti] at e'; exact hw t hti e'
    · rw [hvout t hti] at e'; exact hwz e'.symm
  have hΓΦ : ∀ w ∈ S, Q w ≠ 1 → pt (Φ w) ∉ Γ := by
    intro w hw hq
    refine hΓpt _ (hzm w hw) fun t ht e => hq ?_
    rw [← hinj (hγS t ht) hw e]; exact hγQ t
  -- the two sides
  set w1 : ℂ := ⟨3 * s / 4, μ⟩ with hw1
  have hw1S : w1 ∈ S := ⟨show (0 : ℝ) < 3 * s / 4 by linarith, show 3 * s / 4 < s by linarith⟩
  have hw1Q : 1 < Q w1 := hfar w1 (show δ < 3 * s / 4 by rw [hδ]; linarith)
  obtain ⟨O, U, hOo, hUo, hOU, hcompl, -, hcU, hpO⟩ : ∃ O U : Set Sph, IsOpen O ∧ IsOpen U ∧ Disjoint O U ∧
      Γᶜ = O ∪ U ∧ Γ ⊆ closure O ∧ Γ ⊆ closure U ∧ pole ∈ O := by
    obtain ⟨A, B, hA, hB, hAB, hc, hcA, hcB⟩ := loop_jordan huc hui hu01 (z := pt (Φ w1)) (hΓΦ w1 hw1S hw1Q.ne')
    have hp : pole ∈ Γᶜ := by
      rintro ⟨t, -, e⟩
      exact OnePoint.coe_ne_infty _ e
    rw [hc] at hp
    rcases hp with hp | hp
    · exact ⟨A, B, hA, hB, hAB, hc, hcA, hcB, hp⟩
    · exact ⟨B, A, hB, hA, hAB.symm, by rw [hc, union_comm], hcB, hcA, hp⟩
  have inO : ∀ C : Set Sph, IsPreconnected C → C ⊆ Γᶜ → (C ∩ O).Nonempty → C ⊆ O := fun C hC hsub hn =>
    hC.subset_left_of_subset_union hOo hUo hOU (hcompl ▸ hsub) hn
  have inU : ∀ C : Set Sph, IsPreconnected C → C ⊆ Γᶜ → (C ∩ U).Nonempty → C ⊆ U := fun C hC hsub hn =>
    hC.subset_left_of_subset_union hUo hOo hOU.symm (by rw [union_comm]; exact hcompl ▸ hsub) hn
  have unb : ∀ C : Set ℂ, IsPreconnected C → (∀ w ∈ C, pt w ∉ Γ) → (∀ M : ℝ, ∃ w ∈ C, M < ‖w‖) → pt '' C ⊆ O := by
    intro C hC hsub hb
    have h1 : IsPreconnected (insert pole (pt '' C)) :=
      (hC.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
        (insert_subset (pole_mem_closure hb) subset_closure)
    refine (subset_insert _ _).trans (inO _ h1 (insert_subset ?_ ?_) ⟨pole, mem_insert _ _, hpO⟩)
    · rw [hcompl]; exact Or.inl hpO
    · rintro _ ⟨w, hw, rfl⟩; exact hsub w hw
  -- outside the ellipse goes outside
  have hEc : IsPreconnected E := by
    set R : Set ℂ := {w | w.re = 3 * s / 4} with hR
    have hRc : IsPreconnected R :=
      ((convex_singleton (3 * s / 4)).linear_preimage Complex.reLm).isPreconnected
    have hRE : R ⊆ E := by
      intro w hw
      have hw' : w.re = 3 * s / 4 := hw
      refine ⟨⟨by rw [hw']; linarith, by rw [hw']; linarith⟩, hfar w (by rw [hw', hδ]; linarith)⟩
    refine isPreconnected_of_forall w1 fun w hw => ?_
    set p : ℂ := ⟨3 * s / 4, w.im⟩ with hp
    have hseg : segment ℝ w p ⊆ E := by
      rintro x ⟨α, β, hα, hβ, hαβ, rfl⟩
      have hxre : (α • w + β • p).re = α * w.re + β * (3 * s / 4) := by simp [hp]
      have hxim : (α • w + β • p).im = w.im := by
        have : (α • w + β • p).im = α * w.im + β * w.im := by simp [hp]
        rw [this, ← add_mul, hαβ, one_mul]
      have hwre := hw.1
      have hα' : α = 1 - β := by linarith
      have hβ1 : β ≤ 1 := by linarith
      have hbetween : min w.re (3 * s / 4) ≤ (α • w + β • p).re ∧ (α • w + β • p).re ≤ max w.re (3 * s / 4) := by
        rw [hxre]
        exact ⟨Convex.min_le_combo _ _ hα hβ hαβ, Convex.combo_le_max _ _ hα hβ hαβ⟩
      refine ⟨⟨lt_of_lt_of_le (lt_min hwre.1 (by linarith)) hbetween.1,
        lt_of_le_of_lt hbetween.2 (max_lt hwre.2 (by linarith))⟩, ?_⟩
      rcases le_total w.re (3 * s / 4) with hle | hle
      · have h1 : w.re ≤ (α • w + β • p).re := by rw [min_eq_left hle] at hbetween; exact hbetween.1
        have h2 : (w.re / δ) ^ 2 ≤ ((α • w + β • p).re / δ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hwre.1.le hδ0.le) (div_le_div_of_nonneg_right h1 hδ0.le) 2
        have h3 : Q w ≤ Q (α • w + β • p) := by
          show (w.re / δ) ^ 2 + ((w.im - μ) / h) ^ 2 ≤
            ((α • w + β • p).re / δ) ^ 2 + (((α • w + β • p).im - μ) / h) ^ 2
          rw [hxim]; linarith
        exact lt_of_lt_of_le hw.2 h3
      · refine hfar _ ?_
        rw [min_eq_right hle] at hbetween
        refine lt_of_lt_of_le ?_ hbetween.1
        rw [hδ]; linarith
    refine ⟨segment ℝ w p ∪ R, union_subset hseg hRE, Or.inr (show w1.re = 3 * s / 4 from rfl),
      Or.inl (left_mem_segment _ _ _), ?_⟩
    exact (convex_segment w p).isPreconnected.union p (right_mem_segment _ _ _) (show p.re = 3 * s / 4 from rfl) hRc
  have hEO : pt '' (Φ '' E) ⊆ O := by
    refine unb _ (hEc.image _ (hdiff.continuousOn.mono fun w hw => hw.1)) ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact hΓΦ w hw.1 hw.2.ne'
    · intro M
      have hit : ∀ n : ℕ, (w1 + n * (fullTurn * Complex.I)).re = w1.re ∧
          Φ (w1 + n * (fullTurn * Complex.I)) = Φ w1 + n * (fullTurn * Complex.I) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have e : w1 + ((n + 1 : ℕ) : ℂ) * (fullTurn * Complex.I) =
              (w1 + n * (fullTurn * Complex.I)) + fullTurn * Complex.I := by push_cast; ring
          have hm : (w1 + n * (fullTurn * Complex.I)).re ∈ Ioo 0 s := by rw [ih.1]; exact hw1S
          refine ⟨?_, ?_⟩
          · rw [e, Complex.add_re, ih.1]; simp
          · rw [e, hturn _ hm, ih.2]; push_cast; ring
      have h2π : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
      obtain ⟨n, hn⟩ := exists_nat_gt ((M + ‖Φ w1‖) / fullTurn)
      refine ⟨_, ⟨w1 + n * (fullTurn * Complex.I), ?_, (hit n).2⟩, ?_⟩
      · have hm : (w1 + n * (fullTurn * Complex.I)).re = 3 * s / 4 := by rw [(hit n).1]
        refine ⟨⟨by rw [hm]; linarith, by rw [hm]; linarith⟩, hfar _ (by rw [hm, hδ]; linarith)⟩
      · have h1 : ‖(n : ℂ) * (fullTurn * Complex.I)‖ = n * fullTurn := by
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg h2π.le]
        have h2 := norm_sub_le (Φ w1 + n * (fullTurn * Complex.I)) (Φ w1)
        rw [add_sub_cancel_left, h1] at h2
        have h3 := (div_lt_iff₀ h2π).1 hn
        linarith
  -- so exactly the inside goes inside
  have hclass : ∀ w ∈ S, pt (Φ w) ∈ U → w ∈ D := by
    intro w hw hwU
    rcases lt_trichotomy (Q w) 1 with hq | hq | hq
    · exact ⟨hw.1, hq⟩
    · obtain ⟨t, ht, e⟩ := hγsurj w hw hq
      have h1 : pt (Φ w) ∈ Γ := ⟨t, Ioo_subset_Icc_self ht, by
        show pt (v t) = pt (Φ w)
        rw [hvin t ht, e]⟩
      have h2 : pt (Φ w) ∈ Γᶜ := by rw [hcompl]; exact Or.inr hwU
      exact absurd h1 h2
    · exact absurd hwU (disjoint_left.1 hOU (hEO ⟨Φ w, ⟨w, ⟨hw, hq⟩, rfl⟩, rfl⟩))
  have hDc : IsPreconnected D := by
    set f : ℂ → ℂ := fun p => ((δ * p.re : ℝ) : ℂ) + ((μ + h * p.im : ℝ) : ℂ) * Complex.I with hf
    have hfre : ∀ p, (f p).re = δ * p.re := fun p => by simp [hf]
    have hfim : ∀ p, (f p).im = μ + h * p.im := fun p => by simp [hf]
    have hQf : ∀ p, Q (f p) = p.re ^ 2 + p.im ^ 2 := by
      intro p
      show ((f p).re / δ) ^ 2 + (((f p).im - μ) / h) ^ 2 = _
      rw [hfre, hfim]; field_simp; ring
    have hn : ∀ p : ℂ, ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := fun p => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have e : D = f '' (ball 0 1 ∩ {p | 0 < p.re}) := by
      ext w
      constructor
      · intro hw
        refine ⟨⟨w.re / δ, (w.im - μ) / h⟩, ⟨?_, div_pos hw.1 hδ0⟩, ?_⟩
        · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), hn]
          exact hw.2
        · apply Complex.ext
          · rw [hfre]; exact mul_div_cancel₀ _ hδ0.ne'
          · rw [hfim]; show μ + h * ((w.im - μ) / h) = w.im
            rw [mul_div_cancel₀ _ hh0.ne']; ring
      · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
        refine ⟨by rw [hfre]; exact mul_pos hδ0 hp0, ?_⟩
        rw [hQf, ← hn, sq_lt_one_iff₀ (norm_nonneg _)]
        exact mem_ball_zero_iff.1 hp
    rw [e]
    have hc : Convex ℝ (ball (0 : ℂ) 1 ∩ {p | 0 < p.re}) :=
      (convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm)
    exact hc.isPreconnected.image _ (by fun_prop : Continuous f).continuousOn
  -- a limit other than `z`
  obtain ⟨η, hη, x, hx, hxz, hxon⟩ : ∃ η ∈ Ioo y y', ∃ x, Tendsto Φ (𝓝[S] ((η : ℂ) * Complex.I)) (𝓝 x) ∧
      x ≠ z ∧ (x.re = 0 ∨ x ∈ a '' Icc 0 T) := by
    by_contra hcon
    have hall : ∀ η ∈ Ioo y y', Tendsto Φ (𝓝[S] ((η : ℂ) * Complex.I)) (𝓝 z) := by
      intro η hη
      obtain ⟨x, hx, hxon⟩ := hlim η (Ioo_subset_Icc_self hη)
      by_cases hxz : x = z
      · rwa [hxz] at hx
      · exact absurd ⟨η, hη, x, hx, hxz, hxon⟩ hcon
    have hμI : μ ∈ Ioo y y' := ⟨by rw [hμ]; linarith, by rw [hμ]; linarith⟩
    obtain ⟨r, hr, hbd⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hall μ hμI) 1 one_pos
    set ρ : ℝ := min (min (r / 2) (s / 2)) (h / 2) with hρ
    have hρ0 : 0 < ρ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hρr : ρ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hρs : ρ ≤ s / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hρh : ρ ≤ h / 2 := min_le_right _ _
    set box : Set ℂ := Ioo 0 ρ ×ℂ Ioo (μ - ρ) (μ + ρ) with hbox
    have hbS : box ⊆ S := by
      rintro w ⟨⟨h1, h2⟩, -⟩
      exact ⟨h1, by linarith⟩
    have hbound : ∀ w ∈ box, ‖Φ w‖ ≤ ‖z‖ + 1 := by
      intro w hw
      have h1 : dist w ((μ : ℂ) * Complex.I) < r := by
        have hw' := hw
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw'
        rw [dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        have e1 : (w - μ * Complex.I).re = w.re := by simp
        have e2 : (w - μ * Complex.I).im = w.im - μ := by simp
        rw [e1, e2, abs_of_pos h1]
        have : |w.im - μ| < ρ := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
      have h2 := (hbd (hbS hw) h1).le
      rw [dist_eq_norm] at h2
      linarith [norm_sub_norm_le (Φ w) z]
    obtain ⟨p, hp, hpa⟩ := Lib.N79_1RingEdge.const_of_edge (Φ := Φ) (a := z) (y0 := μ) (δ0 := ρ) (M := ‖z‖ + 1) hρ0
      (hdiff.mono hbS) hbound (fun r' hr' => by
        have h1 : r' ∈ Ioo y y' := by
          constructor
          · linarith [hr'.1]
          · linarith [hr'.2]
        exact (hall r' h1).mono_left (nhdsWithin_mono _ hbS))
    exact hzm p (hbS hp) hpa.self_of_nhds
  have hxU : pt x ∈ U := by
    have hQη : Q ((η : ℂ) * Complex.I) < 1 := by
      have e : Q ((η : ℂ) * Complex.I) = ((η - μ) / h) ^ 2 := by simp [hQ]
      rw [e, div_pow, div_lt_one (pow_pos hh0 2)]
      refine sq_lt_sq' ?_ ?_
      · have := hη.1; rw [hμ, hh]; linarith
      · have := hη.2; rw [hμ, hh]; linarith
    have hev : ∀ᶠ w in 𝓝[S] ((η : ℂ) * Complex.I), pt (Φ w) ∈ pt '' (Φ '' D) := by
      have h1 : ∀ᶠ w in 𝓝[S] ((η : ℂ) * Complex.I), Q w < 1 :=
        nhdsWithin_le_nhds (hQc.continuousAt.eventually (gt_mem_nhds hQη))
      filter_upwards [h1, self_mem_nhdsWithin] with w hw hwS
      exact ⟨Φ w, ⟨w, ⟨hwS.1, hw⟩, rfl⟩, rfl⟩
    have hDsub : pt '' (Φ '' D) ⊆ U := by
      have hDG : pt '' (Φ '' D) ⊆ Γᶜ := by
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact hΓΦ w (hDS hw) hw.2.ne
      refine inU _ ((hDc.image _ (hdiff.continuousOn.mono hDS)).image _ OnePoint.continuous_coe.continuousOn) hDG ?_
      by_contra hc
      have hDO : pt '' (Φ '' D) ⊆ O := by
        intro q hq
        have h1 := hDG hq
        rw [hcompl] at h1
        rcases h1 with h1 | h1
        exacts [h1, absurd ⟨q, hq, h1⟩ hc]
      -- then no point of the strip goes inside, but the loop bounds the inside
      have hnone : ∀ w ∈ S, pt (Φ w) ∉ U := fun w hw hwU =>
        disjoint_left.1 hOU (hDO ⟨Φ w, ⟨w, hclass w hw hwU, rfl⟩, rfl⟩) hwU
      have hopen : IsOpen (Φ '' S) := by
        rcases (hdiff.analyticOnNhd hSo).is_constant_or_isOpen hSc with ⟨c, hc'⟩ | ho
        · have h1 : w1 + fullTurn * Complex.I ∈ S := by
            show (w1 + fullTurn * Complex.I).re ∈ Ioo 0 s
            have : (w1 + fullTurn * Complex.I).re = w1.re := by simp
            rw [this]; exact hw1S
          have e := (hc' _ h1).trans (hc' _ hw1S).symm
          have e2 := hinj h1 hw1S e
          have h2π : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
          have e3 := congrArg Complex.im e2
          simp at e3
          exact absurd e3 h2π.ne'
        · exact ho _ Subset.rfl hSo
      have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      have h1 : pt (Φ (γ (1 / 2))) ∈ Γ := ⟨1 / 2, Ioo_subset_Icc_self h12, by
        show pt (v (1 / 2)) = _
        rw [hvin _ h12]⟩
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 (hcU h1) _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen)
        ⟨Φ (γ (1 / 2)), ⟨γ (1 / 2), hγS _ h12, rfl⟩, rfl⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hq1
      exact hnone w hw hq2
    have hcl : pt x ∈ closure U := by
      haveI := hne η
      refine mem_closure_of_tendsto ((OnePoint.continuous_coe.tendsto x).comp hx) ?_
      filter_upwards [hev] with w hw
      exact hDsub hw
    have hxG : pt x ∉ Γ := hΓpt x hxz fun t ht e => hnr x hxon _ (hγS t ht) e
    have h1 : pt x ∈ Γᶜ := hxG
    rw [hcompl] at h1
    rcases h1 with h1 | h1
    · exact absurd hcl (disjoint_left.1 ((hOU.symm).closure_left hOo) · h1)
    · exact h1
  -- `x` is on the line, not on the base
  have hbase : ∀ p : ℂ, p.re = 0 → p ≠ z → pt p ∈ O := by
    intro p hp hpz
    obtain ⟨C, hC, hpC, hC0, hCb⟩ := axis_ray hp hpz
    refine unb C hC (fun w hw => ?_) hCb ⟨p, hpC, rfl⟩
    exact hΓpt w (hC0 w hw).2 fun t ht e => hnr w (Or.inl (hC0 w hw).1) _ (hγS t ht) e
  have hxre : x.re ≠ 0 := fun h0 => disjoint_left.1 hOU (hbase x h0 hxz) hxU
  obtain ⟨t, ht, hat⟩ := hxon.resolve_left hxre
  have haG : ∀ r ∈ Icc (0 : ℝ) T, a r ≠ z → pt (a r) ∉ Γ := fun r hr hrz =>
    hΓpt _ hrz fun τ hτ e => hmiss r hr _ (hγS τ hτ) e
  have htsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hzt : z ∈ a '' Icc 0 t := by
    by_contra hc
    have h0 : a 0 ≠ z := fun e => hc ⟨0, left_mem_Icc.2 ht.1, e⟩
    obtain ⟨C, hC, h0C, hC0, hCb⟩ := axis_ray ha0 h0
    have hK : IsPreconnected (C ∪ a '' Icc 0 t) :=
      hC.union (a 0) h0C ⟨0, left_mem_Icc.2 ht.1, rfl⟩ (isPreconnected_Icc.image _ (ha.mono htsub))
    have h1 := unb _ hK (by
      rintro w (hw | ⟨r, hr, rfl⟩)
      · exact hΓpt w (hC0 w hw).2 fun τ hτ e => hnr w (Or.inl (hC0 w hw).1) _ (hγS τ hτ) e
      · exact haG r (htsub hr) fun e => hc ⟨r, hr, e⟩) (fun M => by
      obtain ⟨w, hw, hM⟩ := hCb M
      exact ⟨w, Or.inl hw, hM⟩)
    exact disjoint_left.1 hOU (h1 ⟨x, Or.inr ⟨t, right_mem_Icc.2 ht.1, hat⟩, rfl⟩) hxU
  obtain ⟨tz, htz, hatz⟩ := hzt
  have htzt : tz < t := lt_of_le_of_ne htz.2 fun e => hxz (by rw [← hat, ← e, hatz])
  have htzT : tz ∈ Icc (0 : ℝ) T := ⟨htz.1, htz.2.trans ht.2⟩
  have htipU : pt (a T) ∈ U := by
    have hsub : Ioc tz T ⊆ Icc 0 T := fun r hr => ⟨htz.1.trans hr.1.le, hr.2⟩
    have hW : IsPreconnected (pt '' (a '' Ioc tz T)) :=
      (isPreconnected_Ioc.image _ (ha.mono hsub)).image _ OnePoint.continuous_coe.continuousOn
    have h1 := inU _ hW (by
      rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      refine haG r (hsub hr) fun e => ?_
      exact hr.1.ne' (hai (hsub hr) htzT (by rw [e, hatz]))) ⟨pt x, ⟨x, ⟨t, ⟨htzt, ht.2⟩, hat⟩, rfl⟩, hxU⟩
    exact h1 ⟨a T, ⟨T, ⟨htzt.trans_le ht.2, le_rfl⟩, rfl⟩, rfl⟩
  -- the tip is read at the driver
  haveI := hne d
  have hQd : Q ((d : ℂ) * Complex.I) ≤ 1 := by
    have hev : ∀ᶠ w in 𝓝[S] ((d : ℂ) * Complex.I), Q w ≤ 1 := by
      have h1 : ∀ᶠ w in 𝓝[S] ((d : ℂ) * Complex.I), pt (Φ w) ∈ U :=
        ((OnePoint.continuous_coe.tendsto (a T)).comp htip).eventually (hUo.mem_nhds htipU)
      filter_upwards [h1, self_mem_nhdsWithin] with w hw hwS
      exact (hclass w hwS hw).2.le
    exact le_of_tendsto (hQc.continuousAt.continuousWithinAt) hev
  have hdmem : d ∈ Icc y y' := by
    have e : Q ((d : ℂ) * Complex.I) = ((d - μ) / h) ^ 2 := by simp [hQ]
    rw [e, div_pow, div_le_one (pow_pos hh0 2)] at hQd
    have h1 := abs_le_abs_of_nonneg hh0.le le_rfl
    have h2 : |d - μ| ≤ h := abs_le_of_sq_le_sq hQd hh0.le
    have h3 := abs_le.1 h2
    rw [hμ, hh] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hdz : a T = z := by
    rcases hd with h1 | h1
    · have e : d = y := le_antisymm h1 hdmem.1
      rw [e] at htip
      haveI := hne y
      exact tendsto_nhds_unique htip hz
    · have e : d = y' := le_antisymm hdmem.2 h1
      rw [e] at htip
      haveI := hne y'
      exact tendsto_nhds_unique htip hz'
  have hTT : T ∈ Icc (0 : ℝ) T := right_mem_Icc.2 (htz.1.trans (htz.2.trans ht.2))
  exact (htzt.trans_le ht.2).ne (hai htzT hTT (by rw [hatz, hdz]))

lemma turns {I J : AnnularCut} {A : DirectedPair} {s T : ℝ} {Φ : ℂ → ℂ} (h : Step I J A s T Φ) (n : ℤ) :
    ∀ w ∈ J.openStrip, Φ (w + n * (fullTurn * Complex.I)) = Φ w + n * (fullTurn * Complex.I) := by
  have ht := oneTurn I J A s T Φ h
  have hmem : ∀ w ∈ J.openStrip, ∀ k : ℤ, w + k * (fullTurn * Complex.I) ∈ J.openStrip := by
    intro w hw k
    show (w + k * (fullTurn * Complex.I)).re ∈ Ioo 0 J.modulus
    have : (w + k * (fullTurn * Complex.I)).re = w.re := by simp
    rw [this]; exact hw
  intro w hw
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have e : w + (((n : ℤ) + 1 : ℤ) : ℂ) * (fullTurn * Complex.I) =
        (w + ((n : ℤ) : ℂ) * (fullTurn * Complex.I)) + fullTurn * Complex.I := by push_cast; ring
    rw [e, ht _ (hmem w hw _), ih]
    push_cast; ring
  | pred n ih =>
    have e : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (fullTurn * Complex.I)) + fullTurn * Complex.I =
        w + ((-(n : ℤ) : ℤ) : ℂ) * (fullTurn * Complex.I) := by push_cast; ring
    have h1 := ht _ (hmem w hw (-(n : ℤ) - 1))
    rw [e, ih] at h1
    have h2 := eq_sub_of_add_eq h1.symm
    rw [h2]; push_cast; ring

/-- The continuation of a growth step is injective holomorphic on the grown strip and turns by whole turns. -/
lemma reading_facts {I J : AnnularCut} {A : DirectedPair} {s T : ℝ} {Φ : ℂ → ℂ} (h : Step I J A s T Φ) :
    DifferentiableOn ℂ Φ J.openStrip ∧ InjOn Φ J.openStrip := by
  have hI := h.marked
  have hJ : J.marked := h.growth.2.1
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hm' : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hΦc, hΦ, -⟩ := h.lifts
  obtain ⟨-, -, hFi, hFd⟩ := map_facts I hI
  obtain ⟨-, -, hNi, hNd⟩ := map_facts J hJ
  have hSo : IsOpen J.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  set G : ℂ → ℂ := fun z => value (I.map (pt z)) with hG
  have hGinj : InjOn G (Ann (q I) 1) := by
    intro x hx y hy e
    have hfin : ∀ v ∈ Ann (q I) 1, I.map (pt v) ≠ pole := fun v hv he =>
      pole_notin_region I hI (he ▸ ((map_facts I hI).2.1 hv).1)
    refine hFi hx hy ?_
    show I.map (pt x) = I.map (pt y)
    rw [← pt_value (hfin x hx), ← pt_value (hfin y hy)]; exact congrArg pt e
  have hGx : ∀ w ∈ J.openStrip,
      G (Complex.exp (Φ w - (I.modulus : ℂ))) = value (J.map (pt (Complex.exp (w - (J.modulus : ℂ))))) :=
    fun w hw => congrArg value (hΦ w hw).2
  set g : ℂ → ℂ := fun w => Complex.exp (Φ w - (I.modulus : ℂ)) with hg
  have hgd : DifferentiableOn ℂ g J.openStrip := by
    have hk := differentiableOn_inv (isOpen_ann (q I) 1) hFd hGinj.bijOn_image
    have hn : DifferentiableOn ℂ (fun w => value (J.map (pt (Complex.exp (w - (J.modulus : ℂ)))))) J.openStrip :=
      hNd.comp (f := fun w : ℂ => Complex.exp (w - (J.modulus : ℂ)))
        (by fun_prop : Differentiable ℂ fun w : ℂ => Complex.exp (w - (J.modulus : ℂ))).differentiableOn
        fun w hw => exp_mem_ann J hm' hw
    refine (hk.comp hn fun w hw => ⟨_, exp_mem_ann I hm (hΦ w hw).1, hGx w hw⟩).congr fun w hw => ?_
    show g w = Function.invFunOn G (Ann (q I) 1) (value (J.map (pt (Complex.exp (w - (J.modulus : ℂ))))))
    rw [← hGx w hw]
    exact (hGinj.leftInvOn_invFunOn (exp_mem_ann I hm (hΦ w hw).1)).symm
  refine ⟨fun w0 hw0 => ?_, fun w hw w' hw' e => ?_⟩
  · have hgw := (hgd w0 hw0).differentiableAt (hSo.mem_nhds hw0)
    have hd : DifferentiableAt ℂ (fun w => Φ w0 + Complex.log (g w / g w0)) w0 := by
      refine (DifferentiableAt.clog (hgw.div_const _) ?_).const_add _
      rw [div_self (show g w0 ≠ 0 from Complex.exp_ne_zero _)]
      exact Complex.one_mem_slitPlane
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    have hc : ContinuousAt Φ w0 := hΦc.continuousAt (hSo.mem_nhds hw0)
    filter_upwards [hc.eventually (Metric.ball_mem_nhds (Φ w0) Real.pi_pos)] with w hw
    have h1 : |(Φ w - Φ w0).im| < π := by
      refine lt_of_le_of_lt (Complex.abs_im_le_norm _) ?_
      rwa [← dist_eq_norm]
    have h2 : g w / g w0 = Complex.exp (Φ w - Φ w0) := by
      rw [hg]; simp only
      rw [← Complex.exp_sub]; congr 1; ring
    rw [h2, Complex.log_exp (abs_lt.1 h1).1 (abs_lt.1 h1).2.le]
    ring
  · have h1 : J.map (pt (Complex.exp (w - (J.modulus : ℂ)))) = J.map (pt (Complex.exp (w' - (J.modulus : ℂ)))) := by
      show J.logPoint w = J.logPoint w'
      rw [← (hΦ w hw).2, ← (hΦ w' hw').2, e]
    have h2 := hNi (exp_mem_ann J hm' hw) (exp_mem_ann J hm' hw') h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : w = w' + n * (fullTurn * Complex.I) := by
      unfold fullTurn; push_cast; linear_combination hn
    have h4 := turns h n w' hw'
    rw [← h3, e] at h4
    have h5 : (n : ℂ) * (fullTurn * Complex.I) = 0 := by linear_combination -h4
    rw [h3, h5, add_zero]

theorem edgeOnce : EdgeOnce := by
  intro I J A s T Φ h a b hab y hy y' hy' z hz hz'
  have hI := h.marked
  have hJ : J.marked := h.growth.2.1
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hm' : 0 < J.modulus := hJ.2.2.2.1
  have hT := h.time
  obtain ⟨hΦd, hΦi⟩ := reading_facts h
  obtain ⟨-, hΦ, -, htipΦ, hfirst, hsecond⟩ := h.lifts
  have htip := hI.2.2.2.2.2.1
  have h2π : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  -- the path
  have hline := h.ordered.1 false
  simp only [Bool.false_eq_true, if_false] at hline
  obtain ⟨hsimple, hstart, -, hclos, -, -⟩ := hline
  set A1 := A.1 with hA1
  have hAcont : Continuous A1.run := Lib.N17_2Window.continuous_run A1
  have hfin : ∀ t ∈ 𝕀, A1.run t ≠ pole := fun t ht he => h.finite ⟨t, ht, he⟩
  set c : ℝ → ℂ := fun t => value (A1.run t) with hc
  have hptc : ∀ t ∈ 𝕀, pt (c t) = A1.run t := fun t ht => pt_value (hfin t ht)
  have hccont : ContinuousOn c 𝕀 := continuousOn_value.comp hAcont.continuousOn fun t ht => hfin t ht
  have hstart' : A1.run 0 = pt (I.driver*Complex.I) := by
    have := hstart
    simpa [Curve.start, AnnularCut.start] using this
  have hcre : ∀ t ∈ 𝕀, (c t).re ∈ Icc 0 I.modulus := by
    intro t ht
    have h1 : pt (c t) ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) := by
      rw [hptc t ht]; exact hclos ⟨t, ht, rfl⟩
    have h2 : c t ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact h1
    rwa [closure_strip _ hm] at h2
  have hTu : ∀ u ∈ 𝕀, T*u ∈ 𝕀 := fun u hu =>
    ⟨mul_nonneg hT.1.le hu.1, mul_le_one₀ hT.2.le hu.1 hu.2⟩
  set c' : ℝ → ℂ := fun u => c (T*u) with hc'
  have hc'cont : ContinuousOn c' 𝕀 :=
    hccont.comp (continuous_const.mul continuous_id).continuousOn fun u hu => hTu u hu
  have hc'0 : c' 0 = I.driver*Complex.I := by
    show value (A1.run (T*0)) = _
    rw [mul_zero, hstart']; rfl
  have hc'inj : InjOn c' 𝕀 := by
    intro u hu v hv e
    have h1 : A1.run (T*u) = A1.run (T*v) := by
      rw [← hptc _ (hTu u hu), ← hptc _ (hTu v hv)]
      exact congrArg pt e
    exact mul_left_cancel₀ hT.1.ne' (hsimple (hTu u hu) (hTu v hv) h1)
  have hc'K : ∀ u ∈ 𝕀, c' u ∈ {w : ℂ | w.re ∈ Icc 0 I.modulus} := fun u hu => hcre _ (hTu u hu)
  set F : ℝ → Sph := fun u => A1.run (T*u) with hF
  have hFcont : ContinuousOn F 𝕀 := (hAcont.comp (continuous_const.mul continuous_id)).continuousOn
  have hC : A1.part 0 T = Curve.ofFun F := by
    show Curve.ofFun _ = _
    congr 1
    funext u
    simp [hF]
  have hCtrace : (A1.part 0 T).trace = F '' 𝕀 := by
    rw [hC]; exact Lib.N30_2Trace.trace_ofFun hFcont
  have hFc : ∀ u ∈ 𝕀, F u = pt (c' u) := fun u hu => (hptc _ (hTu u hu)).symm
  have hA0 : (A1.part 0 T).start = pt ((I.driver : ℂ)*Complex.I) := by
    rw [hC, start_ofFun hFcont]
    show A1.run (T*0) = _
    rw [mul_zero]; exact hstart'
  have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have hc'1 : value (A1.part 0 T).finish = c' 1 := by
    rw [hC, finish_of hFcont]
  -- the continued stub
  set C := A1.part 0 T with hCdef
  set lg : Sph → Sph := I.logPoint ∘ value with hlg
  have hrunm : ∀ t ∈ 𝕀, ∃ u ∈ 𝕀, C.run t = pt (c' u) := by
    intro t ht
    have h1 : C.run t ∈ C.trace := ⟨t, ht, rfl⟩
    rw [hCtrace] at h1
    obtain ⟨u, hu, e⟩ := h1
    exact ⟨u, hu, e.symm.trans (hFc u hu)⟩
  have hmapc : ContinuousOn (lg ∘ C.run) 𝕀 := by
    have h1 : ContinuousOn (fun t => value (C.run t)) 𝕀 :=
      continuousOn_value.comp (Lib.N17_2Window.continuous_run C).continuousOn fun t ht he => by
        obtain ⟨u, -, e⟩ := hrunm t ht
        exact OnePoint.coe_ne_infty _ (e.symm.trans he)
    refine (logPoint_cont I hm hI.2.2.2.2.1).comp h1 fun t ht => ?_
    obtain ⟨u, hu, e⟩ := hrunm t ht
    rw [e]; exact hc'K u hu
  have hmem : ∀ u ∈ 𝕀, I.logPoint (c' u) ∈ J.stub.trace := by
    intro u hu
    have h1 : F u ∈ C.trace := hCtrace ▸ mem_image_of_mem F hu
    obtain ⟨t, ht, e⟩ := h1
    have h2 : I.logPoint (c' u) ∈ (C.map lg).trace := by
      show _ ∈ (Curve.ofFun (lg ∘ C.run)).trace
      rw [Lib.N30_2Trace.trace_ofFun hmapc]
      refine ⟨t, ht, ?_⟩
      show I.logPoint (value (C.run t)) = _
      rw [e, hFc u hu]; rfl
    have hfs : I.stub.finish = (C.map lg).start := by
      show _ = (Curve.ofFun (lg ∘ C.run)).start
      rw [start_ofFun hmapc]
      show _ = I.logPoint (value C.start)
      rw [hA0, ← htip]; rfl
    have h3 : J.stub = I.stub.join (C.map lg) := h.stub
    rw [h3, Lib.N1_1J.join_eq, Lib.N30_2Trace.trace_ofFun (Lib.N1_1J.continuous_joinF hfs).continuousOn]
    obtain ⟨r, hr, er⟩ := h2
    rcases hr.1.lt_or_eq with h0 | h0
    · refine ⟨(r+1)/2, ⟨by linarith, by linarith [hr.2]⟩, ?_⟩
      refine (if_neg (by linarith)).trans ?_
      rw [show 2*((r+1)/2) - 1 = r by ring]; exact er
    · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
      refine (if_pos le_rfl).trans ?_
      rw [show (2 : ℝ)*(1/2) = 1 by norm_num]
      exact hfs.trans (by rw [← er, ← h0]; rfl)
  have hmiss : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus → Φ w ≠ c' u := by
    intro u hu w hw e
    have h1 : J.logPoint w ∈ J.region :=
      (map_facts J hJ).2.1 (exp_mem_ann J hm' hw)
    have h2 : J.logPoint w ∈ J.stub.trace := by
      rw [← (hΦ w hw).2, e]; exact hmem u hu
    exact h1.2 fun h3 => connectedComponentIn_subset _ _ h3 h2
  -- the boundary values of the two halves
  have hmulI : Continuous (atInfinity fun z : ℂ => z*Complex.I) :=
    (Homeomorph.onePointCongr (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero)).continuous
  have hdeckc : Continuous (atInfinity (deck 1)) :=
    (Homeomorph.onePointCongr (Homeomorph.addRight (fullTurn*((1 : ℤ) : ℂ)*Complex.I))).continuous
  have hlfin : ∀ x y : ℝ, ((linePiece x y).map (atInfinity fun z => z*Complex.I)).finish = pt ((y : ℂ)*Complex.I) := by
    intro x y
    have hr : Continuous fun t : ℝ => realPt (x + t*(y-x)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_id.mul continuous_const)))
    have h1 : Continuous (atInfinity (fun z : ℂ => z*Complex.I) ∘ (linePiece x y).run) :=
      hmulI.comp (Lib.N17_2Window.continuous_run _)
    show (Curve.ofFun _).finish = _
    rw [finish_of h1.continuousOn]
    show atInfinity (fun z => z*Complex.I) (linePiece x y).finish = _
    unfold linePiece
    rw [finish_of hr.continuousOn]
    have h2 : x + 1*(y-x) = y := by ring
    rw [h2]; rfl
  have hseg : ∀ x y : ℝ, ∀ B : Curve, ((linePiece x y).map (atInfinity fun z => z*Complex.I)).finish = B.start →
      ∀ z, pt z ∈ (((linePiece x y).map (atInfinity fun z => z*Complex.I)).join B).trace →
        z.re = 0 ∨ pt z ∈ B.trace := by
    intro x y B hf z hz
    rcases trace_join_sub hf hz with hz | hz
    · refine Or.inl ?_
      have hr : Continuous fun t : ℝ => realPt (x + t*(y-x)) :=
        OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
          (continuous_const.add (continuous_id.mul continuous_const)))
      rw [Lib.N30_2Trace.trace_map _ hmulI] at hz
      unfold linePiece at hz
      rw [Lib.N30_2Trace.trace_ofFun hr.continuousOn] at hz
      obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := hz
      have e' : ((x + t*(y-x) : ℝ) : ℂ) * Complex.I = z := pt_inj e
      rw [← e']; simp
    · exact Or.inr hz
  have hshift : (AnnularCut.liftShift C 1).start = pt (((I.driver+fullTurn : ℝ) : ℂ)*Complex.I) ∧
      (AnnularCut.liftShift C 1).trace = atInfinity (deck 1) '' C.trace := by
    refine ⟨?_, Lib.N30_2Trace.trace_map _ hdeckc⟩
    have h1 : Continuous (atInfinity (deck 1) ∘ C.run) := hdeckc.comp (Lib.N17_2Window.continuous_run _)
    show (Curve.ofFun _).start = _
    rw [start_ofFun h1.continuousOn]
    show atInfinity (deck 1) C.start = _
    rw [hA0]
    refine congrArg pt ?_
    unfold deck
    push_cast
    ring
  set S : Set ℂ := {w : ℂ | w.re ∈ Ioo 0 J.modulus} with hS
  have hre : ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus → 0 < (Φ w).re := fun w hw => (hΦ w hw).1.1
  have hturn : ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus →
      Φ (w + fullTurn*Complex.I) = Φ w + fullTurn*Complex.I := oneTurn I J A s T Φ h
  have main : ∀ y y' : ℝ, y < y' → y ∈ Icc a b → y' ∈ Icc a b → ∀ z : ℂ,
      Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z) → Tendsto Φ (𝓝[J.openStrip] (y'*Complex.I)) (𝓝 z) →
      False := by
    intro y y' hlt hy hy' z hz hz'
    have hIcc : ∀ η ∈ Icc y y', η ∈ Icc a b := fun η hη => ⟨hy.1.trans hη.1, hη.2.trans hy'.2⟩
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine edge_core hm' Φ c' 1 J.driver y y' z hΦd hΦi hre hturn hc'cont hc'inj (by rw [hc'0]; simp)
        hmiss hlt hz hz' (fun η hη => ?_) (hc'1 ▸ htipΦ) (Or.inl (ha ▸ hy.1))
      have hη' := hIcc η hη
      rw [ha, hb] at hη'
      obtain ⟨x, hx, hxt⟩ := hfirst η hη'
      refine ⟨x, hxt, ?_⟩
      have hx' : pt x ∈ (((linePiece I.force I.driver).map (atInfinity fun z => z*Complex.I)).join C).trace := hx
      rcases hseg _ _ C (by rw [hlfin, hA0]) x hx' with h1 | h1
      · exact Or.inl h1
      · rw [hCtrace] at h1
        obtain ⟨u, hu, e⟩ := h1
        exact Or.inr ⟨u, hu, pt_inj ((hFc u hu).symm.trans e)⟩
    · have htip2 : Tendsto Φ (𝓝[J.openStrip] (((J.driver + fullTurn : ℝ) : ℂ)*Complex.I))
          (𝓝 (c' 1 + fullTurn*Complex.I)) := by
        have h1 : Tendsto (fun w : ℂ => w - fullTurn*Complex.I)
            (𝓝[J.openStrip] (((J.driver + fullTurn : ℝ) : ℂ)*Complex.I))
            (𝓝[J.openStrip] ((J.driver : ℂ)*Complex.I)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
          · have e : (J.driver : ℂ)*Complex.I = ((J.driver + fullTurn : ℝ) : ℂ)*Complex.I - fullTurn*Complex.I := by
              push_cast; ring
            rw [e]
            exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
          · show (w - fullTurn*Complex.I).re ∈ Ioo 0 J.modulus
            have : (w - fullTurn*Complex.I).re = w.re := by simp
            rw [this]; exact hw
        refine (((hc'1 ▸ htipΦ).comp h1).add_const (fullTurn*Complex.I)).congr'
          (eventually_nhdsWithin_of_forall fun w hw => ?_)
        have hw' : (w - fullTurn*Complex.I).re ∈ Ioo 0 J.modulus := by
          have : (w - fullTurn*Complex.I).re = w.re := by simp
          rw [this]; exact hw
        have h2 := hturn _ hw'
        rw [sub_add_cancel] at h2
        exact h2.symm
      refine edge_core hm' Φ (fun u => c' u + fullTurn*Complex.I) 1 (J.driver + fullTurn) y y' z hΦd hΦi hre
        hturn (hc'cont.add continuousOn_const)
        (fun u hu v hv e => hc'inj hu hv (add_right_cancel e)) (by rw [hc'0]; simp)
        (fun u hu w hw e => ?_) hlt hz hz' (fun η hη => ?_) htip2 (Or.inr (hb ▸ hy'.2))
      · have hw' : (w - fullTurn*Complex.I).re ∈ Ioo 0 J.modulus := by
          have : (w - fullTurn*Complex.I).re = w.re := by simp
          rw [this]; exact hw
        have h2 := hturn _ hw'
        rw [sub_add_cancel, e] at h2
        exact hmiss u hu _ hw' (add_right_cancel h2).symm
      · have hη' := hIcc η hη
        rw [ha, hb] at hη'
        obtain ⟨x, hx, hxt⟩ := hsecond η hη'
        refine ⟨x, hxt, ?_⟩
        have hx' : pt x ∈ (((linePiece I.force (I.driver+fullTurn)).map (atInfinity fun z => z*Complex.I)).join
            (AnnularCut.liftShift C 1)).trace := hx
        rcases hseg _ _ (AnnularCut.liftShift C 1) (by rw [hlfin, hshift.1]) x hx' with h1 | h1
        · exact Or.inl h1
        · rw [hshift.2, hCtrace] at h1
          obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := h1
          refine Or.inr ⟨u, hu, pt_inj (Eq.trans ?_ e)⟩
          rw [hFc u hu]
          refine congrArg pt ?_
          unfold deck
          push_cast
          ring
  rcases lt_trichotomy y y' with h1 | h1 | h1
  · exact (main y y' h1 hy hy' z hz hz').elim
  · exact h1
  · exact (main y' y h1 hy' hy z hz' hz).elim

/-- **The grown cut keeps the force mark** (the lemma under 80.4), with no further hypothesis. -/
theorem grown_cut_stubMark (I J : AnnularCut) (A : DirectedPair) (s : ℝ)
    (hI : I.marked) (hS : I.stubMark) (hsep : I.separated) (hA : I.ordered A) (hpole : pole ∉ A.1.trace)
    (hgr : I.growthCut A.1 s J) : J.stubMark :=
  grown_stubMark oneTurn edgeOnce I J A s hI hS hsep hA hpole hgr

/-- The same statement in the words in which section 81.2 uses it (`GrownMark`). -/
theorem grownMark : ∀ (I J : AnnularCut) (A : DirectedPair) (s : ℝ), I.marked → I.stubMark → I.separated →
    I.ordered A → pole ∉ A.1.trace → I.growthCut A.1 s J → J.stubMark :=
  fun I J A s hI hS hsep hA hpole hgr => grown_cut_stubMark I J A s hI hS hsep hA hpole hgr

end IGBlueprint.GrownStub

end
