import IGBlueprint.Lib.N29_4FinLoew
import InteractingSLE.Spec.Sec2.T2426Cert
import InteractingSLE.Spec.Sec2.MartingaleFinalGeom

/-! # Node 29.4: edges and marks are images of the real flow -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
  InteractingSLE.Certify2426
open QuantumZipper (fwdHull fwdMap IsForwardSol)
local notation "QH" => QuantumZipper.H

/-- The path `a` up to time `T` is the Loewner chain of the driver `u`, read at capacities. -/
structure Drv (a : HalfPath) (u : ℝ → ℝ) (W : ℝ≥0 → ℝ) (T : ℝ≥0) : Prop where
  val : a.valid
  c : Continuous u
  z : u 0 = 0
  eq : ∀ t ≤ T, u (a.cap t) = W t
  hullE : ∀ t ≤ T, Kf a t = fwdHull u (a.cap t)
  mapE : ∀ t ≤ T, EqOn (Gf a t) (fun z => fwdMap u (a.cap t) z + u (a.cap t)) (QH \ Kf a t)
  mem : ∀ t ≤ T, W t ∈ Icc (a.edge .left t) (a.edge .right t)

variable {a : HalfPath} {u : ℝ → ℝ} {W : ℝ≥0 → ℝ} {T t : ℝ≥0} {s : Side} {x y : ℝ}

theorem Drv.of (ha : a.valid) (hW : Continuous W) (hWf : ∀ s t, a.cap s = a.cap t → W s = W t)
    {M : ℝ} (hM0 : 1 ≤ M) (hM : ∀ s ≤ T, ‖a.η s‖ ≤ M) (h0 : W 0 = 0)
    (hm : ∀ t, W t ∈ Icc (a.edge .left t) (a.edge .right t)) {D : Set ℂ} (hD : Dense D)
    (him : ∀ v ∈ D, 200 * M ≤ v.im → ∀ t ≤ T, (Gf a t v).im = v.im + (Ih a W v t).im) :
    Drv a (Wc a W T) W T where
  val := ha
  c := Wc_cont ha hW hWf
  z := Wc_zero ha hWf h0
  eq _ ht := Wc_cap ha hWf ht
  hullE _ ht := (loewner ha hWf hM0 hM hW h0 hD him ht).1
  mapE _ ht := (loewner ha hWf hM0 hM hW h0 hD him ht).2
  mem t _ := hm t

theorem sgn_mul (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := N29_3M.sign_mul_sign_mul (sign_or s) x

theorem sgn_sol {T : ℝ} {X : ℝ → ℝ} (s : Side)
    (hX : IsPosSol (fun r => s.sign * u r) (s.sign * y) T X) :
    IsForwardSol u (y : ℂ) T (fun r => ((s.sign * X r : ℝ) : ℂ)) := by
  rcases sign_or s with h | h
  · simp only [h, one_mul] at hX ⊢
    exact isForwardSol_ofReal_of_isPosSol hX
  · have h1 := isForwardSol_ofReal_of_isPosSol hX
    simp only [h, neg_one_mul] at h1 ⊢
    refine ⟨?_, fun r hr => ⟨?_, ?_⟩⟩
    · simp only [Complex.ofReal_neg]; exact h1.1.neg
    · have := (h1.2 r hr).1
      simp only [Complex.ofReal_neg]; exact neg_ne_zero.2 this
    · have h2 := (h1.2 r hr).2
      simp only [Complex.ofReal_neg] at h2 ⊢
      rw [h2]
      simp only [div_neg, intervalIntegral.integral_neg]
      ring

/-- The value at a living free point. -/
theorem Drv.val_eq (h : Drv a u W T) (ht : t ≤ T) (hy : a.extent s t < s.sign * y)
    (hal : Alive (fun r => s.sign * u r) (s.sign * y) (a.cap t)) :
    gImg (fun r => s.sign * u r) (s.sign * y) (a.cap t) = s.sign * Bv a t y := by
  have huc : Continuous (fun r => s.sign * u r) := continuous_const.mul h.c
  have hκ : (0 : ℝ) ≤ a.cap t := NNReal.coe_nonneg _
  have hsol := sgn_sol s (hal.isPosSol huc)
  have h1 := tendsto_fwdMap_of_isForwardSol_real h.c h.z hκ hsol
  obtain ⟨ρ, hρ, hd⟩ := free h.val hy
  have h2 := N29_3R.tendsto_bv (hull h.val t) (mapOut h.val t) hρ hd
  have := N29_3R.neBot y
  have h3 : Tendsto (Gf a t) (𝓝[QH] (y : ℂ))
      (𝓝 (((s.sign * cflow (fun r => s.sign * u r) (s.sign * y) (a.cap t) : ℝ) : ℂ) + u (a.cap t))) := by
    refine (h1.add_const (u (a.cap t) : ℂ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ hρ)] with v hv hvb
    exact (h.mapE t ht ⟨hv, disjoint_left.1 hd hvb⟩).symm
  have h4 := tendsto_nhds_unique h2 h3
  have h5 : Bv a t y = s.sign * cflow (fun r => s.sign * u r) (s.sign * y) (a.cap t) + u (a.cap t) := by
    show (N29_3R.bv (Gf a t) y).re = _
    rw [h4]; simp
  rw [h5, gImg, mul_add, sgn_mul]; ring

theorem edge_sInf (ha : a.valid) : BddBelow (N29_3M.F (Gf a t) s.sign '' Ioi (a.extent s t)) ∧
    s.sign * a.edge s t = sInf (N29_3M.F (Gf a t) s.sign '' Ioi (a.extent s t)) := by
  have hmono := N29_3M.tendsto_edge (hull ha t) (mapOut ha t) (sign_or s)
    (fun y hy => free ha (s := s) (t := t) hy)
  have e : a.edge s t = _ := (N29_4Fin.edge_eq ha).trans hmono.2.2.limUnder_eq
  exact ⟨hmono.2.1, by rw [e, sgn_mul]⟩

theorem extent_mono (ha : a.valid) {r t : ℝ≥0} (h : r ≤ t) : a.extent s r ≤ a.extent s t := by
  refine csSup_le_csSup (N29_3M.bddAbove_S ha.1 (sign_or s) t) ⟨0, N29_3M.zero_mem_S ha.2.1 r⟩ ?_
  rintro x ⟨hx, u, hu, he⟩
  exact ⟨hx, u, ⟨hu.1, hu.2.trans h⟩, he⟩

/-- Free boundary values lie strictly outside the driver. -/
theorem Drv.lt_Bv (h : Drv a u W T) (ht : t ≤ T) (hy : a.extent s t < s.sign * y) :
    s.sign * W t < s.sign * Bv a t y := by
  have hmono := edge_sInf (s := s) (t := t) h.val
  obtain ⟨r, hr, hry⟩ := exists_between hy
  -- strict monotonicity beyond the extent
  have hst : s.sign * Bv a t (s.sign * r) < s.sign * Bv a t y := by
    have hfr : ∀ x : ℝ, a.extent s t < s.sign * x → ∃ ρ > 0, Disjoint (ball (x : ℂ) ρ) (Kf a t) :=
      fun x hx => free h.val hx
    rcases sign_or s with hs | hs
    · have := N29_3R.strictMonoOn_bv (hull h.val t) (mapOut h.val t) (convex_Ioi (a.extent s t))
        (fun x hx => hfr x (by rw [hs, one_mul]; exact hx))
      rw [hs, one_mul] at hry hy ⊢
      rw [one_mul, one_mul]
      exact this hr hy hry
    · have := N29_3R.strictMonoOn_bv (hull h.val t) (mapOut h.val t) (convex_Iio (-a.extent s t))
        (fun x hx => hfr x (by rw [hs, neg_one_mul]; have : x < -_ := hx; linarith))
      rw [hs, neg_one_mul] at hry hy ⊢
      rw [neg_one_mul, neg_one_mul, neg_lt_neg_iff]
      exact this (show y < _ by linarith) (show -r < _ by linarith) (by linarith)
  have hed : s.sign * a.edge s t ≤ s.sign * Bv a t (s.sign * r) := by
    rw [hmono.2]
    exact csInf_le hmono.1 ⟨r, hr, rfl⟩
  have hW : s.sign * W t ≤ s.sign * a.edge s t := by
    have := h.mem t ht
    cases s <;> simp [Side.sign] <;> [exact this.1; exact this.2]
  linarith

theorem mark_of_free (ha : a.valid) (hx : a.extent s t < s.sign * x) : a.mark s x t = Bv a t x := by
  have h1 : |x| = s.sign * x := by
    rw [← abs_of_nonneg ((extent_nonneg ha s t).trans hx.le), abs_mul, abs_sign, one_mul]
  unfold HalfPath.mark
  rw [if_neg (by rw [h1]; exact not_le.2 hx), surv_eq ha hx]

/-- **Points beyond the extent are alive.** -/
theorem Drv.alive (h : Drv a u W T) (ht : t ≤ T) (hy : a.extent s t < s.sign * y) :
    Alive (fun r => s.sign * u r) (s.sign * y) (a.cap t) := by
  have huc : Continuous (fun r => s.sign * u r) := continuous_const.mul h.c
  have hy0 : 0 < s.sign * y := (extent_nonneg h.val s t).trans_lt hy
  have hex : ∀ r ≤ t, a.extent s r < s.sign * y := fun r hr => (extent_mono h.val hr).trans_lt hy
  have hWc : ContinuousOn W (Icc 0 t) := by
    refine ((h.c.comp (NNReal.continuous_coe.comp (cap_cont h.val))).continuousOn).congr fun r hr => ?_
    exact (h.eq r (hr.2.trans ht)).symm
  obtain ⟨r₀, hr₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn ⟨0, by simp⟩
    (f := fun r => s.sign * a.mark s y r - s.sign * W r)
    ((continuous_const.mul (mark_cont h.val hy0.le)).continuousOn.sub (continuousOn_const.mul hWc))
  have hc : 0 < s.sign * a.mark s y r₀ - s.sign * W r₀ := by
    rw [mark_of_free h.val (hex r₀ hr₀.2)]
    linarith [h.lt_Bv (hr₀.2.trans ht) (hex r₀ hr₀.2)]
  have h0 : Alive (fun r => s.sign * u r) (s.sign * y) 0 := by
    rw [alive_zero_iff, h.z]; simpa using hy0
  refine h0.of_forall_le_cflow huc le_rfl hc fun v hv hal => ?_
  obtain ⟨r, hr, rfl⟩ := exists_time h.val hv
  have h1 := h.val_eq (hr.trans ht) (hex r hr) hal
  have h2 := hmin (show r ∈ Icc 0 t from ⟨zero_le, hr⟩)
  simp only [mem_ofPred_eq] at h2
  rw [mark_of_free h.val (hex r hr)] at h2
  rw [gImg, h.eq r (hr.trans ht)] at h1
  linarith

/-- **Points up to the extent are swallowed.** -/
theorem Drv.not_alive (h : Drv a u W T) (ht : t ≤ T) {y : ℝ} (hy : y ≤ a.extent s t) :
    ¬ Alive (fun r => s.sign * u r) y (a.cap t) := by
  intro hal
  have huc : Continuous (fun r => s.sign * u r) := continuous_const.mul h.c
  have hκ : (0 : ℝ) ≤ a.cap t := NNReal.coe_nonneg _
  have hy0 : 0 < y := by
    have := alive_zero_iff.1 (hal.mono hκ)
    rw [h.z] at this; simpa using this
  obtain ⟨r, hr, him, hre⟩ := (le_extent_iff h.val s t (hy0.trans_le hy)).1 le_rfl
  have hal2 := hal.of_le huc (hy.trans hre) hκ
  have hsol := sgn_sol s (hal2.isPosSol huc)
  obtain ⟨δ, hδ, hlow⟩ := exists_two_mul_le_norm_of_isForwardSol hκ hsol
  have hηr : a.η r = (((a.η r).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hr0 : 0 < r := by
    rcases eq_or_lt_of_le (zero_le (a := r)) with h' | h'
    · rw [← h', h.val.2.1] at hre; simp at hre; linarith
    · exact h'
  -- a nearby point of the path in the upper half-plane
  set E := Real.exp (2 / δ ^ 2 * (a.cap t : ℝ))
  have hE : 0 < E := Real.exp_pos _
  have hev : ∀ᶠ v in 𝓝 r, ‖a.η v - (((a.η r).re : ℝ) : ℂ)‖ * E < δ := by
    have hc : Continuous fun v => ‖a.η v - (((a.η r).re : ℝ) : ℂ)‖ * E :=
      ((h.val.1.sub continuous_const).norm).mul continuous_const
    refine hc.tendsto r |>.eventually_lt_const ?_
    rw [← hηr, sub_self, norm_zero, zero_mul]; exact hδ
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, hr0⟩
  obtain ⟨v, hv1, hv2⟩ := h.val.2.2.2.2.exists_between hl
  have hvH : 0 < (a.η v).im := hv1
  have hnot := not_mem_fwdHull_of_isForwardSol h.c hsol hδ hlow hvH (hsub ⟨hv2.1, hv2.2.le⟩)
  refine hnot ?_
  rw [← h.hullE t ht]
  exact ⟨hvH, Or.inl (subset_closure ⟨v, ⟨zero_le, hv2.2.le.trans hr.2⟩, rfl⟩)⟩

/-- **Marks are geometric images of the real flow.** -/
theorem Drv.mark_eq (h : Drv a u W T) (ht : t ≤ T) (hx : 0 ≤ s.sign * x) :
    s.sign * a.mark s x t = rightImg (fun r => s.sign * u r) (s.sign * x) (a.cap t) := by
  have huc : Continuous (fun r => s.sign * u r) := continuous_const.mul h.c
  have hκ : (0 : ℝ) ≤ a.cap t := NNReal.coe_nonneg _
  rcases lt_or_ge (a.extent s t) (s.sign * x) with hlt | hge
  · rw [mark_of_free h.val hlt, rightImg_eq_gImg huc hκ (h.alive ht hlt), h.val_eq ht hlt (h.alive ht hlt)]
  · have h1 : |x| = s.sign * x := by
      rw [← abs_of_nonneg hx, abs_mul, abs_sign, one_mul]
    unfold HalfPath.mark
    rw [if_pos (by rw [h1]; exact hge), (edge_sInf h.val).2, rightImg]
    congr 1
    ext g
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr' : a.extent s t < s.sign * (s.sign * r) := by rw [sgn_mul]; exact hr
      have h2 := h.alive ht hr'
      have h3 := h.val_eq ht hr' h2
      rw [sgn_mul] at h2 h3
      exact ⟨r, hge.trans_lt hr, h2, h3⟩
    · rintro ⟨r, hr, hal, rfl⟩
      have hr' : a.extent s t < r := by
        by_contra hle
        exact h.not_alive ht (not_lt.1 hle) hal
      have h2 : a.extent s t < s.sign * (s.sign * r) := by rw [sgn_mul]; exact hr'
      have h3 := h.val_eq ht h2 (by rwa [sgn_mul])
      rw [sgn_mul] at h3
      exact ⟨r, hr', h3.symm⟩

theorem mark_zero (ha : a.valid) : a.mark s 0 t = a.edge s t := by
  unfold HalfPath.mark; rw [if_pos (by rw [abs_zero]; exact extent_nonneg ha s t)]

theorem Drv.edge_eq (h : Drv a u W T) (ht : t ≤ T) :
    s.sign * a.edge s t = rightImg (fun r => s.sign * u r) 0 (a.cap t) := by
  rw [← mark_zero h.val, h.mark_eq ht (by simp), mul_zero]

end IGBlueprint.Lib.N29_4Fin
