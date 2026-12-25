import IGBlueprint.Lib.PrintedR4AOffDefs
import IGBlueprint.Meetings
import IGBlueprint.RegularStarts
import IGBlueprint.Lib.N27_1_LocalFlatten
import IGBlueprint.Lib.N29_12FinSep

/-! # A passage through a lift of a curve is a crossing pair -/

set_option autoImplicit false

open Set Filter Topology IGBlueprint

/-! Route: `pcW h u = exp (-re u) - max 0 (-sin (im u)) / h` is positive exactly on the domain. The line through the lift
follows it until `pcW` falls to a small level and then goes horizontally to the right, where `pcW` decreases strictly.
So no disc and no logarithm of a ray is needed. -/

namespace IGBlueprint.R4AOffPass

open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

/-- `exp (-x) - max 0 (-sin y) / h` for `u = x + iy`: positive exactly on the domain. -/
noncomputable def pcW (h : ℝ) (u : ℂ) : ℝ := Real.exp (-u.re) - max 0 (-Real.sin u.im) / h

theorem pcW_cont (h : ℝ) : Continuous (pcW h) := by
  have h1 : Continuous fun u : ℂ => Real.exp (-u.re) :=
    Real.continuous_exp.comp Complex.continuous_re.neg
  have h2 : Continuous fun u : ℂ => max 0 (-Real.sin u.im) :=
    continuous_const.max (Real.continuous_sin.comp Complex.continuous_im).neg
  exact h1.sub (h2.div_const h)

theorem pcW_le {h : ℝ} (hh : 0 < h) (u : ℂ) : pcW h u ≤ Real.exp (-u.re) := by
  have h1 : 0 ≤ max 0 (-Real.sin u.im) / h := div_nonneg (le_max_left _ _) hh.le
  unfold pcW
  linarith

theorem pcW_ge {h : ℝ} (hh : 0 < h) (u : ℂ) : Real.exp (-u.re) - h⁻¹ ≤ pcW h u := by
  have h1 : max 0 (-Real.sin u.im) ≤ 1 :=
    max_le zero_le_one (by linarith [Real.neg_one_le_sin u.im])
  have h2 : max 0 (-Real.sin u.im) / h ≤ h⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_pos.2 hh).le h1
  unfold pcW
  linarith

theorem pc_mem {h : ℝ} (hh : 0 < h) (u : ℂ) : -h < (Complex.exp u).im ↔ 0 < pcW h u := by
  have hX : 0 < Real.exp u.re := Real.exp_pos _
  have hY : 0 < Real.exp (-u.re) := Real.exp_pos _
  have hXY : Real.exp (-u.re) * Real.exp u.re = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Complex.exp_im]
  constructor
  · intro h1
    have h2 : max 0 (-Real.sin u.im) < Real.exp (-u.re) * h := by
      refine max_lt (mul_pos hY hh) ?_
      have h3 : Real.exp (-u.re) * (-(Real.exp u.re * Real.sin u.im)) < Real.exp (-u.re) * h :=
        mul_lt_mul_of_pos_left (by linarith) hY
      have e : Real.exp (-u.re) * (-(Real.exp u.re * Real.sin u.im)) = -Real.sin u.im := by
        rw [mul_neg, ← mul_assoc, hXY, one_mul]
      rwa [e] at h3
    have h4 := (div_lt_iff₀ hh).2 h2
    unfold pcW
    linarith
  · intro h1
    unfold pcW at h1
    have h2 : max 0 (-Real.sin u.im) < Real.exp (-u.re) * h := (div_lt_iff₀ hh).1 (by linarith)
    have h3 : -Real.sin u.im < Real.exp (-u.re) * h := (le_max_right _ _).trans_lt h2
    have h4 : Real.exp u.re * -Real.sin u.im < Real.exp u.re * (Real.exp (-u.re) * h) :=
      mul_lt_mul_of_pos_left h3 hX
    have e : Real.exp u.re * (Real.exp (-u.re) * h) = h := by
      rw [← mul_assoc, mul_comm (Real.exp u.re), hXY, one_mul]
    rw [e, mul_neg] at h4
    linarith

/-! ## Translation by `2πij` -/

theorem pc_shift (u : ℂ) (j : ℤ) : u + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
    u + (((j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

theorem pc_shift_re (u : ℂ) (j : ℤ) :
    (u + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).re = u.re := by
  rw [pc_shift, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem pc_shift_im (u : ℂ) (j : ℤ) :
    (u + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = u.im + j * (2 * Real.pi) := by
  rw [pc_shift, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]

theorem pcW_shift (h : ℝ) (u : ℂ) (j : ℤ) :
    pcW h (u + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = pcW h u := by
  unfold pcW
  rw [pc_shift_re, pc_shift_im, Real.sin_add_int_mul_two_pi]

/-! ## Segments -/

theorem pc_line {E : Set ℂ} (p q : ℂ) (hE : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ u : ℂ,
    u.re = p.re + s * (q.re - p.re) → u.im = p.im + s * (q.im - p.im) → u ∈ E) :
    JoinedIn E p q := by
  have hc : Continuous fun s : ℝ => p + (s : ℂ) * (q - p) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine JoinedIn.ofLine (f := fun s : ℝ => p + (s : ℂ) * (q - p)) hc.continuousOn ?_ ?_ ?_
  · show p + ((0 : ℝ) : ℂ) * (q - p) = p
    rw [Complex.ofReal_zero, zero_mul, add_zero]
  · show p + ((1 : ℝ) : ℂ) * (q - p) = q
    rw [Complex.ofReal_one, one_mul, add_sub_cancel]
  · rintro _ ⟨s, hs, rfl⟩
    refine hE s hs.1 hs.2 _ ?_ ?_
    · show (p + (s : ℂ) * (q - p)).re = p.re + s * (q.re - p.re)
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]
    · show (p + (s : ℂ) * (q - p)).im = p.im + s * (q.im - p.im)
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im]

theorem pcW_anti {h : ℝ} {u w : ℂ} (him : u.im = w.im) (hre : u.re ≤ w.re) : pcW h w ≤ pcW h u := by
  have h1 : Real.exp (-w.re) ≤ Real.exp (-u.re) := Real.exp_le_exp.2 (by linarith)
  unfold pcW
  rw [him]
  linarith

theorem pcW_anti_lt {h : ℝ} {u w : ℂ} (him : u.im = w.im) (hre : u.re < w.re) : pcW h w < pcW h u := by
  have h1 : Real.exp (-w.re) < Real.exp (-u.re) := Real.exp_lt_exp.2 (by linarith)
  unfold pcW
  rw [him]
  linarith

/-- On the vertical line `re = log δ` the distance to the lower boundary is at least `1/δ - 1/h`. -/
theorem pcW_log {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) {u : ℂ} (hu : u.re = Real.log δ) :
    δ⁻¹ - h⁻¹ ≤ pcW h u := by
  have h1 := pcW_ge hh u
  rw [hu, Real.exp_neg, Real.exp_log hδ] at h1
  exact h1

/-! ## Paths and sides -/

/-- A path in the domain stays at a positive distance from the lower boundary. -/
theorem pc_level {h : ℝ} (hh : 0 < h) {G : Set ℂ} {p w : ℂ}
    (hj : JoinedIn ({u : ℂ | -h < (Complex.exp u).im} \ G) p w) :
    ∃ m : ℝ, 0 < m ∧ JoinedIn ({u : ℂ | m < pcW h u} \ G) p w := by
  have hc : IsCompact (range hj.somePath) := isCompact_range hj.somePath.continuous
  obtain ⟨z, hzr, hz⟩ := hc.exists_isMinOn (range_nonempty _) (pcW_cont h).continuousOn
  obtain ⟨t, ht⟩ := hzr
  have hpos : 0 < pcW h z := by
    rw [← ht]
    exact (pc_mem hh _).1 (hj.somePath_mem t).1
  refine ⟨pcW h z / 2, by linarith, hj.somePath, fun s => ⟨?_, (hj.somePath_mem s).2⟩⟩
  have h1 : pcW h z ≤ pcW h (hj.somePath s) := isMinOn_iff.1 hz _ (mem_range_self s)
  show pcW h z / 2 < pcW h (hj.somePath s)
  linarith

/-- A path that stays in the union of two disjoint open sets stays in one of them. -/
theorem pc_stay {E S S' : Set ℂ} (hS : IsOpen S) (hS' : IsOpen S') (hd : Disjoint S S') (hcov : E ⊆ S ∪ S')
    {a b : ℂ} (hj : JoinedIn E a b) (ha : a ∈ S) : b ∈ S := by
  have h1 : IsPreconnected (range hj.somePath) := isPreconnected_range hj.somePath.continuous
  have h2 : range hj.somePath ⊆ S ∪ S' := by
    rintro _ ⟨t, rfl⟩
    exact hcov (hj.somePath_mem t)
  have ha' : a ∈ range hj.somePath := ⟨0, hj.somePath.source⟩
  have hb' : b ∈ range hj.somePath := ⟨1, hj.somePath.target⟩
  have h3 : range hj.somePath ⊆ S :=
    IsPreconnected.subset_left_of_subset_union hS hS' hd h2 ⟨a, ha', ha⟩ h1
  exact h3 hb'

/-- The horizontal segment from `re = log δ` to `p`, followed by a path from `p` to `w`, off a line. -/
theorem pc_joined {h δ ε : ℝ} {Γ : Set ℂ} {f : ℝ → ℂ} {p w : ℂ} (hp : Real.log δ ≤ p.re)
    (hpΓ : ∀ q ∈ Γ, Real.log δ ≤ q.re → q.im ≠ p.im)
    (hrange : ∀ q ∈ range f, ε < pcW h q → q ∈ Γ) (hj : JoinedIn ({u : ℂ | ε < pcW h u} \ Γ) p w) :
    JoinedIn (range f)ᶜ (⟨Real.log δ, p.im⟩ : ℂ) w := by
  have hpW : ε < pcW h p := hj.source_mem.1
  have j1 : JoinedIn (range f)ᶜ (⟨Real.log δ, p.im⟩ : ℂ) p := by
    refine pc_line _ _ fun s hs0 hs1 u hre him => ?_
    have hre' : u.re = Real.log δ + s * (p.re - Real.log δ) := hre
    have him' : u.im = p.im := by
      have h1 : u.im = p.im + s * (p.im - p.im) := him
      rw [h1, sub_self, mul_zero, add_zero]
    have h2 : 0 ≤ s * (p.re - Real.log δ) := mul_nonneg hs0 (by linarith)
    have h3 : 0 ≤ (1 - s) * (p.re - Real.log δ) := mul_nonneg (by linarith) (by linarith)
    have h4 : Real.log δ ≤ u.re := by rw [hre']; linarith
    have h5 : u.re ≤ p.re := by rw [hre']; linarith
    have h6 : pcW h p ≤ pcW h u := pcW_anti him' h5
    intro hu
    exact hpΓ u (hrange u hu (by linarith)) h4 him'
  have hsub : ({u : ℂ | ε < pcW h u} \ Γ) ⊆ (range f)ᶜ := fun u hu hur => hu.2 (hrange u hur hu.1)
  exact j1.trans (hj.mono hsub)

/-- A point below the lift is on the lower side of each line that is in the lift above a small level. -/
theorem pc_down {h δ A : ℝ} (hδ : 0 < δ) (hδh : δ < h) {Γ : Set ℂ} {w : ℂ}
    (hs : IGBlueprint.R4AOff.Side h δ Γ (fun s => s < A) w) (hwin : ∀ q ∈ Γ, Real.log δ ≤ q.re → A ≤ q.im) :
    w ∉ Γ ∧ ∃ m : ℝ, 0 < m ∧ ∀ ε : ℝ, ε < m → ∀ f : ℝ → ℂ, ProperLine f →
      (∀ q ∈ range f, ε < pcW h q → q ∈ Γ) → w ∈ downSet f := by
  have hh : 0 < h := hδ.trans hδh
  obtain ⟨p, -, hp2, hp3, hpj⟩ := hs
  have hp3' : p.im < A := hp3
  refine ⟨hpj.target_mem.2, ?_⟩
  obtain ⟨m, hm, hmj⟩ := pc_level hh hpj
  have h2 : h⁻¹ < δ⁻¹ := inv_strictAnti₀ hδ hδh
  refine ⟨min m (δ⁻¹ - h⁻¹), lt_min hm (by linarith), fun ε hε f hf hrange => ?_⟩
  have he1 : ε < m := lt_of_lt_of_le hε (min_le_left _ _)
  have he2 : ε < δ⁻¹ - h⁻¹ := lt_of_lt_of_le hε (min_le_right _ _)
  have hsub : ({u : ℂ | m < pcW h u} \ Γ) ⊆ ({u : ℂ | ε < pcW h u} \ Γ) :=
    fun u hu => ⟨lt_trans he1 hu.1, hu.2⟩
  have hJ : JoinedIn (range f)ᶜ (⟨Real.log δ, p.im⟩ : ℂ) w :=
    pc_joined hp2 (fun q hq hqr he => by linarith [hwin q hq hqr]) hrange (hmj.mono hsub)
  have hstart : (⟨Real.log δ, p.im⟩ : ℂ) ∈ downSet f := by
    refine hf.mem_downSet_of_ray fun t ht hr => ?_
    have hre : ((⟨Real.log δ, p.im⟩ : ℂ) - (t : ℂ) * Complex.I).re = Real.log δ := by
      rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero]
    have him : ((⟨Real.log δ, p.im⟩ : ℂ) - (t : ℂ) * Complex.I).im = p.im - t := by
      rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have h3 := pcW_log hh hδ hre
    have h4 := hwin _ (hrange _ hr (by linarith)) hre.ge
    rw [him] at h4
    linarith
  obtain ⟨hU, hD, hdisj, hcov, -⟩ := hf.sides
  exact pc_stay hD hU hdisj.symm (by rw [union_comm]; exact hcov.symm.subset) hJ hstart

/-- A point above the lift is on the upper side of each line that is in the lift above a small level. -/
theorem pc_up {h δ B : ℝ} (hδ : 0 < δ) (hδh : δ < h) {Γ : Set ℂ} {w : ℂ}
    (hs : IGBlueprint.R4AOff.Side h δ Γ (fun s => B < s) w) (hwin : ∀ q ∈ Γ, Real.log δ ≤ q.re → q.im ≤ B) :
    w ∉ Γ ∧ ∃ m : ℝ, 0 < m ∧ ∀ ε : ℝ, ε < m → ∀ f : ℝ → ℂ, ProperLine f →
      (∀ q ∈ range f, ε < pcW h q → q ∈ Γ) → w ∈ upSet f := by
  have hh : 0 < h := hδ.trans hδh
  obtain ⟨p, -, hp2, hp3, hpj⟩ := hs
  have hp3' : B < p.im := hp3
  refine ⟨hpj.target_mem.2, ?_⟩
  obtain ⟨m, hm, hmj⟩ := pc_level hh hpj
  have h2 : h⁻¹ < δ⁻¹ := inv_strictAnti₀ hδ hδh
  refine ⟨min m (δ⁻¹ - h⁻¹), lt_min hm (by linarith), fun ε hε f hf hrange => ?_⟩
  have he1 : ε < m := lt_of_lt_of_le hε (min_le_left _ _)
  have he2 : ε < δ⁻¹ - h⁻¹ := lt_of_lt_of_le hε (min_le_right _ _)
  have hsub : ({u : ℂ | m < pcW h u} \ Γ) ⊆ ({u : ℂ | ε < pcW h u} \ Γ) :=
    fun u hu => ⟨lt_trans he1 hu.1, hu.2⟩
  have hJ : JoinedIn (range f)ᶜ (⟨Real.log δ, p.im⟩ : ℂ) w :=
    pc_joined hp2 (fun q hq hqr he => by linarith [hwin q hq hqr]) hrange (hmj.mono hsub)
  have hstart : (⟨Real.log δ, p.im⟩ : ℂ) ∈ upSet f := by
    refine hf.mem_upSet_of_ray fun t ht hr => ?_
    have hre : ((⟨Real.log δ, p.im⟩ : ℂ) + (t : ℂ) * Complex.I).re = Real.log δ := by
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    have him : ((⟨Real.log δ, p.im⟩ : ℂ) + (t : ℂ) * Complex.I).im = p.im + t := by
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have h3 := pcW_log hh hδ hre
    have h4 := hwin _ (hrange _ hr (by linarith)) hre.ge
    rw [him] at h4
    linarith
  obtain ⟨hU, hD, hdisj, hcov, -⟩ := hf.sides
  exact pc_stay hU hD hdisj hcov.symm.subset hJ hstart

/-! ## The proper line through the lift -/

/-- Follow the curve until its distance to the lower boundary is at most `ε`, then go right. The translate by `κ` of
this path is a proper line which is in the translated curve above the level `ε`. -/
theorem pc_proper {h : ℝ} (hh : 0 < h) {v : ℝ → ℂ} (hv : ContinuousOn v (Ioi 0)) (hinj : InjOn v (Ioi 0))
    (hstart : Tendsto (fun t => (v t).re) (𝓝[>] (0:ℝ)) atBot) {ε : ℝ}
    (hleave : ∃ t : ℝ, 0 < t ∧ pcW h (v t) < ε) {κ : ℂ} (hκ : κ.re = 0)
    (hκW : ∀ u : ℂ, pcW h (u + κ) = pcW h u) :
    ∃ (f : ℝ → ℂ) (T : ℝ), ProperLine f ∧ (∀ r : ℝ, Real.exp r ≤ T → f r = v (Real.exp r) + κ) ∧
      ∀ r : ℝ, ε < pcW h (f r) → Real.exp r < T := by
  -- near the time `0` the curve is above the level
  have hbig : ∀ᶠ t in 𝓝[>] (0:ℝ), ε < pcW h (v t) := by
    have h1 : Tendsto (fun t => Real.exp (-(v t).re)) (𝓝[>] (0:ℝ)) atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp hstart)
    filter_upwards [h1.eventually (eventually_gt_atTop (ε + h⁻¹))] with t ht
    have h2 := pcW_ge hh (v t)
    linarith
  obtain ⟨t0, ht0, ht0'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hbig
  have ht00 : 0 < t0 := ht0
  have hnear : ∀ t : ℝ, 0 < t → t < t0 → ε < pcW h (v t) := fun t h1 h2 => ht0' ⟨h1, h2⟩
  obtain ⟨t1, ht1, ht1'⟩ := hleave
  have ht01 : t0 ≤ t1 := by
    by_contra hc
    have h1 := hnear t1 ht1 (not_le.1 hc)
    linarith
  -- the first time `T` at the level
  have hsubI : Icc t0 t1 ⊆ Ioi (0:ℝ) := fun t ht => lt_of_lt_of_le ht00 ht.1
  have hWv : ContinuousOn (fun t => pcW h (v t)) (Icc t0 t1) :=
    (pcW_cont h).comp_continuousOn (hv.mono hsubI)
  have hcl : IsClosed (Icc t0 t1 ∩ (fun t => pcW h (v t)) ⁻¹' Iic ε) :=
    hWv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcp : IsCompact (Icc t0 t1 ∩ (fun t => pcW h (v t)) ⁻¹' Iic ε) :=
    isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨T, hT, hTl⟩ := hcp.exists_isLeast ⟨t1, ⟨ht01, le_rfl⟩, ht1'.le⟩
  have hT0 : 0 < T := hsubI hT.1
  have hTW : pcW h (v T) ≤ ε := hT.2
  have hlt : ∀ t : ℝ, 0 < t → t < T → ε < pcW h (v t) := by
    intro t h0 h1
    rcases lt_or_ge t t0 with k | k
    · exact hnear t h0 k
    · by_contra hc
      have k2 : t ∈ Icc t0 t1 ∩ (fun t => pcW h (v t)) ⁻¹' Iic ε := ⟨⟨k, h1.le.trans hT.1.2⟩, not_lt.1 hc⟩
      have k3 : T ≤ t := hTl k2
      linarith
  -- the line
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, ∀ r : ℝ,
      f r = v (min (Real.exp r) T) + ((max (Real.exp r - T) 0 : ℝ) : ℂ) + κ :=
    ⟨fun r => v (min (Real.exp r) T) + ((max (Real.exp r - T) 0 : ℝ) : ℂ) + κ, fun _ => rfl⟩
  have f1 : ∀ r : ℝ, Real.exp r ≤ T → f r = v (Real.exp r) + κ := by
    intro r hr
    rw [hf r, min_eq_left hr, max_eq_right (by linarith), Complex.ofReal_zero, add_zero]
  have f2 : ∀ r : ℝ, T ≤ Real.exp r → f r = v T + ((Real.exp r - T : ℝ) : ℂ) + κ := by
    intro r hr
    rw [hf r, min_eq_right hr, max_eq_left (by linarith)]
  have f2re : ∀ r : ℝ, T ≤ Real.exp r → (f r).re = (v T).re + (Real.exp r - T) := by
    intro r hr
    rw [f2 r hr, Complex.add_re, Complex.add_re, Complex.ofReal_re, hκ, add_zero]
  have f2im : ∀ r : ℝ, T ≤ Real.exp r → (v T + κ).im = (f r).im := by
    intro r hr
    rw [f2 r hr, Complex.add_im, Complex.add_im, Complex.add_im, Complex.ofReal_im, add_zero]
  have hvre : (v T + κ).re = (v T).re := by rw [Complex.add_re, hκ, add_zero]
  have W1 : ∀ r : ℝ, Real.exp r < T → ε < pcW h (f r) := by
    intro r hr
    rw [f1 r hr.le, hκW]
    exact hlt _ (Real.exp_pos r) hr
  have W2 : ∀ r : ℝ, T < Real.exp r → pcW h (f r) < pcW h (v T) := by
    intro r hr
    rw [← hκW (v T)]
    refine pcW_anti_lt (f2im r hr.le) ?_
    rw [hvre, f2re r hr.le]
    linarith
  have key : ∀ r r' : ℝ, Real.exp r ≤ T → T < Real.exp r' → f r ≠ f r' := by
    intro r r' h1 h2 e
    have a := W2 r' h2
    rw [← e] at a
    rcases h1.lt_or_eq with k | k
    · have b := W1 r k
      linarith
    · rw [f1 r h1, hκW, k] at a
      exact lt_irrefl _ a
  have hfc : Continuous f := by
    have h1 : Continuous fun r : ℝ => v (min (Real.exp r) T) :=
      hv.comp_continuous (Real.continuous_exp.min continuous_const) fun r => lt_min (Real.exp_pos r) hT0
    have h2 : Continuous fun r : ℝ => ((max (Real.exp r - T) 0 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((Real.continuous_exp.sub continuous_const).max continuous_const)
    have h3 : Continuous fun r : ℝ => v (min (Real.exp r) T) + ((max (Real.exp r - T) 0 : ℝ) : ℂ) + κ :=
      (h1.add h2).add continuous_const
    exact h3.congr fun r => (hf r).symm
  have hfi : Function.Injective f := by
    intro r r' e
    rcases le_or_gt (Real.exp r) T with a | a <;> rcases le_or_gt (Real.exp r') T with b | b
    · rw [f1 r a, f1 r' b] at e
      have e' : v (Real.exp r) = v (Real.exp r') := add_right_cancel e
      exact Real.exp_injective (hinj (Real.exp_pos r) (Real.exp_pos r') e')
    · exact absurd e (key r r' a b)
    · exact absurd e.symm (key r' r b a)
    · have e3 : (f r).re = (f r').re := congrArg Complex.re e
      rw [f2re r a.le, f2re r' b.le] at e3
      exact Real.exp_injective (by linarith)
  have hlo : Tendsto (Complex.re ∘ f) atBot atBot := by
    have h1 : Tendsto (fun r : ℝ => (v (Real.exp r)).re) atBot atBot :=
      hstart.comp Real.tendsto_exp_atBot_nhdsGT
    have h2 : ∀ᶠ r : ℝ in atBot, Real.exp r < T := Real.tendsto_exp_atBot.eventually (gt_mem_nhds hT0)
    refine h1.congr' ?_
    filter_upwards [h2] with r hr
    show (v (Real.exp r)).re = (f r).re
    rw [f1 r hr.le, Complex.add_re, hκ, add_zero]
  have hhi : Tendsto (Complex.re ∘ f) atTop atTop := by
    have h1 : Tendsto (fun r : ℝ => (v T).re + (Real.exp r + -T)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ (-T) Real.tendsto_exp_atTop)
    have h2 : ∀ᶠ r : ℝ in atTop, T ≤ Real.exp r := Real.tendsto_exp_atTop.eventually (eventually_ge_atTop T)
    refine h1.congr' ?_
    filter_upwards [h2] with r hr
    show (v T).re + (Real.exp r + -T) = (f r).re
    rw [f2re r hr]
    ring
  refine ⟨f, T, ⟨hfc, hfi, hlo, hhi⟩, f1, fun r hr => ?_⟩
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with k | k
  · have a := W2 r k
    linarith
  · rw [f1 r k.ge, hκW, ← k] at hr
    linarith

/-! ## The last time on the first side -/

/-- A path from one side of `L` to the other, which never runs along `L`, switches sides at some time. -/
theorem pc_switch {u : ℝ → ℂ} (hu : Continuous u) {S S' L : Set ℂ} (hS : IsOpen S) (hS' : IsOpen S')
    (hd : Disjoint S S') (hcov : S ∪ S' = Lᶜ) {x y : ℝ} (hxy : x < y) (hx : u x ∈ S) (hy : u y ∈ S')
    (hrun : ∀ t₁ t₂ : ℝ, x ≤ t₁ → t₁ < t₂ → t₂ ≤ y → ¬∀ t ∈ Icc t₁ t₂, u t ∈ L) :
    ∃ τ ∈ Ioo x y, u τ ∈ L ∧ (∃ᶠ t in 𝓝[<] τ, u t ∈ S) ∧ ∃ᶠ t in 𝓝[>] τ, u t ∈ S' := by
  have hdis : ∀ z : ℂ, z ∈ S → z ∉ S' := fun z a b => Set.disjoint_left.1 hd a b
  have hA : ({t : ℝ | t ∈ Icc x y ∧ u t ∈ S} : Set ℝ).Nonempty := ⟨x, ⟨le_rfl, hxy.le⟩, hx⟩
  have hb : BddAbove {t : ℝ | t ∈ Icc x y ∧ u t ∈ S} := ⟨y, fun t ht => ht.1.2⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, IsLUB {t : ℝ | t ∈ Icc x y ∧ u t ∈ S} τ := ⟨_, isLUB_csSup hA hb⟩
  have h1 : x ≤ τ := hτ.1 ⟨⟨le_rfl, hxy.le⟩, hx⟩
  have h2 : τ ≤ y := hτ.2 fun t ht => ht.1.2
  have habove : ∀ t : ℝ, τ < t → t ≤ y → u t ∉ S := by
    intro t h3 h4 h5
    have h6 : t ≤ τ := hτ.1 ⟨⟨h1.trans h3.le, h4⟩, h5⟩
    linarith
  have hτS : u τ ∉ S := by
    intro m
    have hne : τ ≠ y := fun e => hdis _ m (by rw [e]; exact hy)
    have hlt : τ < y := lt_of_le_of_ne h2 hne
    have k1 : ∀ᶠ t in 𝓝[>] τ, u t ∈ S :=
      (hu.continuousAt.eventually_mem (hS.mem_nhds m)).filter_mono nhdsWithin_le_nhds
    have k2 : ∀ᶠ t in 𝓝[>] τ, t ∈ Ioo τ y := Ioo_mem_nhdsGT hlt
    obtain ⟨t, ht1, ht2⟩ := (k1.and k2).exists
    exact habove t ht2.1 ht2.2.le ht1
  have hτS' : u τ ∉ S' := by
    intro m
    have k1 : ∀ᶠ t in 𝓝 τ, u t ∈ S' := hu.continuousAt.eventually_mem (hS'.mem_nhds m)
    obtain ⟨d, hd0, hdd⟩ := Metric.eventually_nhds_iff.1 k1
    have hlt : τ - d < τ := by linarith
    obtain ⟨t, ht, k2, k3⟩ := hτ.exists_between hlt
    have k4 : dist t τ < d := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact hdis _ ht.2 (hdd k4)
  have hL : u τ ∈ L := by
    by_contra k
    have k1 : u τ ∈ S ∪ S' := by
      rw [hcov]
      exact k
    rcases k1 with k1 | k1
    · exact hτS k1
    · exact hτS' k1
  have hxτ : x < τ := lt_of_le_of_ne h1 fun e => hτS (by rw [← e]; exact hx)
  have hτy : τ < y := lt_of_le_of_ne h2 fun e => hτS' (by rw [e]; exact hy)
  refine ⟨τ, ⟨hxτ, hτy⟩, hL, ?_, ?_⟩
  · intro hev
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    have hl' : l < τ := hl
    obtain ⟨t, ht, k2, k3⟩ := hτ.exists_between hl'
    have hne : t ≠ τ := fun e => hτS (by rw [← e]; exact ht.2)
    have k4 : ¬ u t ∈ S := hsub ⟨k2, lt_of_le_of_ne k3 hne⟩
    exact k4 ht.2
  · intro hev
    obtain ⟨l, hl, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    have hl' : τ < l := hl
    obtain ⟨b, hb1, hb2, hb3⟩ : ∃ b : ℝ, τ < b ∧ b ≤ l ∧ b ≤ y :=
      ⟨min l y, lt_min hl' hτy, min_le_left _ _, min_le_right _ _⟩
    refine hrun (τ + (b - τ) / 3) (τ + 2 * (b - τ) / 3) (by linarith) (by linarith) (by linarith) ?_
    intro t ht
    have t1 : τ + (b - τ) / 3 ≤ t := ht.1
    have t2 : t ≤ τ + 2 * (b - τ) / 3 := ht.2
    have k4 : ¬ u t ∈ S' := hsub ⟨by linarith, by linarith⟩
    have k5 : u t ∉ S := habove t (by linarith) (by linarith)
    by_contra k
    have k1 : u t ∈ S ∪ S' := by
      rw [hcov]
      exact k
    rcases k1 with k1 | k1
    · exact k5 k1
    · exact k4 k1

/-! ## The crossing pair -/

theorem pc_finish {h : ℝ} {v : ℝ → ℂ} {G : Passage} {c : ℝ → ℝ} (hc : ContinuousOn c (Ioi 0))
    (hcm : StrictMonoOn c (Ioi 0)) (hG : ∀ t : ℝ, 0 < t → G.pos (c t) = Complex.exp (v t))
    (hGarc : ∀ t : ℝ, 0 < t → G.localArc (c t)) {a : OffRay} (ha : Continuous a.u)
    (haarc : ∀ t : ℝ, 0 < t → a.passage.localArc t)
    (hmerge : ∀ (j : ℤ) (t₁ t₂ r : ℝ), 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ r →
      (∀ t ∈ Icc t₁ t₂, a.u t ∈ IGBlueprint.R4AOff.liftSet v j) → a.u r ∈ IGBlueprint.R4AOff.liftSet v j)
    {j : ℤ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) {ε T : ℝ} {f : ℝ → ℂ} (hf : ProperLine f)
    (hf1 : ∀ r : ℝ, Real.exp r ≤ T → f r = v (Real.exp r) + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
    (hfT : ∀ r : ℝ, ε < pcW h (f r) → Real.exp r < T)
    (hrange : ∀ q ∈ range f, ε < pcW h q → q ∈ IGBlueprint.R4AOff.liftSet v j)
    (hWu : ∀ t ∈ Icc x y, ε < pcW h (a.u t)) {S S' : Set ℂ} (hS : SidePair f S S')
    (hxS : a.u x ∈ S) (hyS : a.u y ∈ S') (hyΓ : a.u y ∉ IGBlueprint.R4AOff.liftSet v j) :
    ∃ s τ : ℝ, 0 < s ∧ τ ∈ Ioo x y ∧ v s + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = a.u τ ∧
      (c s, τ) ∈ G.crossPairs a.passage := by
  obtain ⟨hSo, hSo', hd, hcov⟩ := hS.props hf
  obtain ⟨τ, hτ, hτL, hl, hr⟩ := pc_switch ha hSo hSo' hd hcov hxy hxS hyS
    (fun t₁ t₂ h1 h12 h2 hall => hyΓ (hmerge j t₁ t₂ y (hx.trans h1) h12 h2 fun t ht =>
      hrange _ (hall t ht) (hWu t ⟨h1.trans ht.1, ht.2.trans h2⟩)))
  obtain ⟨r, hr0⟩ := hτL
  have hrT : Real.exp r < T := by
    refine hfT r ?_
    rw [hr0]
    exact hWu τ ⟨hτ.1.le, hτ.2.le⟩
  have hs : 0 < Real.exp r := Real.exp_pos r
  have hpos : ∀ r' : ℝ, Real.exp r' ≤ T → Complex.exp (f r') = G.pos (c (Real.exp r')) := by
    intro r' h1
    rw [hf1 r' h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hG _ (Real.exp_pos r')]
  obtain ⟨F, hF⟩ := IGBlueprint.Lib.N27_1.exists_flattening (hGarc _ hs)
  have hF' := hF
  obtain ⟨hF1, hF0, N, hN, hNm, hN0⟩ := hF'
  have hstr : F.straight (IGBlueprint.Lib.N28_4Fin.pass (IGBlueprint.Lib.N29_12Fin.ex f)) r := by
    refine ⟨hF1, ?_, {r' : ℝ | Real.exp r' < T ∧ c (Real.exp r') ∈ N}, ?_, ?_, ?_⟩
    · show F.F (Complex.exp (f r)) = 0
      rw [hpos r hrT.le]
      exact hF0
    · have k1 : {r' : ℝ | Real.exp r' < T} ∈ 𝓝 r :=
        (isOpen_lt Real.continuous_exp continuous_const).mem_nhds hrT
      have k2 : ContinuousAt (fun r' : ℝ => c (Real.exp r')) r :=
        ContinuousAt.comp (f := Real.exp) (g := c) (hc.continuousAt (Ioi_mem_nhds hs))
          Real.continuous_exp.continuousAt
      have k3 : ∀ᶠ r' in 𝓝 r, c (Real.exp r') ∈ N := k2.eventually_mem hN
      filter_upwards [k1, k3] with r' a1 a2
      exact ⟨a1, a2⟩
    · intro p hp q hq hpq
      show (F.F (Complex.exp (f p))).re < (F.F (Complex.exp (f q))).re
      rw [hpos p hp.1.le, hpos q hq.1.le]
      exact hNm hp.2 hq.2 (hcm (Real.exp_pos p) (Real.exp_pos q) (Real.exp_lt_exp.2 hpq))
    · intro p hp
      show (F.F (Complex.exp (f p))).im = 0
      rw [hpos p hp.1.le]
      exact hN0 _ hp.2
  obtain ⟨σ, hσ, Wn, hWn, hsgn⟩ := IGBlueprint.Lib.N29_12Fin.signed_sides hf hstr hS
  rw [hr0] at hWn
  have hWτ : ∀ᶠ t in 𝓝 τ, a.u t ∈ Wn := ha.continuousAt.eventually_mem hWn
  have hl' : ∃ᶠ t in 𝓝[<] τ, 0 < σ * (F.F (Complex.exp (a.u t))).im :=
    (hl.and_eventually (hWτ.filter_mono nhdsWithin_le_nhds)).mono fun t ht => (hsgn _ ht.2).1.2 ht.1
  have hr' : ∃ᶠ t in 𝓝[>] τ, σ * (F.F (Complex.exp (a.u t))).im < 0 :=
    (hr.and_eventually (hWτ.filter_mono nhdsWithin_le_nhds)).mono fun t ht => (hsgn _ ht.2).2.2 ht.1
  have hsw : ∃ e : IGBlueprint.Side, F.switched e a.passage τ := by
    rcases hσ with hσ | hσ
    · refine ⟨IGBlueprint.Side.left, hl'.mono fun t ht => ?_, hr'.mono fun t ht => ?_⟩
      · show 0 < -(-1 : ℝ) * (F.F (Complex.exp (a.u t))).im
        rw [hσ] at ht
        linarith
      · show 0 < -(1 : ℝ) * (F.F (Complex.exp (a.u t))).im
        rw [hσ] at ht
        linarith
    · refine ⟨IGBlueprint.Side.right, hl'.mono fun t ht => ?_, hr'.mono fun t ht => ?_⟩
      · show 0 < -(1 : ℝ) * (F.F (Complex.exp (a.u t))).im
        rw [hσ] at ht
        linarith
      · show 0 < -(-1 : ℝ) * (F.F (Complex.exp (a.u t))).im
        rw [hσ] at ht
        linarith
  obtain ⟨e, he⟩ := hsw
  have hmeet : G.pos (c (Real.exp r)) = a.passage.pos τ := by
    show G.pos (c (Real.exp r)) = Complex.exp (a.u τ)
    rw [← hr0, hpos r hrT.le]
  refine ⟨Real.exp r, τ, hs, hτ, ?_, e, ⟨hGarc _ hs, haarc τ (lt_of_le_of_lt hx hτ.1), hmeet⟩, F, hF, he⟩
  rw [← hf1 r hrT.le]
  exact hr0

end IGBlueprint.R4AOffPass

namespace IGBlueprint.R4AOff

open IGBlueprint.Lib.N29_1 (ProperLine)

/-- `G` is a traversal whose position, after the change of time `c`, is `exp ∘ v`; `a` is a path with a continuous
logarithm `a.u`. If `a.u` goes from one side of a lift of `v` to the other between the times `x` and `y`, and if
`a.u` never leaves that lift after running along a piece of it, then `G` and `a` cross at a time in `(x, y)`. -/
theorem passage_is_counted (h δ A B : ℝ) (hδ : 0 < δ) (hδh : δ < h)
    (v : ℝ → ℂ) (hv : ContinuousOn v (Ioi 0)) (hinj : InjOn v (Ioi 0))
    (hstart : Tendsto (fun t => (v t).re) (𝓝[>] (0:ℝ)) atBot)
    (hleaves : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ Real.exp (-(v t).re) - max 0 (-Real.sin (v t).im) / h < ε)
    (hwin : ∀ t : ℝ, 0 < t → Real.log δ ≤ (v t).re → (v t).im ∈ Icc A B)
    (G : Passage) (c : ℝ → ℝ) (hc : ContinuousOn c (Ioi 0)) (hcm : StrictMonoOn c (Ioi 0))
    (hG : ∀ t : ℝ, 0 < t → G.pos (c t) = Complex.exp (v t))
    (hGarc : ∀ t : ℝ, 0 < t → G.localArc (c t))
    (a : OffRay) (ha : Continuous a.u) (haarc : ∀ t : ℝ, 0 < t → a.passage.localArc t)
    (hmem : ∀ t : ℝ, 0 ≤ t → -h < (Complex.exp (a.u t)).im)
    (hmerge : ∀ (j : ℤ) (t₁ t₂ r : ℝ), 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ r →
      (∀ t ∈ Icc t₁ t₂, a.u t ∈ liftSet v j) → a.u r ∈ liftSet v j)
    (j : ℤ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hpass : Passes h δ A B v a.u j x y) :
    ∃ s τ : ℝ, 0 < s ∧ τ ∈ Ioo x y ∧ v s + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = a.u τ ∧
      (c s, τ) ∈ G.crossPairs a.passage := by
  have hh : 0 < h := hδ.trans hδh
  have hκre : ((j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).re = 0 := by
    have h1 := IGBlueprint.R4AOffPass.pc_shift_re 0 j
    rwa [zero_add, Complex.zero_re] at h1
  -- the lift above `re = log δ` lies in the strip
  have hwin' : ∀ q ∈ liftSet v j, Real.log δ ≤ q.re →
      A + 2 * Real.pi * j ≤ q.im ∧ q.im ≤ B + 2 * Real.pi * j := by
    rintro q ⟨t, ht, rfl⟩ hq
    have hq' : Real.log δ ≤ (v t + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).re := hq
    show A + 2 * Real.pi * j ≤ (v t + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im ∧
      (v t + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im ≤ B + 2 * Real.pi * j
    rw [IGBlueprint.R4AOffPass.pc_shift_re] at hq'
    rw [IGBlueprint.R4AOffPass.pc_shift_im]
    have h1 := hwin t ht hq'
    have h2 : A ≤ (v t).im := h1.1
    have h3 : (v t).im ≤ B := h1.2
    constructor <;> linarith
  -- the path between the two times stays above a positive level
  obtain ⟨m0, hm0, hm0'⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc x y, m ≤ IGBlueprint.R4AOffPass.pcW h (a.u t) := by
    have hcW : ContinuousOn (fun t => IGBlueprint.R4AOffPass.pcW h (a.u t)) (Icc x y) :=
      ((IGBlueprint.R4AOffPass.pcW_cont h).comp ha).continuousOn
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hxy.le) hcW
    exact ⟨IGBlueprint.R4AOffPass.pcW h (a.u t), (IGBlueprint.R4AOffPass.pc_mem hh _).1 (hmem t (hx.trans ht.1)), fun s hs => isMinOn_iff.1 hmin s hs⟩
  -- the line, for a small level
  have hline : ∀ m : ℝ, 0 < m → ∃ (ε : ℝ) (f : ℝ → ℂ) (T : ℝ), ε < m0 ∧ ε < m ∧ ProperLine f ∧
      (∀ r : ℝ, Real.exp r ≤ T → f r = v (Real.exp r) + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) ∧
      (∀ r : ℝ, ε < IGBlueprint.R4AOffPass.pcW h (f r) → Real.exp r < T) ∧
      ∀ q ∈ range f, ε < IGBlueprint.R4AOffPass.pcW h q → q ∈ liftSet v j := by
    intro m hm
    have hε : 0 < min m0 m / 2 := by
      have h1 : 0 < min m0 m := lt_min hm0 hm
      linarith
    have h2 : min m0 m ≤ m0 := min_le_left _ _
    have h3 : min m0 m ≤ m := min_le_right _ _
    obtain ⟨f, T, hf, hf1, hfT⟩ := IGBlueprint.R4AOffPass.pc_proper hh hv hinj hstart (hleaves _ hε) hκre
      (fun u => IGBlueprint.R4AOffPass.pcW_shift h u j)
    refine ⟨min m0 m / 2, f, T, by linarith, by linarith, hf, hf1, hfT, ?_⟩
    rintro q ⟨r, rfl⟩ hq
    exact ⟨Real.exp r, Real.exp_pos r, (hf1 r (hfT r hq).le).symm⟩
  rcases hpass with ⟨hb, hu⟩ | ⟨hu, hb⟩
  · obtain ⟨-, m1, hm1, hdown⟩ := IGBlueprint.R4AOffPass.pc_down hδ hδh hb fun q hq hqr => (hwin' q hq hqr).1
    obtain ⟨hyΓ, m2, hm2, hup⟩ := IGBlueprint.R4AOffPass.pc_up hδ hδh hu fun q hq hqr => (hwin' q hq hqr).2
    obtain ⟨ε, f, T, he0, he, hf, hf1, hfT, hrange⟩ := hline (min m1 m2) (lt_min hm1 hm2)
    exact IGBlueprint.R4AOffPass.pc_finish hc hcm hG hGarc ha haarc hmerge hx hxy hf hf1 hfT hrange
      (fun t ht => lt_of_lt_of_le he0 (hm0' t ht)) (Or.inr ⟨rfl, rfl⟩)
      (hdown ε (lt_of_lt_of_le he (min_le_left _ _)) f hf hrange)
      (hup ε (lt_of_lt_of_le he (min_le_right _ _)) f hf hrange) hyΓ
  · obtain ⟨hyΓ, m1, hm1, hdown⟩ := IGBlueprint.R4AOffPass.pc_down hδ hδh hb fun q hq hqr => (hwin' q hq hqr).1
    obtain ⟨-, m2, hm2, hup⟩ := IGBlueprint.R4AOffPass.pc_up hδ hδh hu fun q hq hqr => (hwin' q hq hqr).2
    obtain ⟨ε, f, T, he0, he, hf, hf1, hfT, hrange⟩ := hline (min m1 m2) (lt_min hm1 hm2)
    exact IGBlueprint.R4AOffPass.pc_finish hc hcm hG hGarc ha haarc hmerge hx hxy hf hf1 hfT hrange
      (fun t ht => lt_of_lt_of_le he0 (hm0' t ht)) (Or.inl ⟨rfl, rfl⟩)
      (hup ε (lt_of_lt_of_le he (min_le_right _ _)) f hf hrange)
      (hdown ε (lt_of_lt_of_le he (min_le_left _ _)) f hf hrange) hyΓ

/-- At most `N` crossing pairs: no `N + 1` successive passages. -/
theorem few_passages (h δ A B : ℝ) (hδ : 0 < δ) (hδh : δ < h)
    (v : ℝ → ℂ) (hv : ContinuousOn v (Ioi 0)) (hinj : InjOn v (Ioi 0))
    (hstart : Tendsto (fun t => (v t).re) (𝓝[>] (0:ℝ)) atBot)
    (hleaves : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ Real.exp (-(v t).re) - max 0 (-Real.sin (v t).im) / h < ε)
    (hwin : ∀ t : ℝ, 0 < t → Real.log δ ≤ (v t).re → (v t).im ∈ Icc A B)
    (G : Passage) (c : ℝ → ℝ) (hc : ContinuousOn c (Ioi 0)) (hcm : StrictMonoOn c (Ioi 0))
    (hG : ∀ t : ℝ, 0 < t → G.pos (c t) = Complex.exp (v t))
    (hGarc : ∀ t : ℝ, 0 < t → G.localArc (c t))
    (a : OffRay) (ha : Continuous a.u) (haarc : ∀ t : ℝ, 0 < t → a.passage.localArc t)
    (hmem : ∀ t : ℝ, 0 ≤ t → -h < (Complex.exp (a.u t)).im)
    (hmerge : ∀ (j : ℤ) (t₁ t₂ r : ℝ), 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ r →
      (∀ t ∈ Icc t₁ t₂, a.u t ∈ liftSet v j) → a.u r ∈ liftSet v j)
    (N : ℕ) (hN : (G.crossPairs a.passage).encard ≤ (N : ℕ∞)) :
    ¬∃ (x y : Fin (N + 1) → ℝ) (j : Fin (N + 1) → ℤ),
      (∀ i, 0 ≤ x i ∧ x i < y i) ∧ (∀ i k, i < k → y i ≤ x k) ∧
        ∀ i, Passes h δ A B v a.u (j i) (x i) (y i) := by
  rintro ⟨x, y, j, hxy, hord, hp⟩
  have hex : ∀ i : Fin (N + 1), ∃ p : ℝ × ℝ, p ∈ G.crossPairs a.passage ∧ p.2 ∈ Ioo (x i) (y i) := by
    intro i
    obtain ⟨s, τ, -, hτ, -, hpair⟩ := passage_is_counted h δ A B hδ hδh v hv hinj hstart hleaves hwin G c hc hcm
      hG hGarc a ha haarc hmem hmerge (j i) (x i) (y i) (hxy i).1 (hxy i).2 (hp i)
    exact ⟨(c s, τ), hpair, hτ⟩
  choose P hP hPi using hex
  have hlt : ∀ i k : Fin (N + 1), i < k → (P i).2 < (P k).2 := by
    intro i k hik
    have h1 : (P i).2 < y i := (hPi i).2
    have h2 : x k < (P k).2 := (hPi k).1
    have h3 := hord i k hik
    linarith
  have hinjP : Function.Injective P := by
    intro i k e
    rcases lt_trichotomy i k with h1 | h1 | h1
    · have h2 := hlt i k h1
      rw [e] at h2
      exact absurd h2 (lt_irrefl _)
    · exact h1
    · have h2 := hlt k i h1
      rw [e] at h2
      exact absurd h2 (lt_irrefl _)
  have hsub : P '' (univ : Set (Fin (N + 1))) ⊆ G.crossPairs a.passage := by
    rintro _ ⟨i, -, rfl⟩
    exact hP i
  have h1 : (P '' (univ : Set (Fin (N + 1)))).encard = ((N + 1 : ℕ) : ℕ∞) := by
    rw [hinjP.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have h2 : ((N + 1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) := by
    rw [← h1]
    exact (Set.encard_le_encard hsub).trans hN
  have h3 : N + 1 ≤ N := by exact_mod_cast h2
  omega

end IGBlueprint.R4AOff

#print axioms IGBlueprint.R4AOff.passage_is_counted
#print axioms IGBlueprint.R4AOff.few_passages
