import IGBlueprint.Lib.N77_0Root
import IGBlueprint.Lib.N36_2FinWidDck
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N19_4Add
import IGBlueprint.Lib.N61_1F

/-! Node 77.0: dilations preserve the resampling properties and the winding rates of an ordered
pair. A dilation is a real shift of the log plane, so every clause is carried by a homeomorphism of
the compactified log plane applied to lifts and to lens charts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.Lib.N77_0

open IGBlueprint IGBlueprint.Lib

/-! ### The real shift of the compactified log plane -/

def dep (x : ℝ) := max 0 (1 - |x|)

def rsf (c : ℝ) (w : ℂ) : ℂ :=
  ⟨N36_2Fin.ph c w.re,
    w.im + (dep (N36_2Fin.ph c w.re) - dep w.re) * max (-1) (min 1 (w.im / dep w.re))⟩

theorem ph_dep_pos {c x : ℝ} (h : 0 < dep x) : 0 < dep (N36_2Fin.ph c x) := by
  have hx : |x| < 1 := by
    unfold dep at h
    rcases lt_max_iff.1 h with h | h
    · exact absurd h (lt_irrefl _)
    · linarith
  have : |N36_2Fin.ph c x| < 1 := by
    unfold N36_2Fin.ph
    rw [if_pos hx]
    exact N29_5.abs_squeeze_lt _
  exact lt_max_of_lt_right (by linarith)

theorem dep_zero {c x : ℝ} (h : ¬0 < dep x) : N36_2Fin.ph c x = x ∧ dep x = 0 := by
  have h0 : dep x = 0 := le_antisymm (not_lt.1 h) (le_max_left _ _)
  have : 1 - |x| ≤ 0 := h0 ▸ le_max_right (0 : ℝ) (1 - |x|)
  exact ⟨N36_2Fin.ph_out (by linarith), h0⟩

theorem clamp_stretch {d d' y : ℝ} (hd : 0 < d) (hd' : 0 < d') :
    max (-1) (min 1 ((y + (d' - d) * max (-1) (min 1 (y / d))) / d'))
      = max (-1) (min 1 (y / d)) := by
  obtain ⟨t, rfl⟩ : ∃ t, y = d * t := ⟨y / d, by field_simp⟩
  have e : d * t / d = t := by field_simp
  rw [e]
  rcases le_or_gt 1 t with h1 | h1
  · have c : max (-1) (min 1 t) = 1 := by rw [min_eq_left h1, max_eq_right (by norm_num)]
    rw [c]
    have : 1 ≤ (d * t + (d' - d) * 1) / d' := by
      rw [le_div_iff₀ hd']
      nlinarith
    rw [min_eq_left this, max_eq_right (by norm_num)]
  rcases le_or_gt t (-1) with h2 | h2
  · have c : max (-1) (min 1 t) = -1 := by
      rw [min_eq_right (by linarith), max_eq_left h2]
    rw [c]
    have : (d * t + (d' - d) * -1) / d' ≤ -1 := by
      rw [div_le_iff₀ hd']
      nlinarith
    rw [min_eq_right (by linarith), max_eq_left this]
  · have c : max (-1) (min 1 t) = t := by rw [min_eq_right h1.le, max_eq_right h2.le]
    rw [c]
    have : (d * t + (d' - d) * t) / d' = t := by
      field_simp
      ring
    rw [this, c]

theorem rsf_neg (c : ℝ) (w : ℂ) : rsf (-c) (rsf c w) = w := by
  have hre : N36_2Fin.ph (-c) (rsf c w).re = w.re := N36_2Fin.ph_neg c w.re
  refine Complex.ext hre ?_
  have e : (rsf (-c) (rsf c w)).im = (rsf c w).im +
      (dep (N36_2Fin.ph (-c) (rsf c w).re) - dep (rsf c w).re) *
        max (-1) (min 1 ((rsf c w).im / dep (rsf c w).re)) := rfl
  rw [e, hre]
  have e1 : (rsf c w).re = N36_2Fin.ph c w.re := rfl
  have e2 : (rsf c w).im = w.im +
      (dep (N36_2Fin.ph c w.re) - dep w.re) * max (-1) (min 1 (w.im / dep w.re)) := rfl
  rw [e1, e2]
  by_cases h : 0 < dep w.re
  · rw [clamp_stretch h (ph_dep_pos h)]
    ring
  · obtain ⟨hp, h0⟩ := dep_zero (c := c) h
    rw [hp, h0]
    ring

theorem continuous_rsf (c : ℝ) : Continuous (rsf c) := by
  have hdep : Continuous dep := continuous_const.max (continuous_const.sub continuous_abs)
  have hA : Continuous fun w : ℂ => dep w.re := hdep.comp Complex.continuous_re
  have hB : Continuous fun w : ℂ => dep (N36_2Fin.ph c w.re) :=
    hdep.comp ((N36_2Fin.continuous_ph c).comp Complex.continuous_re)
  set T : ℂ → ℝ := fun w =>
    (dep (N36_2Fin.ph c w.re) - dep w.re) * max (-1) (min 1 (w.im / dep w.re)) with hT
  have hTc : Continuous T := by
    refine continuous_iff_continuousAt.2 fun w₀ => ?_
    by_cases h : dep w₀.re = 0
    · have h0 : T w₀ = 0 := by
        simp only [hT, (dep_zero (c := c) (x := w₀.re) (by rw [h]; exact lt_irrefl _)).1,
          sub_self, zero_mul]
      have hb : ∀ w, ‖T w‖ ≤ ‖dep (N36_2Fin.ph c w.re) - dep w.re‖ := fun w => by
        rw [hT, norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hl : Tendsto (fun w => ‖dep (N36_2Fin.ph c w.re) - dep w.re‖) (𝓝 w₀) (𝓝 0) := by
        have := (((hB.sub hA).norm).tendsto w₀)
        simpa only [Pi.sub_apply, (dep_zero (c := c) (x := w₀.re) (by rw [h]; exact lt_irrefl _)).1,
          sub_self, norm_zero] using this
      show Tendsto T (𝓝 w₀) (𝓝 (T w₀))
      rw [h0]
      exact squeeze_zero_norm hb hl
    · exact ((hB.sub hA).continuousAt).mul
        (continuousAt_const.max (continuousAt_const.min
          (Complex.continuous_im.continuousAt.div hA.continuousAt h)))
  have e : rsf c = fun w =>
      ((N36_2Fin.ph c w.re : ℝ) : ℂ) + ((w.im + T w : ℝ) : ℂ) * Complex.I := by
    funext w
    refine Complex.ext ?_ ?_ <;> simp [rsf, hT]
  rw [e]
  exact (Complex.continuous_ofReal.comp ((N36_2Fin.continuous_ph c).comp Complex.continuous_re)).add
    ((Complex.continuous_ofReal.comp (Complex.continuous_im.add hTc)).mul continuous_const)

def rsH (c : ℝ) : ℂ ≃ₜ ℂ where
  toFun := rsf c
  invFun := rsf (-c)
  left_inv := rsf_neg c
  right_inv := fun w => by have := rsf_neg (-c) w; rwa [neg_neg] at this
  continuous_toFun := continuous_rsf c
  continuous_invFun := continuous_rsf (-c)

theorem rsf_packed (c : ℝ) (z : ℂ) :
    (rsH c).onePointCongr (packed z) = packed (z + c) := by
  show (pt (rsf c (N29_5Fin.pk z)) : Sph) = pt (N29_5Fin.pk (z + c))
  refine congrArg pt ?_
  have hx := N29_5.abs_squeeze_lt z.re
  have hx' := N29_5.abs_squeeze_lt (z.re + c)
  have hy := N29_5.abs_squeeze_lt z.im
  have hre : (N29_5Fin.pk z).re = squeeze z.re := by simp [N29_5Fin.pk]
  have him : (N29_5Fin.pk z).im = (1 - |squeeze z.re|) * squeeze z.im := by
    simp [N29_5Fin.pk]
  have hd : dep (squeeze z.re) = 1 - |squeeze z.re| := max_eq_right (by linarith)
  have hd' : dep (squeeze (z.re + c)) = 1 - |squeeze (z.re + c)| := max_eq_right (by linarith)
  have h0 : (1 - |squeeze z.re|) ≠ 0 := by linarith [hx]
  have hq : (1 - |squeeze z.re|) * squeeze z.im / (1 - |squeeze z.re|) = squeeze z.im := by
    field_simp
  have hcl : max (-1) (min 1 (squeeze z.im)) = squeeze z.im := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    rw [min_eq_right h2.le, max_eq_right h1.le]
  refine Complex.ext ?_ ?_
  · show N36_2Fin.ph c (N29_5Fin.pk z).re = _
    rw [hre, N36_2Fin.ph_squeeze]
    simp [N29_5Fin.pk]
  · show (N29_5Fin.pk z).im + _ = _
    rw [hre, him, N36_2Fin.ph_squeeze, hd, hd', hq, hcl]
    simp [N29_5Fin.pk]
    ring

/-- A homeomorphism of the sphere which shifts the compactified log plane by `κ`. -/
structure Shift (κ : ℂ) (e : ℝ) (S : Sph ≃ₜ Sph) : Prop where
  packed : ∀ z, S (packed z) = packed (z + κ)
  neg : S (pt (-1)) = pt (-1)
  pos : S (pt 1) = pt 1
  e_pos : 0 < e
  exp : Complex.exp κ = (e : ℂ)

theorem Shift.symm {κ : ℂ} {e : ℝ} {S : Sph ≃ₜ Sph} (h : Shift κ e S) :
    Shift (-κ) e⁻¹ S.symm where
  packed := fun z => by
    rw [S.symm_apply_eq, h.packed, neg_add_cancel_right]
  neg := by rw [S.symm_apply_eq, h.neg]
  pos := by rw [S.symm_apply_eq, h.pos]
  e_pos := inv_pos.2 h.e_pos
  exp := by rw [Complex.exp_neg, h.exp, Complex.ofReal_inv]

theorem exists_shift {a : ℝ} (ha : 0 < a) (j : ℤ) :
    ∃ S : Sph ≃ₜ Sph, Shift (deck j (Real.log a : ℂ)) a S := by
  have hv : ∀ x : ℂ, 1 ≤ |x.re| → x.im = 0 → rsf (Real.log a) x = x := fun x hx h0 => by
    have hp : N36_2Fin.ph (Real.log a) x.re = x.re := N36_2Fin.ph_out hx
    refine Complex.ext hp ?_
    show x.im + (dep (N36_2Fin.ph (Real.log a) x.re) - dep x.re) * _ = x.im
    rw [hp, sub_self, zero_mul, add_zero]
  refine ⟨(N36_2Fin.dk j).trans (rsH (Real.log a)).onePointCongr, ⟨fun z => ?_, ?_, ?_, ha, ?_⟩⟩
  · show (rsH (Real.log a)).onePointCongr (N36_2Fin.dk j (packed z)) = _
    have e : N36_2Fin.dk j (packed z) = packed (deck j z) := N36_2Fin.dk_pk j z
    rw [e, rsf_packed]
    congr 1
    unfold deck
    ring
  · show (rsH (Real.log a)).onePointCongr (N36_2Fin.dk j (pt (-1))) = pt (-1)
    rw [(N36_2Fin.dk_vertex j).1]
    exact congrArg pt (hv (-1) (by simp) (by simp))
  · show (rsH (Real.log a)).onePointCongr (N36_2Fin.dk j (pt 1)) = pt 1
    rw [(N36_2Fin.dk_vertex j).2]
    exact congrArg pt (hv 1 (by simp) (by simp))
  · have e : Complex.exp (deck j (Real.log a : ℂ)) = Complex.exp (Real.log a : ℂ) :=
      N36_2Fin.exp_deck' j _
    rw [e, ← Complex.ofReal_exp, Real.exp_log ha]

/-! ### Exponentials of the vertices and of the diamond -/

theorem expPacked_packed0 (y : ℂ) : expPacked (packed y) = pt (Complex.exp y) := by
  have hm : ∀ w : ℂ, w ∉ N29_5.diamond → packed y ≠ pt w := fun w hw h => by
    rw [N29_5.packed_eq] at h
    exact hw (OnePoint.coe_injective h ▸ N29_5.dia_mem y)
  unfold expPacked
  rw [if_neg (hm _ N29_5.neg_one_notMem_diamond), if_neg (hm _ N29_5.one_notMem_diamond),
    N29_5.unpack_packed]

theorem expPacked_neg : expPacked (pt (-1)) = pt 0 := if_pos rfl

theorem expPacked_pos : expPacked (pt 1) = pole := by
  have h : (pt 1 : Sph) ≠ pt (-1) := fun h => by
    have := OnePoint.coe_injective h
    norm_num at this
  unfold expPacked
  rw [if_neg h, if_pos rfl]

def Vals1 (x : Sph) : Prop := x = pt (-1) ∨ x = pt 1 ∨ ∃ z, x = packed z

theorem expPacked_shift {κ : ℂ} {e : ℝ} {S : Sph ≃ₜ Sph} (h : Shift κ e S) {x : Sph}
    (hx : Vals1 x) : expPacked (S x) = dilation e (expPacked x) := by
  rcases hx with rfl | rfl | ⟨z, rfl⟩
  · rw [h.neg, expPacked_neg]
    show pt 0 = pt ((e : ℂ) * 0)
    rw [mul_zero]
  · rw [h.pos, expPacked_pos]
    rfl
  · rw [h.packed, expPacked_packed0, expPacked_packed0, Complex.exp_add, h.exp, mul_comm]
    rfl

/-! ### Lines moved by a shift -/

/-- `a'` is the line `a` run on another clock and shifted by `κ`. -/
structure Moved (κ : ℂ) (a a' : Passage) : Prop where
  line : a.line
  line' : a'.line
  pos : ∃ φ : ℝ ≃o ℝ, ∀ t, a'.pos t = a.pos (φ t) + κ

theorem line_of_proper {a : Passage} (h : N29_1.ProperLine a.pos) (hI : a.I = univ) : a.line :=
  ⟨hI, h.cont, h.inj, h.lo, h.hi⟩

theorem line_translate {a : Passage} (ha : a.line) (i : ℤ) : (a.translate i).line :=
  line_of_proper (proper_deck (proper_of_line ha) i) ha.1

theorem line_add {a : Passage} (ha : a.line) (κ : ℂ) :
    ({a with pos := fun t => a.pos t + κ} : Passage).line := by
  refine ⟨ha.1, ha.2.1.add continuous_const, fun s t h => ha.2.2.1 (add_right_cancel h), ?_, ?_⟩
  · exact tendsto_atBot_add_const_right _ κ.re ha.2.2.2.1
  · exact tendsto_atTop_add_const_right _ κ.re ha.2.2.2.2

theorem Moved.add {a : Passage} (ha : a.line) (κ : ℂ) :
    Moved κ a {a with pos := fun t => a.pos t + κ} :=
  ⟨ha, line_add ha κ, OrderIso.refl ℝ, fun _ => rfl⟩

theorem Moved.symm {κ : ℂ} {a a' : Passage} (h : Moved κ a a') : Moved (-κ) a' a := by
  obtain ⟨φ, hφ⟩ := h.pos
  refine ⟨h.line', h.line, φ.symm, fun t => ?_⟩
  rw [hφ, φ.apply_symm_apply, add_neg_cancel_right]

theorem Moved.translate {κ : ℂ} {a a' : Passage} (h : Moved κ a a') (i : ℤ) :
    Moved κ (a.translate i) (a'.translate i) := by
  obtain ⟨φ, hφ⟩ := h.pos
  refine ⟨line_translate h.line i, line_translate h.line' i, φ, fun t => ?_⟩
  show deck i (a'.pos t) = deck i (a.pos (φ t)) + κ
  rw [hφ]
  unfold deck
  ring

theorem Moved.range_eq {κ : ℂ} {a a' : Passage} (h : Moved κ a a') :
    range a'.pos = (fun z => z + κ) '' range a.pos := by
  obtain ⟨φ, hφ⟩ := h.pos
  have e : a'.pos = (fun z => z + κ) ∘ a.pos ∘ φ := funext hφ
  rw [e, range_comp, φ.surjective.range_comp]

theorem compl_range {κ : ℂ} {a a' : Passage} (h : Moved κ a a') :
    (range a'.pos)ᶜ = Homeomorph.addRight κ '' (range a.pos)ᶜ := by
  rw [h.range_eq, image_compl_eq (Homeomorph.addRight κ).bijective]
  rfl

/-- A line is bounded where its real part is. -/
theorem bound_in_strip {a : Passage} (ha : a.line) (R : ℝ) :
    ∃ M, ∀ t, |(a.pos t).re| ≤ R → ‖a.pos t‖ ≤ M := by
  obtain ⟨N1, h1⟩ := eventually_atBot.1 (ha.2.2.2.1.eventually (eventually_lt_atBot (-R)))
  obtain ⟨N2, h2⟩ := eventually_atTop.1 (ha.2.2.2.2.eventually (eventually_gt_atTop R))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := N1) (b := N2)).exists_bound_of_continuousOn
    ha.2.1.continuousOn
  refine ⟨M, fun t ht => hM t ⟨?_, ?_⟩⟩
  · by_contra hn
    have := h1 t (le_of_lt (not_le.1 hn))
    have := (abs_le.1 ht).1
    simp only [Function.comp_apply] at *
    linarith
  · by_contra hn
    have := h2 t (le_of_lt (not_le.1 hn))
    have := (abs_le.1 ht).2
    simp only [Function.comp_apply] at *
    linarith

/-- Far up or far down, the shifted base point is in the same component. -/
theorem base_comp {κ : ℂ} {a a' : Passage} (h : Moved κ a a') :
    ∃ Y : ℝ, ∀ y : ℝ, Y ≤ |y| →
      connectedComponentIn (range a'.pos)ᶜ (y * Complex.I)
        = connectedComponentIn (range a'.pos)ᶜ (((y - κ.im : ℝ) : ℂ) * Complex.I + κ) := by
  obtain ⟨M, hM⟩ := bound_in_strip h.line (2 * |κ.re|)
  refine ⟨M + |κ.im| + 1, fun y hy => connectedComponentIn_eq ?_⟩
  set S : Set ℂ := (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) '' uIcc 0 κ.re with hS
  have hSc : IsPreconnected S :=
    isPreconnected_uIcc.image _ (Complex.continuous_ofReal.add continuous_const).continuousOn
  have hsub : S ⊆ (range a'.pos)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hr
    rw [h.range_eq] at hr
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hr
    have hre : (a.pos s).re = t - κ.re := by
      have := congrArg Complex.re hs
      simp at this
      linarith
    have him : (a.pos s).im = y - κ.im := by
      have := congrArg Complex.im hs
      simp at this
      linarith
    have htb : |t| ≤ |κ.re| := by
      have := abs_sub_left_of_mem_uIcc ht
      simpa using this
    have hn := hM s (by
      rw [hre]
      have := abs_sub t κ.re
      linarith)
    have h1 := (Complex.abs_im_le_norm (a.pos s)).trans hn
    rw [him] at h1
    have := abs_sub_abs_le_abs_sub y κ.im
    linarith
  have h1 : (y : ℂ) * Complex.I ∈ S := ⟨0, left_mem_uIcc, by simp⟩
  have h2 : ((y - κ.im : ℝ) : ℂ) * Complex.I + κ ∈ S := by
    refine ⟨κ.re, right_mem_uIcc, ?_⟩
    refine Complex.ext ?_ ?_ <;> simp
  exact hSc.subset_connectedComponentIn h1 hsub h2

theorem side_mv {κ : ℂ} {a a' : Passage} (h : Moved κ a a') {l : Filter ℝ}
    (hl : Tendsto (fun y : ℝ => y - κ.im) l l) (hbig : ∀ Y : ℝ, ∀ᶠ y in l, Y ≤ |y|) {z : ℂ}
    (hz : ∀ᶠ y : ℝ in l, z ∈ connectedComponentIn (range a.pos)ᶜ (y * Complex.I)) :
    ∀ᶠ y : ℝ in l, z + κ ∈ connectedComponentIn (range a'.pos)ᶜ (y * Complex.I) := by
  obtain ⟨Y, hY⟩ := base_comp h
  filter_upwards [hl.eventually hz, hbig Y] with y hy hyY
  rw [hY y hyY, compl_range h]
  have hb : (((y - κ.im : ℝ)) : ℂ) * Complex.I ∈ (range a.pos)ᶜ :=
    connectedComponentIn_nonempty_iff.1 ⟨z, hy⟩
  have := (Homeomorph.addRight κ).image_connectedComponentIn hb
  change _ ∈ connectedComponentIn _ ((Homeomorph.addRight κ) _)
  rw [← this]
  exact ⟨z, hy, rfl⟩

theorem above_sub {κ : ℂ} {a a' : Passage} (h : Moved κ a a') {z : ℂ} (hz : z ∈ a.above) :
    z + κ ∈ a'.above :=
  side_mv h (tendsto_atTop_add_const_right atTop (-κ.im) tendsto_id)
    (fun Y => tendsto_abs_atTop_atTop.eventually_ge_atTop Y) hz

theorem below_sub {κ : ℂ} {a a' : Passage} (h : Moved κ a a') {z : ℂ} (hz : z ∈ a.below) :
    z + κ ∈ a'.below :=
  side_mv h (tendsto_atBot_add_const_right atBot (-κ.im) tendsto_id)
    (fun Y => tendsto_abs_atBot_atTop.eventually_ge_atTop Y) hz

theorem image_of_both {κ : ℂ} {A B : Set ℂ} (h1 : ∀ z ∈ A, z + κ ∈ B) (h2 : ∀ z ∈ B, z + -κ ∈ A) :
    B = (fun z => z + κ) '' A := by
  refine Subset.antisymm (fun z hz => ⟨z + -κ, h2 z hz, neg_add_cancel_right z κ⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h1 z hz

theorem above_mv {κ : ℂ} {a a' : Passage} (h : Moved κ a a') :
    a'.above = (fun z => z + κ) '' a.above :=
  image_of_both (fun _ => above_sub h) (fun _ => above_sub h.symm)

theorem below_mv {κ : ℂ} {a a' : Passage} (h : Moved κ a a') :
    a'.below = (fun z => z + κ) '' a.below :=
  image_of_both (fun _ => below_sub h) (fun _ => below_sub h.symm)

theorem gap_mv {κ : ℂ} {a a' c c' : Passage} (ha : Moved κ a a') (hc : Moved κ c c') :
    a'.gapRegion c' = (fun z => z + κ) '' a.gapRegion c := by
  show a'.above ∩ c'.below = (fun z => z + κ) '' (a.above ∩ c.below)
  rw [above_mv ha, below_mv hc, image_inter (add_left_injective κ)]

theorem lower_mv {κ : ℂ} {a a' b b' : Passage} (ha : Moved κ a a') (hb : Moved κ b b')
    (h : a.lower b) : a'.lower b' := by
  have hc : ∀ s : Set ℂ, (fun z => z + κ) '' closure s = closure ((fun z => z + κ) '' s) :=
    fun s => (Homeomorph.addRight κ).image_closure s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [below_mv ha, below_mv hb]
    exact image_mono h.1
  · rw [above_mv ha, above_mv hb]
    exact image_mono h.2.1
  · rw [ha.range_eq, below_mv hb, ← hc]
    exact image_mono h.2.2.1
  · rw [hb.range_eq, above_mv ha, ← hc]
    exact image_mono h.2.2.2

/-! ### Shared arcs -/

theorem clk_affine (φ : ℝ ≃o ℝ) {s u : ℝ} (hsu : s ≠ u) :
    N62_7Fin.Clk fun v => (φ (s + (u - s) * v) - φ s) / (φ u - φ s) := by
  set χ : ℝ → ℝ := fun v => (φ (s + (u - s) * v) - φ s) / (φ u - φ s) with hχ
  have hd : φ u - φ s ≠ 0 := sub_ne_zero.2 (φ.injective.ne hsu.symm)
  have h0 : χ 0 = 0 := by simp [hχ]
  have h1 : χ 1 = 1 := by
    have : s + (u - s) * 1 = u := by ring
    simp only [hχ, this, div_self hd]
  have hm : Monotone χ := by
    intro v w hvw
    rcases lt_or_gt_of_ne hsu with h | h
    · have : φ (s + (u - s) * v) ≤ φ (s + (u - s) * w) := φ.monotone (by
        nlinarith)
      exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.2 (φ.monotone h.le))
    · have : φ (s + (u - s) * w) ≤ φ (s + (u - s) * v) := φ.monotone (by
        nlinarith)
      exact div_le_div_of_nonpos_of_le (sub_nonpos.2 (φ.monotone h.le)) (by linarith)
  have hcont : Continuous χ :=
    ((φ.continuous.comp (by fun_prop)).sub continuous_const).div_const _
  refine ⟨hm.monotoneOn _, fun v hv => ⟨h0 ▸ hm hv.1, h1 ▸ hm hv.2⟩, fun y hy => ?_⟩
  have := intermediate_value_Icc (zero_le_one (α := ℝ)) hcont.continuousOn
  rw [h0, h1] at this
  exact this hy

theorem piece_mv {κ : ℂ} {a a' : Passage} (h : Moved κ a a') {φ : ℝ ≃o ℝ}
    (hφ : ∀ t, a'.pos t = a.pos (φ t) + κ) {s u : ℝ} (hsu : s ≠ u) :
    a'.piece s u = (a.piece (φ s) (φ u)).map (atInfinity fun z => z + κ) := by
  have hpt : Continuous fun z : ℂ => (pt z : Sph) := OnePoint.continuous_coe
  set F : ℝ → Sph := fun v => pt (a.pos (φ s + (φ u - φ s) * v)) with hF
  have hFc : Continuous F := hpt.comp (h.line.2.1.comp (by fun_prop))
  have hgc : Continuous (atInfinity fun z => z + κ) :=
    ((Homeomorph.addRight κ).onePointCongr).continuous
  have e : a.piece (φ s) (φ u) = Curve.ofFun F := rfl
  rw [e, N62_7Fin.map_ofFun hFc.continuousOn (hgc.comp hFc).continuousOn]
  refine N62_7Fin.ofFun_reparam (hgc.comp hFc).continuousOn (clk_affine φ hsu) fun v _ => ?_
  have hd : φ u - φ s ≠ 0 := sub_ne_zero.2 (φ.injective.ne hsu.symm)
  have e2 : φ s + (φ u - φ s) * ((φ (s + (u - s) * v) - φ s) / (φ u - φ s))
      = φ (s + (u - s) * v) := by
    field_simp
    ring
  show pt (a.pos (φ s + (φ u - φ s) * ((φ (s + (u - s) * v) - φ s) / (φ u - φ s))) + κ)
    = pt (a'.pos (s + (u - s) * v))
  rw [e2, hφ]

theorem sharedAny_mv {κ : ℂ} {a a' b b' : Passage} (ha : Moved κ a a') (hb : Moved κ b b')
    (h : a.sharedAny b) : a'.sharedAny b' := by
  obtain ⟨φ, hφ⟩ := ha.pos
  obtain ⟨ψ, hψ⟩ := hb.pos
  obtain ⟨s, -, u, -, t, -, v, -, hsu, htv, he⟩ := h
  have hsu' : φ.symm s < φ.symm u := φ.symm.strictMono hsu
  have htv' : ψ.symm t ≠ ψ.symm v := ψ.symm.injective.ne htv
  have ia : ∀ x : ℝ, x ∈ a'.I := fun x => by rw [ha.line'.1]; trivial
  have ib : ∀ x : ℝ, x ∈ b'.I := fun x => by rw [hb.line'.1]; trivial
  refine ⟨_, ia (φ.symm s), _, ia (φ.symm u), _, ib (ψ.symm t), _, ib (ψ.symm v), hsu', htv', ?_⟩
  rw [piece_mv ha hφ hsu'.ne, piece_mv hb hψ htv']
  simp only [OrderIso.apply_symm_apply]
  rw [he]

/-! ### The packed line -/

def chi (φ : ℝ ≃o ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1 else N29_5.logistic (φ (N29_5.logit u))

theorem chi_of_mem (φ : ℝ ≃o ℝ) {u : ℝ} (h : u ∈ Ioo (0 : ℝ) 1) :
    chi φ u = N29_5.logistic (φ (N29_5.logit u)) := by
  rw [chi, if_neg (not_le.2 h.1), if_neg (not_le.2 h.2)]

theorem chi_zero (φ : ℝ ≃o ℝ) : chi φ 0 = 0 := by simp [chi]

theorem chi_one (φ : ℝ ≃o ℝ) : chi φ 1 = 1 := by norm_num [chi]

theorem icc_cases {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : u = 0 ∨ u = 1 ∨ u ∈ Ioo (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hu.1 with h | h
  · exact Or.inl h.symm
  rcases eq_or_lt_of_le hu.2 with h' | h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr ⟨h, h'⟩)

theorem clk_chi (φ : ℝ ≃o ℝ) : N62_7Fin.Clk (chi φ) := by
  have hmaps : MapsTo (chi φ) (Icc 0 1) (Icc 0 1) := fun u hu => by
    rcases icc_cases hu with rfl | rfl | h
    · rw [chi_zero]; exact ⟨le_rfl, zero_le_one⟩
    · rw [chi_one]; exact ⟨zero_le_one, le_rfl⟩
    · rw [chi_of_mem φ h]; exact Ioo_subset_Icc_self (N29_5.logistic_mem _)
  refine ⟨fun u hu v hv huv => ?_, hmaps, fun y hy => ?_⟩
  · rcases icc_cases hu with rfl | rfl | h
    · rw [chi_zero]; exact (hmaps hv).1
    · rw [le_antisymm hv.2 huv]
    rcases icc_cases hv with rfl | rfl | h'
    · exact absurd huv (not_le.2 h.1)
    · rw [chi_one]; exact (hmaps hu).2
    rw [chi_of_mem φ h, chi_of_mem φ h']
    refine N29_5.strictMono_logistic.monotone (φ.monotone ?_)
    refine N29_5.strictMono_logistic.le_iff_le.1 ?_
    rwa [N29_5.logistic_logit h, N29_5.logistic_logit h']
  · rcases icc_cases hy with rfl | rfl | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, chi_zero φ⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, chi_one φ⟩
    have hm := N29_5.logistic_mem (φ.symm (N29_5.logit y))
    refine ⟨_, Ioo_subset_Icc_self hm, ?_⟩
    rw [chi_of_mem φ hm, N29_5.logit_logistic, φ.apply_symm_apply, N29_5.logistic_logit h]

theorem path_zero (f : ℝ → ℂ) : N29_5.packedPath f 0 = pt (-1) := by
  rw [N29_5.packedPath, N29_5.phi_zero]

theorem path_one (f : ℝ → ℂ) : N29_5.packedPath f 1 = pt 1 := by
  rw [N29_5.packedPath, N29_5.phi_one]

theorem path_mem (f : ℝ → ℂ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    N29_5.packedPath f u = packed (f (N29_5.logit u)) := by
  rw [N29_5.packedPath, N29_5.phi_of_mem f hu, N29_5.packed_eq]

theorem path_vals (f : ℝ → ℂ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Vals1 (N29_5.packedPath f u) := by
  rcases icc_cases hu with rfl | rfl | h
  · exact Or.inl (path_zero f)
  · exact Or.inr (Or.inl (path_one f))
  · exact Or.inr (Or.inr ⟨_, path_mem f h⟩)

theorem path_shift {κ : ℂ} {e : ℝ} {S : Sph ≃ₜ Sph} (hS : Shift κ e S) {f g : ℝ → ℂ}
    {φ : ℝ ≃o ℝ} (hφ : ∀ t, g t = f (φ t) + κ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    S (N29_5.packedPath f (chi φ u)) = N29_5.packedPath g u := by
  rcases icc_cases hu with rfl | rfl | h
  · rw [chi_zero, path_zero, path_zero, hS.neg]
  · rw [chi_one, path_one, path_one, hS.pos]
  · rw [chi_of_mem φ h, path_logistic, path_mem g h, hS.packed, hφ]

theorem packedLine_mv {κ : ℂ} {e : ℝ} {S : Sph ≃ₜ Sph} (hS : Shift κ e S) {a a' : Passage}
    (h : Moved κ a a') : a'.packedLine = a.packedLine.map S := by
  obtain ⟨φ, hφ⟩ := h.pos
  have hF := (packed_run h.line).1
  have hSF : ContinuousOn (fun u => S (N29_5.packedPath a.pos u)) (Icc 0 1) :=
    S.continuous.comp_continuousOn hF
  rw [N29_5.packedLine_eq, N29_5.packedLine_eq, N62_7Fin.map_ofFun hF hSF]
  exact N62_7Fin.ofFun_reparam hSF (clk_chi φ) fun u hu => path_shift hS hφ hu

/-- A clock change alone does not change the packed line. -/
theorem packedLine_clock {a a' : Passage} (h : Moved 0 a a') : a'.packedLine = a.packedLine := by
  obtain ⟨φ, hφ⟩ := h.pos
  have hF := (packed_run h.line).1
  rw [N29_5.packedLine_eq, N29_5.packedLine_eq]
  refine N62_7Fin.ofFun_reparam hF (clk_chi φ) fun u hu => ?_
  rcases icc_cases hu with rfl | rfl | hm
  · rw [chi_zero, path_zero, path_zero]
  · rw [chi_one, path_one, path_one]
  · rw [chi_of_mem φ hm, path_logistic, path_mem _ hm, hφ, add_zero]

/-! ### The projection of a line -/

def proj (f : ℝ → ℂ) (u : ℝ) : Sph := expPacked (N29_5.packedPath f u)

theorem proj_zero (f : ℝ → ℂ) : proj f 0 = pt 0 := by rw [proj, path_zero, expPacked_neg]

theorem proj_one (f : ℝ → ℂ) : proj f 1 = pole := by rw [proj, path_one, expPacked_pos]

theorem proj_mem (f : ℝ → ℂ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    proj f u = pt (Complex.exp (f (N29_5.logit u))) := by
  rw [proj, path_mem f hu, expPacked_packed0]

theorem continuousOn_proj {a : Passage} (ha : a.line) : ContinuousOn (proj a.pos) (Icc 0 1) := by
  have hpt : Continuous fun z : ℂ => (pt z : Sph) := OnePoint.continuous_coe
  intro u hu
  rcases icc_cases hu with rfl | rfl | h
  · rw [continuousWithinAt_Icc_iff_Ici zero_lt_one, ← continuousWithinAt_Ioi_iff_Ici]
    have h1 : Tendsto (fun v => Complex.exp (a.pos (N29_5.logit v))) (𝓝[>] 0) (𝓝 0) := by
      refine Complex.tendsto_exp_comap_re_atBot.comp ?_
      exact tendsto_comap_iff.2 (ha.2.2.2.1.comp N29_5.tendsto_logit_zero)
    show Tendsto (proj a.pos) (𝓝[>] 0) (𝓝 (proj a.pos 0))
    rw [proj_zero]
    refine ((hpt.tendsto 0).comp h1).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv
    exact (proj_mem a.pos hv).symm
  · rw [continuousWithinAt_Icc_iff_Iic zero_lt_one, ← continuousWithinAt_Iio_iff_Iic]
    have h1 : Tendsto (fun v => Complex.exp (a.pos (N29_5.logit v))) (𝓝[<] 1) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simp only [Complex.norm_exp]
      exact Real.tendsto_exp_atTop.comp (ha.2.2.2.2.comp N29_5.tendsto_logit_one)
    show Tendsto (proj a.pos) (𝓝[<] 1) (𝓝 (proj a.pos 1))
    rw [proj_one]
    have h2 : Tendsto (fun z : ℂ => (pt z : Sph)) (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    refine (h2.comp h1).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv
    exact (proj_mem a.pos hv).symm
  · have hl : ContinuousAt N29_5.logit u :=
      N29_5.continuousOn_logit.continuousAt (Ioo_mem_nhds h.1 h.2)
    have h1 : ContinuousAt (fun v => (pt (Complex.exp (a.pos (N29_5.logit v))) : Sph)) u :=
      hpt.continuousAt.comp (Complex.continuous_exp.continuousAt.comp
        (ha.2.1.continuousAt.comp hl))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds h.1 h.2] with v hv
    exact (proj_mem a.pos hv).symm

theorem map_expPacked {a : Passage} (ha : a.line) :
    a.packedLine.map expPacked = Curve.ofFun (proj a.pos) := by
  rw [N29_5.packedLine_eq]
  exact N62_7Fin.map_ofFun (packed_run ha).1 (continuousOn_proj ha)

theorem lifts_mv {κ : ℂ} {e : ℝ} {S : Sph ≃ₜ Sph} (hS : Shift κ e S) {a a' : Passage}
    (h : Moved κ a a') {A : Curve} (ha : a.lifts A) : a'.lifts (A.map (dilation e)) := by
  obtain ⟨φ, hφ⟩ := h.pos
  refine ⟨h.line', ?_⟩
  have hg : Continuous (dilation e) := N61_1.continuous_dilation hS.e_pos.ne'
  have hG := continuousOn_proj h.line
  have hgG : ContinuousOn (fun u => dilation e (proj a.pos u)) (Icc 0 1) :=
    hg.comp_continuousOn hG
  rw [map_expPacked h.line', ← ha.2, map_expPacked h.line, N62_7Fin.map_ofFun hG hgG]
  refine N62_7Fin.ofFun_reparam hgG (clk_chi φ) fun u hu => ?_
  show dilation e (expPacked (N29_5.packedPath a.pos (chi φ u))) = proj a'.pos u
  rw [← expPacked_shift hS (path_vals a.pos ((clk_chi φ).maps hu)), path_shift hS hφ hu]
  rfl

/-- Two lifts of one curve differ by a deck translation and a change of clock. -/
theorem lifts_unique {a b : Passage} {A : Curve} (ha : a.lifts A) (hb : b.lifts A) :
    ∃ i : ℤ, ∃ φ : ℝ ≃o ℝ, ∀ t, b.pos t = deck i (a.pos (φ t)) := by
  have clock : ∀ c : Passage, c.lifts A → ∃ ψ : ℝ → ℝ, N62_7Fin.Clk ψ ∧ InjOn ψ (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, A.run (ψ u) = proj c.pos u := by
    intro c hc
    have e : A = Curve.ofFun (proj c.pos) := by rw [← hc.2, map_expPacked hc.1]
    obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked (continuousOn_proj hc.1)
    have hrun : ∀ u ∈ Icc (0 : ℝ) 1, A.run (ψ u) = proj c.pos u := fun u hu => by
      rw [e]; exact hψ.run u hu
    refine ⟨ψ, hψ.toClk, ?_, hrun⟩
    have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v → ψ u ≠ ψ v := by
      intro u hu v hv huv he
      have hconst : ∀ w ∈ Icc u v, proj c.pos w = proj c.pos u := by
        intro w hw
        have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩
        have h1 : ψ w = ψ u := le_antisymm (he ▸ hψ.mono hwI hv hw.2) (hψ.mono hu hwI hw.1)
        rw [← hrun w hwI, ← hrun u hu, h1]
      have hsub : Ioo u v ⊆ Ioo (0 : ℝ) 1 := fun w hw =>
        ⟨hu.1.trans_lt hw.1, hw.2.trans_le hv.2⟩
      set f : ℝ → ℂ := fun w => c.pos (N29_5.logit w) with hf
      have hinj : InjOn f (Ioo u v) := fun x hx y hy h => by
        have := hc.1.2.2.1 h
        rw [← N29_5.logistic_logit (hsub hx), ← N29_5.logistic_logit (hsub hy), this]
      have hcount : (f '' Ioo u v).Countable := by
        obtain ⟨m, hm⟩ := exists_between huv
        refine (countable_range fun n : ℤ => f m + n * (2 * π * Complex.I)).mono ?_
        rintro _ ⟨w, hw, rfl⟩
        have h1 : proj c.pos w = proj c.pos m := by
          rw [hconst w (Ioo_subset_Icc_self hw), hconst m (Ioo_subset_Icc_self hm)]
        rw [proj_mem _ (hsub hw), proj_mem _ (hsub hm)] at h1
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h1)
        exact ⟨n, hn.symm⟩
      have : (Ioo u v).Countable :=
        (mapsTo_image f (Ioo u v)).countable_of_injOn hinj hcount
      exact absurd (Cardinal.Real.Ioo_countable_iff.1 this) (not_le.2 huv)
    intro u hu v hv he
    rcases lt_trichotomy u v with h | h | h
    · exact absurd he (key u hu v hv h)
    · exact h
    · exact absurd he.symm (key v hv u hu h)
  obtain ⟨ψa, ca, ia, ra⟩ := clock a ha
  obtain ⟨ψb, cb, ib, rb⟩ := clock b hb
  set χ : ℝ → ℝ := fun u => Function.invFunOn ψa (Icc 0 1) (ψb u) with hχ
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, ψa v = ψb u := fun u hu =>
    ca.surj (cb.maps hu)
  have hχm : ∀ u ∈ Icc (0 : ℝ) 1, χ u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    Function.invFunOn_mem (hex u hu)
  have hχe : ∀ u ∈ Icc (0 : ℝ) 1, ψa (χ u) = ψb u := fun u hu =>
    Function.invFunOn_eq (hex u hu)
  have hmono : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v → χ u < χ v := by
    intro u hu v hv huv
    have h1 : ψb u < ψb v :=
      lt_of_le_of_ne (cb.mono hu hv huv.le) fun h => huv.ne (ib hu hv h)
    by_contra hn
    have := ca.mono (hχm v hv) (hχm u hu) (not_lt.1 hn)
    rw [hχe v hv, hχe u hu] at this
    exact absurd this (not_le.2 h1)
  have hsurj : ∀ y ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, χ u = y := by
    intro y hy
    obtain ⟨u, hu, e⟩ := cb.surj (ca.maps hy)
    exact ⟨u, hu, ia (hχm u hu) hy (by rw [hχe u hu, e])⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hχ0 : χ 0 = 0 := by
    obtain ⟨u, hu, e⟩ := hsurj 0 h0
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h] at e
      exact e
    · have := hmono 0 h0 u hu h
      rw [e] at this
      exact absurd this (not_lt.2 (hχm 0 h0).1)
  have hχ1 : χ 1 = 1 := by
    obtain ⟨u, hu, e⟩ := hsurj 1 h1
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h] at e
      exact e
    · have := hmono u hu 1 h1 h
      rw [e] at this
      exact absurd this (not_lt.2 (hχm 1 h1).2)
  have hint : ∀ u ∈ Ioo (0 : ℝ) 1, χ u ∈ Ioo (0 : ℝ) 1 := fun u hu => by
    have hu' := Ioo_subset_Icc_self hu
    exact ⟨hχ0 ▸ hmono 0 h0 u hu' hu.1, hχ1 ▸ hmono u hu' 1 h1 hu.2⟩
  set φ : ℝ → ℝ := fun t => N29_5.logit (χ (N29_5.logistic t)) with hφ
  have hlm : ∀ t, N29_5.logistic (φ t) = χ (N29_5.logistic t) := fun t =>
    N29_5.logistic_logit (hint _ (N29_5.logistic_mem t))
  have hφm : StrictMono φ := fun s t hst => by
    refine N29_5.strictMono_logistic.lt_iff_lt.1 ?_
    rw [hlm, hlm]
    exact hmono _ (Ioo_subset_Icc_self (N29_5.logistic_mem s)) _
      (Ioo_subset_Icc_self (N29_5.logistic_mem t)) (N29_5.strictMono_logistic hst)
  have hφs : Function.Surjective φ := fun s => by
    have hm := N29_5.logistic_mem s
    obtain ⟨u, hu, e⟩ := hsurj _ (Ioo_subset_Icc_self hm)
    have hu' : u ∈ Ioo (0 : ℝ) 1 := by
      rcases icc_cases hu with h | h | h
      · rw [h, hχ0] at e
        exact absurd e hm.1.ne
      · rw [h, hχ1] at e
        exact absurd e hm.2.ne'
      · exact h
    refine ⟨N29_5.logit u, ?_⟩
    show N29_5.logit (χ (N29_5.logistic (N29_5.logit u))) = s
    rw [N29_5.logistic_logit hu', e, N29_5.logit_logistic]
  set Φ := StrictMono.orderIsoOfSurjective φ hφm hφs with hΦ
  have hexp : ∀ t, Complex.exp (b.pos t) = Complex.exp (a.pos (φ t)) := by
    intro t
    have hu := N29_5.logistic_mem t
    have hu' := Ioo_subset_Icc_self hu
    have h1' : proj b.pos (N29_5.logistic t) = proj a.pos (χ (N29_5.logistic t)) := by
      rw [← rb _ hu', ← ra _ (hχm _ hu'), hχe _ hu']
    rw [proj_mem _ hu, proj_mem _ (hint _ hu), N29_5.logit_logistic] at h1'
    exact OnePoint.coe_injective h1'
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  set g : ℝ → ℂ := fun t => (b.pos t - a.pos (φ t)) / (2 * π * Complex.I) with hg
  have hgc : Continuous g := (hb.1.2.1.sub (ha.1.2.1.comp Φ.continuous)).div_const _
  have hint' : ∀ t, ∃ n : ℤ, g t = n := fun t => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp t)
    refine ⟨n, ?_⟩
    rw [hg]
    simp only [hn]
    rw [add_sub_cancel_left, mul_div_assoc, div_self h2pi, mul_one]
  choose n hn using hint'
  have hnc : ∀ t, n t = n 0 := by
    have hc : Continuous n := by
      refine (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff).2 ?_
      have e : ((↑) : ℤ → ℝ) ∘ n = fun t => (g t).re := by
        funext t
        simp [hn t]
      rw [e]
      exact Complex.continuous_re.comp hgc
    exact fun t => PreconnectedSpace.constant inferInstance hc
  refine ⟨n 0, Φ, fun t => ?_⟩
  have h3 := hn t
  rw [hnc t] at h3
  simp only [hg] at h3
  rw [div_eq_iff h2pi] at h3
  show b.pos t = deck (n 0) (a.pos (φ t))
  unfold deck fullTurn
  push_cast
  linear_combination h3

/-! ### Simple curves under a map -/

theorem map_simple {q : Curve} (hq : q.Simple) {g : Sph → Sph} (hg : Continuous g)
    (hi : Function.Injective g) :
    (q.map g).Simple ∧ (q.map g).trace = g '' q.trace ∧ (q.map g).openTrace = g '' q.openTrace ∧
      ∀ x y, q.precedes x y → (q.map g).precedes (g x) (g y) := by
  set F : ℝ → Sph := fun u => g (q.run u) with hF
  have hFc : ContinuousOn F (Icc 0 1) := hg.comp_continuousOn (continuousOn_run_curve q)
  have e : q.map g = Curve.ofFun F := rfl
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hFc
  have hFi : InjOn F unitInterval := fun u hu v hv h => hq hu hv (hi h)
  have hψi : InjOn ψ (Icc 0 1) := fun u hu v hv h => hFi hu hv (by
    rw [← hψ.run u hu, ← hψ.run v hv, h])
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, (q.map g).run (ψ u) = g (q.run u) := fun u hu => by
    rw [e]; exact hψ.run u hu
  have himg : ∀ s : Set ℝ, s ⊆ Icc 0 1 → (q.map g).run '' (ψ '' s) = g '' (q.run '' s) := by
    intro s hs
    rw [image_image, image_image]
    exact image_congr fun u hu => hrun u (hs hu)
  have hsi : (q.map g).Simple := by
    intro x hx y hy h
    obtain ⟨u, hu, rfl⟩ := hψ.surj hx
    obtain ⟨v, hv, rfl⟩ := hψ.surj hy
    rw [hrun u hu, hrun v hv] at h
    rw [hq hu hv (hi h)]
  have hIcc : ψ '' Icc 0 1 = Icc 0 1 :=
    Subset.antisymm (image_subset_iff.2 hψ.maps) hψ.surj
  have h0 : ψ 0 = 0 := hψ.toClk.zero
  have h1 : ψ 1 = 1 := hψ.toClk.one
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hIoo : ψ '' Ioo 0 1 = Ioo 0 1 := by
    have e1 : Ioo (0 : ℝ) 1 = Icc 0 1 \ {0, 1} := by
      rw [← Icc_diff_both]
    conv_lhs => rw [e1]
    rw [hψi.image_diff_subset (by
      rintro x (rfl | rfl)
      exacts [h0I, h1I]), hIcc, image_pair, h0, h1, ← e1]
  refine ⟨hsi, ?_, ?_, fun x y hxy => ?_⟩
  · show (q.map g).run '' Icc 0 1 = g '' (q.run '' Icc 0 1)
    rw [← himg _ Subset.rfl, hIcc]
  · show (q.map g).run '' Ioo 0 1 = g '' (q.run '' Ioo 0 1)
    rw [← himg _ Ioo_subset_Icc_self, hIoo]
  · obtain ⟨hx, hy, hle⟩ := hxy
    have key : ∀ z ∈ q.trace, q.firstTime {z} ∈ I ∧ q.run (q.firstTime {z}) = z ∧
        (q.map g).firstTime {g z} = ψ (q.firstTime {z}) ∧ g z ∈ (q.map g).trace := by
      intro z hz
      obtain ⟨a1, a2⟩ := N17_2Step.firstTime_spec hz
      have h2 : (q.map g).run (ψ (q.firstTime {z})) = g z := by rw [hrun _ a1, a2]
      have h3 : g z ∈ (q.map g).trace := ⟨_, hψ.maps a1, h2⟩
      obtain ⟨b1, b2⟩ := N17_2Step.firstTime_spec h3
      exact ⟨a1, a2, hsi b1 (hψ.maps a1) (b2.trans h2.symm), h3⟩
    obtain ⟨x1, -, x3, x4⟩ := key x hx
    obtain ⟨y1, -, y3, y4⟩ := key y hy
    refine ⟨x4, y4, ?_⟩
    rw [x3, y3]
    exact hψ.mono x1 y1 hle

/-- **A piece of the image.** -/
theorem between_mapH {f : Curve} {g : SphereMap} (hg : Continuous g) (hi : Function.Injective g)
    {x y : Sph} (hx : x ∈ f.trace) (hy : y ∈ f.trace) (hlt : f.firstTime {x} < f.firstTime {y}) :
    (f.map g).between (g x) (g y) = (f.between x y).map g := by
  have hK : IsCompact (univ : Set Sph) := isCompact_univ
  have hf : f.trace ⊆ univ := subset_univ _
  have hgo : ContinuousOn g univ := hg.continuousOn
  obtain ⟨a1, a2⟩ := N17_2Step.firstTime_spec hx
  obtain ⟨b1, b2⟩ := N17_2Step.firstTime_spec hy
  have e0 := N17_2Raw.part_map hK hf hgo 0 1
  rw [StrongMarkov.part_zero_one'] at e0
  have e1 := N17_2Raw.part_map hK hf hgo (f.firstTime {x}) (f.firstTime {y})
  unfold Curve.between at e1 ⊢
  rw [e1, e0]
  change (Curve.ofRaw _).between _ _ = _
  set a := f.firstTime {x}
  set b := f.firstTime {y}
  have hmem : ∀ u : I, a + (b - a) * u ∈ I := fun u => by
    have h0 := mul_nonneg (sub_nonneg.2 hlt.le) u.2.1
    have h1 := mul_le_of_le_one_right (sub_nonneg.2 hlt.le) u.2.2
    exact ⟨by linarith [a1.1], by linarith [b1.2]⟩
  have hrun : ∀ (u v : ℝ) (s : I), (hv : u + (v - u) * s ∈ I) →
      N17_2Raw.piece (N17_2Chart.comp g f.rep hgo
          fun u => hf (N17_2Chart.rep_mem_trace f u)) u v s =
        g (f.run (u + (v - u) * s)) := by
    intro u v s hv
    show g (f.rep (projIcc 0 1 zero_le_one (u + (v - u) * s))) = _
    rw [projIcc_of_mem zero_le_one hv, ← N17_2Chart.run_coe]
  have hrun' : ∀ s : I,
      N17_2Raw.piece (N17_2Chart.comp g f.rep hgo
          fun u => hf (N17_2Chart.rep_mem_trace f u)) 0 1 s =
        g (f.run s) := fun s => by
    have e : (0 : ℝ) + (1 - 0) * s = s := by ring
    rw [hrun 0 1 s (by rw [e]; exact s.2), e]
  let ψ : I → I := fun u => ⟨_, hmem u⟩
  have ha : ((ψ 0 : I) : ℝ) = a := by show a + (b - a) * 0 = a; ring
  have hb : ((ψ 1 : I) : ℝ) = b := by show a + (b - a) * 1 = b; ring
  have h0 : g (f.run (ψ 0 : I)) = g x := by rw [ha, a2]
  have h1 : g (f.run (ψ 1 : I)) = g y := by rw [hb, b2]
  refine N17_1Fin.between_ofRaw (ψ := ψ) (N5_2.clock_pos_of_ne _ (a := ψ 0) (b := ψ 1) ?_) ?_ ?_ ?_
    (fun u => ?_) ((hrun' _).trans h0) (fun u hu => ?_) ((hrun' _).trans h1) (fun u hu => ?_)
  · rw [hrun', hrun', h0, h1]
    intro he
    have := hi he
    exact hlt.ne (by show f.firstTime {x} = f.firstTime {y}; rw [this])
  · exact Continuous.subtype_mk (by fun_prop) _
  · intro u v huv
    refine Subtype.coe_le_coe.1 ?_
    have := mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 huv) (sub_nonneg.2 hlt.le)
    show a + (b - a) * u ≤ a + (b - a) * v
    linarith
  · exact Subtype.coe_lt_coe.1 (by rw [ha, hb]; exact hlt)
  · rw [hrun', hrun _ _ _ (hmem u)]
  · refine Subtype.coe_le_coe.1 ?_
    rw [ha]
    rw [hrun'] at hu
    exact N16_1Fin.firstTime_le u.2 (hi hu)
  · refine Subtype.coe_le_coe.1 ?_
    rw [hb]
    rw [hrun'] at hu
    exact N16_1Fin.firstTime_le u.2 (hi hu)

/-- The part of a simple curve between two points in order. -/
theorem between_simple {q : Curve} (hq : q.Simple) {x y : Sph} (h : q.precedes x y) (hne : x ≠ y) :
    q.firstTime {x} < q.firstTime {y} ∧ (q.between x y).Simple ∧
      (q.between x y).trace = q.run '' Icc (q.firstTime {x}) (q.firstTime {y}) := by
  obtain ⟨hx, hy, hle⟩ := h
  obtain ⟨a1, a2⟩ := N17_2Step.firstTime_spec hx
  obtain ⟨b1, b2⟩ := N17_2Step.firstTime_spec hy
  have hlt : q.firstTime {x} < q.firstTime {y} :=
    lt_of_le_of_ne hle fun h => hne (by rw [← a2, ← b2, h])
  refine ⟨hlt, ?_, N47_3Fin.trace_part q a1.1 hle b1.2⟩
  exact N4_5B.simple_part hq a1.1 hlt b1.2

/-! ### Lenses moved by a shift -/

def dil3 (β : ℝ) (hβ : 0 < β) : Sph ≃ₜ Sph :=
  (Homeomorph.mulLeft₀ (β : ℂ) (Complex.ofReal_ne_zero.2 hβ.ne')).onePointCongr

theorem dil3_eq (β : ℝ) (hβ : 0 < β) : (dil3 β hβ : Sph → Sph) = dilation β := by
  funext x
  induction x using OnePoint.rec <;> rfl

theorem dil3_symm (β : ℝ) (hβ : 0 < β) :
    ((dil3 β hβ).symm : Sph → Sph) = dilation β⁻¹ := by
  funext x
  rw [(dil3 β hβ).symm_apply_eq, dil3_eq]
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt z = pt ((β : ℂ) * (((β⁻¹ : ℝ) : ℂ) * z))
    rw [Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hβ.ne')]

theorem mem_H {z : ℂ} : z ∈ H ↔ 0 < z.im := Iff.rfl

theorem mul_H {β : ℝ} (hβ : 0 < β) {z : ℂ} : (β : ℂ) * z ∈ H ↔ z ∈ H := by
  rw [mem_H, mem_H, Complex.im_ofReal_mul]
  exact mul_pos_iff_of_pos_left hβ

theorem mul_cl {β : ℝ} (hβ : 0 < β) {z : ℂ} (hz : z ∈ closure H \ {0}) :
    (β : ℂ) * z ∈ closure H \ {0} := by
  have e : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hβ.ne') hz.2⟩
  have h1 : z ∈ {z : ℂ | 0 ≤ z.im} := e ▸ hz.1
  rw [e]
  show 0 ≤ ((β : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_nonneg hβ.le h1

theorem dil3_half (β : ℝ) (hβ : 0 < β) : dil3 β hβ '' half = half := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(β : ℂ) * z, (mul_H hβ).2 hz, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hx
  have e : (β : ℂ) * (((β⁻¹ : ℝ) : ℂ) * z) = z := by
    rw [Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hβ.ne')]
  refine ⟨pt (((β⁻¹ : ℝ) : ℂ) * z), ⟨_, (mul_H (inv_pos.2 hβ)).2 hz, rfl⟩, ?_⟩
  show pt ((β : ℂ) * (((β⁻¹ : ℝ) : ℂ) * z)) = pt z
  rw [e]

theorem dil3_closure (β : ℝ) (hβ : 0 < β) : dil3 β hβ '' closure half = closure half := by
  rw [(dil3 β hβ).image_closure, dil3_half]

theorem dil3_ray (β : ℝ) (hβ : 0 < β) (s : Side) : dil3 β hβ '' s.physicalRay = s.physicalRay := by
  have hray : ∀ γ : ℝ, 0 < γ → ∀ x ∈ s.ray, γ * x ∈ s.ray := fun γ hγ x hx => by
    show 0 < s.sign * (γ * x)
    have e : s.sign * (γ * x) = γ * (s.sign * x) := by ring
    rw [e]
    exact mul_pos hγ hx
  have hpt : ∀ γ : ℝ, ∀ hγ : 0 < γ, ∀ x : ℝ, dil3 γ hγ (realPt x) = realPt (γ * x) :=
    fun γ hγ x => by
      show pt ((γ : ℂ) * (x : ℂ)) = pt (((γ * x : ℝ)) : ℂ)
      rw [Complex.ofReal_mul]
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨β * x, hray β hβ x hx, (hpt β hβ x).symm⟩
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨realPt (β⁻¹ * x), ⟨_, hray _ (inv_pos.2 hβ) x hx, rfl⟩, ?_⟩
  rw [hpt, mul_inv_cancel_left₀ hβ.ne']

/-- `l'` is the lens `l` shifted by `κ`, its chart precomposed with a dilation. -/
structure Lm (κ : ℂ) (S : Sph ≃ₜ Sph) (β : ℝ) (hβ : 0 < β) (l l' : Lens) : Prop where
  dom : points l'.dom = (fun z => z + κ) '' points l.dom
  chart : l'.chart = S ∘ l.chart ∘ dil3 β hβ

def ml (κ : ℂ) (S : Sph ≃ₜ Sph) (β : ℝ) (hβ : 0 < β) (l : Lens) : Lens :=
  ⟨⟨(fun z => z + κ) '' points l.dom, (Homeomorph.addRight κ).isOpenMap _ l.dom.isOpen⟩,
    S ∘ l.chart ∘ dil3 β hβ, fun z w => l.turn ((β : ℂ) * z) ((β : ℂ) * w)⟩

theorem lm_ml (κ : ℂ) (S : Sph ≃ₜ Sph) (β : ℝ) (hβ : 0 < β) (l : Lens) :
    Lm κ S β hβ l (ml κ S β hβ l) := ⟨rfl, rfl⟩

section

variable {κ : ℂ} {e β : ℝ} {S : Sph ≃ₜ Sph} {hβ : 0 < β} {l l' : Lens}

theorem Lm.entry (h : Lm κ S β hβ l l') : l'.entry = S l.entry := by
  show l'.chart (pt 0) = S (l.chart (pt 0))
  rw [h.chart]
  show S (l.chart (pt ((β : ℂ) * 0))) = _
  rw [mul_zero]

theorem Lm.exit (h : Lm κ S β hβ l l') : l'.exit = S l.exit := by
  show l'.chart pole = S (l.chart pole)
  rw [h.chart]
  rfl

theorem Lm.room (h : Lm κ S β hβ l l') (hS : Shift κ e S) : l'.room = S '' l.room := by
  show packed '' points l'.dom = S '' (packed '' points l.dom)
  rw [h.dom, image_image, image_image]
  exact image_congr fun w _ => (hS.packed w).symm

theorem Lm.physical (h : Lm κ S β hβ l l') (hS : Shift κ e S) :
    l'.physical = (fun z => (e : ℂ) * z) '' l.physical := by
  show Complex.exp '' points l'.dom = _ '' (Complex.exp '' points l.dom)
  rw [h.dom, image_image, image_image]
  exact image_congr fun w _ => by rw [Complex.exp_add, hS.exp, mul_comm]

theorem Lm.closureRoom (h : Lm κ S β hβ l l') (hS : Shift κ e S) :
    closure l'.room = S '' closure l.room := by
  rw [h.room hS, S.image_closure]

theorem Lm.bank (h : Lm κ S β hβ l l') (s : Side) :
    IGBlueprint.bank l'.chart s = S '' IGBlueprint.bank l.chart s := by
  show l'.chart '' s.physicalRay = S '' (l.chart '' s.physicalRay)
  rw [h.chart, image_comp, image_comp, dil3_ray]

theorem lm_valid (h : Lm κ S β hβ l (ml κ S β hβ l)) (hS : Shift κ e S) (hv : l.valid)
    (hfin : ∀ z ∈ closure H \ {0}, ∃ w, l.chart (pt z) = packed w) : (ml κ S β hβ l).valid := by
  obtain ⟨⟨hU, hV, hbij, hcont, hdiff⟩, hmaps, hcc, hbc, hturn⟩ := hv
  set l' := ml κ S β hβ l with hl'
  set D := dil3 β hβ with hD
  set τ : Sph ≃ₜ Sph := (Homeomorph.addRight κ).onePointCongr with hτ
  have hτpt : ∀ w : ℂ, τ (pt w) = pt (w + κ) := fun _ => rfl
  have hDhalf : MapsTo D half half := fun x hx => by
    rw [← dil3_half β hβ]; exact mem_image_of_mem _ hx
  have hch : ∀ x, l'.chart x = S (l.chart (D x)) := fun _ => rfl
  have hfun : ∀ x ∈ half, (pt ∘ unpack ∘ l'.chart) x = τ ((pt ∘ unpack ∘ l.chart) (D x)) := by
    intro x hx
    obtain ⟨w, -, hw⟩ := hmaps (hDhalf hx)
    show pt (unpack (l'.chart x)) = τ (pt (unpack (l.chart (D x))))
    rw [hch, ← hw, hS.packed, N29_5.unpack_packed, N29_5.unpack_packed, hτpt]
  have hVV : onSphere l'.dom = τ '' onSphere l.dom := by
    show pt '' points l'.dom = τ '' (pt '' points l.dom)
    rw [h.dom, image_image, image_image]
    exact image_congr fun w _ => rfl
  have hDbij : BijOn D half half := by
    have := (D.injective.injOn (s := half)).bijOn_image
    rwa [dil3_half] at this
  refine ⟨⟨hU, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hVV]
    exact ⟨τ.isOpenMap _ hV.1, hV.2.image _ τ.continuous.continuousOn⟩
  · rw [hVV]
    have h1 : BijOn τ (onSphere l.dom) (τ '' onSphere l.dom) := τ.injective.injOn.bijOn_image
    exact ((h1.comp hbij).comp hDbij).congr fun x hx => (hfun x hx).symm
  · exact (τ.continuous.comp_continuousOn (hcont.comp D.continuous.continuousOn hDhalf)).congr hfun
  · intro z hz _
    have hzH : z ∈ H := by
      obtain ⟨w, hw, e⟩ := hz
      exact OnePoint.coe_injective e ▸ hw
    have hopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
    have hev : localCoord (pt ∘ unpack ∘ l'.chart) =ᶠ[𝓝 z]
        fun w => localCoord (pt ∘ unpack ∘ l.chart) ((β : ℂ) * w) + κ := by
      filter_upwards [hopen.mem_nhds hzH] with w hw
      show value ((pt ∘ unpack ∘ l'.chart) (pt w)) = _
      rw [hfun (pt w) ⟨w, hw, rfl⟩]
      rfl
    have hβz : (β : ℂ) * z ∈ H := (mul_H hβ).2 hzH
    have hd := hdiff ((β : ℂ) * z) ⟨_, hβz, rfl⟩ (by exact OnePoint.coe_ne_infty _)
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hm : DifferentiableAt ℂ (fun w : ℂ => (β : ℂ) * w) z := by fun_prop
    exact (DifferentiableAt.comp z hd hm).add_const κ
  · intro x hx
    obtain ⟨w, hw, e1⟩ := hmaps (hDhalf hx)
    refine ⟨w + κ, ?_, ?_⟩
    · rw [h.dom]; exact ⟨w, hw, rfl⟩
    · rw [hch, ← e1, hS.packed]
  · have hD' : MapsTo D (closure half) (closure half) := fun x hx => by
      rw [← dil3_closure β hβ]; exact mem_image_of_mem _ hx
    exact S.continuous.comp_continuousOn (hcc.comp D.continuous.continuousOn hD')
  · have hD' : BijOn D (closure half) (closure half) := by
      have := (D.injective.injOn (s := closure half)).bijOn_image
      rwa [dil3_closure] at this
    rw [h.closureRoom hS]
    have h1 : BijOn S (closure l.room) (S '' closure l.room) := S.injective.injOn.bijOn_image
    exact (h1.comp hbc).comp hD'
  · have hlm : ∀ z ∈ closure H \ {0}, l'.liftMap z = l.liftMap ((β : ℂ) * z) + κ := by
      intro z hz
      obtain ⟨w, hw⟩ := hfin _ (mul_cl hβ hz)
      show unpack (l'.chart (pt z)) = unpack (l.chart (pt ((β : ℂ) * z))) + κ
      have e1 : D (pt z) = pt ((β : ℂ) * z) := rfl
      rw [hch, e1, hw, hS.packed, N29_5.unpack_packed, N29_5.unpack_packed]
    obtain ⟨hc, harg⟩ := hturn
    refine ⟨?_, fun z hz w hw hne => ?_⟩
    · have hm : Continuous fun z : ℂ × ℂ => ((β : ℂ) * z.1, (β : ℂ) * z.2) := by fun_prop
      exact hc.comp hm.continuousOn fun z hz => ⟨mul_cl hβ hz.1, mul_cl hβ hz.2.1,
        fun e1 => hz.2.2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hβ.ne') e1)⟩
    have hne' : (β : ℂ) * z ≠ (β : ℂ) * w := fun e1 =>
      hne (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hβ.ne') e1)
    obtain ⟨⟨h0, h1⟩, h2⟩ := harg _ (mul_cl hβ hz) _ (mul_cl hβ hw) hne'
    refine ⟨?_, h2⟩
    set q := (l.liftMap ((β : ℂ) * w) - l.liftMap ((β : ℂ) * z))
      / ((β : ℂ) * w - (β : ℂ) * z) with hq
    have e1 : (l'.liftMap w - l'.liftMap z) / (w - z) = (β : ℂ) * q := by
      have hwz : w - z ≠ 0 := sub_ne_zero.2 hne.symm
      have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
      rw [hlm z hz, hlm w hw, hq, ← mul_sub, add_sub_add_right_eq_sub]
      field_simp
    rw [e1]
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hβ.ne') h0, ?_⟩
    show (β : ℂ) * q = (‖(β : ℂ) * q‖ : ℂ) * cis (l.turn ((β : ℂ) * z) ((β : ℂ) * w))
    conv_lhs => rw [h1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le, Complex.ofReal_mul, mul_assoc]

theorem pole_cl : (pole : Sph) ∈ closure half := by
  have h : Tendsto (fun y : ℝ => (pt (y * Complex.I) : Sph)) atTop (𝓝 pole) := by
    have h1 : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_abs_atTop_atTop
    have h2 : Tendsto (fun z : ℂ => (pt z : Sph)) (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    exact h2.comp h1
  refine mem_closure_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact ⟨_, by simpa [mem_H] using hy, rfl⟩

theorem lm_crosses (h : Lm κ S β hβ l l') (hS : Shift κ e S) (hv : l.valid) {q : Curve}
    (hq : q.Simple) (hc : l.crosses q) : l'.crosses (q.map S) := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hne : l.entry ≠ l.exit := fun e1 => by
    have h0 : (pt 0 : Sph) ∈ closure half :=
      N4_5.pt_mem_closure_half (by simp : (0 : ℝ) ≤ (0 : ℂ).im)
    have hp : (pole : Sph) ∈ closure half := pole_cl
    exact OnePoint.coe_ne_infty _ (hv.2.2.2.1.injOn h0 hp e1)
  obtain ⟨hlt, hbs, -⟩ := between_simple hq h1 hne
  obtain ⟨-, htr, -, hpr⟩ := map_simple hq S.continuous S.injective
  obtain ⟨-, btr, bop, -⟩ := map_simple hbs S.continuous S.injective
  have eb : (q.map S).between (S l.entry) (S l.exit) = (q.between l.entry l.exit).map S :=
    between_mapH S.continuous S.injective h1.1 h1.2.1 hlt
  refine ⟨?_, ?_, ?_⟩
  · rw [h.entry, h.exit]; exact hpr _ _ h1
  · rw [h.entry, h.exit, eb, btr, h2, htr, h.closureRoom hS, image_inter S.injective]
  · rw [h.entry, h.exit, eb, bop, h.room hS, ← image_inter S.injective]
    exact h3.image _

theorem lm_traversal (h : Lm κ S β hβ l l') (hS : Shift κ e S) (hv : l.valid)
    (hv' : l'.valid) {q : Curve}
    (hq : q.Simple) (hc : l.crosses q) :
    l'.traversal (q.map S) = (l.traversal q).map (dil3 β hβ).symm := by
  obtain ⟨h1, h2, -⟩ := hc
  set D := dil3 β hβ with hD
  have hne : l.entry ≠ l.exit := fun e1 => by
    exact OnePoint.coe_ne_infty _
      (hv.2.2.2.1.injOn (N4_5.pt_mem_closure_half (by simp : (0 : ℝ) ≤ (0 : ℂ).im)) pole_cl e1)
  obtain ⟨hlt, -, -⟩ := between_simple hq h1 hne
  set d := q.between l.entry l.exit with hd
  set Inv := InverseOn l.chart (closure half) with hInv
  set Inv' := InverseOn l'.chart (closure half) with hInv'
  have hK : IsCompact (closure l.room) := isClosed_closure.isCompact
  have hK' : IsCompact (closure l'.room) := isClosed_closure.isCompact
  have hdt : d.trace ⊆ closure l.room := by rw [h2]; exact inter_subset_right
  have hbij : BijOn l'.chart (closure half) (closure l'.room) := by
    have hD' : BijOn D (closure half) (closure half) := by
      have := (D.injective.injOn (s := closure half)).bijOn_image
      rwa [dil3_closure] at this
    rw [h.closureRoom hS, h.chart]
    have hs : BijOn S (closure l.room) (S '' closure l.room) := S.injective.injOn.bijOn_image
    exact (hs.comp hv.2.2.2.1).comp hD'
  have hcont' : ContinuousOn Inv' (closure l'.room) := continuousOn_inverse hv'
  have hinv : ∀ y ∈ closure l.room, Inv y ∈ closure half ∧ l.chart (Inv y) = y := fun y hy =>
    Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l.chart x = y)
      (hv.2.2.2.1.surjOn hy)
  have hkey : ∀ y ∈ closure l.room, Inv' (S y) = D.symm (Inv y) := by
    intro y hy
    have hSy : S y ∈ closure l'.room := by rw [h.closureRoom hS]; exact mem_image_of_mem _ hy
    have hs := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l'.chart x = S y)
      (hbij.surjOn hSy)
    have h1' : D.symm (Inv y) ∈ closure half := by
      have hm : Inv y ∈ D '' closure half := by rw [dil3_closure]; exact (hinv y hy).1
      obtain ⟨x, hx, e1⟩ := hm
      rw [← e1, D.symm_apply_apply]
      exact hx
    have h2' : l'.chart (D.symm (Inv y)) = S y := by
      rw [h.chart]
      show S (l.chart (D (D.symm (Inv y)))) = S y
      rw [D.apply_symm_apply, (hinv y hy).2]
    exact hbij.injOn hs.1 h1' (hs.2.trans h2'.symm)
  have eb : (q.map S).between (S l.entry) (S l.exit) = d.map S :=
    between_mapH S.continuous S.injective h1.1 h1.2.1 hlt
  show ((q.map S).between l'.entry l'.exit).map Inv' = (d.map Inv).map D.symm
  rw [h.entry, h.exit, eb]
  have hmS : MapsTo S (closure l.room) (closure l'.room) := fun y hy => by
    rw [h.closureRoom hS]; exact mem_image_of_mem _ hy
  rw [N17_2Chart.map_map hK hK' hdt S.continuous.continuousOn hmS hcont',
    N17_2Chart.map_map hK isCompact_univ hdt (continuousOn_inverse hv) (mapsTo_univ _ _)
      D.symm.continuous.continuousOn]
  refine congrArg Curve.ofFun (funext fun t => ?_)
  exact hkey _ (hdt (N9_8.run_mem_trace d t))

end

end IGBlueprint.Lib.N77_0
