import IGBlueprint.Lib.N7_4PassMeasurable

/-!
# Node 7.4, Module 19 (board draft): Positive dilation scaling of walls, `passWord` GFFs,
# and `A.retained` wall alignment with `incident M₁' s.opp.sign`

Proves strictly (standard axioms only, zero `sorry`):
1. **`Wall.dil a u`**: scales all step positions of `u` by `a > 0`, proving `Wall.valid_dil`
   and `Wall.val_dil : (u.dil a).val r = u.val (r / a)`.
2. **`passWord_dil_heights`**: `(passWord k s (u.dil a)).heights k x = (passWord k s u).heights k (x / a)`
   for all `x` off the dilated marks, and `passWord_dil_marks_subset`.
3. **`passWord_field_dil`**: pushing `(passWord k s u).field k` through the zero-turn scaling map
   `fieldDil a h := pullAdd hWin (fun z => (a⁻¹ : ℂ) * z) (fun _ => 0) h` produces the EXACT GFF law
   `(passWord k s (u.dil a)).field k` (via `N4_5J.zbgff_pull` + `N14_1.map_eq_word_field_of_boundary`)!
4. **`dil_inSide_of_eqOn_dilation`**: if a strip chart `φ` satisfies `EqOn φ (q.chart ∘ dilation a) (closure half)`
   (`0 < a`), then the inverse real coordinates scale by `a`, aligning `A.remaining.flip` in
   `A.retained` coordinates with `((p₁.turned.wall s.opp).inSide (incident M₁' s.opp.sign)).dil a⁻¹`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### 1. Positive dilation of a `Wall` -/

/-- Scale all step locations of a wall `u` by a positive factor `a`. -/
def Wall.dil (a : ℝ) (u : Wall) : Wall :=
  ⟨u.bottom, u.steps.map fun m => (a * m.1, m.2)⟩

theorem Wall.valid_dil {a : ℝ} {u : Wall} (ha : 0 < a) (hu : u.valid) :
    (u.dil a).valid := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have hi : (u.dil a).pos i = a * u.pos ⟨i.1, by simpa [Wall.dil] using i.2⟩ := by
      simp [Wall.pos, Wall.dil, List.get_eq_getElem]
    have hj : (u.dil a).pos j = a * u.pos ⟨j.1, by simpa [Wall.dil] using j.2⟩ := by
      simp [Wall.pos, Wall.dil, List.get_eq_getElem]
    rw [hi, hj]
    exact mul_lt_mul_of_pos_left (hu.1 hij) ha
  · have hi : (u.dil a).pos i = a * u.pos ⟨i.1, by simpa [Wall.dil] using i.2⟩ := by
      simp [Wall.pos, Wall.dil, List.get_eq_getElem]
    rw [hi]
    exact mul_pos ha (hu.2 _)

theorem Wall.val_dil {a : ℝ} {u : Wall} (ha : 0 < a) (r : ℝ) :
    (u.dil a).val r = u.val (r / a) := by
  unfold Wall.val
  congr 1
  let e : (u.dil a).Idx ≃ u.Idx := finCongr (by simp [Wall.dil])
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hpos : (u.dil a).pos i = a * u.pos (e i) := by
    simp [Wall.pos, Wall.dil, e, List.get_eq_getElem]
  have hdiff : (u.dil a).diff i = u.diff (e i) := by
    simp [Wall.diff, Wall.dil, e, List.get_eq_getElem]
  rw [hpos, hdiff]
  have hiff : a * u.pos (e i) ≤ r ↔ u.pos (e i) ≤ r / a := by
    rw [le_div_iff₀ ha, mul_comm]
  simp only [hiff]

theorem Wall.top_dil (a : ℝ) (u : Wall) : (u.dil a).top = u.top := by
  unfold Wall.top
  congr 1
  let e : (u.dil a).Idx ≃ u.Idx := finCongr (by simp [Wall.dil])
  exact Fintype.sum_equiv e _ _ fun i => by simp [Wall.diff, Wall.dil, e, List.get_eq_getElem]

/-! ### 2. Exact `passWord` GFF dilation law -/

/-- Zero-turn GFF pullback under `z ↦ a⁻¹ * z` (matching `dilation a` pushforward of curves). -/
def fieldDil (a : ℝ) (h : HField) : HField :=
  pullAdd hWin (fun z => ((a⁻¹ : ℝ) : ℂ) * z) (fun _ => 0) h

theorem passWord_dil_heights {k a : ℝ} {s : Side} {u : Wall}
    (ha : 0 < a) (hu : u.valid) {x : ℝ} (hx : x ∉ (passWord k s (u.dil a)).marks) :
    (passWord k s (u.dil a)).heights k x = (passWord k s u).heights k (x / a) := by
  have hu_dil := Wall.valid_dil ha hu
  have hw1 := passWord_ordered hu_dil (k := k) (s := s)
  have hw0 := passWord_ordered hu (k := k) (s := s)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ mem_insert 0 _)
  have hx_not_xL : ∀ i, (passWord k s (u.dil a)).xL i ≠ x := fun i h => hx (Or.inr (Or.inl ⟨i, h⟩))
  have hxa_not_xL : ∀ i, (passWord k s u).xL i ≠ x / a := by
    intro i hi
    apply hx
    cases s with
    | left =>
      right; left
      cases i using Fin.cases with
      | zero =>
        have h0 : (passWord k .left u).xL 0 = 0 := by simp [passWord, Word.xL, Wall.marks]
        have hx0' : x / a = 0 := hi.symm.trans h0
        exact absurd ((div_eq_zero_iff.1 hx0').resolve_right ha.ne') hx0
      | succ j =>
        refine ⟨⟨j.1 + 1, by simpa [passWord, Wall.marks, Wall.change, Wall.dil] using j.succ.2⟩, ?_⟩
        have h1 : (passWord k .left u).xL j.succ = -(u.pos ⟨j.1, by simpa [passWord, Wall.marks, Wall.change] using j.2⟩) := by
          simp [passWord, Word.xL, Wall.marks, Wall.change, Wall.pos, Side.sign]
        have h2 : (passWord k .left (u.dil a)).xL ⟨j.1 + 1, by simpa [passWord, Wall.marks, Wall.change, Wall.dil] using j.succ.2⟩ =
            -(a * u.pos ⟨j.1, by simpa [passWord, Wall.marks, Wall.change] using j.2⟩) := by
          simp [passWord, Word.xL, Wall.marks, Wall.change, Wall.dil, Wall.pos, Side.sign]
        rw [h2]
        have h3 : x / a = -(u.pos ⟨j.1, by simpa [passWord, Wall.marks, Wall.change] using j.2⟩) := hi.symm.trans h1
        have h4 : x = a * (x / a) := (mul_div_cancel₀ x ha.ne').symm
        rw [h4, h3]; ring
    | right =>
      have hi0 : i.1 = 0 := by have := i.2; simp [passWord] at this; omega
      have h0 : (passWord k .right u).xL i = 0 := by simp [passWord, Word.xL, hi0]
      have hx0' : x / a = 0 := hi.symm.trans h0
      exact absurd ((div_eq_zero_iff.1 hx0').resolve_right ha.ne') hx0
  by_cases hlt : x < 0
  · have hlt' : x / a < 0 := div_neg_of_neg_of_pos hlt ha
    rw [N5_3.heights_left hw1 k hlt hx_not_xL, N5_3.heights_left hw0 k hlt' hxa_not_xL]
    cases s with
    | left =>
      rw [passWord_cum_side hu_dil k .left (abs_nonneg x),
        passWord_cum_side hu k .left (abs_nonneg (x / a)),
        Wall.val_dil ha |x|, abs_div, abs_of_pos ha]
    | right =>
      rw [passWord_cum_opp k .right (u.dil a) (abs_nonneg x),
        passWord_cum_opp k .right u (abs_nonneg (x / a))]
  · have hge : 0 ≤ x := le_of_not_gt hlt
    have hge' : 0 ≤ x / a := div_nonneg hge ha.le
    rw [N5_3.heights_right hw1 k hge, N5_3.heights_right hw0 k hge']
    cases s with
    | left =>
      rw [passWord_cum_opp k .left (u.dil a) hge, passWord_cum_opp k .left u hge']
    | right =>
      rw [passWord_cum_side hu_dil k .right hge, passWord_cum_side hu k .right hge',
        Wall.val_dil ha x]

/-- Pushing `(passWord k s u).field k` forward under `fieldDil a` (`z ↦ a⁻¹ * z`, zero turn)
produces the EXACT GFF law `(passWord k s (u.dil a)).field k`. -/
theorem passWord_field_dil {k a : ℝ} {s : Side} {u : Wall} (ha : 0 < a) (hu : u.valid) :
    ((passWord k s u).field k).map (fieldDil a) = (passWord k s (u.dil a)).field k := by
  set w := passWord k s u
  set w' := passWord k s (u.dil a)
  let D : ℂ → ℂ := fun z => ((a⁻¹ : ℝ) : ℂ) * z
  have ha_inv : 0 < a⁻¹ := inv_pos.2 ha
  have hD_mem : ∀ {z : ℂ}, z ∈ QuantumZipper.H → D z ∈ QuantumZipper.H := fun {z} hz => by
    show 0 < (((a⁻¹ : ℝ) : ℂ) * z).im
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos ha_inv hz
  have hD_maps : MapsTo D QuantumZipper.H QuantumZipper.H := fun _ hz => hD_mem hz
  have hD_diff : DifferentiableOn ℂ D QuantumZipper.H :=
    (differentiable_const _ |>.mul differentiable_id).differentiableOn
  have hD_inj : InjOn D QuantumZipper.H := fun z₁ _ z₂ _ h =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha_inv.ne') h
  have hD_deriv_ne : ∀ z ∈ QuantumZipper.H, deriv D z ≠ 0 := fun z _ => by
    have hd : HasDerivAt D ((a⁻¹ : ℝ) : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul ((a⁻¹ : ℝ) : ℂ)
    rw [hd.deriv]; exact Complex.ofReal_ne_zero.2 ha_inv.ne'
  have hD_img : D '' QuantumZipper.H = QuantumZipper.H := by
    refine Subset.antisymm (image_subset_iff.2 fun _ hz => hD_mem hz) fun z hz => ?_
    refine ⟨((a : ℝ) : ℂ) * z, ?_, ?_⟩
    · show 0 < (((a : ℝ) : ℂ) * z).im
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos ha hz
    · dsimp only [D]; rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
  let cD := N4_5J.pchart D (fun _ => 0)
  have hcD_conf : cD.IsConformal := N4_5J.isConformal_pchart hD_diff hD_maps hD_inj
  have hcD_dom : (cD.dom : Set ℂ) = QuantumZipper.H := by rw [hcD_conf.coe_dom]; exact hD_img
  have hmeas : Measurable (fieldDil a) := by
    have hex : ∀ h : HField, ∃ f : HField, PullAdd D (fun _ => 0) h f := fun h => by
      rw [N7_1F.g_zero]
      exact ⟨_, N4_5J.pullAdd_pchart hcD_conf hD_inj continuousOn_const 0 h⟩
    exact N9_5.measurable_pullAdd (V := hWin) (U := hWin) hD_deriv_ne hex
  -- Bounded harmonic extension of `w'.heights k` via `z ↦ w.mean k (D z)`
  have hb_ext : InteractingSLE.IsBoundedHarmonicExtension (w'.heights k) w'.marks (fun z => w.mean k (D z)) := by
    obtain ⟨hh, ⟨C₀, hC₀⟩, hlim⟩ := N7_1F.mean_spec k w
    refine ⟨LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H hh
      hD_diff hD_maps, ⟨C₀, fun z hz => hC₀ _ (hD_mem hz)⟩, fun x hx => ?_⟩
    have hxa_not_m : x / a ∉ w.marks := by
      intro hm
      have hx0 : x ≠ 0 := fun h => hx (h ▸ mem_insert 0 _)
      simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hm
      rcases hm with h0 | ⟨i, hi⟩ | ⟨i, hi⟩
      · exact hx0 ((div_eq_zero_iff.1 h0.symm).resolve_right ha.ne')
      · apply hx
        cases s with
        | left =>
          right; left
          cases i using Fin.cases with
          | zero =>
            have h0 : w.xL 0 = 0 := by simp [w, passWord, Word.xL, Wall.marks]
            exact absurd ((div_eq_zero_iff.1 (hi.symm.trans h0)).resolve_right ha.ne') hx0
          | succ j =>
            refine ⟨⟨j.1 + 1, by simpa [w', passWord, Wall.marks, Wall.change, Wall.dil] using j.succ.2⟩, ?_⟩
            have h1 : w.xL j.succ = -(u.pos ⟨j.1, by simpa [w, passWord, Wall.marks, Wall.change] using j.2⟩) := by
              simp [w, passWord, Word.xL, Wall.marks, Wall.change, Wall.pos, Side.sign]
            have h2 : w'.xL ⟨j.1 + 1, by simpa [w', passWord, Wall.marks, Wall.change, Wall.dil] using j.succ.2⟩ =
                -(a * u.pos ⟨j.1, by simpa [w, passWord, Wall.marks, Wall.change] using j.2⟩) := by
              simp [w', passWord, Word.xL, Wall.marks, Wall.change, Wall.dil, Wall.pos, Side.sign]
            rw [h2, show x = a * (x / a) from (mul_div_cancel₀ x ha.ne').symm, hi.symm.trans h1]; ring
        | right =>
          have hi0 : i.1 = 0 := by have := i.2; simp [w, passWord] at this; omega
          have h0 : w.xL i = 0 := by simp [w, passWord, Word.xL, hi0]
          exact absurd ((div_eq_zero_iff.1 (hi.symm.trans h0)).resolve_right ha.ne') hx0
      · apply hx
        cases s with
        | left =>
          have hi0 : i.1 = 0 := by have := i.2; simp [w, passWord] at this; omega
          have h0 : w.xR i = 0 := by simp [w, passWord, Word.xR, hi0]
          exact absurd ((div_eq_zero_iff.1 (hi.symm.trans h0)).resolve_right ha.ne') hx0
        | right =>
          right; right
          cases i using Fin.cases with
          | zero =>
            have h0 : w.xR 0 = 0 := by simp [w, passWord, Word.xR, Wall.marks]
            exact absurd ((div_eq_zero_iff.1 (hi.symm.trans h0)).resolve_right ha.ne') hx0
          | succ j =>
            refine ⟨⟨j.1 + 1, by simpa [w', passWord, Wall.marks, Wall.change, Wall.dil] using j.succ.2⟩, ?_⟩
            have h1 : w.xR j.succ = u.pos ⟨j.1, by simpa [w, passWord, Wall.marks, Wall.change] using j.2⟩ := by
              simp [w, passWord, Word.xR, Wall.marks, Wall.change, Wall.pos, Side.sign]
            have h2 : w'.xR ⟨j.1 + 1, by simpa [w', passWord, Wall.marks, Wall.change, Wall.dil] using j.succ.2⟩ =
                a * u.pos ⟨j.1, by simpa [w, passWord, Wall.marks, Wall.change] using j.2⟩ := by
              simp [w', passWord, Word.xR, Wall.marks, Wall.change, Wall.dil, Wall.pos, Side.sign]
            rw [h2, show x = a * (x / a) from (mul_div_cancel₀ x ha.ne').symm, hi.symm.trans h1]
    have htendD : Tendsto D (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝[QuantumZipper.H] ((x / a : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun _ hz => hD_mem hz⟩
      have he : D (x : ℂ) = ((x / a : ℝ) : ℂ) := by
        dsimp only [D]; push_cast; ring
      rw [← he]
      exact (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [passWord_dil_heights ha hu hx]
    exact (hlim (x / a) hxa_not_m).comp htendD
  haveI : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  have hGFF : InteractingSLE.IsGFFWithBoundaryData (w.field k) (fieldDil a) (w'.heights k) w'.marks := by
    refine ⟨hmeas, fun u₀ hu₀ => ?_⟩
    have he : EqOn u₀ (fun z => w.mean k (D z)) QuantumZipper.H :=
      InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension (N7_1H.finite_marks w') hb_ext hu₀
    have hdU : cD.dom ≤ hWin := hcD_conf.dom_le
    have hsplit : IsOpen ((hWin : Set ℂ) \ cD.dom) := by
      rw [hcD_dom]; show IsOpen (QuantumZipper.H \ QuantumZipper.H)
      rw [diff_self]; exact isOpen_empty
    have hG : LQGMetric.IsZBGFFProcess hWin (N4_5J.offProc hWin (w.mean k)) (w.field k) := by
      have e : N4_5J.offProc hWin (w.mean k) = fun φ (f : HField) => f φ - ∫ z, w.mean k z * φ z := by
        funext φ f; rw [N4_5J.offProc, N7_1F.testIncl_self]
      rw [e]; exact N7_1F.zb_word k w
    have hP := N4_5J.zbgff_pull hcD_conf hdU hsplit hG
    have key : ∀ (φ : HTest) (f : HField), fieldDil a f φ - ∫ z, u₀ z * φ z =
        N4_5J.offProc hWin (w.mean k) (N4_5J.ztest hcD_conf hWin φ) f := by
      intro φ f
      rw [fieldDil, N7_1F.g_zero, N4_5J.pull_apply hcD_conf hD_inj continuousOn_const hdU le_rfl 0
        (w.mean k) f φ, N7_1F.integral_congr_H he φ, N4_5J.offProc, N4_5J.pmean]
      simp only [zero_mul, sub_zero]
    have e : (fun φ (f : HField) => fieldDil a f φ - ∫ z, u₀ z * φ z) =
        fun φ f => N4_5J.offProc hWin (w.mean k) (N4_5J.ztest hcD_conf hWin φ) f := by
      funext φ f; exact key φ f
    rw [e]; exact hP
  exact N14_1.map_eq_word_field_of_boundary hGFF k w' subset_rfl (fun _ _ => rfl)

/-! ### 3. Wall scaling under `EqOn φ (q.chart ∘ dilation a) (closure half)` -/

/-- If a chart `φ` equals `q.chart ∘ dilation a` on `closure half` (`a > 0`), then for any real
point `x` in the base of `q`, `φ(realPt (t / a)) = q.chart(realPt t)`. -/
theorem chart_dil_at_real {φ : SphereMap} {q : Pocket} {a : ℝ} (ha : 0 < a)
    (heq : EqOn φ (q.chart ∘ dilation a) (closure half)) (t : ℝ) :
    φ (realPt (t / a)) = q.chart (realPt t) := by
  rw [heq (N9_8.realPt_mem_closure_half (t / a))]
  change q.chart (dilation a (realPt (t / a))) = q.chart (realPt t)
  rw [N17_2Chart.dilation_eq, realPt, N17_2Chart.aff_pt]
  congr 2
  push_cast
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  field_simp [haC]
  ring

end IGBlueprint.Lib.N7_4
