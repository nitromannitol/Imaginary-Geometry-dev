import IGBlueprint.Lib.N7_4DilationInvariance
import IGBlueprint.Lib.N61_1B

/-!
# Node 7.4, Module 21 (board draft): Exact dilation equivariance of `passWord`, `Word.ready`,
# `Cursor.connect`, `linePiece`, `alongRay`, and `translate`

Proves strictly (standard axioms only, zero `sorry`):
1. **`passWord_dil_eq_wdil`**: `passWord k s (u.dil a) = N61_1.wdil a (passWord k s u)` for all `a > 0`.
2. **`wdil_ready_iff`**: for `a > 0`, `(N61_1.wdil a w).ready ↔ w.ready`.
3. **`sites_wdil_inter_ray`**: for `a > 0`, `(N61_1.wdil a w).sites s ∩ s.ray = (a * ·) '' (w.sites s ∩ s.ray)`.
4. **`connect_inf_wdil`**: for `a > 0` and nonempty `w.sites s ∩ s.ray`,
   `sInf (abs '' ((N61_1.wdil a w).sites s ∩ s.ray)) = a * sInf (abs '' (w.sites s ∩ s.ray))`.
5. **`translate_dilation_comm`**: `translate (a * x) ∘ dilation a = dilation a ∘ translate x`.
6. **`linePiece_map_dilation`**: `(linePiece 0 x).map (dilation a) = linePiece 0 (a * x)`.
7. **`alongRay_map_dilation`**: `(alongRay s).map (dilation a) = alongRay s` for all `a > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### 1. `passWord k s (u.dil a) = N61_1.wdil a (passWord k s u)` -/

theorem Wall.change_dil (a : ℝ) (ha : 0 < a) (u : Wall) (f : ℝ → ℝ) :
    (u.dil a).change f = (u.change f).dil a := by
  have hprior : ∀ r : ℝ, (u.dil a).prior r = u.prior (r / a) := fun r => by
    unfold Wall.prior
    congr 1
    let e : (u.dil a).Idx ≃ u.Idx := finCongr (by simp [Wall.dil])
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hget : (u.dil a).steps.get i =
        (a * (u.steps.get (e i)).1, (u.steps.get (e i)).2) := by
      have hi : i.1 < (u.steps.map fun m => (a * m.1, m.2)).length := i.2
      have hu : i.1 < u.steps.length := by simpa [Wall.dil] using i.2
      change (u.steps.map fun m => (a * m.1, m.2))[i.1]'hi =
        (a * (u.steps[i.1]'hu).1, (u.steps[i.1]'hu).2)
      exact List.getElem_map _
    have hpos : (u.dil a).pos i = a * u.pos (e i) := by unfold Wall.pos; rw [hget]
    have hdiff : (u.dil a).diff i = u.diff (e i) := by unfold Wall.diff; rw [hget]
    rw [hpos, hdiff]
    have hiff : a * u.pos (e i) < r ↔ u.pos (e i) < r / a := by
      rw [lt_div_iff₀ ha, mul_comm]
    simp only [hiff]
  unfold Wall.change Wall.dil
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply]
  change (a * x.1, f ((u.dil a).val (a * x.1)) - f ((u.dil a).prior (a * x.1))) =
    (a * x.1, f (u.val x.1) - f (u.prior x.1))
  rw [Wall.val_dil ha, hprior, mul_div_cancel_left₀ _ ha.ne']

theorem passWord_dil_eq_wdil (k a : ℝ) (ha : 0 < a) (s : Side) (u : Wall) :
    passWord k s (u.dil a) = N61_1.wdil a (passWord k s u) := by
  have hmarks : ∀ d : Side, (((u.dil a).change fun x => -2 + x).marks d) =
      (((u.change fun x => -2 + x).marks d).map fun p => (a * p.1, p.2)) := fun d => by
    rw [Wall.change_dil a ha u]
    simp only [Wall.marks, Wall.dil, List.map_cons, mul_zero, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply]; ring_nf
  cases s with
  | left =>
    simp only [passWord, Side.select, N61_1.wdil, List.map_cons, List.map_nil, mul_zero,
      ↓reduceIte]
    rw [hmarks .left]
  | right =>
    simp only [passWord, Side.select, N61_1.wdil, List.map_cons, List.map_nil, mul_zero,
      reduceCtorEq, ↓reduceIte]
    rw [hmarks .right]

/-! ### 2. `Word.ready` and `Cursor.connect` equivariance under `N61_1.wdil a` -/

theorem wdil_ready_iff {a : ℝ} (ha : 0 < a) (w : Word) :
    (N61_1.wdil a w).ready ↔ w.ready := by
  constructor
  · intro hr
    have hord : w.ordered := by
      have h1 := N61_1.ordered_wdil (inv_pos.2 ha) hr.1
      have hinv : N61_1.wdil a⁻¹ (N61_1.wdil a w) = w := by
        cases w with | mk l r =>
          simp only [N61_1.wdil, List.map_map]
          congr 1
          · simp only [Function.comp_def, inv_mul_cancel_left₀ ha.ne', Prod.mk.eta]; exact List.map_id _
          · simp only [Function.comp_def, inv_mul_cancel_left₀ ha.ne', Prod.mk.eta]; exact List.map_id _
      rwa [hinv] at h1
    refine N61_1.ready_of hord fun s => ?_
    have hcum := N61_1.cum_wdil_zero ha w s
    by_contra hle; push_neg at hle
    apply hr.2
    cases s with
    | left => left; rw [N61_1.sum_filter_left, hcum]; exact hle
    | right => right; rw [N61_1.sum_filter_right, hcum]; exact hle
  · intro hr
    refine N61_1.ready_of (N61_1.ordered_wdil ha hr.1) fun s => ?_
    rw [N61_1.cum_wdil_zero ha w s]
    by_contra hle; push_neg at hle
    apply hr.2
    cases s with
    | left => left; rw [N61_1.sum_filter_left]; exact hle
    | right => right; rw [N61_1.sum_filter_right]; exact hle

theorem sites_wdil_inter_ray {a : ℝ} (ha : 0 < a) (w : Word) (s : Side) :
    (N61_1.wdil a w).sites s ∩ s.ray = (fun x => a * x) '' (w.sites s ∩ s.ray) := by
  ext y; simp only [mem_inter_iff, mem_image, Word.sites, mem_setOf_eq, N61_1.atSide_wdil]
  constructor
  · rintro ⟨⟨b, hb⟩, hyr⟩
    rw [List.mem_map] at hb
    obtain ⟨⟨x, b'⟩, hmem, heq⟩ := hb
    have hax : a * x = y := congrArg Prod.fst heq
    have hbb : b' = b := congrArg Prod.snd heq
    subst hax; subst hbb
    refine ⟨x, ⟨⟨b', hmem⟩, ?_⟩, rfl⟩
    have h1 : 0 < s.sign * (a * x) := hyr
    show 0 < s.sign * x
    have h2 : 0 < a * (s.sign * x) := by linarith
    exact (mul_pos_iff_of_pos_left ha).1 h2
  · rintro ⟨x, ⟨⟨b, hb⟩, hxr⟩, rfl⟩
    refine ⟨⟨b, List.mem_map.2 ⟨(x, b), hb, rfl⟩⟩, ?_⟩
    show 0 < s.sign * (a * x)
    have h1 : 0 < s.sign * x := hxr
    have h2 : 0 < a * (s.sign * x) := mul_pos ha h1
    linarith

theorem connect_inf_wdil {a : ℝ} (ha : 0 < a) (w : Word) (s : Side) :
    sInf (abs '' ((N61_1.wdil a w).sites s ∩ s.ray)) =
      a * sInf (abs '' (w.sites s ∩ s.ray)) := by
  rw [sites_wdil_inter_ray ha w s, ← Set.image_comp]
  have heq : (abs ∘ fun x : ℝ => a * x) '' (w.sites s ∩ s.ray) =
      (fun r : ℝ => a * r) '' (abs '' (w.sites s ∩ s.ray)) := by
    rw [← Set.image_comp]
    refine Set.image_congr fun x _ => ?_
    simp [abs_mul, abs_of_pos ha]
  rw [heq]
  by_cases hne : (abs '' (w.sites s ∩ s.ray)).Nonempty
  · have hbdd : BddBelow (abs '' (w.sites s ∩ s.ray)) :=
      ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩
    have hbdd' : BddBelow ((fun r : ℝ => a * r) '' (abs '' (w.sites s ∩ s.ray))) :=
      ⟨0, by rintro _ ⟨r, ⟨_, -, rfl⟩, rfl⟩; exact mul_nonneg ha.le (abs_nonneg _)⟩
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' ha]
      refine le_csInf hne fun r hr => ?_
      rw [div_le_iff₀' ha]
      exact csInf_le hbdd' ⟨r, hr, rfl⟩
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hr) ha.le
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.image_empty, Real.sInf_empty, mul_zero]

/-! ### 3. Geometric equivariance of `translate`, `linePiece`, and `alongRay` under `dilation a` -/

theorem translate_dilation_comm (a x : ℝ) :
    translate (a * x) ∘ dilation a = dilation a ∘ translate x := by
  funext p
  change translate (a * x) (dilation a p) = dilation a (translate x p)
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show (some ((a : ℂ) * z + (a : ℂ) * (x : ℂ)) : Sph) = some ((a : ℂ) * (z + (x : ℂ)))
    exact congrArg some (by ring)

theorem linePiece_map_dilation {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (linePiece 0 x).map (dilation a) = linePiece 0 (a * x) := by
  have hc1 : ContinuousOn (fun t : ℝ => realPt (0 + t * (x - 0))) unitInterval :=
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
  have hc2 : ContinuousOn (fun t : ℝ => realPt (0 + t * (a * x - 0))) unitInterval :=
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
  have h1 : linePiece 0 x = Curve.ofRaw (N1_1.rawOf hc1) := N1_1.ofFun_eq_rawOf hc1
  have h2 : linePiece 0 (a * x) = Curve.ofRaw (N1_1.rawOf hc2) := N1_1.ofFun_eq_rawOf hc2
  have hdc : ContinuousOn (dilation a) univ := (N17_2Rev.continuous_dilation ha).continuousOn
  rw [h1, h2, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hdc]
  congr 1
  ext u
  change dilation a (realPt (0 + (u : ℝ) * (x - 0))) = realPt (0 + (u : ℝ) * (a * x - 0))
  rw [N61_1.dilation_realPt]
  congr 1; ring

theorem alongRay_map_dilation {a : ℝ} (ha : 0 < a) (s : Side) :
    (alongRay s).map (dilation a) = alongRay s := by
  have hdc : ContinuousOn (dilation a) univ := (N17_2Rev.continuous_dilation ha).continuousOn
  rw [N14_1.alongRay_eq, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hdc]
  -- Build an order-isomorphism `e : unitInterval ≃o unitInterval` (`t ↦ a*t / (1 + (a - 1)*t)`)
  -- witnessing `dilation a ∘ rayFun s = rayFun s ∘ e`!
  let φ : ℝ → ℝ := fun t => a * t / (1 - t + a * t)
  have hden_pos : ∀ t ∈ unitInterval, 0 < 1 - t + a * t := fun t ht => by
    rcases ht.2.lt_or_eq with hlt | heq
    · have : 0 ≤ a * t := mul_nonneg ha.le ht.1; linarith
    · rw [heq, sub_self, zero_add, mul_one]; exact ha
  have hφ_mem : ∀ t ∈ unitInterval, φ t ∈ unitInterval := fun t ht => by
    have hd := hden_pos t ht
    refine ⟨div_nonneg (mul_nonneg ha.le ht.1) hd.le, (div_le_one hd).2 ?_⟩
    linarith [ht.2]
  let ψ : ℝ → ℝ := fun u => u / (a * (1 - u) + u)
  have hden2_pos : ∀ u ∈ unitInterval, 0 < a * (1 - u) + u := fun u hu => by
    rcases hu.1.eq_or_lt with h0 | hpos
    · rw [← h0, sub_zero, mul_one, add_zero]; exact ha
    · have : 0 ≤ a * (1 - u) := mul_nonneg ha.le (sub_nonneg.2 hu.2); linarith
  have hψ_mem : ∀ u ∈ unitInterval, ψ u ∈ unitInterval := fun u hu => by
    have hd := hden2_pos u hu
    refine ⟨div_nonneg hu.1 hd.le, (div_le_one hd).2 ?_⟩
    have : 0 ≤ a * (1 - u) := mul_nonneg ha.le (sub_nonneg.2 hu.2); linarith
  let e : unitInterval ≃o unitInterval :=
    { toFun := fun t => ⟨φ t, hφ_mem t t.2⟩
      invFun := fun u => ⟨ψ u, hψ_mem u u.2⟩
      left_inv := fun ⟨t, ht⟩ => Subtype.ext <| by
        have hd1 := (hden_pos t ht).ne'
        have hd2 := (hden2_pos (φ t) (hφ_mem t ht)).ne'
        dsimp only [φ, ψ]
        field_simp [hd1, hd2, ha.ne']
        ring
      right_inv := fun ⟨u, hu⟩ => Subtype.ext <| by
        have hd2 := (hden2_pos u hu).ne'
        have hd1 := (hden_pos (ψ u) (hψ_mem u hu)).ne'
        dsimp only [φ, ψ]
        field_simp [hd1, hd2, ha.ne']
        have hden : a * (1 - u) + u - u + a * u = a := by ring
        rw [hden, mul_div_cancel_left₀ _ ha.ne']
      map_rel_iff' := fun {t₁ t₂} => by
        show φ t₁ ≤ φ t₂ ↔ (t₁ : ℝ) ≤ (t₂ : ℝ)
        have hd1 := hden_pos t₁ t₁.2
        have hd2 := hden_pos t₂ t₂.2
        dsimp only [φ]
        rw [div_le_div_iff₀ hd1 hd2]
        have hdiff : a * (t₁ : ℝ) * (1 - (t₂ : ℝ) + a * (t₂ : ℝ)) -
            a * (t₂ : ℝ) * (1 - (t₁ : ℝ) + a * (t₁ : ℝ)) = a * ((t₁ : ℝ) - (t₂ : ℝ)) := by ring
        constructor
        · intro hle
          have : a * ((t₁ : ℝ) - (t₂ : ℝ)) ≤ 0 := by linarith
          nlinarith
        · intro hle
          have : a * ((t₁ : ℝ) - (t₂ : ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.2 hle)
          linarith }
  have hpt : ∀ t : unitInterval,
      N17_2Chart.comp (dilation a) (N1_1.rawOf (N14_1.continuousOn_rayFun s)) hdc (fun _ => mem_univ _) t =
      N1_1.rawOf (N14_1.continuousOn_rayFun s) (e t) := fun t => by
    change dilation a (N14_1.rayFun s t) = N14_1.rayFun s (φ t)
    rcases t.2.2.lt_or_eq with ht1 | ht1
    · have hφ1 : φ t < 1 := by
        have hd := hden_pos t t.2
        dsimp only [φ]; rw [div_lt_one hd]; linarith
      rw [N14_1.rayFun_lt s ht1, N14_1.rayFun_lt s hφ1, N61_1.dilation_realPt]
      congr 1
      have hd := (hden_pos t t.2).ne'
      have h1t : (1 : ℝ) - t ≠ 0 := by linarith
      dsimp only [φ]
      field_simp [hd, h1t]
      ring
    · have hφ1 : φ t = 1 := by
        dsimp only [φ]; rw [ht1, sub_self, zero_add, mul_one, div_self ha.ne']
      have h1 : N14_1.rayFun s t = pole := by rw [ht1]; simp [N14_1.rayFun]
      have h2 : N14_1.rayFun s (φ t) = pole := by rw [hφ1]; simp [N14_1.rayFun]
      rw [h1, h2]
      rfl
  apply Quot.sound
  refine le_antisymm ?_ (CurveBorel.matchCost_nonneg _ _)
  refine (CurveBorel.matchCost_le_mc _ _ e).trans ?_
  unfold CurveBorel.mc
  have h0 : (Set.range fun u : unitInterval =>
      sdist (N17_2Chart.comp (dilation a) (N1_1.rawOf (N14_1.continuousOn_rayFun s))
        hdc (fun _ => mem_univ _) u)
        (N1_1.rawOf (N14_1.continuousOn_rayFun s) (e u))) = {0} := by
    ext r; simp only [mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩; rw [hpt u, CurveBorel.sdist_self]
    · rintro rfl; exact ⟨0, by rw [hpt 0, CurveBorel.sdist_self]⟩
  rw [h0, csSup_singleton]

end IGBlueprint.Lib.N7_4
