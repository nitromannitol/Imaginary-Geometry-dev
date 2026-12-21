import IGBlueprint.Lib.N7_4CursorDilation
import IGBlueprint.Lib.N5_3PocketFieldDilation
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N62_4ReadyCarrier
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1Origin
import IGBlueprint.Lib.N42_1ListCode
import InteractingSLE.Spec.Exist.StagedLaw2Flow

/-!
# Node 7.4, Module 22 (board draft): Exact dilation law of `upPass` (`upPass_arc_dil_law`)

Proves strictly from exact `n7_3` Clauses 1–4 + published `N5_3.coupled_dilation`,
`N5_3.dilField_eq_pullAdd`, `N4_6FieldCompose.pullAdd_comp`, `InteractingSLE.Exist.StagedLaw`:
1. **`wdil_heights` & `wdil_atNewRoot`**: `(N61_1.wdil a w).heights k (a * y) = w.heights k y`
   and `(N61_1.wdil a w).atNewRoot k (a * x) = N61_1.wdil a (w.atNewRoot k x)` for all `a > 0`.
2. **`fieldDil_translate_comm`**: `pullAdd hWin (· + a*x) 0 (fieldDil a h) = fieldDil a (pullAdd hWin (· + x) 0 h)`.
3. **`fwdMap_dilReal`, `fwdMapInv_dilReal`, `logDerivFwd_dilReal`**: exact Brownian scaling of
   `QuantumZipper.fwdMap`, `fwdMapInv`, and `logDerivFwd` under `dilPath c W`.
4. **`sdil_zipChart_comm`, `sdil_reword_eq`, `sdil_active_eq`**: exact equivariance of
   `Stage.zipChart`, `Stage.reword`, and `Stage.active` under `sdil c`.
5. **`join_map_dilation`**: `(a.join b).map (dilation r) = (a.map (dilation r)).join (b.map (dilation r))`
   unconditionally for all `a b : Curve` and `r > 0`.
6. **`upPass_arc_dil_law`**: for any `ordinary k`, `s : Side`, valid `u : Wall`, `a > 0`, and
   exact `n7_3` (Clauses 1–4):
   `((passWord k s (u.dil a)).field k).map (fun h => (upPass k s (u.dil a) h).arc) =
     ((passWord k s u).field k).map (fun h => ((upPass k s u h).arc).map (dilation a))`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### 1. Exact `Word.heights` and `Word.atNewRoot` scaling under `N61_1.wdil a` -/

theorem wdil_heights {a : ℝ} (ha : 0 < a) (k : ℝ) (w : Word) (y : ℝ) :
    (N61_1.wdil a w).heights k (a * y) = w.heights k y := by
  unfold Word.heights InteractingSLE.forceBoundaryData
  have hlt : a * y < 0 ↔ y < 0 := by
    constructor <;> intro h <;> nlinarith
  simp only [hlt]
  split_ifs with hy
  · congr 2
    let e : Fin (N61_1.wdil a w).left.length ≃ Fin w.left.length :=
      finCongr (N61_1.length_left a w).symm
    refine Finset.sum_equiv e (fun i => ?_) (fun i _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, N61_1.xL_wdil]
      show a * y < a * w.xL (e i) ↔ y < w.xL (e i)
      exact mul_lt_mul_iff_right₀ ha
    · rw [N61_1.ρL_wdil]; rfl
  · congr 2
    let e : Fin (N61_1.wdil a w).right.length ≃ Fin w.right.length :=
      finCongr (N61_1.length_right a w).symm
    refine Finset.sum_equiv e (fun i => ?_) (fun i _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, N61_1.xR_wdil]
      show a * w.xR (e i) ≤ a * y ↔ w.xR (e i) ≤ y
      exact mul_le_mul_iff_right₀ ha
    · rw [N61_1.ρR_wdil]; rfl

theorem wdil_breaks {a : ℝ} (ha : 0 < a) (w : Word) :
    (N61_1.wdil a w).breaks = w.breaks.image (fun x => a * x) := by
  ext y
  simp only [Word.breaks, N61_1.wdil, Finset.mem_insert, List.mem_toFinset, List.mem_map,
    List.mem_append, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨⟨x, b⟩, (h | h), rfl⟩)
    · exact ⟨0, Or.inl rfl, mul_zero a⟩
    · obtain ⟨⟨x₀, b₀⟩, hx₀, he⟩ := h
      have hx : a * x₀ = x := congrArg Prod.fst he
      exact ⟨x₀, Or.inr ⟨(x₀, b₀), Or.inl hx₀, rfl⟩, hx⟩
    · obtain ⟨⟨x₀, b₀⟩, hx₀, he⟩ := h
      have hx : a * x₀ = x := congrArg Prod.fst he
      exact ⟨x₀, Or.inr ⟨(x₀, b₀), Or.inr hx₀, rfl⟩, hx⟩
  · rintro ⟨x, rfl | ⟨⟨x₀, b₀⟩, (hx₀ | hx₀), rfl⟩, rfl⟩
    · left; exact mul_zero a
    · right; exact ⟨(a * x₀, b₀), Or.inl ⟨(x₀, b₀), hx₀, rfl⟩, rfl⟩
    · right; exact ⟨(a * x₀, b₀), Or.inr ⟨(x₀, b₀), hx₀, rfl⟩, rfl⟩

theorem leftLim_comp_div {a : ℝ} (ha : 0 < a) (b : ℝ → ℝ) (y : ℝ) :
    InteractingSLE.PiecewiseConstantBoundaryData.leftLim (fun z => b (z / a)) (a * y) =
      InteractingSLE.PiecewiseConstantBoundaryData.leftLim b y := by
  unfold InteractingSLE.PiecewiseConstantBoundaryData.leftLim
  have hmap : Filter.map (fun z : ℝ => z / a) (𝓝[<] (a * y)) = 𝓝[<] y := by
    let hhomeo : Homeomorph ℝ ℝ := Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha.ne')
    have h1 : ∀ z : ℝ, z / a = hhomeo z := fun z => by
      change z / a = z * a⁻¹; exact div_eq_mul_inv z a
    simp_rw [h1]
    rw [nhdsWithin, Filter.map_inf hhomeo.injective, hhomeo.map_nhds_eq, Filter.map_principal]
    congr 1
    · change 𝓝 (a * y * a⁻¹) = 𝓝 y
      rw [mul_right_comm, mul_inv_cancel₀ ha.ne', one_mul]
    · congr 1
      ext u; simp only [mem_image, mem_Iio]
      constructor
      · rintro ⟨z, hz, rfl⟩
        change z * a⁻¹ < y
        rw [← div_eq_mul_inv, div_lt_iff₀ ha]; linarith
      · intro hu
        refine ⟨a * u, by nlinarith, ?_⟩
        change a * u * a⁻¹ = u
        rw [mul_right_comm, mul_inv_cancel₀ ha.ne', one_mul]
  unfold limUnder
  rw [show (fun z : ℝ => b (z / a)) = b ∘ (fun z : ℝ => z / a) from rfl, ← Filter.map_map, hmap]

theorem rightLim_comp_div {a : ℝ} (ha : 0 < a) (b : ℝ → ℝ) (y : ℝ) :
    InteractingSLE.PiecewiseConstantBoundaryData.rightLim (fun z => b (z / a)) (a * y) =
      InteractingSLE.PiecewiseConstantBoundaryData.rightLim b y := by
  unfold InteractingSLE.PiecewiseConstantBoundaryData.rightLim
  have hmap : Filter.map (fun z : ℝ => z / a) (𝓝[>] (a * y)) = 𝓝[>] y := by
    let hhomeo : Homeomorph ℝ ℝ := Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha.ne')
    have h1 : ∀ z : ℝ, z / a = hhomeo z := fun z => by
      change z / a = z * a⁻¹; exact div_eq_mul_inv z a
    simp_rw [h1]
    rw [nhdsWithin, Filter.map_inf hhomeo.injective, hhomeo.map_nhds_eq, Filter.map_principal]
    congr 1
    · change 𝓝 (a * y * a⁻¹) = 𝓝 y
      rw [mul_right_comm, mul_inv_cancel₀ ha.ne', one_mul]
    · congr 1
      ext u; simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨z, hz, rfl⟩
        change y < z * a⁻¹
        rw [← div_eq_mul_inv, lt_div_iff₀ ha]; linarith
      · intro hu
        refine ⟨a * u, by nlinarith, ?_⟩
        change a * u * a⁻¹ = u
        rw [mul_right_comm, mul_inv_cancel₀ ha.ne', one_mul]
  unfold limUnder
  rw [show (fun z : ℝ => b (z / a)) = b ∘ (fun z : ℝ => z / a) from rfl, ← Filter.map_map, hmap]

theorem orderEmb_image_mul {a : ℝ} (ha : 0 < a) (S : Finset ℝ) :
    ∀ (i : Fin (S.image (fun x => a * x)).card),
      (S.image (fun x => a * x)).orderEmbOfFin rfl i =
        a * S.orderEmbOfFin rfl (Fin.cast (Finset.card_image_of_injective S (mul_right_injective₀ ha.ne')) i) := by
  have hcard : (S.image (fun x => a * x)).card = S.card :=
    Finset.card_image_of_injective S (mul_right_injective₀ ha.ne')
  let f : Fin (S.image (fun x => a * x)).card ↪o ℝ :=
    { toFun := fun i => a * S.orderEmbOfFin rfl (Fin.cast hcard i)
      inj' := fun i j hij => by
        have h1 := mul_left_cancel₀ ha.ne' hij
        have h2 := (S.orderEmbOfFin rfl).injective h1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      map_rel_iff' := fun {i j} => by
        change a * S.orderEmbOfFin rfl (Fin.cast hcard i) ≤ a * S.orderEmbOfFin rfl (Fin.cast hcard j) ↔ i ≤ j
        rw [mul_le_mul_iff_right₀ ha, OrderEmbedding.le_iff_le]
        rfl }
  have hrange : Set.range f = ↑(S.image (fun x => a * x)) := by
    ext y; simp only [mem_range, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨S.orderEmbOfFin rfl (Fin.cast hcard i), Finset.orderEmbOfFin_mem S rfl _, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := hmem
      refine ⟨Fin.cast hcard.symm j, ?_⟩
      change a * S.orderEmbOfFin rfl (Fin.cast hcard (Fin.cast hcard.symm j)) = _
      simp
  have heq : (S.image (fun x => a * x)).orderEmbOfFin rfl = f :=
    OrderEmbedding.eq_of_range_eq (by rw [Finset.range_orderEmbOfFin, hrange])
  intro i
  exact congrFun (congrArg DFunLike.coe heq) i

theorem wdil_atNewRoot {a : ℝ} (ha : 0 < a) (k x : ℝ) (w : Word) :
    (N61_1.wdil a w).atNewRoot k (a * x) = N61_1.wdil a (w.atNewRoot k x) := by
  have hb_eq : (N61_1.wdil a w).heights k = fun z => w.heights k (z / a) := funext fun z => by
    have h := wdil_heights ha k w (z / a)
    rwa [mul_div_cancel₀ z ha.ne'] at h
  have hbr : (N61_1.wdil a w).breaks = w.breaks.image (fun t => a * t) := wdil_breaks ha w
  have hj_eq : InteractingSLE.PiecewiseConstantBoundaryData.jumpSet
      ((N61_1.wdil a w).heights k) (N61_1.wdil a w).breaks =
      (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).image (fun t => a * t) := by
    rw [hb_eq, hbr]
    ext y
    simp only [InteractingSLE.PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      rw [leftLim_comp_div ha, rightLim_comp_div ha] at hne
      exact ⟨t, ⟨ht, hne⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hne⟩, rfl⟩
      refine ⟨⟨t, ht, rfl⟩, ?_⟩
      rwa [leftLim_comp_div ha, rightLim_comp_div ha]
  set J := InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks
  have hJL : (J.image (fun t => a * t)).filter (· < a * x) = (J.filter (· < x)).image (fun t => a * t) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hlt⟩
      exact ⟨t, ⟨ht, (mul_lt_mul_iff_right₀ ha).1 hlt⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hlt⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, (mul_lt_mul_iff_right₀ ha).2 hlt⟩
  have hJR : (J.image (fun t => a * t)).filter (a * x < ·) = (J.filter (x < ·)).image (fun t => a * t) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hlt⟩
      exact ⟨t, ⟨ht, (mul_lt_mul_iff_right₀ ha).1 hlt⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hlt⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, (mul_lt_mul_iff_right₀ ha).2 hlt⟩
  have hNL : InteractingSLE.flowLineNL ((N61_1.wdil a w).heights k) (N61_1.wdil a w).breaks (a * x) =
      InteractingSLE.flowLineNL (w.heights k) w.breaks x := by
    unfold InteractingSLE.flowLineNL
    rw [hj_eq, hJL, Finset.card_image_of_injective _ (mul_right_injective₀ ha.ne')]
  have hNR : InteractingSLE.flowLineNR ((N61_1.wdil a w).heights k) (N61_1.wdil a w).breaks (a * x) =
      InteractingSLE.flowLineNR (w.heights k) w.breaks x := by
    unfold InteractingSLE.flowLineNR
    rw [hj_eq, hJR, Finset.card_image_of_injective _ (mul_right_injective₀ ha.ne')]
  have hcardL : ((J.filter (· < x)).image (fun t => a * t)).card = (J.filter (· < x)).card :=
    Finset.card_image_of_injective _ (mul_right_injective₀ ha.ne')
  have hcardR : ((J.filter (x < ·)).image (fun t => a * t)).card = (J.filter (x < ·)).card :=
    Finset.card_image_of_injective _ (mul_right_injective₀ ha.ne')
  have h1_emb : ∀ (S₁ S₂ : Finset ℝ) (hS : S₁ = S₂) (idx : Fin S₁.card),
      S₁.orderEmbOfFin rfl idx = S₂.orderEmbOfFin rfl (Fin.cast (congrArg Finset.card hS) idx) := by
    rintro S₁ _ rfl idx; rfl
  unfold Word.atNewRoot Steps.word N61_1.wdil
  simp only [List.map_ofFn]
  congr 1
  · refine List.ext_getElem (by simp [hNL]) fun n hn1 hn2 => ?_
    simp only [List.length_ofFn] at hn1 hn2
    simp only [List.getElem_ofFn, Function.comp_apply]
    have hidx : (⟨n, hn1⟩ : Fin (InteractingSLE.flowLineNL _ _ _)) =
        Fin.cast hNL.symm ⟨n, hn2⟩ := rfl
    rw [hidx]
    set j : Fin (InteractingSLE.flowLineNL (w.heights k) w.breaks x) := ⟨n, hn2⟩
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cast_zero, InteractingSLE.flowLineXL, InteractingSLE.flowLineRhoL,
        Fin.cons_zero, mul_zero, Prod.mk.injEq, true_and]
      have hll : InteractingSLE.PiecewiseConstantBoundaryData.leftLim ((N61_1.wdil a w).heights k) (a * x) =
          InteractingSLE.PiecewiseConstantBoundaryData.leftLim (w.heights k) x := by
        rw [hb_eq]; exact leftLim_comp_div ha _ _
      rw [hll]
    | succ i =>
      have hcast : Fin.cast hNL.symm i.succ =
          (Fin.cast (by unfold InteractingSLE.flowLineNL at hNL; omega) i).succ := rfl
      rw [hcast]
      simp only [InteractingSLE.flowLineXL, InteractingSLE.flowLineRhoL, Fin.cons_succ,
        Prod.mk.injEq]
      have hemb : ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet
            ((N61_1.wdil a w).heights k) (N61_1.wdil a w).breaks).filter (· < a * x)).orderEmbOfFin rfl
            (Fin.rev (Fin.cast (by unfold InteractingSLE.flowLineNL at hNL; omega) i)) =
          a * (J.filter (· < x)).orderEmbOfFin rfl (Fin.rev i) := by
        rw [h1_emb _ _ (by rw [hj_eq, hJL]), orderEmb_image_mul ha (J.filter (· < x))]
        congr 2
        ext; simp [Fin.val_rev, hcardL]
      have hll_y : ∀ y, InteractingSLE.PiecewiseConstantBoundaryData.leftLim ((N61_1.wdil a w).heights k) (a * y) =
          InteractingSLE.PiecewiseConstantBoundaryData.leftLim (w.heights k) y := fun y => by
        rw [hb_eq]; exact leftLim_comp_div ha _ _
      have hrl_y : ∀ y, InteractingSLE.PiecewiseConstantBoundaryData.rightLim ((N61_1.wdil a w).heights k) (a * y) =
          InteractingSLE.PiecewiseConstantBoundaryData.rightLim (w.heights k) y := fun y => by
        rw [hb_eq]; exact rightLim_comp_div ha _ _
      dsimp only at hemb ⊢
      refine ⟨?_, ?_⟩
      · have h1 := congrArg (fun t => t - a * x) hemb; dsimp only at h1; linarith
      · simp only [hemb, hll_y, hrl_y]
  · refine List.ext_getElem (by simp [hNR]) fun n hn1 hn2 => ?_
    simp only [List.length_ofFn] at hn1 hn2
    simp only [List.getElem_ofFn, Function.comp_apply]
    have hidx : (⟨n, hn1⟩ : Fin (InteractingSLE.flowLineNR _ _ _)) =
        Fin.cast hNR.symm ⟨n, hn2⟩ := rfl
    rw [hidx]
    set j : Fin (InteractingSLE.flowLineNR (w.heights k) w.breaks x) := ⟨n, hn2⟩
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cast_zero, InteractingSLE.flowLineXR, InteractingSLE.flowLineRhoR,
        Fin.cons_zero, mul_zero, Prod.mk.injEq, true_and]
      have hrl : InteractingSLE.PiecewiseConstantBoundaryData.rightLim ((N61_1.wdil a w).heights k) (a * x) =
          InteractingSLE.PiecewiseConstantBoundaryData.rightLim (w.heights k) x := by
        rw [hb_eq]; exact rightLim_comp_div ha _ _
      rw [hrl]
    | succ i =>
      have hcast : Fin.cast hNR.symm i.succ =
          (Fin.cast (by unfold InteractingSLE.flowLineNR at hNR; omega) i).succ := rfl
      rw [hcast]
      simp only [InteractingSLE.flowLineXR, InteractingSLE.flowLineRhoR, Fin.cons_succ,
        Prod.mk.injEq]
      have hemb : ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet
            ((N61_1.wdil a w).heights k) (N61_1.wdil a w).breaks).filter (a * x < ·)).orderEmbOfFin rfl
            (Fin.cast (by unfold InteractingSLE.flowLineNR at hNR; omega) i) =
          a * (J.filter (x < ·)).orderEmbOfFin rfl i := by
        rw [h1_emb _ _ (by rw [hj_eq, hJR]), orderEmb_image_mul ha (J.filter (x < ·))]
        congr 2
      have hll_y : ∀ y, InteractingSLE.PiecewiseConstantBoundaryData.leftLim ((N61_1.wdil a w).heights k) (a * y) =
          InteractingSLE.PiecewiseConstantBoundaryData.leftLim (w.heights k) y := fun y => by
        rw [hb_eq]; exact leftLim_comp_div ha _ _
      have hrl_y : ∀ y, InteractingSLE.PiecewiseConstantBoundaryData.rightLim ((N61_1.wdil a w).heights k) (a * y) =
          InteractingSLE.PiecewiseConstantBoundaryData.rightLim (w.heights k) y := fun y => by
        rw [hb_eq]; exact rightLim_comp_div ha _ _
      dsimp only at hemb ⊢
      refine ⟨?_, ?_⟩
      · have h1 := congrArg (fun t => t - a * x) hemb; dsimp only at h1; linarith
      · simp only [hemb, hll_y, hrl_y]

/-! ### 2. `fieldDil a` commutes with real translations -/

theorem fieldDil_translate_comm {a : ℝ} (ha : 0 < a) (x : ℝ) (h : HField) :
    pullAdd hWin (fun z : ℂ => z + ((a * x : ℝ) : ℂ)) (fun _ => 0) (fieldDil a h) =
      fieldDil a (pullAdd hWin (fun z : ℂ => z + (x : ℂ)) (fun _ => 0) h) := by
  have hd_sc : DifferentiableOn ℂ (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) :=
    (differentiable_id.const_mul _).differentiableOn
  have hi_sc : InjOn (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) := fun z _ w _ he =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_ne_zero ha.ne')) he
  have hm_sc : MapsTo (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) (points hWin) := fun z hz => by
    change 0 < (((a⁻¹ : ℝ) : ℂ) * z).im
    simpa [Complex.mul_im] using mul_pos (inv_pos.2 ha) hz
  have hd_tr : ∀ r : ℝ, DifferentiableOn ℂ (fun z : ℂ => z + (r : ℂ)) (points hWin) := fun r =>
    (differentiable_id.add (differentiable_const _)).differentiableOn
  have hi_tr : ∀ r : ℝ, InjOn (fun z : ℂ => z + (r : ℂ)) (points hWin) := fun r z _ w _ he =>
    add_right_cancel he
  have hm_tr : ∀ r : ℝ, MapsTo (fun z : ℂ => z + (r : ℂ)) (points hWin) (points hWin) := fun r z hz => by
    change 0 < (z + (r : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
  unfold fieldDil
  rw [N4_6FieldCompose.pullAdd_comp hd_sc hi_sc hm_sc continuousOn_const (hd_tr (a * x))
      (hi_tr (a * x)) (hm_tr (a * x)) continuousOn_const h,
    N4_6FieldCompose.pullAdd_comp (hd_tr x) (hi_tr x) (hm_tr x) continuousOn_const
      hd_sc hi_sc hm_sc continuousOn_const h]
  have hcomp : ((fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) ∘ fun z : ℂ => z + ((a * x : ℝ) : ℂ)) =
      ((fun z : ℂ => z + (x : ℂ)) ∘ fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) := funext fun z => by
    simp only [Function.comp_apply, Complex.ofReal_mul]
    rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
  rw [hcomp]

/-! ### 3. Brownian scaling of `fwdMap`, `fwdMapInv`, and `logDerivFwd` -/

theorem fwdMap_dilReal {c : ℝ≥0} (hc : c ≠ 0) (W : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (y : ℂ) :
    let a : ℝ := (√(c : ℝ))⁻¹
    QuantumZipper.fwdMap (fun r => a * W (c * r)) s ((a : ℂ) * y) =
      (a : ℂ) * QuantumZipper.fwdMap W (c * s) y ∧
    ((∃ u, QuantumZipper.IsForwardSol (fun r => a * W (c * r)) ((a : ℂ) * y) s u) ↔
      ∃ u, QuantumZipper.IsForwardSol W y (c * s) u) := by
  intro a
  have hcpos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.2 hcpos
  have ha_def : a = (Real.sqrt c)⁻¹ := rfl
  have hW_eq : (fun r => a * W (c * r)) = fun r => W (c * r) / Real.sqrt c := funext fun r => by
    rw [ha_def, div_eq_inv_mul]
  have hy_eq : (a : ℂ) * y = y / Real.sqrt c := by
    rw [ha_def, Complex.ofReal_inv, div_eq_inv_mul]
  have hiff : (∃ u, QuantumZipper.IsForwardSol (fun r => a * W (c * r)) ((a : ℂ) * y) s u) ↔
      ∃ u, QuantumZipper.IsForwardSol W y (c * s) u := by
    constructor
    · rintro ⟨v, hv⟩
      have hcinv : (0 : ℝ) < (c : ℝ)⁻¹ := inv_pos.2 hcpos
      have hs' : s = (c : ℝ)⁻¹ * (c * s) := by rw [inv_mul_cancel_left₀ hcpos.ne']
      rw [hs'] at hv
      have hsc := InteractingSLE.Exist.StagedLaw.isForwardSol_scale hcinv hv
      refine ⟨fun r => v ((c : ℝ)⁻¹ * r) / Real.sqrt (c : ℝ)⁻¹, ?_⟩
      have eW : (fun r => (fun r' => a * W (c * r')) ((c : ℝ)⁻¹ * r) / Real.sqrt (c : ℝ)⁻¹) = W := funext fun r => by
        simp only [ha_def, Real.sqrt_inv, mul_inv_cancel_left₀ hcpos.ne', div_inv_eq_mul]
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul]
      have ey : (a : ℂ) * y / Real.sqrt (c : ℝ)⁻¹ = y := by
        simp only [ha_def, Real.sqrt_inv, Complex.ofReal_inv, div_inv_eq_mul]
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hsq.ne'), one_mul]
      rwa [eW, ey] at hsc
    · rintro ⟨u, hu⟩
      rw [hW_eq, hy_eq]
      exact ⟨_, InteractingSLE.Exist.StagedLaw.isForwardSol_scale hcpos hu⟩
  refine ⟨?_, hiff⟩
  by_cases hex : ∃ u, QuantumZipper.IsForwardSol W y (c * s) u
  · obtain ⟨u, hu⟩ := hex
    have hsc := InteractingSLE.Exist.StagedLaw.isForwardSol_scale hcpos hu
    rw [hW_eq, hy_eq, QuantumZipper.F1.fwdMap_eq_of_isForwardSol hsc ⟨hs, le_rfl⟩,
      QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨mul_nonneg hcpos.le hs, le_rfl⟩]
    rw [ha_def, Complex.ofReal_inv, div_eq_inv_mul]
  · rw [InteractingSLE.Exist.StagedLaw.fwdMap_of_not hex,
      InteractingSLE.Exist.StagedLaw.fwdMap_of_not (fun h => hex (hiff.1 h)), mul_zero]

theorem fwdMapInv_dilReal {c : ℝ≥0} (hc : c ≠ 0) {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : z ∈ H) :
    let a : ℝ := (√(c : ℝ))⁻¹
    QuantumZipper.fwdMapInv (fun r => a * W (c * r)) s ((a : ℂ) * z) =
      (a : ℂ) * QuantumZipper.fwdMapInv W (c * s) z := by
  intro a
  have hcpos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have hapos : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hcpos)
  have hW' : Continuous (fun r => a * W (c * r)) :=
    continuous_const.mul (hW.comp (continuous_const.mul continuous_id))
  have hW'0 : (fun r => a * W (c * r)) 0 = 0 := by simp [hW0]
  set y := QuantumZipper.fwdMapInv W (c * s) z
  have hyH : y ∈ H := QuantumZipper.RS.fwdMapInv_mem_H hW hW0 (mul_nonneg hcpos.le hs) hz
  have hy_not_hull : y ∈ H \ QuantumZipper.fwdHull W (c * s) :=
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 (mul_nonneg hcpos.le hs) hz
  have hfwd_y : QuantumZipper.fwdMap W (c * s) y = z :=
    QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 (mul_nonneg hcpos.le hs) hz
  have hay_H : (a : ℂ) * y ∈ H := by
    change 0 < ((a : ℂ) * y).im; simpa [Complex.mul_im] using mul_pos hapos hyH
  have hex_y : ∃ u, QuantumZipper.IsForwardSol W y (c * s) u :=
    QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull (mul_nonneg hcpos.le hs) hyH hy_not_hull.2
  have hay_not_hull : (a : ℂ) * y ∈ H \ QuantumZipper.fwdHull (fun r => a * W (c * r)) s := by
    refine ⟨hay_H, ?_⟩
    have hlt : ENNReal.ofReal (c * s) < QuantumZipper.swallowTime W y := by
      by_contra hle; exact hy_not_hull.2 ⟨hyH, not_lt.1 hle⟩
    obtain ⟨_, ⟨T, ⟨hT0, u, hu⟩, rfl⟩, hlt'⟩ := lt_sSup_iff.1 hlt
    have hcsT : c * s < T := (ENNReal.ofReal_lt_ofReal_iff'.1 hlt').1
    have hss' : s < T / c := (lt_div_iff₀ hcpos).2 (by linarith)
    have hmul : c * (T / c) = T := mul_div_cancel₀ T hcpos.ne'
    have hex_ay' : ∃ u', QuantumZipper.IsForwardSol (fun r => a * W (c * r)) ((a : ℂ) * y) (T / c) u' :=
      (fwdMap_dilReal hc W (hs.trans hss'.le) y).2.2 ⟨u, by rwa [hmul]⟩
    exact QuantumZipper.LoewnerAlgebra.not_mem_fwdHull_of_sol hs hss' hex_ay'
  have hfwd_ay : QuantumZipper.fwdMap (fun r => a * W (c * r)) s ((a : ℂ) * y) = (a : ℂ) * z := by
    rw [(fwdMap_dilReal hc W hs y).1, hfwd_y]
  rw [← hfwd_ay]
  exact QuantumZipper.RS.fwdMapInv_fwdMap hW' hW'0 hs hay_not_hull

theorem logDerivFwd_dilReal {c : ℝ≥0} (hc : c ≠ 0) (W : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (y : ℂ) :
    let a : ℝ := (√(c : ℝ))⁻¹
    QuantumZipper.logDerivFwd (fun r => a * W (c * r)) T ((a : ℂ) * y) =
      QuantumZipper.logDerivFwd W (c * T) y := by
  intro a
  have hcpos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have hapos : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hcpos)
  have ha2c : (a : ℂ) ^ 2 * (c : ℂ) = 1 := by
    have : a ^ 2 * (c : ℝ) = 1 := by
      dsimp only [a]; rw [inv_pow, Real.sq_sqrt hcpos.le, inv_mul_cancel₀ hcpos.ne']
    exact_mod_cast this
  unfold QuantumZipper.logDerivFwd
  congr 1
  have heq : EqOn (fun s : ℝ => (2 : ℂ) / (QuantumZipper.fwdMap (fun r => a * W (c * r)) s ((a : ℂ) * y)) ^ 2)
      (fun s : ℝ => (c : ℂ) * ((2 : ℂ) / (QuantumZipper.fwdMap W (c * s) y) ^ 2)) (uIcc 0 T) := fun s hs => by
    have hs0 : 0 ≤ s := by rw [Set.uIcc_of_le hT] at hs; exact hs.1
    have hfw := (fwdMap_dilReal hc W hs0 y).1
    change (2 : ℂ) / (QuantumZipper.fwdMap (fun r => (√(c : ℝ))⁻¹ * W (c * r)) s
      ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * y)) ^ 2 = _
    rw [hfw, mul_pow]
    have hinv : ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) ^ 2)⁻¹ = (c : ℂ) := by
      have ha2 : (((√(c : ℝ))⁻¹ : ℝ) : ℂ) ^ 2 * (c : ℂ) = 1 := ha2c
      rw [inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right (by rw [mul_comm]; exact ha2)
    rw [div_mul_eq_div_div, div_eq_mul_inv (2 : ℂ) _, hinv, mul_comm]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun r : ℝ => (2 : ℂ) / (QuantumZipper.fwdMap W r y) ^ 2) hcpos.ne' (a := 0) (b := T)
  simp only [mul_zero] at hcomp
  rw [hcomp, Complex.real_smul]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcpos.ne'
  rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hcC, one_mul]

/-! ### 4. Exact `sdil c` equivariance of `Stage.zipChart`, `Stage.reword`, and `Stage.active` -/

theorem sdil_realDriver {c : ℝ≥0} (hc : c ≠ 0) (a₁ : Stage) :
    (N61_1.sdil c a₁).toDrive.realDriver =
      fun r : ℝ => (√(c : ℝ))⁻¹ * a₁.toDrive.realDriver (c * r) := funext fun r => by
  show (√(c : ℝ))⁻¹ * a₁.W (c * r.toNNReal) = (√(c : ℝ))⁻¹ * a₁.W ((c : ℝ) * r).toNNReal
  congr 2
  exact InteractingSLE.Sec7.Dilation.mul_toNNReal c r

theorem sdil_zipChart_comm {c : ℝ≥0} (hc : c ≠ 0) {a₁ : Stage}
    (hg : a₁.generated) (hW : Continuous a₁.W) (hW0 : a₁.W 0 = 0)
    {t : ℝ≥0} (hl : (t : ℝ≥0∞) ≤ a₁.life) :
    let a : ℝ := (√(c : ℝ))⁻¹
    EqOn ((N61_1.sdil c a₁).zipChart (t / c) ∘ dilation a)
      (dilation a ∘ a₁.zipChart t) (closure half) := by
  intro a
  have hcpos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have hapos : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hcpos)
  have hWr : Continuous a₁.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hWr0 : a₁.toDrive.realDriver 0 = 0 := by show a₁.W (0 : ℝ).toNNReal = 0; simpa using hW0
  have hunzip : ∀ z ∈ H, (N61_1.sdil c a₁).unzip (t / c) ((a : ℂ) * z) = (a : ℂ) * a₁.unzip t z := fun z hz => by
    unfold Stage.unzip
    rw [sdil_realDriver hc a₁]
    have hct : (c : ℝ) * ((t / c : ℝ≥0) : ℝ) = (t : ℝ) := by
      simp only [NNReal.coe_div]; exact mul_div_cancel₀ _ hcpos.ne'
    have h := fwdMapInv_dilReal hc hWr hWr0 (t / c).coe_nonneg hz
    simpa only [hct] using h
  by_cases ht0 : t = 0
  · subst ht0
    have h0a := N42_1Origin.zipChart_zero hW hW0
    have h0b := N42_1Origin.zipChart_zero (a := N61_1.sdil c a₁) (N61_1.continuous_dil c hW)
      (by show (√(c : ℝ))⁻¹ * a₁.W (c * 0) = 0; simp [hW0])
    have hdc := N61_1.continuous_dilation hapos.ne'
    have hmaps_a : MapsTo (dilation a) (closure half) (closure half) := by
      rw [N17_2Chart.dilation_eq]; exact N17_2Chart.mapsTo_aff hapos 0
    intro z hz
    simp only [zero_div, Function.comp_apply, h0b (hmaps_a hz), h0a hz, id_eq]
  · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
    have htcpos : 0 < t / c := div_pos htpos (pos_iff_ne_zero.2 hc)
    have hg' : (N61_1.sdil c a₁).generated := N61_1.generated_sdil hc hg
    have hl' : ((t / c : ℝ≥0) : ℝ≥0∞) ≤ (N61_1.sdil c a₁).life := by
      show ((t / c : ℝ≥0) : ℝ≥0∞) ≤ a₁.life / c
      rw [ENNReal.coe_div hc]
      exact ENNReal.div_le_div_right hl _
    have h1 := N42_1ClosedChart.zipChart_closed hg hW hW0 htpos hl
    have h2 := N42_1ClosedChart.zipChart_closed hg' (N61_1.continuous_dil c hW)
      (by simp [N61_1.sdil, InteractingSLE.Sec7.Dilation.dilPath, hW0]) htcpos hl'
    have hdc := N61_1.continuous_dilation hapos.ne'
    have hmaps_a : MapsTo (dilation a) (closure half) (closure half) := by
      rw [N17_2Chart.dilation_eq]; exact N17_2Chart.mapsTo_aff hapos 0
    have hc1 : ContinuousOn ((N61_1.sdil c a₁).zipChart (t / c) ∘ dilation a) (closure half) :=
      h2.1.comp hdc.continuousOn hmaps_a
    have hc2 : ContinuousOn (dilation a ∘ a₁.zipChart t) (closure half) :=
      hdc.continuousOn.comp h1.1 (mapsTo_univ _ _)
    have heq_half : EqOn ((N61_1.sdil c a₁).zipChart (t / c) ∘ dilation a)
        (dilation a ∘ a₁.zipChart t) half := by
      rintro _ ⟨z, hz, rfl⟩
      have hza : (a : ℂ) * z ∈ H := by
        change 0 < ((a : ℂ) * z).im
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hapos hz
      change (N61_1.sdil c a₁).zipChart (t / c) (pt ((a : ℂ) * z)) = dilation a (a₁.zipChart t (pt z))
      rw [h2.2.2.1 _ hza, h1.2.2.1 z hz, hunzip z hz]
      rfl
    exact heq_half.of_subset_closure hc1 hc2 subset_closure subset_rfl

theorem sdil_reword_eq {c : ℝ≥0} (hc : c ≠ 0) (a₁ : Stage) (w : Word) (t : ℝ≥0) :
    let a : ℝ := (√(c : ℝ))⁻¹
    (N61_1.sdil c a₁).reword (N61_1.wdil a w) (t / c) = N61_1.wdil a (a₁.reword w t) := by
  intro a
  have hct : c * (t / c) = t := mul_div_cancel₀ t hc
  unfold Stage.reword N61_1.wdil
  simp only [List.map_ofFn]
  congr 1
  · refine List.ext_getElem (by simp) fun n hn1 hn2 => ?_
    simp only [List.getElem_ofFn, Function.comp_apply, Drive.left, N61_1.sdil,
      InteractingSLE.Sec7.Dilation.dilPath, hct]
    refine Prod.ext ?_ (N61_1.ρL_wdil a w ⟨n, by simpa using hn2⟩)
    show (√(c : ℝ))⁻¹ * a₁.V .left n (c * (t / c)) - (√(c : ℝ))⁻¹ * a₁.W (c * (t / c)) =
      (√(c : ℝ))⁻¹ * (a₁.V .left n t - a₁.W t)
    rw [hct]; ring
  · refine List.ext_getElem (by simp) fun n hn1 hn2 => ?_
    simp only [List.getElem_ofFn, Function.comp_apply, Drive.right, N61_1.sdil,
      InteractingSLE.Sec7.Dilation.dilPath, hct]
    refine Prod.ext ?_ (N61_1.ρR_wdil a w ⟨n, by simpa using hn2⟩)
    show (√(c : ℝ))⁻¹ * a₁.V .right n (c * (t / c)) - (√(c : ℝ))⁻¹ * a₁.W (c * (t / c)) =
      (√(c : ℝ))⁻¹ * (a₁.V .right n t - a₁.W t)
    rw [hct]; ring

theorem sdil_active_eq {c : ℝ≥0} (hc : c ≠ 0) {a₁ : Stage}
    (hW : Continuous a₁.W) (hW0 : a₁.W 0 = 0) (k : ℝ) (h : HField) (t : ℝ≥0) :
    let a : ℝ := (√(c : ℝ))⁻¹
    (N61_1.sdil c a₁).active k (fieldDil a h) (t / c) = fieldDil a (a₁.active k h t) := by
  intro a
  have hcpos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have hapos : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hcpos)
  have hWr : Continuous a₁.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hWr0 : a₁.toDrive.realDriver 0 = 0 := by show a₁.W (0 : ℝ).toNNReal = 0; simpa using hW0
  have hWr' : Continuous (N61_1.sdil c a₁).toDrive.realDriver := by
    rw [sdil_realDriver hc a₁]
    exact continuous_const.mul (hWr.comp (continuous_const.mul continuous_id))
  have hWr'0 : (N61_1.sdil c a₁).toDrive.realDriver 0 = 0 := by
    rw [sdil_realDriver hc a₁]; simp [hWr0]
  have hct : (c : ℝ) * ((t / c : ℝ≥0) : ℝ) = (t : ℝ) := by
    simp only [NNReal.coe_div]; exact mul_div_cancel₀ _ hcpos.ne'
  have hd_sc : DifferentiableOn ℂ (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) :=
    (differentiable_id.const_mul _).differentiableOn
  have hi_sc : InjOn (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) := fun z _ w _ he =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_ne_zero hapos.ne')) he
  have hm_sc : MapsTo (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) (points hWin) := fun z hz => by
    change 0 < (((a⁻¹ : ℝ) : ℂ) * z).im
    simpa [Complex.mul_im] using mul_pos (inv_pos.2 hapos) hz
  have hd_u : DifferentiableOn ℂ (a₁.unzip t) (points hWin) :=
    QuantumZipper.RS.differentiableOn_fwdMapInv hWr hWr0 t.coe_nonneg
  have hi_u : InjOn (a₁.unzip t) (points hWin) := fun z hz w hw he => by
    have h1 := QuantumZipper.RS.fwdMap_fwdMapInv hWr hWr0 t.coe_nonneg hz
    have h2 := QuantumZipper.RS.fwdMap_fwdMapInv hWr hWr0 t.coe_nonneg hw
    rw [← h1, ← h2]; exact congrArg _ he
  have hm_u : MapsTo (a₁.unzip t) (points hWin) (points hWin) := fun z hz =>
    QuantumZipper.RS.fwdMapInv_mem_H hWr hWr0 t.coe_nonneg hz
  have hd_u' : DifferentiableOn ℂ ((N61_1.sdil c a₁).unzip (t / c)) (points hWin) :=
    QuantumZipper.RS.differentiableOn_fwdMapInv hWr' hWr'0 (t / c).coe_nonneg
  have hi_u' : InjOn ((N61_1.sdil c a₁).unzip (t / c)) (points hWin) := fun z hz w hw he => by
    have h1 := QuantumZipper.RS.fwdMap_fwdMapInv hWr' hWr'0 (t / c).coe_nonneg hz
    have h2 := QuantumZipper.RS.fwdMap_fwdMapInv hWr' hWr'0 (t / c).coe_nonneg hw
    rw [← h1, ← h2]; exact congrArg _ he
  have hm_u' : MapsTo ((N61_1.sdil c a₁).unzip (t / c)) (points hWin) (points hWin) := fun z hz =>
    QuantumZipper.RS.fwdMapInv_mem_H hWr' hWr'0 (t / c).coe_nonneg hz
  have hb_u : ContinuousOn (fun z => chi k * (QuantumZipper.logDerivFwd a₁.toDrive.realDriver t (a₁.unzip t z)).im) (points hWin) :=
    continuousOn_const.mul (N37_3.continuousOn_logTerm hWr hWr0 t.coe_nonneg)
  have hb_u' : ContinuousOn (fun z => chi k * (QuantumZipper.logDerivFwd (N61_1.sdil c a₁).toDrive.realDriver ((t / c : ℝ≥0) : ℝ) ((N61_1.sdil c a₁).unzip (t / c) z)).im) (points hWin) :=
    continuousOn_const.mul (N37_3.continuousOn_logTerm hWr' hWr'0 (t / c).coe_nonneg)
  unfold Stage.active fieldDil
  rw [N4_6FieldCompose.pullAdd_comp hd_sc hi_sc hm_sc continuousOn_const hd_u' hi_u' hm_u' hb_u' h,
    N4_6FieldCompose.pullAdd_comp hd_u hi_u hm_u hb_u hd_sc hi_sc hm_sc continuousOn_const h]
  have hcomp_on : EqOn ((fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) ∘ (N61_1.sdil c a₁).unzip (t / c))
      (a₁.unzip t ∘ fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) := fun z hz => by
    have hzi : ((a⁻¹ : ℝ) : ℂ) * z ∈ H := hm_sc hz
    have hu := fwdMapInv_dilReal hc hWr hWr0 (t / c).coe_nonneg hzi
    dsimp only at hu
    simp only [Function.comp_apply, Stage.unzip, sdil_realDriver hc a₁, hct]
    have haz : (((√(c : ℝ))⁻¹ : ℝ) : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z := by
      change (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hapos.ne', Complex.ofReal_one, one_mul]
    rw [haz] at hu
    rw [hu, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hapos.ne', Complex.ofReal_one, one_mul]
  have hadd_on : EqOn (fun z => 0 + chi k * (QuantumZipper.logDerivFwd (N61_1.sdil c a₁).toDrive.realDriver (t / c) ((N61_1.sdil c a₁).unzip (t / c) z)).im)
      (fun z => chi k * (QuantumZipper.logDerivFwd a₁.toDrive.realDriver t (a₁.unzip t (((a⁻¹ : ℝ) : ℂ) * z))).im + 0) (points hWin) := fun z hz => by
    simp only [zero_add, add_zero]
    congr 2
    have hzi : ((a⁻¹ : ℝ) : ℂ) * z ∈ H := hm_sc hz
    have hu := fwdMapInv_dilReal hc hWr hWr0 (t / c).coe_nonneg hzi
    dsimp only at hu
    have haz : (((√(c : ℝ))⁻¹ : ℝ) : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z := by
      change (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hapos.ne', Complex.ofReal_one, one_mul]
    rw [haz] at hu
    simp only [Stage.unzip, sdil_realDriver hc a₁, hct] at hu ⊢
    rw [hu]
    simpa only [hct] using logDerivFwd_dilReal hc a₁.toDrive.realDriver (t / c).coe_nonneg
      (QuantumZipper.fwdMapInv a₁.toDrive.realDriver t (((a⁻¹ : ℝ) : ℂ) * z))
  -- Apply `N4_6FieldCompose.pullAdd_rule` on both sides to equate the two `pullAdd`s on `points hWin`!
  have hd1 := hd_sc.comp hd_u' hm_u'
  have hi1 := hi_sc.comp hi_u' hm_u'
  have hm1 := hm_sc.comp hm_u'
  have ha1 := (continuousOn_const.comp hd_u'.continuousOn hm_u').add hb_u'
  have hd2 := hd_u.comp hd_sc hm_sc
  have hi2 := hi_u.comp hi_sc hm_sc
  have hm2 := hm_u.comp hm_sc
  have ha2 := (hb_u.comp hd_sc.continuousOn hm_sc).add continuousOn_const
  obtain ⟨P1, hP1s, hP1e, -, hP1j⟩ := N4_6FieldCompose.pullAdd_rule hd1 hi1 hm1 ha1
  obtain ⟨P2, hP2s, hP2e, -, hP2j⟩ := N4_6FieldCompose.pullAdd_rule hd2 hi2 hm2 ha2
  refine ContinuousLinearMap.ext fun φ => ?_
  rw [hP1e, hP2e]
  have hPeq : P1 φ = P2 φ := by
    ext y
    by_cases hy : y ∈ (a₁.unzip t ∘ fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) '' points hWin
    · obtain ⟨z, hz, rfl⟩ := hy
      have hderiv : deriv ((fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) ∘ (N61_1.sdil c a₁).unzip (t / c)) z =
          deriv (a₁.unzip t ∘ fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) z :=
        hcomp_on.deriv hWin.isOpen hz
      have hne : deriv (a₁.unzip t ∘ fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) z ≠ 0 :=
        QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen hd2 hi2 hz
      have h1 := hP1j φ z hz
      have h2 := hP2j φ z hz
      rw [hcomp_on hz, hderiv] at h1
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hne)) (h1.trans h2.symm)
    · have hy1 : y ∉ ((fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) ∘ (N61_1.sdil c a₁).unzip (t / c)) '' points hWin := by
        rwa [hcomp_on.image_eq]
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hy1 (hP1s φ hm)),
        image_eq_zero_of_notMem_tsupport (fun hm => hy (hP2s φ hm))]
  rw [hPeq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ points hWin
  · rw [hadd_on hz]
  · rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (φ.tsupport_subset hm)), mul_zero, mul_zero]

/-! ### 5. Unconditional dilation equivariance of `Curve.join` -/

/-- Gluing two order-isomorphisms of `unitInterval` at `1 / 2`. -/
private def glueOrderIso (e₁ e₂ : unitInterval ≃o unitInterval) : unitInterval ≃o unitInterval :=
  let hsub1 : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → 2 * (t : ℝ) ∈ unitInterval := fun t ht =>
    ⟨by linarith [t.2.1], by linarith⟩
  let hsub2 : ∀ t : unitInterval, ¬ (t : ℝ) ≤ 1 / 2 → 2 * (t : ℝ) - 1 ∈ unitInterval := fun t ht =>
    ⟨by linarith, by linarith [t.2.2]⟩
  let f : unitInterval → unitInterval := fun t =>
    if h : (t : ℝ) ≤ 1 / 2 then
      ⟨((e₁ ⟨2 * (t : ℝ), hsub1 t h⟩ : unitInterval) : ℝ) / 2,
        ⟨by have := (e₁ ⟨2 * (t : ℝ), hsub1 t h⟩).2.1; linarith,
         by have := (e₁ ⟨2 * (t : ℝ), hsub1 t h⟩).2.2; linarith⟩⟩
    else
      ⟨(1 + ((e₂ ⟨2 * (t : ℝ) - 1, hsub2 t h⟩ : unitInterval) : ℝ)) / 2,
        ⟨by have := (e₂ ⟨2 * (t : ℝ) - 1, hsub2 t h⟩).2.1; linarith,
         by have := (e₂ ⟨2 * (t : ℝ) - 1, hsub2 t h⟩).2.2; linarith⟩⟩
  let g : unitInterval → unitInterval := fun t =>
    if h : (t : ℝ) ≤ 1 / 2 then
      ⟨((e₁.symm ⟨2 * (t : ℝ), hsub1 t h⟩ : unitInterval) : ℝ) / 2,
        ⟨by have := (e₁.symm ⟨2 * (t : ℝ), hsub1 t h⟩).2.1; linarith,
         by have := (e₁.symm ⟨2 * (t : ℝ), hsub1 t h⟩).2.2; linarith⟩⟩
    else
      ⟨(1 + ((e₂.symm ⟨2 * (t : ℝ) - 1, hsub2 t h⟩ : unitInterval) : ℝ)) / 2,
        ⟨by have := (e₂.symm ⟨2 * (t : ℝ) - 1, hsub2 t h⟩).2.1; linarith,
         by have := (e₂.symm ⟨2 * (t : ℝ) - 1, hsub2 t h⟩).2.2; linarith⟩⟩
  have he2_0 : e₂ 0 = 0 := le_antisymm (by
    have hle : (0 : unitInterval) ≤ e₂.symm 0 := (e₂.symm 0).2.1
    have h := e₂.monotone hle
    rwa [e₂.apply_symm_apply] at h) (e₂ 0).2.1
  have hf_half : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → (f t : ℝ) ≤ 1 / 2 := fun t ht => by
    dsimp only [f]; rw [dif_pos ht]; linarith [(e₁ ⟨2 * (t : ℝ), hsub1 t ht⟩).2.2]
  have hf_gt : ∀ t : unitInterval, ¬ (t : ℝ) ≤ 1 / 2 → ¬ (f t : ℝ) ≤ 1 / 2 := fun t ht => by
    dsimp only [f]; rw [dif_neg ht]
    have hgt0 : (0 : unitInterval) < ⟨2 * (t : ℝ) - 1, hsub2 t ht⟩ := by
      show (0 : ℝ) < 2 * (t : ℝ) - 1; linarith
    have hegt : (0 : ℝ) < (e₂ ⟨2 * (t : ℝ) - 1, hsub2 t ht⟩ : ℝ) := by
      have := e₂.strictMono hgt0; rwa [he2_0] at this
    linarith
  have hg_half : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → (g t : ℝ) ≤ 1 / 2 := fun t ht => by
    dsimp only [g]; rw [dif_pos ht]; linarith [(e₁.symm ⟨2 * (t : ℝ), hsub1 t ht⟩).2.2]
  have hg_gt : ∀ t : unitInterval, ¬ (t : ℝ) ≤ 1 / 2 → ¬ (g t : ℝ) ≤ 1 / 2 := fun t ht => by
    dsimp only [g]; rw [dif_neg ht]
    have he2s_0 : e₂.symm 0 = 0 := by rw [← he2_0, e₂.symm_apply_apply]
    have hgt0 : (0 : unitInterval) < ⟨2 * (t : ℝ) - 1, hsub2 t ht⟩ := by
      show (0 : ℝ) < 2 * (t : ℝ) - 1; linarith
    have hegt : (0 : ℝ) < (e₂.symm ⟨2 * (t : ℝ) - 1, hsub2 t ht⟩ : ℝ) := by
      have := e₂.symm.strictMono hgt0; rwa [he2s_0] at this
    linarith
  { toFun := f
    invFun := g
    left_inv := fun t => Subtype.ext <| by
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · have hft := hf_half t ht
        dsimp only [g]; rw [dif_pos hft]
        have harg : (⟨2 * (f t : ℝ), hsub1 (f t) hft⟩ : unitInterval) =
            e₁ ⟨2 * (t : ℝ), hsub1 t ht⟩ := Subtype.ext <| by
          dsimp only [f]; rw [dif_pos ht]; ring
        rw [harg, e₁.symm_apply_apply]; ring
      · have hft := hf_gt t ht
        dsimp only [g]; rw [dif_neg hft]
        have harg : (⟨2 * (f t : ℝ) - 1, hsub2 (f t) hft⟩ : unitInterval) =
            e₂ ⟨2 * (t : ℝ) - 1, hsub2 t ht⟩ := Subtype.ext <| by
          dsimp only [f]; rw [dif_neg ht]; ring
        rw [harg, e₂.symm_apply_apply]; ring
    right_inv := fun t => Subtype.ext <| by
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · have hgt := hg_half t ht
        dsimp only [f]; rw [dif_pos hgt]
        have harg : (⟨2 * (g t : ℝ), hsub1 (g t) hgt⟩ : unitInterval) =
            e₁.symm ⟨2 * (t : ℝ), hsub1 t ht⟩ := Subtype.ext <| by
          dsimp only [g]; rw [dif_pos ht]; ring
        rw [harg, e₁.apply_symm_apply]; ring
      · have hgt := hg_gt t ht
        dsimp only [f]; rw [dif_neg hgt]
        have harg : (⟨2 * (g t : ℝ) - 1, hsub2 (g t) hgt⟩ : unitInterval) =
            e₂.symm ⟨2 * (t : ℝ) - 1, hsub2 t ht⟩ := Subtype.ext <| by
          dsimp only [g]; rw [dif_neg ht]; ring
        rw [harg, e₂.apply_symm_apply]; ring
    map_rel_iff' := fun {t₁ t₂} => by
      by_cases h1 : (t₁ : ℝ) ≤ 1 / 2 <;> by_cases h2 : (t₂ : ℝ) ≤ 1 / 2
      · show (f t₁ : ℝ) ≤ (f t₂ : ℝ) ↔ (t₁ : ℝ) ≤ (t₂ : ℝ)
        dsimp only [f]; rw [dif_pos h1, dif_pos h2]
        have : ((e₁ ⟨2 * (t₁ : ℝ), hsub1 t₁ h1⟩ : unitInterval) : ℝ) ≤
            (e₁ ⟨2 * (t₂ : ℝ), hsub1 t₂ h2⟩ : unitInterval) ↔
            (2 * (t₁ : ℝ)) ≤ 2 * (t₂ : ℝ) := e₁.map_rel_iff
        exact ⟨fun h => by linarith [this.1 (by linarith)], fun h => by linarith [this.2 (by linarith)]⟩
      · have ht12 : (t₁ : ℝ) ≤ (t₂ : ℝ) := by linarith
        have hf12 : (f t₁ : ℝ) ≤ (f t₂ : ℝ) := by
          have := hf_half t₁ h1; have := hf_gt t₂ h2; linarith
        exact ⟨fun _ => ht12, fun _ => hf12⟩
      · have ht12 : ¬ (t₁ : ℝ) ≤ (t₂ : ℝ) := by linarith
        have hf12 : ¬ (f t₁ : ℝ) ≤ (f t₂ : ℝ) := by
          have := hf_gt t₁ h1; have := hf_half t₂ h2; linarith
        exact ⟨fun h => absurd h hf12, fun h => absurd h ht12⟩
      · show (f t₁ : ℝ) ≤ (f t₂ : ℝ) ↔ (t₁ : ℝ) ≤ (t₂ : ℝ)
        dsimp only [f]; rw [dif_neg h1, dif_neg h2]
        have : ((e₂ ⟨2 * (t₁ : ℝ) - 1, hsub2 t₁ h1⟩ : unitInterval) : ℝ) ≤
            (e₂ ⟨2 * (t₂ : ℝ) - 1, hsub2 t₂ h2⟩ : unitInterval) ↔
            2 * (t₁ : ℝ) - 1 ≤ 2 * (t₂ : ℝ) - 1 := e₂.map_rel_iff
        exact ⟨fun h => by linarith [this.1 (by linarith)], fun h => by linarith [this.2 (by linarith)]⟩ }

theorem join_map_dilation {r : ℝ} (hr : 0 < r) {a b : Curve} (hmatch : a.finish = b.start) :
    (a.join b).map (dilation r) = (a.map (dilation r)).join (b.map (dilation r)) := by
  have hdc := N61_1.continuous_dilation hr.ne'
  have hfin_a : (a.map (dilation r)).finish = dilation r a.finish := by
    rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) hdc.continuousOn, N4_3Rep.finish_ofRaw]
    simp [N17_2Chart.comp, Curve.finish, Curve.run]
  have hst_b : (b.map (dilation r)).start = dilation r b.start := by
    rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) hdc.continuousOn, N4_3Rep.start_ofRaw]
    simp [N17_2Chart.comp, Curve.start, Curve.run]
  have hmatch' : (a.map (dilation r)).finish = (b.map (dilation r)).start := by
    rw [hfin_a, hst_b, hmatch]
  rw [← N1_1J.joinC_eq_join hmatch, ← N1_1J.joinC_eq_join hmatch']
  unfold N1_1J.joinC
  rw [N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hdc.continuousOn]
  apply Quot.sound
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (CurveBorel.matchCost_nonneg _ _)
  have hmc_a : matchCost (N17_2Chart.comp (dilation r) a.rep hdc.continuousOn (fun _ => mem_univ _))
      (a.map (dilation r)).rep = 0 := by
    rw [← CurveBorel.fd_ofRaw, N17_2Chart.ofRaw_rep, ← N17_2Chart.map_eq isCompact_univ (subset_univ _) hdc.continuousOn]
    exact CurveBorel.fd_self _
  have hmc_b : matchCost (N17_2Chart.comp (dilation r) b.rep hdc.continuousOn (fun _ => mem_univ _))
      (b.map (dilation r)).rep = 0 := by
    rw [← CurveBorel.fd_ofRaw, N17_2Chart.ofRaw_rep, ← N17_2Chart.map_eq isCompact_univ (subset_univ _) hdc.continuousOn]
    exact CurveBorel.fd_self _
  obtain ⟨e₁, he₁⟩ := CurveBorel.exists_mc_lt (show matchCost _ _ < ε by rw [hmc_a]; exact hε)
  obtain ⟨e₂, he₂⟩ := CurveBorel.exists_mc_lt (show matchCost _ _ < ε by rw [hmc_b]; exact hε)
  refine (CurveBorel.matchCost_le_mc _ _ (glueOrderIso e₁ e₂)).trans ?_
  refine (CurveBorel.mc_le _ _ _ (r := ε) fun u => ?_).trans (by linarith)
  have hrep_m1 : a.rep 1 = b.rep 0 := by
    simpa [Curve.finish, Curve.start, Curve.run] using hmatch
  have hrep_m2 : (a.map (dilation r)).rep 1 = (b.map (dilation r)).rep 0 := by
    simpa [Curve.finish, Curve.start, Curve.run] using hmatch'
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · have hgu : ((glueOrderIso e₁ e₂ u : unitInterval) : ℝ) ≤ 1 / 2 := by
      unfold glueOrderIso; dsimp only
      rw [dif_pos hu]; linarith [(e₁ ⟨2 * (u : ℝ), ⟨by linarith [u.2.1], by linarith⟩⟩).2.2]
    have hLHS : N17_2Chart.comp (dilation r) (N1_1J.conc (a.rep, b.rep)) hdc.continuousOn (fun _ => mem_univ _) u =
        dilation r (a.rep ⟨2 * (u : ℝ), ⟨by linarith [u.2.1], by linarith⟩⟩) := by
      change dilation r (N1_1J.conc (a.rep, b.rep) u) = _
      simp only [N1_1J.conc, dif_pos hrep_m1, ContinuousMap.coe_mk, N1_1J.concF, if_pos hu]
      congr 2; ext; simp [Set.projIcc_of_mem, u.2.1, hu]
    have hRHS : N1_1J.conc ((a.map (dilation r)).rep, (b.map (dilation r)).rep) (glueOrderIso e₁ e₂ u) =
        (a.map (dilation r)).rep (e₁ ⟨2 * (u : ℝ), ⟨by linarith [u.2.1], by linarith⟩⟩) := by
      simp only [N1_1J.conc, dif_pos hrep_m2, ContinuousMap.coe_mk, N1_1J.concF, if_pos hgu]
      congr 1; ext
      have heq : (2 : ℝ) * ((glueOrderIso e₁ e₂ u : unitInterval) : ℝ) =
          (e₁ ⟨2 * (u : ℝ), ⟨by linarith [u.2.1], by linarith⟩⟩ : ℝ) := by
        unfold glueOrderIso; dsimp only
        rw [dif_pos hu]; ring
      rw [heq, Set.projIcc_of_mem _ ⟨(e₁ _).2.1, (e₁ _).2.2⟩]
    rw [hLHS, hRHS]
    exact (CurveBorel.le_mc _ _ e₁ _).trans he₁.le
  · have he2_0 : e₂ 0 = 0 := le_antisymm (by
      have h := e₂.monotone (e₂.symm 0).2.1
      rwa [e₂.apply_symm_apply] at h) (e₂ 0).2.1
    have hgu : ¬ ((glueOrderIso e₁ e₂ u : unitInterval) : ℝ) ≤ 1 / 2 := by
      show ¬ (if h : (u : ℝ) ≤ 1 / 2 then _ else _) ≤ 1 / 2
      rw [dif_neg hu]
      have hgt0 : (0 : unitInterval) < ⟨2 * (u : ℝ) - 1, ⟨by linarith, by linarith [u.2.2]⟩⟩ := by
        show (0 : ℝ) < 2 * (u : ℝ) - 1; linarith
      have hegt : (0 : ℝ) < (e₂ ⟨2 * (u : ℝ) - 1, ⟨by linarith, by linarith [u.2.2]⟩⟩ : ℝ) := by
        have := e₂.strictMono hgt0; rwa [he2_0] at this
      linarith
    have hLHS : N17_2Chart.comp (dilation r) (N1_1J.conc (a.rep, b.rep)) hdc.continuousOn (fun _ => mem_univ _) u =
        dilation r (b.rep ⟨2 * (u : ℝ) - 1, ⟨by linarith, by linarith [u.2.2]⟩⟩) := by
      change dilation r (N1_1J.conc (a.rep, b.rep) u) = _
      simp only [N1_1J.conc, dif_pos hrep_m1, ContinuousMap.coe_mk, N1_1J.concF, if_neg hu]
      congr 2; ext; simp [Set.projIcc_of_mem, show (0 : ℝ) ≤ 2 * (u : ℝ) - 1 by linarith,
        show 2 * (u : ℝ) - 1 ≤ 1 by linarith [u.2.2]]
    have hRHS : N1_1J.conc ((a.map (dilation r)).rep, (b.map (dilation r)).rep) (glueOrderIso e₁ e₂ u) =
        (b.map (dilation r)).rep (e₂ ⟨2 * (u : ℝ) - 1, ⟨by linarith, by linarith [u.2.2]⟩⟩) := by
      simp only [N1_1J.conc, dif_pos hrep_m2, ContinuousMap.coe_mk, N1_1J.concF, if_neg hgu]
      congr 1; ext
      have heq : (2 : ℝ) * ((glueOrderIso e₁ e₂ u : unitInterval) : ℝ) - 1 =
          (e₂ ⟨2 * (u : ℝ) - 1, ⟨by linarith, by linarith [u.2.2]⟩⟩ : ℝ) := by
        change 2 * ((if h : (u : ℝ) ≤ 1 / 2 then _ else _) : ℝ) - 1 = _
        rw [dif_neg hu]; ring
      rw [heq, Set.projIcc_of_mem _ ⟨(e₂ _).2.1, (e₂ _).2.2⟩]
    rw [hLHS, hRHS]
    exact (CurveBorel.le_mc _ _ e₂ _).trans he₂.le

/-! ### 6. Measurability helpers for `N61_1.wdil a` and `upPass_arc_dil_law` -/

theorem measurable_wdil (a : ℝ) : Measurable (N61_1.wdil a) := by
  have hm_pair : Measurable (fun p : ℝ × ℝ => (a * p.1, p.2)) :=
    (measurable_const.mul measurable_fst).prodMk measurable_snd
  have hm_l : Measurable (fun w : Word => w.left) :=
    measurable_fst.comp (comap_measurable (fun w : Word => (w.left, w.right)))
  have hm_r : Measurable (fun w : Word => w.right) :=
    measurable_snd.comp (comap_measurable (fun w : Word => (w.left, w.right)))
  refine Measurable.of_comap_le ?_
  have hcomp : Measurable (fun w : Word => ((N61_1.wdil a w).left, (N61_1.wdil a w).right)) :=
    ((N42_1ListCode.measurable_map_list hm_pair).comp hm_l).prodMk
      ((N42_1ListCode.measurable_map_list hm_pair).comp hm_r)
  show MeasurableSpace.comap (N61_1.wdil a) (MeasurableSpace.comap (fun w : Word => (w.left, w.right)) Prod.instMeasurableSpace) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact hcomp.comap_le

/-- **Exact dilation law of `upPass`**: scaling the wall by `a > 0` pushes the upward pass arc
forward by `dilation a`! Proved directly from `n7_3` Clauses 1–4 + `N5_3.coupled_dilation`. -/
theorem upPass_arc_dil_law {k a : ℝ} {s : Side} {u : Wall}
    (hk : ordinary k) (hu : u.valid) (ha : 0 < a)
    (hsamp : Sampler sampleStage)
    (hgood : ∀ᵐ h ∂(passWord k s u).field k, (upPass k s u h).good)
    (hfresh : Pass.fresh ((passWord k s u).field k) k (fun _ => ()) (upPass k s u)) :
    ((passWord k s (u.dil a)).field k).map (fun h => (upPass k s (u.dil a) h).arc) =
      ((passWord k s u).field k).map (fun h => ((upPass k s u h).arc).map (dilation a)) := by
  set P := (passWord k s u).field k
  haveI : IsProbabilityMeasure P := N7_1F.isProb_word k (passWord k s u)
  let c : ℝ≥0 := ⟨a⁻¹ ^ 2, sq_nonneg _⟩
  have hc : c ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero]; show a⁻¹ ^ 2 ≠ 0; positivity
  have ha_eq : (√(c : ℝ))⁻¹ = a := by
    show (√(a⁻¹ ^ 2))⁻¹ = a
    rw [Real.sqrt_sq (inv_nonneg.2 ha.le), inv_inv]
  have hfield_dil : P.map (fieldDil a) = (passWord k s (u.dil a)).field k :=
    passWord_field_dil ha hu
  have hfd_eq : fieldDil a = InteractingSLE.Sec7.Lemma725RefFull.dilField ha :=
    funext fun h => (N5_3.dilField_eq_pullAdd ha h).symm
  have hfd_m : Measurable (fieldDil a) :=
    hfd_eq ▸ InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField ha
  have hdil_m : Measurable (fun C : Curve => C.map (dilation a)) :=
    (N17_2Chart.continuous_mapCurve (N61_1.continuous_dilation ha.ne')).measurable
  -- Measurable good-step event `E_step` on `Word × HField` for active steps:
  let s1 : Word × HField → Stage := fun p => sampleStage (k, p.1, p.2)
  let s2 : Word × HField → Stage := fun p => sampleStage (k, N61_1.wdil a p.1, fieldDil a p.2)
  have hs1_m : Measurable s1 := hsamp.1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hs2_m : Measurable s2 :=
    hsamp.1.comp (measurable_const.prodMk ((measurable_wdil a).comp measurable_fst |>.prodMk (hfd_m.comp measurable_snd)))
  have hsdil_m : Measurable (N61_1.sdil c) := N61_1.measurable_sdil hc
  have hm_drive : Measurable fun b : Stage => b.toDrive :=
    measurable_fst.comp N2_6.measurable_stageObs
  have hm_W : Measurable fun b : Stage => b.W :=
    measurable_fst.comp (N2_6.measurable_driveObs.comp hm_drive)
  have hm_V : Measurable fun b : Stage => b.V :=
    measurable_fst.comp (measurable_snd.comp (N2_6.measurable_driveObs.comp hm_drive))
  let f_dc : Stage → Bool := fun b => decide (Continuous b.W ∧ ∀ d i, Continuous (b.V d i))
  have hm_dc : Measurable f_dc :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (N2_6.measurable_driveObs.comp hm_drive)))
  let E_step : Set (Word × HField) :=
    {p | p.1.ready →
      s1 p ∈ N4_6Gen.Gen ∧ N61_1.sdil c (s1 p) ∈ PathMeasurable.good ∧
      Continuous (s1 p).W ∧ (∀ d i, Continuous ((s1 p).V d i)) ∧ Continuous (s1 p).η ∧
      (s1 p).W 0 = 0 ∧ (∀ q : ℚ, 0 ≤ ((s1 p).η (q : ℝ).toNNReal).im) ∧
      Continuous (s2 p).W ∧ (∀ d i, Continuous ((s2 p).V d i)) ∧ Continuous (s2 p).η ∧
      (s2 p).life = (N61_1.sdil c (s1 p)).life ∧
      (∀ q : ℚ, (s2 p).W (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).W (q : ℝ).toNNReal) ∧
      (∀ d i (q : ℚ), (s2 p).V d i (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).V d i (q : ℝ).toNNReal) ∧
      (∀ q : ℚ, (s2 p).η (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).η (q : ℝ).toNNReal)}
  have hE_step_m : MeasurableSet E_step := by
    have h1 : MeasurableSet {p : Word × HField | p.1.ready} :=
      measurable_fst N62_4.measurableSet_ready_word
    have h2 : MeasurableSet {p : Word × HField |
        s1 p ∈ N4_6Gen.Gen ∧ N61_1.sdil c (s1 p) ∈ PathMeasurable.good ∧
        Continuous (s1 p).W ∧ (∀ d i, Continuous ((s1 p).V d i)) ∧ Continuous (s1 p).η ∧
        (s1 p).W 0 = 0 ∧ (∀ q : ℚ, 0 ≤ ((s1 p).η (q : ℝ).toNNReal).im) ∧
        Continuous (s2 p).W ∧ (∀ d i, Continuous ((s2 p).V d i)) ∧ Continuous (s2 p).η ∧
        (s2 p).life = (N61_1.sdil c (s1 p)).life ∧
        (∀ q : ℚ, (s2 p).W (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).W (q : ℝ).toNNReal) ∧
        (∀ d i (q : ℚ), (s2 p).V d i (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).V d i (q : ℝ).toNNReal) ∧
        (∀ q : ℚ, (s2 p).η (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).η (q : ℝ).toNNReal)} := by
      have hdc1 : MeasurableSet {p : Word × HField | Continuous (s1 p).W ∧ ∀ d i, Continuous ((s1 p).V d i)} := by
        have : {p : Word × HField | Continuous (s1 p).W ∧ ∀ d i, Continuous ((s1 p).V d i)} =
            (f_dc ∘ s1) ⁻¹' {true} := by ext p; simp [f_dc]
        rw [this]; exact (hm_dc.comp hs1_m) (MeasurableSet.singleton true)
      have hdc2 : MeasurableSet {p : Word × HField | Continuous (s2 p).W ∧ ∀ d i, Continuous ((s2 p).V d i)} := by
        have : {p : Word × HField | Continuous (s2 p).W ∧ ∀ d i, Continuous ((s2 p).V d i)} =
            (f_dc ∘ s2) ⁻¹' {true} := by ext p; simp [f_dc]
        rw [this]; exact (hm_dc.comp hs2_m) (MeasurableSet.singleton true)
      have hpart1 : MeasurableSet {p : Word × HField | Continuous (s1 p).W ∧ (∀ d i, Continuous ((s1 p).V d i)) ∧
          Continuous (s1 p).η ∧ (s1 p).W 0 = 0 ∧ (∀ q : ℚ, 0 ≤ ((s1 p).η (q : ℝ).toNNReal).im)} := by
        have : {p : Word × HField | Continuous (s1 p).W ∧ (∀ d i, Continuous ((s1 p).V d i)) ∧
            Continuous (s1 p).η ∧ (s1 p).W 0 = 0 ∧ (∀ q : ℚ, 0 ≤ ((s1 p).η (q : ℝ).toNNReal).im)} =
            {p | Continuous (s1 p).W ∧ ∀ d i, Continuous ((s1 p).V d i)} ∩
            (s1 ⁻¹' {b | Continuous b.η} ∩ ({p | (s1 p).W 0 = 0} ∩
              ⋂ q : ℚ, {p | 0 ≤ ((s1 p).η (q : ℝ).toNNReal).im})) := by ext p; simp [and_assoc]
        rw [this]
        exact hdc1.inter ((hs1_m PathMeasurable.measurableSet_cont).inter
          ((measurableSet_eq_fun ((measurable_pi_apply (0 : ℝ≥0)).comp (hm_W.comp hs1_m)) measurable_const).inter
            (MeasurableSet.iInter fun q : ℚ =>
              measurableSet_le measurable_const
                (Complex.continuous_im.measurable.comp ((PathMeasurable.measurable_eta_at (q : ℝ).toNNReal).comp hs1_m)))))
      have hpart2 : MeasurableSet {p : Word × HField | Continuous (s2 p).W ∧ (∀ d i, Continuous ((s2 p).V d i)) ∧
          Continuous (s2 p).η} := by
        have : {p : Word × HField | Continuous (s2 p).W ∧ (∀ d i, Continuous ((s2 p).V d i)) ∧
            Continuous (s2 p).η} =
            {p | Continuous (s2 p).W ∧ ∀ d i, Continuous ((s2 p).V d i)} ∩
            s2 ⁻¹' {b | Continuous b.η} := by ext p; simp [and_assoc]
        rw [this]
        exact hdc2.inter (hs2_m PathMeasurable.measurableSet_cont)
      have hpart3 : MeasurableSet {p : Word × HField |
          (s2 p).life = (N61_1.sdil c (s1 p)).life ∧
          (∀ q : ℚ, (s2 p).W (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).W (q : ℝ).toNNReal) ∧
          (∀ d i (q : ℚ), (s2 p).V d i (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).V d i (q : ℝ).toNNReal) ∧
          (∀ q : ℚ, (s2 p).η (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).η (q : ℝ).toNNReal)} :=
        (measurableSet_eq_fun (PathMeasurable.measurable_life.comp hs2_m)
          (PathMeasurable.measurable_life.comp (hsdil_m.comp hs1_m))).inter
        ((MeasurableSet.iInter fun q : ℚ =>
          measurableSet_eq_fun ((measurable_pi_apply (q : ℝ).toNNReal).comp (hm_W.comp hs2_m))
            ((measurable_pi_apply (q : ℝ).toNNReal).comp (hm_W.comp (hsdil_m.comp hs1_m)))).inter
        (MeasurableSet.iInter fun i : ℕ => MeasurableSet.iInter fun q : ℚ =>
          measurableSet_eq_fun ((measurable_pi_apply (q : ℝ).toNNReal).comp ((measurable_pi_apply i).comp
            ((measurable_pi_apply Side.left).comp (hm_V.comp hs2_m))))
            ((measurable_pi_apply (q : ℝ).toNNReal).comp ((measurable_pi_apply i).comp
              ((measurable_pi_apply Side.left).comp (hm_V.comp (hsdil_m.comp hs1_m)))))).inter
        ((MeasurableSet.iInter fun i : ℕ => MeasurableSet.iInter fun q : ℚ =>
          measurableSet_eq_fun ((measurable_pi_apply (q : ℝ).toNNReal).comp ((measurable_pi_apply i).comp
            ((measurable_pi_apply Side.right).comp (hm_V.comp hs2_m))))
            ((measurable_pi_apply (q : ℝ).toNNReal).comp ((measurable_pi_apply i).comp
              ((measurable_pi_apply Side.right).comp (hm_V.comp (hsdil_m.comp hs1_m)))))).inter
        (MeasurableSet.iInter fun q : ℚ =>
          measurableSet_eq_fun ((PathMeasurable.measurable_eta_at (q : ℝ).toNNReal).comp hs2_m)
            ((PathMeasurable.measurable_eta_at (q : ℝ).toNNReal).comp (hsdil_m.comp hs1_m))))))
      have hrewrite : {p : Word × HField |
          s1 p ∈ N4_6Gen.Gen ∧ N61_1.sdil c (s1 p) ∈ PathMeasurable.good ∧
          Continuous (s1 p).W ∧ (∀ d i, Continuous ((s1 p).V d i)) ∧ Continuous (s1 p).η ∧
          (s1 p).W 0 = 0 ∧ (∀ q : ℚ, 0 ≤ ((s1 p).η (q : ℝ).toNNReal).im) ∧
          Continuous (s2 p).W ∧ (∀ d i, Continuous ((s2 p).V d i)) ∧ Continuous (s2 p).η ∧
          (s2 p).life = (N61_1.sdil c (s1 p)).life ∧
          (∀ q : ℚ, (s2 p).W (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).W (q : ℝ).toNNReal) ∧
          (∀ d i (q : ℚ), (s2 p).V d i (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).V d i (q : ℝ).toNNReal) ∧
          (∀ q : ℚ, (s2 p).η (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).η (q : ℝ).toNNReal)} =
          (s1 ⁻¹' N4_6Gen.Gen ∩ (N61_1.sdil c ∘ s1) ⁻¹' PathMeasurable.good) ∩
          ({p | Continuous (s1 p).W ∧ (∀ d i, Continuous ((s1 p).V d i)) ∧
            Continuous (s1 p).η ∧ (s1 p).W 0 = 0 ∧ (∀ q : ℚ, 0 ≤ ((s1 p).η (q : ℝ).toNNReal).im)} ∩
          ({p | Continuous (s2 p).W ∧ (∀ d i, Continuous ((s2 p).V d i)) ∧ Continuous (s2 p).η} ∩
           {p | (s2 p).life = (N61_1.sdil c (s1 p)).life ∧
            (∀ q : ℚ, (s2 p).W (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).W (q : ℝ).toNNReal) ∧
            (∀ d i (q : ℚ), (s2 p).V d i (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).V d i (q : ℝ).toNNReal) ∧
            (∀ q : ℚ, (s2 p).η (q : ℝ).toNNReal = (N61_1.sdil c (s1 p)).η (q : ℝ).toNNReal)})) := by
        ext p; simp [and_assoc]
      rw [hrewrite]
      exact ((hs1_m N4_6Gen.measurableSet_gen).inter ((hsdil_m.comp hs1_m) PathMeasurable.measurableSet_good)).inter
        (hpart1.inter (hpart2.inter hpart3))
    have : E_step = h1ᶜ ∪ h2 := by
      ext p; simp only [E_step, mem_setOf_eq, mem_union, mem_compl_iff]; tauto
    rw [this]; exact h1.compl.union h2
  -- Verify `∀ w, ∀ᵐ h₀ ∂w.field k, (w, h₀) ∈ E_step`!
  have hE_ae : ∀ w : Word, ∀ᵐ h₀ ∂w.field k, (w, h₀) ∈ E_step := by
    intro w
    by_cases hwr : w.ready
    · have hwo : w.ordered := hwr.1
      have hwr' : (N61_1.wdil a w).ready := (wdil_ready_iff ha w).2 hwr
      have hsnd : (coupled k w).map Prod.snd = w.field k := N4_1.coupled_snd' hk.1 hwo
      have hcdil : (coupled k w).map (fun x => (N61_1.sdil c x.1, fieldDil a x.2)) =
          coupled k (N61_1.wdil a w) := by
        have h := N5_3.coupled_dilation hk.1 hwo hc
        simp only [ha_eq] at h
        convert h using 2
        funext x; exact Prod.ext rfl (N5_3.dilField_eq_pullAdd ha x.2).symm
      have hs1_ae : ∀ᵐ p ∂coupled k w, sampleStage (k, w, p.2) = p.1 := hsamp.2 k hk w hwr
      have hs2_ae : ∀ᵐ p ∂coupled k w, sampleStage (k, N61_1.wdil a w, fieldDil a p.2) = N61_1.sdil c p.1 := by
        have h2 := hsamp.2 k hk (N61_1.wdil a w) hwr'
        rw [← hcdil] at h2
        exact ae_of_ae_map (hsdil_m.prodMap hfd_m).aemeasurable h2
      obtain ⟨e, X, H, ⟨hXm, ⟨F, B, hP, hC, -⟩, hfg⟩, -, hlaw⟩ := N4_1.coupled_spec hk.1 hwo
      have hmeas_c : Measurable (fun ω => (X ω, H ω)) := hXm.prodMk hC.2.1
      have hEw_m : MeasurableSet {h₀ : HField | (w, h₀) ∈ E_step} :=
        (measurable_const.prodMk measurable_id) hE_step_m
      rw [← hsnd, ae_map_iff measurable_snd.aemeasurable hEw_m, ← hlaw]
      have hmeas_snd_pre : MeasurableSet {x : Stage × HField | (w, x.2) ∈ E_step} :=
        measurable_snd hEw_m
      rw [ae_map_iff hmeas_c.aemeasurable hmeas_snd_pre]
      have hs1_e : ∀ᵐ ω ∂e.law, sampleStage (k, w, H ω) = X ω :=
        ae_of_ae_map hmeas_c.aemeasurable (hlaw.symm ▸ hs1_ae)
      have hs2_e : ∀ᵐ ω ∂e.law, sampleStage (k, N61_1.wdil a w, fieldDil a (H ω)) = N61_1.sdil c (X ω) :=
        ae_of_ae_map hmeas_c.aemeasurable (hlaw.symm ▸ hs2_ae)
      have hgen_e : ∀ᵐ ω ∂e.law, X ω ∈ N4_6Gen.Gen :=
        ae_of_ae_map hmeas_c.aemeasurable (hlaw.symm ▸ N4_6Gen.ae_gen_of_coupled (N4_1.coupled_spec hk.1 hwo))
      filter_upwards [hfg, hs1_e, hs2_e, hgen_e] with ω ⟨hfr, hgen⟩ h1e h2e hge _
      have h0e : (X ω).W 0 = 0 := hge.1.2.1
      have hs1v : s1 (w, H ω) = X ω := h1e
      have hs2v : s2 (w, H ω) = N61_1.sdil c (X ω) := h2e
      have hηc : Continuous (X ω).η := N2_5.continuous_eta_of_generated hgen
      have hgen' : (N61_1.sdil c (X ω)).generated := N61_1.generated_sdil hc hgen
      have hηim : ∀ q : ℚ, 0 ≤ ((X ω).η (q : ℝ).toNNReal).im := fun q => by
        by_cases hlt : ((q : ℝ).toNNReal : ℝ≥0∞) < (X ω).life
        · exact hgen.1.2.1 (q : ℝ).toNNReal hlt.le
        · push_neg at hlt
          rw [hgen.2.2.1 (q : ℝ).toNNReal hlt]
          have hlim : Tendsto (fun t : ℝ≥0 => ((X ω).η t).im) (𝓝[<] (X ω).life.toNNReal)
              (𝓝 (((X ω).η (X ω).life.toNNReal).im)) :=
            (Complex.continuous_im.comp hηc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          by_cases hl0 : (X ω).life = 0
          · have : (X ω).life.toNNReal = 0 := by simp [hl0]
            rw [this]; exact hgen.2.1 0 bot_le
          · have hlt_top : (X ω).life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hlt
            have hpos : (0 : ℝ≥0) < (X ω).life.toNNReal :=
              ENNReal.toNNReal_pos hl0 hlt_top
            haveI : NeBot (𝓝[<] (X ω).life.toNNReal) :=
              mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Iio]; exact hpos.le)
            refine ge_of_tendsto hlim ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            have htl : (t : ℝ≥0∞) < (X ω).life := by
              have : (t : ℝ≥0∞) < ((X ω).life.toNNReal : ℝ≥0∞) := ENNReal.coe_lt_coe.2 ht
              rwa [ENNReal.coe_toNNReal hlt_top] at this
            exact hgen.1.2.1 t htl.le
      rw [hs1v, hs2v]
      refine ⟨hge, PathMeasurable.good_of_generated hgen',
        hfr.1, hfr.2.1, hηc, h0e, hηim,
        N61_1.continuous_dil c hfr.1, fun d i => N61_1.continuous_dil c (hfr.2.1 d i),
        N61_1.continuous_cdil c hηc, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
    · exact Filter.Eventually.of_forall fun h₀ hr => absurd hr hwr
  -- Lift `E_step` to every step `n : ℕ` via `Pass.fresh` Clause 1 and `NullMeasurableSet` from `hfresh.2.1`!
  have hstep_ae' : ∀ n : ℕ, ∀ᵐ h ∂P,
      ((upPass k s u h).cursor n).done = false →
        (((upPass k s u h).cursor n).w, ((upPass k s u h).cursor n).h) ∈ E_step := by
    intro n
    have hGn := hfresh.1 n
    have hE_pull : MeasurableSet {q : (Unit × (ℕ → _) × Word) × HField | (q.1.2.2, q.2) ∈ E_step} :=
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd) hE_step_m
    have hae_rest : ∀ᵐ h ∂P.restrict {h | ((upPass k s u h).cursor n).done = false},
        (((upPass k s u h).cursor n).w, ((upPass k s u h).cursor n).h) ∈ E_step :=
      N1_1.ae_of_given hGn hE_pull (Filter.Eventually.of_forall fun z => hE_ae z.2.2)
    have hdone_aem : AEMeasurable (fun h : HField => ((upPass k s u h).cursor n).done) P := by
      have hend : AEMeasurable (fun h : HField => (upPass k s u h).endHistory) P :=
        (measurable_fst.comp measurable_snd).comp_aemeasurable hfresh.2.1
      have hcoord : Measurable (fun hist : ℕ → Curve × Word × Bool × SphereMap => (hist n).2.2.1) :=
        (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply n)
      exact hcoord.comp_aemeasurable hend
    have hS_nm : NullMeasurableSet {h : HField | ((upPass k s u h).cursor n).done = false} P :=
      hdone_aem.nullMeasurable (MeasurableSet.singleton false)
    exact (ae_restrict_iff'₀ hS_nm).1 hae_rest
  -- Pointwise induction on `n : ℕ` for every `h` satisfying `hgood` and `∀ n, hstep_ae' n`!
  have hpt_arc : ∀ᵐ h ∂P,
      (upPass k s (u.dil a) (fieldDil a h)).arc = ((upPass k s u h).arc).map (dilation a) := by
    have hdc := N61_1.continuous_dilation ha.ne'
    have hdci := N61_1.continuous_dilation (inv_ne_zero ha.ne')
    have hmaps_a : MapsTo (dilation a) (closure half) (closure half) := by
      rw [N17_2Chart.dilation_eq]; exact N17_2Chart.mapsTo_aff ha 0
    have hmaps_ai : MapsTo (dilation a⁻¹) (closure half) (closure half) := by
      rw [N17_2Chart.dilation_eq]; exact N17_2Chart.mapsTo_aff (inv_pos.2 ha) 0
    have htr_line : ∀ x : ℝ, (linePiece 0 x).trace ⊆ closure half := fun x => by
      have hc1 : ContinuousOn (fun t : ℝ => realPt (0 + t * (x - 0))) unitInterval :=
        (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
          (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
      rw [show linePiece 0 x = Curve.ofRaw (N1_1.rawOf hc1) from N1_1.ofFun_eq_rawOf hc1,
        N4_1.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      exact N9_8.realPt_mem_closure_half _
    have htr_ray : (alongRay s).trace ⊆ closure half := by
      rw [N14_1.alongRay_eq, N4_1.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      change N14_1.rayFun s u ∈ closure half
      unfold N14_1.rayFun
      split_ifs
      · exact N9_8.realPt_mem_closure_half _
      · exact N17_2Chart.pole_mem
    filter_upwards [hgood, ae_all_iff.2 hstep_ae'] with h hg hall
    set cur : ℕ → Cursor := (upPass k s u h).cursor
    set cur' : ℕ → Cursor := (upPass k s (u.dil a) (fieldDil a h)).cursor
    have hinv : ∀ n : ℕ,
        (cur' n).done = (cur n).done ∧
        (cur' n).w = N61_1.wdil a (cur n).w ∧
        (cur' n).h = fieldDil a (cur n).h ∧
        ContinuousOn (cur n).chart (closure half) ∧
        MapsTo (cur n).chart (closure half) (closure half) ∧
        EqOn ((cur' n).chart ∘ dilation a) (dilation a ∘ (cur n).chart) (closure half) ∧
        (cur' n).past = (cur n).past.map (dilation a) ∧
        ((cur n).done = false → (cur n).past.finish = (cur n).chart (pt 0)) := by
      intro n
      induction n with
      | zero =>
        refine ⟨rfl, passWord_dil_eq_wdil k a ha s u, rfl, continuousOn_id, mapsTo_id _,
          fun _ _ => rfl, ?_, fun _ => ?_⟩
        · have hconst : Curve.const (pt 0) = Curve.ofRaw (N1_1.rawOf (continuousOn_const (c := pt 0))) :=
            N1_1.ofFun_eq_rawOf continuousOn_const
          show Curve.const (pt 0) = (Curve.const (pt 0)).map (dilation a)
          rw [hconst, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hdc.continuousOn]
          congr 1; ext _; change pt 0 = dilation a (pt 0)
          simp [dilation, atInfinity, pt, OnePoint.map]
        · have hconst : Curve.const (pt 0) = Curve.ofRaw (N1_1.rawOf (continuousOn_const (c := pt 0))) :=
            N1_1.ofFun_eq_rawOf continuousOn_const
          show (Curve.const (pt 0)).finish = pt 0
          rw [hconst, N4_3Rep.finish_ofRaw]; rfl
      | succ n ih =>
        obtain ⟨hdone, hw, hh, hch_c, hch_m, hch_eq, hpast, hfin_n⟩ := ih
        have hc_step : cur (n + 1) = (cur n).step k s := Function.iterate_succ_apply' _ n _
        have hc'_step : cur' (n + 1) = (cur' n).step k s := Function.iterate_succ_apply' _ n _
        rw [hc_step, hc'_step]
        unfold Cursor.step
        rw [hdone]
        by_cases hd : (cur n).done = true
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, hw, hh, hch_c, hch_m, hch_eq, hpast, fun hf => absurd hf (by decide)⟩
        · have hdf : (cur n).done = false := Bool.eq_false_iff.2 hd
          simp only [hd, Bool.false_eq_true, ↓reduceIte, hw, wdil_ready_iff ha]
          have hfin_cur := hfin_n hdf
          have hch'_c : ContinuousOn (cur' n).chart (closure half) := by
            have h1 : EqOn (cur' n).chart (dilation a ∘ (cur n).chart ∘ dilation a⁻¹) (closure half) := fun z hz => by
              have hzi := hmaps_ai hz
              have h := hch_eq hzi
              simp only [Function.comp_apply] at h ⊢
              have hda : dilation a (dilation a⁻¹ z) = z := by
                have := congrFun (N61_1.dil_inv_comp (inv_ne_zero ha.ne')) z
                simpa [inv_inv] using this
              rwa [hda] at h
            exact (hdc.continuousOn.comp (hch_c.comp hdci.continuousOn hmaps_ai) (mapsTo_univ _ _)).congr h1
          have hmap_comm : ∀ d : Curve, d.trace ⊆ closure half →
              (d.map (dilation a)).map (cur' n).chart = (d.map (cur n).chart).map (dilation a) := fun d hd_tr => by
            have hK : IsCompact (closure half) := isClosed_closure.isCompact
            rw [N17_2Chart.map_map hK hK hd_tr hdc.continuousOn hmaps_a hch'_c,
              N17_2Chart.map_map hK hK hd_tr hch_c hch_m hdc.continuousOn]
            rw [N17_2Chart.map_eq hK hd_tr (hch'_c.comp hdc.continuousOn hmaps_a),
              N17_2Chart.map_eq hK hd_tr (hdc.continuousOn.comp hch_c hch_m)]
            congr 1; ext u
            exact hch_eq (hd_tr (N17_2Chart.rep_mem_trace d u))
          by_cases hrdy : (cur n).w.ready
          · simp only [hrdy, ↓reduceIte]
            unfold Cursor.activeStep
            rw [hh]
            have hEst := hall n hdf hrdy
            obtain ⟨hge1, hg2, hW1c, hV1c, hη1c, hW10, hη1im, hW2c, hV2c, hη2c,
              hlife_eq, hW_q, hV_q, hη_q⟩ := hEst
            set a1 : Stage := sampleStage (k, (cur n).w, (cur n).h)
            set a2 : Stage := sampleStage (k, N61_1.wdil a (cur n).w, fieldDil a (cur n).h)
            have ha1_gen : a1.generated := N4_6Gen.generated_of_mem hge1
            have hg1 : a1 ∈ PathMeasurable.good := hge1.1.2.2
            have hdense : Dense (Set.range (fun q : ℚ => (q : ℝ).toNNReal)) := by
              rw [Metric.dense_iff]
              intro t r hr
              obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn (show max (0 : ℝ) ((t : ℝ) - r) < (t : ℝ) + r by
                exact max_lt (by linarith [t.2]) (by linarith))
              have hq'0 : (0 : ℝ) ≤ (q' : ℝ) := (le_max_left _ _).trans hq'1.le
              refine ⟨(q' : ℝ).toNNReal, ?_, ⟨q', rfl⟩⟩
              rw [Metric.mem_ball, NNReal.dist_eq]
              have hqt : (((q' : ℝ).toNNReal : ℝ≥0) : ℝ) = (q' : ℝ) := by simp [Real.coe_toNNReal, hq'0]
              rw [hqt, abs_sub_lt_iff]
              exact ⟨by linarith, by linarith [le_max_right (0 : ℝ) ((t : ℝ) - r)]⟩
            -- `a2 = sdil c a1` by continuity and density of `ℚ≥0` in `ℝ≥0`!
            have ha2_eq : a2 = N61_1.sdil c a1 := by
              have hWeq : a2.W = (N61_1.sdil c a1).W :=
                Continuous.ext_on hdense hW2c (N61_1.continuous_dil c hW1c) (by rintro _ ⟨q, rfl⟩; exact hW_q q)
              have hVeq : a2.V = (N61_1.sdil c a1).V := funext fun d => funext fun i =>
                Continuous.ext_on hdense (hV2c d i) (N61_1.continuous_dil c (hV1c d i))
                  (by rintro _ ⟨q, rfl⟩; exact hV_q d i q)
              have hηeq : a2.η = (N61_1.sdil c a1).η :=
                Continuous.ext_on hdense hη2c (N61_1.continuous_cdil c hη1c) (by rintro _ ⟨q, rfl⟩; exact hη_q q)
              cases a2 with | mk d2 η2 =>
              cases d2 with | mk W2 V2 l2 =>
              simp only [N61_1.sdil] at hWeq hVeq hlife_eq hηeq ⊢
              exact congrArg₂ Stage.mk (by congr 1) hηeq
            have ha1_tr : a1.path.trace ⊆ closure half := by
              rw [PathMeasurable.path_eq_raw hg1, N4_1.trace_ofRaw]
              rintro _ ⟨u, rfl⟩
              rw [PathMeasurable.raw_apply, if_pos hg1]
              have hη_ge : ∀ t : ℝ≥0, 0 ≤ (a1.η t).im := fun t => by
                have hcl : IsClosed {t : ℝ≥0 | 0 ≤ (a1.η t).im} :=
                  isClosed_le continuous_const (Complex.continuous_im.comp hη1c)
                have hsub : Set.range (fun q : ℚ => (q : ℝ).toNNReal) ⊆ {t : ℝ≥0 | 0 ≤ (a1.η t).im} := by
                  rintro _ ⟨q, rfl⟩; exact hη1im q
                have hclsub := hcl.closure_subset_iff.2 hsub
                rw [hdense.closure_eq] at hclsub
                exact hclsub (mem_univ t)
              unfold Stage.fromTime
              split_ifs with hu1
              · exact N1_1.pt_mem_cl (hη_ge _)
              · unfold Stage.endPoint
                split_ifs
                · exact N17_2Chart.pole_mem
                · exact N1_1.pt_mem_cl (hη_ge _)
            have ha1_gen : a1.generated := N4_6Gen.generated_of_mem hge1
            have ha1_start : (a1.path.map (cur n).chart).start = (cur n).chart (pt 0) := by
              have hK : IsCompact (closure half) := isClosed_closure.isCompact
              rw [N17_2Chart.map_eq hK ha1_tr hch_c, N4_3Rep.start_ofRaw]
              change (cur n).chart (a1.path.rep 0) = _
              have ha0 : a1.path.start = pt 0 := by
                rw [PathMeasurable.path_eq_raw hg1, N4_3Rep.start_ofRaw, PathMeasurable.raw_apply, if_pos hg1]
                simp [Stage.fromTime, ha1_gen.2.1]
              have hrep0 : a1.path.rep 0 = a1.path.start := by simp [Curve.start, Curve.run]
              rw [hrep0, ha0]
            have hmatch_act : (cur n).past.finish = (a1.path.map (cur n).chart).start :=
              hfin_cur.trans ha1_start.symm
            have ha2_path : a2.path = a1.path.map (dilation a) := by
              rw [ha2_eq, ← ha_eq]
              have hraw : ∀ b : Stage, b ∈ PathMeasurable.good → ∀ u, PathMeasurable.raw b u = b.fromTime u :=
                fun b hb u => by rw [PathMeasurable.raw_apply, if_pos hb]
              have h1 : matchCost (PathMeasurable.raw (N61_1.sdil c a1))
                  ((ContinuousMap.mk (dilation (√(c : ℝ))⁻¹) (N61_1.continuous_dilation (by rw [ha_eq]; exact ha.ne'))).comp
                    (PathMeasurable.raw a1)) = 0 :=
                N1_2.matchCost_eq_zero_of (N1_2.sigE (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))) fun u => by
                  rw [hraw _ hg2, ContinuousMap.comp_apply, hraw _ hg1]
                  exact N61_1.fromTime_sdil hc a1 u
              rw [PathMeasurable.path_eq_raw hg2, PathMeasurable.path_eq_raw hg1,
                N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _)
                  (N61_1.continuous_dilation (by rw [ha_eq]; exact ha.ne')).continuousOn]
              exact Quot.sound h1
            have hlife_top : a2.life = ⊤ ↔ a1.life = ⊤ := by
              rw [ha2_eq]; show a1.life / c = ⊤ ↔ a1.life = ⊤
              constructor
              · intro htop; by_contra hne
                exact ENNReal.div_ne_top hne (ENNReal.coe_ne_zero.2 hc) htop
              · intro htop; rw [htop]; exact ENNReal.top_div_of_ne_top ENNReal.coe_ne_top
            by_cases hl : a1.life = ⊤
            · have hl2 : a2.life = ⊤ := hlife_top.2 hl
              simp only [hl, hl2, ↓reduceIte, Cursor.complete]
              refine ⟨rfl, hw, hh, hch_c, hch_m, hch_eq, ?_, fun hf => absurd hf (by decide)⟩
              rw [hpast, ha2_path, hmap_comm a1.path ha1_tr, join_map_dilation ha hmatch_act]
            · have hl2 : a2.life ≠ ⊤ := fun h => hl (hlife_top.1 h)
              simp only [hl, hl2, ↓reduceIte]
              have ht2 : a2.life.toNNReal = a1.life.toNNReal / c := by
                rw [ha2_eq]; show (a1.life / c).toNNReal = a1.life.toNNReal / c
                rw [ENNReal.toNNReal_div, ENNReal.toNNReal_coe]
              have htl : (a1.life.toNNReal : ℝ≥0∞) ≤ a1.life := le_of_eq (ENNReal.coe_toNNReal hl)
              have hzc_cm : ContinuousOn (a1.zipChart a1.life.toNNReal) (closure half) ∧
                  MapsTo (a1.zipChart a1.life.toNNReal) (closure half) (closure half) ∧
                  a1.zipChart a1.life.toNNReal (pt 0) = pt (a1.η a1.life.toNNReal) := by
                by_cases ht0 : a1.life.toNNReal = 0
                · rw [ht0]
                  have h0 := N42_1Origin.zipChart_zero hW1c hW10
                  exact ⟨continuousOn_id.congr h0, fun z hz => by rw [h0 hz]; exact hz,
                    by rw [h0 N6_6.pt_zero_mem_closure_half]; simp [ha1_gen.2.1]⟩
                · have h := N42_1ClosedChart.zipChart_closed ha1_gen hW1c hW10 (pos_iff_ne_zero.2 ht0) htl
                  exact ⟨h.1, h.2.1, h.2.2.2.1⟩
              have hfin_next : ((cur n).past.join (a1.path.map (cur n).chart)).finish =
                  ((cur n).chart ∘ a1.zipChart a1.life.toNNReal) (pt 0) := by
                rw [← N1_1J.joinC_eq_join hmatch_act]
                have ha_fin : (a1.path.map (cur n).chart).finish = (cur n).chart (pt (a1.η a1.life.toNNReal)) := by
                  have hK : IsCompact (closure half) := isClosed_closure.isCompact
                  rw [N17_2Chart.map_eq hK ha1_tr hch_c, N4_3Rep.finish_ofRaw]
                  change (cur n).chart (a1.path.rep 1) = _
                  have ha1_f : a1.path.finish = pt (a1.η a1.life.toNNReal) := by
                    rw [PathMeasurable.path_eq_raw hg1, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hg1]
                    simp [Stage.fromTime, Stage.endPoint, hl]
                  have hrep1 : a1.path.rep 1 = a1.path.finish := by simp [Curve.finish, Curve.run]
                  rw [hrep1, ha1_f]
                have hconc_fin : (N1_1J.joinC ((cur n).past, a1.path.map (cur n).chart)).finish =
                    (a1.path.map (cur n).chart).finish := by
                  unfold N1_1J.joinC; rw [N4_3Rep.finish_ofRaw]
                  have hrep_m : (cur n).past.rep 1 = (a1.path.map (cur n).chart).rep 0 := by
                    simpa [Curve.finish, Curve.start, Curve.run] using hmatch_act
                  simp only [N1_1J.conc, dif_pos hrep_m, ContinuousMap.coe_mk, N1_1J.concF]
                  rw [if_neg (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]
                  simp [N1_1J.proj_one, Curve.finish, Curve.run]
                rw [hconc_fin, ha_fin, Function.comp_apply, hzc_cm.2.2]
              refine ⟨rfl, ?_, ?_, hch_c.comp hzc_cm.1 hzc_cm.2.1, hch_m.comp hzc_cm.2.1, ?_, ?_, fun _ => hfin_next⟩
              · rw [ht2, ha2_eq, ← ha_eq]; exact sdil_reword_eq hc a1 (cur n).w a1.life.toNNReal
              · rw [ht2, ha2_eq, ← ha_eq]; exact sdil_active_eq hc hW1c hW10 k (cur n).h a1.life.toNNReal
              · intro z hz
                rw [ht2, ha2_eq]
                change (cur' n).chart (((N61_1.sdil c a1).zipChart (a1.life.toNNReal / c) ∘ dilation a) z) =
                  dilation a ((cur n).chart (a1.zipChart a1.life.toNNReal z))
                have hzc := sdil_zipChart_comm hc ha1_gen hW1c hW10 htl hz
                rw [ha_eq] at hzc
                rw [hzc]
                exact hch_eq (hzc_cm.2.1 hz)
              · rw [hpast, ha2_path, hmap_comm a1.path ha1_tr, join_map_dilation ha hmatch_act]
          · -- `connect` branch!
            simp only [hrdy, ↓reduceIte]
            unfold Cursor.connect
            have hE_eq : (N61_1.wdil a (cur n).w).sites s ∩ s.ray =
                (fun x => a * x) '' ((cur n).w.sites s ∩ s.ray) :=
              sites_wdil_inter_ray ha (cur n).w s
            have hemp_iff : (N61_1.wdil a (cur n).w).sites s ∩ s.ray = ∅ ↔
                (cur n).w.sites s ∩ s.ray = ∅ := by
              rw [hE_eq, Set.image_eq_empty]
            by_cases hemp : (cur n).w.sites s ∩ s.ray = ∅
            · have hemp' : (N61_1.wdil a (cur n).w).sites s ∩ s.ray = ∅ := hemp_iff.2 hemp
              simp only [hemp, hemp', ↓reduceIte, Cursor.complete]
              have hr_st : ((alongRay s).map (cur n).chart).start = (cur n).chart (pt 0) := by
                have hK : IsCompact (closure half) := isClosed_closure.isCompact
                rw [N17_2Chart.map_eq hK htr_ray hch_c, N4_3Rep.start_ofRaw]
                have hrep0 : (alongRay s).rep 0 = (alongRay s).start := by simp [Curve.start, Curve.run]
                change (cur n).chart ((alongRay s).rep 0) = _
                rw [hrep0, alongRay_start s]
              have hmatch_r : (cur n).past.finish = ((alongRay s).map (cur n).chart).start :=
                hfin_cur.trans hr_st.symm
              refine ⟨rfl, hw, hh, hch_c, hch_m, hch_eq, ?_, fun hf => absurd hf (by decide)⟩
              rw [hpast, ← alongRay_map_dilation ha s, hmap_comm (alongRay s) htr_ray,
                join_map_dilation ha hmatch_r]
            · have hemp' : (N61_1.wdil a (cur n).w).sites s ∩ s.ray ≠ ∅ := fun h => hemp (hemp_iff.1 h)
              simp only [hemp, hemp', ↓reduceIte]
              set x : ℝ := s.sign * sInf (abs '' ((cur n).w.sites s ∩ s.ray))
              have hx' : s.sign * sInf (abs '' ((N61_1.wdil a (cur n).w).sites s ∩ s.ray)) = a * x := by
                rw [connect_inf_wdil ha (cur n).w s]; dsimp only [x]; ring
              rw [hx']
              have htr_aff : translate x = N17_2Chart.aff 1 x := by
                funext p; induction p using OnePoint.rec with
                | infty => rfl
                | coe z => simp [translate, N17_2Chart.aff, atInfinity, OnePoint.map]
              have htr_c : ContinuousOn (translate x) (closure half) := by
                rw [htr_aff]; exact (N17_2Chart.continuous_aff one_pos x).continuousOn
              have htr_m : MapsTo (translate x) (closure half) (closure half) := by
                rw [htr_aff]; exact N17_2Chart.mapsTo_aff one_pos x
              have hl_st : ((linePiece 0 x).map (cur n).chart).start = (cur n).chart (pt 0) := by
                have hK : IsCompact (closure half) := isClosed_closure.isCompact
                rw [N17_2Chart.map_eq hK (htr_line x) hch_c, N4_3Rep.start_ofRaw]
                have hrep0 : (linePiece 0 x).rep 0 = (linePiece 0 x).start := by simp [Curve.start, Curve.run]
                have hc1 : ContinuousOn (fun t : ℝ => realPt (0 + t * (x - 0))) unitInterval :=
                  (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
                    (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
                have hst0 : (linePiece 0 x).start = pt 0 := by
                  rw [show linePiece 0 x = Curve.ofRaw (N1_1.rawOf hc1) from N1_1.ofFun_eq_rawOf hc1,
                    N4_3Rep.start_ofRaw]; simp [realPt]
                change (cur n).chart ((linePiece 0 x).rep 0) = _
                rw [hrep0, hst0]
              have hmatch_l : (cur n).past.finish = ((linePiece 0 x).map (cur n).chart).start :=
                hfin_cur.trans hl_st.symm
              have hfin_next : ((cur n).past.join ((linePiece 0 x).map (cur n).chart)).finish =
                  ((cur n).chart ∘ translate x) (pt 0) := by
                rw [← N1_1J.joinC_eq_join hmatch_l]
                have hl_fin : ((linePiece 0 x).map (cur n).chart).finish = (cur n).chart (realPt x) := by
                  have hK : IsCompact (closure half) := isClosed_closure.isCompact
                  rw [N17_2Chart.map_eq hK (htr_line x) hch_c, N4_3Rep.finish_ofRaw]
                  have hrep1 : (linePiece 0 x).rep 1 = (linePiece 0 x).finish := by simp [Curve.finish, Curve.run]
                  have hc1 : ContinuousOn (fun t : ℝ => realPt (0 + t * (x - 0))) unitInterval :=
                    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
                      (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
                  have hfn1 : (linePiece 0 x).finish = realPt x := by
                    rw [show linePiece 0 x = Curve.ofRaw (N1_1.rawOf hc1) from N1_1.ofFun_eq_rawOf hc1,
                      N4_3Rep.finish_ofRaw]; simp
                  change (cur n).chart ((linePiece 0 x).rep 1) = _
                  rw [hrep1, hfn1]
                have hconc_fin : (N1_1J.joinC ((cur n).past, (linePiece 0 x).map (cur n).chart)).finish =
                    ((linePiece 0 x).map (cur n).chart).finish := by
                  unfold N1_1J.joinC; rw [N4_3Rep.finish_ofRaw]
                  have hrep_m : (cur n).past.rep 1 = ((linePiece 0 x).map (cur n).chart).rep 0 := by
                    simpa [Curve.finish, Curve.start, Curve.run] using hmatch_l
                  simp only [N1_1J.conc, dif_pos hrep_m, ContinuousMap.coe_mk, N1_1J.concF]
                  rw [if_neg (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]
                  simp [N1_1J.proj_one, Curve.finish, Curve.run]
                rw [hconc_fin, hl_fin]
                change (cur n).chart (realPt x) = (cur n).chart (translate x (pt 0))
                congr 1; simp [translate, atInfinity, realPt, pt, OnePoint.map]
              refine ⟨rfl, wdil_atNewRoot ha k x (cur n).w, ?_,
                hch_c.comp htr_c htr_m, hch_m.comp htr_m, ?_, ?_, fun _ => hfin_next⟩
              · rw [hh]; exact fieldDil_translate_comm ha x (cur n).h
              · intro z hz
                change (cur' n).chart ((translate (a * x) ∘ dilation a) z) = dilation a ((cur n).chart (translate x z))
                rw [translate_dilation_comm a x]
                exact hch_eq (htr_m hz)
              · rw [hpast, ← linePiece_map_dilation ha x, hmap_comm (linePiece 0 x) (htr_line x),
                  join_map_dilation ha hmatch_l]
    have hlen : (upPass k s (u.dil a) (fieldDil a h)).length = (upPass k s u h).length := by
      unfold Pass.length
      congr 1; ext n; simp only [mem_setOf_eq, (hinv n).1]
    unfold Pass.arc
    rw [hlen]
    exact (hinv (upPass k s u h).length).2.2.2.2.2.2.1
  -- Conclude by pushing `P` forward through `fieldDil a`!
  have h1 : AEMeasurable (fun h => (upPass k s u h).arc) P := by
    have hend : AEMeasurable (fun h => (upPass k s u h).endHistory) P :=
      (measurable_fst.comp measurable_snd).comp_aemeasurable hfresh.2.1
    have harc_m : Measurable (fun hist : ℕ → Curve × Word × Bool × SphereMap =>
        (hist (sInf {n : ℕ | (hist n).2.2.1 = true})).1) := by
      -- Countable piecewise over `n : ℕ` (`sInf = n` iff `done n = true ∧ ∀ j < n, done j = false`, or `∀ j, done j = false` for `n = 0`)!
      let D : ℕ → Set (ℕ → Curve × Word × Bool × SphereMap) := fun n =>
        {hist | sInf {m : ℕ | (hist m).2.2.1 = true} = n}
      have hDm : ∀ n : ℕ, MeasurableSet (D n) := fun n => by
        have hdone_m : ∀ m : ℕ, MeasurableSet {hist : ℕ → Curve × Word × Bool × SphereMap | (hist m).2.2.1 = true} := fun m =>
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply m))
            (MeasurableSet.singleton true)
        by_cases hn0 : n = 0
        · subst hn0
          have heq : D 0 = {hist | (hist 0).2.2.1 = true} ∪ ⋂ m : ℕ, {hist | (hist m).2.2.1 = true}ᶜ := by
            ext hist; simp only [D, mem_setOf_eq, mem_union, mem_iInter, mem_compl_iff]
            by_cases hne : {m : ℕ | (hist m).2.2.1 = true}.Nonempty
            · constructor
              · intro hs0; left
                have hmem := Nat.sInf_mem hne
                rwa [hs0] at hmem
              · rintro (h0 | hall)
                · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
                · obtain ⟨m, hm⟩ := hne; exact absurd hm (hall m)
            · have hemp : {m : ℕ | (hist m).2.2.1 = true} = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
              rw [hemp, Nat.sInf_empty]
              exact ⟨fun _ => Or.inr fun m hm => by
                have : m ∈ (∅ : Set ℕ) := hemp ▸ hm
                exact this, fun _ => rfl⟩
          rw [heq]; exact (hdone_m 0).union (MeasurableSet.iInter fun m => (hdone_m m).compl)
        · have heq : D n = {hist | (hist n).2.2.1 = true} ∩ ⋂ m ∈ Finset.range n, {hist | (hist m).2.2.1 = true}ᶜ := by
            ext hist; simp only [D, mem_setOf_eq, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
            constructor
            · intro hsn
              have hne : {m : ℕ | (hist m).2.2.1 = true}.Nonempty := by
                by_contra h
                rw [Set.not_nonempty_iff_eq_empty.1 h, Nat.sInf_empty] at hsn
                exact hn0 hsn.symm
              refine ⟨hsn ▸ Nat.sInf_mem hne, fun m hm hmt => ?_⟩
              have := Nat.sInf_le (s := {m : ℕ | (hist m).2.2.1 = true}) hmt
              omega
            · rintro ⟨hnt, hprev⟩
              refine le_antisymm (Nat.sInf_le hnt) (le_csInf ⟨n, hnt⟩ fun m hm => ?_)
              by_contra hlt; push_neg at hlt
              exact hprev m hlt hm
          rw [heq]
          exact (hdone_m n).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun m _ => (hdone_m m).compl)
      refine measurable_of_measurable_union_cover D hDm
        (Set.iUnion_eq_univ_iff.2 fun (hist : ℕ → Curve × Word × Bool × SphereMap) =>
          ⟨sInf {m : ℕ | (hist m).2.2.1 = true}, rfl⟩) fun n => ?_
      have heq_on : (D n).restrict (fun hist : ℕ → Curve × Word × Bool × SphereMap =>
          (hist (sInf {m : ℕ | (hist m).2.2.1 = true})).1) =
          (D n).restrict (fun hist => (hist n).1) := by
        funext ⟨hist, hD⟩; simp only [restrict_apply, D, mem_setOf_eq] at hD ⊢; rw [hD]
      rw [heq_on]
      exact (measurable_fst.comp (measurable_pi_apply n)).restrict
    exact harc_m.comp_aemeasurable hend
  have h2 : AEMeasurable (fun h => (upPass k s (u.dil a) h).arc) ((passWord k s (u.dil a)).field k) := by
    rw [← hfield_dil]
    have hcomp : AEMeasurable (fun h => (upPass k s (u.dil a) (fieldDil a h)).arc) P :=
      (hdil_m.comp_aemeasurable h1).congr (hpt_arc.mono fun _ h => h.symm)
    -- Push `AEMeasurable` across `fieldDil a` using its measurable inverse `fieldDil a⁻¹`!
    have hfd_inv : ∀ h : HField, fieldDil a (fieldDil a⁻¹ h) = h := fun h => by
      have hd1 : DifferentiableOn ℂ (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) :=
        (differentiable_id.const_mul _).differentiableOn
      have hi1 : InjOn (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) := fun z _ w _ he =>
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_ne_zero ha.ne')) he
      have hm1 : MapsTo (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) (points hWin) := fun z hz => by
        change 0 < (((a⁻¹ : ℝ) : ℂ) * z).im; simpa [Complex.mul_im] using mul_pos (inv_pos.2 ha) hz
      have hd2 : DifferentiableOn ℂ (fun z : ℂ => (((a⁻¹)⁻¹ : ℝ) : ℂ) * z) (points hWin) :=
        (differentiable_id.const_mul _).differentiableOn
      have hi2 : InjOn (fun z : ℂ => (((a⁻¹)⁻¹ : ℝ) : ℂ) * z) (points hWin) := fun z _ w _ he =>
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by simpa using ha.ne')) he
      have hm2 : MapsTo (fun z : ℂ => (((a⁻¹)⁻¹ : ℝ) : ℂ) * z) (points hWin) (points hWin) := fun z hz => by
        change 0 < ((((a⁻¹)⁻¹ : ℝ) : ℂ) * z).im; simpa [Complex.mul_im] using mul_pos ha hz
      unfold fieldDil
      rw [N4_6FieldCompose.pullAdd_comp hd2 hi2 hm2 continuousOn_const hd1 hi1 hm1 continuousOn_const h]
      have hcomp_id : ((fun z : ℂ => (((a⁻¹)⁻¹ : ℝ) : ℂ) * z) ∘ fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) = id :=
        funext fun z => by
          simp only [Function.comp_apply, inv_inv, id_eq, ← mul_assoc, ← Complex.ofReal_mul,
            mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
      rw [hcomp_id]
      obtain ⟨P_id, hPs, hPe, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
        (b := fun _ => (0 : ℝ)) differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const
      refine ContinuousLinearMap.ext fun φ => ?_
      have h0 : (fun z : ℂ => (0 : ℝ) + 0) = fun _ => (0 : ℝ) := by funext; simp
      rw [h0, hPe h φ, show (∫ z, (0 : ℝ) * φ z) = 0 by simp, add_zero]
      congr 1; ext z
      by_cases hz : z ∈ points hWin
      · simpa [deriv_id''] using hPj φ z hz
      · rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hPs φ hm)),
          image_eq_zero_of_notMem_tsupport (fun hm => hz (φ.tsupport_subset hm))]
    have hfdi_m : Measurable (fieldDil a⁻¹) := by
      have heq : fieldDil a⁻¹ = InteractingSLE.Sec7.Lemma725RefFull.dilField (inv_pos.2 ha) :=
        funext fun h => (N5_3.dilField_eq_pullAdd (inv_pos.2 ha) h).symm
      rw [heq]
      exact InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField (inv_pos.2 ha)
    obtain ⟨g, hgm, hgae⟩ := hcomp
    refine ⟨g ∘ fieldDil a⁻¹, hgm.comp hfdi_m, ?_⟩
    have hmap_ae : ∀ᵐ h' ∂P.map (fieldDil a), (upPass k s (u.dil a) h').arc = g (fieldDil a⁻¹ h') := by
      have h3 : ∀ᵐ h ∂P, (upPass k s (u.dil a) (fieldDil a h)).arc = g (fieldDil a⁻¹ (fieldDil a h)) := by
        have hinv2 : ∀ h : HField, fieldDil a⁻¹ (fieldDil a h) = h := fun h => by
          have := hfd_inv (fieldDil a h)
          -- Symmetrically `fieldDil a⁻¹ (fieldDil a h) = h` by replacing `a` with `a⁻¹`:
          have hdi : ∀ {b : ℝ} (hb : 0 < b) (g₀ : HField), fieldDil b (fieldDil b⁻¹ g₀) = g₀ := by
            intro b hb g₀
            have h1 := N5_3.dilField_eq_pullAdd hb (fieldDil b⁻¹ g₀)
            have h2 := N5_3.dilField_eq_pullAdd (inv_pos.2 hb) g₀
            have hd1 : DifferentiableOn ℂ (fun z : ℂ => ((b⁻¹ : ℝ) : ℂ) * z) (points hWin) :=
              (differentiable_id.const_mul _).differentiableOn
            have hi1 : InjOn (fun z : ℂ => ((b⁻¹ : ℝ) : ℂ) * z) (points hWin) := fun z _ w _ he =>
              mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_ne_zero hb.ne')) he
            have hm1 : MapsTo (fun z : ℂ => ((b⁻¹ : ℝ) : ℂ) * z) (points hWin) (points hWin) := fun z hz => by
              change 0 < (((b⁻¹ : ℝ) : ℂ) * z).im; simpa [Complex.mul_im] using mul_pos (inv_pos.2 hb) hz
            have hd2 : DifferentiableOn ℂ (fun z : ℂ => (((b⁻¹)⁻¹ : ℝ) : ℂ) * z) (points hWin) :=
              (differentiable_id.const_mul _).differentiableOn
            have hi2 : InjOn (fun z : ℂ => (((b⁻¹)⁻¹ : ℝ) : ℂ) * z) (points hWin) := fun z _ w _ he =>
              mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by simpa using hb.ne')) he
            have hm2 : MapsTo (fun z : ℂ => (((b⁻¹)⁻¹ : ℝ) : ℂ) * z) (points hWin) (points hWin) := fun z hz => by
              change 0 < ((((b⁻¹)⁻¹ : ℝ) : ℂ) * z).im; simpa [Complex.mul_im] using mul_pos hb hz
            unfold fieldDil
            rw [N4_6FieldCompose.pullAdd_comp hd2 hi2 hm2 continuousOn_const hd1 hi1 hm1 continuousOn_const g₀]
            have hcomp_id : ((fun z : ℂ => (((b⁻¹)⁻¹ : ℝ) : ℂ) * z) ∘ fun z : ℂ => ((b⁻¹ : ℝ) : ℂ) * z) = id :=
              funext fun z => by
                simp only [Function.comp_apply, inv_inv, id_eq, ← mul_assoc, ← Complex.ofReal_mul,
                  mul_inv_cancel₀ hb.ne', Complex.ofReal_one, one_mul]
            rw [hcomp_id]
            obtain ⟨P_id, hPs, hPe, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
              (b := fun _ => (0 : ℝ)) differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const
            refine ContinuousLinearMap.ext fun φ => ?_
            have h0 : (fun z : ℂ => (0 : ℝ) + 0) = fun _ => (0 : ℝ) := by funext; simp
            rw [h0, hPe g₀ φ, show (∫ z, (0 : ℝ) * φ z) = 0 by simp, add_zero]
            congr 1; ext z
            by_cases hz : z ∈ points hWin
            · simpa [deriv_id''] using hPj φ z hz
            · rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hPs φ hm)),
                image_eq_zero_of_notMem_tsupport (fun hm => hz (φ.tsupport_subset hm))]
          simpa [inv_inv] using hdi (inv_pos.2 ha) h
        filter_upwards [hgae] with h hh
        rw [hinv2 h]; exact hh
      rw [ae_iff] at h3 ⊢
      have hpre : fieldDil a ⁻¹' {h' | ¬ (upPass k s (u.dil a) h').arc = g (fieldDil a⁻¹ h')} =
          {h | ¬ (upPass k s (u.dil a) (fieldDil a h)).arc = g (fieldDil a⁻¹ (fieldDil a h))} := rfl
      -- Use `Measure.map_apply` on a measurable superset from `h3`!
      obtain ⟨B, hBsub, hBm, hB0⟩ := exists_measurable_superset_of_null h3
      refine measure_mono_null (t := fieldDil a⁻¹ ⁻¹' B) (fun h' hh' => ?_) ?_
      · apply hBsub
        change ¬ (upPass k s (u.dil a) (fieldDil a (fieldDil a⁻¹ h'))).arc =
            g (fieldDil a⁻¹ (fieldDil a (fieldDil a⁻¹ h')))
        rw [hfd_inv h']; exact hh'
      · rw [Measure.map_apply hfd_m (hfdi_m hBm)]
        have hpre2 : fieldDil a ⁻¹' (fieldDil a⁻¹ ⁻¹' B) = B := by
          ext h; simp only [mem_preimage]
          have hdi : fieldDil a⁻¹ (fieldDil a h) = h := by
            -- Reuse `fieldDil_inv_cancel`!
            have hd1 : DifferentiableOn ℂ (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) :=
              (differentiable_id.const_mul _).differentiableOn
            have hi1 : InjOn (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) := fun z _ w _ he =>
              mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_ne_zero ha.ne')) he
            have hm1 : MapsTo (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) (points hWin) (points hWin) := fun z hz => by
              change 0 < (((a⁻¹ : ℝ) : ℂ) * z).im; simpa [Complex.mul_im] using mul_pos (inv_pos.2 ha) hz
            have hd2 : DifferentiableOn ℂ (fun z : ℂ => (((a⁻¹)⁻¹ : ℝ) : ℂ) * z) (points hWin) :=
              (differentiable_id.const_mul _).differentiableOn
            have hi2 : InjOn (fun z : ℂ => (((a⁻¹)⁻¹ : ℝ) : ℂ) * z) (points hWin) := fun z _ w _ he =>
              mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by simpa using ha.ne')) he
            have hm2 : MapsTo (fun z : ℂ => (((a⁻¹)⁻¹ : ℝ) : ℂ) * z) (points hWin) (points hWin) := fun z hz => by
              change 0 < ((((a⁻¹)⁻¹ : ℝ) : ℂ) * z).im; simpa [Complex.mul_im] using mul_pos ha hz
            unfold fieldDil
            rw [N4_6FieldCompose.pullAdd_comp hd1 hi1 hm1 continuousOn_const hd2 hi2 hm2 continuousOn_const h]
            have hcomp_id : ((fun z : ℂ => ((a⁻¹ : ℝ) : ℂ) * z) ∘ fun z : ℂ => (((a⁻¹)⁻¹ : ℝ) : ℂ) * z) = id :=
              funext fun z => by
                simp only [Function.comp_apply, inv_inv, id_eq, ← mul_assoc, ← Complex.ofReal_mul,
                  inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
            rw [hcomp_id]
            obtain ⟨P_id, hPs, hPe, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
              (b := fun _ => (0 : ℝ)) differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const
            refine ContinuousLinearMap.ext fun φ => ?_
            have h0 : (fun z : ℂ => (0 : ℝ) + 0) = fun _ => (0 : ℝ) := by funext; simp
            rw [h0, hPe h φ, show (∫ z, (0 : ℝ) * φ z) = 0 by simp, add_zero]
            congr 1; ext z
            by_cases hz : z ∈ points hWin
            · simpa [deriv_id''] using hPj φ z hz
            · rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hPs φ hm)),
                image_eq_zero_of_notMem_tsupport (fun hm => hz (φ.tsupport_subset hm))]
          rw [hdi]
        rw [hpre2]; exact hB0
    exact hmap_ae
  rw [← hfield_dil, AEMeasurable.map_map_of_aemeasurable (hfield_dil.symm ▸ h2) hfd_m.aemeasurable]
  exact Measure.map_congr hpt_arc

end IGBlueprint.Lib.N7_4