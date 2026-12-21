import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N4_1Mk

/-!
# Node 7.4, Module 28 (board draft): Wall Composition Identities & Two-Side Upward Exchange

Proves strictly from exact `N7_2At k`, `N7_3At k`, and `UpExchangeAt k` (Field 2 of
`UpPassExchange k physRemaining`), standard axioms only, zero `sorry`:
1. **`UpExchangeAt k`**: exact proposition of `UpPassExchange.up_exchange` for `remWall := physRemaining`.
2. **`wall_inSide_comp_dil`**: exact list-level identity `(u.inSide q₁).inSide qM₁ = (u.inSide qM).dil a⁻¹`
   when `q₁.chart ∘ qM₁.chart = qM.chart ∘ dilation a` on `closure half` (no reducedness required!).
3. **`wall_inSide_flip_comp_dil`**: exact list-level identity
   `((u.inSide q₂).flip).inSide qM₂' = (u.flip.inSide qM₁').dil b⁻¹`
   when `(exchange ∘ q₂.chart ∘ exchange) ∘ qM₂'.chart = qM₁'.chart ∘ dilation b` on `closure half`.
4. **`physRemaining_right_inSide_pullback_dil`**: exact `wall_eq_of_ae_val` identity for the
   right remaining wall under `qUR⁻¹ ∘ q₁ ∘ q₂` conjugated by `exchange`.
5. **`twoSide_up_exchange`**: the reusable two-step upward-pass exchange theorem for ANY
   valid `endsOK` two-wall profile (`p.one = none`), applied BOTH to `(M, (U_L, U_R))` under `p`
   AND to `(M₂', (V_R', V_L'))` under `p₂.turned` in `N7_4TwoWallOrderB.lean`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### 1. Exact `UpExchangeAt k` interface (Field 2 of `UpPassExchange k physRemaining`) -/

/-- Exact proposition of `UpPassExchange.up_exchange` instantiated at `remWall := physRemaining`. -/
def UpExchangeAt (k : ℝ) : Prop :=
  ∀ (p : Profile) (s : Side), p.valid → p.endsOK → p.required s →
    let u_rem := physRemaining s (p.wall s)
    ∀ (J_up : Measure (Curve × Curve)), IsProbabilityMeasure J_up →
      J_up.map Prod.fst = p.ordinaryLaw k →
      Given J_up Prod.fst Prod.snd (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) →
      let qU := fun U : Curve => incident U s.opp.sign
      (∀ᵐ U ∂J_up.map Prod.snd,
        U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
        (u_rem U).valid ∧ (u_rem U).bottom = 0 ∧ (u_rem U).top = 0 ∧
        (∀ x : ℝ, 0 ≤ x → (u_rem U).val x ≤ 0) ∧
        ((∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) → ∀ x : ℝ, 0 ≤ x → (u_rem U).val x = 0)) ∧
      Given J_up Prod.snd Prod.fst
        (fun U => inChart (qU U).chart ((p.afterUp s (qU U) (u_rem U)).ordinaryLaw k))

/-! ### 2. Exact wall pullback & dilation identities -/

/-- Helper: if `x ∈ s.ray`, then `s.sign * |x| = x` and `0 < |x|`. -/
private lemma sign_mul_abs_of_mem_ray {s : Side} {x : ℝ} (hx : x ∈ s.ray) :
    s.sign * |x| = x ∧ 0 < |x| := by
  have hpos : 0 < s.sign * x := hx
  cases s with
  | left =>
    have hxneg : x < 0 := by simp [Side.sign] at hpos; linarith
    exact ⟨by simp [Side.sign, abs_of_neg hxneg], abs_pos.2 hxneg.ne⟩
  | right =>
    have hxpos : 0 < x := by simp [Side.sign] at hpos; linarith
    exact ⟨by simp [Side.sign, abs_of_pos hxpos], abs_pos.2 hxpos.ne'⟩

/-- Helper: `exchange (realPt (s.sign * r)) = realPt (s.opp.sign * r⁻¹)` for `r > 0`. -/
private lemma exchange_realPt_sign {s : Side} {r : ℝ} (hr : 0 < r) :
    exchange (realPt (s.sign * r)) = realPt (s.opp.sign * r⁻¹) := by
  have hne : (s.sign * r : ℂ) ≠ 0 := by
    have hs : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hs) (Complex.ofReal_ne_zero.2 hr.ne')
  simp only [exchange, realPt, pt, OnePoint.map, hne, ↓reduceDIte, OnePoint.coe_eq_coe]
  rw [show (-1 : ℂ) / ((s.sign : ℂ) * (r : ℂ)) = ((s.opp.sign : ℂ) * ((r⁻¹ : ℝ) : ℂ)) by
    cases s <;> simp [Side.sign, Side.opp] <;> field_simp [Complex.ofReal_ne_zero.2 hr.ne']]

/-- Exact list-level wall composition identity:
if `q₁, qM₁, qM` are `s`-pockets with `q₁.chart ∘ qM₁.chart = qM.chart ∘ dilation a` on `closure half`
(`a > 0`), then `(u.inSide q₁).inSide qM₁ = (u.inSide qM).dil a⁻¹` for EVERY valid `u`. -/
theorem wall_inSide_comp_dil {s : Side} {a : ℝ} {u : Wall}
    {C₁ M₁ M : Curve} {q₁ qM₁ qM : Pocket}
    (ha : 0 < a) (hu : u.valid)
    (hq₁ : q₁.ofChord C₁) (hs₁ : q₁.side = s) (hb₁ : q₁.base = s.physicalRay) (he₁ : q₁.entry = pt 0) (hx₁ : q₁.exit = pole)
    (hqM₁ : qM₁.ofChord M₁) (hsM₁ : qM₁.side = s) (hbM₁ : qM₁.base = s.physicalRay) (heM₁ : qM₁.entry = pt 0) (hxM₁ : qM₁.exit = pole)
    (hqM : qM.ofChord M) (hsM : qM.side = s) (hbM : qM.base = s.physicalRay) (heM : qM.entry = pt 0) (hxM : qM.exit = pole)
    (hchart_eq : EqOn (q₁.chart ∘ qM₁.chart) (qM.chart ∘ dilation a) (closure half)) :
    (u.inSide q₁).inSide qM₁ = (u.inSide qM).dil a⁻¹ := by
  obtain ⟨h1_at, -, h1_inv, -⟩ := atReal_realInv_props hq₁ hs₁ hb₁ he₁ hx₁
  obtain ⟨hM1_at, -, hM1_inv, -⟩ := atReal_realInv_props hqM₁ hsM₁ hbM₁ heM₁ hxM₁
  obtain ⟨hM_at, -, hM_inv, -⟩ := atReal_realInv_props hqM hsM hbM heM hxM
  unfold Wall.inSide Wall.dil
  simp only [List.map_map, Wall.mk.injEq, true_and]
  refine List.map_congr_left fun m hm => ?_
  have hm_pos : 0 < m.1 := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
    have := hu.2 i
    simpa [Wall.pos, hi] using this
  have hxm_ray : s.sign * m.1 ∈ s.ray := by
    show 0 < s.sign * (s.sign * m.1); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hm_pos
  have h1_mem := (h1_inv _ hxm_ray).1
  have h1_at_eq := (h1_inv _ hxm_ray).2
  have h1_abs := (sign_mul_abs_of_mem_ray h1_mem).1
  have hM1_mem := (hM1_inv _ (h1_abs.symm ▸ h1_mem)).1
  have hM1_at_eq := (hM1_inv _ (h1_abs.symm ▸ h1_mem)).2
  have hM1_abs := (sign_mul_abs_of_mem_ray hM1_mem).1
  have hM_mem := (hM_inv _ hxm_ray).1
  have hM_at_eq := (hM_inv _ hxm_ray).2
  have hM_abs := (sign_mul_abs_of_mem_ray hM_mem).1
  set t := |qM₁.realInv (qM₁.side.sign * |q₁.realInv (q₁.side.sign * m.1)|)|
  set r := |qM.realInv (qM.side.sign * m.1)|
  have ht_eq : s.sign * t = qM₁.realInv (s.sign * |q₁.realInv (s.sign * m.1)|) := by
    simpa [t, hs₁, hsM₁] using hM1_abs
  have hr_eq : s.sign * r = qM.realInv (s.sign * m.1) := by
    simpa [r, hsM] using hM_abs
  -- Evaluate `q₁.chart (qM₁.chart (realPt (s.sign * t)))` and compare with `qM.chart (dilation a (realPt (s.sign * t)))`!
  have hLHS : (q₁.chart ∘ qM₁.chart) (realPt (s.sign * t)) = realPt (s.sign * m.1) := by
    change q₁.chart (qM₁.chart (realPt (s.sign * t))) = _
    rw [ht_eq, (hM1_at _ hM1_mem).2, hM1_at_eq, h1_abs, (h1_at _ h1_mem).2, h1_at_eq]
  have hRHS : (qM.chart ∘ dilation a) (realPt (s.sign * t)) = qM.chart (realPt (s.sign * (a * t))) := by
    change qM.chart (dilation a (realPt (s.sign * t))) = _
    congr 1; simp only [dilation, atInfinity, realPt, pt, OnePoint.map, OnePoint.coe_eq_coe]
    push_cast; ring
  have heq_chart : qM.chart (realPt (s.sign * (a * t))) = qM.chart (realPt (s.sign * r)) := by
    rw [← hRHS, ← hchart_eq (N9_8.realPt_mem_closure_half _), hLHS, hr_eq, (hM_at _ hM_mem).2, hM_at_eq]
  have heq_pt : realPt (s.sign * (a * t)) = realPt (s.sign * r) :=
    hqM.2.2.2.2.1.2 (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) heq_chart
  have heq_real : s.sign * (a * t) = s.sign * r := N4_5D.realPt_inj (by simpa [realPt] using heq_pt)
  have hat_eq_r : a * t = r := mul_left_cancel₀ (by cases s <;> norm_num [Side.sign]) heq_real
  have ht_val : t = a⁻¹ * r := by rw [← hat_eq_r, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  exact Prod.ext ht_val rfl

/-- Exact list-level wall flip + composition identity:
if `q₂` is a `.left`-pocket and `qM₁', qM₂'` are `.right`-pockets with
`(exchange ∘ q₂.chart ∘ exchange) ∘ qM₂'.chart = qM₁'.chart ∘ dilation b` on `closure half` (`b > 0`),
then `((u.inSide q₂).flip).inSide qM₂' = (u.flip.inSide qM₁').dil b⁻¹` for EVERY valid `u`. -/
theorem wall_inSide_flip_comp_dil {b : ℝ} {u : Wall}
    {C₂ M₁' M₂' : Curve} {q₂ qM₁' qM₂' : Pocket}
    (hb : 0 < b) (hu : u.valid)
    (hq₂ : q₂.ofChord C₂) (hs₂ : q₂.side = .left) (hb₂ : q₂.base = Side.left.physicalRay) (he₂ : q₂.entry = pt 0) (hx₂ : q₂.exit = pole)
    (hqM₁' : qM₁'.ofChord M₁') (hsM₁' : qM₁'.side = .right) (hbM₁' : qM₁'.base = Side.right.physicalRay) (heM₁' : qM₁'.entry = pt 0) (hxM₁' : qM₁'.exit = pole)
    (hqM₂' : qM₂'.ofChord M₂') (hsM₂' : qM₂'.side = .right) (hbM₂' : qM₂'.base = Side.right.physicalRay) (heM₂' : qM₂'.entry = pt 0) (hxM₂' : qM₂'.exit = pole)
    (hchart_eq : EqOn ((exchange ∘ q₂.chart ∘ exchange) ∘ qM₂'.chart) (qM₁'.chart ∘ dilation b) (closure half)) :
    ((u.inSide q₂).flip).inSide qM₂' = (u.flip.inSide qM₁').dil b⁻¹ := by
  obtain ⟨h2_at, -, h2_inv, -⟩ := atReal_realInv_props hq₂ hs₂ hb₂ he₂ hx₂
  obtain ⟨hM1_at, -, hM1_inv, -⟩ := atReal_realInv_props hqM₁' hsM₁' hbM₁' heM₁' hxM₁'
  obtain ⟨hM2_at, -, hM2_inv, -⟩ := atReal_realInv_props hqM₂' hsM₂' hbM₂' heM₂' hxM₂'
  have hbot : ((u.inSide q₂).flip.inSide qM₂').bottom = ((u.flip.inSide qM₁').dil b⁻¹).bottom := by
    simp only [Wall.inSide, Wall.dil, Wall.flip, Wall.top, List.map_map, Function.comp_def]
    congr 1; simp [List.map_map]
  unfold Wall.inSide Wall.dil Wall.flip
  refine Wall.ext hbot ?_
  simp only [List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have hm_pos : 0 < m.1 := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
    have := hu.2 i
    simpa [Wall.pos, hi] using this
  have hxm_L : Side.left.sign * m.1 ∈ Side.left.ray := by
    show 0 < Side.left.sign * (Side.left.sign * m.1); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hm_pos
  have h2_mem := (h2_inv _ hxm_L).1
  have h2_at_eq := (h2_inv _ hxm_L).2
  obtain ⟨h2_abs, h2_pos⟩ := sign_mul_abs_of_mem_ray h2_mem
  have h2_inv_R : Side.right.sign * (|q₂.realInv (Side.left.sign * m.1)|)⁻¹ ∈ Side.right.ray := by
    show 0 < Side.right.sign * (Side.right.sign * _); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact inv_pos.2 h2_pos
  have hM2_mem := (hM2_inv _ h2_inv_R).1
  have hM2_at_eq := (hM2_inv _ h2_inv_R).2
  have hM2_abs := (sign_mul_abs_of_mem_ray hM2_mem).1
  have hxm_R : Side.right.sign * m.1⁻¹ ∈ Side.right.ray := by
    show 0 < Side.right.sign * (Side.right.sign * m.1⁻¹); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact inv_pos.2 hm_pos
  have hM1_mem := (hM1_inv _ hxm_R).1
  have hM1_at_eq := (hM1_inv _ hxm_R).2
  have hM1_abs := (sign_mul_abs_of_mem_ray hM1_mem).1
  set t := |qM₂'.realInv (qM₂'.side.sign * (|q₂.realInv (q₂.side.sign * m.1)|)⁻¹)|
  set r := |qM₁'.realInv (qM₁'.side.sign * m.1⁻¹)|
  have ht_eq : Side.right.sign * t = qM₂'.realInv (Side.right.sign * (|q₂.realInv (Side.left.sign * m.1)|)⁻¹) := by
    simpa [t, hs₂, hsM₂'] using hM2_abs
  have hr_eq : Side.right.sign * r = qM₁'.realInv (Side.right.sign * m.1⁻¹) := by
    simpa [r, hsM₁'] using hM1_abs
  have hLHS : ((exchange ∘ q₂.chart ∘ exchange) ∘ qM₂'.chart) (realPt (Side.right.sign * t)) =
      realPt (Side.right.sign * m.1⁻¹) := by
    change exchange (q₂.chart (exchange (qM₂'.chart (realPt (Side.right.sign * t))))) = _
    rw [ht_eq, (hM2_at _ hM2_mem).2, hM2_at_eq, exchange_realPt_sign (inv_pos.2 h2_pos), inv_inv]
    change exchange (q₂.chart (realPt (Side.left.sign * |q₂.realInv (Side.left.sign * m.1)|))) = _
    rw [h2_abs, (h2_at _ h2_mem).2, h2_at_eq, exchange_realPt_sign hm_pos]
    rfl
  have hRHS : (qM₁'.chart ∘ dilation b) (realPt (Side.right.sign * t)) =
      qM₁'.chart (realPt (Side.right.sign * (b * t))) := by
    change qM₁'.chart (dilation b (realPt (Side.right.sign * t))) = _
    congr 1; simp only [dilation, atInfinity, realPt, pt, OnePoint.map, OnePoint.coe_eq_coe]
    push_cast; ring
  have heq_chart : qM₁'.chart (realPt (Side.right.sign * (b * t))) = qM₁'.chart (realPt (Side.right.sign * r)) := by
    rw [← hRHS, ← hchart_eq (N9_8.realPt_mem_closure_half _), hLHS, hr_eq, (hM1_at _ hM1_mem).2, hM1_at_eq]
  have heq_pt : realPt (Side.right.sign * (b * t)) = realPt (Side.right.sign * r) :=
    hqM₁'.2.2.2.2.1.2 (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) heq_chart
  have heq_real : Side.right.sign * (b * t) = Side.right.sign * r :=
    N4_5D.realPt_inj (by simpa [realPt] using heq_pt)
  have hbt_eq_r : b * t = r := by simpa [Side.sign] using heq_real
  have ht_val : t = b⁻¹ * r := by rw [← hbt_eq_r, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  exact Prod.ext ht_val rfl

/-- Helper: `r ↦ r⁻¹` preserves null sets on `Ioi (0 : ℝ)`. -/
theorem ae_Ioi_inv_iff (P : ℝ → Prop) :
    (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P r⁻¹) ↔
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P r) := by
  have hdir : ∀ Q : ℝ → Prop,
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Q r) →
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Q r⁻¹) := fun Q hQ => by
    rw [ae_restrict_iff' measurableSet_Ioi] at hQ ⊢
    let N : Set ℝ := {x ∈ Ioi (0 : ℝ) | ¬ Q x}
    have hN0 : volume N = 0 := by
      have h0 : volume {x | ¬ (x ∈ Ioi (0 : ℝ) → Q x)} = 0 := ae_iff.1 hQ
      convert h0 using 2; ext x; simp [N]
    have hdiff : DifferentiableOn ℝ (fun x : ℝ => x⁻¹) (Ioi (0 : ℝ)) :=
      fun x hx => (hasDerivAt_inv (ne_of_gt hx)).differentiableAt.differentiableWithinAt
    have him0 : volume ((fun x : ℝ => x⁻¹) '' N) = 0 :=
      Measure.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (hdiff.mono fun _ h => h.1) hN0
    have hsub : {x | ¬ (x ∈ Ioi (0 : ℝ) → Q x⁻¹)} ⊆ (fun x : ℝ => x⁻¹) '' N := fun x hx => by
      simp only [mem_setOf_eq, not_imp] at hx
      exact ⟨x⁻¹, ⟨inv_pos.2 hx.1, hx.2⟩, inv_inv x⟩
    exact ae_iff.2 (measure_mono_null hsub him0)
  exact ⟨fun h => (hdir (fun r => P r⁻¹) h).mono fun r hr => by simpa using hr, hdir P⟩

/-- Exact pullback identity for `physRemaining .right` under `ψ := InverseOn qUR.chart (closure half) ∘ q₁.chart ∘ q₂.chart`
conjugated by `exchange`, proved via `wall_eq_of_ae_val` + `atReal_abs_hasDerivAt_pos` + `ae_Ioi_inv_iff`! -/
theorem physRemaining_right_inSide_pullback_dil {c : ℝ} {uR : Wall}
    {U_L U_R U_R' M₂' M_R' : Curve} {q₁ q₂ qUR qM₂' qM_R' : Pocket}
    (hc : 0 < c) (huR : uR.valid)
    (hULs : U_L.Simple) (hULh : halfChord U_L) (hULf : Disjoint U_L.realTrace Side.right.ray)
    (hq₁_eq : q₁ = incident U_L 1)
    (hUR's : U_R'.Simple) (hUR'h : halfChord U_R') (hUR'f : Disjoint U_R'.realTrace Side.left.ray)
    (hq₂_eq : q₂ = incident U_R' (-1))
    (hUR_eq : U_R = U_R'.map q₁.chart)
    (hURs : U_R.Simple) (hURh : halfChord U_R) (hURf : Disjoint U_R.realTrace Side.left.ray)
    (hqUR_eq : qUR = incident U_R (-1))
    (hdom_sub : q₁.chart '' onSphere q₂.dom ⊆ onSphere qUR.dom)
    (hdesc₁ : physDescribes .right (uR.inSide q₁) U_R' (physRemaining .right (uR.inSide q₁) U_R'))
    (hdesc₀ : physDescribes .right uR U_R (physRemaining .right uR U_R))
    (hM₂'s : M₂'.Simple) (hM₂'h : halfChord M₂') (hM₂'f : Disjoint M₂'.realTrace Side.left.ray)
    (hqM₂'_eq : qM₂' = incident M₂' (-1))
    (hM_R's : M_R'.Simple) (hM_R'h : halfChord M_R') (hM_R'f : Disjoint M_R'.realTrace Side.left.ray)
    (hqM_R'_eq : qM_R' = incident M_R' (-1))
    (hchart_eq : EqOn ((exchange ∘ InverseOn qUR.chart (closure half) ∘ q₁.chart ∘ q₂.chart ∘ exchange) ∘ qM₂'.chart)
      (qM_R'.chart ∘ dilation c) (closure half)) :
    ((physRemaining .right (uR.inSide q₁) U_R').flip).inSide qM₂' =
      ((physRemaining .right uR U_R).flip.inSide qM_R').dil c⁻¹ := by
  subst hq₁_eq hq₂_eq hqUR_eq hqM₂'_eq hqM_R'_eq
  set q₁ := incident U_L 1
  set q₂ := incident U_R' (-1)
  set qUR := incident U_R (-1)
  set qM₂' := incident M₂' (-1)
  set qM_R' := incident M_R' (-1)
  set u₁ := physRemaining .right (uR.inSide q₁) U_R'
  set u₀ := physRemaining .right uR U_R
  set v₁ := (u₁.flip).inSide qM₂'
  set v₀ := (u₀.flip.inSide qM_R').dil c⁻¹
  have hv₁_v : v₁.valid := (inSide_valid_and_val (Wall.valid_flip hdesc₁.1) hM₂'s hM₂'h hM₂'f).1
  have hv₀_v : v₀.valid := Wall.valid_dil (inv_pos.2 hc) (inSide_valid_and_val (Wall.valid_flip hdesc₀.1) hM_R's hM_R'h hM_R'f).1
  have hv₁_d : ∀ i, v₁.diff i ≠ 0 := fun i => by
    have hfl : ∀ j, u₁.flip.diff j ≠ 0 := fun j => Wall.flip_diff_ne_zero hdesc₁.2.1 j
    simpa [v₁, Wall.inSide, Wall.diff, List.get_eq_getElem] using hfl ⟨i.1, by simpa [v₁, Wall.inSide] using i.2⟩
  have hv₀_d : ∀ i, v₀.diff i ≠ 0 := fun i => by
    have hfl : ∀ j, u₀.flip.diff j ≠ 0 := fun j => Wall.flip_diff_ne_zero hdesc₀.2.1 j
    simpa [v₀, Wall.dil, Wall.inSide, Wall.diff, List.get_eq_getElem] using hfl ⟨i.1, by simpa [v₀, Wall.dil, Wall.inSide] using i.2⟩
  refine wall_eq_of_ae_val hv₁_v hv₀_v hv₁_d hv₀_d ?_
  -- Gather pocket properties for `q₁`, `q₂`, `qUR`, `qM₂'`, `qM_R'`
  obtain ⟨-, hq1, hq1_side, hq1_f, hq1_l, -, -, hq1_base, -⟩ := incident_side_of_free hULs hULh hULf
  obtain ⟨-, hq2, hq2_side, hq2_f, hq2_l, -, -, hq2_base, hq2_bank⟩ := incident_side_of_free hUR's hUR'h hUR'f
  obtain ⟨-, hqU, hqU_side, hqU_f, hqU_l, -, -, hqU_base, hqU_bank⟩ := incident_side_of_free hURs hURh hURf
  obtain ⟨-, hqM2, hqM2_side, hqM2_f, hqM2_l, -, -, hqM2_base, -⟩ := incident_side_of_free hM₂'s hM₂'h hM₂'f
  obtain ⟨-, hqMR, hqMR_side, hqMR_f, hqMR_l, -, -, hqMR_base, -⟩ := incident_side_of_free hM_R's hM_R'h hM_R'f
  have hq1_at := atReal_realInv_props hq1 hq1_side hq1_base (by rw [hq1_f, hULh.1]) (by rw [hq1_l, hULh.2.1])
  have hqM2_at := atReal_realInv_props hqM2 hqM2_side hqM2_base (by rw [hqM2_f, hM₂'h.1]) (by rw [hqM2_l, hM₂'h.2.1])
  have hqMR_at := atReal_realInv_props hqMR hqMR_side hqMR_base (by rw [hqMR_f, hM_R'h.1]) (by rw [hqMR_l, hM_R'h.2.1])
  -- Define `g₂ x = |qM₂'.atReal (-x)|` and `gR x = |qM_R'.atReal (-x)|` on `Ioi 0`
  let g₂ : ℝ → ℝ := fun x => |qM₂'.atReal (Side.left.sign * x)|
  let g₂i : ℝ → ℝ := fun y => |qM₂'.realInv (Side.left.sign * y)|
  let gR : ℝ → ℝ := fun x => |qM_R'.atReal (Side.left.sign * x)|
  let gRi : ℝ → ℝ := fun y => |qM_R'.realInv (Side.left.sign * y)|
  have hg2_ae : ∀ P : ℝ → Prop, (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P r) →
      ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P (g₂ x)⁻¹ := fun P hP => by
    have h1 := (ae_Ioi_inv_iff P).2 hP
    exact (ae_Ioi_comp_iff_of_hasDerivAt_pos
      (fun x hx => (sign_mul_abs_of_mem_ray (hqM2_at.1 _ (by show 0 < (-1) * ((-1) * x); linarith))).2)
      (fun y hy => (sign_mul_abs_of_mem_ray (hqM2_at.2.2.1 _ (by show 0 < (-1) * ((-1) * y); linarith))).2)
      (fun x hx => by
        dsimp only [g₂, g₂i]
        have hmem := hqM2_at.1 (Side.left.sign * x) (by show 0 < (-1) * ((-1) * x); linarith)
        rw [(sign_mul_abs_of_mem_ray hmem.1).1, hqM2_at.2.2.2 _ (by show 0 < (-1) * ((-1) * x); linarith)]
        simp [Side.sign, abs_of_pos hx])
      (fun y hy => by
        dsimp only [g₂, g₂i]
        have hmem := hqM2_at.2.2.1 (Side.left.sign * y) (by show 0 < (-1) * ((-1) * y); linarith)
        rw [(sign_mul_abs_of_mem_ray hmem.1).1, hmem.2]
        simp [Side.sign, abs_of_pos hy])
      (fun x hx => atReal_abs_hasDerivAt_pos hM₂'s hM₂'h hM₂'f hx)
      (fun r => P r⁻¹)).2 h1
  have hgR_ae : ∀ P : ℝ → Prop, (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P r) →
      ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P (gR (c * x))⁻¹ := fun P hP => by
    have h1 := (ae_Ioi_inv_iff P).2 hP
    have h2 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P (gR x)⁻¹ :=
      (ae_Ioi_comp_iff_of_hasDerivAt_pos
        (fun x hx => (sign_mul_abs_of_mem_ray (hqMR_at.1 _ (by show 0 < (-1) * ((-1) * x); linarith))).2)
        (fun y hy => (sign_mul_abs_of_mem_ray (hqMR_at.2.2.1 _ (by show 0 < (-1) * ((-1) * y); linarith))).2)
        (fun x hx => by
          dsimp only [gR, gRi]
          have hmem := hqMR_at.1 (Side.left.sign * x) (by show 0 < (-1) * ((-1) * x); linarith)
          rw [(sign_mul_abs_of_mem_ray hmem.1).1, hqMR_at.2.2.2 _ (by show 0 < (-1) * ((-1) * x); linarith)]
          simp [Side.sign, abs_of_pos hx])
        (fun y hy => by
          dsimp only [gR, gRi]
          have hmem := hqMR_at.2.2.1 (Side.left.sign * y) (by show 0 < (-1) * ((-1) * y); linarith)
          rw [(sign_mul_abs_of_mem_ray hmem.1).1, hmem.2]
          simp [Side.sign, abs_of_pos hy])
        (fun x hx => atReal_abs_hasDerivAt_pos hM_R's hM_R'h hM_R'f hx)
        (fun r => P r⁻¹)).2 h1
    exact (ae_Ioi_comp_iff_of_hasDerivAt_pos
      (fun x hx => mul_pos hc hx) (fun y hy => mul_pos (inv_pos.2 hc) hy)
      (fun x _ => by simp [inv_mul_cancel_left₀ hc.ne']) (fun y _ => by simp [mul_inv_cancel_left₀ hc.ne'])
      (fun x _ => ⟨c, hc, by simpa using (hasDerivAt_id x).const_mul c⟩)
      (fun y => P (gR y)⁻¹)).2 h2
  -- Also avoid the finitely many jump points of `u₁` and `u₀`!
  have hne_jumps : ∀ (w : Wall), ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∀ i : w.Idx, r ≠ w.pos i := fun w => by
    have hfin : (⋃ i : w.Idx, ({w.pos i} : Set ℝ)).Countable :=
      Set.countable_iUnion fun _ => Set.countable_singleton _
    have h0 : volume (⋃ i : w.Idx, ({w.pos i} : Set ℝ)) = 0 := hfin.measure_zero volume
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_iff.2 (measure_mono_null (fun r hr => ?_) h0)
    simp only [mem_setOf_eq, not_imp, not_forall, not_ne_iff] at hr
    obtain ⟨_, i, rfl⟩ := hr; exact mem_iUnion.2 ⟨i, rfl⟩
  -- Build the homeomorphism `ψ : closure half → closure half` mapping `.right.physicalRay → .right.physicalRay`!
  set ψ : SphereMap := InverseOn qUR.chart (closure half) ∘ q₁.chart ∘ q₂.chart
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqU_pc := hqU.2.2.2.2.1.1.1.2
  have hqU_pi := hqU.2.2.2.2.1.2
  have hqU_cl : qUR.chart '' closure half = closure (onSphere qUR.dom) := N6_6Branch.closed_image hqU
  have hinvU_c : ContinuousOn (InverseOn qUR.chart (closure half)) (closure (onSphere qUR.dom)) := by
    rw [← hqU_cl]; exact N14_1.continuousOn_inverseOn hK hqU_pc hqU_pi
  have hq1_pc := hq1.2.2.2.2.1.1.1.2
  have hq2_pc := hq2.2.2.2.2.1.1.1.2
  have hq2_maps : MapsTo q₂.chart (closure half) (closure half) := fun z hz =>
    (closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1)
      (N6_6Branch.closed_image hq2 ▸ mem_image_of_mem _ hz)
  have h12_sub_cl : (q₁.chart ∘ q₂.chart) '' closure half ⊆ closure (onSphere qUR.dom) := by
    rintro _ ⟨z, hz, rfl⟩
    have hcl2 : q₂.chart z ∈ closure (onSphere q₂.dom) := N6_6Branch.closed_image hq2 ▸ mem_image_of_mem _ hz
    have hcl_sub : closure (onSphere q₂.dom) ⊆ closure half :=
      closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1
    exact (closure_mono hdom_sub) ((image_closure_subset_closure_image hq1_pc) ⟨q₂.chart z, hcl2, hcl_sub hcl2, rfl⟩)
  have hψ_c : ContinuousOn ψ (closure half) :=
    hinvU_c.comp (hq1_pc.comp hq2_pc hq2_maps) fun z hz => h12_sub_cl ⟨z, hz, rfl⟩
  have hqU_ψ : ∀ z ∈ closure half, qUR.chart (ψ z) = q₁.chart (q₂.chart z) := fun z hz => by
    obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ h12_sub_cl ⟨z, hz, rfl⟩
    change qUR.chart (InverseOn qUR.chart (closure half) (q₁.chart (q₂.chart z))) = q₁.chart (q₂.chart z)
    rw [← hy, N6_6Branch.inverse_at hqU hycl]
  have hψ_ray : ∀ r : ℝ, 0 < r → ψ (realPt r) ∈ Side.right.physicalRay := fun r hr => by
    have hr_in : realPt r ∈ Side.right.physicalRay := ⟨r, by show 0 < 1 * r; linarith, rfl⟩
    have hq2_r : q₂.chart (realPt r) ∈ U_R'.openTrace := by
      have hb := hq2_bank; rw [hq2_side] at hb; change bank q₂.chart .right = U_R'.openTrace at hb
      rw [← hb]; exact mem_image_of_mem _ hr_in
    have hq12_r : q₁.chart (q₂.chart (realPt r)) ∈ U_R.openTrace := by
      rw [hUR_eq]
      obtain ⟨-, -, -, hop⟩ := map_ends_and_openTrace hK hUR'h.2.2 hq1_pc hq1.2.2.2.2.1.2 hUR's
      rw [hop]; exact mem_image_of_mem _ hq2_r
    have hbU : bank qUR.chart .right = U_R.openTrace := by
      have hb := hqU_bank; rwa [hqU_side] at hb
    obtain ⟨w, hw_ray, hw_eq⟩ := hbU.symm ▸ hq12_r
    have hw_cl : w ∈ closure half := by obtain ⟨t, -, rfl⟩ := hw_ray; exact N9_8.realPt_mem_closure_half t
    have hψ_w : ψ (realPt r) = w := by
      change InverseOn qUR.chart (closure half) (q₁.chart (q₂.chart (realPt r))) = w
      rw [← hw_eq, N6_6Branch.inverse_at hqU hw_cl]
    exact hψ_w ▸ hw_ray
  -- Explicit inverse `ψ⁻¹` on `Side.right.physicalRay`!
  have hψ_bij : BijOn ψ Side.right.physicalRay Side.right.physicalRay := by
    refine ⟨fun p ⟨r, hr, hpr⟩ => hpr ▸ hψ_ray r (by simpa [Side.ray, Side.sign] using hr), ?_, ?_⟩
    · intro a ha b hb hab
      have ha_cl : a ∈ closure half := by obtain ⟨r, -, rfl⟩ := ha; exact N9_8.realPt_mem_closure_half r
      have hb_cl : b ∈ closure half := by obtain ⟨r, -, rfl⟩ := hb; exact N9_8.realPt_mem_closure_half r
      have h12 := (hqU_ψ a ha_cl).symm.trans ((congrArg qUR.chart hab).trans (hqU_ψ b hb_cl))
      exact hq2.2.2.2.1.2 ha_cl hb_cl (hq1.2.2.2.2.1.2 (hq2_maps ha_cl) (hq2_maps hb_cl) h12)
    · rintro y ⟨r₀, hr₀, rfl⟩
      have hbU : bank qUR.chart .right = U_R.openTrace := by have hb := hqU_bank; rwa [hqU_side] at hb
      have hy_UR : qUR.chart (realPt r₀) ∈ U_R.openTrace := hbU ▸ mem_image_of_mem _ ⟨r₀, hr₀, rfl⟩
      obtain ⟨-, -, -, hop⟩ := map_ends_and_openTrace hK hUR'h.2.2 hq1_pc hq1.2.2.2.1.2 hUR's
      obtain ⟨z, hz_UR', hz_eq⟩ := (hUR_eq ▸ hop) ▸ hy_UR
      have hb2 : bank q₂.chart .right = U_R'.openTrace := by have hb := hq2_bank; rwa [hq2_side] at hb
      obtain ⟨x, hx_ray, hx_eq⟩ := hb2.symm ▸ hz_UR'
      refine ⟨x, hx_ray, ?_⟩
      change InverseOn qUR.chart (closure half) (q₁.chart (q₂.chart x)) = realPt r₀
      rw [hx_eq, hz_eq, N6_6Branch.inverse_at hqU (N9_8.realPt_mem_closure_half r₀)]
  -- Real coordinate map `φ_r : ℝ → ℝ` for `ψ` on `Ioi 0`: continuous bijection onto `Ioi 0`, hence open map on `Ioi 0`!
  let φ_r : ℝ → ℝ := fun r => (value (ψ (realPt r))).re
  have hφ_eq : ∀ r : ℝ, 0 < r → 0 < φ_r r ∧ ψ (realPt r) = realPt (φ_r r) := fun r hr => by
    obtain ⟨t, ht, hte⟩ := hψ_ray r hr
    have htpos : 0 < t := by simpa [Side.ray, Side.sign] using ht
    have hval : φ_r r = t := by simp only [φ_r, ← hte, realPt, value, pt]; simp
    rw [hval]; exact ⟨htpos, hte.symm⟩
  have hφ_cont : ContinuousOn φ_r (Ioi (0 : ℝ)) := fun r hr => by
    have hψ_ne : ψ (realPt r) ≠ pole := by rw [(hφ_eq r hr).2]; exact OnePoint.coe_ne_infty _
    have h1 : ContinuousWithinAt (fun t : ℝ => ψ (realPt t)) (Ioi (0 : ℝ)) r :=
      (hψ_c (realPt r) (N9_8.realPt_mem_closure_half r)).comp
        (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
        (fun t _ => N9_8.realPt_mem_closure_half t)
    have h2 : ContinuousAt (fun p : Sph => (value p).re) (ψ (realPt r)) := by
      have hv : ContinuousAt value (ψ (realPt r)) := by
        rw [← N17_2Chart.pt_value hψ_ne]; exact SphereRiemann.continuousAt_value _
      exact Complex.continuous_re.continuousAt.comp hv
    exact h2.comp_continuousWithinAt h1
  have hφ_inj : InjOn φ_r (Ioi (0 : ℝ)) := fun a ha b hb hab => by
    have h1 : ψ (realPt a) = ψ (realPt b) := by rw [(hφ_eq a ha).2, (hφ_eq b hb).2, hab]
    have h2 := hψ_bij.injOn ⟨a, by show 0 < 1 * a; linarith, rfl⟩ ⟨b, by show 0 < 1 * b; linarith, rfl⟩ h1
    exact N4_5D.realPt_inj (by simpa [realPt] using h2)
  have hφ_surj : SurjOn φ_r (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) := fun y hy => by
    obtain ⟨p, ⟨x, hx, rfl⟩, hp⟩ := hψ_bij.surjOn ⟨y, by show 0 < 1 * y; linarith, rfl⟩
    have hxpos : 0 < x := by simpa [Side.ray, Side.sign] using hx
    refine ⟨x, hxpos, ?_⟩
    have := (hφ_eq x hxpos).2.symm.trans hp
    exact N4_5D.realPt_inj (by simpa [realPt] using this)
  -- Continuous injective map on `Ioi 0` is open (`isOpenMap` on open intervals via intermediate value theorem)!
  have hφ_orig_iff : ∀ r : ℝ, 0 < r →
      (physOriginal .right U_R' r ↔ physOriginal .right U_R (φ_r r)) := fun r hr => by
    -- A point `t > 0` has `q₂.chart (realPt t) ∈ .right.physicalRay` iff `qUR.chart (realPt (φ_r t)) ∈ .right.physicalRay`!
    have hpt_iff : ∀ t : ℝ, 0 < t →
        (q₂.chart (realPt t) ∈ Side.right.physicalRay ↔ qUR.chart (realPt (φ_r t)) ∈ Side.right.physicalRay) := fun t ht => by
      rw [← (hφ_eq t ht).2, hqU_ψ (realPt t) (N9_8.realPt_mem_closure_half t)]
      constructor
      · rintro ⟨x, hx, hx_eq⟩
        rw [← hx_eq, (hq1_at.1 x hx).2]; exact ⟨q₁.atReal x, (hq1_at.1 x hx).1, rfl⟩
      · rintro ⟨y, hy, hy_eq⟩
        have hy_inv := hq1_at.2.2.1 y hy
        have h1 : q₁.chart (realPt (q₁.realInv y)) = realPt y := by rw [(hq1_at.1 _ hy_inv.1).2, hy_inv.2]
        have h2 : q₂.chart (realPt t) = realPt (q₁.realInv y) :=
          hq1.2.2.2.2.1.2 (hq2_maps (N9_8.realPt_mem_closure_half t)) (N9_8.realPt_mem_closure_half _) (hy_eq.symm.trans h1.symm)
        exact ⟨q₁.realInv y, hy_inv.1, h2.symm⟩
    -- Since `φ_r` is continuous and strictly monotone (Wait: continuous bijection on `Ioi 0` is strictly monotone, hence a homeomorphism of `Ioi 0` onto `Ioi 0`!)
    have hsm_or : StrictMonoOn φ_r (Ioi (0 : ℝ)) ∨ StrictAntiOn φ_r (Ioi (0 : ℝ)) :=
      hφ_cont.strictMonoOn_or_strictAntiOn_of_injOn (convex_Ioi (0 : ℝ)) hφ_inj
    have hopen_img : ∀ {a b : ℝ}, 0 < a → a < r → r < b → ∃ ε > 0, Ioo (φ_r r - ε) (φ_r r + ε) ⊆ φ_r '' Ioo a b := by
      intro a b ha har hrb
      have hI_sub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
      rcases hsm_or with hsm | hsa
      · have hlt1 : φ_r a < φ_r r := hsm ha (lt_trans ha har) har
        have hlt2 : φ_r r < φ_r b := hsm (lt_trans ha har) (lt_trans (lt_trans ha har) hrb) hrb
        refine ⟨min (φ_r r - φ_r a) (φ_r b - φ_r r), lt_min (sub_pos.2 hlt1) (sub_pos.2 hlt2), fun y hy => ?_⟩
        have hy1 : φ_r a < y := by linarith [min_le_left (φ_r r - φ_r a) (φ_r b - φ_r r), hy.1]
        have hy2 : y < φ_r b := by linarith [min_le_right (φ_r r - φ_r a) (φ_r b - φ_r r), hy.2]
        obtain ⟨x, hxI, hxy⟩ := intermediate_value_Ioo (lt_trans har hrb).le (hφ_cont.mono hI_sub) ⟨hy1, hy2⟩
        exact ⟨x, hxI, hxy⟩
      · have hlt1 : φ_r r < φ_r a := hsa ha (lt_trans ha har) har
        have hlt2 : φ_r b < φ_r r := hsa (lt_trans ha har) (lt_trans (lt_trans ha har) hrb) hrb
        refine ⟨min (φ_r a - φ_r r) (φ_r r - φ_r b), lt_min (sub_pos.2 hlt1) (sub_pos.2 hlt2), fun y hy => ?_⟩
        have hy1 : φ_r b < y := by linarith [min_le_right (φ_r a - φ_r r) (φ_r r - φ_r b), hy.1]
        have hy2 : y < φ_r a := by linarith [min_le_left (φ_r a - φ_r r) (φ_r r - φ_r b), hy.2]
        obtain ⟨x, hxI, hxy⟩ := intermediate_value_Ioo' (lt_trans har hrb).le (hφ_cont.mono hI_sub) ⟨hy1, hy2⟩
        exact ⟨x, hxI, hxy⟩
    constructor
    · rintro ⟨δ, hδ, hδ_ray⟩
      set a := max (r / 2) (r - δ); set b := r + δ
      have ha : 0 < a := lt_max_of_lt_left (half_pos hr)
      have har : a < r := max_lt (half_lt_self hr) (by linarith)
      have hrb : r < b := by linarith
      obtain ⟨ε, hε, hε_sub⟩ := hopen_img ha har hrb
      refine ⟨min ε ((φ_r r) / 2), lt_min hε (half_pos (hφ_eq r hr).1), fun y hy hypos => ?_⟩
      have hyI : y ∈ Ioo (φ_r r - ε) (φ_r r + ε) := by
        rw [Real.dist_eq, abs_lt] at hy
        exact ⟨by linarith [min_le_left ε ((φ_r r) / 2), hy.1], by linarith [min_le_left ε ((φ_r r) / 2), hy.2]⟩
      obtain ⟨t, htI, rfl⟩ := hε_sub hyI
      have ht_pos : 0 < t := lt_trans ha htI.1
      have ht_dist : dist t r < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (r / 2) (r - δ), htI.1], by linarith [htI.2]⟩
      exact (hpt_iff t ht_pos).1 (hδ_ray t ht_dist ht_pos)
    · rintro ⟨ε, hε, hε_ray⟩
      have hcont_at : ContinuousAt φ_r r := hφ_cont.continuousAt (Ioi_mem_nhds hr)
      obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.1 hcont_at ε hε
      refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), fun t ht htpos => ?_⟩
      have ht_dist : dist t r < δ := lt_of_lt_of_le ht (min_le_left _ _)
      exact (hpt_iff t htpos).2 (hε_ray (φ_r t) (hδ_map ht_dist) (hφ_eq t htpos).1)
  -- Finally, combine all a.e. conditions on `x ∈ Ioi 0`!
  have h1_ae := hg2_ae (fun r => u₁.val r = physExposed .right (uR.inSide q₁) U_R' r) hdesc₁.2.2
  have h0_ae := hgR_ae (fun r => u₀.val r = physExposed .right uR U_R r) hdesc₀.2.2
  have hj1_ae := hg2_ae (fun r => ∀ i : u₁.Idx, r ≠ u₁.pos i) (hne_jumps u₁)
  have hj0_ae := hgR_ae (fun r => ∀ i : u₀.Idx, r ≠ u₀.pos i) (hne_jumps u₀)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, h1_ae, h0_ae, hj1_ae, hj0_ae] with x hx h1 h0 hj1 hj0
  have hcx : 0 < c * x := mul_pos hc hx
  set r₁ := (g₂ x)⁻¹
  set r₀ := (gR (c * x))⁻¹
  have hg2_pos : 0 < g₂ x := (sign_mul_abs_of_mem_ray (hqM2_at.1 _ (by show 0 < (-1) * ((-1) * x); linarith))).2
  have hgR_pos : 0 < gR (c * x) := (sign_mul_abs_of_mem_ray (hqMR_at.1 _ (by show 0 < (-1) * ((-1) * (c * x)); linarith))).2
  have hr₁_pos : 0 < r₁ := inv_pos.2 hg2_pos
  have hr₀_pos : 0 < r₀ := inv_pos.2 hgR_pos
  -- Relate `φ_r r₁ = r₀` via `hchart_eq`!
  have hφ_r1 : φ_r r₁ = r₀ := by
    have hqM2_pt : qM₂'.chart (realPt (Side.left.sign * x)) = realPt (Side.left.sign * g₂ x) := by
      have hmem := hqM2_at.1 (Side.left.sign * x) (by show 0 < (-1) * ((-1) * x); linarith)
      rw [hmem.2, (sign_mul_abs_of_mem_ray hmem.1).1]
    have hqMR_pt : qM_R'.chart (realPt (Side.left.sign * (c * x))) = realPt (Side.left.sign * gR (c * x)) := by
      have hmem := hqMR_at.1 (Side.left.sign * (c * x)) (by show 0 < (-1) * ((-1) * (c * x)); linarith)
      rw [hmem.2, (sign_mul_abs_of_mem_ray hmem.1).1]
    have hex_L : exchange (qM₂'.chart (realPt (Side.left.sign * x))) = realPt r₁ := by
      rw [hqM2_pt, exchange_realPt_sign hg2_pos]; simp [Side.opp, Side.sign, r₁]
    have hex_R : exchange (qM_R'.chart (dilation c (realPt (Side.left.sign * x)))) = realPt r₀ := by
      have hd : dilation c (realPt (Side.left.sign * x)) = realPt (Side.left.sign * (c * x)) := by
        simp only [dilation, atInfinity, realPt, pt, OnePoint.map, OnePoint.coe_eq_coe]; push_cast; ring
      rw [hd, hqMR_pt, exchange_realPt_sign hgR_pos]; simp [Side.opp, Side.sign, r₀]
    have hch := congrArg exchange (hchart_eq (N9_8.realPt_mem_closure_half (Side.left.sign * x)))
    change exchange (exchange (ψ (exchange (qM₂'.chart (realPt (Side.left.sign * x)))))) =
      exchange (qM_R'.chart (dilation c (realPt (Side.left.sign * x)))) at hch
    rw [N3_2.exchange_exchange, hex_L, hex_R, (hφ_eq r₁ hr₁_pos).2] at hch
    exact N4_5D.realPt_inj (by simpa [realPt] using hch)
  -- Compute `v₁.val x` and `v₀.val x`!
  have hv₁_val : v₁.val x = u₁.val r₁ := by
    have h1_in := (inSide_valid_and_val (Wall.valid_flip hdesc₁.1) hM₂'s hM₂'h hM₂'f).2 x hx
    change v₁.val x = u₁.flip.val (g₂ x) at h1_in
    rw [h1_in, show g₂ x = r₁⁻¹ from (inv_inv (g₂ x)).symm]
    exact Wall.flip_val_of_ne hdesc₁.1 hr₁_pos hj1
  have hv₀_val : v₀.val x = u₀.val r₀ := by
    rw [show v₀.val x = (u₀.flip.inSide qM_R').val (c * x) by
      simpa [v₀, inv_inv] using Wall.val_dil (u := u₀.flip.inSide qM_R') (inv_pos.2 hc) x]
    have h0_in := (inSide_valid_and_val (Wall.valid_flip hdesc₀.1) hM_R's hM_R'h hM_R'f).2 (c * x) hcx
    change (u₀.flip.inSide qM_R').val (c * x) = u₀.flip.val (gR (c * x)) at h0_in
    rw [h0_in, show gR (c * x) = r₀⁻¹ from (inv_inv (gR (c * x))).symm]
    exact Wall.flip_val_of_ne hdesc₀.1 hr₀_pos hj0
  rw [hv₁_val, hv₀_val, h1, h0]
  unfold physExposed
  by_cases horig : physOriginal .right U_R' r₁
  · have horig₀ : physOriginal .right U_R r₀ := hφ_r1 ▸ (hφ_orig_iff r₁ hr₁_pos).1 horig
    simp only [horig, horig₀, ↓reduceIte]
    -- Both equal `uR.val |(value (qUR.chart (realPt r₀))).re|`!
    have hq2_in : q₂.chart (realPt r₁) ∈ Side.right.physicalRay := by
      obtain ⟨δ, hδ, hδ_ray⟩ := horig; exact hδ_ray r₁ (by simp [hδ]) hr₁_pos
    obtain ⟨y, hy_ray, hy_eq⟩ := hq2_in
    have hy_pos : 0 < y := by simpa [Side.ray, Side.sign] using hy_ray
    have h_abs1 : |(value (q₂.chart (realPt (Side.right.sign * r₁)))).re| = y := by
      simp only [Side.sign, one_mul, ← hy_eq, realPt, value, pt]; simp [abs_of_pos hy_pos]
    have hq1_val := (inSide_valid_and_val huR hULs hULh hULf).2 y hy_pos
    rw [h_abs1, hq1_val]
    have hq1_pt : q₁.chart (q₂.chart (realPt r₁)) = qUR.chart (realPt r₀) := by
      rw [← hφ_r1, ← (hφ_eq r₁ hr₁_pos).2, hqU_ψ (realPt r₁) (N9_8.realPt_mem_closure_half r₁)]
    have hq1_y : q₁.atReal (Side.right.sign * y) = (value (qUR.chart (realPt (Side.right.sign * r₀)))).re := by
      simp only [Side.sign, one_mul]
      rw [← hq1_pt, ← hy_eq]; rfl
    rw [hq1_y]
  · have horig₀ : ¬ physOriginal .right U_R r₀ := fun h => horig ((hφ_orig_iff r₁ hr₁_pos).2 (hφ_r1.symm ▸ h))
    simp only [horig, horig₀, ↓reduceIte]

/-! ### 3. Borel `chordalCode` and `twoWallOrdCode` (measurability of `twoWalls` ordinary law) -/

/-- Jointly Borel kernel `w ↦ chordal k w` built from `N5_3.exists_word_field_kernel` and
`hsamp : Sampler sampleStage` (`N7_3` Clause 1). -/
def chordalCode (k : ℝ) (hk : 0 < k) (w : Word) : Measure Curve :=
  let L := (N5_3.exists_word_field_kernel k hk).choose
  let P_w := L w
  let P' : Measure HField := if IsProbabilityMeasure P_w then P_w else Measure.dirac 0
  P'.map fun h => Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h)))

theorem measurable_chordalCode {k : ℝ} (hk : 0 < k) (hsamp : Sampler sampleStage) :
    Measurable (chordalCode k hk) := by
  let L := (N5_3.exists_word_field_kernel k hk).choose
  have hL : Measurable L := (N5_3.exists_word_field_kernel k hk).choose_spec.1
  let κ_f : Kernel Word HField :=
    ⟨fun w => if IsProbabilityMeasure (L w) then L w else Measure.dirac 0, by
      have hm_prob : MeasurableSet {w : Word | IsProbabilityMeasure (L w)} := by
        have heq : {w : Word | IsProbabilityMeasure (L w)} = {w | L w univ = 1} := by
          ext w; exact ⟨fun h => @measure_univ _ _ _ h, fun h => ⟨h⟩⟩
        rw [heq]; exact ((Measure.measurable_coe MeasurableSet.univ).comp hL) (MeasurableSet.singleton 1)
      exact Measurable.ite hm_prob hL measurable_const⟩
  haveI : IsMarkovKernel κ_f := ⟨fun w => by
    change IsProbabilityMeasure (if IsProbabilityMeasure (L w) then L w else Measure.dirac 0)
    split_ifs with h <;> [exact h; infer_instance]⟩
  let Φ : Word × HField → Curve := fun wh => Curve.ofRaw (PathMeasurable.raw (sampleStage (k, wh.1, wh.2)))
  have hΦ : Measurable Φ := PathMeasurable.measurable_path'.comp
    (hsamp.1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have heq : (fun w : Word => chordalCode k hk w E) =
      fun w => ∫⁻ h, (Φ ⁻¹' E).indicator 1 (w, h) ∂κ_f w := funext fun w => by
    change (κ_f w).map (fun h => Φ (w, h)) E = _
    rw [Measure.map_apply (hΦ.comp (measurable_const.prodMk measurable_id)) hE]
    have h1 : (fun h => (Φ ⁻¹' E).indicator (1 : Word × HField → ℝ≥0∞) (w, h)) =
        ((fun h => Φ (w, h)) ⁻¹' E).indicator 1 := by
      funext h; by_cases hm : Φ (w, h) ∈ E <;> simp [hm]
    rw [h1, lintegral_indicator_one ((hΦ.comp (measurable_const.prodMk measurable_id)) hE)]
  rw [heq]
  exact (measurable_const.indicator (hΦ hE)).lintegral_kernel_prod_right

theorem chordalCode_eq {k : ℝ} (hk : ordinary k) (hsamp : Sampler sampleStage)
    {w : Word} (hw : w.ready) : chordalCode k hk.1 w = chordal k w := by
  have hLw : (N5_3.exists_word_field_kernel k hk.1).choose w = w.field k :=
    (N5_3.exists_word_field_kernel k hk.1).choose_spec.2 w hw.1
  have hprob : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  unfold chordalCode
  simp only [hLw, hprob, ↓reduceIte]
  rw [← N4_1.coupled_snd' hk.1 hw.1,
    Measure.map_map (PathMeasurable.measurable_path'.comp (hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))) measurable_snd]
  have hcongr : ∀ᵐ p ∂coupled k w,
      (fun h => Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h)))) (Prod.snd p) =
      Curve.ofRaw (PathMeasurable.raw p.1) :=
    (hsamp.2 k hk w hw).mono fun p hp => by simp only [hp]
  rw [Measure.map_congr hcongr]
  have hmap1 : (coupled k w).map (fun p => Curve.ofRaw (PathMeasurable.raw p.1)) =
      (stageLaw k w).map (fun a => Curve.ofRaw (PathMeasurable.raw a)) := by
    rw [← N15_6.coupled_fst hk.1 hw.1, Measure.map_map PathMeasurable.measurable_path' measurable_fst]; rfl
  rw [hmap1]
  unfold chordal
  have hS : IsStageLaw k w (stageLaw k w) := N2_6.isStageLaw_stageLaw hk.1 hw.1
  obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ := hS
  have hgood : ∀ᵐ a ∂stageLaw k w, a ∈ PathMeasurable.good := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ PathMeasurable.good) hXa PathMeasurable.measurableSet_good]
    exact hae
  exact Measure.map_congr (hgood.mono fun a ha => (PathMeasurable.path_eq_raw ha).symm)

/-- Borel coding of `(twoWalls uL uR).actual k` from `(uL, uR) : Wall × Wall`. -/
def actualTwoCode (k : ℝ) (uu : Wall × Wall) : Word :=
  (twoWalls uu.1 uu.2).actual k

theorem measurable_actualTwoCode (k : ℝ) : Measurable (actualTwoCode k) := by
  have hm_side : ∀ s : Side, Measurable (fun w : Wall => (w.change fun x => avoid k + x).marks s) := fun s => by
    have hm_ch' : Measurable (fun w : Wall => w.change fun x => avoid k + x) := by
      change Measurable[_, MeasurableSpace.comap (fun w : Wall => (w.bottom, w.steps)) _] _
      rw [measurable_iff_comap_le, ← MeasurableSpace.comap_comp]
      change Measurable (fun w : Wall => ((w.change fun x => avoid k + x).bottom, (w.change fun x => avoid k + x).steps))
      refine (measurable_const.add measurable_wall_bottom).prodMk ?_
      refine measurable_of_measurable_union_cover (fun n : ℕ => {w : Wall | w.steps.length = n})
        (fun n => (N42_1ListCode.measurable_length.comp measurable_wall_steps) (MeasurableSet.singleton n))
        (by ext w; simp) fun n => ?_
      have heq : ({w : Wall | w.steps.length = n}).restrict (fun w => (w.change fun x => avoid k + x).steps) =
          ({w : Wall | w.steps.length = n}).restrict (fun w =>
            List.ofFn fun i : Fin n =>
              let m := w.steps.getD i.1 (0, 0)
              (m.1, (avoid k + (w.bottom + ∑ j : Fin n, if (w.steps.getD j.1 (0, 0)).1 ≤ m.1 then (w.steps.getD j.1 (0, 0)).2 else 0)) -
                    (avoid k + (w.bottom + ∑ j : Fin n, if (w.steps.getD j.1 (0, 0)).1 < m.1 then (w.steps.getD j.1 (0, 0)).2 else 0)))) := by
        funext ⟨w, hw⟩; simp only [restrict_apply, mem_setOf_eq] at hw ⊢
        refine List.ext_get (by simp [Wall.change, hw]) fun i h1 h2 => ?_
        simp only [Wall.change, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn,
          List.getD_eq_getElem?_getD, hw, h2, getElem?_pos, Option.getD_some]
        have hval : w.val w.steps[i].1 = w.bottom + ∑ j : Fin n, if (w.steps.getD j.1 (0, 0)).1 ≤ w.steps[i].1 then (w.steps.getD j.1 (0, 0)).2 else 0 := by
          unfold Wall.val; congr 1
          subst hw
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Wall.pos, Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, j.2]
        have hpri : w.prior w.steps[i].1 = w.bottom + ∑ j : Fin n, if (w.steps.getD j.1 (0, 0)).1 < w.steps[i].1 then (w.steps.getD j.1 (0, 0)).2 else 0 := by
          unfold Wall.prior; congr 1
          subst hw
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Wall.pos, Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, j.2]
        rw [hval, hpri]
      rw [heq]
      refine (N42_1ListCode.measurable_ofFn fun i : Fin n => ?_).restrict
      have hm_i := (N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps
      have hm_sum_le : Measurable (fun w : Wall =>
          ∑ j : Fin n, if (w.steps.getD j.1 (0, 0)).1 ≤ (w.steps.getD i.1 (0, 0)).1 then (w.steps.getD j.1 (0, 0)).2 else 0) :=
        Finset.measurable_sum Finset.univ fun j _ => by
          have hm_j := (N42_1ListCode.measurable_getD (0, 0) j.1).comp measurable_wall_steps
          exact Measurable.ite (measurableSet_le (measurable_fst.comp hm_j) (measurable_fst.comp hm_i))
            (measurable_snd.comp hm_j) measurable_const
      have hm_sum_lt : Measurable (fun w : Wall =>
          ∑ j : Fin n, if (w.steps.getD j.1 (0, 0)).1 < (w.steps.getD i.1 (0, 0)).1 then (w.steps.getD j.1 (0, 0)).2 else 0) :=
        Finset.measurable_sum Finset.univ fun j _ => by
          have hm_j := (N42_1ListCode.measurable_getD (0, 0) j.1).comp measurable_wall_steps
          exact Measurable.ite (measurableSet_lt (measurable_fst.comp hm_j) (measurable_fst.comp hm_i))
            (measurable_snd.comp hm_j) measurable_const
      exact (measurable_fst.comp hm_i).prodMk
        ((measurable_const.add (measurable_wall_bottom.add hm_sum_le)).sub
          (measurable_const.add (measurable_wall_bottom.add hm_sum_lt)))
    have hm_marks : Measurable (fun w : Wall => w.marks s) := by
      refine measurable_of_measurable_union_cover (fun n : ℕ => {w : Wall | w.steps.length = n})
        (fun n => (N42_1ListCode.measurable_length.comp measurable_wall_steps) (MeasurableSet.singleton n))
        (by ext w; simp) fun n => ?_
      have heq : ({w : Wall | w.steps.length = n}).restrict (fun w => w.marks s) =
          ({w : Wall | w.steps.length = n}).restrict (fun w =>
            List.ofFn fun i : Fin (n + 1) =>
              match i.1 with
              | 0 => (0, w.bottom)
              | j + 1 => (s.sign * (w.steps.getD j (0, 0)).1, (w.steps.getD j (0, 0)).2)) := by
        funext ⟨w, hw⟩; simp only [restrict_apply, mem_setOf_eq] at hw ⊢
        refine List.ext_get (by simp [Wall.marks, hw]) fun i h1 h2 => ?_
        cases i with
        | zero => simp [Wall.marks]
        | succ j =>
          simp only [Wall.marks, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map,
            List.getElem_ofFn, List.getD_eq_getElem?_getD]
          have hj : j < w.steps.length := by rw [hw]; exact Nat.lt_of_succ_lt_succ (by simpa using h2)
          simp [hj]
      rw [heq]
      refine (N42_1ListCode.measurable_ofFn fun i : Fin (n + 1) => ?_).restrict
      cases hi : i.1 with
      | zero => exact measurable_const.prodMk measurable_wall_bottom
      | succ j =>
        have hm_j := (N42_1ListCode.measurable_getD (0, 0) j).comp measurable_wall_steps
        exact (measurable_const.mul (measurable_fst.comp hm_j)).prodMk (measurable_snd.comp hm_j)
    exact hm_marks.comp hm_ch'
  change Measurable (fun uu : Wall × Wall => (⟨(uu.1.change fun x => avoid k + x).marks .left,
    (uu.2.change fun x => avoid k + x).marks .right⟩ : Word))
  change Measurable[_, MeasurableSpace.comap (fun w : Word => (w.left, w.right)) _] _
  rw [measurable_iff_comap_le, ← MeasurableSpace.comap_comp]
  exact ((hm_side .left).comp measurable_fst).prodMk ((hm_side .right).comp measurable_snd)

/-- Jointly Borel kernel `(uL, uR) ↦ (twoWalls uL uR).ordinaryLaw k` for valid two-wall profiles
whose `actual k` word is ready (e.g., `bottom ≥ 0`). -/
def twoWallOrdCode (k : ℝ) (hk : 0 < k) (uu : Wall × Wall) : Measure Curve :=
  let E_av : Set Curve :=
    {c | c.finish = pole ∧ Disjoint c.trace Side.left.physicalRay ∧ Disjoint c.trace Side.right.physicalRay}
  normalize ((chordalCode k hk (actualTwoCode k uu)).restrict E_av)

theorem measurable_twoWallOrdCode {k : ℝ} (hk : 0 < k) (hsamp : Sampler sampleStage) :
    Measurable (twoWallOrdCode k hk) := by
  let E_av : Set Curve :=
    {c | c.finish = pole ∧ Disjoint c.trace Side.left.physicalRay ∧ Disjoint c.trace Side.right.physicalRay}
  have hE_av : MeasurableSet E_av :=
    (N1_1.measurable_run 1 (MeasurableSet.singleton pole)).inter
      ((measurableSet_disjoint_ray .left).inter (measurableSet_disjoint_ray .right))
  have hm_base : Measurable (fun uu : Wall × Wall => chordalCode k hk (actualTwoCode k uu)) :=
    (measurable_chordalCode hk hsamp).comp (measurable_actualTwoCode k)
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun uu : Wall × Wall => twoWallOrdCode k hk uu S) =
      fun uu => (chordalCode k hk (actualTwoCode k uu) E_av)⁻¹ *
        chordalCode k hk (actualTwoCode k uu) (S ∩ E_av) := funext fun uu => by
    unfold twoWallOrdCode normalize
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.restrict_apply hS]
  rw [heq]
  exact (ENNReal.measurable_inv.comp ((Measure.measurable_coe hE_av).comp hm_base)).mul
    ((Measure.measurable_coe (hS.inter hE_av)).comp hm_base)

theorem twoWallOrdCode_eq {k : ℝ} (hk : ordinary k) (hsamp : Sampler sampleStage)
    {p : Profile} (hp : p.valid) (hone : p.one = none)
    (hbot : ∀ s : Side, 0 ≤ (p.wall s).bottom) :
    twoWallOrdCode k hk.1 (p.wall .left, p.wall .right) = p.ordinaryLaw k := by
  have hact_eq : actualTwoCode k (p.wall .left, p.wall .right) = p.actual k := by
    unfold actualTwoCode Profile.actual Profile.wordFor Profile.wallWeights
    have hL : p.required .left := Or.inl hone
    have hR : p.required .right := Or.inl hone
    simp [twoWalls, Profile.required, Side.select, hL, hR]
  have hready : (p.actual k).ready := by
    have hord : (p.actual k).ordered := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i; simp only [Profile.actual, Profile.wordFor, Profile.wallWeights, Or.inl hone, ↓reduceIte,
          Wall.marks, Wall.change, List.get_eq_getElem]
        cases i with
        | mk idx hidx =>
          cases idx with
          | zero => simp
          | succ j =>
            simp only [List.getElem_cons_succ, List.getElem_map]
            have hpos := (hp.1 .left).2 ⟨j, by simpa [Wall.marks, Wall.change] using hidx⟩
            simp [Wall.pos, Side.sign]; linarith
      · intro i j hij
        simp only [Profile.actual, Profile.wordFor, Profile.wallWeights, Or.inl hone, ↓reduceIte,
          Wall.marks, Wall.change, List.get_eq_getElem]
        cases i with
        | mk idx1 h1 =>
          cases j with
          | mk idx2 h2 =>
            cases idx1 with
            | zero =>
              cases idx2 with
              | zero => exact absurd hij (lt_irrefl _)
              | succ j2 =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
                have hpos := (hp.1 .left).2 ⟨j2, by simpa [Wall.marks, Wall.change] using h2⟩
                simp [Wall.pos, Side.sign]; linarith
            | succ j1 =>
              cases idx2 with
              | zero => exact absurd hij (Nat.not_lt_zero _)
              | succ j2 =>
                simp only [List.getElem_cons_succ, List.getElem_map]
                have hsm := (hp.1 .left).1 (show (⟨j1, by simpa [Wall.marks, Wall.change] using h1⟩ : (p.wall .left).Idx) <
                  ⟨j2, by simpa [Wall.marks, Wall.change] using h2⟩ from Nat.lt_of_succ_lt_succ hij)
                simp [Wall.pos, Side.sign]; linarith
      · intro i; simp only [Profile.actual, Profile.wordFor, Profile.wallWeights, Or.inl hone, ↓reduceIte,
          Wall.marks, Wall.change, List.get_eq_getElem]
        cases i with
        | mk idx hidx =>
          cases idx with
          | zero => simp
          | succ j =>
            simp only [List.getElem_cons_succ, List.getElem_map]
            have hpos := (hp.1 .right).2 ⟨j, by simpa [Wall.marks, Wall.change] using hidx⟩
            simp [Wall.pos, Side.sign]; linarith
      · intro i j hij
        simp only [Profile.actual, Profile.wordFor, Profile.wallWeights, Or.inl hone, ↓reduceIte,
          Wall.marks, Wall.change, List.get_eq_getElem]
        cases i with
        | mk idx1 h1 =>
          cases j with
          | mk idx2 h2 =>
            cases idx1 with
            | zero =>
              cases idx2 with
              | zero => exact absurd hij (lt_irrefl _)
              | succ j2 =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
                have hpos := (hp.1 .right).2 ⟨j2, by simpa [Wall.marks, Wall.change] using h2⟩
                simp [Wall.pos, Side.sign]; linarith
            | succ j1 =>
              cases idx2 with
              | zero => exact absurd hij (Nat.not_lt_zero _)
              | succ j2 =>
                simp only [List.getElem_cons_succ, List.getElem_map]
                have hsm := (hp.1 .right).1 (show (⟨j1, by simpa [Wall.marks, Wall.change] using h1⟩ : (p.wall .right).Idx) <
                  ⟨j2, by simpa [Wall.marks, Wall.change] using h2⟩ from Nat.lt_of_succ_lt_succ hij)
                simp [Wall.pos, Side.sign]; linarith
    have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
    refine ⟨hord, ?_, ?_⟩
    · simp only [Word.rootL, Profile.actual, Profile.wordFor, Profile.wallWeights, Or.inl hone, ↓reduceIte,
        Wall.marks, Wall.change, List.headD_cons]
      linarith [hbot .left]
    · simp only [Word.rootR, Profile.actual, Profile.wordFor, Profile.wallWeights, Or.inl hone, ↓reduceIte,
        Wall.marks, Wall.change, List.headD_cons]
      linarith [hbot .right]
  have hE_eq : {c : Curve | c.finish = pole ∧ Disjoint c.trace Side.left.physicalRay ∧ Disjoint c.trace Side.right.physicalRay} =
      {c : Curve | p.avoids c} := by
    ext c; simp only [mem_setOf_eq, Profile.avoids, Profile.required, hone, true_or, forall_const]
    exact ⟨fun ⟨hf, hL, hR⟩ => ⟨hf, fun s => by cases s <;> assumption⟩, fun ⟨hf, hall⟩ => ⟨hf, hall .left, hall .right⟩⟩
  unfold twoWallOrdCode Profile.ordinaryLaw Profile.restricted
  rw [hact_eq, chordalCode_eq hk hsamp hready, hE_eq]

/-! ### 4. Reusable Two-Side Upward Exchange (`twoSide_up_exchange`) -/

/-- **Two-side upward-pass exchange**: for ANY valid `endsOK` two-wall profile `p` (`p.one = none`),
if `(M, (U_L, U_R)) ~ μ` has `M ~ p.ordinaryLaw k` and `(U_L, U_R) | M ~ up_L(M) × up_R(M)`,
then conditioning on `(U_L, U_R)` gives `M ~ inChart (q₁ ∘ q₂) (p₂.ordinaryLaw k)` via two
applications of `UpExchangeAt k` + `upWalk_push_stripChart_eq`! -/
theorem twoSide_up_exchange {k : ℝ} {p : Profile}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hone : p.one = none)
    (h72 : N7_2At k) (h73 : N7_3At k) (hup : UpExchangeAt k)
    (μ : Measure (Curve × (Curve × Curve))) (hμP : IsProbabilityMeasure μ)
    (hμfst : μ.map Prod.fst = p.ordinaryLaw k)
    (hG : Given μ Prod.fst Prod.snd (fun M =>
      ((bufferedWalks k .left (p.wall .left) M).map Prod.fst).prod
        ((bufferedWalks k .right (p.wall .right) M).map Prod.fst))) :
    let q₁ : Curve → Pocket := fun U_L => incident U_L 1
    let p₁ : Curve → Profile := fun U_L => p.afterUp .left (q₁ U_L) (physRemaining .left (p.wall .left) U_L)
    let U_R' : Curve × Curve → Curve := fun uu => readRight uu
    let q₂ : Curve × Curve → Pocket := fun uu => incident (U_R' uu) (-1)
    let p₂ : Curve × Curve → Profile := fun uu =>
      (p₁ uu.1).afterUp .right (q₂ uu) (physRemaining .right ((p₁ uu.1).wall .right) (U_R' uu))
    (∀ᵐ uu ∂μ.map Prod.snd,
      (p₂ uu).valid ∧ (p₂ uu).one = none ∧ (p₂ uu).endsOK ∧
      (∀ s : Side, ((p₂ uu).wall s).bottom = 0 ∧ ((p₂ uu).wall s).top = 0 ∧
        ∀ x : ℝ, 0 ≤ x → ((p₂ uu).wall s).val x ≤ 0) ∧
      ((∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) →
        ∀ s : Side, ∀ x : ℝ, 0 ≤ x → ((p₂ uu).wall s).val x = 0) ∧
      uu.1.Simple ∧ halfChord uu.1 ∧ Disjoint uu.1.realTrace Side.right.ray ∧
      uu.2.Simple ∧ halfChord uu.2 ∧ uu.2.trace ⊆ closure (onSphere (q₁ uu.1).dom) ∧
      Disjoint uu.1.openTrace uu.2.openTrace) ∧
    Given μ Prod.snd Prod.fst
      (fun uu => inChart ((q₁ uu.1).chart ∘ (q₂ uu).chart) ((p₂ uu).ordinaryLaw k)) := by
  haveI : IsProbabilityMeasure μ := hμP
  have hreqL : p.required .left := Or.inl hone
  have hreqR : p.required .right := Or.inl hone
  have huL : (p.wall .left).valid := hp.1 .left
  have huR : (p.wall .right).valid := hp.1 .right
  have hsamp : Sampler sampleStage := (h73 .left (p.wall .left) huL).1
  obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  have hM_good : ∀ᵐ M ∂μ.map Prod.fst, M.Simple ∧ halfChord M ∧
      Disjoint M.realTrace Side.left.ray ∧ Disjoint M.realTrace Side.right.ray := by
    rw [hμfst]
    filter_upwards [hmid] with M ⟨hMh, hMs, hav⟩
    exact ⟨hMs, hMh,
      disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .left hreqL) hx ⟨x, hxr, rfl⟩,
      disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .right hreqR) hx ⟨x, hxr, rfl⟩⟩
  -- Step 1: Apply `hup` to the `(M, U_L)` marginal `J_L := μ.map (fun z => (z.1, z.2.1))`!
  let J_L : Measure (Curve × Curve) := μ.map (fun z => (z.1, z.2.1))
  have hJL_m : Measurable (fun z : Curve × (Curve × Curve) => (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  haveI : IsProbabilityMeasure J_L := (Measure.isProbabilityMeasure_map_iff hJL_m.aemeasurable).2 inferInstance
  have hJL_fst : J_L.map Prod.fst = p.ordinaryLaw k := by
    rw [Measure.map_map measurable_fst hJL_m]; exact hμfst
  have hG_L : Given J_L Prod.fst Prod.snd (fun M => (bufferedWalks k .left (p.wall .left) M).map Prod.fst) := by
    have h1 := given_map_snd measurable_fst hG
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
      by rw [hJL_fst, ← hμfst]; exact h1.2.2.1,
      by rw [hJL_fst, ← hμfst]; exact h1.2.2.2.1, fun A B hA hB => ?_⟩
    rw [Measure.map_apply hJL_m ((measurable_fst hA).inter (measurable_snd hB))]
    have h2 := h1.2.2.2.2 A B hA hB
    have hK_eq : ∀ᵐ M ∂μ.map Prod.fst,
        (((bufferedWalks k .left (p.wall .left) M).map Prod.fst).prod
          ((bufferedWalks k .right (p.wall .right) M).map Prod.fst)).map Prod.fst =
        (bufferedWalks k .left (p.wall .left) M).map Prod.fst := by
      filter_upwards [hM_good] with M ⟨hMs, hMh, hMfL, hMfR⟩
      haveI := (bufferedWalks_characterization hk huR h73 hMs hMh hMfR).1
      haveI : IsProbabilityMeasure ((bufferedWalks k .right (p.wall .right) M).map Prod.fst) :=
        (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    change μ {z | z.1 ∈ A ∧ z.2.1 ∈ B} = _ at h2
    rw [h2, ← setLIntegral_map_aem hA ((Measure.measurable_coe hB).comp_aemeasurable h1.2.2.1) measurable_fst.aemeasurable]
    have hcongr : ∫⁻ M in A, (((bufferedWalks k .left (p.wall .left) M).map Prod.fst).prod
          ((bufferedWalks k .right (p.wall .right) M).map Prod.fst)).map Prod.fst B ∂μ.map Prod.fst =
        ∫⁻ M in A, (bufferedWalks k .left (p.wall .left) M).map Prod.fst B ∂J_L.map Prod.fst := by
      rw [hJL_fst, ← hμfst]
      exact setLIntegral_congr_fun_ae (measurableSet_iff_nullMeasurableSet.1 hA) (hK_eq.mono fun _ h _ => by rw [h])
    rw [hcongr, setLIntegral_map_aem hA (by rw [hJL_fst, ← hμfst]; exact (Measure.measurable_coe hB).comp_aemeasurable
      (by
        refine h1.2.2.1.congr hK_eq)) measurable_fst.aemeasurable]
    rfl
  obtain ⟨hUL_ae, hG_UL_JL⟩ := hup p .left hp he hreqL J_L inferInstance hJL_fst hG_L
  -- Lift `hG_UL_JL` to `μ` as `Given μ (Prod.fst ∘ Prod.snd) Prod.fst K_M1`!
  let q₁ : Curve → Pocket := fun U_L => incident U_L 1
  let p₁ : Curve → Profile := fun U_L => p.afterUp .left (q₁ U_L) (physRemaining .left (p.wall .left) U_L)
  let K_M1 : Curve → Measure Curve := fun U_L => inChart (q₁ U_L).chart ((p₁ U_L).ordinaryLaw k)
  have hUL_map_eq : J_L.map Prod.snd = μ.map (Prod.fst ∘ Prod.snd) := by
    rw [Measure.map_map measurable_snd hJL_m]; rfl
  have hG_UL_μ : Given μ (Prod.fst ∘ Prod.snd) Prod.fst K_M1 := by
    refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, measurable_fst.aemeasurable,
      hUL_map_eq ▸ hG_UL_JL.2.2.1, hUL_map_eq ▸ hG_UL_JL.2.2.2.1, fun A B hA hB => ?_⟩
    have h1 := hG_UL_JL.2.2.2.2 A B hA hB
    rw [Measure.map_apply hJL_m ((measurable_snd hA).inter (measurable_fst hB))] at h1
    change μ {z | (Prod.fst ∘ Prod.snd) z ∈ A ∧ z.1 ∈ B} = _ at h1
    rw [h1]
    have hfm := (Measure.measurable_coe hB).comp_aemeasurable (hUL_map_eq ▸ hG_UL_JL.2.2.1)
    rw [← setLIntegral_map_aem hA (hUL_map_eq.symm ▸ hfm) measurable_snd.aemeasurable,
      ← setLIntegral_map_aem hA hfm (measurable_fst.comp measurable_snd).aemeasurable, hUL_map_eq]
  -- Step 2: Apply `given_compProd_swap` with `K₁ M = upWalkCode_L M`, `K₂ (M, U_L) = upWalkCode_R M`!
  let K₁ : Kernel Curve Curve :=
    ⟨fun M => upWalkCode k hk.1 .left (p.wall .left, M),
      (measurable_upWalkCode hk.1 .left hsamp).comp (measurable_const.prodMk measurable_id)⟩
  let K₂ : Kernel (Curve × Curve) Curve :=
    ⟨fun MU => upWalkCode k hk.1 .right (p.wall .right, MU.1),
      (measurable_upWalkCode hk.1 .right hsamp).comp (measurable_const.prodMk measurable_fst)⟩
  haveI : IsMarkovKernel K₁ := ⟨fun M => by
    unfold upWalkCode
    set L := (N5_3.exists_word_field_kernel k hk.1).choose
    set v := inSideCode .left (p.wall .left, M)
    set P_v := L (passWordCode k .left v)
    haveI : IsProbabilityMeasure (if IsProbabilityMeasure P_v then P_v else Measure.dirac 0) := by
      split_ifs with h <;> [exact h; infer_instance]
    have hm : Measurable (fun h : HField =>
        N42_1RecordOperations.mapCurve (wallChart .left M) (upArcCode k .left (v, h))) :=
      N42_1RecordOperations.measurable_mapCurve.comp
        (measurable_const.prodMk ((measurable_upArcCode .left hsamp).comp (measurable_const.prodMk measurable_id)))
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩
  haveI : IsMarkovKernel K₂ := ⟨fun MU => by
    unfold upWalkCode
    set L := (N5_3.exists_word_field_kernel k hk.1).choose
    set v := inSideCode .right (p.wall .right, MU.1)
    set P_v := L (passWordCode k .right v)
    haveI : IsProbabilityMeasure (if IsProbabilityMeasure P_v then P_v else Measure.dirac 0) := by
      split_ifs with h <;> [exact h; infer_instance]
    have hm : Measurable (fun h : HField =>
        N42_1RecordOperations.mapCurve (wallChart .right MU.1) (upArcCode k .right (v, h))) :=
      N42_1RecordOperations.measurable_mapCurve.comp
        (measurable_const.prodMk ((measurable_upArcCode .right hsamp).comp (measurable_const.prodMk measurable_id)))
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩
  have hG_cp : Given μ Prod.fst Prod.snd
      (fun M => (K₁ M) ⊗ₘ ⟨fun U_L => K₂ (M, U_L), K₂.measurable.comp (measurable_const.prodMk measurable_id)⟩) := by
    refine N20_0.given_kernel_congr hG ?_
    filter_upwards [hM_good] with M ⟨hMs, hMh, hMfL, hMfR⟩
    rw [← upWalkCode_eq hk huL h73 hMs hMh hMfL, ← upWalkCode_eq hk huR h73 hMs hMh hMfR]
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.prod_prod, Measure.compProd_apply_prod hA hB]
    change (K₁ M A) * (K₂ (M, default) B) = ∫⁻ _, K₂ (M, default) B ∂K₁ M
    rw [setLIntegral_const, mul_comm]
  obtain ⟨κ_M1, hκ1M, hκ1ae, hG_fib1⟩ := given_compProd_swap hG_cp hG_UL_μ
  haveI : IsMarkovKernel κ_M1 := hκ1M
  let F₁ : Curve → Measure (Curve × Curve) := fun U_L =>
    (κ_M1 U_L) ⊗ₘ ⟨fun M => K₂ (M, U_L), K₂.measurable.comp (measurable_id.prodMk measurable_const)⟩
  -- Step 3: For a.e. `U_L`, pull `F₁ U_L` back by `readRight (U_L, ·)` and apply `hup` on `(p₁ U_L, .right)`!
  let U_R' : Curve × Curve → Curve := fun uu => readRight uu
  let q₂ : Curve × Curve → Pocket := fun uu => incident (U_R' uu) (-1)
  let p₂ : Curve × Curve → Profile := fun uu =>
    (p₁ uu.1).afterUp .right (q₂ uu) (physRemaining .right ((p₁ uu.1).wall .right) (U_R' uu))
  let K_M2 : Curve × Curve → Measure Curve := fun uu =>
    inChart ((q₁ uu.1).chart ∘ (q₂ uu).chart) ((p₂ uu).ordinaryLaw k)
  have hfib_step2 : ∀ᵐ U_L ∂μ.map (Prod.fst ∘ Prod.snd),
      (∀ᵐ U_R ∂(F₁ U_L).map Prod.snd,
        (p₂ (U_L, U_R)).valid ∧ (p₂ (U_L, U_R)).one = none ∧ (p₂ (U_L, U_R)).endsOK ∧
        (∀ s : Side, ((p₂ (U_L, U_R)).wall s).bottom = 0 ∧ ((p₂ (U_L, U_R)).wall s).top = 0 ∧
          ∀ x : ℝ, 0 ≤ x → ((p₂ (U_L, U_R)).wall s).val x ≤ 0) ∧
        ((∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) →
          ∀ s : Side, ∀ x : ℝ, 0 ≤ x → ((p₂ (U_L, U_R)).wall s).val x = 0) ∧
        U_L.Simple ∧ halfChord U_L ∧ Disjoint U_L.realTrace Side.right.ray ∧
        U_R.Simple ∧ halfChord U_R ∧ U_R.trace ⊆ closure (onSphere (q₁ U_L).dom) ∧
        Disjoint U_L.openTrace U_R.openTrace) ∧
      Given (F₁ U_L) Prod.snd Prod.fst (fun U_R => K_M2 (U_L, U_R)) := by
    filter_upwards [hκ1ae, hUL_map_eq ▸ hUL_ae] with U_L hκU ⟨hULs, hULh, hULf, hu1v, hu1b, hu1t, hu1np, hu1z⟩
    obtain ⟨hUL_spec, hq1, hq1_side, hq1_f, hq1_l, -, -, hq1_base, hq1_bank⟩ := incident_side_of_free hULs hULh hULf
    have hp₁_v : (p₁ U_L).valid := Profile.afterUp_valid hp hu1v hULs hULh hULf hq1 hq1_side
    have hp₁_end : (p₁ U_L).endsOK := Profile.afterUp_endsOK he hu1b hu1t
    have hp₁_one : (p₁ U_L).one = none := by simp [p₁, Profile.afterUp, hone]
    have hp₁_reqR : (p₁ U_L).required .right := Or.inl hp₁_one
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hq1_sc : StripChart (q₁ U_L).chart (onSphere (q₁ U_L).dom) (pt 0) pole := by
      have := hq1.2.2.2.2.1; rwa [hq1_f, hq1_l, hULh.1, hULh.2.1] at this
    have hq1_pc := hq1.2.2.2.2.1.1.1.2
    have hq1_pi := hq1.2.2.2.2.1.2
    have hq1_maps : MapsTo (q₁ U_L).chart (closure half) (closure half) := fun z hz =>
      (closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq1 hw).1)
        (N6_6Branch.closed_image hq1 ▸ mem_image_of_mem _ hz)
    have hq1_dom_sub : onSphere (q₁ U_L).dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
      hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq1 hw).1
    -- Pull `F₁ U_L` back via `(M, U_R) ↦ (readRight (U_L, M), readRight (U_L, U_R))`!
    let rR : Curve → Curve := fun c => readRight (U_L, c)
    let jR : Curve → Curve := fun c => N3_2.joinRight (U_L, c)
    have hrR_m : Measurable rR := measurable_readRight.comp (measurable_const.prodMk measurable_id)
    have hjR_m : Measurable jR := N3_2.measurable_joinRight.comp (measurable_const.prodMk measurable_id)
    let F₁' : Measure (Curve × Curve) := (F₁ U_L).map (fun mu => (rR mu.1, rR mu.2))
    haveI : IsProbabilityMeasure (F₁ U_L) := inferInstance
    have hF1'_P : IsProbabilityMeasure F₁' :=
      (Measure.isProbabilityMeasure_map_iff ((hrR_m.comp measurable_fst).prodMk (hrR_m.comp measurable_snd)).aemeasurable).2 inferInstance
    obtain ⟨-, -, -, -, hmid₁⟩ := ordinaryLaw_of_n7_2 hp₁_end (h72 (p₁ U_L) hp₁_v)
    have hch1_eq : ∀ z : N42_1ChartRead.K, wallChart .right U_L z = (q₁ U_L).chart z := fun z => by
      have := N3_2.wallChart_spec hUL_spec z.2; rwa [N3_2.fill_at _ z.2] at this
    have hae_q1 : AEMeasurable (fun c : Curve => c.map (q₁ U_L).chart) ((p₁ U_L).ordinaryLaw k) :=
      (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := wallChart .right U_L) |>.prodMk measurable_id)).aemeasurable.congr
        (hmid₁.mono fun c hc => N42_1RecordOperations.mapCurve_eq hq1_pc hch1_eq hc.1.2.2)
    have hF1_fst : (F₁ U_L).map Prod.fst = inChart (q₁ U_L).chart ((p₁ U_L).ordinaryLaw k) := by
      have h1 : (F₁ U_L).map Prod.fst = κ_M1 U_L := by
        refine Measure.ext fun S hS => ?_
        rw [Measure.map_apply measurable_fst hS]
        have hset : Prod.fst ⁻¹' S = S ×ˢ univ := by ext z; simp
        rw [hset, Measure.compProd_apply_prod hS MeasurableSet.univ]; simp [measure_univ]
      rw [h1, hκU]
    have hF1'_fst : F₁'.map Prod.fst = (p₁ U_L).ordinaryLaw k := by
      rw [Measure.map_map measurable_fst ((hrR_m.comp measurable_fst).prodMk (hrR_m.comp measurable_snd))]
      change (F₁ U_L).map (rR ∘ Prod.fst) = _
      rw [← Measure.map_map hrR_m measurable_fst, hF1_fst, inChart, AEMeasurable.map_map_of_aemeasurable hrR_m.aemeasurable hae_q1]
      have hcongr : ∀ᵐ c ∂(p₁ U_L).ordinaryLaw k, (rR ∘ fun c => c.map (q₁ U_L).chart) c = c := by
        filter_upwards [hmid₁] with c ⟨hch, hcs, -⟩
        exact readRight_eq hUL_spec (map_ends_and_openTrace hK hch.2.2 hq1_pc hq1_pi hcs).1 ⟨hch.1, hch.2.1, hch.2.2, rfl⟩
      rw [Measure.map_congr hcongr, Measure.map_id]
    -- Show `∀ᵐ M₁ ∂(p₁ U_L).ordinaryLaw k`, pushing `up_R(p₁.wall .right, M₁)` through `(q₁ U_L).chart` equals `up_R(p.wall .right, M₁.map (q₁ U_L).chart)`!
    have hup_R_push : ∀ M₁ : Curve, M₁.Simple → halfChord M₁ → Disjoint M₁.realTrace Side.right.ray →
        let M := M₁.map (q₁ U_L).chart
        (K₂ (M, U_L)).map rR = (bufferedWalks k .right ((p₁ U_L).wall .right) M₁).map Prod.fst ∧
        ∀ᵐ U_R ∂K₂ (M, U_L), jR (rR U_R) = U_R ∧
          U_R.Simple ∧ halfChord U_R ∧ U_R.trace ⊆ closure (onSphere (q₁ U_L).dom) ∧
          Disjoint U_L.openTrace U_R.openTrace := fun M₁ hM₁s hM₁h hM₁f => by
      obtain ⟨hMs, hMh, hMf, a, ha, hchart_eq⟩ :=
        stripChart_incident_push_dil hq1_sc hq1_dom_sub hq1_base hM₁s hM₁h hM₁f
      set M := M₁.map (q₁ U_L).chart
      obtain ⟨-, hqM1, hqM1_side, hqM1_f, hqM1_l, -, -, hqM1_base, -⟩ := incident_side_of_free hM₁s hM₁h hM₁f
      obtain ⟨-, hqM, hqM_side, hqM_f, hqM_l, -, -, hqM_base, -⟩ := incident_side_of_free hMs hMh hMf
      have hwall_eq : ((p₁ U_L).wall .right).inSide (incident M₁ 1) =
          ((p.wall .right).inSide (incident M 1)).dil a⁻¹ := by
        have hp1w : (p₁ U_L).wall .right = (p.wall .right).inSide (q₁ U_L) := by simp [p₁, Profile.afterUp]
        rw [hp1w]
        exact wall_inSide_comp_dil ha huR hq1 hq1_side hq1_base (by rw [hq1_f, hULh.1]) (by rw [hq1_l, hULh.2.1])
          hqM1 hqM1_side hqM1_base (by rw [hqM1_f, hM₁h.1]) (by rw [hqM1_l, hM₁h.2.1])
          hqM hqM_side hqM_base (by rw [hqM_f, hMh.1]) (by rw [hqM_l, hMh.2.1]) hchart_eq
      have hpush := upWalk_push_stripChart_eq hk huR (hp₁_v.1 .right) ha h73 hq1_sc
        hM₁s hM₁h hM₁f hMs hMh hMf hchart_eq hwall_eq
      have hK2_eq : K₂ (M, U_L) = ((bufferedWalks k .right ((p₁ U_L).wall .right) M₁).map Prod.fst).map (fun c => c.map (q₁ U_L).chart) := by
        change upWalkCode k hk.1 .right (p.wall .right, M) = _
        rw [upWalkCode_eq hk huR h73 hMs hMh hMf, ← hpush]
      -- For `((bufferedWalks k .right ((p₁ U_L).wall .right) M₁).map Prod.fst)`-a.e. `c`, `c.Simple ∧ halfChord c ∧ Disjoint c.realTrace .left.ray`!
      have hc_good : ∀ᵐ c ∂(bufferedWalks k .right ((p₁ U_L).wall .right) M₁).map Prod.fst,
          c.Simple ∧ halfChord c ∧ Disjoint c.realTrace Side.left.ray := by
        have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
          (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
            ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
              (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
        have hm_disj : MeasurableSet {c : Curve | Disjoint c.realTrace Side.left.ray} := by
          have he : {c : Curve | Disjoint c.realTrace Side.left.ray} = {c | Disjoint c.trace Side.left.physicalRay} := by
            ext c; simp only [mem_setOf_eq, Set.disjoint_left]
            exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
          rw [he]; exact measurableSet_disjoint_ray .left
        rw [Measure.ae_map_iff measurable_fst.aemeasurable (N4_5I.measurableSet_simple.inter (hm_hc.inter hm_disj))]
        exact (bufferedWalks_characterization hk (hp₁_v.1 .right) h73 hM₁s hM₁h hM₁f).2.2.1.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
      have hae_map1 : AEMeasurable (fun c : Curve => c.map (q₁ U_L).chart)
          ((bufferedWalks k .right ((p₁ U_L).wall .right) M₁).map Prod.fst) :=
        (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := wallChart .right U_L) |>.prodMk measurable_id)).aemeasurable.congr
          (hc_good.mono fun c hc => N42_1RecordOperations.mapCurve_eq hq1_pc hch1_eq hc.2.1.2.2)
      have hpt_good : ∀ c : Curve, c.Simple → halfChord c → Disjoint c.realTrace Side.left.ray →
          let U_R := c.map (q₁ U_L).chart
          rR U_R = c ∧ jR c = U_R ∧
          U_R.Simple ∧ halfChord U_R ∧ U_R.trace ⊆ closure (onSphere (q₁ U_L).dom) ∧
          Disjoint U_L.openTrace U_R.openTrace := fun c hcs hch hcf => by
        obtain ⟨hUs, hUst, hUfn, hUop⟩ := map_ends_and_openTrace hK hch.2.2 hq1_pc hq1_pi hcs
        have hUr : rR (c.map (q₁ U_L).chart) = c := readRight_eq hUL_spec hUs ⟨hch.1, hch.2.1, hch.2.2, rfl⟩
        have hUj : jR c = c.map (q₁ U_L).chart := N3_2.joinRight_eq hUL_spec hch
        have hUsub : (c.map (q₁ U_L).chart).trace ⊆ closure (onSphere (q₁ U_L).dom) := by
          rw [N17_2Chart.map_eq hK hch.2.2 hq1_pc, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩; exact N6_6Branch.closed_image hq1 ▸ mem_image_of_mem _ (hch.2.2 (N17_2Chart.rep_mem_trace _ t))
        have hUh : halfChord (c.map (q₁ U_L).chart) :=
          ⟨by rw [hUst, hch.1, hq1_sc.1.2.1], by rw [hUfn, hch.2.1, hq1_sc.1.2.2],
           hUsub.trans (closure_mono hq1_dom_sub)⟩
        have hUdisj : Disjoint U_L.openTrace (c.map (q₁ U_L).chart).openTrace := by
          rw [hUop]
          have hbankL : bank (q₁ U_L).chart .left = U_L.openTrace := by have hb := hq1_bank; rwa [hq1_side] at hb
          rw [← hbankL]
          refine disjoint_left.2 ?_
          rintro _ ⟨_, ⟨x, hxL, rfl⟩, rfl⟩ ⟨w, hwc, hwe⟩
          have hwx : realPt x = w := hq1_pi (N9_8.realPt_mem_closure_half x) (hch.2.2 (openTrace_subset_trace c hwc)) hwe
          exact disjoint_left.1 hcf (hwx ▸ openTrace_subset_trace c hwc) hxL
        exact ⟨hUr, hUj, hUs, hUh, hUsub, hUdisj⟩
      constructor
      · rw [hK2_eq, AEMeasurable.map_map_of_aemeasurable hrR_m.aemeasurable hae_map1]
        rw [Measure.map_congr (hc_good.mono fun c hc => (hpt_good c hc.1 hc.2.1 hc.2.2).1), Measure.map_id]
      · rw [hK2_eq]
        have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
          (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
            ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
              (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
        have hm_sub : MeasurableSet {c : Curve | c.trace ⊆ closure (onSphere (q₁ U_L).dom)} :=
          (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
        have hm_disjUL : MeasurableSet {c : Curve | Disjoint U_L.openTrace c.openTrace} := by
          -- Reuse `measurableSet_disjoint_trace_repOpen` on `c.trace`? Even simpler: `Disjoint U_L.openTrace c.openTrace ↔ Disjoint c.trace U_L.openTrace` because `U_L.openTrace` contains neither `pt 0` nor `pole`, wait: `c.start = pt 0, c.finish = pole`, so `Disjoint U_L.openTrace c.openTrace` is `Disjoint c.trace U_L.openTrace` on `halfChord c`!
          have heq : {c : Curve | halfChord c ∧ Disjoint U_L.openTrace c.openTrace} =
              {c : Curve | halfChord c ∧ Disjoint c.trace U_L.openTrace} := by
            ext c; constructor
            · rintro ⟨hch, hd⟩
              refine ⟨hch, disjoint_left.2 fun x hxc hxUL => ?_⟩
              rw [trace_eq_ends_union_openTrace, hch.1, hch.2.1] at hxc
              rcases hxc with (rfl | rfl) | ho
              · obtain ⟨t, ht, htr⟩ := hxUL
                have h0 := N7_1C.injective_rep hULs (show U_L.rep t = U_L.rep 0 by rw [N7_1C.rep_zero]; exact htr.trans hULh.1.symm)
                exact (ne_of_gt ht.1) (congrArg Subtype.val h0)
              · obtain ⟨t, ht, htr⟩ := hxUL
                have h1 := N7_1C.injective_rep hULs (show U_L.rep t = U_L.rep 1 by rw [N7_1C.rep_one]; exact htr.trans hULh.2.1.symm)
                exact (ne_of_lt ht.2) (congrArg Subtype.val h1)
              · exact disjoint_left.1 hd hxUL ho
            · rintro ⟨hch, hd⟩; exact ⟨hch, disjoint_left.2 fun x hxUL hxc => disjoint_left.1 hd (openTrace_subset_trace c hxc) hxUL⟩
          have hrep : U_L.openTrace = (fun u : unitInterval => U_L.rep u) '' {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1} := by
            have hr := N17_2Chart.ofRaw_rep U_L; conv_lhs => rw [← hr]; exact N4_5B.openTrace_ofRaw (N7_1C.injective_rep hULs)
          have hdisj_m : MeasurableSet {c : Curve | Disjoint c.trace U_L.openTrace} := by
            rw [hrep]; exact (measurable_const.prodMk measurable_id) measurableSet_disjoint_trace_repOpen
          exact (measurableSet_eq_fun (hjR_m.comp hrR_m) measurable_id).inter
            (N4_5I.measurableSet_simple.inter (hm_sub.inter (by
              have : {c : Curve | halfChord c ∧ Disjoint U_L.openTrace c.openTrace} = _ := heq
              exact this ▸ (hm_hc.inter hdisj_m))))
        -- Use `hm_disjUL` cleanly via an explicit `have hm_all`!
        have hm_all : MeasurableSet {U_R : Curve | jR (rR U_R) = U_R ∧
            U_R.Simple ∧ halfChord U_R ∧ U_R.trace ⊆ closure (onSphere (q₁ U_L).dom) ∧
            Disjoint U_L.openTrace U_R.openTrace} := by
          have he : {U_R : Curve | jR (rR U_R) = U_R ∧
              U_R.Simple ∧ halfChord U_R ∧ U_R.trace ⊆ closure (onSphere (q₁ U_L).dom) ∧
              Disjoint U_L.openTrace U_R.openTrace} =
              {U_R | jR (rR U_R) = U_R} ∩ {U_R | U_R.Simple} ∩
              {U_R | U_R.trace ⊆ closure (onSphere (q₁ U_L).dom)} ∩
              {U_R | halfChord U_R ∧ Disjoint U_L.openTrace U_R.openTrace} := by ext c; tauto
          rw [he]
          have heq : {c : Curve | halfChord c ∧ Disjoint U_L.openTrace c.openTrace} =
              {c : Curve | halfChord c ∧ Disjoint c.trace U_L.openTrace} := by
            ext c; constructor
            · rintro ⟨hch, hd⟩
              refine ⟨hch, disjoint_left.2 fun x hxc hxUL => ?_⟩
              rw [trace_eq_ends_union_openTrace, hch.1, hch.2.1] at hxc
              rcases hxc with (rfl | rfl) | ho
              · obtain ⟨t, ht, htr⟩ := hxUL
                have h0 := N7_1C.injective_rep hULs (show U_L.rep t = U_L.rep 0 by rw [N7_1C.rep_zero]; exact htr.trans hULh.1.symm)
                exact (ne_of_gt ht.1) (congrArg Subtype.val h0)
              · obtain ⟨t, ht, htr⟩ := hxUL
                have h1 := N7_1C.injective_rep hULs (show U_L.rep t = U_L.rep 1 by rw [N7_1C.rep_one]; exact htr.trans hULh.2.1.symm)
                exact (ne_of_lt ht.2) (congrArg Subtype.val h1)
              · exact disjoint_left.1 hd hxUL ho
            · rintro ⟨hch, hd⟩; exact ⟨hch, disjoint_left.2 fun x hxUL hxc => disjoint_left.1 hd (openTrace_subset_trace c hxc) hxUL⟩
          have hrep : U_L.openTrace = (fun u : unitInterval => U_L.rep u) '' {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1} := by
            have hr := N17_2Chart.ofRaw_rep U_L; conv_lhs => rw [← hr]; exact N4_5B.openTrace_ofRaw (N7_1C.injective_rep hULs)
          have hdisj_m : MeasurableSet {c : Curve | Disjoint c.trace U_L.openTrace} := by
            rw [hrep]; exact (measurable_const.prodMk measurable_id) measurableSet_disjoint_trace_repOpen
          exact (((measurableSet_eq_fun (hjR_m.comp hrR_m) measurable_id).inter N4_5I.measurableSet_simple).inter
            hm_sub).inter (heq ▸ hm_hc.inter hdisj_m)
        rw [Measure.ae_map_iff hae_map1 hm_all]
        filter_upwards [hc_good] with c ⟨h1, h2, h3⟩
        obtain ⟨hr, hj, hs, hh, hsub, hd⟩ := hpt_good c h1 h2 h3
        exact ⟨by rw [hr, hj], hs, hh, hsub, hd⟩
    -- Prove `Given F₁' Prod.fst Prod.snd (fun M₁ => (bufferedWalks k .right ((p₁ U_L).wall .right) M₁).map Prod.fst)`!
    have hM_good_1 : ∀ᵐ M ∂κ_M1 U_L,
        jR (rR M) = M ∧ (rR M).Simple ∧ halfChord (rR M) ∧ Disjoint (rR M).realTrace Side.right.ray ∧
        M = (rR M).map (q₁ U_L).chart := by
      rw [hκU, inChart]
      have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
        (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
          ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
            (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
      have hm_disjR : MeasurableSet {c : Curve | Disjoint c.realTrace Side.right.ray} := by
        have he : {c : Curve | Disjoint c.realTrace Side.right.ray} = {c | Disjoint c.trace Side.right.physicalRay} := by
          ext c; simp only [mem_setOf_eq, Set.disjoint_left]
          exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
        rw [he]; exact measurableSet_disjoint_ray .right
      have hm_set : MeasurableSet {M : Curve | jR (rR M) = M ∧ (rR M).Simple ∧ halfChord (rR M) ∧
          Disjoint (rR M).realTrace Side.right.ray} :=
        (measurableSet_eq_fun (hjR_m.comp hrR_m) measurable_id).inter
          (hrR_m (N4_5I.measurableSet_simple.inter (hm_hc.inter hm_disjR)))
      have hae_basic : ∀ᵐ M ∂((p₁ U_L).ordinaryLaw k).map (fun c => c.map (q₁ U_L).chart),
          jR (rR M) = M ∧ (rR M).Simple ∧ halfChord (rR M) ∧ Disjoint (rR M).realTrace Side.right.ray := by
        rw [Measure.ae_map_iff hae_q1 hm_set]
        filter_upwards [hmid₁] with c ⟨hch, hcs, hav⟩
        have hrc : rR (c.map (q₁ U_L).chart) = c :=
          readRight_eq hUL_spec (map_ends_and_openTrace hK hch.2.2 hq1_pc hq1_pi hcs).1 ⟨hch.1, hch.2.1, hch.2.2, rfl⟩
        have hjc : jR c = c.map (q₁ U_L).chart := N3_2.joinRight_eq hUL_spec hch
        rw [hrc]
        exact ⟨hjc, hcs, hch, disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .right hp₁_reqR) hx ⟨x, hxr, rfl⟩⟩
      filter_upwards [hae_basic] with M ⟨hjr, hs, hh, hf⟩
      exact ⟨hjr, hs, hh, hf, (N3_2.joinRight_eq hUL_spec hh).symm.trans hjr |>.symm⟩
    have hG_F1' : Given F₁' Prod.fst Prod.snd (fun M₁ => (bufferedWalks k .right ((p₁ U_L).wall .right) M₁).map Prod.fst) := by
      have hK_aem : AEMeasurable (fun M₁ => (bufferedWalks k .right ((p₁ U_L).wall .right) M₁).map Prod.fst) (F₁'.map Prod.fst) := by
        refine ((measurable_upWalkCode hk.1 .right hsamp).comp (measurable_const (a := (p₁ U_L).wall .right) |>.prodMk measurable_id)).aemeasurable.congr ?_
        rw [hF1'_fst]
        filter_upwards [hmid₁] with M₁ ⟨hM₁h, hM₁s, hav⟩
        exact upWalkCode_eq hk (hp₁_v.1 .right) h73 hM₁s hM₁h
          (disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .right hp₁_reqR) hx ⟨x, hxr, rfl⟩)
      have hK_prob : ∀ᵐ M₁ ∂F₁'.map Prod.fst, IsProbabilityMeasure ((bufferedWalks k .right ((p₁ U_L).wall .right) M₁).map Prod.fst) := by
        rw [hF1'_fst]
        filter_upwards [hmid₁] with M₁ ⟨hM₁h, hM₁s, hav⟩
        have hM₁f : Disjoint M₁.realTrace Side.right.ray :=
          disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 .right hp₁_reqR) hx ⟨x, hxr, rfl⟩
        haveI := (bufferedWalks_characterization hk (hp₁_v.1 .right) h73 hM₁s hM₁h hM₁f).1
        exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
      refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, hK_aem, hK_prob, fun S B hS hB => ?_⟩
      have hE_m : MeasurableSet {mu : Curve × Curve | rR mu.1 ∈ S ∧ rR mu.2 ∈ B} :=
        ((hrR_m.comp measurable_fst) hS).inter ((hrR_m.comp measurable_snd) hB)
      have h1 : F₁' {q | q.1 ∈ S ∧ q.2 ∈ B} = F₁ U_L {mu | rR mu.1 ∈ S ∧ rR mu.2 ∈ B} := by
        rw [Measure.map_apply ((hrR_m.comp measurable_fst).prodMk (hrR_m.comp measurable_snd))
          ((measurable_fst hS).inter (measurable_snd hB))]
        rfl
      rw [h1, Measure.compProd_apply hE_m]
      have h2 : ∫⁻ M, K₂ (M, U_L) (Prod.mk M ⁻¹' {mu | rR mu.1 ∈ S ∧ rR mu.2 ∈ B}) ∂κ_M1 U_L =
          ∫⁻ M in rR ⁻¹' S, (bufferedWalks k .right ((p₁ U_L).wall .right) (rR M)).map Prod.fst B ∂κ_M1 U_L := by
        rw [← lintegral_indicator (hrR_m hS)]
        refine lintegral_congr_ae ?_
        filter_upwards [hM_good_1] with M ⟨-, hs, hh, hf, hMeq⟩
        by_cases hMS : rR M ∈ S
        · rw [indicator_of_mem hMS]
          have hsec : Prod.mk M ⁻¹' {mu : Curve × Curve | rR mu.1 ∈ S ∧ rR mu.2 ∈ B} = rR ⁻¹' B := by
            ext U_R; simp [hMS]
          rw [hsec, ← Measure.map_apply hrR_m hB]
          have := (hup_R_push (rR M) hs hh hf).1
          rwa [← hMeq] at this
        · rw [indicator_of_notMem hMS]
          have hemp : Prod.mk M ⁻¹' {mu : Curve × Curve | rR mu.1 ∈ S ∧ rR mu.2 ∈ B} = ∅ := by
            ext U_R; simp [hMS]
          rw [hemp, measure_empty]
      rw [h2]
      have hF1'_fst_eq : F₁'.map Prod.fst = (κ_M1 U_L).map rR := by
        rw [Measure.map_map measurable_fst ((hrR_m.comp measurable_fst).prodMk (hrR_m.comp measurable_snd))]
        change (F₁ U_L).map (rR ∘ Prod.fst) = _
        rw [← Measure.map_map hrR_m measurable_fst, hF1_fst, hκU]
      have hKa := (Measure.measurable_coe hB).comp_aemeasurable hK_aem
      rw [← setLIntegral_map_aem hS (hF1'_fst_eq ▸ hKa) hrR_m.aemeasurable, ← hF1'_fst_eq,
        setLIntegral_map_aem hS hKa measurable_fst.aemeasurable]
      rfl
    -- Apply `hup` to `(p₁ U_L, .right)` on `F₁'`!!
    obtain ⟨hUR'_ae, hG_UR'⟩ := hup (p₁ U_L) .right hp₁_v hp₁_end hp₁_reqR F₁' hF1'_P hF1'_fst hG_F1'
    -- Push `hG_UR'` back to `F₁ U_L` via `given_of_map_prod_bij`!
    have hinv_F1 : ∀ᵐ mu ∂F₁ U_L, jR (rR mu.1) = mu.1 ∧ jR (rR mu.2) = mu.2 ∧
        mu.2.Simple ∧ halfChord mu.2 ∧ mu.2.trace ⊆ closure (onSphere (q₁ U_L).dom) ∧
        Disjoint U_L.openTrace mu.2.openTrace := by
      have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
        (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
          ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
            (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
      have hm_sub : MeasurableSet {c : Curve | c.trace ⊆ closure (onSphere (q₁ U_L).dom)} :=
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
      have heq_d : {c : Curve | halfChord c ∧ Disjoint U_L.openTrace c.openTrace} =
          {c : Curve | halfChord c ∧ Disjoint c.trace U_L.openTrace} := by
        ext c; constructor
        · rintro ⟨hch, hd⟩
          refine ⟨hch, disjoint_left.2 fun x hxc hxUL => ?_⟩
          rw [trace_eq_ends_union_openTrace, hch.1, hch.2.1] at hxc
          rcases hxc with (rfl | rfl) | ho
          · obtain ⟨t, ht, htr⟩ := hxUL
            have h0 := N7_1C.injective_rep hULs (show U_L.rep t = U_L.rep 0 by rw [N7_1C.rep_zero]; exact htr.trans hULh.1.symm)
            exact (ne_of_gt ht.1) (congrArg Subtype.val h0)
          · obtain ⟨t, ht, htr⟩ := hxUL
            have h1 := N7_1C.injective_rep hULs (show U_L.rep t = U_L.rep 1 by rw [N7_1C.rep_one]; exact htr.trans hULh.2.1.symm)
            exact (ne_of_lt ht.2) (congrArg Subtype.val h1)
          · exact disjoint_left.1 hd hxUL ho
        · rintro ⟨hch, hd⟩; exact ⟨hch, disjoint_left.2 fun x hxUL hxc => disjoint_left.1 hd (openTrace_subset_trace c hxc) hxUL⟩
      have hrep : U_L.openTrace = (fun u : unitInterval => U_L.rep u) '' {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1} := by
        have hr := N17_2Chart.ofRaw_rep U_L; conv_lhs => rw [← hr]; exact N4_5B.openTrace_ofRaw (N7_1C.injective_rep hULs)
      have hdisj_m : MeasurableSet {c : Curve | Disjoint c.trace U_L.openTrace} := by
        rw [hrep]; exact (measurable_const.prodMk measurable_id) measurableSet_disjoint_trace_repOpen
      let E_ok : Set (Curve × Curve) :=
        {mu | jR (rR mu.1) = mu.1 ∧ jR (rR mu.2) = mu.2 ∧
          mu.2.Simple ∧ halfChord mu.2 ∧ mu.2.trace ⊆ closure (onSphere (q₁ U_L).dom) ∧
          Disjoint U_L.openTrace mu.2.openTrace}
      have hE_m : MeasurableSet E_ok := by
        have he : E_ok = ({mu : Curve × Curve | jR (rR mu.1) = mu.1} ∩
            {mu | jR (rR mu.2) = mu.2} ∩ {mu | mu.2.Simple} ∩
            {mu | mu.2.trace ⊆ closure (onSphere (q₁ U_L).dom)}) ∩
            {mu | halfChord mu.2 ∧ Disjoint U_L.openTrace mu.2.openTrace} := by ext mu; tauto
        rw [he]
        exact ((((measurableSet_eq_fun (hjR_m.comp hrR_m) measurable_id).preimage measurable_fst).inter
          ((measurableSet_eq_fun (hjR_m.comp hrR_m) measurable_id).preimage measurable_snd)).inter
          (N4_5I.measurableSet_simple.preimage measurable_snd) |>.inter (hm_sub.preimage measurable_snd)).inter
          ((heq_d ▸ hm_hc.inter hdisj_m).preimage measurable_snd)
      rw [ae_iff, Measure.compProd_apply hE_m.compl]
      have h0 : ∀ᵐ M ∂κ_M1 U_L, K₂ (M, U_L) (Prod.mk M ⁻¹' E_okᶜ) = 0 := by
        filter_upwards [hM_good_1] with M ⟨hjr, hs, hh, hf, hMeq⟩
        rw [← ae_iff]
        have h2 := (hup_R_push (rR M) hs hh hf).2
        rw [← hMeq] at h2
        filter_upwards [h2] with U_R ⟨h1, h2, h3, h4, h5⟩
        exact ⟨hjr, h1, h2, h3, h4, h5⟩
      have hm_sec : Measurable (fun M : Curve => K₂ (M, U_L) (Prod.mk M ⁻¹' E_okᶜ)) := by
        have heq' : (fun M : Curve => K₂ (M, U_L) (Prod.mk M ⁻¹' E_okᶜ)) =
            fun M => ∫⁻ U_R, E_okᶜ.indicator 1 (M, U_R) ∂(K₂.comap (fun M => (M, U_L)) (measurable_id.prodMk measurable_const)) M :=
          funext fun M => by
            have h1 : (fun U_R => E_okᶜ.indicator (1 : Curve × Curve → ℝ≥0∞) (M, U_R)) = (Prod.mk M ⁻¹' E_okᶜ).indicator 1 := by
              funext U_R; by_cases hm : (M, U_R) ∈ E_okᶜ <;> simp [hm]
            rw [h1, lintegral_indicator_one (measurable_prodMk_left hE_m.compl)]; rfl
        rw [heq']
        exact (measurable_const.indicator hE_m.compl).lintegral_kernel_prod_right
      exact (lintegral_eq_zero_iff' hm_sec.aemeasurable).2 h0
    -- Assemble `(∀ᵐ U_R ∂(F₁ U_L).map Prod.snd, ...)` and `Given (F₁ U_L) Prod.snd Prod.fst (fun U_R => K_M2 (U_L, U_R))`!
    have hF1'_snd : F₁'.map Prod.snd = ((F₁ U_L).map Prod.snd).map rR := by
      rw [Measure.map_map measurable_snd ((hrR_m.comp measurable_fst).prodMk (hrR_m.comp measurable_snd)),
        Measure.map_map hrR_m measurable_snd]; rfl
    have hUR_geom_ae : ∀ᵐ U_R ∂(F₁ U_L).map Prod.snd,
        U_R.Simple ∧ halfChord U_R ∧ U_R.trace ⊆ closure (onSphere (q₁ U_L).dom) ∧
        Disjoint U_L.openTrace U_R.openTrace := by
      have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
        (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
          ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
            (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
      have hm_sub : MeasurableSet {c : Curve | c.trace ⊆ closure (onSphere (q₁ U_L).dom)} :=
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
      have heq_d : {c : Curve | halfChord c ∧ Disjoint U_L.openTrace c.openTrace} =
          {c : Curve | halfChord c ∧ Disjoint c.trace U_L.openTrace} := by
        ext c; constructor
        · rintro ⟨hch, hd⟩
          refine ⟨hch, disjoint_left.2 fun x hxc hxUL => ?_⟩
          rw [trace_eq_ends_union_openTrace, hch.1, hch.2.1] at hxc
          rcases hxc with (rfl | rfl) | ho
          · obtain ⟨t, ht, htr⟩ := hxUL
            have h0 := N7_1C.injective_rep hULs (show U_L.rep t = U_L.rep 0 by rw [N7_1C.rep_zero]; exact htr.trans hULh.1.symm)
            exact (ne_of_gt ht.1) (congrArg Subtype.val h0)
          · obtain ⟨t, ht, htr⟩ := hxUL
            have h1 := N7_1C.injective_rep hULs (show U_L.rep t = U_L.rep 1 by rw [N7_1C.rep_one]; exact htr.trans hULh.2.1.symm)
            exact (ne_of_lt ht.2) (congrArg Subtype.val h1)
          · exact disjoint_left.1 hd hxUL ho
        · rintro ⟨hch, hd⟩; exact ⟨hch, disjoint_left.2 fun x hxUL hxc => disjoint_left.1 hd (openTrace_subset_trace c hxc) hxUL⟩
      have hrep : U_L.openTrace = (fun u : unitInterval => U_L.rep u) '' {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1} := by
        have hr := N17_2Chart.ofRaw_rep U_L; conv_lhs => rw [← hr]; exact N4_5B.openTrace_ofRaw (N7_1C.injective_rep hULs)
      have hdisj_m : MeasurableSet {c : Curve | Disjoint c.trace U_L.openTrace} := by
        rw [hrep]; exact (measurable_const.prodMk measurable_id) measurableSet_disjoint_trace_repOpen
      have hm_set : MeasurableSet {U_R : Curve | U_R.Simple ∧ halfChord U_R ∧
          U_R.trace ⊆ closure (onSphere (q₁ U_L).dom) ∧ Disjoint U_L.openTrace U_R.openTrace} := by
        have he : {U_R : Curve | U_R.Simple ∧ halfChord U_R ∧ U_R.trace ⊆ closure (onSphere (q₁ U_L).dom) ∧
            Disjoint U_L.openTrace U_R.openTrace} =
            ({U_R | U_R.Simple} ∩ {U_R | U_R.trace ⊆ closure (onSphere (q₁ U_L).dom)}) ∩
            {U_R | halfChord U_R ∧ Disjoint U_L.openTrace U_R.openTrace} := by ext c; tauto
        rw [he]; exact (N4_5I.measurableSet_simple.inter hm_sub).inter (heq_d ▸ hm_hc.inter hdisj_m)
      rw [Measure.ae_map_iff measurable_snd.aemeasurable hm_set]
      exact hinv_F1.mono fun _ h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    have hUR_props : ∀ᵐ U_R ∂(F₁ U_L).map Prod.snd,
        (p₂ (U_L, U_R)).valid ∧ (p₂ (U_L, U_R)).one = none ∧ (p₂ (U_L, U_R)).endsOK ∧
        (∀ s : Side, ((p₂ (U_L, U_R)).wall s).bottom = 0 ∧ ((p₂ (U_L, U_R)).wall s).top = 0 ∧
          ∀ x : ℝ, 0 ≤ x → ((p₂ (U_L, U_R)).wall s).val x ≤ 0) ∧
        ((∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) →
          ∀ s : Side, ∀ x : ℝ, 0 ≤ x → ((p₂ (U_L, U_R)).wall s).val x = 0) ∧
        U_L.Simple ∧ halfChord U_L ∧ Disjoint U_L.realTrace Side.right.ray ∧
        U_R.Simple ∧ halfChord U_R ∧ U_R.trace ⊆ closure (onSphere (q₁ U_L).dom) ∧
        Disjoint U_L.openTrace U_R.openTrace := by
      filter_upwards [ae_of_ae_map hrR_m.aemeasurable (hF1'_snd ▸ hUR'_ae), hUR_geom_ae] with U_R
        ⟨hUR's, hUR'h, hUR'f, hu2v, hu2b, hu2t, hu2np, hu2z⟩ ⟨hURs, hURh, hURsub, hUdisj⟩
      obtain ⟨-, hq2, hq2_side, -, -, -, -, -, -⟩ := incident_side_of_free hUR's hUR'h hUR'f
      have hp₂_v : (p₂ (U_L, U_R)).valid := Profile.afterUp_valid hp₁_v hu2v hUR's hUR'h hUR'f hq2 hq2_side
      have hp₂_one : (p₂ (U_L, U_R)).one = none := by simp [p₂, Profile.afterUp, hp₁_one]
      have hp₂_end : (p₂ (U_L, U_R)).endsOK := Profile.afterUp_endsOK hp₁_end hu2b hu2t
      have hwallL_eq : (p₂ (U_L, U_R)).wall .left = (physRemaining .left (p.wall .left) U_L).inSide (q₂ (U_L, U_R)) := by
        simp [p₂, p₁, Profile.afterUp]
      have hwallL_props := inSide_valid_and_val hu1v hUR's hUR'h hUR'f
      have hwall_all : ∀ s : Side, ((p₂ (U_L, U_R)).wall s).bottom = 0 ∧ ((p₂ (U_L, U_R)).wall s).top = 0 ∧
          ∀ x : ℝ, 0 ≤ x → ((p₂ (U_L, U_R)).wall s).val x ≤ 0 := fun s => by
        cases s with
        | left =>
          rw [hwallL_eq]
          refine ⟨by simpa [Wall.inSide] using hu1b, by simpa [Wall.inSide, Wall.top, List.map_map] using hu1t, fun x hx => ?_⟩
          rcases eq_or_lt_of_le hx with rfl | hxpos
          · rw [Wall.val_zero]; simpa [Wall.inSide] using hu1b.le
          · rw [hwallL_props.2 x hxpos]; exact hu1np _ (abs_nonneg _)
        | right =>
          exact ⟨by simpa [p₂, Profile.afterUp] using hu2b, by simpa [p₂, Profile.afterUp] using hu2t,
            fun x hx => by simpa [p₂, Profile.afterUp] using hu2np x hx⟩
      have hwall_zero : (∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) →
          ∀ s : Side, ∀ x : ℝ, 0 ≤ x → ((p₂ (U_L, U_R)).wall s).val x = 0 := fun hnn s x hx => by
        have hp1_nnR : ∀ y : ℝ, 0 ≤ y → 0 ≤ ((p₁ U_L).wall .right).val y := fun y hy => by
          have hp1w : (p₁ U_L).wall .right = (p.wall .right).inSide (q₁ U_L) := by simp [p₁, Profile.afterUp]
          rw [hp1w]
          rcases eq_or_lt_of_le hy with rfl | hypos
          · rw [Wall.val_zero]; simpa [Wall.inSide, Wall.val_zero] using hnn .right 0 le_rfl
          · rw [(inSide_valid_and_val huR hULs hULh hULf).2 y hypos]; exact hnn .right _ (abs_nonneg _)
        cases s with
        | left =>
          rw [hwallL_eq]
          rcases eq_or_lt_of_le hx with rfl | hxpos
          · rw [Wall.val_zero]; simpa [Wall.inSide] using hu1b
          · rw [hwallL_props.2 x hxpos]; exact hu1z (hnn .left) _ (abs_nonneg _)
        | right =>
          simpa [p₂, Profile.afterUp] using hu2z hp1_nnR x hx
      exact ⟨hp₂_v, hp₂_one, hp₂_end, hwall_all, hwall_zero, hULs, hULh, hULf, hURs, hURh, hURsub, hUdisj⟩
    have hG_back := given_of_map_prod_bij hrR_m hjR_m hrR_m hjR_m
      (hinv_F1.mono fun _ h => h.1) (hinv_F1.mono fun _ h => h.2.1) hG_UR'
    refine ⟨hUR_props, N20_0.given_kernel_congr hG_back ?_⟩
    filter_upwards [ae_of_ae_map hrR_m.aemeasurable (hF1'_snd ▸ hUR'_ae), hUR_props] with U_R
      ⟨hUR's, hUR'h, hUR'f, hu2v, hu2b, hu2t, -, -⟩ ⟨hp₂_v, -, hp₂_end, -⟩
    -- Push `inChart (q₂ (U_L, U_R)).chart ((p₂ (U_L, U_R)).ordinaryLaw k)` through `jR` = `inChart (q₁ ∘ q₂) ((p₂ (U_L, U_R)).ordinaryLaw k)`!
    obtain ⟨hUR'_spec, hq2, -, -, -, -, -, -, -⟩ := incident_side_of_free hUR's hUR'h hUR'f
    have hq2_pc := hq2.2.2.2.2.1.1.1.2
    have hq2_pi := hq2.2.2.2.2.1.2
    have hq2_maps : MapsTo (q₂ (U_L, U_R)).chart (closure half) (closure half) := fun z hz =>
      (closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1)
        (N6_6Branch.closed_image hq2 ▸ mem_image_of_mem _ hz)
    obtain ⟨-, -, -, -, hmid₂⟩ := ordinaryLaw_of_n7_2 hp₂_end (h72 (p₂ (U_L, U_R)) hp₂_v)
    have hch2_eq : ∀ z : N42_1ChartRead.K, wallChart .left (U_R' (U_L, U_R)) z = (q₂ (U_L, U_R)).chart z := fun z => by
      have := N3_2.wallChart_spec hUR'_spec z.2; rwa [N3_2.fill_at _ z.2] at this
    have hae_q2 : AEMeasurable (fun c : Curve => c.map (q₂ (U_L, U_R)).chart) ((p₂ (U_L, U_R)).ordinaryLaw k) :=
      (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := wallChart .left (U_R' (U_L, U_R))) |>.prodMk measurable_id)).aemeasurable.congr
        (hmid₂.mono fun c hc => N42_1RecordOperations.mapCurve_eq hq2_pc hch2_eq hc.1.2.2)
    change (inChart (q₂ (U_L, U_R)).chart ((p₂ (U_L, U_R)).ordinaryLaw k)).map jR =
      inChart ((q₁ U_L).chart ∘ (q₂ (U_L, U_R)).chart) ((p₂ (U_L, U_R)).ordinaryLaw k)
    rw [inChart, inChart, AEMeasurable.map_map_of_aemeasurable hjR_m.aemeasurable hae_q2]
    refine Measure.map_congr ?_
    filter_upwards [hmid₂] with c ⟨hch, hcs, -⟩
    have hq2_sc : StripChart (q₂ (U_L, U_R)).chart (onSphere (q₂ (U_L, U_R)).dom) (pt 0) pole := by
      obtain ⟨-, -, -, hq2_f, hq2_l, -, -, -, -⟩ := incident_side_of_free hUR's hUR'h hUR'f
      have := hq2.2.2.2.2.1; rwa [hq2_f, hq2_l, hUR'h.1, hUR'h.2.1] at this
    obtain ⟨-, hst, hfn, -⟩ := map_ends_and_openTrace hK hch.2.2 hq2_pc hq2_pi hcs
    have hcm_hc : halfChord (c.map (q₂ (U_L, U_R)).chart) :=
      ⟨by rw [hst, hch.1, hq2_sc.1.2.1], by rw [hfn, hch.2.1, hq2_sc.1.2.2], by
        rw [N17_2Chart.map_eq hK hch.2.2 hq2_pc, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact hq2_maps (hch.2.2 (N17_2Chart.rep_mem_trace _ t))⟩
    change N3_2.joinRight (U_L, c.map (q₂ (U_L, U_R)).chart) = c.map ((q₁ U_L).chart ∘ (q₂ (U_L, U_R)).chart)
    rw [N3_2.joinRight_eq hUL_spec hcm_hc, N17_2Chart.map_map hK hK hch.2.2 hq2_pc hq2_maps hq1_pc]
  -- Step 4: Integrate `hfib_step2` over `U_L` using `given_of_disintegrate_snd`!
  -- First prove `AEMeasurable K_M2 (μ.map Prod.snd)` and `∀ᵐ uu, IsProbabilityMeasure (K_M2 uu)` + `∀ᵐ uu, props uu`!
  have hdis_swap : μ.map Prod.snd = (μ.map (Prod.fst ∘ Prod.snd)) ⊗ₘ
      ⟨fun U_L => (F₁ U_L).map Prod.snd,
        (Measure.measurable_map _ measurable_snd).comp
          (by
            have hF1_m : Measurable F₁ := by
              refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
              have heq : (fun U_L : Curve => F₁ U_L B) =
                  fun U_L => ∫⁻ M, K₂ (M, U_L) (Prod.mk M ⁻¹' B) ∂κ_M1 U_L := funext fun U_L => Measure.compProd_apply hB
              rw [heq]
              have hinner : Measurable (fun UM : Curve × Curve => K₂ (UM.2, UM.1) (Prod.mk UM.2 ⁻¹' B)) := by
                let K₂' : Kernel (Curve × Curve) Curve := K₂.comap Prod.swap measurable_swap
                have hB' : MeasurableSet {q : (Curve × Curve) × Curve | (q.1.2, q.2) ∈ B} :=
                  ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hB
                have heq' : (fun UM : Curve × Curve => K₂ (UM.2, UM.1) (Prod.mk UM.2 ⁻¹' B)) =
                    fun UM => ∫⁻ U_R, ({q : (Curve × Curve) × Curve | (q.1.2, q.2) ∈ B}).indicator 1 (UM, U_R) ∂K₂' UM :=
                  funext fun UM => by
                    have h1 : (fun U_R => ({q : (Curve × Curve) × Curve | (q.1.2, q.2) ∈ B}).indicator (1 : (Curve × Curve) × Curve → ℝ≥0∞) (UM, U_R)) =
                        (Prod.mk UM.2 ⁻¹' B).indicator 1 := by
                      funext U_R; by_cases hm : (UM.2, U_R) ∈ B <;> simp [hm]
                    rw [h1, lintegral_indicator_one (measurable_prodMk_left hB)]; rfl
                rw [heq']; exact (measurable_const.indicator hB').lintegral_kernel_prod_right
              exact hinner.lintegral_kernel_prod_right
            exact hF1_m)⟩ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply measurable_snd (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have h1 := hG_fib1.2.2.2.2 A (univ ×ˢ B) hA (MeasurableSet.univ.prod hB)
    have hset : Prod.snd ⁻¹' (A ×ˢ B) = {z : Curve × (Curve × Curve) | (Prod.fst ∘ Prod.snd) z ∈ A ∧ (z.1, z.2.2) ∈ univ ×ˢ B} := by
      ext z; simp
    rw [hset, h1]
    have hm_B : Measurable (fun U_L : Curve => F₁ U_L (univ ×ˢ B)) := by
      have heq : (fun U_L : Curve => F₁ U_L (univ ×ˢ B)) = fun U_L => ∫⁻ M, K₂ (M, U_L) B ∂κ_M1 U_L := funext fun U_L => by
        rw [Measure.compProd_apply_prod MeasurableSet.univ hB, setLIntegral_univ]
      rw [heq]
      exact ((Measure.measurable_coe hB).comp (K₂.measurable.comp measurable_swap)).lintegral_kernel_prod_right
    rw [← setLIntegral_map_aem hA hm_B.aemeasurable (measurable_fst.comp measurable_snd).aemeasurable]
    refine setLIntegral_congr_fun hA fun U_L _ => ?_
    rw [Measure.map_apply measurable_snd hB]; rfl
  -- Construct the measurable full-measure set `E_uu` and measurable code `K_M2_code` so
  -- `Measure.ae_compProd_iff` upgrades `hfib_step2` to `μ.map Prod.snd` and `given_of_disintegrate_snd` finishes!
  let u1C : Curve → Wall := fun U_L => remCode .left (p.wall .left, U_L)
  let uL2C : Curve × Curve → Wall := fun uu => inSideCode .left (u1C uu.1, readRight uu)
  let uR1C : Curve → Wall := fun U_L => inSideCode .right (p.wall .right, U_L)
  let uR2C : Curve × Curve → Wall := fun uu => remCode .right (uR1C uu.1, readRight uu)
  have hu1C_m : Measurable u1C := (measurable_remCode .left).comp (measurable_const.prodMk measurable_id)
  have huL2C_m : Measurable uL2C := (measurable_inSideCode .left).comp ((hu1C_m.comp measurable_fst).prodMk measurable_readRight)
  have huR1C_m : Measurable uR1C := (measurable_inSideCode .right).comp (measurable_const.prodMk measurable_id)
  have huR2C_m : Measurable uR2C := (measurable_remCode .right).comp ((huR1C_m.comp measurable_fst).prodMk measurable_readRight)
  have hm_val_re : Measurable (fun p : Sph => (value p).re) := by
    refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
    · have : ({pole} : Set Sph).domRestrict (fun p : Sph => (value p).re) = fun _ => (value pole).re := by
        funext ⟨p, hp⟩; simp at hp; subst hp; rfl
      rw [this]; exact measurable_const
    · have hcont : ContinuousOn (fun p : Sph => (value p).re) ({pole} : Set Sph)ᶜ := fun p hp => by
        rw [← N17_2Chart.pt_value hp]
        exact (Complex.continuous_re.continuousAt.comp (SphereRiemann.continuousAt_value _)).continuousWithinAt
      exact (continuousOn_iff_continuous_restrict.1 hcont).measurable
  have hm_val_im : Measurable (fun p : Sph => (value p).im) := by
    refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
    · have : ({pole} : Set Sph).domRestrict (fun p : Sph => (value p).im) = fun _ => (value pole).im := by
        funext ⟨p, hp⟩; simp at hp; subst hp; rfl
      rw [this]; exact measurable_const
    · have hcont : ContinuousOn (fun p : Sph => (value p).im) ({pole} : Set Sph)ᶜ := fun p hp => by
        rw [← N17_2Chart.pt_value hp]
        exact (Complex.continuous_im.continuousAt.comp (SphereRiemann.continuousAt_value _)).continuousWithinAt
      exact (continuousOn_iff_continuous_restrict.1 hcont).measurable
  have hm_wall_val_joint : Measurable (fun wr : Wall × ℝ => wr.1.val wr.2) := by
    have hsum : Measurable (fun wr : Wall × ℝ => ∑ i : wr.1.Idx, if wr.1.pos i ≤ wr.2 then wr.1.diff i else 0) := by
      refine measurable_of_measurable_union_cover (fun n : ℕ => {wr : Wall × ℝ | wr.1.steps.length = n})
        (fun n => (N42_1ListCode.measurable_length.comp (measurable_wall_steps.comp measurable_fst)) (MeasurableSet.singleton n))
        (by ext wr; simp) fun n => ?_
      have heq : ({wr : Wall × ℝ | wr.1.steps.length = n}).restrict (fun wr => ∑ i : wr.1.Idx, if wr.1.pos i ≤ wr.2 then wr.1.diff i else 0) =
          ({wr : Wall × ℝ | wr.1.steps.length = n}).restrict (fun wr =>
            ∑ i : Fin n, if (wr.1.steps.getD i.1 (0, 0)).1 ≤ wr.2 then (wr.1.steps.getD i.1 (0, 0)).2 else 0) := by
        funext ⟨⟨w, r⟩, hlen⟩; simp only [restrict_apply, mem_setOf_eq] at hlen ⊢; subst hlen
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Wall.pos, Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2]
      rw [heq]
      refine (Finset.measurable_sum Finset.univ fun i _ => ?_).restrict
      have hm_i := (N42_1ListCode.measurable_getD (0, 0) i.1).comp (measurable_wall_steps.comp measurable_fst)
      exact Measurable.ite (measurableSet_le (measurable_fst.comp hm_i) measurable_snd) (measurable_snd.comp hm_i) measurable_const
    exact (measurable_wall_bottom.comp measurable_fst).add hsum
  have hm_exp_joint : ∀ s : Side, Measurable (fun q : (Wall × Curve) × ℝ => exposedCode s q.1 q.2) := fun s => by
    have hm_eval : Measurable (fun q : (Wall × Curve) × ℝ =>
        wallChart s.opp q.1.2 ⟨realPt (s.sign * q.2), N9_8.realPt_mem_closure_half _⟩) := by
      have hpt : Measurable (fun r : ℝ => (⟨realPt (s.sign * r), N9_8.realPt_mem_closure_half _⟩ : N42_1ChartRead.K)) :=
        ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).subtype_mk _).measurable
      exact continuous_eval.measurable.comp
        (((measurable_wallChart s.opp).comp (measurable_snd.comp measurable_fst)).prodMk (hpt.comp measurable_snd))
    have hm_orig : MeasurableSet {q : (Wall × Curve) × ℝ | origCode s q.1.2 q.2} := by
      have heq : {q : (Wall × Curve) × ℝ | origCode s q.1.2 q.2} =
          ⋃ m : ℕ, ⋂ q : ℚ,
            {x : (Wall × Curve) × ℝ | |x.2 - (q : ℝ)| < 1 / ((m : ℝ) + 1)}ᶜ ∪
            {x : (Wall × Curve) × ℝ | 0 < (q : ℝ)}ᶜ ∪
            {x : (Wall × Curve) × ℝ |
              let p := wallChart s.opp x.1.2 ⟨realPt (s.sign * (q : ℝ)), N9_8.realPt_mem_closure_half _⟩
              p ≠ pole ∧ (value p).im = 0 ∧ 0 < s.sign * (value p).re} := by
        ext x; simp only [origCode, mem_setOf_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff]; tauto
      rw [heq]
      refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => ?_
      have h1 := measurableSet_lt (continuous_abs.measurable.comp (measurable_snd.sub measurable_const)) measurable_const
      have h2 : MeasurableSet {x : (Wall × Curve) × ℝ | (0 : ℝ) < (q : ℝ)} := MeasurableSet.const _
      have hm_pq := hm_eval.comp (measurable_fst.prodMk measurable_const)
      have h3 := ((hm_pq (MeasurableSet.singleton pole)).compl).inter
        (((hm_val_im.comp hm_pq) (MeasurableSet.singleton 0)).inter
          ((measurable_const.mul (hm_val_re.comp hm_pq)) measurableSet_Ioi))
      exact (h1.compl.union h2.compl).union h3
    unfold exposedCode
    exact Measurable.ite hm_orig
      (hm_wall_val_joint.comp ((measurable_fst.comp measurable_fst).prodMk
        (continuous_abs.measurable.comp (hm_val_re.comp hm_eval))))
      measurable_const
  let errRem : Side → Wall × Curve → ℝ≥0∞ := fun s uc =>
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |(remCode s uc).val r - exposedCode s uc r| ∂volume
  have herrRem_m : ∀ s : Side, Measurable (errRem s) := fun s =>
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((hm_wall_val_joint.comp (((measurable_remCode s).comp measurable_fst).prodMk measurable_snd)).sub
        (hm_exp_joint s)))).lintegral_prod_right'
  have hm_wall_ok : MeasurableSet {w : Wall | w.valid ∧ (∀ i, w.diff i ≠ 0) ∧ w.bottom = 0 ∧ w.top = 0 ∧
      (∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q ≤ 0) ∧
      ((∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) → ∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q = 0)} := by
    have hm_v : MeasurableSet {w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0} := by
      have he : {w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0} =
          ⋃ n : ℕ, {w | w.steps.length = n} ∩
            (⋂ i : Fin n, {w | 0 < (w.steps.getD i.1 (0, 0)).1 ∧ (w.steps.getD i.1 (0, 0)).2 ≠ 0}) ∩
            (⋂ i : Fin n, ⋂ j : Fin n, {w | i.1 < j.1 → (w.steps.getD i.1 (0, 0)).1 < (w.steps.getD j.1 (0, 0)).1}) := by
        ext w; simp only [Wall.valid, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter]
        constructor
        · rintro ⟨⟨hsm, hpos⟩, hdne⟩
          refine ⟨w.steps.length, ⟨rfl, fun i => ⟨?_, ?_⟩⟩, fun i j hij => ?_⟩
          · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using hpos i
          · simpa [Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using hdne i
          · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2, j.2] using hsm hij
        · rintro ⟨n, ⟨rfl, h1⟩, hsm⟩
          refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i => ?_⟩
          · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2, j.2] using hsm i j hij
          · simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using (h1 i).1
          · simpa [Wall.diff, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.2] using (h1 i).2
      rw [he]
      refine MeasurableSet.iUnion fun n => ?_
      have hlen := (N42_1ListCode.measurable_length.comp measurable_wall_steps) (MeasurableSet.singleton n)
      have h1 := MeasurableSet.iInter fun i : Fin n =>
        (measurableSet_lt measurable_const (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps))).inter
          (((measurable_snd.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps)) (MeasurableSet.singleton 0)).compl)
      have h2 := MeasurableSet.iInter fun i : Fin n => MeasurableSet.iInter fun j : Fin n => by
        by_cases hij : i.1 < j.1
        · simp only [hij, true_implies]
          exact measurableSet_lt
            (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_wall_steps))
            (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp measurable_wall_steps))
        · simp only [hij, false_implies]; exact MeasurableSet.univ
      exact (hlen.inter h1).inter h2
    have hm_q : ∀ q : ℚ, Measurable (fun w : Wall => w.val q) := fun q =>
      hm_wall_val_joint.comp (measurable_id.prodMk measurable_const)
    have he : {w : Wall | w.valid ∧ (∀ i, w.diff i ≠ 0) ∧ w.bottom = 0 ∧ w.top = 0 ∧
        (∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q ≤ 0) ∧
        ((∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) → ∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q = 0)} =
        {w | w.valid ∧ ∀ i, w.diff i ≠ 0} ∩ {w | w.bottom = 0} ∩ {w | w.top = 0} ∩
        (⋂ q : ℚ, {w | 0 ≤ (q : ℝ) → w.val q ≤ 0}) ∩
        {w | (∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) → ∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q = 0} := by
      ext w; simp [and_assoc]
    rw [he]
    refine (((hm_v.inter (measurable_wall_bottom (MeasurableSet.singleton 0))).inter
      (measurable_wall_top (MeasurableSet.singleton 0))).inter
      (MeasurableSet.iInter fun q : ℚ => by
        by_cases hq : 0 ≤ (q : ℝ)
        · simp only [hq, true_implies]; exact (hm_q q) measurableSet_Iic
        · simp only [hq, false_implies]; exact MeasurableSet.univ)).inter ?_
    by_cases hnn : ∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x
    · simp only [hnn, true_implies]
      exact MeasurableSet.iInter fun q : ℚ => by
        by_cases hq : 0 ≤ (q : ℝ)
        · simp only [hq, true_implies]; exact (hm_q q) (MeasurableSet.singleton 0)
        · simp only [hq, false_implies]; exact MeasurableSet.univ
    · simp only [hnn, false_implies]; exact MeasurableSet.univ
  have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
    (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
      ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
  have hm_disj_ray : ∀ s : Side, MeasurableSet {c : Curve | Disjoint c.realTrace s.ray} := fun s => by
    have he : {c : Curve | Disjoint c.realTrace s.ray} = {c | Disjoint c.trace s.physicalRay} := by
      ext c; simp only [mem_setOf_eq, Set.disjoint_left]
      exact ⟨fun h _ hc ⟨x, hx, rfl⟩ => h hc hx, fun h x hx hxr => h hx ⟨x, hxr, rfl⟩⟩
    rw [he]; exact measurableSet_disjoint_ray s
  let E_uu : Set (Curve × Curve) :=
    {uu | uu.1.Simple ∧ halfChord uu.1 ∧ Disjoint uu.1.realTrace Side.right.ray ∧
      uu.2.Simple ∧ halfChord uu.2 ∧
      N3_2.joinRight (uu.1, readRight uu) = uu.2 ∧
      (readRight uu).Simple ∧ halfChord (readRight uu) ∧ Disjoint (readRight uu).realTrace Side.left.ray ∧
      u1C uu.1 ∈ {w : Wall | w.valid ∧ (∀ i, w.diff i ≠ 0) ∧ w.bottom = 0 ∧ w.top = 0 ∧
        (∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q ≤ 0) ∧
        ((∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) → ∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q = 0)} ∧
      errRem .left (p.wall .left, uu.1) = 0 ∧
      uR2C uu ∈ {w : Wall | w.valid ∧ (∀ i, w.diff i ≠ 0) ∧ w.bottom = 0 ∧ w.top = 0 ∧
        (∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q ≤ 0) ∧
        ((∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) → ∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q = 0)} ∧
      errRem .right (uR1C uu.1, readRight uu) = 0}
  have hEuu_m : MeasurableSet E_uu :=
    ((N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj_ray .right))).preimage measurable_fst).inter
      (((N4_5I.measurableSet_simple.inter hm_hc).preimage measurable_snd).inter
        ((measurableSet_eq_fun (N3_2.measurable_joinRight.comp (measurable_fst.prodMk measurable_readRight)) measurable_snd).inter
          (((N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj_ray .left))).preimage measurable_readRight).inter
            (((hu1C_m.comp measurable_fst) hm_wall_ok).inter
              ((((herrRem_m .left).comp (measurable_const.prodMk measurable_fst)) (MeasurableSet.singleton 0)).inter
                ((huR2C_m hm_wall_ok).inter
                  (((herrRem_m .right).comp ((huR1C_m.comp measurable_fst).prodMk measurable_readRight))
                    (MeasurableSet.singleton 0))))))))
  have hEuu_ae : ∀ᵐ uu ∂μ.map Prod.snd, uu ∈ E_uu := by
    rw [hdis_swap, Measure.ae_compProd_iff hEuu_m]
    have hUL_desc : ∀ᵐ U_L ∂μ.map (Prod.fst ∘ Prod.snd),
        U_L.Simple ∧ halfChord U_L ∧ Disjoint U_L.realTrace Side.right.ray ∧
        u1C U_L ∈ {w : Wall | w.valid ∧ (∀ i, w.diff i ≠ 0) ∧ w.bottom = 0 ∧ w.top = 0 ∧
          (∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q ≤ 0) ∧
          ((∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) → ∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q = 0)} ∧
        errRem .left (p.wall .left, U_L) = 0 := by
      let S_L : Set Curve :=
        {U_L | U_L.Simple ∧ halfChord U_L ∧ Disjoint U_L.realTrace Side.right.ray ∧
          u1C U_L ∈ {w : Wall | w.valid ∧ (∀ i, w.diff i ≠ 0) ∧ w.bottom = 0 ∧ w.top = 0 ∧
            (∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q ≤ 0) ∧
            ((∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) → ∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q = 0)} ∧
          errRem .left (p.wall .left, U_L) = 0}
      have hSL_m : MeasurableSet S_L :=
        (N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj_ray .right))).inter
          ((hu1C_m hm_wall_ok).inter (((herrRem_m .left).comp (measurable_const.prodMk measurable_id)) (MeasurableSet.singleton 0)))
      rw [← hUL_map_eq, ae_iff, Measure.map_apply measurable_snd hSL_m.compl]
      have h1 := hG_L.2.2.2.2 univ S_Lᶜ MeasurableSet.univ hSL_m.compl
      have hset : Prod.snd ⁻¹' S_Lᶜ = {q : Curve × Curve | q.1 ∈ univ ∧ q.2 ∈ S_Lᶜ} := by ext q; simp
      rw [hset, h1, setLIntegral_univ]
      have h0 : ∀ᵐ M ∂J_L.map Prod.fst, (bufferedWalks k .left (p.wall .left) M).map Prod.fst S_Lᶜ = 0 := by
        rw [hJL_fst, ← hμfst]
        filter_upwards [hM_good] with M ⟨hMs, hMh, hMfL, -⟩
        rw [Measure.map_apply measurable_fst hSL_m.compl, ← ae_iff]
        filter_upwards [(bufferedWalks_characterization hk huL h73 hMs hMh hMfL).2.2.1] with W
          ⟨hUs, hUh, hUf, hdesc, hv1, hb1, ht1, hle1, hze1⟩
        have hrc : u1C W.1 = physRemaining .left (p.wall .left) W.1 := remCode_eq_physRemaining hUs hUh hUf hdesc
        refine ⟨hUs, hUh, hUf, ⟨hrc ▸ hv1, hrc ▸ hdesc.2.1, hrc ▸ hb1, hrc ▸ ht1,
          fun q hq => hrc ▸ hle1 q hq, fun hnn q hq => hrc ▸ hze1 (hnn .left) q hq⟩, ?_⟩
        dsimp only [errRem]
        have hmf : Measurable (fun r : ℝ => ENNReal.ofReal |(u1C W.1).val r - exposedCode .left (p.wall .left, W.1) r|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            ((hm_wall_val_joint.comp (measurable_const.prodMk measurable_id)).sub
              ((hm_exp_joint .left).comp (measurable_const.prodMk measurable_id))))
        rw [lintegral_eq_zero_iff' hmf.aemeasurable, show remCode .left (p.wall .left, W.1) = physRemaining .left (p.wall .left) W.1 from hrc]
        filter_upwards [hdesc.2.2, ae_restrict_mem measurableSet_Ioi] with r hr hpos
        rw [exposedCode_eq_physExposed hUs hUh hUf hpos, hr, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact (lintegral_eq_zero_iff' ((Measure.measurable_coe hSL_m.compl).comp_aemeasurable
        (hG_L.2.2.1.comp_aemeasurable measurable_fst.aemeasurable))).2 (ae_of_ae_map measurable_fst.aemeasurable h0)
    filter_upwards [hκ1ae, hUL_desc] with U_L hκU ⟨hULs, hULh, hULf, hu1ok, herrL⟩
    have hu1_eq : u1C U_L = physRemaining .left (p.wall .left) U_L := by
      have hdesc_rC : physDescribes .left (p.wall .left) U_L (u1C U_L) := by
        refine ⟨hu1ok.1, hu1ok.2.1, ?_⟩
        have hmf : Measurable (fun r : ℝ => ENNReal.ofReal |(u1C U_L).val r - exposedCode .left (p.wall .left, U_L) r|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            ((hm_wall_val_joint.comp (measurable_const.prodMk measurable_id)).sub
              ((hm_exp_joint .left).comp (measurable_const.prodMk measurable_id))))
        filter_upwards [(lintegral_eq_zero_iff' hmf.aemeasurable).1 herrL, ae_restrict_mem measurableSet_Ioi] with r hr hpos
        have habs0 : |(u1C U_L).val r - exposedCode .left (p.wall .left, U_L) r| = 0 :=
          le_antisymm (ENNReal.ofReal_eq_zero.1 hr) (abs_nonneg _)
        rw [sub_eq_zero.1 (abs_eq_zero.1 habs0), exposedCode_eq_physExposed hULs hULh hULf hpos]
      have hdesc_eps := Classical.epsilon_spec ⟨u1C U_L, hdesc_rC⟩
      exact (wall_eq_of_ae_val hdesc_eps.1 hu1ok.1 hdesc_eps.2.1 hu1ok.2.1
        (hdesc_eps.2.2.and hdesc_rC.2.2 |>.mono fun _ ⟨h1, h2⟩ => h1.trans h2.symm)).symm
    have huR1_eq : uR1C U_L = (p.wall .right).inSide (q₁ U_L) := inSideCode_eq huR hULs hULh hULf
    obtain ⟨hUL_spec, hq1, hq1_side, hq1_f, hq1_l, -, -, hq1_base, -⟩ := incident_side_of_free hULs hULh hULf
    have hp₁_v : (p₁ U_L).valid := Profile.afterUp_valid hp (hu1_eq ▸ hu1ok.1) hULs hULh hULf hq1 hq1_side
    have hp₁_end : (p₁ U_L).endsOK := Profile.afterUp_endsOK he (hu1_eq ▸ hu1ok.2.2.1) (hu1_eq ▸ hu1ok.2.2.2.1)
    have hp₁_reqR : (p₁ U_L).required .right := Or.inl (by simp [p₁, Profile.afterUp, hone])
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hq1_sc : StripChart (q₁ U_L).chart (onSphere (q₁ U_L).dom) (pt 0) pole := by
      have := hq1.2.2.2.2.1; rwa [hq1_f, hq1_l, hULh.1, hULh.2.1] at this
    have hq1_pc := hq1.2.2.2.2.1.1.1.2
    have hq1_pi := hq1.2.2.2.2.1.2
    have hq1_dom_sub : onSphere (q₁ U_L).dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
      hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq1 hw).1
    obtain ⟨-, -, -, -, hmid₁⟩ := ordinaryLaw_of_n7_2 hp₁_end (h72 (p₁ U_L) hp₁_v)
    have hch1_eq : ∀ z : N42_1ChartRead.K, wallChart .right U_L z = (q₁ U_L).chart z := fun z => by
      have := N3_2.wallChart_spec hUL_spec z.2; rwa [N3_2.fill_at _ z.2] at this
    have hae_q1 : AEMeasurable (fun c : Curve => c.map (q₁ U_L).chart) ((p₁ U_L).ordinaryLaw k) :=
      (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const (a := wallChart .right U_L) |>.prodMk measurable_id)).aemeasurable.congr
        (hmid₁.mono fun c hc => N42_1RecordOperations.mapCurve_eq hq1_pc hch1_eq hc.1.2.2)
    have hsec_m : MeasurableSet (Prod.mk U_L ⁻¹' E_uu) := measurable_prodMk_left hEuu_m
    rw [ae_iff, Measure.map_apply measurable_snd hsec_m.compl]
    have hcomp_s : F₁ U_L (Prod.snd ⁻¹' (Prod.mk U_L ⁻¹' E_uu)ᶜ) =
        ∫⁻ M, K₂ (M, U_L) (Prod.mk U_L ⁻¹' E_uu)ᶜ ∂κ_M1 U_L := by
      rw [Measure.compProd_apply (measurable_snd hsec_m.compl)]; rfl
    rw [hcomp_s]
    have h0 : ∀ᵐ M ∂κ_M1 U_L, K₂ (M, U_L) (Prod.mk U_L ⁻¹' E_uu)ᶜ = 0 := by
      rw [hκU, inChart]
      have hm_zero : MeasurableSet {M : Curve | K₂ (M, U_L) (Prod.mk U_L ⁻¹' E_uu)ᶜ = 0} :=
        ((Measure.measurable_coe hsec_m.compl).comp (K₂.measurable.comp (measurable_id.prodMk measurable_const)))
          (MeasurableSet.singleton 0)
      rw [Measure.ae_map_iff hae_q1 hm_zero]
      filter_upwards [hmid₁] with M₁ ⟨hM₁h, hM₁s, hav₁⟩
      have hM₁f : Disjoint M₁.realTrace Side.right.ray :=
        disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav₁.2 .right hp₁_reqR) hx ⟨x, hxr, rfl⟩
      obtain ⟨hMs, hMh, hMf, a, ha, hchart_eq⟩ :=
        stripChart_incident_push_dil hq1_sc hq1_dom_sub hq1_base hM₁s hM₁h hM₁f
      set M := M₁.map (q₁ U_L).chart
      obtain ⟨-, hqM1, hqM1_side, hqM1_f, hqM1_l, -, -, hqM1_base, -⟩ := incident_side_of_free hM₁s hM₁h hM₁f
      obtain ⟨-, hqM, hqM_side, hqM_f, hqM_l, -, -, hqM_base, -⟩ := incident_side_of_free hMs hMh hMf
      have hwall_eq : ((p₁ U_L).wall .right).inSide (incident M₁ 1) =
          ((p.wall .right).inSide (incident M 1)).dil a⁻¹ := by
        have hp1w : (p₁ U_L).wall .right = (p.wall .right).inSide (q₁ U_L) := by simp [p₁, Profile.afterUp]
        rw [hp1w]
        exact wall_inSide_comp_dil ha huR hq1 hq1_side hq1_base (by rw [hq1_f, hULh.1]) (by rw [hq1_l, hULh.2.1])
          hqM1 hqM1_side hqM1_base (by rw [hqM1_f, hM₁h.1]) (by rw [hqM1_l, hM₁h.2.1])
          hqM hqM_side hqM_base (by rw [hqM_f, hMh.1]) (by rw [hqM_l, hMh.2.1]) hchart_eq
      have hpush := upWalk_push_stripChart_eq hk huR (hp₁_v.1 .right) ha h73 hq1_sc
        hM₁s hM₁h hM₁f hMs hMh hMf hchart_eq hwall_eq
      have hK2_eq : K₂ (M, U_L) = ((bufferedWalks k .right ((p₁ U_L).wall .right) M₁).map Prod.fst).map
          (fun c => N42_1RecordOperations.mapCurve (wallChart .right U_L) c) := by
        change upWalkCode k hk.1 .right (p.wall .right, M) = _
        rw [upWalkCode_eq hk huR h73 hMs hMh hMf, ← hpush]
        refine Measure.map_congr ?_
        rw [Measure.ae_map_iff measurable_fst.aemeasurable (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet]
        exact (bufferedWalks_characterization hk (hp₁_v.1 .right) h73 hM₁s hM₁h hM₁f).2.2.1.mono fun _ h =>
          (N42_1RecordOperations.mapCurve_eq hq1_pc hch1_eq h.2.1.2.2).symm
      have hm_mc : Measurable (fun c : Curve => N42_1RecordOperations.mapCurve (wallChart .right U_L) c) :=
        N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id)
      rw [hK2_eq, ← ae_iff, Measure.ae_map_iff hm_mc.aemeasurable hsec_m,
        Measure.ae_map_iff measurable_fst.aemeasurable (hm_mc hsec_m)]
      filter_upwards [(bufferedWalks_characterization hk (hp₁_v.1 .right) h73 hM₁s hM₁h hM₁f).2.2.1] with W
        ⟨hcs, hch, hcf, hdesc2, hv2, hb2, ht2, hle2, hze2⟩
      have hmc_eq : N42_1RecordOperations.mapCurve (wallChart .right U_L) W.1 = W.1.map (q₁ U_L).chart :=
        N42_1RecordOperations.mapCurve_eq hq1_pc hch1_eq hch.2.2
      change N42_1RecordOperations.mapCurve (wallChart .right U_L) W.1 ∈ Prod.mk U_L ⁻¹' E_uu
      rw [hmc_eq]
      obtain ⟨hUs, hUst, hUfn, -⟩ := map_ends_and_openTrace hK hch.2.2 hq1_pc hq1_pi hcs
      have hUh : halfChord (W.1.map (q₁ U_L).chart) :=
        ⟨by rw [hUst, hch.1, hq1_sc.1.2.1], by rw [hUfn, hch.2.1, hq1_sc.1.2.2], by
          rw [N17_2Chart.map_eq hK hch.2.2 hq1_pc, N4_1.trace_ofRaw]
          rintro _ ⟨t, rfl⟩
          exact (closure_mono hq1_dom_sub) (N6_6Branch.closed_image hq1 ▸ mem_image_of_mem _ (hch.2.2 (N17_2Chart.rep_mem_trace _ t)))⟩
      have hrr : readRight (U_L, W.1.map (q₁ U_L).chart) = W.1 :=
        readRight_eq hUL_spec hUs ⟨hch.1, hch.2.1, hch.2.2, rfl⟩
      have hjr : N3_2.joinRight (U_L, W.1) = W.1.map (q₁ U_L).chart := N3_2.joinRight_eq hUL_spec hch
      have hrc2 : remCode .right (uR1C U_L, W.1) = physRemaining .right ((p₁ U_L).wall .right) W.1 := by
        rw [huR1_eq]; exact remCode_eq_physRemaining hcs hch hcf hdesc2
      have hnn_imp : (∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) →
          ∀ q : ℚ, 0 ≤ (q : ℝ) → (physRemaining .right ((p₁ U_L).wall .right) W.1).val q = 0 := fun hnn q hq => by
        apply hze2 (fun y hy => ?_) q hq
        have hp1w : (p₁ U_L).wall .right = (p.wall .right).inSide (q₁ U_L) := by simp [p₁, Profile.afterUp]
        rw [hp1w]
        rcases eq_or_lt_of_le hy with rfl | hypos
        · rw [Wall.val_zero]; simpa [Wall.inSide, Wall.val_zero] using hnn .right 0 le_rfl
        · rw [(inSide_valid_and_val huR hULs hULh hULf).2 y hypos]; exact hnn .right _ (abs_nonneg _)
      have herrR : errRem .right (uR1C U_L, W.1) = 0 := by
        dsimp only [errRem]
        have hmf : Measurable (fun r : ℝ => ENNReal.ofReal |(remCode .right (uR1C U_L, W.1)).val r - exposedCode .right (uR1C U_L, W.1) r|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            ((hm_wall_val_joint.comp (measurable_const.prodMk measurable_id)).sub
              ((hm_exp_joint .right).comp (measurable_const.prodMk measurable_id))))
        rw [lintegral_eq_zero_iff' hmf.aemeasurable, hrc2, huR1_eq]
        filter_upwards [hdesc2.2.2, ae_restrict_mem measurableSet_Ioi] with r hr hpos
        rw [exposedCode_eq_physExposed hcs hch hcf hpos, hr, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact ⟨hULs, hULh, hULf, hUs, hUh, by rw [hrr, hjr], hrr ▸ hcs, hrr ▸ hch, hrr ▸ hcf,
        hu1ok, herrL, by rw [show uR2C (U_L, W.1.map (q₁ U_L).chart) = remCode .right (uR1C U_L, W.1) by simp [uR2C, hrr], hrc2]
                         exact ⟨hv2, hdesc2.2.1, hb2, ht2, fun q hq => hle2 q hq, hnn_imp⟩,
        by simpa [hrr] using herrR⟩
    exact (lintegral_eq_zero_iff' ((Measure.measurable_coe hsec_m.compl).comp (K₂.measurable.comp (measurable_id.prodMk measurable_const))).aemeasurable).2 h0
  have hEuu_implies : ∀ uu ∈ E_uu,
      u1C uu.1 = physRemaining .left (p.wall .left) uu.1 ∧
      uR1C uu.1 = (p.wall .right).inSide (q₁ uu.1) ∧
      uR2C uu = physRemaining .right ((p₁ uu.1).wall .right) (U_R' uu) ∧
      uL2C uu = (p₂ uu).wall .left ∧
      (p₂ uu).valid ∧ (p₂ uu).one = none ∧ (p₂ uu).endsOK ∧
      (∀ s : Side, ((p₂ uu).wall s).bottom = 0 ∧ ((p₂ uu).wall s).top = 0 ∧
        ∀ x : ℝ, 0 ≤ x → ((p₂ uu).wall s).val x ≤ 0) ∧
      ((∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) →
        ∀ s : Side, ∀ x : ℝ, 0 ≤ x → ((p₂ uu).wall s).val x = 0) ∧
      uu.1.Simple ∧ halfChord uu.1 ∧ Disjoint uu.1.realTrace Side.right.ray ∧
      uu.2.Simple ∧ halfChord uu.2 ∧ uu.2.trace ⊆ closure (onSphere (q₁ uu.1).dom) ∧
      Disjoint uu.1.openTrace uu.2.openTrace := by
    rintro ⟨U_L, U_R⟩ ⟨hULs, hULh, hULf, hURs, hURh, hjr, hUR's, hUR'h, hUR'f, hu1ok, herrL, hu2ok, herrR⟩
    have hu1_eq : u1C U_L = physRemaining .left (p.wall .left) U_L := by
      have hdesc : physDescribes .left (p.wall .left) U_L (u1C U_L) := by
        refine ⟨hu1ok.1, hu1ok.2.1, ?_⟩
        have hmf : Measurable (fun r : ℝ => ENNReal.ofReal |(u1C U_L).val r - exposedCode .left (p.wall .left, U_L) r|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            ((hm_wall_val_joint.comp (measurable_const.prodMk measurable_id)).sub
              ((hm_exp_joint .left).comp (measurable_const.prodMk measurable_id))))
        filter_upwards [(lintegral_eq_zero_iff' hmf.aemeasurable).1 herrL, ae_restrict_mem measurableSet_Ioi] with r hr hpos
        have habs0 : |(u1C U_L).val r - exposedCode .left (p.wall .left, U_L) r| = 0 :=
          le_antisymm (ENNReal.ofReal_eq_zero.1 hr) (abs_nonneg _)
        rw [sub_eq_zero.1 (abs_eq_zero.1 habs0), exposedCode_eq_physExposed hULs hULh hULf hpos]
      have heps := Classical.epsilon_spec ⟨u1C U_L, hdesc⟩
      exact (wall_eq_of_ae_val heps.1 hu1ok.1 heps.2.1 hu1ok.2.1
        (heps.2.2.and hdesc.2.2 |>.mono fun _ ⟨h1, h2⟩ => h1.trans h2.symm)).symm
    have huR1_eq : uR1C U_L = (p.wall .right).inSide (q₁ U_L) := inSideCode_eq huR hULs hULh hULf
    have huR2_eq : uR2C (U_L, U_R) = physRemaining .right ((p₁ U_L).wall .right) (U_R' (U_L, U_R)) := by
      have hp1w : (p₁ U_L).wall .right = uR1C U_L := by simp [p₁, Profile.afterUp, huR1_eq]
      rw [hp1w]
      have hdesc : physDescribes .right (uR1C U_L) (U_R' (U_L, U_R)) (uR2C (U_L, U_R)) := by
        refine ⟨hu2ok.1, hu2ok.2.1, ?_⟩
        have hmf : Measurable (fun r : ℝ => ENNReal.ofReal |(uR2C (U_L, U_R)).val r - exposedCode .right (uR1C U_L, U_R' (U_L, U_R)) r|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            ((hm_wall_val_joint.comp (measurable_const.prodMk measurable_id)).sub
              ((hm_exp_joint .right).comp (measurable_const.prodMk measurable_id))))
        filter_upwards [(lintegral_eq_zero_iff' hmf.aemeasurable).1 herrR, ae_restrict_mem measurableSet_Ioi] with r hr hpos
        have habs0 : |(uR2C (U_L, U_R)).val r - exposedCode .right (uR1C U_L, U_R' (U_L, U_R)) r| = 0 :=
          le_antisymm (ENNReal.ofReal_eq_zero.1 hr) (abs_nonneg _)
        rw [sub_eq_zero.1 (abs_eq_zero.1 habs0), exposedCode_eq_physExposed hUR's hUR'h hUR'f hpos]
      have heps := Classical.epsilon_spec ⟨uR2C (U_L, U_R), hdesc⟩
      exact (wall_eq_of_ae_val heps.1 hu2ok.1 heps.2.1 hu2ok.2.1
        (heps.2.2.and hdesc.2.2 |>.mono fun _ ⟨h1, h2⟩ => h1.trans h2.symm)).symm
    have huL2_eq : uL2C (U_L, U_R) = (p₂ (U_L, U_R)).wall .left := by
      change inSideCode .left (u1C U_L, U_R' (U_L, U_R)) = (physRemaining .left (p.wall .left) U_L).inSide (q₂ (U_L, U_R))
      rw [← hu1_eq]; exact inSideCode_eq hu1ok.1 hUR's hUR'h hUR'f
    obtain ⟨hUL_spec, hq1, hq1_side, -, -, -, -, -, hq1_bank⟩ := incident_side_of_free hULs hULh hULf
    obtain ⟨-, hq2, hq2_side, -, -, -, -, -, -⟩ := incident_side_of_free hUR's hUR'h hUR'f
    have hp₁_v : (p₁ U_L).valid := Profile.afterUp_valid hp (hu1_eq ▸ hu1ok.1) hULs hULh hULf hq1 hq1_side
    have hp₁_end : (p₁ U_L).endsOK := Profile.afterUp_endsOK he (hu1_eq ▸ hu1ok.2.2.1) (hu1_eq ▸ hu1ok.2.2.2.1)
    have hp₂_v : (p₂ (U_L, U_R)).valid := Profile.afterUp_valid hp₁_v (huR2_eq ▸ hu2ok.1) hUR's hUR'h hUR'f hq2 hq2_side
    have hp₂_one : (p₂ (U_L, U_R)).one = none := by simp [p₂, p₁, Profile.afterUp, hone]
    have hp₂_end : (p₂ (U_L, U_R)).endsOK := Profile.afterUp_endsOK hp₁_end (huR2_eq ▸ hu2ok.2.2.1) (huR2_eq ▸ hu2ok.2.2.2.1)
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hUR_eq : U_R = (U_R' (U_L, U_R)).map (q₁ U_L).chart := hjr.symm.trans (N3_2.joinRight_eq hUL_spec hUR'h)
    have hUR_sub : U_R.trace ⊆ closure (onSphere (q₁ U_L).dom) := by
      rw [hUR_eq, N17_2Chart.map_eq hK hUR'h.2.2 hq1.2.2.2.2.1.1.1.2, N4_1.trace_ofRaw]
      rintro _ ⟨t, rfl⟩; exact N6_6Branch.closed_image hq1 ▸ mem_image_of_mem _ (hUR'h.2.2 (N17_2Chart.rep_mem_trace _ t))
    have hUdisj : Disjoint U_L.openTrace U_R.openTrace := by
      obtain ⟨-, -, -, hop⟩ := map_ends_and_openTrace hK hUR'h.2.2 hq1.2.2.2.2.1.1.1.2 hq1.2.2.2.2.1.2 hUR's
      rw [hUR_eq, hop]
      have hbankL : bank (q₁ U_L).chart .left = U_L.openTrace := by have hb := hq1_bank; rwa [hq1_side] at hb
      rw [← hbankL]
      refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨x, hxL, rfl⟩, rfl⟩ ⟨w, hwc, hwe⟩
      have hwx : realPt x = w := hq1.2.2.2.2.1.2 (N9_8.realPt_mem_closure_half x) (hUR'h.2.2 (openTrace_subset_trace _ hwc)) hwe
      exact disjoint_left.1 hUR'f (hwx ▸ openTrace_subset_trace _ hwc) hxL
    have hext_q : ∀ (w : Wall), w.valid → (∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q ≤ 0) → ∀ x : ℝ, 0 ≤ x → w.val x ≤ 0 := fun w hv hle x hx => by
      have hev := wall_val_eventually_eq_right hv x
      rw [Metric.eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hδ_eq⟩ := hev
      obtain ⟨q, hqx, hqlt⟩ := exists_rat_btwn (show x < x + δ by linarith)
      rw [← hδ_eq (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hqx)]; linarith) hqx.le]
      exact hle q (hx.trans hqx.le)
    have hext_qz : ∀ (w : Wall), w.valid → (∀ q : ℚ, 0 ≤ (q : ℝ) → w.val q = 0) → ∀ x : ℝ, 0 ≤ x → w.val x = 0 := fun w hv hze x hx => by
      have hev := wall_val_eventually_eq_right hv x
      rw [Metric.eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hδ_eq⟩ := hev
      obtain ⟨q, hqx, hqlt⟩ := exists_rat_btwn (show x < x + δ by linarith)
      rw [← hδ_eq (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hqx)]; linarith) hqx.le]
      exact hze q (hx.trans hqx.le)
    have hwallL_props := inSide_valid_and_val (hu1_eq ▸ hu1ok.1) hUR's hUR'h hUR'f
    have hwall_all : ∀ s : Side, ((p₂ (U_L, U_R)).wall s).bottom = 0 ∧ ((p₂ (U_L, U_R)).wall s).top = 0 ∧
        ∀ x : ℝ, 0 ≤ x → ((p₂ (U_L, U_R)).wall s).val x ≤ 0 := fun s => by
      cases s with
      | left =>
        have hwl : (p₂ (U_L, U_R)).wall .left = (physRemaining .left (p.wall .left) U_L).inSide (q₂ (U_L, U_R)) := by
          simp [p₂, p₁, Profile.afterUp]
        rw [hwl]
        refine ⟨by simpa [Wall.inSide] using hu1_eq ▸ hu1ok.2.2.1,
          by simpa [Wall.inSide, Wall.top, List.map_map] using hu1_eq ▸ hu1ok.2.2.2.1, fun x hx => ?_⟩
        rcases eq_or_lt_of_le hx with rfl | hxpos
        · rw [Wall.val_zero]; simpa [Wall.inSide] using (hu1_eq ▸ hu1ok.2.2.1).le
        · rw [hwallL_props.2 x hxpos]; exact hext_q _ (hu1_eq ▸ hu1ok.1) (hu1_eq ▸ hu1ok.2.2.2.2.1) _ (abs_nonneg _)
      | right =>
        exact ⟨by simpa [p₂, Profile.afterUp] using huR2_eq ▸ hu2ok.2.2.1,
          by simpa [p₂, Profile.afterUp] using huR2_eq ▸ hu2ok.2.2.2.1,
          fun x hx => by simpa [p₂, Profile.afterUp] using hext_q _ (huR2_eq ▸ hu2ok.1) (huR2_eq ▸ hu2ok.2.2.2.2.1) x hx⟩
    have hwall_zero : (∀ s : Side, ∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) →
        ∀ s : Side, ∀ x : ℝ, 0 ≤ x → ((p₂ (U_L, U_R)).wall s).val x = 0 := fun hnn s x hx => by
      cases s with
      | left =>
        have hwl : (p₂ (U_L, U_R)).wall .left = (physRemaining .left (p.wall .left) U_L).inSide (q₂ (U_L, U_R)) := by
          simp [p₂, p₁, Profile.afterUp]
        rw [hwl]
        rcases eq_or_lt_of_le hx with rfl | hxpos
        · rw [Wall.val_zero]; simpa [Wall.inSide] using hu1_eq ▸ hu1ok.2.2.1
        · rw [hwallL_props.2 x hxpos]; exact hext_qz _ (hu1_eq ▸ hu1ok.1) (hu1_eq ▸ hu1ok.2.2.2.2.2 hnn) _ (abs_nonneg _)
      | right =>
        simpa [p₂, Profile.afterUp] using hext_qz _ (huR2_eq ▸ hu2ok.1) (huR2_eq ▸ hu2ok.2.2.2.2.2 hnn) x hx
    exact ⟨hu1_eq, huR1_eq, huR2_eq, huL2_eq, hp₂_v, hp₂_one, hp₂_end, hwall_all, hwall_zero,
      hULs, hULh, hULf, hURs, hURh, hUR_sub, hUdisj⟩
  let K_M2_code : Curve × Curve → Measure Curve := fun uu =>
    (twoWallOrdCode k hk.1 (uL2C uu, uR2C uu)).map (fun c => compositeTransport (uu, c))
  have hKM2_code_m : Measurable K_M2_code := by
    let κ_o : Kernel (Curve × Curve) Curve :=
      ⟨fun uu => twoWallOrdCode k hk.1 (uL2C uu, uR2C uu),
       (measurable_twoWallOrdCode hk.1 hsamp).comp (huL2C_m.prodMk huR2C_m)⟩
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have heq : (fun uu : Curve × Curve => K_M2_code uu E) =
        fun uu => ∫⁻ c, (compositeTransport ⁻¹' E).indicator 1 (uu, c) ∂κ_o uu := funext fun uu => by
      change (κ_o uu).map (fun c => compositeTransport (uu, c)) E = _
      rw [Measure.map_apply (measurable_compositeTransport.comp (measurable_const.prodMk measurable_id)) hE]
      have h1 : (fun c => (compositeTransport ⁻¹' E).indicator (1 : (Curve × Curve) × Curve → ℝ≥0∞) (uu, c)) =
          ((fun c => compositeTransport (uu, c)) ⁻¹' E).indicator 1 := by
        funext c; by_cases hm : compositeTransport (uu, c) ∈ E <;> simp [hm]
      rw [h1, lintegral_indicator_one ((measurable_compositeTransport.comp (measurable_const.prodMk measurable_id)) hE)]
    rw [heq]
    exact (measurable_const.indicator (measurable_compositeTransport hE)).lintegral_kernel_prod_right
  have hKM2_eq_code : ∀ᵐ uu ∂μ.map Prod.snd, K_M2_code uu = K_M2 uu := by
    filter_upwards [hEuu_ae] with uu huu
    obtain ⟨_, _, huR2, huL2, hp₂_v, hp₂_one, hp₂_end, hwall_all, -, hULs, hULh, hULf, -, -, -, -⟩ :=
      hEuu_implies uu huu
    have hord_eq : twoWallOrdCode k hk.1 (uL2C uu, uR2C uu) = (p₂ uu).ordinaryLaw k := by
      have hwr : uR2C uu = (p₂ uu).wall .right := by simpa [p₂, Profile.afterUp] using huR2
      rw [huL2, hwr]
      exact twoWallOrdCode_eq hk hsamp hp₂_v hp₂_one (fun s => (hwall_all s).1.ge)
    dsimp only [K_M2_code, K_M2]; rw [hord_eq, inChart]
    obtain ⟨-, -, -, -, hmid₂⟩ := ordinaryLaw_of_n7_2 hp₂_end (h72 (p₂ uu) hp₂_v)
    obtain ⟨hUL_spec, hq1, -, -, -, -, -, -, -⟩ := incident_side_of_free hULs hULh hULf
    have hUR's := huu.2.2.2.2.2.2.1; have hUR'h := huu.2.2.2.2.2.2.2.1; have hUR'f := huu.2.2.2.2.2.2.2.2.1
    obtain ⟨hUR'_spec, hq2, -, -, -, -, -, -, -⟩ := incident_side_of_free hUR's hUR'h hUR'f
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hq1_pc := hq1.2.2.2.2.1.1.1.2
    have hq2_pc := hq2.2.2.2.2.1.1.1.2
    have hq2_maps : MapsTo (q₂ uu).chart (closure half) (closure half) := fun z hz =>
      (closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1)
        (N6_6Branch.closed_image hq2 ▸ mem_image_of_mem _ hz)
    refine Measure.map_congr ?_
    filter_upwards [hmid₂] with c ⟨hch, hcs, -⟩
    have hq2_sc : StripChart (q₂ uu).chart (onSphere (q₂ uu).dom) (pt 0) pole := by
      obtain ⟨-, -, -, hq2_f, hq2_l, -, -, -, -⟩ := incident_side_of_free hUR's hUR'h hUR'f
      have := hq2.2.2.2.2.1; rwa [hq2_f, hq2_l, hUR'h.1, hUR'h.2.1] at this
    obtain ⟨-, hst, hfn, -⟩ := map_ends_and_openTrace hK hch.2.2 hq2_pc hq2.2.2.2.2.1.2 hcs
    have hcm_hc : halfChord (c.map (q₂ uu).chart) :=
      ⟨by rw [hst, hch.1, hq2_sc.1.2.1], by rw [hfn, hch.2.1, hq2_sc.1.2.2], by
        rw [N17_2Chart.map_eq hK hch.2.2 hq2_pc, N4_1.trace_ofRaw]
        rintro _ ⟨t, rfl⟩; exact hq2_maps (hch.2.2 (N17_2Chart.rep_mem_trace _ t))⟩
    unfold compositeTransport
    rw [joinLeft_eq hUR'_spec hch.2.2, N3_2.joinRight_eq hUL_spec hcm_hc,
      N17_2Chart.map_map hK hK hch.2.2 hq2_pc hq2_maps hq1_pc]
  have hKM2_aem : AEMeasurable K_M2 (μ.map Prod.snd) := hKM2_code_m.aemeasurable.congr hKM2_eq_code
  have hKM2_prob : ∀ᵐ uu ∂μ.map Prod.snd, IsProbabilityMeasure (K_M2 uu) := by
    filter_upwards [hEuu_ae] with uu huu
    obtain ⟨-, -, -, -, hp₂_v, -, hp₂_end, -, -, hULs, hULh, hULf, -, -, -, -⟩ := hEuu_implies uu huu
    obtain ⟨-, hprob₂, -, -, hmid₂⟩ := ordinaryLaw_of_n7_2 hp₂_end (h72 (p₂ uu) hp₂_v)
    haveI : IsProbabilityMeasure ((p₂ uu).ordinaryLaw k) := hprob₂
    obtain ⟨hUL_spec, hq1, -, -, -, -, -, -, -⟩ := incident_side_of_free hULs hULh hULf
    have hUR's := huu.2.2.2.2.2.2.1; have hUR'h := huu.2.2.2.2.2.2.2.1; have hUR'f := huu.2.2.2.2.2.2.2.2.1
    obtain ⟨hUR'_spec, hq2, -, -, -, -, -, -, -⟩ := incident_side_of_free hUR's hUR'h hUR'f
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hq1_pc := hq1.2.2.2.2.1.1.1.2
    have hq2_pc := hq2.2.2.2.2.1.1.1.2
    have hq2_maps : MapsTo (q₂ uu).chart (closure half) (closure half) := fun z hz =>
      (closure_mono fun _ ⟨w, hw, hwe⟩ => hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq2 hw).1)
        (N6_6Branch.closed_image hq2 ▸ mem_image_of_mem _ hz)
    have hae_c : AEMeasurable (fun c : Curve => c.map ((q₁ uu.1).chart ∘ (q₂ uu).chart)) ((p₂ uu).ordinaryLaw k) :=
      (measurable_compositeTransport.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr
        (hmid₂.mono fun c ⟨hch, hcs, -⟩ => by
          have hq2_sc : StripChart (q₂ uu).chart (onSphere (q₂ uu).dom) (pt 0) pole := by
            obtain ⟨-, -, -, hq2_f, hq2_l, -, -, -, -⟩ := incident_side_of_free hUR's hUR'h hUR'f
            have := hq2.2.2.2.2.1; rwa [hq2_f, hq2_l, hUR'h.1, hUR'h.2.1] at this
          obtain ⟨-, hst, hfn, -⟩ := map_ends_and_openTrace hK hch.2.2 hq2_pc hq2.2.2.2.2.1.2 hcs
          have hcm_hc : halfChord (c.map (q₂ uu).chart) :=
            ⟨by rw [hst, hch.1, hq2_sc.1.2.1], by rw [hfn, hch.2.1, hq2_sc.1.2.2], by
              rw [N17_2Chart.map_eq hK hch.2.2 hq2_pc, N4_1.trace_ofRaw]
              rintro _ ⟨t, rfl⟩; exact hq2_maps (hch.2.2 (N17_2Chart.rep_mem_trace _ t))⟩
          unfold compositeTransport
          rw [joinLeft_eq hUR'_spec hch.2.2, N3_2.joinRight_eq hUL_spec hcm_hc,
            N17_2Chart.map_map hK hK hch.2.2 hq2_pc hq2_maps hq1_pc])
    exact (Measure.isProbabilityMeasure_map_iff hae_c).2 inferInstance
  exact ⟨hEuu_ae.mono fun uu huu => (hEuu_implies uu huu).2.2.2.2,
    given_of_disintegrate_snd hG_fib1 hKM2_aem hKM2_prob (hfib_step2.mono fun _ h => h.2)⟩

end IGBlueprint.Lib.N7_4
