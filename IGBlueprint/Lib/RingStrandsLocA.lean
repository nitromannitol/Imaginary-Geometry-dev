import IGBlueprint.Lib.RingStrandsLocDef

/-!
# Localisation: trials, measurability, change of scale

`trialLoc`, `nullLoc` and `locInv` are the pieces `TrialLoc`, `NullLoc` and `LocInv`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped ENNReal Real

namespace IGBlueprint.Lib.RingStrands

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N28_2Fin (Co)
open IGBlueprint.Lib.N27_5Cnl (pathOf pathOf_eq measurable_pathOf polish_cc polish_cr null_preimage)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- **Piece 1b.** -/
theorem trialLoc : TrialLoc := by
  intro k hk F hF θ z w S T hS hS' hT hT'
  have hG := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk).1
  filter_upwards [ae_fresh_local IGBlueprint.n27_5 hk hF θ hS hS' hT hT', ae_contact IGBlueprint.n27_5 IGBlueprint.n28_2 hk hG hF θ z w, hS', hT',
    ae_ray hk hF θ z, ae_ray hk hF θ w] with h h1 h2 ⟨i, hi⟩ ⟨j, hj⟩ hx hy d q O htr
  obtain ⟨s, t, ⟨hq, hsq, hiso, hfr, hst, hdis⟩, hear, hsg, -⟩ := htr
  have hpa : ∀ r, (Passage.ray ⊤ z (S h) k θ).pos r = ln F θ z h r := fun r => by
    show (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos r = _
    rw [hi]; exact hx.pos_eq r
  have hpb : ∀ r, (Passage.ray ⊤ w (T h) k θ).pos r = ln F θ w h r := fun r => by
    show (Passage.fromRay ⊤ w (T h) (sd k) θ 0).pos r = _
    rw [hj]; exact hy.pos_eq r
  have hIa : (Passage.ray ⊤ z (S h) k θ).I = univ := by
    show (Passage.fromRay ⊤ z (S h) (sd k) θ 0).I = univ
    rw [hi]; exact hx.dom
  have hIb : (Passage.ray ⊤ w (T h) k θ).I = univ := by
    show (Passage.fromRay ⊤ w (T h) (sd k) θ 0).I = univ
    rw [hj]; exact hy.dom
  have hfs : (Passage.ray ⊤ z (S h) k θ).fresh s := by
    refine ⟨hiso.1, ⟨hiso.2.1.1, mem_Iic.2 le_rfl⟩, fun N hN hc => hiso.2.2 N hN ?_⟩
    exact closure_mono (image_mono (sdiff_subset_sdiff_left
      (inter_subset_inter_right _ (Iic_subset_Iic.2 hsq.le)))) hc
  obtain ⟨W, H, hrule⟩ := h1 s t ⟨hfs, hfr, hst⟩
  have hfx := hx.fine i z
  have hfy := hy.fine j w
  rw [← hi] at hfx
  rw [← hj] at hfy
  have hsA : s ∈ N25_6Fin.Alive (around ⊤ z) (S h) := by rw [hi, hx.alive]; trivial
  have htA : t ∈ N25_6Fin.Alive (around ⊤ w) (T h) := by rw [hj, hy.alive]; trivial
  have epa : (Passage.ray ⊤ z (S h) k θ).pos = ln F θ z h := funext hpa
  have epb : (Passage.ray ⊤ w (T h) k θ).pos = ln F θ w h := funext hpb
  have hco : Co (ln F θ z h) (ln F θ w h) s t := by
    have := co_of_trial hfx.isPath hfy.isPath hsA htA hsg hrule
    rwa [show (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos = ln F θ z h from epa,
      show (Passage.fromRay ⊤ w (T h) (sd k) θ 0).pos = ln F θ w h from epb] at this
  refine ⟨s, hsq, t, mat_of_rule (hx.ridge z) (hy.ridge w) (fun s t hst => (h2 s t hst).1) hco,
    fun M hM hc => ?_, fun r hr hc => ?_, fun r hr => hear (subset_closure ⟨r, ⟨?_, hr⟩, hpb r⟩)⟩
  · refine hiso.2.2 M hM ?_
    rwa [hIa, univ_inter, epa]
  · rw [hIa, hIb, univ_inter, univ_inter, epa, epb] at hdis
    exact Set.disjoint_left.1 hdis (mem_image_of_mem _ hr) hc
  · rw [hIb]; trivial

/-! ### Measurability -/

theorem wit_of_mat {x y : ℝ → ℂ} {s t : ℝ} (h : Mat x y s t) : ∃ φ ψ : C(ℝ, ℝ), Wit univ x y s t φ ψ := by
  classical
  obtain ⟨e, he⟩ := h
  let f : ℝ → ℝ := fun r => if hr : s ≤ r then e ⟨r, hr⟩ else r - s + t
  let g : ℝ → ℝ := fun q => if hq : t ≤ q then e.symm ⟨q, hq⟩ else q - t + s
  have f1 : ∀ r (hr : s ≤ r), f r = e ⟨r, hr⟩ := fun r hr => dite_eq_left hr
  have f2 : ∀ r, ¬ s ≤ r → f r = r - s + t := fun r hr => dite_eq_right hr
  have g1 : ∀ q (hq : t ≤ q), g q = e.symm ⟨q, hq⟩ := fun q hq => dite_eq_left hq
  have g2 : ∀ q, ¬ t ≤ q → g q = q - t + s := fun q hq => dite_eq_right hq
  have hf : StrictMono f := fun a b hab => by
    by_cases ha : s ≤ a
    · rw [f1 a ha, f1 b (ha.trans hab.le)]
      exact e.strictMono (show (⟨a, ha⟩ : Ici s) < ⟨b, _⟩ from hab)
    · by_cases hb : s ≤ b
      · rw [f2 a ha, f1 b hb]
        have : t ≤ e ⟨b, hb⟩ := (e ⟨b, hb⟩).2
        linarith [not_le.1 ha]
      · rw [f2 a ha, f2 b hb]; linarith
  have hfg : Function.RightInverse g f := fun q => by
    by_cases hq : t ≤ q
    · have h3 : s ≤ (e.symm ⟨q, hq⟩ : ℝ) := (e.symm ⟨q, hq⟩).2
      rw [g1 q hq, f1 _ h3]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
    · rw [g2 q hq, f2 _ (by linarith [not_le.1 hq])]; ring
  let E : ℝ ≃o ℝ := hf.orderIsoOfRightInverse f g hfg
  refine ⟨⟨f, E.continuous⟩, ⟨g, E.symm.continuous⟩, ⟨fun r => E.symm_apply_apply r, hfg,
    fun a b hab => hf.monotone hab, ?_, fun r => ?_, fun r => mem_univ _, fun r => mem_univ _⟩⟩
  · show f s = t
    rw [f1 s le_rfl]; exact iso_base e
  · show y (f (max r s)) = _
    rw [f1 _ (le_max_right r s)]; exact he ⟨max r s, le_max_right r s⟩

theorem mat_of_wit {S : Set ℂ} {x y : ℝ → ℂ} {s t : ℝ} {φ ψ : ℝ → ℝ} (h : Wit S x y s t φ ψ) : Mat x y s t := by
  have hm : StrictMono φ := Monotone.strictMono_of_injective (fun a b => h.mono a b)
    (Function.LeftInverse.injective h.left)
  refine ⟨
    { toFun := fun r => ⟨φ r, by have := h.mono s r r.2; rwa [h.base] at this⟩
      invFun := fun q => ⟨ψ q, by
        have h1 : φ s ≤ φ (ψ q) := by rw [h.base, h.right]; exact q.2
        exact hm.le_iff_le.1 h1⟩
      left_inv := fun r => Subtype.ext (h.left r)
      right_inv := fun r => Subtype.ext (h.right r)
      map_rel_iff' := fun {p q} => hm.le_iff_le }, fun r => ?_⟩
  have := h.fol r
  rwa [max_eq_left (mem_Ici.1 r.2)] at this

theorem analytic_loc (c ε : ℝ) : AnalyticSet {p : C(ℝ, ℂ) × C(ℝ, ℂ) | LocJoin p.1 p.2 c ε} := by
  have := polish_cc
  have := polish_cr
  let Z := (C(ℝ, ℂ) × C(ℝ, ℂ)) × (ℝ × ℝ × C(ℝ, ℝ) × C(ℝ, ℝ))
  have c1 : IsClosed {p : Z | p.2.1 ∈ Icc (c - ε) c} := isClosed_Icc.preimage (by fun_prop)
  have c2 : IsClosed {p : Z | ∀ r, dist (p.1.2 (min r p.2.2.1)) (p.1.1 c) ≤ ε} := by
    rw [ofPred_forall]; exact isClosed_iInter fun r => isClosed_le (by fun_prop) (by fun_prop)
  have h1 := N29_12Fin.analytic_proj (((isClosed_wit isClosed_univ).inter (c1.inter c2)).analyticSet)
  convert h1 using 1
  ext p
  constructor
  · rintro ⟨s, hs, t, hm, hd⟩
    obtain ⟨φ, ψ, hw⟩ := wit_of_mat hm
    exact ⟨(s, t, φ, ψ), hw, hs, fun r => hd _ (min_le_right _ _)⟩
  · rintro ⟨⟨s, t, φ, ψ⟩, hw, hs, hd⟩
    refine ⟨s, hs, t, mat_of_wit hw, fun r hr => ?_⟩
    have := hd r
    rwa [show min r t = r from min_eq_left hr] at this

/-- **Piece 1a.** -/
theorem nullLoc : NullLoc := by
  intro k hk F hF θ z w c ε
  have := isProb_plaw (good hk)
  have := polish_cc
  have hm : ∀ z, Measurable fun h : PlaneField => pathOf z (ray F θ z h) := fun z =>
    (measurable_pathOf z).comp (hF.1.comp (measurable_nf _ _ _))
  have h1 : NullMeasurableSet ((fun h => (pathOf z (ray F θ z h), pathOf w (ray F θ w h))) ⁻¹'
      {p : C(ℝ, ℂ) × C(ℝ, ℂ) | LocJoin p.1 p.2 c ε}) (plaw (sd k)) :=
    null_preimage ((hm z).prodMk (hm w)).aemeasurable fun μ _ =>
      InteractingSLE.analyticSet_nullMeasurableSet (analytic_loc c ε) μ
  refine h1.congr ?_
  filter_upwards [ae_ray hk hF θ z, ae_ray hk hF θ w] with h h2 h3
  have e2 : ⇑(pathOf z (ray F θ z h)) = ln F θ z h := funext fun t => pathOf_eq h2.full.st.1 t
  have e3 : ⇑(pathOf w (ray F θ w h)) = ln F θ w h := funext fun t => pathOf_eq h3.full.st.1 t
  show LocJoin _ _ c ε = LocJoin _ _ c ε
  rw [e2, e3]

/-! ### Change of place and scale -/

/-- The union of the dyadic grids is the range of a dense sequence. -/
theorem exists_mesh_seq : ∃ Z : ℕ → ℂ, DenseRange Z ∧ ∀ n, ∃ l, Z n ∈ mesh l := by
  have hc : (⋃ l, mesh l).Countable := countable_iUnion countable_mesh
  have hne : (⋃ l, mesh l).Nonempty := ⟨0, mem_iUnion.2 ⟨0, 0, 0, by simp⟩⟩
  obtain ⟨Z, hZ⟩ := hc.exists_eq_range hne
  refine ⟨Z, ?_, fun n => mem_iUnion.1 (hZ ▸ mem_range_self n)⟩
  intro z
  rw [← hZ, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hp : (0 : ℝ) < 2 ^ l := by positivity
  have hr : ∀ a : ℝ, |a - ⌊a * 2 ^ l⌋ / 2 ^ l| < ε / 2 := fun a => by
    have h1 := Int.floor_le (a * 2 ^ l)
    have h2 := Int.lt_floor_add_one (a * 2 ^ l)
    have h3 : a - ⌊a * 2 ^ l⌋ / 2 ^ l = (a * 2 ^ l - ⌊a * 2 ^ l⌋) * (1 / 2) ^ l := by
      rw [one_div, inv_pow]; field_simp
    rw [h3, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
    have : 0 < (1 / 2 : ℝ) ^ l := by positivity
    nlinarith
  refine ⟨((⌊z.re * 2 ^ l⌋ : ℂ) + ⌊z.im * 2 ^ l⌋ * Complex.I) / 2 ^ l, mem_iUnion.2 ⟨l, _, _, rfl⟩, ?_⟩
  have e1 : z - ((⌊z.re * 2 ^ l⌋ : ℂ) + ⌊z.im * 2 ^ l⌋ * Complex.I) / 2 ^ l =
      ((z.re - ⌊z.re * 2 ^ l⌋ / 2 ^ l : ℝ) : ℂ) + ((z.im - ⌊z.im * 2 ^ l⌋ / 2 ^ l : ℝ) : ℂ) * Complex.I := by
    have e0 := Complex.re_add_im z
    generalize (⌊z.re * 2 ^ l⌋ : ℤ) = A at *
    generalize (⌊z.im * 2 ^ l⌋ : ℤ) = B at *
    conv_lhs => rw [← e0]
    push_cast; ring
  rw [dist_eq_norm, e1]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [hr z.re, hr z.im]

theorem locJoin_mono {x y : ℝ → ℂ} {c c' ε ε' : ℝ} (hc : c' ≤ c) (h1 : c - ε ≤ c' - ε') (h2 : dist (x c') (x c) + ε' ≤ ε)
    (h : LocJoin x y c' ε') : LocJoin x y c ε := by
  obtain ⟨s, hs, t, hm, hd⟩ := h
  refine ⟨s, ⟨h1.trans hs.1, hs.2.trans hc⟩, t, hm, fun r hr => ?_⟩
  have := mem_closedBall.1 (hd r hr)
  exact mem_closedBall.2 ((dist_triangle _ (x c') _).trans (by linarith))

/-- One time and one size, any place. -/
theorem ae_loc_one (h : LocCore) (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (q : ℂ) {Z : ℕ → ℂ}
    (hZ : DenseRange Z) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ h ∂plaw (sd k), ∃ n, LocJoin (ln F θ q h) (ln F θ (Z n) h) c ε := by
  set a : ℂ := (Real.exp c : ℂ) with ha0
  have ha : a ≠ 0 := exp_ne c
  have han : ‖a‖ = Real.exp c := by rw [ha0, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos c).le]
  let Y : ℕ → ℂ := fun n => a⁻¹ * (Z n - q)
  have hY : DenseRange Y := by
    have h1 : Function.Surjective fun z : ℂ => a⁻¹ * (z - q) := fun w => ⟨a * w + q, by
      show a⁻¹ * (a * w + q - q) = w
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ ha]⟩
    exact h1.denseRange.comp hZ (by fun_prop)
  have hε' : 0 < min ε (ε / Real.exp c) := lt_min hε (div_pos hε (Real.exp_pos c))
  have h1 := h hk hF θ _ hε' Y hY
  have h2 := (dilP_law hk c).quasiMeasurePreserving.ae h1
  have hp : MeasurePreserving (fun h : PlaneField => (nf (sd k).r q 0 h).rep) (plaw (sd k)) (plaw (sd k)) :=
    ⟨(N21_2.measurable_rep (N21_2.seed_r_pos (good hk))).comp (measurable_nf _ _ _), law_rep_nf (good hk) q 0⟩
  have h3 := hp.quasiMeasurePreserving.ae h2
  have h4 := hp.quasiMeasurePreserving.ae (ln_dil hk hF θ c 0)
  have h5 := hp.quasiMeasurePreserving.ae (ae_all_iff.2 fun n => ln_dil hk hF θ c (Y n))
  filter_upwards [h3, h4, h5] with h ⟨n, s, hs, t, hm, hd⟩ g4 g5
  set h' := dilP k c (nf (sd k).r q 0 h).rep with hh'
  have e1 : ∀ r, ln F θ q h (r + c) = a * ln F θ 0 h' r + q := fun r => by
    have := ln_move (F := F) hk θ q 0 h (r + c)
    rw [zero_add] at this
    rw [← this, g4 r, mul_zero]
  have e2 : ∀ r, ln F θ (Z n) h (r + c) = a * ln F θ (Y n) h' r + q := fun r => by
    have := ln_move (F := F) hk θ q (a * Y n) h (r + c)
    rw [show a * Y n + q = Z n by show a * (a⁻¹ * (Z n - q)) + q = _; rw [mul_inv_cancel_left₀ ha]; ring] at this
    rw [← this, g5 n r]
  refine ⟨n, s + c, ⟨by linarith [hs.1, min_le_left ε (ε / Real.exp c)], by linarith [hs.2]⟩, t + c, ?_, fun r hr => ?_⟩
  · have h6 := mat_shift (-c) (hm.map fun u => a * u + q)
    have e3 : (fun r => ((fun u => a * u + q) ∘ ln F θ 0 h') (r + -c)) = ln F θ q h := funext fun r => by
      show a * ln F θ 0 h' (r + -c) + q = _
      rw [← e1, neg_add_cancel_right]
    have e4 : (fun r => ((fun u => a * u + q) ∘ ln F θ (Y n) h') (r + -c)) = ln F θ (Z n) h := funext fun r => by
      show a * ln F θ (Y n) h' (r + -c) + q = _
      rw [← e2, neg_add_cancel_right]
    rw [e3, e4, sub_neg_eq_add, sub_neg_eq_add] at h6
    exact h6
  · have h7 := mem_closedBall.1 (hd (r - c) (by linarith))
    have h8 := e2 (r - c)
    have h9 := e1 0
    rw [sub_add_cancel] at h8
    rw [zero_add] at h9
    rw [mem_closedBall, h8, h9, dist_add_right, dist_eq_norm, ← mul_sub, norm_mul, han, ← dist_eq_norm]
    calc Real.exp c * dist (ln F θ (Y n) h' (r - c)) (ln F θ 0 h' 0) ≤ Real.exp c * (ε / Real.exp c) :=
          mul_le_mul_of_nonneg_left (h7.trans (min_le_right _ _)) (Real.exp_pos c).le
      _ = ε := by field_simp

/-- **Piece 1e.** -/
theorem locInv : LocInv := by
  intro _ h k hk F hF θ q
  obtain ⟨Z, hZ, hZm⟩ := exists_mesh_seq
  have h1 : ∀ᵐ h ∂plaw (sd k), ∀ (c : ℚ) (m : ℕ), ∃ n, LocJoin (ln F θ q h) (ln F θ (Z n) h) c (1 / (m + 1)) :=
    ae_all_iff.2 fun c => ae_all_iff.2 fun m => ae_loc_one h hk hF θ q hZ c (by positivity)
  filter_upwards [h1, ae_ray hk hF θ q] with h h1 h2 c ε hε
  have hcont : Continuous (ln F θ q h) := h2.cont.add continuous_const
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := c)) (ε / 2) (half_pos hε)
  obtain ⟨c', h3, h4⟩ := exists_rat_btwn (show c - min δ (ε / 2) < c by linarith [lt_min hδ (half_pos hε)])
  obtain ⟨n, hn⟩ := h1 c' m
  obtain ⟨l, hl⟩ := hZm n
  have h5 := hc (x := c') (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left δ (ε / 2)])
  exact ⟨l, Z n, hl, locJoin_mono h4.le (by linarith [min_le_right δ (ε / 2)]) (by linarith) hn⟩

end IGBlueprint.Lib.RingStrands
