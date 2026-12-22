import IGBlueprint.Lib.N6_5FinSide

/-!
# Node 6.5: the side factors as measurable functions, and the two symmetries

* `sym_exchange`, `sym_mirror`;
* `sideD_exchange`, `sideD_mirror`;
* `Dv x`, `Tv k l`: everywhere positive measurable versions of `sideD · x` and `sideTilt k l`,
  equal to them on typical chords.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N9_8 (ispec)

theorem inv_upper {z : ℂ} (hz : z ∈ H) : -z⁻¹ ∈ H := by
  have h : 0 < z.im := hz
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h (Complex.normSq_pos.2 fun h0 => by rw [h0] at h; simp at h)

theorem upper_ne {z : ℂ} (hz : z ∈ H) : z ≠ 0 := by
  rintro rfl
  have : (0 : ℝ) < (0 : ℂ).im := hz
  simp at this

theorem sym_exchange : Sym exchange (fun x => -x⁻¹) (fun x => (x ^ 2)⁻¹) where
  inv := N3_2.exchange_exchange
  cont := N17_2Rev.continuous_exchange
  upper := N17_2Raw.mapsTo_exchange_half
  real x hx := by
    show exchange (pt (x : ℂ)) = pt _
    rw [N6_3.exchange_pt (by exact_mod_cast hx)]
    push_cast; rfl
  sign x hx s hs := by
    have : -s * -x⁻¹ = (s * x) * (x⁻¹ * x⁻¹) := by field_simp
    rw [this]
    exact mul_pos hs (mul_self_pos.2 (inv_ne_zero hx))
  one σ := by cases σ <;> norm_num [Side.sign]
  zero := Or.inr N6_3.exchange_zero
  infty := Or.inl N6_3.exchange_pole
  hol F hF hm := by
    refine ⟨fun z => -(F (-z⁻¹))⁻¹, ?_, fun z hz => ⟨-z⁻¹, inv_upper hz,
      N6_3.exchange_pt (upper_ne hz), N6_3.exchange_pt (upper_ne (hm (inv_upper hz)))⟩⟩
    have h1 : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) H := fun z hz =>
      ((differentiableAt_inv (upper_ne hz)).neg).differentiableWithinAt
    exact ((hF.comp h1 fun z hz => inv_upper hz).inv fun z hz =>
      upper_ne (hm (inv_upper hz))).neg
  der x hx := by
    have h1 : HasDerivAt (fun y : ℝ => -y⁻¹) (-(-(x ^ 2)⁻¹)) x := (hasDerivAt_inv hx).neg
    rwa [neg_neg] at h1
  scal x hx σ := by
    have h1 : (σ.sign ^ 2)⁻¹ = 1 := by cases σ <;> norm_num [Side.sign]
    have h2 : (0 : ℝ) < x ^ 2 := by positivity
    refine ⟨?_, by rw [h1, mul_one]; exact inv_pos.2 h2⟩
    rw [h1, mul_one, abs_neg, abs_inv, ← sq_abs x]
    have := abs_pos.2 hx
    field_simp

theorem mirror_upper {z : ℂ} (hz : z ∈ H) : -(star z) ∈ H := by
  have h : 0 < z.im := hz
  show 0 < (-(star z)).im
  simpa using h

theorem sym_mirror : Sym mirror (fun x => -x) (fun _ => -1) where
  inv := N1_1.mirror_mirror
  cont := N1_1.iso_mirror.continuous
  upper := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, mirror_upper hz, rfl⟩
  real x hx := by
    show mirror (pt (x : ℂ)) = pt _
    rw [N1_1.mirror_pt]
    simp
  sign x hx s hs := by linarith
  one σ := rfl
  zero := Or.inl (by rw [N1_1.mirror_pt]; simp)
  infty := Or.inr N1_1.mirror_pole
  hol F hF hm := by
    refine ⟨fun z => -(star (F (-(star z)))), ?_, fun z hz => ⟨-(star z), mirror_upper hz,
      N1_1.mirror_pt z, N1_1.mirror_pt _⟩⟩
    intro z hz
    have hO : IsOpen (IGBlueprint.H) := N1_1.isOpen_H
    have h1 : DifferentiableAt ℂ F (-(star z)) :=
      hF.differentiableAt (hO.mem_nhds (mirror_upper hz))
    have h2 : DifferentiableAt ℂ (fun u : ℂ => F (-u)) (star z) := by
      have h1' : DifferentiableAt ℂ F ((fun u : ℂ => -u) (star z)) := h1
      exact h1'.comp (star z) differentiableAt_id.neg
    have h3 := h2.star_star
    rw [star_star] at h3
    exact h3.neg.differentiableWithinAt
  der x _ := by
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    exact h1
  scal x _ σ := by norm_num

/-- The side derivative under the end exchange. -/
theorem sideD_exchange {c : Curve} (hc : Good c) {x : ℝ} (hx0 : x ≠ 0) (hx : realPt x ∉ c.trace) :
    sideD (changeEnds c) (-x⁻¹) = sideD c x :=
  sideD_sym sym_exchange (N6_6Pocket.trace_changeEnds c) hc (good_changeEnds hc) hx0 hx

theorem good_mirror {c : Curve} (hc : Good c) : Good (c.map mirror) := by
  have hi := sym_mirror.inj
  have hf := N1_1.iso_mirror.continuous
  have ht := N7_1C.trace_map c hf
  have e : c.map mirror = Curve.ofRaw (N1_1.rawMap N1_1.iso_mirror c.rep) := by
    rw [N1_1.map_eq_cmap N1_1.iso_mirror]
    conv_lhs => rw [← N1_2.ofRaw_rep (N4_3Rep.hasRep c)]
    rw [N1_1.cmap_ofRaw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]
    exact N4_5B.simple_ofRaw fun i j h => N7_1C.injective_rep hc.1 (hi h)
  · rw [e, N4_3Rep.start_ofRaw]
    show mirror (c.rep 0) = pt 0
    rw [N7_1C.rep_zero, show c.run 0 = pt 0 from hc.2.1, N1_1.mirror_pt]; simp
  · rw [e, N4_3Rep.finish_ofRaw]
    show mirror (c.rep 1) = pole
    rw [N7_1C.rep_one, show c.run 1 = pole from hc.2.2.1, N1_1.mirror_pole]
  · rw [ht]
    exact (image_mono hc.2.2.2).trans sym_mirror.closed.image_subset

theorem sideD_mirror {c : Curve} (hc : Good c) {x : ℝ} (hx0 : x ≠ 0) (hx : realPt x ∉ c.trace) :
    sideD (c.map mirror) (-x) = sideD c x :=
  sideD_sym sym_mirror (N7_1C.trace_map c N1_1.iso_mirror.continuous) hc (good_mirror hc) hx0 hx

section Measurable
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- The side of a real point. -/
def sideOf (x : ℝ) : Side := if 0 < x then .right else .left

theorem sideOf_sign {x : ℝ} (hx : x ≠ 0) : (sideOf x).sign * |x| = x := by
  unfold sideOf
  rcases hx.lt_or_gt with h | h
  · rw [ite_eq_right h.not_gt, abs_of_neg h]; simp [Side.sign]
  · rw [ite_eq_left h, abs_of_pos h]; simp [Side.sign]

/-- The real coordinate of the incident chart at `x`. -/
def coord (x : ℝ) (u : ℝ) (c : Curve) : ℝ :=
  (value (N3_2.fillChart (markChart (sideOf x) |x| c) (realPt u))).re

theorem measurable_coord (x u : ℝ) : Measurable (coord x u) := by
  have e : coord x u = fun c : Curve => (value (markChart (sideOf x) |x| c
      ⟨realPt u, N9_8.realPt_mem_closure_half u⟩)).re := by
    funext c
    unfold coord
    rw [N3_2.fill_at _ (N9_8.realPt_mem_closure_half u)]
  rw [e]
  have h1 : Measurable fun f : N3_2.BankMap => f ⟨realPt u, N9_8.realPt_mem_closure_half u⟩ :=
    (continuous_eval_const _).measurable
  exact Complex.measurable_re.comp (N1_1.measurable_value.comp (h1.comp (measurable_markChart _ _)))

/-- A measurable version of the side derivative. -/
def Dv (x : ℝ) (c : Curve) : ℝ :=
  let y := |x| / limsup (fun n : ℕ => ((n : ℝ) + 1) *
    (coord x ((sideOf x).sign + ((n : ℝ) + 1)⁻¹) c - coord x (sideOf x).sign c)) atTop
  if 0 < y then y else 1

theorem Dv_pos (x : ℝ) (c : Curve) : 0 < Dv x c := by
  unfold Dv
  simp only
  split_ifs with h
  · exact h
  · exact one_pos

theorem measurable_Dv (x : ℝ) : Measurable (Dv x) := by
  have h1 : Measurable fun c : Curve => |x| / limsup (fun n : ℕ => ((n : ℝ) + 1) *
      (coord x ((sideOf x).sign + ((n : ℝ) + 1)⁻¹) c - coord x (sideOf x).sign c)) atTop :=
    measurable_const.div (Measurable.limsup fun n => measurable_const.mul
      ((measurable_coord x _).sub (measurable_coord x _)))
  exact Measurable.ite (measurableSet_lt measurable_const h1) h1 measurable_const

theorem Dv_eq {c : Curve} (hc : Good c) {x : ℝ} (hx0 : x ≠ 0) (hx : realPt x ∉ c.trace) :
    Dv x c = sideD c x := by
  obtain ⟨p, hp⟩ := exists_pocket hc hx
  obtain ⟨d, hd, h1, h2⟩ := sideD_deriv hp
  have hp' : ispec c ((sideOf x).sign * |x|) p := by rw [sideOf_sign hx0]; exact hp
  obtain ⟨hs, hch⟩ := markChart_spec hc (abs_pos.2 hx0) hp'
  have hco : ∀ u, coord x u c = p.atReal u := fun u => by
    unfold coord
    rw [hch (N9_8.realPt_mem_closure_half u)]
    rfl
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
      (coord x ((sideOf x).sign + ((n : ℝ) + 1)⁻¹) c - coord x (sideOf x).sign c)) atTop (𝓝 d) := by
    have h3 := hasDerivAt_iff_tendsto_slope_zero.1 h1
    have h4 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · exact tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      · exact inv_ne_zero (by positivity)
    refine (h3.comp h4).congr fun n => ?_
    simp only [Function.comp_apply, inv_inv, smul_eq_mul, hco, hs]
  have hpos : 0 < |x| / d := div_pos (abs_pos.2 hx0) hd
  unfold Dv
  simp only [hlim.limsup_eq]
  rw [ite_eq_left hpos, h2]

/-- A positive measurable version of the side factor. -/
def Tv (k : ℝ) (l : Marks) (c : Curve) : ℝ :=
  ∏ i : Fin l.length, if (l.get i).1 = 0 then 1 else
    Dv (-((l.get i).1)⁻¹) c ^ reversalExponent k (-(l.get i).2)

theorem Tv_pos (k : ℝ) (l : Marks) (c : Curve) : 0 < Tv k l c :=
  Finset.prod_pos fun i _ => by
    split_ifs
    · exact one_pos
    · exact Real.rpow_pos_of_pos (Dv_pos _ _) _

theorem measurable_Tv (k : ℝ) (l : Marks) : Measurable (Tv k l) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  by_cases h : (l.get i).1 = 0
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact (measurable_Dv _).pow_const _

end Measurable

theorem Tv_eq {k : ℝ} {l : Marks} {c : Curve} (hc : Good c)
    (h : ∀ m ∈ l, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ c.trace) : Tv k l c = sideTilt k l c := by
  unfold Tv sideTilt
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h0 : (l.get i).1 = 0
  · simp only [h0, ite_true]
  · simp only [h0, ite_false]
    rw [Dv_eq hc (neg_ne_zero.2 (inv_ne_zero h0)) (h _ (List.get_mem l i) h0)]

end IGBlueprint.Lib.N6_5Fin
