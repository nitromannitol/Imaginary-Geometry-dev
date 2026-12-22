import IGBlueprint.Lib.N4_6RandomMap
import IGBlueprint.Lib.N27_1CurveSplit
import IGBlueprint.Lib.N27_1OpeningLift

/-! # 27.1 board draft (igc-c2): mapping a decoded segment back to the plane

The cap step `CapStep.capStepDecoder` appends `ofRaw (rawImage (F c) (D …))` to the prefix `c`.
`rawImage` maps the constant-speed representative of the decoded curve. These lemmas show that
the result is the image of *any* raw parametrisation of the decoded curve (`ofRaw_rawImage`). So
the appended curve is computed from the decoded segment's natural parametrisation:

* `trace_ofRaw_subset`: the trace of `ofRaw p` is the range of `p`;
* `ofRaw_rawImage`: `ofRaw (rawImage f (ofRaw p)) = ofRaw (f ∘ p)`;
* `ofRaw_rawImage_ofFun`: the same for a curve given by `ofFun`;
* `mapBack_tip`: through the opening map `o.f` and the stop chart, the opening-coordinate tip goes
  back to the plane ray (`PlaneGrowth.step`, `OpeningLift.f_inv`).

Board only, not compiled before b65. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

namespace MapBack

local notation "I" => unitInterval

/-- The trace of a reparametrised raw curve is the range of the raw curve (given positive length). -/
theorem trace_ofRaw_subset {p : RawCurve} (hL : 0 < Curve.clock p 1) {K : Set Sph}
    (hK : ∀ u, p u ∈ K) : (Curve.ofRaw p).trace ⊆ K := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨w, hw⟩ := N4_3Rep.Phi_surj p hL ⟨x, hx⟩
  have h := N15_1.run_ofRaw_Phi hL w
  rw [hw] at h
  have h' : (Curve.ofRaw p).run x = p w := h
  rw [h']
  exact hK w

/-- The image raw curve of `p` under `f`, for `p` inside the domain `K`. -/
def imageRaw {K : Set Sph} (f : C(K, Sph)) (p : RawCurve) (hp : ∀ u, p u ∈ K) : RawCurve :=
  ⟨fun u => f ⟨p u, hp u⟩, f.continuous.comp (p.continuous.subtype_mk _)⟩

/-- **Mapping commutes with reparametrisation.** -/
theorem ofRaw_rawImage {K : Set Sph} (f : C(K, Sph)) {p : RawCurve} (hL : 0 < Curve.clock p 1)
    (hp : ∀ u, p u ∈ K) :
    Curve.ofRaw (N4_6RandomMap.rawImage f (Curve.ofRaw p)) = Curve.ofRaw (imageRaw f p hp) := by
  have htr : (Curve.ofRaw p).trace ⊆ K := trace_ofRaw_subset hL hp
  have hraw : N4_6RandomMap.rawImage f (Curve.ofRaw p) =
      ⟨fun u => f ⟨(Curve.ofRaw p).rep u, htr (N17_2Chart.rep_mem_trace _ u)⟩,
        f.continuous.comp ((Curve.ofRaw p).rep.continuous.subtype_mk _)⟩ := by
    unfold N4_6RandomMap.rawImage
    rw [dif_pos htr]
    try rfl
  rw [hraw]
  symm
  refine N6_3.ofRaw_comp_mono (CurveSplit.continuous_Phi p) (N4_3Rep.Phi_mono p)
    (N4_3Rep.Phi_zero p hL) (N4_3Rep.Phi_one p hL) fun u => ?_
  show f ⟨p u, hp u⟩ =
    f ⟨(Curve.ofRaw p).rep (N4_3Rep.Phi p u), htr (N17_2Chart.rep_mem_trace _ _)⟩
  exact congrArg (fun x => f x) (Subtype.ext (N1_1.rep_ofRaw_Phi hL u).symm)

/-- **Mapping a curve given by a function.** If `q` is a raw curve agreeing with `g` on `[0, 1]`,
staying in `K`, and `f ∘ q` agrees with `g'`, then the mapped curve of `ofFun g` is `ofFun g'`. -/
theorem ofRaw_rawImage_ofFun {K : Set Sph} (f : C(K, Sph)) {g g' : ℝ → Sph} {q : RawCurve}
    (hq : ∀ u : I, q u = g u) (hL : 0 < Curve.clock q 1) (hK : ∀ u, q u ∈ K)
    (hfg : ∀ u : I, f ⟨q u, hK u⟩ = g' u) :
    Curve.ofRaw (N4_6RandomMap.rawImage f (Curve.ofFun g)) = Curve.ofFun g' := by
  rw [N1_2.ofFun_eq_ofRaw hq, ofRaw_rawImage f hL hK]
  exact (N1_2.ofFun_eq_ofRaw (q := imageRaw f q hK) fun u => hfg u).symm

/-- **The tip goes back to the ray.** At a stop `s` of a plane ray, with `r = e.inward s`, the
opening-coordinate tip `o.inv (r.tip t)` is sent by `o.f` then the stop chart to `e.η (s + t)`,
when the tip avoids the pole image. -/
theorem mapBack_tip (o : Opening) (hz : 0 < o.z.im) (e : PlaneRay) (s : ℝ) {t : NNReal}
    (hstep : e.step s t) (hne : (e.inward s).tip t ≠ o.poleImage) :
    e.inv s (pt (o.f (o.inv ((e.inward s).tip t)))) = pt (e.η (s + t)) := by
  rw [OpeningLift.f_inv o hz hne]
  exact hstep.2.1

/-- **The inward path at any stop is good** (`N20_1P.inward_good` at a general cut `s`): a
continuous driver, a valid radial path and infinite life, on a generated ray. -/
theorem inward_good_at {a : PlaneRay} (hg : a.generated) (s : ℝ) :
    Continuous (a.inward s).W ∧ (a.inward s).valid ∧ (a.inward s).life = ⊤ := by
  have hU : Continuous a.U := continuous_iff_continuousAt.2 fun u =>
    ((hg (u + 1)).2.1 u (by simp)).continuousAt (Iic_mem_nhds (by linarith))
  have hW : Continuous (a.inward s).W := by
    show Continuous fun t : ℝ≥0 => a.w s - (a.U (s + t) - a.U s)
    fun_prop
  refine ⟨hW, ⟨?_, fun t _ => ?_⟩, rfl⟩
  · have hu : {t : ℝ≥0 | (t : ENNReal) < (a.inward s).life} = univ := by
      ext t; simp [PlaneRay.inward]
    rw [hu, continuousOn_univ, continuous_iff_continuousAt]
    intro t₀
    obtain ⟨-, -, -, hs⟩ := hg (s + t₀ + 1)
    have hc := (hs s (by linarith [t₀.coe_nonneg])).2.2.1
    refine hc.continuousAt ?_
    have : {u : ℝ≥0 | s + u ≤ s + t₀ + 1} = Iic (t₀ + 1) := by
      ext u
      show s + (u : ℝ) ≤ s + t₀ + 1 ↔ u ≤ t₀ + 1
      rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
      constructor <;> intro h <;> linarith
    rw [this]
    exact Iic_mem_nhds (lt_add_one t₀)
  · obtain ⟨-, -, -, hs⟩ := hg (s + t)
    exact ((hs s (le_add_of_nonneg_right t.coe_nonneg)).2.2.2 t le_rfl).1

/-- The tip of the inward path at a stop is continuous. -/
theorem continuous_inward_tip {a : PlaneRay} (hg : a.generated) (s : ℝ) :
    Continuous (a.inward s).tip := by
  obtain ⟨-, hv, hl⟩ := inward_good_at hg s
  have h := hv.1
  rw [hl] at h
  have hu : {t : ℝ≥0 | (t : ENNReal) < ⊤} = univ := by
    ext t
    simp
  rwa [hu, continuousOn_univ] at h

/-- On the unit interval the clipped time `(T u)₊` is at most `T`. -/
theorem toNNReal_mul_le (T : ℝ≥0) (u : I) : ((T : ℝ) * (u : ℝ)).toNNReal ≤ T := by
  rw [Real.toNNReal_le_iff_le_coe]
  exact mul_le_of_le_one_right T.2 u.2.2

/-- The opening-coordinate edge function is continuous when the tip avoids the pole image. -/
theorem continuous_edgeFun (o : Opening) (r : Radial) (T : ℝ≥0) (htc : Continuous r.tip)
    (hne : ∀ t ≤ T, r.tip t ≠ o.poleImage) :
    Continuous fun u : I => pt (o.inv (r.tip ((T : ℝ) * (u : ℝ)).toNNReal)) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have h1 : Continuous fun u : I => r.tip ((T : ℝ) * (u : ℝ)).toNNReal :=
    htc.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val))
  refine hpt.comp (continuous_iff_continuousAt.2 fun u => ?_)
  exact (OpeningLift.continuousAt_inv o (hne _ (toNNReal_mul_le T u))).comp_of_eq
    h1.continuousAt rfl

/-- The raw edge curve (the natural parametrisation of `o.toEdge N r`). -/
def edgeRaw (o : Opening) (N : Nest) (r : Radial) (htc : Continuous r.tip)
    (hne : ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage) : RawCurve :=
  ⟨fun u => pt (o.inv (r.tip (((o.exitClock N r : ℝ) * u).toNNReal))),
    continuous_edgeFun o r _ htc hne⟩

theorem toEdge_eq_ofRaw (o : Opening) (N : Nest) (r : Radial) (htc : Continuous r.tip)
    (hne : ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage) :
    o.toEdge N r = Curve.ofRaw (edgeRaw o N r htc hne) :=
  N1_2.ofFun_eq_ofRaw fun _ => rfl

/-- **The mapped decoded segment is the plane segment.** At a stop `s` of a generated ray, a map
`F` on a compact `K ∋` edge points that acts as `x ↦ e.inv s (pt (o.f (value x)))` sends the
opening-coordinate edge curve `o.toEdge N (e.inward s)` to the plane curve
`u ↦ e.η (s + (T u)₊)`, `T` the exit clock. -/
theorem mapped_toEdge (o : Opening) (hz : 0 < o.z.im) (N : Nest) {e : PlaneRay}
    (hg : e.generated) (s : ℝ)
    (hne : ∀ t ≤ o.exitClock N (e.inward s), (e.inward s).tip t ≠ o.poleImage)
    {K : Set Sph} (F : C(K, Sph))
    (hK : ∀ u, edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne u ∈ K)
    (hF : ∀ x : K, F x = e.inv s (pt (o.f (value (x : Sph)))))
    (hL : 0 < Curve.clock (edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne) 1) :
    Curve.ofRaw (N4_6RandomMap.rawImage F (o.toEdge N (e.inward s))) =
      Curve.ofFun fun u => pt (e.η (s + ((o.exitClock N (e.inward s) : ℝ) * u).toNNReal)) := by
  show Curve.ofRaw (N4_6RandomMap.rawImage F (Curve.ofFun fun t =>
    pt (o.inv ((e.inward s).tip (((o.exitClock N (e.inward s) : ℝ) * t).toNNReal))))) = _
  refine ofRaw_rawImage_ofFun F (q := edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne)
    (fun _ => rfl) hL hK fun u => ?_
  rw [hF]
  obtain ⟨-, -, -, hs⟩ := hg (s + ((o.exitClock N (e.inward s) : ℝ) * u).toNNReal)
  have hstep := (hs s (le_add_of_nonneg_right NNReal.zero_le_coe)).2.2.2
    ((o.exitClock N (e.inward s) : ℝ) * u).toNNReal le_rfl
  exact mapBack_tip o hz e s hstep (hne _ (toNNReal_mul_le _ u))

/-- The clipped tip curve is the frozen portion `e.portion s (s + T)` for `T ≥ 0`. -/
theorem ofFun_tip_eq_portion (e : PlaneRay) (s T : ℝ) (hT : 0 ≤ T) :
    Curve.ofFun (fun u : ℝ => pt (e.η (s + ((T * u).toNNReal : ℝ)))) = e.portion s (s + T) := by
  show _ = Curve.ofFun fun u => pt (e.η (s + (s + T - s) * u))
  apply CurveSplit.ofFun_congr_I
  intro u
  have h1 : ((T * (u : ℝ)).toNNReal : ℝ) = T * u := Real.coe_toNNReal _ (mul_nonneg hT u.2.1)
  have h2 : s + T - s = T := by ring
  show pt (e.η (s + ((T * (u : ℝ)).toNNReal : ℝ))) = pt (e.η (s + (s + T - s) * u))
  rw [h1, h2]

/-- **The appended segment is the ray portion between the stop and the exit.** -/
theorem mapped_toEdge_portion (o : Opening) (hz : 0 < o.z.im) (N : Nest) {e : PlaneRay}
    (hg : e.generated) (s : ℝ)
    (hne : ∀ t ≤ o.exitClock N (e.inward s), (e.inward s).tip t ≠ o.poleImage)
    {K : Set Sph} (F : C(K, Sph))
    (hK : ∀ u, edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne u ∈ K)
    (hF : ∀ x : K, F x = e.inv s (pt (o.f (value (x : Sph)))))
    (hL : 0 < Curve.clock (edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne) 1) :
    Curve.ofRaw (N4_6RandomMap.rawImage F (o.toEdge N (e.inward s))) =
      e.portion s (s + (o.exitClock N (e.inward s) : ℝ)) := by
  rw [mapped_toEdge o hz N hg s hne F hK hF hL]
  exact ofFun_tip_eq_portion e s _ (o.exitClock N (e.inward s)).coe_nonneg

/-- **The tip of a valid radial path stays in the closed disc.** -/
theorem tip_norm_le_one {r : Radial} (hv : r.valid) (hl : r.life = ⊤) (t : ℝ≥0) :
    ‖r.tip t‖ ≤ 1 := by
  have hd : diskGenerated r.W t := hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top)
  obtain ⟨hc, -, hbij, -, -, hU⟩ := hd
  have hcl : closure D = Metric.closedBall (0 : ℂ) 1 := closure_ball (0 : ℂ) one_ne_zero
  have hcis : cis (r.W t) ∈ closure D := by
    rw [hcl, Metric.mem_closedBall, dist_zero_right]
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I]
    try exact le_rfl
  have h1 : radialInv r.W t (cis (r.W t)) ∈ closure (radialInv r.W t '' D) :=
    hc.image_closure (mem_image_of_mem _ hcis)
  have hsub : radialInv r.W t '' D ⊆ D := by
    rw [hbij.image_eq, hU]
    exact (connectedComponentIn_subset _ _).trans diff_subset
  have h2 := closure_mono hsub h1
  rw [hcl, Metric.mem_closedBall, dist_zero_right] at h2
  exact h2

/-- **Edge points are finite closed-upper-half-plane points**, given that the tip avoids the pole
image (`MapBackCode`'s condition on `K`). -/
theorem edge_mem_upper (o : Opening) (hz : 0 < o.z.im) {r : Radial} (hv : r.valid)
    (hl : r.life = ⊤) (t : ℝ≥0) (hne : r.tip t ≠ o.poleImage) :
    ∃ w : ℂ, pt (o.inv (r.tip t)) = pt w ∧ 0 ≤ w.im :=
  ⟨o.inv (r.tip t), rfl, OpeningLift.im_inv_nonneg o hz (tip_norm_le_one hv hl t) hne⟩

end MapBack

end IGBlueprint.Lib.N27_1
