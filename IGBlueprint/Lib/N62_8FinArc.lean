import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 62.8: the frozen pieces of curves as changes of time

`exists_wall`: the frozen clause on the bank gives an increasing clock of the wall over the whole base.
`exists_incoming`: a common incoming piece of the frozen form gives a clock near the visit.
`continues_of`: a clock after the visit gives the frozen conclusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin

variable {d : Receiver} {a b : Passage}

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem isCompact_rim (d : Receiver) : IsCompact d.rim := isClosed_closure.isCompact

theorem cap_points (d : Receiver) : points d.cap = H ∩ ball (d.center : ℂ) d.radius := by
  have ho : IsOpen (H ∩ ball (d.center : ℂ) d.radius) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  exact ho.interior_eq

/-- The closed half disc lies in the rim. -/
theorem mem_rim {z : ℂ} (h0 : 0 < d.radius) (hz : 0 ≤ z.im) (hd : ‖z - d.center‖ ≤ d.radius) :
    pt z ∈ d.rim := by
  set p : ℂ := (d.center : ℂ) + (d.radius / 2 : ℝ) * Complex.I with hp
  have hpi : p.im = d.radius / 2 := by simp [hp]
  have hpn : ‖p - d.center‖ = d.radius / 2 := by
    rw [hp, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hc : Continuous fun e : ℝ => pt (z + (e : ℂ) * (p - z)) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have h1 : Tendsto (fun e : ℝ => pt (z + (e : ℂ) * (p - z))) (𝓝[>] 0) (𝓝 (pt z)) := by
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
  refine ⟨_, ?_, rfl⟩
  rw [cap_points]
  refine ⟨?_, ?_⟩
  · show 0 < (z + (e : ℂ) * (p - z)).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, hpi]
    nlinarith [he.1, he.2, mul_nonneg (sub_nonneg.2 he.2.le) hz]
  · rw [mem_ball, dist_eq_norm, show z + (e : ℂ) * (p - z) - d.center =
      ((1 - e : ℝ) : ℂ) * (z - d.center) + (e : ℂ) * (p - d.center) by push_cast; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hpn,
      Real.norm_of_nonneg (by linarith [he.2] : (0 : ℝ) ≤ 1 - e), Real.norm_of_nonneg he.1.le]
    nlinarith [he.1, he.2, mul_le_mul_of_nonneg_left hd (sub_nonneg.2 he.2.le)]

theorem real_mem_rim {x : ℝ} (hx : x ∈ Icc (d.center - d.radius) (d.center + d.radius)) (h0 : 0 < d.radius) :
    realPt x ∈ d.rim := by
  refine mem_rim h0 (by simp) ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-- The image of the rim is finite. -/
theorem F_eq {U : Window} (h : MapsTo d.F d.rim (onSphere U)) {p : Sph} (hp : p ∈ d.rim) :
    d.F p = pt (value (d.F p)) := by
  obtain ⟨z, -, hz⟩ := h hp
  rw [← hz]; rfl

theorem value_mem {U : Window} (h : MapsTo d.F d.rim (onSphere U)) {p : Sph} (hp : p ∈ d.rim) :
    value (d.F p) ∈ points U := by
  obtain ⟨z, hz, h'⟩ := h hp
  rw [← h']; exact hz

theorem value_cont {U : Window} (h : MapsTo d.F d.rim (onSphere U)) (hc : ContinuousOn d.F d.rim)
    {α : ℝ → Sph} {S : Set ℝ} (hα : ContinuousOn α S) (hm : MapsTo α S d.rim) :
    ContinuousOn (fun x => value (d.F (α x))) S := by
  have h1 : ContinuousOn (fun x => d.F (α x)) S := hc.comp hα hm
  rw [show (fun x => d.F (α x)) = d.F ∘ α from rfl] at h1
  intro x hx
  have h2 := h1 x hx
  rw [ContinuousWithinAt, Function.comp_apply, F_eq h (hm hx)] at h2
  have h3 : ContinuousAt value (pt (value (d.F (α x)))) :=
    OnePoint.continuousAt_coe.2 continuousAt_id
  exact h3.tendsto.comp h2

/-- Mapping an arc which stays in the rim. -/
theorem map_arc {U : Window} (h : MapsTo d.F d.rim (onSphere U)) (hc : ContinuousOn d.F d.rim)
    {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) (hm : MapsTo f unitInterval d.rim) :
    (Curve.ofFun f).map d.F = Curve.ofFun fun u => pt (value (d.F (f u))) := by
  have e1 : Curve.ofFun f =
      Curve.ofRaw ⟨fun u => f u, hf.comp_continuous continuous_subtype_val Subtype.prop⟩ :=
    N1_2.ofFun_eq_ofRaw fun _ => rfl
  rw [e1, N17_2Chart.map_ofRaw (isCompact_rim d) (fun u => hm u.2) hc]
  symm
  exact N1_2.ofFun_eq_ofRaw fun u => F_eq h (hm u.2)

theorem base_eq {x : ℝ} (hx : x ∈ d.base) :
    d.s.sign * (x - d.center) ∈ Ioo (-d.radius) d.radius := by
  cases h : d.s <;> simp only [Side.sign] <;> constructor <;> linarith [hx.1, hx.2]

/-- **The wall as a change of time over the base.** -/
theorem exists_wall {U : Window} (h0 : 0 < d.radius) (hF : ContinuousOn d.F d.rim) (hi : InjOn d.F d.rim)
    (hm : MapsTo d.F d.rim (onSphere U)) (ha : IsPath a)
    (hw : ∃ u ∈ a.I, ∃ v ∈ a.I, u < v ∧ Icc u v ⊆ a.I ∧ InjOn a.pos (Icc u v) ∧ d.bankArc = a.piece u v) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ d.base ∧ StrictMonoOn (fun x => d.s.sign * ρ x) d.base ∧
      ∀ x ∈ d.base, ρ x ∈ a.I ∧ d.F (realPt x) = pt (a.pos (ρ x)) := by
  obtain ⟨u, hu, v, hv, huv, hI, hinj, he⟩ := hw
  set r := d.radius with hr
  set f : ℝ → Sph := fun y => realPt (d.center + d.s.sign * y) with hf
  have hfc : Continuous f := OnePoint.continuous_coe.comp (by fun_prop)
  have hfm : MapsTo f (Icc (-r) r) d.rim := fun y hy => by
    refine real_mem_rim ?_ h0
    cases h : d.s <;> simp only [Side.sign] <;> constructor <;> linarith [hy.1, hy.2]
  set α : ℝ → ℂ := fun y => value (d.F (f y)) with hα
  have hαc : ContinuousOn α (Icc (-r) r) := value_cont hm hF hfc.continuousOn hfm
  have hαi : InjOn α (Icc (-r) r) := fun p hp q hq hpq => by
    have h1 : d.F (f p) = d.F (f q) := by rw [F_eq hm (hfm hp), F_eq hm (hfm hq)]; exact congrArg pt hpq
    have h2 := Complex.ofReal_injective (pt_inj (hi (hfm hp) (hfm hq) h1))
    have h3 := congrArg (d.s.sign * ·) (add_left_cancel h2)
    simpa only [← mul_assoc, sign_sq, one_mul] using h3
  have h1 : d.bankArc = arc α (-r) r := by
    have hl : linePiece (d.center - d.s.sign * r) (d.center + d.s.sign * r) =
        Curve.ofFun fun t => f (-r + (r - -r) * t) := by
      refine N1_2.ofFun_congr fun t _ => ?_
      rw [hf]; dsimp only; congr 1; ring
    have hs : ∀ t ∈ unitInterval, -r + (r - -r) * t ∈ Icc (-r) r := fun t ht =>
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hq : Continuous fun t => f (-r + (r - -r) * t) := hfc.comp (by fun_prop)
    rw [Receiver.bankArc, ← hr, hl, map_arc hm hF hq.continuousOn fun t ht => hfm (hs t ht)]
    rfl
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := follow_of_piece (a := ⟨univ, α, fun _ _ => 0, 0⟩) (b := a)
    (show -r < r by linarith) huv hαc (ha.cont.mono hI) hαi hinj (h1.symm.trans he)
  have hb : ∀ x ∈ d.base, d.s.sign * (x - d.center) ∈ Icc (-r) r := fun x hx =>
    Ioo_subset_Icc_self (base_eq hx)
  refine ⟨fun x => σ (d.s.sign * (x - d.center)), s1.comp (by fun_prop) hb, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · intro x hx y hy hxy
    cases h : d.s <;> rw [h] at hb <;> simp only [Side.sign] at hb ⊢
    · have := s2 (hb y hy) (hb x hx) (by linarith)
      linarith
    · have := s2 (hb x hx) (hb y hy) (by linarith)
      linarith
  · refine hI ⟨?_, ?_⟩
    · rw [← s3]; exact s2.monotoneOn ⟨le_rfl, by linarith⟩ (hb x hx) (hb x hx).1
    · rw [← s4]; exact s2.monotoneOn (hb x hx) ⟨by linarith, le_rfl⟩ (hb x hx).2
  · have h2 := s5 _ (hb x hx)
    have h3 : f (d.s.sign * (x - d.center)) = realPt x := by
      rw [hf]; dsimp only; rw [← mul_assoc, sign_sq]; congr 1; ring
    have h4 : a.pos (σ (d.s.sign * (x - d.center))) = α (d.s.sign * (x - d.center)) := h2
    rw [h4, hα]; dsimp only
    rw [h3]
    exact F_eq hm (real_mem_rim ⟨hx.1.le, hx.2.le⟩ h0)

end IGBlueprint.Lib.N62_8Fin
