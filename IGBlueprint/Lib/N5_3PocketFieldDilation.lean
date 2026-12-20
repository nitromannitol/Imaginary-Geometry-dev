import IGBlueprint.Lib.N5_3PairedDilation
import IGBlueprint.Lib.N5_3PocketWordDilation
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_5J

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib InteractingSLE
open InteractingSLE.Sec7.Lemma725RefFull

private theorem scale_maps_H {a : ℝ} (ha : 0 < a) :
    MapsTo (fun z : ℂ => (a : ℂ)*z) H H := by
  intro z hz
  change 0 < ((a : ℂ)*z).im
  simpa [Complex.mul_im] using mul_pos ha hz

private theorem scale_inj_H {a : ℝ} (ha : 0 < a) :
    InjOn (fun z : ℂ => (a : ℂ)*z) H := by
  intro x _ y _ he
  exact mul_left_cancel₀ (by exact_mod_cast ha.ne') he

private theorem scale_diff (a : ℝ) : Differentiable ℂ (fun z : ℂ => (a : ℂ)*z) :=
  differentiable_id.const_mul (a : ℂ)

private theorem scale_near_real {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Tendsto (fun z : ℂ => (a : ℂ)*z) (𝓝[H] (x : ℂ)) (𝓝[H] ((a*x : ℝ) : ℂ)) := by
  have hm := scale_maps_H ha
  have hc : Continuous (fun z : ℂ => (a : ℂ)*z) := continuous_const.mul continuous_id
  have ht := (hc.continuousAt : ContinuousAt (fun z : ℂ => (a : ℂ)*z) (x : ℂ)).continuousWithinAt.tendsto_nhdsWithin hm
  simpa only [Complex.ofReal_mul] using ht

/-- Dilation of the chart corresponds to the same dilation of its complex
coordinate map and calibrated argument. -/
theorem chart_lift_dilation {c : Curve} {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c)
    {a : ℝ} (ha : 0 < a) (hs : p.side = q.side)
    (hchart : EqOn p.chart (q.chart ∘ dilation a) (closure half)) :
    EqOn (localCoord p.chart) (fun z => localCoord q.chart ((a : ℂ)*z)) H ∧
    EqOn p.arg (fun z => q.arg ((a : ℂ)*z)) H := by
  have hC : EqOn (localCoord p.chart) (fun z => localCoord q.chart ((a : ℂ)*z)) H := by
    intro z hz
    have h := hchart (N1_1.pt_mem_cl (le_of_lt hz))
    exact congrArg value h
  refine ⟨hC,?_⟩
  have hpL := hp.2.2.2.2.2.2.2.2.2.1
  have hqL := hq.2.2.2.2.2.2.2.2.2.1
  have hqD := (N4_5J.pocket_facts hq).1
  have hD := scale_diff a
  have hm := scale_maps_H ha
  have hq' : Lift H (localCoord p.chart) (fun z => q.arg ((a : ℂ)*z)) := by
    refine ⟨hqL.1.comp hD.continuous.continuousOn hm,?_⟩
    intro z hz
    have hd₁ := (hqD.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hm hz))).hasDerivAt
    have hd₂ : HasDerivAt (fun z : ℂ => (a : ℂ)*z) (a : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (a : ℂ)
    have hd := (hd₁.comp z hd₂).deriv
    have he := hC.deriv QuantumZipper.isOpen_H hz
    rw [he]
    change ArgOf (q.arg ((a : ℂ)*z)) (deriv (localCoord q.chart ∘ (fun z : ℂ => (a : ℂ)*z)) z)
    rw [hd]
    obtain ⟨hne,harg⟩ := hqL.2 _ (hm hz)
    refine ⟨mul_ne_zero hne (by exact_mod_cast ha.ne'),?_⟩
    rw [norm_mul,Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    calc
      _ = ((‖deriv (localCoord q.chart) ((a : ℂ)*z)‖ : ℂ)*cis (q.arg ((a : ℂ)*z)))*(a : ℂ) := congrArg (fun v : ℂ => v*(a : ℂ)) harg
      _ = _ := by ring
  have hconst : ∀ z ∈ H, ∀ u ∈ H, p.arg z-q.arg ((a : ℂ)*z) = p.arg u-q.arg ((a : ℂ)*u) := by
    have hc : ContinuousOn (fun z => p.arg z-q.arg ((a : ℂ)*z)) H := hpL.1.sub hq'.1
    have hmaps : MapsTo (fun z => p.arg z-q.arg ((a : ℂ)*z)) H N4_5.TT := by
      intro z hz
      obtain ⟨hne,hA⟩ := hpL.2 z hz
      obtain ⟨_,hB⟩ := hq'.2 z hz
      have he : cis (p.arg z) = cis (q.arg ((a : ℂ)*z)) :=
        mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hne) (hA.symm.trans hB)
      unfold cis at he
      obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
      have him := congrArg Complex.im hn
      simp [Complex.mul_im] at him
      have hdiff : p.arg z-q.arg ((a : ℂ)*z) = (n : ℝ)*(2*Real.pi) := by linarith
      change p.arg z-q.arg ((a : ℂ)*z) ∈ N4_5.TT
      rw [hdiff]; exact N4_5.mem_TT n
    exact fun z hz u hu => InteractingSLE.convex_H.isPreconnected.constant_of_mapsTo N4_5.isDiscrete_TT hc hmaps hz hu
  let x := p.side.sign
  have hx : x ∈ p.side.ray := by change 0 < p.side.sign*p.side.sign; rw [N6_6.sign_mul_self]; norm_num
  have hxq : a*x ∈ q.side.ray := by
    rw [←hs]
    change 0 < p.side.sign*(a*x)
    rw [mul_left_comm,N6_6.sign_mul_self, mul_one]
    exact ha
  have hla := hp.2.2.2.2.2.2.2.2.2.2 x hx
  have hlb := (hq.2.2.2.2.2.2.2.2.2.2 (a*x) hxq).comp (scale_near_real ha x)
  have hlim : Tendsto (fun z => p.arg z-q.arg ((a : ℂ)*z)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    simpa using hla.sub hlb
  haveI : NeBot (𝓝[H] (x : ℂ)) := N4_5X.nhdsWithin_QH_neBot x
  intro z hz
  have hlim' : Tendsto (fun u => p.arg u-q.arg ((a : ℂ)*u)) (𝓝[H] (x : ℂ))
      (𝓝 (p.arg z-q.arg ((a : ℂ)*z))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hconst z hz u hu
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim' hlim)

/-- Leo's dilation of the field is exactly the frozen pullback by the
inverse positive scaling, with zero additive correction. -/
theorem dilField_eq_pullAdd {a : ℝ} (ha : 0 < a) (g : HField) :
    dilField ha g = pullAdd hWin (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ)*z) (fun _ => 0) g := by
  have hm := scale_maps_H (inv_pos.2 ha)
  have hi := scale_inj_H (inv_pos.2 ha)
  have hd : DifferentiableOn ℂ (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ)*z) H := (scale_diff a⁻¹).differentiableOn
  obtain ⟨T,hTs,hTe,_,hTj⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) hd hi hm
    (show ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points hWin) from continuousOn_const)
  ext φ
  rw [dilField_apply,hTe]
  simp only [zero_mul,integral_zero,add_zero]
  congr 1
  ext z
  rw [pushTest_dilation_apply ha]
  by_cases hz : z ∈ H
  · have hy := scale_maps_H ha hz
    have hJ := hTj φ ((a : ℂ)*z) hy
    have hderiv : deriv (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ)*z) ((a : ℂ)*z) = ((a⁻¹ : ℝ) : ℂ) := by simp [deriv_const_mul_field]
    rw [hderiv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ha)] at hJ
    have hza : ((a⁻¹ : ℝ) : ℂ)*((a : ℂ)*z) = z := by rw [←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ ha.ne',Complex.ofReal_one,one_mul]
    rw [hza] at hJ
    field_simp [ha.ne'] at hJ
    linarith
  · have hy : (a : ℂ)*z ∉ H := by
      intro h
      apply hz
      change 0 < ((a : ℂ)*z).im at h
      have : 0 < a*z.im := by simpa [Complex.mul_im] using h
      exact pos_of_mul_pos_right this ha.le
    have hz' : z ∉ tsupport (T φ : ℂ → ℝ) := fun h => hz ((T φ).tsupport_subset h)
    have hy' : (a : ℂ)*z ∉ tsupport (φ : ℂ → ℝ) := fun h => hy (φ.tsupport_subset h)
    rw [image_eq_zero_of_notMem_tsupport hz',image_eq_zero_of_notMem_tsupport hy',mul_zero]

private theorem pullAdd_congr_on {U V : Window} {f g : ℂ → ℂ} {a b : ℂ → ℝ} (h : Fld U)
    (hfg : EqOn f g (points V)) (hab : EqOn a b (points V)) :
    pullAdd V f a h = pullAdd V g b h := by
  have hde := hfg.deriv V.isOpen
  have him := hfg.image_eq
  have hi (φ : Test V) : (∫ z, a z * φ z) = ∫ z, b z * φ z := by
    apply integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points V
    · rw [hab hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun ht => hz (φ.tsupport_subset ht)),mul_zero,mul_zero]
  unfold pullAdd
  congr 1
  funext k
  apply propext
  constructor
  · intro hk φ
    obtain ⟨ψ,hψ,hj,hv⟩ := hk φ
    refine ⟨ψ,him ▸ hψ,fun z hz => ?_,?_⟩
    · rw [← hfg hz,← hde hz]
      exact hj z hz
    · rwa [← hi]
  · intro hk φ
    obtain ⟨ψ,hψ,hj,hv⟩ := hk φ
    refine ⟨ψ,him.symm ▸ hψ,fun z hz => ?_,?_⟩
    · rw [hfg hz,hde hz]
      exact hj z hz
    · rwa [hi]

/-- Two calibrated charts of the same pocket send the full field to
each other by the exact positive dilation, with no added height. -/
theorem pocket_field_dilation {c : Curve} {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c)
    {a : ℝ} (ha : 0 < a) (hs : p.side = q.side)
    (hchart : EqOn p.chart (q.chart ∘ dilation a) (closure half)) (k : ℝ) (h : HField) :
    q.inPocket k h = dilField ha (p.inPocket k h) := by
  obtain ⟨hc,hl⟩ := chart_lift_dilation hp hq ha hs hchart
  obtain ⟨hd,hm,hi,_,hA⟩ := N4_5J.pocket_facts hp
  have hd' : DifferentiableOn ℂ (fun z : ℂ => ((a⁻¹ : ℝ) : ℂ)*z) H :=
    (scale_diff a⁻¹).differentiableOn
  have hi' := scale_inj_H (inv_pos.2 ha)
  have hm' := scale_maps_H (inv_pos.2 ha)
  rw [dilField_eq_pullAdd ha,N4_5J.inPocket_eq,N4_5J.inPocket_eq]
  rw [N4_6FieldCompose.pullAdd_comp hd hi hm (hA.const_mul _) hd' hi' hm' continuousOn_const]
  apply pullAdd_congr_on
  · intro z hz
    have he : (a : ℂ)*(((a⁻¹ : ℝ) : ℂ)*z) = z := by
      rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ ha.ne',Complex.ofReal_one,one_mul]
    change localCoord q.chart z = localCoord p.chart (((a⁻¹ : ℝ) : ℂ)*z)
    rw [hc (hm' hz)]
    simpa only [he]
  · intro z hz
    have he : (a : ℂ)*(((a⁻¹ : ℝ) : ℂ)*z) = z := by
      rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ ha.ne',Complex.ofReal_one,one_mul]
    change -chi k*q.arg z = -chi k*p.arg (((a⁻¹ : ℝ) : ℂ)*z)+0
    rw [hl (hm' hz)]
    simpa only [he,add_zero]

end IGBlueprint.Lib.N5_3
