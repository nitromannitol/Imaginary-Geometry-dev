import IGBlueprint.Lib.N5_3ChartAt
import IGBlueprint.Lib.N4_6LiftCode
import IGBlueprint.Lib.N4_6FieldCode
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N4_6CompactInverse

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib N3_2
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem measurable_fillChart_joint : Measurable fun p : BankMap × Sph => fillChart p.1 p.2 := by
  let g (z : Sph) : BankDomain := if hz : z ∈ closure half then ⟨z,hz⟩ else ⟨pole,N17_2Chart.pole_mem⟩
  have hg : Measurable g := by
    have he : (fun z => (g z : Sph)) = fun z => if z ∈ closure half then z else pole := by
      funext z
      by_cases hz : z ∈ closure half <;> simp [g,hz]
    exact (by rw [he]; exact Measurable.ite isClosed_closure.measurableSet measurable_id measurable_const : Measurable (fun z => (g z : Sph))).subtype_mk
  have he : (fun p : BankMap × Sph => fillChart p.1 p.2) =
      fun p => if p.2 ∈ closure half then p.1 (g p.2) else pole := by
    funext p
    by_cases hz : p.2 ∈ closure half <;> simp [fillChart,g,hz]
  rw [he]
  exact Measurable.ite (measurable_snd isClosed_closure.measurableSet)
    (continuous_eval.measurable.comp (measurable_fst.prodMk (hg.comp measurable_snd))) measurable_const

theorem measurable_bankLocalCoord : Measurable fun p : BankMap × ℂ => localCoord (fillChart p.1) p.2 :=
  N1_1.measurable_value.comp (measurable_fillChart_joint.comp
    (measurable_fst.prodMk (PathMeasurable.measurable_pt.comp measurable_snd)))

private theorem lift_difference_constant {f : ℂ → ℂ} {a b : ℂ → ℝ} (ha : Lift H f a) (hb : Lift H f b) :
    ∀ z ∈ H, ∀ u ∈ H, a z-b z = a u-b u := by
  have hc : ContinuousOn (fun z => a z-b z) H := ha.1.sub hb.1
  have hmaps : MapsTo (fun z => a z-b z) H N4_5.TT := by
    intro z hz
    obtain ⟨hne,hA⟩ := ha.2 z hz
    obtain ⟨_,hB⟩ := hb.2 z hz
    have he : cis (a z) = cis (b z) := mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hne) (hA.symm.trans hB)
    unfold cis at he
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have him := congrArg Complex.im hn
    simp [Complex.mul_im] at him
    have hdiff : a z-b z = (n : ℝ)*(2*Real.pi) := by linarith
    change a z-b z ∈ N4_5.TT
    rw [hdiff]; exact N4_5.mem_TT n
  exact fun z hz u hu => InteractingSLE.convex_H.isPreconnected.constant_of_mapsTo N4_5.isDiscrete_TT hc hmaps hz hu

private def verticalAt (x : ℝ) (n : ℕ) : ℂ := (x : ℂ) + ((1/((n : ℝ)+1) : ℝ) : ℂ)*Complex.I

private theorem verticalAt_mem (x : ℝ) (n : ℕ) : verticalAt x n ∈ H := by
  change 0 < (verticalAt x n).im
  simp only [verticalAt,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,zero_mul,mul_one,add_zero,zero_add]
  positivity

private theorem verticalAt_tendsto (x : ℝ) :
    Tendsto (verticalAt x) atTop (𝓝[H] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall (verticalAt_mem x)⟩
  have ht : Tendsto (fun n : ℕ => (1/((n : ℝ)+1) : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const Complex.I
  convert hc.const_add (x : ℂ) using 1
  · funext n
    rfl
  · simp

/-- The genuine base calibration removes the integer ambiguity from a
jointly Borel interior normalized derivative lift. -/
theorem exists_calibrated_arg (side : Side) :
    ∃ A : BankMap × ℂ → ℝ, Measurable A ∧
      ∀ (p : Pocket) (c : Curve) (f : BankMap), p.ofChord c → p.side = side →
        EqOn (fillChart f) p.chart (closure half) → EqOn (fun z => A (f,z)) p.arg H := by
  obtain ⟨θ,hθ,hθL⟩ := N4_6LiftCode.exists_physical_lift_code (F := fun f z => localCoord (fillChart f) z) measurable_bankLocalCoord
  let B (f : BankMap) := limUnder atTop fun n => θ (f,verticalAt side.sign n)
  have hBm : Measurable B := (StronglyMeasurable.limUnder fun n =>
    (hθ.comp (measurable_id.prodMk measurable_const) : Measurable fun f => θ (f,verticalAt side.sign n)).stronglyMeasurable).measurable
  let A (p : BankMap × ℂ) := θ p-B p.1
  refine ⟨A,hθ.sub (hBm.comp measurable_fst),?_⟩
  intro p c f hp hs he
  have hF : EqOn (localCoord (fillChart f)) (localCoord p.chart) H := fun z hz =>
    congrArg value (he (N1_1.pt_mem_cl hz.le))
  obtain ⟨hd,hm,hi,_,ha⟩ := N4_5J.pocket_facts hp
  have hL := hθL f (hd.congr hF) (hi.congr hF.symm)
  have hL' : Lift H (localCoord p.chart) (fun z => θ (f,z)) := by
    refine ⟨hL.1,fun z hz => ?_⟩
    have he' := hF.deriv N1_1.isOpen_H hz
    rw [←he']
    exact hL.2 z hz
  have hC := lift_difference_constant hL' hp.2.2.2.2.2.2.2.2.2.1
  have hI : Complex.I ∈ H := by change 0 < Complex.I.im; simp
  let a := θ (f,Complex.I)-p.arg Complex.I
  have hcal : p.side.sign ∈ p.side.ray := by
    change 0 < p.side.sign*p.side.sign
    rw [N6_6.sign_mul_self]; norm_num
  have hpL := (hp.2.2.2.2.2.2.2.2.2.2 p.side.sign hcal).comp (verticalAt_tendsto p.side.sign)
  have ht : Tendsto (fun n => θ (f,verticalAt side.sign n)) atTop (𝓝 a) := by
    have h' : Tendsto (fun n => p.arg (verticalAt side.sign n)+a) atTop (𝓝 a) := by
      rw [hs] at hpL
      simpa using hpL.add_const a
    refine h'.congr fun n => ?_
    have he' := hC _ (verticalAt_mem side.sign n) _ hI
    change θ (f,verticalAt side.sign n)-p.arg (verticalAt side.sign n) = a at he'
    linarith
  have hB : B f = a := Tendsto.limUnder_eq ht
  intro z hz
  change θ (f,z)-B f = p.arg z
  rw [hB]
  have he' := hC z hz _ hI
  change θ (f,z)-p.arg z = a at he'
  linarith

/-- Joint Borel read of the physical field in any calibrated pocket chart,
with the source distribution preserved exactly. -/
theorem exists_pocket_field_code (k : ℝ) (side : Side) :
    ∃ E : BankMap × HField → HField, Measurable E ∧
      ∀ (p : Pocket) (c : Curve) (f : BankMap), p.ofChord c → p.side = side →
        EqOn (fillChart f) p.chart (closure half) → ∀ H, E (f,H) = p.inPocket k H := by
  let F (f : BankMap) := localCoord (fillChart f)
  obtain ⟨A,hAm,hAe⟩ := exists_calibrated_arg side
  letI : Nonempty BankDomain := ⟨⟨pole,N17_2Chart.pole_mem⟩⟩
  obtain ⟨J,hJm,hJe⟩ := N4_6CompactInverse.exists_measurable_compact_inverse (X := BankDomain) (Y := Sph)
  let Q (f : BankMap) (z : ℂ) := value (J (f,pt z))
  have hQm : Measurable fun p : BankMap × ℂ => Q p.1 p.2 :=
    N1_1.measurable_value.comp (measurable_subtype_coe.comp
      (hJm.comp (measurable_fst.prodMk (PathMeasurable.measurable_pt.comp measurable_snd))))
  let D (f : BankMap) : Set ℂ := {z | Q f z ∈ H ∧ F f (Q f z) = z}
  have hD (z : ℂ) : MeasurableSet {f | z ∈ D f} := by
    have hQ := hQm.comp (measurable_id.prodMk measurable_const : Measurable fun f : BankMap => (f,z))
    exact (hQ N1_1.isOpen_H.measurableSet).inter
      (measurableSet_eq_fun (measurable_bankLocalCoord.comp (measurable_id.prodMk hQ)) measurable_const)
  obtain ⟨E,hEm,hEe⟩ := N4_6FieldCode.exists_pullAdd_version (U := hWin) (V := hWin)
    (F := F) (G := Q) (D := D) (b := fun f z => -chi k*A (f,z))
    hD (fun z => hQm.comp (measurable_id.prodMk measurable_const)) (hAm.const_mul _)
  refine ⟨E,hEm,?_⟩
  intro p c f hp hs he g
  have hF : EqOn (F f) (localCoord p.chart) H := fun z hz => congrArg value (he (N1_1.pt_mem_cl hz.le))
  have hf (z : BankDomain) : f z = p.chart z := (fill_at f z.2).symm.trans (he z.2)
  have hfi : Function.Injective f := fun x y h => Subtype.ext
    (hp.2.2.2.2.1.2 x.2 y.2 (by rw [←hf x,←hf y]; exact h))
  obtain ⟨hd,hm,hi,_,ha⟩ := N4_5J.pocket_facts hp
  have hQ (z : ℂ) (hz : z ∈ H) : Q f (F f z) = z := by
    have hzK : pt z ∈ closure half := N1_1.pt_mem_cl hz.le
    have hpt := N17_2Chart.chart_pt (fun h => N17_2Comp.pole_not_mem_half (N6_6Region.dom_in hp h).1)
      hp.2.2.2.2.1 hz
    have hval : f ⟨pt z,hzK⟩ = pt (F f z) := by rw [hf,hF hz]; exact hpt
    unfold Q
    rw [←hval,hJe f hfi]
    rfl
  have hD' : D f = F f '' H := by
    ext z
    constructor
    · intro hz
      exact ⟨Q f z,hz.1,hz.2⟩
    · rintro ⟨w,hw,rfl⟩
      change Q f (F f w) ∈ H ∧ F f (Q f (F f w)) = F f w
      rw [hQ w hw]
      exact ⟨hw,rfl⟩
  have hA := hAe p c f hp hs he
  rw [hEe f (hd.congr hF) (hi.congr hF.symm) (hm.congr hF.symm) ((ha.congr hA).const_mul _) hQ hD' g,
    N4_5J.inPocket_eq]
  exact N4_6FieldRead.pullAdd_congr_on g hF (fun z hz => congrArg (fun t : ℝ => -chi k*t) (hA hz))

end IGBlueprint.Lib.N5_3
