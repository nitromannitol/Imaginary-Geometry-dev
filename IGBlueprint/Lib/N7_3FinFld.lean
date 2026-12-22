import IGBlueprint.Lib.N7_3FinWallB
import IGBlueprint.Lib.N7_3FinField
import IGBlueprint.Lib.N8_1FinLaw
import IGBlueprint.Lib.N29_2ChartInverse
import IGBlueprint.Lib.N4_6LiftCode
import IGBlueprint.Lib.N4_6FieldCode
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 7.3: the field in a chart is a measurable function of the chart and the field

`fld k s (F, h)`: the field `h` read in the chart `F` of the closed half-plane, with argument zero over
the opposite ray. It is jointly measurable, and it is the field of `FRel`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont bankMap_injective all_open upperPt)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local instance : CompactSpace BankDomain :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- Evaluation of charts is jointly measurable. -/
theorem measurable_fillChart : Measurable fun q : BankMap × Sph => fillChart q.1 q.2 := by
  let E := {q : BankMap × Sph | q.2 ∈ closure half}
  have hm : MeasurableSet E := isClosed_closure.measurableSet.preimage measurable_snd
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · have h1 : Continuous fun q : E => q.1.1 (⟨q.1.2, q.2⟩ : BankDomain) := by
      have h2 : Continuous fun q : E => ((⟨q.1.2, q.2⟩ : BankDomain)) :=
        (continuous_snd.comp continuous_subtype_val).subtype_mk _
      have h3 : Continuous fun q : E => (q.1.1, (⟨q.1.2, q.2⟩ : BankDomain)) :=
        (continuous_fst.comp continuous_subtype_val).prodMk h2
      exact ContinuousEval.continuous_eval.comp h3
    have e : (fun q : E => fillChart q.1.1 q.1.2) = fun q : E => q.1.1 (⟨q.1.2, q.2⟩ : BankDomain) :=
      funext fun q => fill_at q.1.1 q.2
    show Measurable fun q : E => fillChart q.1.1 q.1.2
    rw [e]
    exact h1.measurable
  · have e : (fun q : ↥Eᶜ => fillChart q.1.1 q.1.2) = fun _ => pole := funext fun q => dif_neg q.2
    show Measurable fun q : ↥Eᶜ => fillChart q.1.1 q.1.2
    rw [e]
    exact measurable_const

theorem mem_ray_iff (s : Side) (p : Sph) :
    p ∈ s.physicalRay ↔ p ≠ pole ∧ (value p).im = 0 ∧ 0 < s.sign * (value p).re := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨OnePoint.coe_ne_infty _, Complex.ofReal_im x, hx⟩
  · rintro ⟨h1, h2, h3⟩
    induction p using OnePoint.rec with
    | infty => exact absurd rfl h1
    | coe z =>
      refine ⟨z.re, h3, ?_⟩
      show pt ((z.re : ℝ) : ℂ) = pt z
      exact congrArg pt (Complex.ext rfl (by rw [Complex.ofReal_im]; exact h2.symm))

theorem measurableSet_ray (s : Side) : MeasurableSet s.physicalRay := by
  have e : s.physicalRay = {pole}ᶜ ∩ ((fun p : Sph => (value p).im) ⁻¹' {0} ∩
      (fun p : Sph => s.sign * (value p).re) ⁻¹' Ioi 0) := by
    ext p
    exact mem_ray_iff s p
  rw [e]
  have h1 := N1_1.measurable_value
  exact (measurableSet_singleton _).compl.inter
    (((Complex.measurable_im.comp h1) (measurableSet_singleton 0)).inter
      (((Complex.measurable_re.comp h1).const_mul _) measurableSet_Ioi))

theorem lift_diff {D : Set ℂ} (hD : IsPreconnected D) {f : ℂ → ℂ} {a b : ℂ → ℝ} (ha : Lift D f a)
    (hb : Lift D f b) {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) : a z - b z = a z' - b z' := by
  have hc : ContinuousOn (fun z => a z - b z) D := ha.1.sub hb.1
  have hmaps : MapsTo (fun z => a z - b z) D N4_5.TT := by
    intro z hz
    obtain ⟨hne, hA⟩ := ha.2 z hz
    obtain ⟨_, hB⟩ := hb.2 z hz
    have he : cis (a z) = cis (b z) :=
      mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hne) (hA.symm.trans hB)
    unfold cis at he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have him := congrArg Complex.im hn
    simp [Complex.mul_im] at him
    have hdiff : a z - b z = (n : ℝ) * (2 * Real.pi) := by linarith
    change a z - b z ∈ N4_5.TT
    rw [hdiff]; exact N4_5.mem_TT n
  exact hD.constant_of_mapsTo N4_5.isDiscrete_TT hc hmaps hz hz'

/-- The charts on which the inverse is read. -/
def GB : Set BankMap := {F | Function.Injective F ∧ ∀ z : H, F (upperPt z) ∈ half}

theorem fill_pt (F : BankMap) {z : ℂ} (hz : z ∈ H) : fillChart F (pt z) = F (upperPt ⟨z, hz⟩) :=
  fill_at F (upperPt ⟨z, hz⟩).2

theorem measurableSet_GB : MeasurableSet GB := by
  let _ : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace
  refine bankMap_injective.inter (all_open ?_)
  exact N1_1.isOpen_half.preimage (by fun_prop)

theorem Emb.mem_GB {F : BankMap} (h : Emb (fillChart F)) : F ∈ GB := by
  refine ⟨fun x y e => Subtype.ext (h.inj x.2 y.2 ?_), fun z => ?_⟩
  · rw [fill_at _ x.2, fill_at _ y.2]
    exact e
  · have h1 := h.up (⟨z, z.2, rfl⟩ : pt z ∈ half)
    rwa [fill_pt F z.2] at h1

theorem emb_bk {ζ : SphereMap} (h : Emb ζ) : Emb (fillChart (bk ζ)) := by
  have he := fill_bk h.cont
  have hs : half ⊆ closure half := subset_closure
  refine ⟨fill_cont _, fun x hx y hy e => h.inj hx hy ?_, ?_, fun x hx => ?_, ?_⟩
  · rwa [he hx, he hy] at e
  · rw [he N17_2Chart.pole_mem]; exact h.inf
  · rw [he (hs hx)]; exact h.up hx
  · refine h.diff.congr fun z hz => ?_
    show value (fillChart (bk ζ) (pt z)) = value (ζ (pt z))
    rw [he (hs ⟨z, hz, rfl⟩)]

theorem GB_facts {F : BankMap} (hF : F ∈ GB) :
    ContinuousOn (localCoord (fillChart F)) H ∧ InjOn (localCoord (fillChart F)) H := by
  have h1 : ∀ z ∈ H, pt (localCoord (fillChart F) z) = fillChart F (pt z) ∧ fillChart F (pt z) ∈ half := by
    intro z hz
    have h2 : fillChart F (pt z) ∈ half := by
      rw [fill_pt F hz]
      exact hF.2 ⟨z, hz⟩
    refine ⟨?_, h2⟩
    obtain ⟨w, -, hw⟩ := h2
    show pt (value (fillChart F (pt z))) = _
    rw [← hw]
    rfl
  constructor
  · have h3 : ContinuousOn (fun z => pt (localCoord (fillChart F) z)) H := by
      refine ContinuousOn.congr ?_ fun z hz => (h1 z hz).1
      exact (fill_cont F).comp OnePoint.continuous_coe.continuousOn
        fun z hz => subset_closure ⟨z, hz, rfl⟩
    exact OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 h3
  · intro z hz w hw e
    have h4 : fillChart F (pt z) = fillChart F (pt w) := by
      rw [← (h1 z hz).1, ← (h1 w hw).1, e]
    rw [fill_pt F hz, fill_pt F hw] at h4
    exact OnePoint.coe_injective (congrArg Subtype.val (hF.1 h4))

theorem id_mem_GB : bk id ∈ GB := (emb_bk Emb.id).mem_GB

/-- A rational point of the opposite ray seen by the chart. -/
def Sees (s : Side) (f : SphereMap) : Prop := ∃ q : ℚ, f (realPt q) ∈ s.opp.physicalRay

theorem measurable_coord : Measurable fun p : BankMap × ℂ => localCoord (fillChart p.1) p.2 :=
  N1_1.measurable_value.comp (measurable_fillChart.comp
    (measurable_fst.prodMk (PathMeasurable.measurable_pt.comp measurable_snd)))

/-- **The field in a chart is a measurable function of the chart and the field.** -/
theorem exists_fld (k : ℝ) (s : Side) : ∃ E : BankMap × HField → HField, Measurable E ∧
    ∀ F, Emb (fillChart F) → Sees s (fillChart F) → ∀ h g, FRel k s (fillChart F) h g → g = E (F, h) := by
  obtain ⟨θ, hθ, hL⟩ := N4_6LiftCode.exists_physical_lift_code (F := fun F : BankMap =>
    localCoord (fillChart F)) measurable_coord
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  -- the limit of the lift at the rational point `e n`
  let c0 : ℕ → BankMap → ℝ := fun n F => limUnder atTop fun m : ℕ =>
    θ (F, ((e n : ℝ) : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
  have hc0 : ∀ n, Measurable (c0 n) := fun n =>
    (StronglyMeasurable.limUnder fun m => (hθ.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable).measurable
  let p : ℕ → BankMap → Prop := fun n F => fillChart F (realPt (e n)) ∈ s.opp.physicalRay
  have hp : ∀ n, MeasurableSet {F | p n F} := fun n =>
    (measurable_fillChart.comp (measurable_id.prodMk measurable_const)) (measurableSet_ray _)
  let q : ℕ → BankMap → Prop := fun n F => p n F ∨ ∀ m, ¬ p m F
  have hq : ∀ n, MeasurableSet {F | q n F} := fun n => (hp n).union
    (by
      have : {F | ∀ m, ¬ p m F} = ⋂ m, {F | p m F}ᶜ := by ext F; simp
      show MeasurableSet {F | ∀ m, ¬ p m F}
      rw [this]
      exact MeasurableSet.iInter fun m => (hp m).compl)
  have hex : ∀ F, ∃ n, q n F := fun F => by
    by_cases h : ∃ m, p m F
    · exact ⟨h.choose, Or.inl h.choose_spec⟩
    · exact ⟨0, Or.inr fun m hm => h ⟨m, hm⟩⟩
  let c : BankMap → ℝ := fun F => c0 (Nat.find (hex F)) F
  have hc : Measurable c := Measurable.find hc0 hq hex
  let cl : BankMap → BankMap := fun F => if F ∈ GB then F else bk id
  have hcl : Measurable cl := Measurable.ite measurableSet_GB measurable_id measurable_const
  have hclG : ∀ F, cl F ∈ GB := fun F => by
    by_cases h : F ∈ GB
    · simp only [cl, ite_eq_left h]; exact h
    · simp only [cl, ite_eq_right h]; exact id_mem_GB
  have hfz : ∀ z, Measurable fun F => localCoord (fillChart (cl F)) z := fun z =>
    measurable_coord.comp (hcl.prodMk measurable_const)
  let b : BankMap → ℂ → ℝ := fun F z => -chi k * (θ (F, z) - c F)
  have hb : Measurable fun p : BankMap × ℂ => b p.1 p.2 :=
    (hθ.sub (hc.comp measurable_fst)).const_mul _
  obtain ⟨E, hE, hEe⟩ := N4_6FieldCode.exists_pullAdd_version (U := hWin) (V := hWin)
    (F := fun F : BankMap => localCoord (fillChart F))
    (G := fun F z => Function.invFunOn (localCoord (fillChart (cl F))) (points hWin) z)
    (D := fun F => localCoord (fillChart (cl F)) '' points hWin) (b := b)
    (fun z => by
      have h1 := N29_2.measurableSet_mem_chartImage_inter_closed (V := hWin)
        (f := fun F => localCoord (fillChart (cl F))) (fun F => (GB_facts (hclG F)).1)
        (fun z _ => hfz z) isClosed_univ z
      simpa only [inter_univ] using h1)
    (fun z => N29_2.measurable_invFunOn_chart (V := hWin) (fun F => (GB_facts (hclG F)).1)
      (fun F => (GB_facts (hclG F)).2) (fun z _ => hfz z) z) hb
  refine ⟨E, hE, fun F hF hS h g hg => ?_⟩
  obtain ⟨A, hA, hA0, rfl⟩ := hg
  have hclF : cl F = F := ite_eq_left hF.mem_GB
  have hθL := hL F hF.diff hF.injH
  have hconv : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  -- the normalised lift is the calibrated one
  have hcF : ∀ z ∈ H, θ (F, z) - c F = A z := by
    intro z hz
    have h1 : p (Nat.find (hex F)) F := by
      rcases Nat.find_spec (hex F) with h | h
      · exact h
      · obtain ⟨r, hr⟩ := hS
        obtain ⟨n, rfl⟩ := he r
        exact absurd hr (h n)
    set n := Nat.find (hex F) with hn
    have h2 := hA0 (e n) h1
    have h3 : Tendsto (fun m : ℕ => ((e n : ℝ) : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop
        (𝓝[H] ((e n : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have h4 : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        have h5 := (h4.mul_const Complex.I).const_add ((e n : ℝ) : ℂ)
        simpa using h5
      · show 0 < (((e n : ℝ) : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im
        rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
        positivity
    have h6 : Tendsto (fun m : ℕ => θ (F, ((e n : ℝ) : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 (θ (F, z) - A z)) := by
      have h7 := (h2.comp h3).add_const (θ (F, z) - A z)
      rw [zero_add] at h7
      refine h7.congr' ?_
      filter_upwards [(tendsto_nhdsWithin_iff.1 h3).2] with m hm
      have h8 := lift_diff hconv hθL hA hm hz
      simp only [Function.comp_apply]
      linarith
    have h9 : c F = θ (F, z) - A z := h6.limUnder_eq
    rw [h9]
    ring
  rw [hEe F hF.diff hF.injH hF.mapsH ?_ ?_ ?_ h]
  · unfold coordField
    refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z hz => ?_) h
    show -chi k * A z = -chi k * (θ (F, z) - c F)
    rw [hcF z hz]
  · exact (continuousOn_const.mul (hθL.1.sub continuousOn_const) : ContinuousOn (b F) H)
  · intro z hz
    show Function.invFunOn (localCoord (fillChart (cl F))) (points hWin) _ = z
    rw [hclF]
    exact hF.injH.leftInvOn_invFunOn hz
  · show localCoord (fillChart (cl F)) '' _ = _
    rw [hclF]

/-- The field `h` in the chart `F`. -/
def fld (k : ℝ) (s : Side) : BankMap × HField → HField := (exists_fld k s).choose

theorem measurable_fld (k : ℝ) (s : Side) : Measurable (fld k s) := (exists_fld k s).choose_spec.1

theorem FRel.fld {k : ℝ} {s : Side} {f : SphereMap} {h g : HField} (hg : FRel k s f h g) (hf : Emb f)
    (hS : Sees s f) : g = fld k s (bk f, h) := by
  refine (exists_fld k s).choose_spec.2 (bk f) (emb_bk hf) ?_ h g (hg.congr (fill_bk hf.cont))
  obtain ⟨q, hq⟩ := hS
  exact ⟨q, by rwa [fill_bk hf.cont (realPt_mem _)]⟩

end IGBlueprint.Lib.N7_3Fin
