import MoT.S11C3N
import MoT.Sk11Test
import MoT.S11C3M

/-!
# 11.C3, part O: from the limit law to the wedge in its first-hit chart

`preserving_unit`: the wedge in its first-hit chart with an independent chord, read in the unit chart of the wedge, has the limit law, since the law of the
chord is invariant under dilations. `first_cut_of`: 11.C3 for every sample of the slit. `exists_slit`: such a sample exists.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsSimpleChord)
open IGBlueprint.Lib
open IGBlueprint.Lib.CurveBorel
open scoped Classical NNReal ENNReal

namespace MoT.S11C3

open Anc Sk11 S11ZA2 S13C2

attribute [local instance] sphMetric sph_secondCountable polish_sph borel_sph

variable {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} {y : Ω → ℝ}
  {𝒢 : Set Curve} (K : Pick γ 𝒢)

/-- In the limit law the rules of 11.6 hold for all pairs of pieces. -/
theorem ae_cut (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω))
    (h𝒢 : GoodSet γ w 𝒢) : ∀ᵐ z ∂limLaw γ w, CutOf γ (Bead.of γ (K.XI .left z), Bead.of γ (K.XI .right z)) z.1 z.2 := by
  filter_upwards [seam_limit K hγ hw hS hy h𝒢, ae_lim hγ hw h𝒢, ae_XI K hγ hw hS hy h𝒢] with z h1 h2 h3
  exact cut_of K hγ h𝒢 h2.2 (nrmI_pos h2.1) h3.1 h3.2 h1

/-! ## The unit chart -/

/-- The dilation of a curve is measurable in the curve and the factor (as `S13R1.measurable_dil_joint`, whose file has too many imports). -/
theorem measurable_dil2 : Measurable fun q : Ioi (0 : ℝ) × Curve => q.2.map (dilation (q.1 : ℝ)) := by
  have hc : ∀ a : Ioi (0 : ℝ), Continuous (dilation (a : ℝ)) := fun a => continuous_mulSph (Complex.ofReal_ne_zero.2 (ne_of_gt a.2))
  have hF : Measurable fun a : Ioi (0 : ℝ) => (⟨_, hc a⟩ : C(Sph, Sph)) := by
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    show Measurable fun a : Ioi (0 : ℝ) => dilation (a : ℝ) x
    induction x using OnePoint.rec with
    | infty => exact measurable_const
    | coe z =>
      have h1 : Continuous fun a : Ioi (0 : ℝ) => pt (((a : ℝ) : ℂ) * z) :=
        OnePoint.continuous_coe.comp ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      exact h1.measurable
  have e : (fun q : Ioi (0 : ℝ) × Curve => q.2.map (dilation (q.1 : ℝ))) =
      fun q => Curve.ofRaw ((⟨_, hc q.1⟩ : C(Sph, Sph)).comp q.2.rep) := funext fun q => Lib.N61_1.map_eq_ofRaw (hc q.1) q.2
  rw [e]
  have h2 : Continuous fun q : C(Sph, Sph) × C(unitInterval, Sph) => q.1.comp q.2 := ContinuousMap.continuous_comp'.comp (continuous_snd.prodMk continuous_fst)
  exact Lib.N29_8Plane.measurable_ofRaw.comp (h2.measurable.comp ((hF.comp measurable_fst).prodMk
    (Lib.CurveRepMeasurable.measurable_rep.comp measurable_snd)))

/-- The scale of the unit chart. -/
def usc (γ : ℝ) (h : HField) : ℝ := scaleOf ((Gauge.len .left).size γ univ h) ⊤ 1

theorem usc_eq (γ : ℝ) (h : HField) : usc γ h = scaleOf (fun a => edgeLen γ (Jw univ) h (bk .left a)) ⊤ 1 := by
  unfold usc
  rw [show (Gauge.len .left).size γ univ h = fun a => edgeLen γ (Jw univ) h (bk .left a) from funext fun a => size_eq _ h a]

theorem usc_pos (γ : ℝ) (h : HField) : 0 < usc γ h := by rw [usc_eq]; exact scaleOf_pos one_ne_zero ENNReal.one_ne_top

theorem measurable_usc (γ : ℝ) : Measurable (usc γ) := by
  rw [show usc γ = _ from funext (usc_eq γ)]
  exact measurable_scaleOf (measurable_edgeLen γ isOpen_univ) (siz fun _ _ => trivial) one_ne_zero ENNReal.one_ne_top

/-- The pair (field, curve) in the unit chart of the field. -/
def toUnit (γ : ℝ) (p : HField × Curve) : HField × Curve := (unitChart γ (.len .left) p.1, p.2.map (dilation (usc γ p.1)⁻¹))

theorem preserving_unit (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : MeasurePreserving (toUnit γ) (cutLaw γ w 2) (limLaw γ w) := by
  have := prob_adj hγ hw
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  unfold cutLaw limLaw
  rw [sub_self]
  have h1 : MeasurePreserving (unitChart γ (.len .left)) (thickField γ (w + 2)) (unitWedge γ (w + 2) (.len .left)) := ⟨measurable_unit γ .left, rfl⟩
  refine h1.skew_product (g := fun (h : HField) (c : Curve) => c.map (dilation (usc γ h)⁻¹)) ?_ (ae_of_all _ fun h => N16_1Fin.adj_dil hk (inv_pos.2 (usc_pos γ h)))
  have h2 : Measurable fun p : HField × Curve => ((⟨(usc γ p.1)⁻¹, mem_Ioi.2 (inv_pos.2 (usc_pos γ p.1))⟩ : Ioi (0 : ℝ)), p.2) :=
    (((measurable_usc γ).comp measurable_fst).inv.subtype_mk).prodMk measurable_snd
  exact measurable_dil2.comp h2

theorem shift_zero' (h : HField) : shift h 0 = h := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [S04L4.shift_apply, zero_mul, add_zero]

/-- The bead does not see the unit chart. -/
theorem bead_unit (hγ : γ ∈ Ioo 0 2) (s : Side) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : (unitWedge γ W (.len s)).map (Bead.of γ) = beadLaw γ W := by
  unfold unitWedge beadLaw
  rw [Measure.map_map (Bead.measurable_of γ) (measurable_unit γ s)]
  refine Measure.map_congr ((ae_thick hγ hW).mono fun h Hg => ?_)
  obtain ⟨c, h0, -, hc⟩ := Hg.level s one_ne_zero ENNReal.one_ne_top
  show Bead.of γ (unitChart γ (.len s) h) = Bead.of γ h
  rw [unit_eq h0 hc]
  unfold rescale
  rw [shift_zero', bead_dil h h0]

/-- **11.C3 for a sample of the slit.** -/
theorem first_cut_of (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω)) : FirstCut γ w 2 := by
  obtain ⟨𝒢, h𝒢⟩ := exists_good hγ hw
  obtain ⟨K⟩ := exists_pick γ h𝒢.meas h𝒢.walls h𝒢.piece
  have hT := preserving_unit hγ hw
  have h1 : ∀ᵐ p ∂cutLaw γ w 2, CutOf γ (Bead.of γ (K.XI .left (toUnit γ p)), Bead.of γ (K.XI .right (toUnit γ p))) p.1 p.2 := by
    filter_upwards [hT.quasiMeasurePreserving.ae (ae_cut K hγ hw hS hy h𝒢)] with p hp
    have e1 : (toUnit γ p).1 = chg γ hWin (mulChart (usc γ p.1 : ℂ)) p.1 := shift_zero' _
    have e2 : (toUnit γ p).2 = p.2.map (S16RB.mul (usc γ p.1 : ℂ)⁻¹) := by rw [← Complex.ofReal_inv]; rfl
    refine CutOf.undo (usc_pos γ p.1) ?_
    rw [← e1, ← e2]
    exact hp
  have hm : Measurable fun z => (K.XI .left z, K.XI .right z) := (K.measurable_XI .left).prodMk (K.measurable_XI .right)
  have hb := (Bead.measurable_of γ).prodMap (Bead.measurable_of γ)
  refine ⟨⟨_, ⟨(hb.comp (hm.comp hT.measurable)).aemeasurable, ?_⟩, h1.mono fun p hp => hp.bead⟩, h1.mono fun p hp => hp.rules⟩
  rw [← Measure.map_map hb (hm.comp hT.measurable), ← Measure.map_map hm hT.measurable, hT.map_eq, law_two K hγ hw hS hy h𝒢, wedges,
    ← Measure.map_prod_map _ _ (Bead.measurable_of γ) (Bead.measurable_of γ), bead_unit hγ _ hw.le,
    bead_unit hγ _ (by nlinarith [hγ.1, hγ.2])]

theorem exists_slit (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : ∃ (P : Measure (Stage × HField)) (σ : Test hWin) (y : Stage × HField → ℝ),
    SlitSample γ w P Prod.fst Prod.snd σ ∧ ∀ᵐ ω ∂P, SlitGeom ω.1 (y ω) := by
  have hG : S03F1.IsGauss hWin (S03F1.pinKer S03F1.kerH S03F1.semi) (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)) id :=
    S03F1.isGauss_id.2 (S03F1.isGaussField_pin .half S03F1.semi_pin.1)
  obtain ⟨P, σ, -, hS⟩ := exists_sample hγ hw measurable_id hG
  have hS : SlitSample γ w P Prod.fst Prod.snd σ := hS
  refine ⟨P, σ, fun ω => if h : ∃ y, SlitGeom ω.1 y then h.choose else 0, hS, ?_⟩
  filter_upwards [ae_geom hγ hw hS] with ω h
  rw [dite_eq_left h]; exact h.choose_spec

theorem first_cut_aux (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : FirstCut γ w 2 := by
  obtain ⟨P, σ, y, hS, hy⟩ := exists_slit hγ hw
  exact first_cut_of hγ hw hS hy

end MoT.S11C3
