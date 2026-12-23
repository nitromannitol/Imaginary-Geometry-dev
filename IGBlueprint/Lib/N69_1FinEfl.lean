import IGBlueprint.Lib.N69_1FinUnq
import IGBlueprint.Lib.N69_1FinRel
import IGBlueprint.Lib.N64_6FinCod

/-!
# Node 69.1: the field of a gap read from its code

`Efld`: the field of the cell as a function of the code, of a number of full turns and of the field. `Gp.field`: it is the field of the cell.
`meas_efld`, `charts_efl`: it is jointly measurable, and the charts are a measurable family.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (Cod ChtRel cl_iff dil_mem dil_memH)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_eq ext_cont)
open IGBlueprint.Lib.N57_2Fin (gi gi_mem gi_diff coverIn_pt cht_of clH_half Cht)

variable {K : ℝ} {u : ℂ} {Z : BankPair} {X : Curve} {C : Chamber} {n : ℕ} {d : RoundCell} {y : Cx} {k : ℤ}

/-- The map of a code to the inward half-plane. -/
def Gy (u : ℂ) (y : Cx) (z : ℂ) : ℂ := gi u (y.1.1.f (rh y * z))

/-- Its angle. -/
def Ay (u : ℂ) (k : ℤ) (y : Cx) (z : ℂ) : ℝ :=
  y.1.1.ar (rh y * z) + k * fullTurn + coverArgument (y.1.1.f (rh y * z)) - π + 2 * (Gy u y z).arg

/-- **The field of a gap, read from the code.** -/
def Efld (K : ℝ) (u : ℂ) (k : ℤ) (y : Cx) (g : HField) : HField := signedIn (dual K) (coordField hWin (Gy u y) (Ay u k y) (chi (dual K)) (-g))

theorem Gp.field (h : Gp u Z X C n d) (hu : u ∈ H) (hL : ContinuousOn (d.projected u).arg H) (hy : Crl u (Z .left) (Z .right) n y) :
    ∃ k, ∀ K g, d.coverField K u g = Efld K u k y g := by
  obtain ⟨k, hk⟩ := h.same_arg hy
  refine ⟨k, fun K g => ?_⟩
  rw [N57_2Fin.coverField_eq (cht_of hu h.fit h.up h.inj) hu hL g]
  unfold Efld coordField
  congr 1
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
  · show gi u _ = gi u _; rw [h.coord hy hz]
  · show -chi (dual K) * _ = -chi (dual K) * Ay u k y z
    unfold Ay Gy
    beta_reduce
    rw [N57_2Fin.proj_arg h.dF h.iF h.pair u z hz, hk z hz, h.coord hy hz]

/-! ### Measurability -/

theorem cArg_cont (hu : u ∈ H) : ContinuousOn coverArgument H := (N59_2Fin.lift_cover hu).1

theorem gi_meas (hu : u ∈ H) {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℂ} (hf : Measurable f) (h : ∀ ω, f ω ∈ H) : Measurable fun ω => gi u (f ω) := by
  have h1 : Measurable (H.piecewise (gi u) fun _ => 0) := (gi_diff hu).continuousOn.measurable_piecewise continuousOn_const N1_1.isOpen_H.measurableSet
  convert h1.comp hf using 2 with ω
  exact (piecewise_eq_of_mem H (gi u) _ (h ω)).symm

theorem ca_meas (hu : u ∈ H) {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℂ} (hf : Measurable f) (h : ∀ ω, f ω ∈ H) : Measurable fun ω => coverArgument (f ω) := by
  have h1 : Measurable (H.piecewise coverArgument fun _ => 0) := (cArg_cont hu).measurable_piecewise continuousOn_const N1_1.isOpen_H.measurableSet
  convert h1.comp hf using 2 with ω
  exact (piecewise_eq_of_mem H coverArgument _ (h ω)).symm

namespace Crl

variable {L R : Curve} (h : Crl u L R n y)
include h

theorem hF : DifferentiableOn ℂ (fun z => y.1.1.f (rh y * z)) H :=
  h.rel.hol.comp ((differentiable_id.const_mul _).differentiableOn) fun z hz => dil_memH h.pos hz

theorem mF : MapsTo (fun z => y.1.1.f (rh y * z)) H H := fun z hz => h.rel.up _ (dil_memH h.pos hz)

theorem hG (hu : u ∈ H) : DifferentiableOn ℂ (Gy u y) H := (gi_diff hu).comp h.hF h.mF

theorem mG (hu : u ∈ H) : MapsTo (Gy u y) H H := fun z hz => gi_mem hu (h.mF hz)

theorem iG (hu : u ∈ H) : InjOn (Gy u y) H := fun z hz w hw e => by
  have h1 : coverIn u (pt (y.1.1.f (rh y * z))) = coverIn u (pt (y.1.1.f (rh y * w))) := by
    rw [coverIn_pt (h.mF hz), coverIn_pt (h.mF hw)]; exact congrArg pt e
  have h2 : Fy y (pt z) = Fy y (pt w) := by rw [h.Fy_pt hz, h.Fy_pt hw]; exact N36_2Fin.inj_toHalf hu h1
  exact OnePoint.coe_injective (h.chart.inj ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h2)

theorem cA (hu : u ∈ H) (k : ℤ) : ContinuousOn (Ay u k y) H := by
  have h1 : ContinuousOn y.1.1.ar H := (N29_8Plane.continuousOn_ext0 _)
  have h2 : ContinuousOn (fun z : ℂ => y.1.1.ar (rh y * z)) H := h1.comp (continuous_const.mul continuous_id).continuousOn fun z hz => dil_memH h.pos hz
  exact (((h2.add continuousOn_const).add ((cArg_cont hu).comp h.hF.continuousOn h.mF)).sub continuousOn_const).add
    (continuousOn_const.mul (N57_2Fin.arg_contH.comp (h.hG hu).continuousOn (h.mG hu)))

end Crl

/-- Codes of some gap. -/
def Okx (u : ℂ) (y : Cx) : Prop := ∃ L R n, Crl u L R n y

section Family

variable {Ω : Type} [MeasurableSpace Ω] {c : Ω → Cx} (hc : Measurable c) (h : ∀ ω, Okx u (c ω)) (hu : u ∈ H)
include hc h

theorem meas_rh : Measurable fun ω => rh (c ω) := hc.fst.snd.norm

theorem meas_fz {z : ℂ} (hz : z ∈ H) : Measurable fun ω => (c ω).1.1.f (rh (c ω) * z) := by
  have h1 := N64_2Fin.meas_ev hc.fst.fst ((Complex.measurable_ofReal.comp (meas_rh hc h)).mul_const z)
  convert h1 using 2 with ω
  obtain ⟨L, R, n, h2⟩ := h ω
  exact N64_2Fin.cf_ret (subset_closure (dil_memH h2.pos hz))

theorem meas_az {z : ℂ} (hz : z ∈ H) : Measurable fun ω => (c ω).1.1.ar (rh (c ω) * z) := by
  have h2 : ∀ ω, (rh (c ω) : ℂ) * z ∈ H := fun ω => by obtain ⟨L, R, n, h2⟩ := h ω; exact dil_memH h2.pos hz
  have h1 : Continuous fun q : C(N29_8Plane.Hs, ℝ) × N29_8Plane.Hs => q.1 q.2 := continuous_eval
  have h3 : Measurable fun ω => (⟨(rh (c ω) : ℂ) * z, h2 ω⟩ : N29_8Plane.Hs) := ((Complex.measurable_ofReal.comp (meas_rh hc h)).mul_const z).subtype_mk
  convert h1.measurable.comp (hc.fst.fst.snd.fst.snd.prodMk h3) using 2 with ω
  exact N29_8Plane.ext0_eq _ (h2 ω)

include hu in
/-- **The field of a gap is jointly measurable.** -/
theorem meas_efld (K : ℝ) (k : ℤ) : Measurable fun z : Ω × HField => Efld K u k (c z.1) z.2 := by
  have up : ∀ z ∈ H, ∀ ω, (c ω).1.1.f (rh (c ω) * z) ∈ H := fun z hz ω => by obtain ⟨L, R, n, h2⟩ := h ω; exact h2.mF hz
  have mg : ∀ z ∈ H, Measurable fun ω => Gy u (c ω) z := fun z hz => gi_meas hu (meas_fz hc h hz) (up z hz)
  have ma : ∀ z ∈ H, Measurable fun ω => -chi (dual K) * Ay u k (c ω) z := fun z hz =>
    ((((((meas_az hc h hz).add_const _).add (ca_meas hu (meas_fz hc h hz) (up z hz))).sub_const _).add
      ((Complex.measurable_arg.comp (mg z hz)).const_mul _))).const_mul _
  have h1 := N29_2.measurable_pullAdd_chartFamily (Ω := Ω) (U := hWin) (V := hWin) (fun ω => Gy u (c ω)) (fun ω z => -chi (dual K) * Ay u k (c ω) z)
    (fun ω => by obtain ⟨L, R, n, h2⟩ := h ω; exact h2.hG hu) (fun ω => by obtain ⟨L, R, n, h2⟩ := h ω; exact h2.iG hu)
    (fun ω => by obtain ⟨L, R, n, h2⟩ := h ω; exact h2.mG hu) mg
    (fun ω => by obtain ⟨L, R, n, h2⟩ := h ω; exact continuousOn_const.mul (h2.cA hu k)) ma
  have h2 : Measurable fun z : Ω × HField => (-z.2, z.1) := (N7_1F.measurable_neg_fld.comp measurable_snd).prodMk measurable_fst
  have h3 := h1.comp h2
  have h4 : Measurable fun z : Ω × HField => coordField hWin (Gy u (c z.1)) (Ay u k (c z.1)) (chi (dual K)) (-z.2) := by
    simp only [N64_6Fin.coord_eq]; exact h3
  exact (N47_2FinLaw.meas_signed (dual K)).comp h4

/-- **The charts of the codes are a measurable family.** -/
theorem charts_efl : N69_3Fin.Charts fun ω => Fy (c ω) := by
  have hbs : @BorelSpace Sph _ (borel Sph) := ⟨rfl⟩
  refine ⟨fun ω => by obtain ⟨L, R, n, h2⟩ := h ω; exact h2.chart.cont.mono subset_closure, fun z => ?_⟩
  have h1 := (meas_cdisk u).comp (OnePoint.continuous_coe.measurable.comp (meas_fz hc h z.2))
  convert h1 using 2 with ω
  obtain ⟨L, R, n, h2⟩ := h ω; exact h2.Fy_pt z.2

end Family

end IGBlueprint.Lib.N69_1Fin
