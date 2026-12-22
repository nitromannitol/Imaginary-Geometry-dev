import IGBlueprint.Lib.N62_5FinCor
import IGBlueprint.Lib.N43_3FinRsl

/-!
# Node 62.5: the landing record and the unzipped field are measurable

`null_hit`: the event of a regular landing is measurable up to a null set. `aem_unz`: on it the unzipped field is a measurable function of
the field. `aem_rec`: the record too, by `rec_meas`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin.Rsm
open IGBlueprint.Lib.N62_2Fin
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open SupercriticalConformalCovariance (IsConformalBijection)
local notation "QH" => QuantumZipper.H

variable {k θ : ℝ} {b : Steps} {z : ℂ}

theorem chi_pos' (hk : flowing k) : 0 < chi k := by
  have h1 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  unfold chi QuantumZipper.chiC
  rw [sub_pos, div_lt_div_iff₀ two_pos h1, h2]
  linarith [hk.2]

theorem two_lam_ne (hk : flowing k) (hk2 : k ≠ 2) : 2 * lam k ≠ period k := fun h => hk2 (by
  have h1 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  unfold period lam chi QuantumZipper.chiC InteractingSLE.sleLambda at h
  field_simp at h
  nlinarith [h, h2])

/-- The path of an arrival, as a measurable function of the field. -/
def crv (k θ : ℝ) (b : Steps) (z : ℂ) (h : HField) : Curve := curveOf z (halfRay k θ b z h)

theorem meas_crv (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : Measurable (crv k θ b z) :=
  (measurable_curveOf z).comp (version (θ := θ) hk hb hz).1

theorem ae_crv (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law, crv k θ b z h = (⟨k, θ, b, z, h⟩ : Arrival).stem := by
  filter_upwards [ae_rg (θ := θ) hk hb hz] with h h1 using curveOf_eq h1

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel in
/-- **The event of a regular landing.** -/
theorem null_hit (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    NullMeasurableSet {h | (⟨k, θ, b, z, h⟩ : Arrival).regularHit} b.law := by
  have hc := meas_crv (θ := θ) hk hb hz
  have hx : Measurable fun h => (value (crv k θ b z h).finish).re :=
    N43_3Fin.measurable_re.comp (N43_3Fin.measurable_finish.comp hc)
  have h1 : MeasurableSet {h | (crv k θ b z h).finish = realPt (value (crv k θ b z h).finish).re ∧
      (value (crv k θ b z h).finish).re ∉ (b.changes : Set ℝ)} :=
    (measurableSet_eq_fun (N43_3Fin.measurable_finish.comp hc)
      ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable.comp hx)).inter
      (hx b.changes.finite_toSet.measurableSet.compl)
  refine h1.nullMeasurableSet.congr ?_
  filter_upwards [ae_crv (θ := θ) hk hb hz, ae_wlk (θ := θ) hk hb hz] with h e ⟨q, hq⟩
  refine propext ?_
  show ((crv k θ b z h).finish = realPt (value (crv k θ b z h).finish).re ∧ (value (crv k θ b z h).finish).re ∉ (b.changes : Set ℝ)) ↔ _
  rw [e]
  exact ⟨fun h2 => ⟨⟨hq.clo, hq.open_sub, h2.1⟩, h2.2⟩, fun h2 => ⟨h2.1.2.2, h2.2⟩⟩

/-- A measurable event on which a property holds. -/
theorem exists_core {P : Measure HField} {p : HField → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∃ G : Set HField, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧ ∀ ω ∈ G, p ω := by
  obtain ⟨T, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  exact ⟨Tᶜ, h2.compl, measure_eq_zero_iff_ae_notMem.1 h3, fun ω hω => not_not.1 fun hn => hω (h1 hn)⟩

/-- **The unzipped field is a function of the field.** -/
theorem aem_unz (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {P : Measure HField}
    (hA : ∀ᵐ h ∂P, crv k θ b z h = (⟨k, θ, b, z, h⟩ : Arrival).stem ∧ ∃ l r, Hyd z (halfRay k θ b z h) (halfPath k θ b z h)
      (⟨k, θ, b, z, h⟩ : Arrival).x l r) :
    AEMeasurable (fun h => (⟨k, θ, b, z, h⟩ : Arrival).unzipped) P := by
  classical
  obtain ⟨G, hG, hGa, hGp⟩ := exists_core hA
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_hyd
  have hc := meas_crv (θ := θ) hk hb hz
  have hN : MeasurableSet {c : Curve | c ∈ Nice} := measurableSet_nice
  -- the chart, jointly measurable
  let u : IGBlueprint.H → Curve → ℂ := fun y c => if c ∈ Nice then Ψ c y else y
  have hu : Measurable (Function.uncurry u) := measurable_uncurry_of_continuous_of_measurable
    (fun c => by
      by_cases h1 : c ∈ Nice
      · have e : (fun y => u y c) = fun y : IGBlueprint.H => Ψ c y := funext fun y => ite_eq_left h1
        rw [e]; exact (hΨ c h1).1.1.continuousOn.comp_continuous continuous_subtype_val fun y => y.2
      · have e : (fun y => u y c) = fun y : IGBlueprint.H => (y : ℂ) := funext fun y => ite_eq_right h1
        rw [e]; exact continuous_subtype_val)
    fun y => Measurable.ite hN (hΨm y) measurable_const
  have hHm : MeasurableSet (IGBlueprint.H) := QuantumZipper.isOpen_H.measurableSet
  let F : HField × ℂ → ℂ := fun x => if h : x.2 ∈ IGBlueprint.H then u ⟨x.2, h⟩ (crv k θ b z x.1) else x.2
  have hF : Measurable F := by
    refine Measurable.dite (s := {x : HField × ℂ | x.2 ∈ IGBlueprint.H})
      (f := fun x => u ⟨x.1.2, x.2⟩ (crv k θ b z x.1.1)) (g := fun x => x.1.2) ?_ (measurable_snd.comp measurable_subtype_coe)
      (measurable_snd hHm)
    exact hu.comp (((measurable_snd.comp measurable_subtype_coe).subtype_mk).prodMk (hc.comp (measurable_fst.comp measurable_subtype_coe)))
  have hFe : ∀ ω ∈ G, EqOn (fun y => F (ω, y)) (hf (halfPath k θ b z ω)) H := fun ω hω y hy => by
    obtain ⟨e1, l, r, hH⟩ := hGp ω hω
    have hn : crv k θ b z ω ∈ Nice := by rw [e1]; exact hH.nice
    have e2 : F (ω, y) = Ψ (crv k θ b z ω) y := by
      show (if h : y ∈ IGBlueprint.H then u ⟨y, h⟩ (crv k θ b z ω) else y) = _
      rw [dite_eq_left hy]; exact ite_eq_left hn
    have hn' : halfPath k θ b z ω ∈ Nice := hH.nice
    show F (ω, y) = _
    rw [e2, e1]
    exact hH.eq_psi (hΨ _ hn').1.2.mapsTo (hΨ _ hn').2 hy
  obtain ⟨T, hT, hTe⟩ := N43_3Fin.Rst.mea_lift hF
  have hTe' : ∀ ω ∈ G, ∀ y ∈ H, T (ω, y) = (halfPath k θ b z ω).hydroArg y := fun ω hω => by
    obtain ⟨-, l, r, hH⟩ := hGp ω hω
    exact hTe ω _ (hH.near.diff.congr (hFe ω hω)) (N5_2Fin.lift_congr QuantumZipper.isOpen_H hH.lift.1 (hFe ω hω).symm) hH.lift.2
  let f : HField → ℂ → ℂ := fun ω v => if ω ∈ G then F (ω, v) else v
  let g : HField → ℂ → ℝ := fun ω v => if ω ∈ G then θ * chi k - chi k * T (ω, v) else 0
  have hfe : ∀ ω ∈ G, EqOn (f ω) (hf (halfPath k θ b z ω)) H := fun ω hω v hv => (ite_eq_left hω).trans (hFe ω hω hv)
  have hge : ∀ ω ∈ G, EqOn (g ω) (fun v => θ * chi k - chi k * (halfPath k θ b z ω).hydroArg v) H := fun ω hω v hv =>
    (ite_eq_left hω).trans (by rw [hTe' ω hω v hv])
  have hid : ∀ ω ∉ G, f ω = id := fun ω hω => funext fun v => ite_eq_right hω
  have hconf : ∀ ω, N42_1Fin.Conf (f ω) := fun ω => by
    by_cases hω : ω ∈ G
    · obtain ⟨-, l, r, hH⟩ := hGp ω hω
      exact ⟨hH.near.diff.congr (hfe ω hω), hH.bij.injOn.congr (hfe ω hω).symm, fun v hv => by
        rw [hfe ω hω hv]; exact (hH.bij.mapsTo hv).1⟩
    · rw [hid ω hω]; exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  have hgc : ∀ ω, ContinuousOn (g ω) H := fun ω => by
    by_cases hω : ω ∈ G
    · obtain ⟨-, l, r, hH⟩ := hGp ω hω
      exact (continuousOn_const.sub (continuousOn_const.mul hH.lift.1.1)).congr (hge ω hω)
    · exact continuousOn_const.congr fun v _ => ite_eq_right hω
  have hm := N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) f g (fun ω => (hconf ω).hol) (fun ω => (hconf ω).inj)
    (fun ω => (hconf ω).maps) (fun v _ => Measurable.ite hG (hF.comp (measurable_id.prodMk measurable_const)) measurable_const) hgc
    fun v _ => Measurable.ite hG (measurable_const.sub (measurable_const.mul (hT.comp (measurable_id.prodMk measurable_const)))) measurable_const
  refine ⟨fun ω => pullAdd hWin (f ω) (g ω) ω, hm.comp (measurable_id.prodMk measurable_id), ?_⟩
  filter_upwards [hGa] with ω hω
  obtain ⟨-, l, r, hH⟩ := hGp ω hω
  rw [unz_eq (a := ⟨k, θ, b, z, ω⟩) hH]
  exact (N42_1Fin.pullAdd_congr (hfe ω hω) (hge ω hω) _).symm

/-- **The record is a function of the field.** -/
theorem aem_rec (hk : flowing k) (hk2 : k ≠ 2) (hb : b.valid) (hz : z ∈ H) {P : Measure HField} {m : HField → ℂ → ℝ}
    (hA : ∀ᵐ h ∂P, crv k θ b z h = (⟨k, θ, b, z, h⟩ : Arrival).stem ∧ Core ⟨k, θ, b, z, h⟩ (m h)) :
    AEMeasurable (fun h => (⟨k, θ, b, z, h⟩ : Arrival).record) P := by
  obtain ⟨G, hG, hGa, hGp⟩ := exists_core hA
  have hc := meas_crv (θ := θ) hk hb hz
  let A : HField → Arrival := fun h => ⟨k, θ, b, z, h⟩
  let x : HField → ℝ := fun h => (value (crv k θ b z h).finish).re
  have hx : Measurable x := N43_3Fin.measurable_re.comp (N43_3Fin.measurable_finish.comp hc)
  have hSl : ∀ ω ∈ G, Slit (crv k θ b z ω) z (x ω) (A ω).port (A ω).seam := fun ω hω => by
    obtain ⟨e, h1⟩ := hGp ω hω
    have e' : x ω = (A ω).x := by show (value (crv k θ b z ω).finish).re = _; rw [e]; rfl
    rw [e, e']; exact h1.slit
  obtain ⟨R, hR, hRe⟩ := N62_7Fin.exists_real hG hc fun ω hω => ⟨_, _, _, _, hSl ω hω⟩
  obtain ⟨l, r, hl, hr, hlr⟩ := N62_7Fin.exists_corners hG hR hx (e := fun ω => (A ω).port) (fun ω hω => ⟨_, _, hSl ω hω⟩) hRe
  have hU : AEMeasurable (fun h => (A h).unzipped) P := aem_unz hk hb hz (hA.mono fun h h1 => ⟨h1.1, _, _, h1.2.hyd⟩)
  have hP : period k ≠ 0 := by
    have h1 : 0 < chi k := chi_pos' hk
    show 2 * π * chi k ≠ 0
    positivity
  obtain ⟨hj, hs⟩ := rec_meas (P := P) (k := k) (U := fun h => (A h).unzipped) (l := l) (r := r) (s := fun h => (A h).seam)
    (j := fun h => (A h).index) hP (two_lam_ne hk hk2) hU hl.aemeasurable hr.aemeasurable (by
      filter_upwards [hGa] with ω hω
      obtain ⟨-, h1⟩ := hGp ω hω
      obtain ⟨e1, e2⟩ := hlr ω hω
      rw [e1, e2]
      exact ⟨h1.slit.mid.1, h1.slit.mid.2, h1.west, h1.east⟩)
  refine AEMeasurable.prodMk (f := fun h => (A h).stem) (hc.aemeasurable.congr ?_) (hj.prodMk hs)
  filter_upwards [hA] with h h1 using h1.1

end IGBlueprint.Lib.N62_5Fin
