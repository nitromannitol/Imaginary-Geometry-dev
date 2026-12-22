import IGBlueprint.Lib.N7_3FinConn
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N14_1LiftAgreement
import IGBlueprint.Lib.N6_4FinCouple
import IGBlueprint.Lib.N4_5ZA
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N4_1GapLift
import IGBlueprint.Lib.N4_1Pull

/-!
# Node 7.3: the field along the walk

`FRel k s f h g`: the field `g` is the field `h` read in the chart `f`, with the argument that vanishes
over the opposite ray. The relation composes (`FRel.comp`), and it determines `g` (`FRel.unique`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)
open IGBlueprint.Lib.N6_4Fin (Al img posL posR Lands Cut dom)
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol logDerivFwd)

/-- The field `g` is the field `h` in the chart `f`, with argument zero over the opposite ray. -/
def FRel (k : ℝ) (s : Side) (f : SphereMap) (h g : HField) : Prop :=
  ∃ A : ℂ → ℝ, Lift H (localCoord f) A ∧
    (∀ y : ℝ, f (realPt y) ∈ s.opp.physicalRay → Tendsto A (𝓝[H] (y : ℂ)) (𝓝 0)) ∧
    g = coordField hWin (localCoord f) A (chi k) h

theorem points_hWin : points hWin = H := rfl

variable {k : ℝ} {s : Side} {f ζ : SphereMap} {h g g' : HField}

theorem lift_const {F : ℂ → ℂ} {a : ℝ} (ha : 0 < a) (hF : ∀ z ∈ H, deriv F z = (a : ℂ)) :
    Lift H F fun _ => 0 := by
  refine ⟨continuousOn_const, fun z hz => ?_⟩
  rw [hF z hz]
  refine ⟨by exact_mod_cast ha.ne', ?_⟩
  unfold cis
  rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  simp

theorem localCoord_aff (a c : ℝ) : localCoord (aff a c) = fun z : ℂ => (a : ℂ) * z + c := rfl

theorem lift_aff {a : ℝ} (ha : 0 < a) (c : ℝ) : Lift H (localCoord (aff a c)) fun _ => 0 := by
  refine lift_const ha fun z _ => ?_
  rw [localCoord_aff]
  have h1 : HasDerivAt (fun z : ℂ => (a : ℂ) * z + c) ((a : ℂ) * 1) z :=
    ((hasDerivAt_id z).const_mul (a : ℂ)).add_const (c : ℂ)
  rw [h1.deriv, mul_one]

/-- An affine chart changes nothing in the argument. -/
theorem FRel.scale {a : ℝ} (ha : 0 < a) (c : ℝ) (h : HField) :
    FRel k s (aff a c) h (pullAdd hWin (fun z => (a : ℂ) * z + c) (fun _ => 0) h) := by
  refine ⟨fun _ => 0, lift_aff ha c, fun _ _ => tendsto_const_nhds, ?_⟩
  unfold coordField
  rw [localCoord_aff]
  congr 1
  funext z
  simp

theorem FRel.refl (h : HField) : FRel k s id h h := by
  have h1 := FRel.scale (k := k) (s := s) one_pos 0 h
  have h2 : aff 1 0 = (id : SphereMap) := by
    funext p
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (((1 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) = pt z
      simp
  rw [h2] at h1
  have h3 : pullAdd hWin (fun z : ℂ => ((1 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) (fun _ => 0) h = h := by
    have hd : ∀ z : ℂ, deriv (fun z : ℂ => ((1 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) z = 1 := fun z => by
      have h4 : (fun z : ℂ => ((1 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) = fun z => z := by
        funext z
        simp
      rw [h4]
      exact deriv_id z
    have h5 : PullAdd (V := hWin) (fun z : ℂ => ((1 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) (fun _ => 0) h h := by
      intro φ
      refine ⟨φ, fun z hz => ⟨z, φ.tsupport_subset hz, by simp⟩, fun z _ => ?_, by simp⟩
      rw [hd z]
      simp
    exact N4_1.pullAdd_unique (fun z _ => by rw [hd z]; exact one_ne_zero)
      (Classical.epsilon_spec ⟨_, h5⟩) h5
  rwa [h3] at h1

/-- Limits of the local coordinate at a real boundary value. -/
theorem Emb.lim (hz : Emb ζ) {y z : ℝ} (e : ζ (realPt y) = realPt z) :
    Tendsto (localCoord ζ) (𝓝[H] (y : ℂ)) (𝓝[H] (z : ℂ)) := by
  have h1 : Tendsto pt (𝓝[H] (y : ℂ)) (𝓝[closure half] (realPt y)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (y : ℂ)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
  have h2 := (hz.cont _ (realPt_mem y)).tendsto.comp h1
  rw [e] at h2
  have h3 := (N4_5.continuousAt_value (OnePoint.coe_ne_infty (z : ℂ))).tendsto.comp h2
  exact tendsto_nhdsWithin_iff.2 ⟨h3, eventually_nhdsWithin_of_forall fun w hw => hz.mapsH hw⟩

/-- **Composition.** -/
theorem FRel.comp (hf : Emb f) (hz : Emb ζ) (h1 : FRel k s f h g) (h2 : FRel k s ζ g g')
    (ho : ∀ y : ℝ, f (ζ (realPt y)) ∈ s.opp.physicalRay → ζ (realPt y) ∈ s.opp.physicalRay) :
    FRel k s (f ∘ ζ) h g' := by
  obtain ⟨A, hA, hA0, rfl⟩ := h1
  obtain ⟨B, hB, hB0, rfl⟩ := h2
  have he : EqOn (localCoord f ∘ localCoord ζ) (localCoord (f ∘ ζ)) H := fun z hz' => by
    show value (f (pt (localCoord ζ z))) = value (f (ζ (pt z)))
    rw [hz.pt_eq hz']
  have hL := N14_1.lift_comp_on QuantumZipper.isOpen_H QuantumZipper.isOpen_H hf.diff hz.diff
    hz.mapsH hA hB
  refine ⟨fun z => A (localCoord ζ z) + B z, N6_4Fin.lift_congr hL he.symm, fun y hy => ?_, ?_⟩
  · have h3 := ho y hy
    obtain ⟨z, hz', e⟩ := id h3
    have h4 := (hA0 z (by rw [e]; exact hy)).comp (hz.lim e.symm)
    simpa using h4.add (hB0 y h3)
  · exact N14_1.coordField_comp_on (chi k) hf.diff hf.injH hf.mapsH hA.1 hz.diff hz.injH hz.mapsH
      hB.1 he (fun _ _ => rfl) h

/-- **The relation determines the field.** -/
theorem FRel.unique (h1 : FRel k s f h g) (h2 : FRel k s f h g')
    (hy : ∃ y : ℝ, f (realPt y) ∈ s.opp.physicalRay) : g = g' := by
  obtain ⟨A, hA, hA0, rfl⟩ := h1
  obtain ⟨B, hB, hB0, rfl⟩ := h2
  obtain ⟨y, hy⟩ := hy
  have : (𝓝[{c : ℂ | 0 < c.im}] (y : ℂ)).NeBot := Cut.neBot_H y
  have he := N14_1.lift_eq_of_common_limit (convex_halfSpace_im_gt 0).isPreconnected hA hB
    (hA0 y hy) (hB0 y hy)
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z hz => by rw [he hz]) h

theorem FRel.congr {f' : SphereMap} (h1 : FRel k s f h g) (he : EqOn f' f (closure half)) :
    FRel k s f' h g := by
  obtain ⟨A, hA, hA0, rfl⟩ := h1
  have he' : EqOn (localCoord f') (localCoord f) H := fun z hz => by
    show value (f' (pt z)) = value (f (pt z))
    rw [he (subset_closure ⟨z, hz, rfl⟩)]
  refine ⟨A, N6_4Fin.lift_congr hA he', fun y hy => hA0 y ?_, ?_⟩
  · rwa [he (realPt_mem y)] at hy
  · exact (N14_1.pullAdd_congrOn he' (fun _ _ => rfl) h).symm

/-- The pocket reading is of this form. -/
theorem FRel.inPocket {q : Pocket} (hc : q.calibrated) (hs : q.side = s.opp) (h : HField)
    (hb : ∀ y : ℝ, q.chart (realPt y) ∈ s.opp.physicalRay → y ∈ s.opp.ray) :
    FRel k s q.chart h (q.inPocket k h) :=
  ⟨q.arg, hc.1, fun y hy => hc.2 y (by rw [hs]; exact hb y hy), rfl⟩

/-- **The active field is the field in the chart of the stage.** -/
theorem Stop.frel {a : Stage} {t : NNReal} {A : Set ℂ} {x : ℝ} {c : Curve}
    (hS : Stop s a.toDrive.realDriver t A (a.zipChart t) x c) (h : HField) :
    FRel k s (a.zipChart t) h (a.active k h t) := by
  have hW := hS.cut.cont
  have hW0 := hS.cut.zero
  have ht : (0 : ℝ) ≤ t := t.coe_nonneg
  have he : EqOn (localCoord (a.zipChart t)) (fwdMapInv a.toDrive.realDriver t) H := fun z hz => by
    show value (a.zipChart t (pt z)) = _
    rw [hS.cut.inv z hz]
    rfl
  refine ⟨fun z => -N37_3.logTerm a.toDrive.realDriver t z, ?_, fun y hy => ?_, ?_⟩
  · refine N6_4Fin.lift_congr (g := localCoord (a.zipChart t))
      (f := fwdMapInv a.toDrive.realDriver t) ⟨(N37_3.continuousOn_logTerm hW hW0 ht).neg,
        fun z hz => ?_⟩ he
    have hd := hS.inv_mem hz
    set L := logDerivFwd a.toDrive.realDriver t (fwdMapInv a.toDrive.realDriver t z) with hL
    have h1 : HasDerivAt (fwdMap a.toDrive.realDriver t) (Complex.exp L)
      (fwdMapInv a.toDrive.realDriver t z) := QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW ht hd
    have h2 : DifferentiableAt ℂ (fwdMapInv a.toDrive.realDriver t) z :=
      (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).differentiableAt
        (QuantumZipper.isOpen_H.mem_nhds hz)
    have h3 := h1.comp z h2.hasDerivAt
    have h4 : HasDerivAt (fwdMap a.toDrive.realDriver t ∘ fwdMapInv a.toDrive.realDriver t) 1 z := by
      refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
      exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht hw
    have h5 := h3.unique h4
    have h6 : deriv (fwdMapInv a.toDrive.realDriver t) z = Complex.exp (-L) := by
      rw [Complex.exp_neg]
      exact eq_inv_of_mul_eq_one_right h5
    rw [h6]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    have h7 : N37_3.logTerm a.toDrive.realDriver t z = L.im := rfl
    show Complex.exp (-L) = ‖Complex.exp (-L)‖ * cis (-N37_3.logTerm a.toDrive.realDriver t z)
    rw [h7, Complex.norm_exp]
    unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  · obtain ⟨z, hz, e⟩ := hy
    have hz' : s.sign * z < 0 := by
      have : 0 < s.opp.sign * z := hz
      rw [sign_opp] at this
      linarith
    have ha := hS.opp_alive hz'
    have h1 : (z : ℂ) ∉ closure (fwdHull a.toDrive.realDriver t) := by
      intro hm
      have h2 := hS.cut.ev_dom ha
      rw [eventually_nhdsWithin_iff] at h2
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 hm _ h2
      exact (hw hw'.1).2 hw'
    have h2 := N4_5ZA.base_tendsto hW hW0 ht (φ := fwdMapInv a.toDrive.realDriver t)
      (fun w hw => (hS.inv_mem hw).1) (hS.lim e.symm) h1
    have h3 := h2.neg
    rw [neg_zero] at h3
    exact h3
  · refine (N14_1.pullAdd_congrOn he (fun z _ => ?_) h).symm
    show -chi k * -N37_3.logTerm a.toDrive.realDriver t z = _
    rw [neg_mul_neg]
    rfl

end IGBlueprint.Lib.N7_3Fin
