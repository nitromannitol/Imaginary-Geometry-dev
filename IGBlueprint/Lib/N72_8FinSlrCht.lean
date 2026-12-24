import IGBlueprint.Lib.N72_8FinSlrTip
import IGBlueprint.Lib.N72_8FinSlrDefs
import IGBlueprint.Lib.N72_8FinLnrFld
import IGBlueprint.Lib.N63_6FinAct

/-!
# Node 72.8, `RideRun`: the chart of the partner

`cf φ P r`: the half-plane goes to the half disc of radius `r` (`mE`), then through the chart `P` of the past of the strand, then through the map `φ` of the ride. `cf_facts`: it is a chart
into the window of the ride. `passage_gen`: the passage field in a chart, on a cap. `fld_tip`: the field of the partner is the passage field in this chart, up to a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Slr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_plate Plate)
open IGBlueprint.Lib.N72_5Fin (mE mE_mem mE_cont mE_open mE_inj passageField)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_deriv)
open IGBlueprint.Lib.N72_8Fin.Lnr (cq ct cq_sym ct_lift cq_mu ct_va cq_norm va mu_lift hcap_pts)
open Goi (Ride plane corr corr_cont proj_facts)
open QuantumZipper (Hbar)

/-- The chart. -/
def cf (φ P : ℂ → ℂ) (r : ℝ) : SphereMap := fun w => pt (φ (P (r * mE w)))

/-- Its argument. -/
def ca (P : ℂ → ℂ) (a α : ℂ → ℝ) (r : ℝ) (z : ℂ) : ℝ := a (P (r * mu z)) + (α (r * mu z) + va z)

variable {φ P : ℂ → ℂ} {a α : ℂ → ℝ} {r ρ : ℝ} {c : ℂ} {W : Window}

theorem small_im (hr : 0 < r) {w : Sph} (hw : w ∈ closure half) : (r * mE w : ℂ) ∈ Hbar ∧ ‖(r * mE w : ℂ)‖ ≤ r := by
  obtain ⟨h1, h2⟩ := mE_mem hw
  refine ⟨?_, ?_⟩
  · show 0 ≤ (r * mE w : ℂ).im
    rw [Complex.im_ofReal_mul]; exact mul_nonneg hr.le h1
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]; nlinarith

theorem small_H (hr : 0 < r) {z : ℂ} (hz : z ∈ H) : (r * mu z : ℂ) ∈ H := by
  have h : 0 < (mu z).im := (mE_open hz).1
  show 0 < (r * mu z : ℂ).im
  rw [Complex.im_ofReal_mul]; exact mul_pos hr h

theorem cf_cont (hr : 0 < r) (hP : Plate P α) (hm : ∀ z ∈ Hbar, ‖z‖ ≤ r → P z ∈ ball c ρ) (hd : DifferentiableOn ℂ φ (ball c ρ)) : ContinuousOn (cf φ P r) (closure half) :=
  OnePoint.continuous_coe.comp_continuousOn (hd.continuousOn.comp (hP.cont.comp (continuousOn_const.mul mE_cont) fun _ hw => (small_im hr hw).1)
    fun _ hw => hm _ (small_im hr hw).1 (small_im hr hw).2)

/-- **The chart.** -/
theorem cf_facts (hr : 0 < r) (hP : Plate P α) (hm : ∀ z ∈ Hbar, ‖z‖ ≤ r → P z ∈ ball c ρ) (hd : DifferentiableOn ℂ φ (ball c ρ)) (hi : InjOn φ (ball c ρ))
    (hW : MapsTo φ (ball c ρ) (points W)) (hWH : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W)) (ha : Lift (ball c ρ) φ a) :
    ChordChart (cf φ P r) (cf φ P r '' half) (cf φ P r (pt 0)) (cf φ P r pole) ∧ cf φ P r '' half ⊆ half ∧ InjOn coneProjection (cf φ P r '' half) ∧
      Lift H (localCoord (cf φ P r)) (ca P a α r) ∧ MapsTo (localCoord (cf φ P r)) H (points W) := by
  have ev : localCoord (cf φ P r) = fun z => φ (P (r * mu z)) := rfl
  have q0 : ∀ z ∈ H, P (r * mu z) ∈ ball c ρ := fun z hz => hm _ (small_im hr (N4_5.pt_mem_closure_half (le_of_lt hz))).1 (small_im hr (N4_5.pt_mem_closure_half (le_of_lt hz))).2
  have dm : DifferentiableOn ℂ (fun z => (r * mu z : ℂ)) H := fun z hz => ((mu_deriv hz).const_mul (r : ℂ)).differentiableAt.differentiableWithinAt
  have mm : MapsTo (fun z => (r * mu z : ℂ)) H H := fun z hz => small_H hr hz
  have dP : DifferentiableOn ℂ (P ∘ fun z => (r * mu z : ℂ)) H := hP.hol.comp dm mm
  have dF : DifferentiableOn ℂ (localCoord (cf φ P r)) H := hd.comp dP q0
  have mF : MapsTo (localCoord (cf φ P r)) H (points W) := fun z hz => hW (q0 z hz)
  have iF : InjOn (localCoord (cf φ P r)) H := fun z hz w hw e => by
    have h1 := hP.inj (small_H hr hz) (small_H hr hw) (hi (q0 z hz) (q0 w hw) e)
    exact OnePoint.coe_injective (mE_inj (N4_5.pt_mem_closure_half (le_of_lt hz)) (N4_5.pt_mem_closure_half (le_of_lt hw)) (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h1))
  have fp : ∀ z ∈ H, cf φ P r (pt z) = pt (localCoord (cf φ P r) z) := fun z _ => rfl
  have hh : cf φ P r '' half ⊆ half := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, hWH (mF hz), rfl⟩
  have hinj : InjOn (cf φ P r) half := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e; rw [iF hz hw (OnePoint.coe_injective e)]
  have im : cf φ P r '' half = pt '' (localCoord (cf φ P r) '' H) := by
    show cf φ P r '' (pt '' H) = _
    rw [image_image, image_image]; exact image_congr fp
  have ho : IsOpen (cf φ P r '' half) := by
    rw [im]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (N24_3Fin.isOpen_image N59_2Fin.isOpen_uh dF iF)
  have hc := cf_cont hr hP hm hd
  refine ⟨⟨⟨⟨N1_2.isRegion_half, ⟨ho, N1_2.isRegion_half.2.image _ (hc.mono subset_closure)⟩, ⟨mapsTo_image _ _, hinj, surjOn_image _ _⟩, hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩, rfl, rfl⟩,
    hh, ?_, ?_, mF⟩
  · obtain ⟨v, hv, e⟩ := hz
    obtain rfl : v = z := OnePoint.coe_injective e
    exact dF.differentiableAt (N59_2Fin.isOpen_uh.mem_nhds hv)
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ e
    rw [fp z hz, fp w hw] at e ⊢
    exact congrArg pt (hWi (mF hz) (mF hw) (congrArg value e))
  · exact N14_1.lift_comp_on N59_2Fin.isOpen_uh isOpen_ball hd dP q0 ha (N14_1.lift_comp_on N59_2Fin.isOpen_uh N59_2Fin.isOpen_uh hP.hol dm mm hP.lift (mu_lift hr))

/-- **The passage field in a chart**, on a cap, for an argument which is changed by a constant. -/
theorem passage_gen (p : ConeProfile) (x : DiskPair) {f : SphereMap} (hf : ChordChart f (f '' half) (f (pt 0)) (f pole)) (hU : f '' half ⊆ half) (hm : MapsTo (localCoord f) H (points W))
    (hWH : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W)) {b : ℂ → ℝ} (hb : ContinuousOn b H) (e : ℝ) :
    shift (restrictField (hCap (1/4)) (passageField p x f fun z => b z + e)) (e * chi (dual p.K)) =
      pullAdd (hCap (1/4)) (localCoord f) (fun z => -chi (dual p.K) * b z) (plane p x W) := by
  obtain ⟨fp, Fd, -, Fi⟩ := N72_6Fin.Car.chart_facts hf hU
  have cH : points (hCap (1/4)) ⊆ H := fun z hz => (hcap_pts.1 hz).1
  have hHp : points hWin = H := rfl
  have hle : hCap (1/4) ≤ hWin := by show points (hCap (1/4)) ⊆ points hWin; exact cH
  obtain ⟨c1, c2⟩ := proj_facts hWH
  have Pd : DifferentiableOn ℂ (fun z => localCoord coneProjection (localCoord f z)) H := c1.comp Fd hm
  have Pm : MapsTo (fun z => localCoord coneProjection (localCoord f z)) H (points dWin) := fun z hz => c2 (hm hz)
  have Pi : InjOn (fun z => localCoord coneProjection (localCoord f z)) H := fun z hz w hw e => Fi hz hw (hWi (hm hz) (hm hw) e)
  have hcF : ContinuousOn (fun z => corr p (localCoord f z)) H := corr_cont.comp Fd.continuousOn fun z hz => hWH (hm hz)
  have hcc : ContinuousOn (fun z => corr p (localCoord f z) - chi (dual p.K) * (b z + e)) H := hcF.sub (continuousOn_const.mul (hb.add continuousOn_const))
  have e1 : passageField p x f (fun z => b z + e) =
      pullAdd hWin (fun z => localCoord coneProjection (localCoord f z)) (fun z => corr p (localCoord f z) - chi (dual p.K) * (b z + e)) (-x.2) := by
    refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
    · show value (coneProjection (f (pt z))) = value (coneProjection (pt (localCoord f z)))
      rw [fp z hz]
    · dsimp only
      unfold corr; ring
  rw [e1, N21_2.restrictField_pullAdd hle (by rw [hHp]; exact Pd) (by rw [hHp]; exact Pi) (by rw [hHp]; exact Pm) (by rw [hHp]; exact hcc)]
  have b1 := N21_2Fin.pullAdd_shift (Pd.mono cH) (Pi.mono cH) (Pm.mono_left cH) (hcc.mono cH) 0 (-(e * chi (dual p.K)))
    (g' := fun z => corr p (localCoord f z) + -chi (dual p.K) * b z) (fun z _ => by dsimp only; ring) (-x.2)
  rw [N21_2Fin.shift_zero, zero_sub, neg_neg] at b1
  rw [← b1]
  unfold plane
  rw [N4_6FieldCompose.pullAdd_comp c1 hWi c2 (corr_cont.mono hWH) (Fd.mono cH) (Fi.mono cH) (hm.mono_left cH) (b := fun z => -chi (dual p.K) * b z) (continuousOn_const.mul (hb.mono cH))]
  rfl

variable {C : Set Sample} {θ : ℝ} {A : Curve} {t : ℝ} {v : Word} {X : Stage} {h : HField} {s₀ ε δ : ℝ} {κ : ℝ → ℝ} {p : ConeProfile} {x : DiskPair}

/-- **The field of the partner.** -/
theorem fld_tip (hWH : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W)) (R : Ride C (dual p.K) θ (plane p x W) A t v X h φ a s₀ ρ ε κ) (hr : 0 < r) {s : ℝ≥0} (h0 : 0 < s)
    (hs : (s : ℝ≥0∞) < X.life) (hm : ∀ z ∈ Hbar, ‖z‖ ≤ r → zipMap X s z ∈ ball (X.η s₀.toNNReal) ρ) {G : HField} {y : ℝ}
    (hG : restrictField (hCap (1/4)) (shift G (y * chi (dual p.K))) = coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi (dual p.K)) (X.active (dual p.K) h s)) (e : ℝ) :
    restrictField (hCap (1/4)) G = shift (restrictField (hCap (1/4)) (passageField p x (cf φ (zipMap X s) r) fun z => ca (zipMap X s) a (zipArg X s) r z + e))
      ((θ - y + e) * chi (dual p.K)) := by
  have hP := zip_plate R.reg h0 hs.le
  obtain ⟨f1, f2, -, f4, f5⟩ := cf_facts hr hP hm R.diff R.inj R.maps hWH hWi R.lift
  have key := passage_gen p x f1 f2 f5 hWH hWi f4.1 e
  set X' := chi (dual p.K) with hX
  set P := zipMap X s with hPd
  set B : Window := win (ball (X.η s₀.toNNReal) ρ) with hB
  have hBp : points B = ball (X.η s₀.toNNReal) ρ := isOpen_ball.interior_eq
  have cH : points (hCap (1/4)) ⊆ H := fun z hz => (hcap_pts.1 hz).1
  have hle : hCap (1/4) ≤ hWin := by show points (hCap (1/4)) ⊆ points hWin; exact cH
  have hHp : points hWin = H := rfl
  have hBle : B ≤ hWin := by show points B ⊆ points hWin; rw [hBp]; exact R.up
  have hsy := cq_sym hr
  have hb : points (hCap (1/4)) ⊆ ball 0 (1/2) := fun z hz => mem_ball_zero_iff.2 ((hcap_pts.1 hz).2.trans (by norm_num))
  have Cd := hsy.diff.mono hb
  have Ci := hsy.inj.mono hb
  have Cm : MapsTo (cq r) (points (hCap (1/4))) (points hWin) := fun z hz => hsy.up z (hb hz) (cH hz)
  have Cc : ContinuousOn (fun z => -X' * (ct r z).im) (points (hCap (1/4))) := continuousOn_const.mul ((ct_lift hr).1.mono hb)
  have Pc : ContinuousOn (fun z => -X' * zipArg X s z) (points hWin) := continuousOn_const.mul hP.lift.1
  have Dd : DifferentiableOn ℂ (P ∘ cq r) (points (hCap (1/4))) := hP.hol.comp Cd Cm
  have Di : InjOn (P ∘ cq r) (points (hCap (1/4))) := hP.inj.comp Ci Cm
  have Dm : MapsTo (P ∘ cq r) (points (hCap (1/4))) (points B) := fun z hz => by
    rw [hBp]; exact hm _ (N59_1Fin.H_sub (Cm hz)) (cq_norm hr (mem_ball_zero_iff.1 (hb hz))).le
  have Dc : ContinuousOn (fun z => -X' * zipArg X s (cq r z) + -X' * (ct r z).im) (points (hCap (1/4))) := (Pc.comp Cd.continuousOn Cm).add Cc
  have Rd : DifferentiableOn ℂ φ (points B) := by rw [hBp]; exact R.diff
  have Ri : InjOn φ (points B) := by rw [hBp]; exact R.inj
  have Rm : MapsTo φ (points B) (points W) := by rw [hBp]; exact R.maps
  have Rc : ContinuousOn (fun z => -X' * a z) (points B) := by rw [hBp]; exact continuousOn_const.mul R.lift.1
  rw [N29_12Fin.restrict_shift hle, ← N63_6Fin.active_eq R.reg hs.le] at hG
  unfold coordField at hG
  rw [N4_6FieldCompose.pullAdd_comp (by rw [hHp]; exact hP.hol) (by rw [hHp]; exact hP.inj) (by rw [hHp]; exact hP.up) Pc Cd Ci Cm Cc,
    ← N25_6Fin.pullAdd_restr Dd Di Dm hBle Dc h, R.fld] at hG
  have a2 := N21_2Fin.pullAdd_shift Dd Di Dm Dc (θ * X') 0 (g' := fun z : ℂ => -X' * zipArg X s (cq r z) + -X' * (ct r z).im) (fun z _ => by simp)
    (coordField B φ a X' (plane p x W))
  rw [sub_zero] at a2
  have a3 := hG.trans a2
  unfold coordField at a3
  rw [N4_6FieldCompose.pullAdd_comp Rd Ri Rm Rc Dd Di Dm Dc] at a3
  have a5 : pullAdd (hCap (1/4)) (φ ∘ (P ∘ cq r)) (fun z => -X' * a ((P ∘ cq r) z) + (-X' * zipArg X s (cq r z) + -X' * (ct r z).im)) (plane p x W) =
      pullAdd (hCap (1/4)) (localCoord (cf φ P r)) (fun z => -X' * ca P a (zipArg X s) r z) (plane p x W) := by
    have ec : ∀ z ∈ points (hCap (1/4)), cq r z = r * mu z ∧ (ct r z).im = va z := fun z hz =>
      ⟨cq_mu (le_of_lt (cH hz)) ((hcap_pts.1 hz).2.trans (by norm_num)), ct_va (le_of_lt (cH hz)) ((hcap_pts.1 hz).2.trans (by norm_num))⟩
    refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
    · show φ (P (cq r z)) = φ (P (r * mu z)); rw [(ec z hz).1]
    · dsimp only [Function.comp, ca]
      rw [(ec z hz).2, (ec z hz).1]; ring
  rw [a5, ← key] at a3
  have a4 := congrArg (fun h => shift h (-(y * X'))) a3
  rw [N25_2Pin.shift_shift, N25_2Pin.shift_shift, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero] at a4
  rw [a4]
  congr 1; ring

end IGBlueprint.Lib.N72_8Fin.Slr
