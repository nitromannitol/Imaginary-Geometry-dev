import IGBlueprint.Lib.N49_2FinUni
import IGBlueprint.Lib.N49_1FinTot
import IGBlueprint.Lib.N49_1FinSur
import IGBlueprint.Lib.N20_1Rotate

/-!
# Node 49.2: the cut of a radial path, for a general mark

`chartR`: the chart of a cut. `Aft`: `r'` is the path `r` after `T`, turned such that the mark starts at `2π`. `inv_aft`, `tip_aft`, `Ur_aft`:
the maps, the tips and the domains of `r'` in the chart of the cut. `composeStep`: a cut after a cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole cdisc_eq mem_cdisc roundIn_dth dth_roundIn image_dth)
open IGBlueprint.Lib.N49_1Fin (Cu Ur Cr Fine cis_add cis_ne cis_neg cis_mul_neg cis_two_pi)
open IGBlueprint.Lib.RadSew (shiftW continuous_shiftW)

variable {s : Side} {q v : ℂ} {r r' : Radial} {T t : ℝ≥0} {i : ℕ}

theorem closD : closure D = Metric.closedBall (0:ℂ) 1 := closure_ball _ one_ne_zero

theorem FineR.gen (F : FineR s v r) (t : ℝ≥0) : diskGenerated r.W t := F.valid.2 t (by rw [F.life]; exact ENNReal.coe_lt_top)

theorem FineR.whole (F : FineR s v r) : Whole r := ⟨F.life, F.valid, F.tends, F.cW⟩

theorem FineR.cu (F : FineR s v r) (hv : v ∈ H) (hs : (⟨v, r, ix s, T⟩ : OneCut).separated) : Cu ⟨v, r, ix s, T⟩ := ⟨hs, hv, F.cW, F.gen T⟩

/-- **The step `ChartR`.** -/
theorem chartR : ChartR := fun s v r T hv F hs => by
  have h := F.cu hv hs
  exact ⟨h.v_mem, h.extended, h.f_centre, h.U_half⟩

/-- `r'` is the path `r` after the time `T`, turned such that the mark `i` starts at `2π`. -/
structure Aft (i : ℕ) (r r' : Radial) (T : ℝ≥0) : Prop where
  cW : Continuous r.W
  gen : ∀ t, diskGenerated r.W t
  gen' : ∀ t, diskGenerated r'.W t
  eq : ∀ t : ℝ≥0, r'.W t = r.W (T+t) + (2*π - r.V i T)
  mark : ∀ t : ℝ≥0, r'.V 1 t = r.V i (T+t) + (2*π - r.V i T)

namespace Aft

variable (h : Aft i r r' T)
include h

theorem drv : r'.W = fun s => -(r.V i T) + shiftW r.W T s + 2 * π * ((1:ℤ):ℝ) := funext fun s => by
  rw [h.eq]; show _ = -(r.V i T) + r.W (T + s) + _; push_cast; ring

theorem cshift : Continuous (shiftW r.W T) := continuous_shiftW h.cW T

theorem crot : Continuous fun s => -(r.V i T) + shiftW r.W T s := continuous_const.add h.cshift

theorem gen_rot (t : ℝ≥0) : diskGenerated (fun s => -(r.V i T) + shiftW r.W T s) t := by
  have h1 := h.gen' t
  rw [h.drv] at h1
  unfold diskGenerated at h1 ⊢
  have e : radialInv (fun s => -(r.V i T) + shiftW r.W T s + 2 * π * ((1:ℤ):ℝ)) t = radialInv (fun s => -(r.V i T) + shiftW r.W T s) t :=
    N21_2Fin.radialInv_turn 1 _ t
  have e' : radialMap (fun s => -(r.V i T) + shiftW r.W T s + 2 * π * ((1:ℤ):ℝ)) t = radialMap (fun s => -(r.V i T) + shiftW r.W T s) t :=
    N21_2Fin.radialMap_turn 1 _ t
  have e'' : radialDomain (fun s => -(r.V i T) + shiftW r.W T s + 2 * π * ((1:ℤ):ℝ)) t = radialDomain (fun s => -(r.V i T) + shiftW r.W T s) t :=
    N21_2Fin.radialDomain_turn 1 _ t
  have e3 : radialTip (fun s => -(r.V i T) + shiftW r.W T s + 2 * π * ((1:ℤ):ℝ)) = radialTip (fun s => -(r.V i T) + shiftW r.W T s) :=
    funext fun t => N21_2Fin.radialTip_turn 1 _ t
  rw [e, e', e'', e3] at h1
  exact h1

theorem gen_shift (t : ℝ≥0) : ContinuousOn (radialInv (shiftW r.W T) t) (closure D) := by
  -- turn back
  have h1 := (h.gen_rot t).1
  have e : ∀ z ∈ D, radialInv (shiftW r.W T) t z = cis (r.V i T) * radialInv (fun s => -(r.V i T) + shiftW r.W T s) t (cis (-(r.V i T)) * z) :=
    fun z hz => by rw [N20_1.radialInv_rotate h.cshift hz, ← mul_assoc, cis_mul_neg, one_mul]
  have hm : MapsTo (fun z => cis (-(r.V i T)) * z) (closure D) (closure D) := fun z hz => by
    rw [closD, mem_closedBall_zero_iff] at hz ⊢; rwa [norm_mul, norm_cis, one_mul]
  have h2 : ContinuousOn (fun z => cis (r.V i T) * radialInv (fun s => -(r.V i T) + shiftW r.W T s) t (cis (-(r.V i T)) * z)) (closure D) :=
    continuousOn_const.mul (h1.comp (by fun_prop) hm)
  intro v hv
  by_cases hvD : v ∈ D
  · have h3 := (h2 v hv).mono (subset_closure (s := D))
    have h4 : ContinuousAt (radialInv (shiftW r.W T) t) v := by
      refine (h3.continuousAt (Metric.isOpen_ball.mem_nhds hvD)).congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hvD] with z hz using (e z hz).symm
    exact h4.continuousWithinAt
  · have h5 : radialInv (shiftW r.W T) t v = _ := RadSew.radialInv_eq_limit h.cshift hv hvD
      (((h2 v hv).mono (subset_closure (s := D))).tendsto.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz using (e z hz).symm))
    have h6 : EqOn (radialInv (shiftW r.W T) t) (fun z => cis (r.V i T) * radialInv (fun s => -(r.V i T) + shiftW r.W T s) t (cis (-(r.V i T)) * z)) (closure D) :=
      fun z hz => by
        by_cases hzD : z ∈ D
        · exact e z hzD
        · exact RadSew.radialInv_eq_limit h.cshift hz hzD (((h2 z hz).mono (subset_closure (s := D))).tendsto.congr' (by
            filter_upwards [self_mem_nhdsWithin] with y hy using (e y hy).symm))
    exact (h2.congr h6) v hv

/-- The maps of the path after the cut, on the closed disk. -/
theorem inv_rot {z : ℂ} (hz : z ∈ closure D) : cis (r.V i T) * r'.inv t z = radialInv (shiftW r.W T) t (cis (r.V i T) * z) := by
  have hm : MapsTo (fun z => cis (r.V i T) * z) (closure D) (closure D) := fun z hz => by
    rw [closD, mem_closedBall_zero_iff] at hz ⊢; rwa [norm_mul, norm_cis, one_mul]
  refine EqOn.of_subset_closure (s := D) (t := closure D) (f := fun z => cis (r.V i T) * r'.inv t z)
    (g := fun z => radialInv (shiftW r.W T) t (cis (r.V i T) * z)) (fun z hz => ?_) (continuousOn_const.mul (h.gen' t).1)
    ((h.gen_shift t).comp (by fun_prop) hm) subset_closure subset_rfl hz
  have h1 : cis (r.V i T) * z ∈ D := by
    have := mem_ball_zero_iff.1 hz; exact mem_ball_zero_iff.2 (by rwa [norm_mul, norm_cis, one_mul])
  have h2 := N20_1.radialInv_rotate h.cshift (t := t) h1 (-(r.V i T))
  have h3 : cis (-(r.V i T)) * (cis (r.V i T) * z) = z := by
    rw [← mul_assoc, mul_comm (cis _) (cis _), cis_mul_neg, one_mul]
  have h4 : r'.inv t = radialInv (fun s => -(r.V i T) + shiftW r.W T s) t := by
    show radialInv r'.W t = _; rw [h.drv]; exact N21_2Fin.radialInv_turn 1 _ t
  show cis (r.V i T) * r'.inv t z = _
  rw [h3] at h2
  rw [h4, h2, ← mul_assoc, cis_mul_neg, one_mul]

theorem inv_aft {z : ℂ} (hz : z ∈ closure D) : r.inv T (cis (r.V i T) * r'.inv t z) = r.inv (T+t) (cis (r.V i T) * z) := by
  rw [h.inv_rot hz]
  refine (RadSew.radialInv_add_closure h.cW (h.gen T).1 (h.gen_shift t) ?_).symm
  rw [closD, mem_closedBall_zero_iff] at hz ⊢; rwa [norm_mul, norm_cis, one_mul]

theorem cis_W (t : ℝ≥0) : cis (r.V i T) * cis (r'.W t) = cis (r.W (T+t)) := by
  rw [h.eq, ← cis_add, show r.V i T + (r.W (T+t) + (2*π - r.V i T)) = r.W (T+t) + 2*π by ring, cis_add, cis_two_pi, mul_one]

theorem cis_V (t : ℝ≥0) : cis (r.V i T) * cis (r'.V 1 t) = cis (r.V i (T+t)) := by
  rw [h.mark, ← cis_add, show r.V i T + (r.V i (T+t) + (2*π - r.V i T)) = r.V i (T+t) + 2*π by ring, cis_add, cis_two_pi, mul_one]

theorem tip_aft : r.inv T (cis (r.V i T) * r'.tip t) = r.tip (T+t) := by
  show r.inv T (cis (r.V i T) * r'.inv t (cis (r'.W t))) = r.inv (T+t) (cis (r.W (T+t)))
  rw [h.inv_aft (RadSew.mem_closure_D_cis _), h.cis_W]

omit h in
theorem dom_img (hc : Continuous r.W) (t : ℝ≥0) : r.dom t = r.inv t '' D := (RadGen.bijOn_radialInv (RadSew.contW hc t)).image_eq.symm

end Aft

/-- The chart of a cut in the coordinates of the disk. -/
theorem f_disk {c : OneCut} (h : Cu c) {ζ : ℂ} (hζ : ζ ∈ closure D) :
    c.f (diskToHalf c.v (pt ζ)) = diskToHalf c.u (pt (c.r.inv c.t (cis c.V * ζ))) := by
  have h1 : pt ζ ∈ closure disc := mem_cdisc.2 (by rwa [closD, mem_closedBall_zero_iff] at hζ)
  show diskToHalf c.u (atInfinity (c.r.inv c.t) (atInfinity (fun z => cis c.V * z) (roundIn c.v (diskToHalf c.v (pt ζ))))) = _
  rw [roundIn_dth h.v_mem h1]; rfl

theorem inv_clos {r : Radial} (hW : Continuous r.W) (hg : diskGenerated r.W t) {z : ℂ} (hz : z ∈ closure D) : r.inv t z ∈ closure D :=
  RadSew.radialInv_mem_closure hW hg.1 hz

/-- **The domains after the cut.** -/
theorem Ur_aft {c : OneCut} (h : Cu c) (a : Aft c.index c.r r' c.t) (t : ℝ≥0) : c.f '' Ur c.v r' t = Ur c.u c.r (c.t + t) := by
  have hcW' : Continuous r'.W := by rw [a.drv]; exact a.crot.add continuous_const
  have hD : (fun z => cis c.V * z) '' D = D := by
    refine Subset.antisymm ?_ fun z hz => ⟨cis (-c.V) * z, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have := mem_ball_zero_iff.1 hz
      exact mem_ball_zero_iff.2 (by rwa [norm_mul, norm_cis, one_mul])
    · have := mem_ball_zero_iff.1 hz
      exact mem_ball_zero_iff.2 (by rwa [norm_mul, norm_cis, one_mul])
    · show cis c.V * (cis (-c.V) * z) = z
      rw [← mul_assoc, cis_mul_neg, one_mul]
  unfold Ur
  rw [Aft.dom_img a.cW, Aft.dom_img hcW', image_image, image_image, image_image, image_image, image_image]
  conv_rhs => rw [← hD, image_image]
  refine image_congr fun z hz => ?_
  rw [f_disk h (inv_clos hcW' (a.gen' t) (subset_closure hz))]
  exact congrArg (fun x => diskToHalf c.u (pt x)) (a.inv_aft (subset_closure hz))

/-- **The tips after the cut.** -/
theorem tip_cut {c : OneCut} (h : Cu c) (a : Aft c.index c.r r' c.t) (t : ℝ≥0) :
    c.f (diskToHalf c.v (pt (r'.tip t))) = diskToHalf c.u (pt (c.r.tip (c.t + t))) := by
  have hcW' : Continuous r'.W := by rw [a.drv]; exact a.crot.add continuous_const
  exact (f_disk h (inv_clos hcW' (a.gen' t) (RadSew.mem_closure_D_cis _))).trans (congrArg (fun x => diskToHalf c.u (pt x)) a.tip_aft)

theorem FineR.aft (F : FineR s q r) {v : ℂ} (F' : Fine v r') (hR : ResR (ix s) r r' T) : Aft (ix s) r r' T :=
  ⟨F.cW, F.gen, fun t => F'.valid.2 t (by rw [F'.life]; exact ENNReal.coe_lt_top), fun t => (hR t).1, fun t => (hR t).2⟩

/-- **The step `ComposeStep`.** -/
theorem composeStep : ComposeStep := by
  intro s q r r' T₁ T₂ hq F hT c₁ c₂ h₁ h₂ F' hR c
  have a : Aft (ix s) r r' T₂ := F.aft F' hR
  have C₁ : Cu c₁ := F.cu hq h₁
  have C₂ : Cu c₂ := F.cu hq h₂
  have eT : T₂ + (T₁ - T₂) = T₁ := add_tsub_cancel_of_le hT
  have hg : c.gap = c₁.gap := by
    show r'.V 1 (T₁ - T₂) - r'.W (T₁ - T₂) = r.V (ix s) T₁ - r.W T₁
    rw [a.mark, a.eq, eT]; ring
  have C : Cu c := ⟨by show c.gap ∈ _; rw [hg]; exact h₁, C₂.v_mem, F'.cW, a.gen' _⟩
  have hv : c.v = c₁.v := by unfold OneCut.v; rw [hg]
  have hV : cis c₂.V * cis c.V = cis c₁.V := by
    show cis (r.V (ix s) T₂) * cis (r'.V 1 (T₁ - T₂)) = cis (r.V (ix s) T₁)
    rw [a.cis_V, eT]
  refine ⟨C.extended, C.U_half, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (image_dth C₁.v_mem).symm.subset hx
    rw [cdisc_eq] at hy
    obtain ⟨ζ, hζ, rfl⟩ := hy
    rw [← closD] at hζ
    have hζ' : cis c.V * ζ ∈ closure D := by
      rw [closD, mem_closedBall_zero_iff] at hζ ⊢; rwa [norm_mul, norm_cis, one_mul]
    rw [f_disk C₁ hζ, ← hv, f_disk C hζ]
    show c₂.f (diskToHalf c₂.v (pt (r'.inv (T₁ - T₂) (cis c.V * ζ)))) = _
    rw [f_disk C₂ (inv_clos F'.cW (a.gen' _) hζ')]
    show diskToHalf q (pt (r.inv T₂ (cis (r.V (ix s) T₂) * r'.inv (T₁ - T₂) (cis c.V * ζ)))) = diskToHalf q (pt (r.inv T₁ (cis c₁.V * ζ)))
    rw [a.inv_aft hζ', eT, ← mul_assoc, show cis (r.V (ix s) T₂) * cis c.V = cis c₁.V from hV]
  · have := Ur_aft C₂ a (T₁ - T₂)
    show Ur q r T₁ = c₂.f '' Ur c₂.v r' (T₁ - T₂)
    rw [this]; show _ = Ur q r (T₂ + (T₁ - T₂)); rw [eT]

end IGBlueprint.Lib.N49_2Fin
