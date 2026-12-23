import IGBlueprint.Lib.N48_2FinRev

/-!
# Node 48.2: the domain of a label in the plane

`Sc`: a disk of the future at the mark `i`, the reversed curve of the disk, and a label `ℓ` which is the mark `m`. `Ps`: the chart of the
exterior of the piece up to the label, read in the plane. `Sc.ps_conf`, `Sc.dom_comp`: it is a conformal map onto a component `Dm` of the
intersection of the disk and the open past of the mark `m`. `Sc.mid`: at the images of the piece the chart comes to the future path of `m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (Geo Sites wls)
open IGBlueprint.Lib.N36_2Fin (Lnk fw um fw_iff fw_lt fw_one fw_usr usr usr_mem usr_inv usr_lt_iff inv_nonneg vis)

local notation "I" => unitInterval

/-- The image of a component. -/
theorem comp_img {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S W : Set X} {φ : X → Y} {χ : Y → X} (hφ : ContinuousOn φ S)
    (hχ : ContinuousOn χ (φ '' S)) (hl : LeftInvOn χ φ S) (h : IsComp S W) : IsComp (φ '' S) (φ '' W) := by
  obtain ⟨x, hx, rfl⟩ := h
  have h1 := connectedComponentIn_subset S x
  refine ⟨φ x, ⟨x, hx, rfl⟩, Subset.antisymm ?_ ?_⟩
  · exact ((isPreconnected_connectedComponentIn).image φ (hφ.mono h1)).subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩
      (image_mono h1)
  · have h2 := connectedComponentIn_subset (φ '' S) (φ x)
    have h3 : χ '' connectedComponentIn (φ '' S) (φ x) ⊆ connectedComponentIn S x := by
      refine ((isPreconnected_connectedComponentIn).image χ (hχ.mono h2)).subset_connectedComponentIn
        ⟨φ x, mem_connectedComponentIn ⟨x, hx, rfl⟩, hl hx⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := h2 hy
      rw [hl hz]; exact hz
    intro y hy
    obtain ⟨z, hz, rfl⟩ := h2 hy
    exact ⟨z, h3 ⟨φ z, hy, hl hz⟩, rfl⟩

/-- **The chart of the exterior, in the plane.** -/
def Ps (l : Lens) (z : ℂ) (A : Curve) (w : ℂ) : ℂ := localCoord (l.chartAt z) (Jc A w)

/-- The domain of the label. -/
def Dm (l : Lens) (z : ℂ) (A : Curve) : Set ℂ := Ps l z A '' H

/-- **The scene**: the disk `l` at the mark `i`, the reversed curve `B` of the disk and the label `ℓ` of the mark `m`. -/
structure Sc (k : ℝ) (q : ℕ → ℂ) (u : ℂ) (L R : ℕ → Ray) (c : Contour) (i m : ℕ) (l : Lens) (B : Curve) (ℓ : ℂ) : Prop where
  sites : Sites q u
  geo : Geo k q L R c
  fit : N36_2Fin.Fit k (L i) (R i) l
  rev : Rv (l.traversalOf (q i) (c.side (q i) .right)) B
  lab : ℓ ∈ H
  atq : l.chartAt (q i) (exchange (pt ℓ)) = pt (q m)

namespace Sc
variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m : ℕ} {l : Lens} {B : Curve} {ℓ : ℂ}
variable (S : Sc k q u L R c i m l B ℓ)
include S

theorem walls : l.atWalls k (wls (L i) (R i)) .right := S.fit.1

theorem ext : Extended (l.chartAt (q i)) half (vis l (q i)) := (N36_2Fin.disk_data S.geo S.walls).1

theorem conf : IsConformalBijection (localCoord (l.chartAt (q i))) H (points (l.window (q i))) := N43_5Fin.conf_of_ext S.ext

theorem at_pt {w : ℂ} (hw : w ∈ H) : l.chartAt (q i) (pt w) = pt (localCoord (l.chartAt (q i)) w) := by
  refine (N14_2Fin.pt_value_eq fun e => ?_).symm
  exact N36_2Fin.pole_vis (q i) (e ▸ S.ext.1.2.2.1.mapsTo ⟨w, hw, rfl⟩)

theorem mark : q m ∈ points (l.window (q i)) := by
  have h1 : exchange (pt ℓ) ∈ half := by rw [exch_pt (N43_5Fin.ne_zero_of_H S.lab)]; exact ⟨_, inv_H S.lab, rfl⟩
  have h2 := S.ext.1.2.2.1.mapsTo h1
  rw [S.atq] at h2
  obtain ⟨x, hx, e⟩ := h2
  rwa [← OnePoint.coe_injective e]

theorem lt : c.through (q i) < c.through (q m) := N36_2Fin.later S.sites S.geo S.walls S.mark

theorem cut : Cut (B.byLabel ℓ) := S.rev.cut S.lab

theorem jc_mem {w : ℂ} (hw : w ∈ H) : Jc (B.byLabel ℓ) w ∈ H := inv_H (Fc_mem S.cut hw)

theorem at_ps {w : ℂ} (hw : w ∈ H) : l.chartAt (q i) (pt (Jc (B.byLabel ℓ) w)) = pt (Ps l (q i) (B.byLabel ℓ) w) := S.at_pt (S.jc_mem hw)

/-- The part of the half-plane which is not on the piece goes to the open past of the mark. -/
theorem off_iff {w : ℂ} (hw : w ∈ H) : pt w ∉ (B.byLabel ℓ).trace ↔ localCoord (l.chartAt (q i)) (-w⁻¹) ∈ points (c.openSide (q m) .left) := by
  obtain ⟨g, K⟩ := N36_2Fin.link S.geo S.walls
  rw [S.rev.mem_iff K S.lab S.geo S.lt S.atq (N36_2Fin.pole_vis _) hw, S.at_pt (inv_H hw), left_eq S.geo S.sites m]
  exact not_congr (OnePoint.coe_injective.mem_set_image)

theorem conf_ps : IsConformalBijection (Ps l (q i) (B.byLabel ℓ)) H (Dm l (q i) (B.byLabel ℓ)) := by
  have h1 := Jc_conf S.cut
  have h2 := S.conf
  refine ⟨h2.1.comp h1.1 fun w hw => S.jc_mem hw, fun w hw => ⟨w, hw, rfl⟩, fun w hw v hv e => ?_, fun _ hv => hv⟩
  exact h1.2.injOn hw hv (h2.2.injOn (S.jc_mem hw) (S.jc_mem hv) e)

/-- **The domain is a component of the past of the mark in the disk.** -/
theorem dom_comp : IsComp (points (l.window (q i)) ∩ points (c.openSide (q m) .left)) (Dm l (q i) (B.byLabel ℓ)) := by
  set A := B.byLabel ℓ with hA
  have hc := S.cut
  have h2 := S.conf
  obtain ⟨z, hz⟩ := Ex_comp hc
  have hne : (Ex A).Nonempty := ⟨_, hc.conf.2.mapsTo N29_8Plane.I_mem⟩
  have hzm : z ∈ H \ (vp A).track 1 := by
    by_contra hn
    rw [hz, connectedComponentIn_eq_empty hn] at hne
    exact not_nonempty_empty hne
  set φ : ℂ → ℂ := fun w => localCoord (l.chartAt (q i)) (-w⁻¹) with hφ
  set χ : ℂ → ℂ := fun x => -(invFunOn (localCoord (l.chartAt (q i))) H x)⁻¹ with hχ
  have hinv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H h2
  have cn : ContinuousOn (fun w : ℂ => -w⁻¹) H := (continuousOn_inv₀.mono fun w hw => N43_5Fin.ne_zero_of_H hw).neg
  have cφ : ContinuousOn φ H := h2.1.continuousOn.comp cn fun w hw => inv_H hw
  have cχ : ContinuousOn χ (points (l.window (q i))) := cn.comp hinv.1.continuousOn hinv.2.mapsTo
  have hl : LeftInvOn χ φ H := fun w hw => by
    show -(invFunOn _ H (localCoord (l.chartAt (q i)) (-w⁻¹)))⁻¹ = w
    rw [h2.2.injOn.leftInvOn_invFunOn (inv_H hw), inv_neg, inv_inv, neg_neg]
  have him : φ '' (H \ (vp A).track 1) = points (l.window (q i)) ∩ points (c.openSide (q m) .left) := by
    ext x
    constructor
    · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
      rw [hc.mem_track] at hn
      exact ⟨h2.2.mapsTo (inv_H hw), (S.off_iff hw).1 hn⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨v, hv, rfl⟩ := h2.2.surjOn h3
      have e : -(-v⁻¹)⁻¹ = v := by rw [inv_neg, inv_inv, neg_neg]
      refine ⟨-v⁻¹, ⟨inv_H hv, ?_⟩, by show localCoord _ (-(-v⁻¹)⁻¹) = _; rw [e]⟩
      rw [hc.mem_track]
      exact (S.off_iff (inv_H hv)).2 (by rw [e]; exact h4)
  have hD : Dm l (q i) A = φ '' connectedComponentIn (H \ (vp A).track 1) z := by
    rw [← hz, ← hc.conf.2.image_eq, image_image]
    rfl
  rw [hD, ← him]
  refine comp_img (cφ.mono sdiff_subset) (cχ.mono ?_) (hl.mono sdiff_subset) ⟨z, hzm, rfl⟩
  rw [him]; exact inter_subset_left

theorem dom_sub : Dm l (q i) (B.byLabel ℓ) ⊆ points (l.window (q i)) ∩ points (c.openSide (q m) .left) := SphereTopology.isComp_subset S.dom_comp

/-- **At the image of the piece the chart comes to a point which is not in the open past of the mark.** -/
theorem mid {y : ℝ} (hy : y ∈ Ioo ((B.byLabel ℓ).endImage .left) ((B.byLabel ℓ).endImage .right)) : ∃ p : Sph,
    Tendsto (fun w => pt (Ps l (q i) (B.byLabel ℓ) w)) (𝓝[H] (y : ℂ)) (𝓝 p) ∧ p ∉ pt '' points (c.openSide (q m) .left) := by
  set A := B.byLabel ℓ with hA
  have hc := S.cut
  obtain ⟨g, K⟩ := N36_2Fin.link S.geo S.walls
  have hm := hc.mid hy
  refine ⟨l.chartAt (q i) (exchange (pt (Fc A y))), ?_, fun hp => ?_⟩
  · have cE : Continuous exchange := N17_2Rev.continuous_exchange
    have h0 : pt (Fc A y) ∈ closure half := (hc.sub hm).1
    have h1 : ∀ x ∈ half, exchange x ∈ half := by
      rintro _ ⟨w, hw, rfl⟩
      rw [exch_pt (N43_5Fin.ne_zero_of_H hw)]; exact ⟨_, inv_H hw, rfl⟩
    have h2 : exchange (pt (Fc A y)) ∈ closure half := map_mem_closure cE h0 h1
    have h3 : Tendsto (fun w => exchange (pt (Fc A w))) (𝓝[H] (y : ℂ)) (𝓝[closure half] (exchange (pt (Fc A y)))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((cE.comp OnePoint.continuous_coe).tendsto _).comp (hc.lim y), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure (h1 _ ⟨_, Fc_mem hc hw, rfl⟩)
    refine ((S.ext.2 _ h2).tendsto.comp h3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    show l.chartAt (q i) (exchange (pt (Fc A w))) = _
    rw [exch_pt (N43_5Fin.ne_zero_of_H (Fc_mem hc hw))]
    exact S.at_ps hw
  · obtain ⟨x, hx, e⟩ := hp
    rw [left_eq S.geo S.sites m] at hx
    rcases S.rev.to_fut K S.lab S.geo S.lt S.atq hm with h1 | ⟨x', hx', e'⟩
    · rw [h1] at e; exact OnePoint.coe_ne_infty _ e
    · rw [← e'] at e
      exact hx (OnePoint.coe_injective e ▸ hx')

end Sc
end IGBlueprint.Lib.N48_2Fin
