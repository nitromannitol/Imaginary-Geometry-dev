import IGBlueprint.Lib.N43_1FinRepM
import IGBlueprint.Lib.N43_1FinPull
import IGBlueprint.Lib.N29_12FinRead
import IGBlueprint.Lib.N31_1FinDefs
import IGBlueprint.Lib.N36_2FinAsmA

/-!
# Node 36.2, step `RealizeStep`: the stopped curves of two rays which merge

`exit_trk`: the stopped curve of a plane ray. `repW_rays`: if two rays are joined in the window `W`, then the curve of the first one up to its exit
from `W` is represented by the curve of the second one, up to its exit from a larger window. `ae_codeO`: the code of the field on a window
is the stopped curve of the plane ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N28_2Fin (arc)
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N30_1RayPrefix (prefixTo_map_eq_raw)

local notation "I" => unitInterval

/-- Matched tails have the same arcs. -/
theorem arc_mat {x y : ℝ → ℂ} {s t s₁ : ℝ} (hy : Continuous y) (φ : Ici s ≃o Ici t) (hφ : ∀ r : Ici s, y (φ r) = x r) (hs : s < s₁) :
    arc x s s₁ = arc y t (φ ⟨s₁, hs.le⟩ : Ici t) := by
  set t₁ : ℝ := (φ ⟨s₁, hs.le⟩).1 with ht₁
  have h0 : φ ⟨s, mem_Ici.2 le_rfl⟩ = ⟨t, mem_Ici.2 le_rfl⟩ := φ.map_bot
  have htt : t < t₁ := by
    have h1 : φ ⟨s, mem_Ici.2 le_rfl⟩ < φ ⟨s₁, hs.le⟩ := φ.lt_iff_lt.2 hs
    rw [h0] at h1; exact h1
  have hd : 0 < t₁ - t := sub_pos.2 htt
  let ψ : ℝ → ℝ := fun r => φ (projIci s (s + (s₁ - s) * r))
  have hψ : Continuous ψ := continuous_subtype_val.comp (φ.continuous.comp ((continuous_const.max (by fun_prop)).subtype_mk _))
  have hv : ∀ r ∈ I, s + (s₁ - s) * r ∈ Icc s s₁ := fun r hr => ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hp : ∀ r (hr : r ∈ I), projIci s (s + (s₁ - s) * r) = ⟨_, (hv r hr).1⟩ := fun r hr => projIci_of_mem (hv r hr).1
  have hm : Monotone ψ := fun a b hab => φ.monotone (monotone_projIci (by nlinarith))
  have h0' : ψ 0 = t := by
    show (φ (projIci s (s + (s₁ - s) * 0)) : ℝ) = t
    rw [mul_zero, add_zero, projIci_of_mem (mem_Ici.2 (le_refl s))]
    exact congrArg Subtype.val h0
  have h1' : ψ 1 = t₁ := by
    show (φ (projIci s (s + (s₁ - s) * 1)) : ℝ) = t₁
    rw [mul_one, add_sub_cancel, projIci_of_mem (show s₁ ∈ Ici s from hs.le)]
  have h2 := StrongMarkov.ofFun_comp' (F := fun r => pt (y (t + (t₁ - t) * r))) (φ := fun r => (ψ r - t) / (t₁ - t))
    (OnePoint.continuous_coe.comp (hy.comp (by fun_prop))).continuousOn
    (fun r hr => ⟨div_nonneg (sub_nonneg.2 (h0' ▸ hm hr.1)) hd.le, (div_le_one hd).2 (sub_le_sub_right (h1' ▸ hm hr.2) _)⟩)
    (Continuous.continuousOn (by fun_prop)) (fun a _ b _ hab => div_le_div_of_nonneg_right (sub_le_sub_right (hm hab) _) hd.le)
    (by simp [h0']) (by rw [h1']; exact div_self hd.ne')
  unfold arc
  rw [← h2]
  refine N6_3.ofFun_congr fun r hr => ?_
  have h3 : t + (t₁ - t) * ((ψ r - t) / (t₁ - t)) = ψ r := by field_simp; ring
  show pt (x (s + (s₁ - s) * r)) = pt (y (t + (t₁ - t) * ((ψ r - t) / (t₁ - t))))
  rw [h3]
  show _ = pt (y (φ (projIci s (s + (s₁ - s) * r))))
  rw [hφ, hp r hr]

variable {e : PlaneRay} {W : Window} {z : ℂ}

/-- The stopped curve of a ray, moved to the seed `z`. -/
def stp (e : PlaneRay) (W : Window) (z : ℂ) : Curve := (e.exitPath (around W z)).map (translate z)

theorem pos_ne (hn : Nice e) (r : ℝ) : pos e z r ≠ z := fun h => by
  have h1 : Complex.exp (N29_11Fin.line e 0 r) + z = z := (N31_6Fin.exp_line hn 0 r).trans h
  exact Complex.exp_ne_zero _ (add_eq_right.1 h1)

/-- **The stopped curve of a plane ray.** -/
theorem exit_trk (hn : Nice e) (hz : z ∈ points W) (hW : IsCompact (closure (points W))) :
    ∃ T, (∀ t < T, pos e z t ∈ points W) ∧ pos e z T ∉ points W ∧ ∃ h : Trk (pos e z) z T, stp e W z = h.crv := by
  have hc : IsCompact (closure (points (around W z))) := (inside_around (z := z) (W := W) (O := ⊤) ⟨hW, subset_univ _⟩).1
  obtain ⟨h1, h2⟩ := hn.full.lv _ (zero_around hz) hc
  have hg := (hn.full.can.2 (e.exitTime (around W z))).1
  refine ⟨e.exitTime (around W z), fun t ht => mem_around.1 (h2 t ht), fun h => h1 (mem_around.2 h),
    ⟨hg.2.2.1.add continuousOn_const, by
      have h3 := hg.1.add_const z
      rw [zero_add] at h3; exact h3⟩, ?_⟩
  exact prefixTo_map_eq_raw hg z

/-- **Two rays which are joined in `W`.** -/
theorem repW_rays {e₁ e₂ : PlaneRay} {x y : ℂ} {W₁ W₂ : Window} (h1 : Nice e₁) (h2 : Nice e₂) (hx : x ∈ points W₁) (hy : y ∈ points W₁)
    (hW1 : IsCompact (closure (points W₁))) (hW2 : IsCompact (closure (points W₂))) (hWW : W₁ ≤ W₂)
    (hj : Joined (pos e₁ x) (pos e₂ y) (points W₁)) : RepW (pt '' points W₁) (stp e₁ W₁ x) (stp e₂ W₂ y) := by
  obtain ⟨T₁, a1, a2, K₁, a3⟩ := exit_trk h1 hx hW1
  obtain ⟨T₂, b1, b2, K₂, b3⟩ := exit_trk h2 (hWW hy) hW2
  obtain ⟨s, t, ⟨φ, hφ⟩, c1, c2⟩ := hj
  have r1 := h1.ridge x
  have r2 := h2.ridge y
  have ne1 : ∀ r, pos e₁ x r ≠ x := fun r => pos_ne h1 r
  have ne2 : ∀ r, pos e₂ y r ≠ y := fun r => pos_ne h2 r
  have hsT : s < T₁ := not_le.1 fun h => a2 (c1 T₁ h)
  set t₁ : ℝ := (φ ⟨T₁, hsT.le⟩).1 with ht₁
  have h0 : φ ⟨s, mem_Ici.2 le_rfl⟩ = ⟨t, mem_Ici.2 le_rfl⟩ := φ.map_bot
  have htt : t < t₁ := by
    have h1 : φ ⟨s, mem_Ici.2 le_rfl⟩ < φ ⟨T₁, hsT.le⟩ := φ.lt_iff_lt.2 hsT
    rw [h0] at h1; exact h1
  have hin : ∀ r < t₁, pos e₂ y r ∈ points W₁ := fun r hr => by
    rcases le_total r t with h | h
    · exact c2 r h
    · obtain ⟨q, hq⟩ := φ.surjective ⟨r, h⟩
      have h3 := hφ q
      rw [hq] at h3
      have h4 : (q : ℝ) < T₁ := by
        have : φ q < φ ⟨T₁, hsT.le⟩ := by rw [hq]; exact hr
        exact φ.lt_iff_lt.1 this
      exact h3 ▸ a1 _ h4
  have hT2 : t₁ ≤ T₂ := not_lt.1 fun h => b2 (hWW (hin T₂ h))
  have ipt : Function.Injective pt := OnePoint.coe_injective
  have st : pos e₂ y t = pos e₁ x s := by have := hφ ⟨s, mem_Ici.2 le_rfl⟩; rw [h0] at this; exact this
  have e1 : Trk.ti T₁ T₁ = 1 := by unfold Trk.ti; rw [sub_self, Real.exp_zero]
  rw [a3, b3]
  refine RepW.of_raw ⟨Trk.ti T₁ s, Trk.ti T₂ t, Trk.ti T₂ t₁, Trk.ti_mem hsT.le, Trk.ti_mem (htt.le.trans hT2), Trk.ti_mem hT2,
    Trk.ti_le htt.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, K₁.at_zero]; exact ⟨x, hx, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := Trk.exists_ti (T := T₁) ⟨hr.1, hr.2.trans (Trk.ti_mem hsT.le).2⟩ h
      rw [K₁.at_ti hq]; exact ⟨_, c1 q (Trk.ti_le_iff.1 hr.2), rfl⟩
  · rw [K₁.at_ti hsT.le, K₁.at_zero]; exact fun h => ne1 s (ipt h)
  · rw [K₁.at_ti hsT.le, ← e1, K₁.at_ti le_rfl]; exact fun h => a2 (ipt h ▸ c1 s le_rfl)
  · rintro _ ⟨r, hr, rfl⟩
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, K₂.at_zero]; exact ⟨y, hy, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := Trk.exists_ti (T := T₂) ⟨hr.1, hr.2.trans (Trk.ti_mem (htt.le.trans hT2)).2⟩ h
      rw [K₂.at_ti hq]; exact ⟨_, c2 q (Trk.ti_le_iff.1 hr.2), rfl⟩
  · rw [K₂.at_ti (htt.le.trans hT2), K₂.at_zero]; exact fun h => ne2 t (ipt h)
  · nth_rewrite 1 [← e1]
    rw [K₁.ofRaw_arc hsT le_rfl, K₂.ofRaw_arc htt hT2]
    exact arc_mat r2.cont φ hφ hsT

/-- **The code of the field is the stopped curve of the plane ray.** -/
theorem ae_codeO {k θ : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) {w : Window × Window}
    (hw : Pair univ w) (hz : z ∈ points w.1) : ∀ᵐ g ∂plaw (sd k),
      codeO (sd k) z (θ * (sd k).σ) w.1 w.2 (restrictField w.2 g) = stp (ray F θ z g) w.1 z := by
  have h1 := ae_read (good hk) hF z (θ * (sd k).σ)
    (Q := fun x => gr (sd k) (around w.1 z) (around w.2 z) (x.2.part (around w.2 z)) = x.1.exitPath (around w.1 z))
    ((gr_ent (good hk) ⟨F, hF⟩ (zero_around hz) (inside_around (z := z) hw.ins)).mono fun _ h => h.1)
  filter_upwards [h1] with g hg
  unfold codeO stp
  rw [← N29_12Fin.part_eq hk (N := w.2) (fun v hv => mem_around.1 hv)]
  exact congrArg (fun c : Curve => c.map (translate z)) hg

/-- **The curve of a travel disk is the stopped curve of the plane ray.** -/
theorem ae_launch {k θ : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (B : TravelDisk)
    (hr : 0 < B.r) (hz : z ∈ points B.inside) : ∀ᵐ g ∂plaw (sd k),
      (B.graph k z (reduceField (sd k).r (moveField (around B.collar z) z (θ * (sd k).σ) (restrictField B.collar g)))).map (translate z) =
        stp (ray F θ z g) B.inside z := by
  have hG : PlaneGraph (sd k) := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk).1
  obtain ⟨hP, hW, hO⟩ := N29_12Fin.travel_windows (d := B) hr hz
  have hs := N29_12Fin.spc_graph hk hG B hP hW hO
  have hread := ae_read (good hk) hF z (θ * (sd k).σ)
    (Q := fun x => lg hk hG (around B.inside z) (around B.collar z) (x.2.part (around B.collar z)) = x.1.exitPath (around B.inside z))
    (ae_lg hk hG hP)
  have h1 := N29_12Fin.ae_eq_plane hk hP hW hO hs.1 (measurable_lg hk hG _ _) hs.2 (ae_exit_local hk hG hW hP hO) z (θ * (sd k).σ)
  filter_upwards [h1, hread] with g g1 g2
  unfold stp
  rw [← N29_12Fin.part_eq hk (N := B.collar) (fun v hv => mem_around.1 hv)]
  exact congrArg (fun c : Curve => c.map (translate z)) (g1.trans g2)

end IGBlueprint.Lib.N36_2Fin
