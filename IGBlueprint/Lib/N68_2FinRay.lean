import IGBlueprint.Lib.N50_2FinEnt
import IGBlueprint.Lib.N31_8FinArc
import IGBlueprint.Lib.N28_4FinBase
import IGBlueprint.Lib.N25_6FinCollar
import IGBlueprint.Lib.N68_2FinDefs

/-!
# Node 68.2, `ArcStep`: common arcs of two rays of one field

`no_back`: two rays of one angle never run along one arc in opposite directions (31.5: both side heights would vanish).
`no_share`: rays whose angles differ by `π` have no common arc. `RayRule`, `ray_rule`: both, almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_2Fin (Fol Co neg LocArc arc arc_of_fol arc_back)
open IGBlueprint.Lib.N28_4Fin (pass)

variable {k θ φ : ℝ} {b : Steps} {z w : ℂ} {h : HField}

theorem ray_pt (hf : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h)) {t : ℝ} (ht : t ∈ Lv k θ b z h) :
    (Passage.ray hWin z (halfRay k θ b z h) k θ).pos t = Xr k θ b z h t := N43_1Fin.ray_pos_eq hf ht

theorem mem_seg {p q r : ℝ} (hpq : p ≤ q) (hr : r ∈ Icc (0 : ℝ) 1) : p + (q - p) * r ∈ Icc p q :=
  ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩

theorem ray_piece (hf : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h)) {p q : ℝ} (hI : uIcc p q ⊆ Lv k θ b z h) :
    (Passage.ray hWin z (halfRay k θ b z h) k θ).piece p q = arc (Xr k θ b z h) p q := by
  refine N1_2.ofFun_congr fun r hr => congrArg pt (ray_pt hf (hI ?_))
  rcases le_total p q with h1 | h1
  · rw [uIcc_of_le h1]; exact mem_seg h1 hr
  · rw [uIcc_of_ge h1]
    exact ⟨by nlinarith [hr.2], by nlinarith [hr.1]⟩

/-- **Two rays of one angle never run along one arc in opposite directions.** -/
theorem no_back (hk : flowing k) (fz : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h)) (fw : N28_2Fin.Fine (around hWin w) (halfRay k θ b w h))
    (hin : ∀ t ∈ Lv k θ b z h, Xr k θ b z h t ∈ H)
    (hd : (Passage.ray hWin z (halfRay k θ b z h) k θ).bankDeltas (Passage.ray hWin w (halfRay k θ b w h) k θ) (0 : Fld (hWin ⊓ hWin)) k θ θ)
    {s u : ℝ} {σ : ℝ → ℝ} (hsu : s < u) (hs : Icc s u ⊆ Lv k θ b z h) (ht : ∀ r ∈ Icc s u, -σ r ∈ Lv k θ b w h) (hσ : ContinuousOn σ (Icc s u))
    (hm : StrictMonoOn σ (Icc s u)) (he : ∀ r ∈ Icc s u, Xr k θ b w h (-σ r) = Xr k θ b z h r)
    (hi : InjOn (Xr k θ b z h) (Icc s u)) : False := by
  have ms : s ∈ Icc s u := ⟨le_rfl, hsu.le⟩
  have mu : u ∈ Icc s u := ⟨hsu.le, le_rfl⟩
  have cz : ContinuousOn (Xr k θ b z h) (Icc s u) := fun r hr => (N43_2Fin.locArc_of_fine fz r (hs hr)).contAt.continuousWithinAt
  have hlt : -σ u < -σ s := neg_lt_neg (hm ms mu hsu)
  -- the reversed clock covers the interval
  have hcov : ∀ q ∈ Icc (-σ u) (-σ s), ∃ r ∈ Icc s u, -σ r = q := fun q hq => by
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc hsu.le hσ (show -q ∈ Icc (σ s) (σ u) from ⟨by linarith [hq.2], by linarith [hq.1]⟩)
    exact ⟨r, hr, by rw [e, neg_neg]⟩
  have hL : Icc (-σ u) (-σ s) ⊆ Lv k θ b w h := fun q hq => by obtain ⟨r, hr, rfl⟩ := hcov q hq; exact ht r hr
  have cw : ContinuousOn (Xr k θ b w h) (Icc (-σ u) (-σ s)) := fun r hr => (N43_2Fin.locArc_of_fine fw r (hL hr)).contAt.continuousWithinAt
  have iw : InjOn (Xr k θ b w h) (Icc (-σ u) (-σ s)) := fun p hp q hq e => by
    obtain ⟨r, hr, rfl⟩ := hcov p hp
    obtain ⟨r', hr', rfl⟩ := hcov q hq
    rw [he r hr, he r' hr'] at e
    rw [hi hr hr' e]
  have hU : uIcc (-σ s) (-σ u) = Icc (-σ u) (-σ s) := uIcc_of_ge hlt.le
  have hUz : uIcc s u = Icc s u := uIcc_of_le hsu.le
  have harc : arc (Xr k θ b z h) s u = arc (Xr k θ b w h) (-σ s) (-σ u) := by
    rw [arc_back (α := Xr k θ b w h), neg_neg, neg_neg]
    refine arc_of_fol hsu cz (cw.comp continuousOn_neg fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩) ⟨hσ, hm, fun r hr => he r hr⟩
  have hal : (Passage.ray hWin z (halfRay k θ b z h) k θ).along (Passage.ray hWin w (halfRay k θ b w h) k θ) s u (-σ s) (-σ u) := by
    refine ⟨hsu, hlt.ne', hs, hU ▸ hL, ?_, ?_, fun p hp q hq e => ?_, fun p hp q hq e => ?_⟩
    · rw [ray_piece fz (hUz ▸ hs)]; exact N31_8Fin.simple_arc hsu cz hi
    · rw [ray_piece fz (hUz ▸ hs), ray_piece fw (hU ▸ hL)]; exact harc
    · rw [ray_pt fz (hs hp), ray_pt fz (hs hq)] at e; exact hi hp hq e
    · rw [hU] at hp hq
      rw [ray_pt fw (hL hp), ray_pt fw (hL hq)] at e; exact iw hp hq e
  obtain ⟨n, hn⟩ := hd _ _ _ _ hal
  set i : ℝ := (s + u) / 2 with hidef
  have hiI : i ∈ Ioo s u := ⟨by rw [hidef]; linarith, by rw [hidef]; linarith⟩
  have hiI' := Ioo_subset_Icc_self hiI
  have hj : -σ i ∈ uIoo (-σ s) (-σ u) := by
    rw [uIoo_comm, uIoo_of_lt hlt]
    exact ⟨neg_lt_neg (hm hiI' mu hiI.2), neg_lt_neg (hm ms hiI' hiI.1)⟩
  have hpe : (Passage.ray hWin z (halfRay k θ b z h) k θ).pos i = (Passage.ray hWin w (halfRay k θ b w h) k θ).pos (-σ i) := by
    rw [ray_pt fz (hs hiI'), ray_pt fw (ht i hiI'), he i hiI']
  obtain ⟨F, hF⟩ := N28_4Fin.exists_flat (N43_2Fin.locArc_of_fine fz i (hs hiI'))
  have hFs : F.straight (Passage.ray hWin z (halfRay k θ b z h) k θ) i := by
    obtain ⟨h1, h2, N, hN, h3, h4⟩ := hF
    refine ⟨h1, by rw [ray_pt fz (hs hiI')]; exact h2, N ∩ Icc s u, inter_mem hN (Icc_mem_nhds hiI.1 hiI.2), fun p hp q hq hpq => ?_, fun p hp => ?_⟩
    · show (F.F _).re < (F.F _).re
      rw [ray_pt fz (hs hp.2), ray_pt fz (hs hq.2)]; exact h3 hp.1 hq.1 hpq
    · rw [ray_pt fz (hs hp.2)]; exact h4 p hp.1
  -- a small part of the plane near the point
  have hH : Xr k θ b z h i ∈ H := hin i (hs hiI')
  obtain ⟨R, hR, hRH⟩ : ∃ R > 0, ∀ v, ‖F.F v‖ < R → v ∈ H := by
    have h1 : F.F.symm ⁻¹' H ∈ 𝓝 (0 : ℂ) := F.F.symm.continuous.continuousAt.preimage_mem_nhds (by
      have : F.F.symm 0 = Xr k θ b z h i := by rw [← hF.2.1]; exact F.F.symm_apply_apply _
      rw [this]; exact N1_1.isOpen_H.mem_nhds hH)
    obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨R, hR, fun v hv => ?_⟩
    have := hb (show F.F v ∈ Metric.ball 0 R by simpa using hv)
    simpa using this
  have hrep : ∀ e : Side, Represents (0 : Fld (hWin ⊓ hWin)) (incidentSide F e R) (fun _ => (0 : ℝ)) := fun e φ _ => by simp
  have hval : ∀ e : Side, (0 : ℝ) = interfaceValue k (chi k * (θ - θ) + n * period k) (-σ s < -σ u) e := fun e =>
    (hn i hiI _ hj hpe e).2 F hFs R hR (fun v hv => ⟨hRH v hv.1, hRH v hv.1⟩) 0 (hrep e)
  have h1 := hval .left
  have h2 := hval .right
  simp only [interfaceValue, ite_eq_right (not_lt.2 hlt.le), Side.select, reduceIte, reduceCtorEq] at h1 h2
  have h3 := N25_6Fin.period_eq hk.1
  have h4 : 0 < lam k := by unfold lam InteractingSLE.sleLambda; have := hk.1; positivity
  have h5 : k * lam k = 0 := by
    have h6 : k * lam k = 4 * lam k - period k := by rw [h3]; ring
    linarith
  rcases mul_eq_zero.1 h5 with h | h
  · exact hk.1.ne' h
  · exact h4.ne' h

/-- **Rays without a common arc** share no curve. -/
theorem no_share (fz : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h)) (fw : N28_2Fin.Fine (around hWin w) (halfRay k φ b w h))
    (hd : ¬ (Passage.ray hWin z (halfRay k θ b z h) k θ).sharedAny (Passage.ray hWin w (halfRay k φ b w h) k φ))
    {s u p q : ℝ} (hsu : s < u) (hpq : p ≠ q) (hs : Icc s u ⊆ Lv k θ b z h) (ht : uIcc p q ⊆ Lv k φ b w h)
    (he : arc (Xr k θ b z h) s u = arc (Xr k φ b w h) p q) : False := by
  have hUz : uIcc s u = Icc s u := uIcc_of_le hsu.le
  refine hd ⟨s, hs ⟨le_rfl, hsu.le⟩, u, hs ⟨hsu.le, le_rfl⟩, p, ht left_mem_uIcc, q, ht right_mem_uIcc, hsu, hpq, ?_⟩
  rw [ray_piece fz (hUz ▸ hs), ray_piece fw ht]; exact he

end IGBlueprint.Lib.N68_2Fin
