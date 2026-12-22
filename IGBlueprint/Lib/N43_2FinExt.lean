import IGBlueprint.Lib.N43_2FinDefs
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N28_4FinIso

/-!
# Node 43.2: a stretch of an arc in the curve of a ray

`exists_arc`: when a curve followed by an arc is an initial part of the curve of a ray, the arc is a stretch of the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N28_2Fin (arc arc_eq Fol LocArc)

local notation "I" => unitInterval

theorem exists_arc {β : ℝ → ℂ} {z : ℂ} {T : ℝ} (h : Trk β z T) {d A : Curve} (hd : ∃ x ∈ I, d.run x ≠ d.run 0)
    (hdA : d.finish = A.start) (hA : A.start ≠ A.finish) (hp : (d.join A).Prefix h.crv) :
    ∃ t w, t < w ∧ w ≤ T ∧ A = arc β t w := by
  obtain ⟨y, hy, e⟩ := hp
  obtain ⟨x, hx0, hx1, -, e2⟩ := N1_1J.join_parts hdA hd hA
  have hxI : x ∈ I := ⟨hx0.le, hx1.le⟩
  have hne : (d.join A).run x ≠ (d.join A).run 1 := by
    have h1 := congrArg Curve.start e2
    have h2 := congrArg Curve.finish e2
    rw [N1_1J.part_start] at h1
    rw [N1_1J.part_finish] at h2
    rw [h1, h2]; exact hA
  have hrun : ∀ u ∈ I, (d.join A).run u = h.crv.run (y * u) := fun u hu => by rw [← e, N17_1Fin.part_run _ hy hu]
  rw [hrun x hxI, hrun 1 ⟨zero_le_one, le_rfl⟩, mul_one] at hne
  have hL : 0 < Curve.clock h.raw 1 := by
    rw [run_ex, run_ex] at hne
    exact clock_pos_of_rep hne
  have hy0 : 0 < y := lt_of_le_of_ne hy.1 fun h0 => hne (by rw [← h0, zero_mul])
  have e3 : A = h.crv.part (y * x) y := by
    rw [← e2]
    refine N1_2.ofFun_congr fun u hu => ?_
    rw [hrun _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩]
    congr 1; ring
  have hyx : y * x < y := by nlinarith
  have surj : ∀ {v : ℝ}, v ∈ I → ∃ s ∈ Icc (0 : ℝ) 1, phr h.raw s = v := fun hv =>
    exists_phr hL zero_le_one (by rw [phr_zero hL, phr_one hL]; exact hv)
  obtain ⟨a, ha, ea⟩ := surj (v := y * x) ⟨by positivity, hyx.le.trans hy.2⟩
  obtain ⟨c, hc, ec⟩ := surj hy
  have hac : a < c := by
    by_contra hcon
    have := monotone_phr h.raw (not_lt.1 hcon)
    rw [ea, ec] at this; linarith
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 fun h0 => by
    rw [← h0, phr_zero hL] at ea
    exact (mul_pos hy0 hx0).ne ea
  obtain ⟨t, ht, rfl⟩ := Trk.exists_ti (T := T) ha ha0
  obtain ⟨w, hw, rfl⟩ := Trk.exists_ti (T := T) hc (ha0.trans hac)
  have htw : t < w := Trk.ti_lt_iff.1 hac
  refine ⟨t, w, htw, hw, ?_⟩
  rw [← h.ofRaw_arc htw hw, ← ofRaw_part hL ha hc hac.le, ea, ec, e3, part_eq_partOf]
  rfl

end IGBlueprint.Lib.N43_2Fin
