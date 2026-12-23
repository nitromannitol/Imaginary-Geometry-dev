import IGBlueprint.Lib.N6_1Geo
import IGBlueprint.Lib.N5_1
import IGBlueprint.Lib.N4_5D
import IGBlueprint.Lib.N2_6
import InteractingSLE.Spec.Supplement.GW4LeafConn
import InteractingSLE.Spec.Restart.FCK2TermZero

/-!
# Miller–Wu, boundary dimension: visits and swallowing

For a generated stage with infinite lifetime the trace visits `[x, y]` exactly when some time
swallows `x` and not `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {a : Stage}

theorem mem_realTrace (hg : a.generated) {t : ℝ≥0} {x : ℝ}
    (h : a.η t = (x : ℂ)) : x ∈ a.path.realTrace := by
  show realPt x ∈ a.path.trace
  rw [N9_2Path.trace_path hg]
  refine ⟨(t : ℝ) / (1 + t), ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [t.2])⟩, ?_⟩
  have h1 : (t : ℝ) / (1 + t) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  unfold Stage.fromTime
  rw [ite_eq_left h1]
  have h2 : (t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t)) = t := by
    have : (1 + (t : ℝ)) ≠ 0 := by positivity
    field_simp
    ring
  rw [h2, Real.toNNReal_coe, h]
  rfl

theorem hit_of_swallow (hg : a.generated) (hl : a.life = ⊤) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {x y : ℝ} (hx : 0 < x)  {s : ℝ≥0} (hy : Alive (fun s : ℝ => a.W s.toNNReal) y s)
    (hxs : ¬ Alive (fun s : ℝ => a.W s.toNNReal) x s) : (a.path.realTrace ∩ Icc x y).Nonempty := by
  have hDc : Continuous fun s : ℝ => a.W s.toNNReal := hW.comp continuous_real_toNNReal
  have hx0 : a.W 0 < x := by rw [hW0]; exact hx
  obtain ⟨r, hr, b, hb, hη⟩ := N6_1.exists_visit_of_not_exposed hg hW hW0
    (t := s) (by rw [hl]; exact ENNReal.coe_lt_top) hx
    (fun h => hxs ((N2_6.exposed_iff_alive a.toDrive hW hx0 s).1 h))
  have hb0 : 0 < b := hx.trans_le hb
  have hr0 : 0 < r := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, hg.1.1] at hη
    have : (0 : ℝ) = b := by exact_mod_cast hη
    linarith
  refine ⟨b, mem_realTrace hg hη, hb, ?_⟩
  by_contra hlt
  push Not at hlt
  refine Restart.FCPlumb.not_alive_of_closed_real_visit hg.1 hW hW0 hr0 (by rw [hl]; exact le_top) hη ?_
  exact Alive.of_le hDc (hy.mono (NNReal.coe_le_coe.2 hr)) hlt.le r.2

theorem swallow_of_hit (hg : a.generated) (hl : a.life = ⊤) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {c : ℝ} (hc : c ∈ a.path.realTrace) {x y : ℝ} (hx : 0 < x) (hxc : x < c) (hcy : c < y) :
    ∃ s : ℝ≥0, Alive (fun s : ℝ => a.W s.toNNReal) y s ∧
      ¬ Alive (fun s : ℝ => a.W s.toNNReal) x s := by
  have hx0 : a.W 0 < x := by rw [hW0]; exact hx
  have hy0 : a.W 0 < y := by linarith
  have hηc : Continuous a.η := by
    have := hg.1.2.1
    rw [hl] at this
    exact continuousOn_univ.1 (by simpa using this)
  obtain ⟨t', -, ht'⟩ := N5_1.hit_time hg hc
  set S : Set ℝ≥0 := {t | a.η t = (c : ℂ)}
  have hSc : IsClosed S := isClosed_eq hηc continuous_const
  have hSm : sInf S ∈ S := hSc.csInf_mem ⟨t', ht'⟩ (OrderBot.bddBelow S)
  set t := sInf S
  have htl : (t : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  refine ⟨t, ?_, fun h => ?_⟩
  · by_contra hy
    obtain ⟨s, hs, b, hb, hη⟩ := N6_1.exists_visit_of_not_exposed hg hW hW0 htl
      (hx.trans (hxc.trans hcy))
      (fun h => hy ((N2_6.exposed_iff_alive a.toDrive hW hy0 t).1 h))
    have hgt := hg.1
    rw [hl] at hgt
    refine Theorem14.GW4Leaf.trace_ne_of_real_swallowed hW hW0 hgt hη
      (Or.inr ⟨hx.trans hxc, hcy.trans_le hb⟩) (fun u hu he => ?_) t hSm
    have h1 : t ≤ u := csInf_le (OrderBot.bddBelow S) he
    have h3 : s = t := le_antisymm hs (h1.trans hu)
    rw [h3, show a.η t = (c : ℂ) from hSm] at hη
    have : c = b := by exact_mod_cast hη
    linarith
  · exact N5_1.not_exposed_right hg hW hW0 htl hSm hx hxc
      ((N2_6.exposed_iff_alive a.toDrive hW hx0 t).2 h)

theorem isCompact_realTrace (c : Curve) (x y : ℝ) : IsCompact (c.realTrace ∩ Icc x y) :=
  isCompact_Icc.inter_left N4_5D.isClosed_realTrace

end IGBlueprint.Lib.ExtMillerWu
