import IGBlueprint.Lib.N5_2PocketProfile
import IGBlueprint.Lib.N61_1B

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_3

/-- Strict readings throughout a genuine base imply the initial seed
weights on both sides are ready, even with illegal remote weights. -/
theorem ready_of_strict_base {A : Curve} {p : Pocket} {u v : ℝ} {w : Word}
    (hw : w.ordered) (hp : p.ofChord A) (hx : realPt (v-u)∈p.base)
    (hstrict : ∀ s : Side,∀ z∈s.ray,realPt (z+v-u)∈p.base → -2<w.cum s |z|) : w.ready := by
  apply IGBlueprint.Lib.N61_1.ready_of hw
  intro s
  have hbase := N6_6.base_nhds hp hx
  let f := fun r : ℝ=>s.sign*r+v-u
  have hf : Continuous f := by fun_prop
  have hf0 : f 0=v-u := by simp [f]
  have hNear : ∀ᶠ r in 𝓝 (0:ℝ),realPt (f r)∈p.base := by
    have h := (hf.continuousAt (x := (0:ℝ))).tendsto
    rw [hf0] at h
    exact h hbase
  have hEv : ∀ᶠ r in 𝓝[>] (0:ℝ), w.cum s r=w.cum s 0 ∧ 0<r ∧ realPt (f r)∈p.base := by
    filter_upwards [eventually_cum w s 0,self_mem_nhdsWithin,nhdsWithin_le_nhds hNear] with r hr hr0 h
    exact ⟨hr,hr0,h⟩
  obtain ⟨r,he,hr,hfB⟩ := hEv.exists
  have hRay : s.sign*r∈s.ray := by cases s <;> simp_all [Side.sign,Side.ray]
  have hAbs : |s.sign*r|=r := by cases s <;> simp [Side.sign,abs_of_pos hr]
  have h := hstrict s (s.sign*r) hRay hfB
  rw [hAbs,he] at h
  exact h

end IGBlueprint.Lib.N5_2
