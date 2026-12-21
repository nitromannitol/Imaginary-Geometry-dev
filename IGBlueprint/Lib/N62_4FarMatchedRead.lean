import IGBlueprint.Lib.N62_4FarOpening
import IGBlueprint.Lib.N62_4LastReal

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4

/-- On the common exterior, matching centered real points have the same
incident cumulative readings, since both physical and centered signs
agree and the original terminal totals are equal. -/
theorem far_matched_cum {k : ℝ} (hk : 0<k) {w₁ w₂ : Word}
    (hw₁ : w₁.ordered) (hw₂ : w₂.ordered)
    (htot : ∀ s : Side,w₁.total s=w₂.total s)
    {x y z v : ℝ} {s b : Side}
    (hz : z∈b.ray) (hv : v∈b.ray)
    (hx : z+x∈s.ray) (hy : v+y∈s.ray)
    (hf₁ : Far w₁ s (z+x)) (hf₂ : Far w₂ s (v+y))
    (hm₁ : z+x∉w₁.marks) (hm₂ : v+y∉w₂.marks) :
    (N42_1RootCode.root k w₁ x).cum b |z|=
      (N42_1RootCode.root k w₂ y).cum b |v| := by
  have h₁ := far_probe_cum hk hw₁ (r:=b) (le_of_lt hz) hx hf₁ hm₁
  have h₂ := far_probe_cum hk hw₂ (r:=b) (le_of_lt hv) hy hf₂ hm₂
  rw [h₁,h₂,htot s]

/-- A positive real contact of a simple infinite far probe can be
approximated by a genuine landing end whose physical chart lies in the
same prescribed real bank interval. -/
theorem far_landing_near {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered)
    {x : ℝ} {a : Stage} (ha : a.generated) (haW : Continuous a.W)
    (ha0 : a.W 0=0) (haTop : a.life=⊤) (haS : N2_8.SimpleStage a)
    {t u : ℝ≥0} (hut : u<t) (hreal : (a.η t).im=0)
    {s b : Side} (hBank : ∀ q∈Ioc u t,(a.η q).im=0 →
      (a.η q).re∈b.ray ∧ (a.η q).re+x∈s.ray ∧
      Far w s ((a.η q).re+x) ∧ (a.η q).re+x∉w.marks) :
    ∃ y∈Ioc u t,a.landingEnd (N42_1RootCode.root k w x) b
      (b.sign*s.sign*(1+w.total s)-1) y := by
  apply N4_6LandingDensity.exists_landingEnd_after ha haW ha0 haS hut
    (by rw [haTop]; exact ENNReal.coe_lt_top) hreal
  intro q hq he
  obtain ⟨hb,hs,hf,hm⟩ := hBank q hq he
  have hne : (a.η q).re≠0 := by intro h; simp [Side.ray,h] at hb
  exact ⟨hb,far_probe_unmarked hw hne hm,far_probe_cum hk hw (r:=b) (le_of_lt hb) hs hf hm⟩

end IGBlueprint.Lib.N62_4
