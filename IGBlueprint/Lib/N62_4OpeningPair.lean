import IGBlueprint.Lib.N62_4FarOpening
import IGBlueprint.Lib.N62_4GraphReference
import IGBlueprint.Lib.N62_4TipGeometry

set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4

/-- The common late root of two holds having the same total on the
genuine side has exactly the same centered opening word. -/
theorem far_opening_pair {k : ℝ} {w₁ w₂ : Word} (hk : 0<k)
    (hw₁ : w₁.ordered) (hw₂ : w₂.ordered) {s : Side} {x y : ℝ}
    (hx : x∈s.ray) (hy : y∈s.ray) (hxf : Far w₁ s x) (hyf : Far w₂ s y)
    (hxm : x∉w₁.marks) (hym : y∉w₂.marks) (hw : w₁.total s=w₂.total s) :
    openingWord (N42_1RootCode.root k w₁ x)=openingWord (N42_1RootCode.root k w₂ y) := by
  have hread (r : Side) :
      (N42_1RootCode.root k w₁ x).cum r 0=(N42_1RootCode.root k w₂ y).cum r 0 := by
    have h₁ := far_probe_cum hk hw₁ (r:=r) (x:=x) (z:=0) (by simp)
      (by simpa using hx) (by simpa using hxf) (by simpa using hxm)
    have h₂ := far_probe_cum hk hw₂ (r:=r) (x:=y) (z:=0) (by simp)
      (by simpa using hy) (by simpa using hyf) (by simpa using hym)
    rw [abs_zero,hw] at h₁
    rw [abs_zero] at h₂
    exact h₁.trans h₂.symm
  unfold openingWord
  rw [hread .left,hread .right]

/-- Matching genuine positive landings with the same opening weight and
bank produce exactly the same restarted opening word. -/
theorem landing_opening_pair {w₁ w₂ : Word} {a b : Stage}
    (hw₁ : w₁.ordered) (hw₂ : w₂.ordered)
    (ha : a.generated) (hb : b.generated)
    (hA : (w₁,a)∈forceCarrier) (hB : (w₂,b)∈forceCarrier)
    (hTop₁ : a.life=⊤) (hTop₂ : b.life=⊤) {s : Side} {v : ℝ} {t u : ℝ≥0}
    (ht : a.landingEnd w₁ s v t) (hu : b.landingEnd w₂ s v u) :
    openingWord (a.reword w₁ t)=openingWord (b.reword w₂ u) := by
  obtain ⟨ha₁,ha₂⟩ := carrier_cum_of_landingEnd hw₁ ha hA hTop₁ ht
  obtain ⟨hb₁,hb₂⟩ := carrier_cum_of_landingEnd hw₂ hb hB hTop₂ hu
  unfold openingWord
  cases s
  · change (a.reword w₁ t).cum .right 0=0 at ha₂
    change (b.reword w₂ u).cum .right 0=0 at hb₂
    rw [ha₁,ha₂,hb₁,hb₂]
  · change (a.reword w₁ t).cum .left 0=0 at ha₂
    change (b.reword w₂ u).cum .left 0=0 at hb₂
    rw [ha₁,ha₂,hb₁,hb₂]

end IGBlueprint.Lib.N62_4
