import IGBlueprint.S35TargetsData
import IGBlueprint.S35FusionData
import IGBlueprint.Targets

/-!
# Node 35.3: the statements that link its pieces

* `Inside35`: what is known about the branch to an interior target.
* `Advance35`: at every common prefix before the split both curves have a longer common prefix.
* `Menu35`, `Predict35`, `Covers35`: a countable list of tests, one reader of the next exit for
  each of them, and the property that the tests cover every common prefix before the split.
* `advanceFrom35`: such a list gives the advance property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

def Inside35 (K : ℝ) (w : Word) (f : SphereMap) (u : ℂ) :=
  interiorGraph K w u ∧
    (∀ᵐ h ∂w.field K, let r := radialTarget K w u h
      Tendsto (fun t => f (diskToHalf u (pt (r.tip t)))) atTop (𝓝 (f (pt u))) ∧
      (K < 8 → r.fuses (w.circular K u)))

def Advance35 (U : Region) (v u : Sph) (a b : Curve) :=
  a.start = b.start ∧
  ∀ t ∈ unitInterval, ∀ s ∈ unitInterval, a.part 0 t = b.part 0 s →
    availableTogether U v u a t →
    ∃ t' ∈ Ioc t 1, ∃ s' ∈ Ioc s 1, a.part 0 t' = b.part 0 s'

structure Menu35 where
  accept : ℕ → Curve → Prop
  short : ℕ → Curve → Curve → Prop
  readExit : ℕ → Curve → HField → Curve

def Predict35 (M : Menu35) (h : HField) (a : Curve) :=
  ∀ i t, t ∈ unitInterval → M.accept i (a.part 0 t) →
    ∃ r ∈ Icc t 1, a.part 0 r = M.readExit i (a.part 0 t) h ∧
      ¬ M.short i (a.part 0 t) (a.part 0 r)

def Covers35 (M : Menu35) (U : Region) (v u : Sph) (a b : Curve) :=
  ∀ t ∈ unitInterval, ∀ s ∈ unitInterval, a.part 0 t = b.part 0 s →
    availableTogether U v u a t →
    ∃ i l r, l ∈ unitInterval ∧ r ∈ unitInterval ∧
      a.part 0 l = b.part 0 r ∧ M.accept i (a.part 0 l) ∧
      (∀ t' ∈ Icc l t, M.short i (a.part 0 l) (a.part 0 t')) ∧
      (∀ s' ∈ Icc r s, M.short i (b.part 0 r) (b.part 0 s'))

theorem advanceFrom35 (M : Menu35) (U : Region) (v u : Sph) (a b : Curve)
    (h : HField) (hs : a.start = b.start) (ha : Predict35 M h a)
    (hb : Predict35 M h b) (hc : Covers35 M U v u a b) :
    Advance35 U v u a b := by
  refine ⟨hs, ?_⟩
  intro t ht s hs' he hav
  obtain ⟨i,l,r,hl,hr,ep,ok,hf,hg⟩ := hc t ht s hs' he hav
  obtain ⟨t',ht',ea,na⟩ := ha i l hl ok
  obtain ⟨s',hs'',eb,nb⟩ := hb i r hr (ep ▸ ok)
  have h1 : t < t' := lt_of_not_ge fun hle => na (hf t' ⟨ht'.1,hle⟩)
  have h2 : s < s' := lt_of_not_ge fun hle => nb (hg s' ⟨hs''.1,hle⟩)
  exact ⟨t',⟨h1,ht'.2⟩,s',⟨h2,hs''.2⟩,by rw [ea,eb,ep]⟩

end IGBlueprint.Lib.N35_3
