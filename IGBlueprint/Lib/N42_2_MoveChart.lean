import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N35_3PolePush
import IGBlueprint.Lib.N7_4SideKernel
import IGBlueprint.Lib.N74_1Prop

/-! Node 42.2, the moved word: the chart of the move statement. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

def F422 (e : Sph) (x : ℝ) (f : SphereMap) :=
  f ∘ (if e = pole then id else targetMap (value e).re) ∘ exchange ∘ translate x

/-- The sphere map that recentres the target keeps the closed half plane, and is injective. -/
theorem recentre_facts422 (e : Sph) (he : e ∈ frontier half) (hne : e ≠ pt 0) :
    Continuous (if e = pole then id else targetMap (value e).re) ∧
      Function.Injective (if e = pole then id else targetMap (value e).re) ∧
      MapsTo (if e = pole then id else targetMap (value e).re) (closure half) (closure half) := by
  by_cases hp : e = pole
  · rw [if_pos hp]
    exact ⟨continuous_id, Function.injective_id, mapsTo_id _⟩
  rw [if_neg hp]
  obtain h | ⟨r, rfl⟩ := N17_2Far.frontier_half_cases he
  · exact absurd h hp
  have hr : r ≠ 0 := by
    rintro rfl
    exact hne (by norm_num)
  have hv : (value (pt (r : ℂ))).re = r := rfl
  rw [hv]
  refine ⟨N35_3.continuous_targetMap hr, ?_, ?_⟩
  · have h := N35_3.targetMap_neg_comp hr
    exact Function.LeftInverse.injective (g := targetMap (-r)) fun z => congrFun h z
  · rw [N35_3.targetMap_eq hr]
    exact (N7_4.mapsTo_translate_closure_half r).comp
      (N17_2Raw.mapsTo_exchange.comp
        ((N7_4.mapsTo_dilation (inv_pos.2 (by positivity : (0:ℝ) < r ^ 2))).comp
          (N7_4.mapsTo_translate_closure_half r)))

/-- The chart conjunct of the move statement. -/
theorem move422_chart (U : Region) (a y e : Sph) (f : SphereMap) (x : ℝ)
    (hf : StripChart f U a y) (he : e ∈ frontier half) (hne : e ≠ pt 0) :
    ContinuousOn (F422 e x f) (closure half) ∧ InjOn (F422 e x f) (closure half) := by
  obtain ⟨hc, hi, hm⟩ := recentre_facts422 e he hne
  have ht := N7_4.mapsTo_translate_closure_half x
  have hx := N17_2Raw.mapsTo_exchange
  have hm' : MapsTo ((if e = pole then id else targetMap (value e).re) ∘ exchange ∘ translate x)
      (closure half) (closure half) := hm.comp (hx.comp ht)
  have hcont : Continuous
      ((if e = pole then id else targetMap (value e).re) ∘ exchange ∘ translate x) :=
    hc.comp (N17_2Rev.continuous_exchange.comp (N35_3.continuous_translate (x : ℂ)))
  have hinj : Function.Injective
      ((if e = pole then id else targetMap (value e).re) ∘ exchange ∘ translate x) :=
    hi.comp (N7_1C.exchange_injective.comp (N5_2L.translate_injective (x : ℂ)))
  exact ⟨hf.1.1.2.comp hcont.continuousOn hm', hf.2.comp hinj.injOn hm'⟩

end IGBlueprint.Lib.N42_2
