import IGBlueprint.Lib.N25_6CommonCutFiber
import IGBlueprint.Lib.N25_6Clock
import IGBlueprint.Lib.N22_1ExitClock

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N22_1

/-- The marked deterministic cut, truncated by a given compact exit. -/
def levelCut (U : Window) (s : ℝ) (n : ℕ) (γ : Ray) : ℝ×PlaneRay :=
  let t := min s (Ray.endTime U γ n)
  (t,(γ n).absolute t)

def beforeLevel (V : Window) : Set (ℝ×PlaneRay) :=
  Prod.snd ⁻¹' (hitPast V)ᶜ

theorem measurableSet_beforeLevel (V : Window) : MeasurableSet (beforeLevel V) :=
  measurable_snd (measurableSet_hitPast V).compl

/-- Strict survival to the deterministic observation on the smaller
level is a property of every later cut history. On that event the
literal absolute marked histories are equal. -/
theorem levelCut_common {U : Window} {γ : Ray} (hEx : Exhausts U (exhauster U))
    (hC : Ray.consistent (exhauster U) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime U γ n))
    (hCont : ∀ n,γ n∈planeCont) {n j : ℕ} (hnj : n≤j) (s : ℝ) :
    (levelCut U s j γ∈beforeLevel (exhauster U n)↔s<Ray.endTime U γ n)∧
      (s<Ray.endTime U γ n→levelCut U s j γ=levelCut U s n γ) := by
  obtain ⟨hT,hAbs⟩:=ordered_absolute_record hEx hC hAd hnj
  let T:=Ray.endTime U γ n
  let T':=Ray.endTime U γ j
  have hHit : (γ j).η T∉points (exhauster U n) := by
    have hh:=(hC n).1.1
    have he:=congrArg (fun e:PlaneRay=>e.η T) (hAbs T le_rfl)
    simp only [PlaneRay.absolute,Function.comp_apply,min_self] at he
    first | (rw [he]; exact hh) | (rw [← he]; exact hh)
  have hPrev : ∀ t<T,(γ j).η t∈points (exhauster U n) := by
    intro t ht
    have hh:=(hC n).1.2.1 t ht
    have he:=congrArg (fun e:PlaneRay=>e.η t) (hAbs t ht.le)
    simp only [PlaneRay.absolute,Function.comp_apply,min_self] at he
    first | (rw [he]; exact hh) | (rw [← he]; exact hh)
  have hIff:=hitPast_absolute_iff (hCont j) hHit hPrev (s:=min s T')
  refine ⟨?_,?_⟩
  · change (γ j).absolute (min s T')∉hitPast (exhauster U n)↔s<T
    rw [hIff,le_min_iff]
    simp [hT,not_le]
    try exact ⟨fun h=>not_le.1 fun hle=>not_lt_of_ge hT (h hle),fun h hle=>absurd hle (not_le.2 h)⟩
  · intro hs
    have hs' : s≤Ray.endTime U γ j:=hs.le.trans hT
    have hs2 : s≤Ray.endTime U γ n:=hs.le
    simp only [levelCut,min_eq_left hs2,min_eq_left hs']
    exact Prod.ext rfl (hAbs s hs.le).symm

/-- The truncated deterministic cut is an AE measurable read of a
continuous compact-exit record. -/
theorem aemeasurable_levelCut {U : Window} {P : Measure (MaxPair U)}
    (hc : ∀ᵐ x∂P,∀ n,x.1 n∈planeCont) (n : ℕ) (s : ℝ) :
    AEMeasurable (fun x : MaxPair U=>levelCut U s n x.1) P := by
  let E (x:MaxPair U):=x.1 n
  have hm : Measurable E:=(measurable_pi_apply n).comp measurable_fst
  have hC : ∀ᵐ x∂P,E x∈planeCont:=hc.mono fun _ h=>h n
  have ht : AEMeasurable (fun x=>min s ((E x).exitTime (exhauster U n))) P :=
    aemeasurable_const.min (aemeasurable_exitTime hm hC _)
  exact ht.prodMk (aemeasurable_absolute hm hC ht)

end IGBlueprint.Lib.N25_6
