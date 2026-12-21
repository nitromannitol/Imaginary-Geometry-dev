import IGBlueprint.S23
import IGBlueprint.RayFamilies

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint

/-- Both the actual consistency and every ordinary compact-exit prefix
are simultaneous on the maximal coupling. The ordinary predecessor is
used through its exact proper-exit clause. -/
theorem maximal_ordinary_levels {p : Seed} {U : Window} {m : ℂ→ℝ}
    {J : Measure (MaxPair U)} (hEx : Exhausts U (exhauster U))
    (hMax : Maximal p U m (exhauster U) J)
    (hOrd : ∀ V,exitWindow V U→∀ᵐ x∂exitJoint p m V U,
      x.1.ordinaryTo (x.1.exitTime V)) :
    ∀ᵐ x∂J,Ray.consistent (exhauster U) x.1 ∧
      ∀ n,(x.1 n).ordinaryTo (Ray.endTime U x.1 n) := by
  have hLevel (n : ℕ) := hMax.2.2 n
  have hAll (n : ℕ) : ∀ᵐ x∂J,(x.1 n).ordinaryTo (Ray.endTime U x.1 n) := by
    have h := hOrd (exhauster U n) (hEx.1 n).1
    rw [←(hLevel n).2] at h
    exact ae_of_ae_map (hLevel n).1 h
  filter_upwards [hMax.2.1,ae_all_iff.2 hAll] with x hxc hx
  exact ⟨hxc,hx⟩

/-- A live time is represented by a compact level containing that time;
its entire logarithmic past has a continuous injective lift. -/
theorem atClock_ordinary_lift {U : Window} {γ : Ray} {T : ℝ}
    (hT : Ray.live U γ T)
    (hOrd : ∀ n,(γ n).ordinaryTo (Ray.endTime U γ n)) :
    (Ray.atClock U γ T).simpleLiftTo T := by
  let n := sInf {n | T≤Ray.endTime U γ n}
  have hn : T≤Ray.endTime U γ n := Nat.sInf_mem hT
  obtain ⟨w,hwc,hwi,hw⟩ := (hOrd n).2.1
  refine ⟨w,hwc.mono (Iic_subset_Iic.2 hn),hwi.mono (Iic_subset_Iic.2 hn),?_⟩
  intro t ht
  change Complex.exp (w t)=(γ n).η (min T t)
  rw [min_eq_right ht]
  exact hw t (ht.trans hn)

/-- Apply the exact maximal-existence and ordinary-exit clauses of the
two predecessors to the actual chosen maximal measure. -/
theorem maximal_ordinary_from_exhaustion {p : Seed} {U : Window} {m : ℂ→ℝ}
    (hEx : ∃ V,Exhausts U V)
    (hMax : ∀ V,Exhausts U V→∃! J,Maximal p U m V J)
    (hOrd : ∀ V,exitWindow V U→∀ᵐ x∂exitJoint p m V U,
      x.1.ordinaryTo (x.1.exitTime V)) :
    ∀ᵐ x∂maximal p U m,Ray.consistent (exhauster U) x.1 ∧
      ∀ n,(x.1 n).ordinaryTo (Ray.endTime U x.1 n) := by
  have hV : Exhausts U (exhauster U) := Classical.epsilon_spec hEx
  have hJ : Maximal p U m (exhauster U) (maximal p U m) :=
    Classical.epsilon_spec (hMax _ hV).exists
  exact maximal_ordinary_levels hV hJ hOrd

end IGBlueprint.Lib.N25_6
