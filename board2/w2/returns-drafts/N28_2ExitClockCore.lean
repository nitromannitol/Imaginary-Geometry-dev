import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N29_1B

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Adjacent actual records are identical as full absolutely marked
stopped rays through the earlier exit, with their exact stopping
time. This uses the first-hit property even before invoking any
regularity of the ray sample. -/
theorem adjacent_absolute_exit {U : Window} {γ : Ray}
    (hV : ∀ i, points (exhauster U i) ⊆ points (exhauster U (i+1)))
    (hc : Ray.consistent (exhauster U) γ) (i : ℕ) :
    Ray.endTime U γ i ≤ Ray.endTime U γ (i+1) ∧
      γ i = (γ (i+1)).absolute (Ray.endTime U γ i) := by
  let E := Ray.endTime U γ i
  let τ := (γ (i+1)).exitTime (exhauster U i)
  have he (u : ℝ) : (γ i).η u = (γ (i+1)).η (min τ u) :=
    (congrArg (fun a : PlaneRay => a.η u) (hc i).2).symm
  obtain ⟨hout,hbefore,_⟩ := (hc i).1
  have hEτ : E≤τ := by
    by_contra! h
    have hh := hbefore τ h
    have heq : (γ i).η E=(γ i).η τ := by rw [he E,he τ,min_eq_left h.le,min_self]
    exact hout (heq.symm ▸ hh)
  have hη (u : ℝ) (hu : u≤E) : (γ i).η u=(γ (i+1)).η u := by
    rw [he,min_eq_right (hu.trans hEτ)]
  have hτE : τ≤E := by
    apply csInf_le (s := {u | (γ (i+1)).η u∉points (exhauster U i)})
    · refine ⟨E,fun u hu => ?_⟩
      by_contra! h
      apply hu
      exact hη u h.le ▸ hbefore u h
    · exact hη E le_rfl ▸ hout
  have hτ : τ=E := hτE.antisymm hEτ
  refine ⟨?_,?_⟩
  · by_contra! h
    exact (hc (i+1)).1.1 (hV i (hη _ h.le ▸ hbefore _ h))
  · have hh := (hc i).2.symm
    change γ i = (γ (i+1)).absolute τ at hh
    rwa [hτ] at hh

/-- The full absolute restriction identity passes through every
ordered pair of compact-exit levels. -/
theorem absolute_exit_prefix {U : Window} {γ : Ray}
    (hV : ∀ i, points (exhauster U i) ⊆ points (exhauster U (i+1)))
    (hc : Ray.consistent (exhauster U) γ) {i j : ℕ} (hij : i≤j) :
    Ray.endTime U γ i ≤ Ray.endTime U γ j ∧ γ i=(γ j).absolute (Ray.endTime U γ i) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact ⟨le_rfl,(hc i).1.2.2.symm⟩
  | succ d ih =>
    have hprev := ih (by omega)
    obtain ⟨hle,hEq⟩ := adjacent_absolute_exit hV hc (i+d)
    refine ⟨hprev.1.trans hle,?_⟩
    calc
      γ i = (γ (i+d)).absolute (Ray.endTime U γ i) := hprev.2
      _ = ((γ (i+d+1)).absolute (Ray.endTime U γ (i+d))).absolute (Ray.endTime U γ i) :=
        congrArg (fun e : PlaneRay => e.absolute (Ray.endTime U γ i)) hEq
      _ = (γ (i+d+1)).absolute (Ray.endTime U γ i) := by
        rw [N22_1.absolute_absolute,min_eq_right hprev.1]

/-- A live selected read is exactly the full absolute prefix of any
later level. In particular all three raw coordinates agree. -/
theorem selected_absolute_exit {U : Window} {γ : Ray}
    (hV : ∀ i, points (exhauster U i) ⊆ points (exhauster U (i+1)))
    (hc : Ray.consistent (exhauster U) γ) {n : ℕ} {t : ℝ}
    (ht : t≤Ray.endTime U γ n) : Ray.atClock U γ t=(γ n).absolute t := by
  let i := sInf {j | t≤Ray.endTime U γ j}
  have hi : t≤Ray.endTime U γ i := Nat.sInf_mem (show Ray.live U γ t from ⟨n,ht⟩)
  have hin : i≤n := Nat.sInf_le (s := {j | t≤Ray.endTime U γ j}) ht
  have he := (absolute_exit_prefix hV hc hin).2
  change (γ i).absolute t=(γ n).absolute t
  rw [he,N22_1.absolute_absolute,min_eq_right hi]

/-- The live selected level has both actual geometric equations and
the simple logarithmic lift through its chosen cut. -/
theorem selected_live_geometry {U : Window} {γ : Ray} {t : ℝ}
    (ht : Ray.live U γ t) (hg : ∀ n,(γ n).geometricTo (Ray.endTime U γ n))
    (hl : ∀ n,(γ n).simpleLiftTo (Ray.endTime U γ n)) :
    (Ray.atClock U γ t).geometricTo t ∧ (Ray.atClock U γ t).simpleLiftTo t := by
  let i := sInf {j | t≤Ray.endTime U γ j}
  have hi : t≤Ray.endTime U γ i := Nat.sInf_mem ht
  refine ⟨N30_1PastGeometry.geometricTo_absolute (hg i) hi,?_⟩
  obtain ⟨f,hfc,hfi,hf⟩ := hl i
  refine ⟨f,hfc.mono (Iic_subset_Iic.2 hi),hfi.mono (Iic_subset_Iic.2 hi),?_⟩
  intro u hu
  change Complex.exp (f u)=(γ i).η (min t u)
  rw [min_eq_right hu]
  exact hf u (hu.trans hi)

/-- The selected later stopped representative reads the correct
earlier cursor while retaining the whole marked record. -/
theorem selected_physical_past {U : Window} {γ : Ray}
    (hV : ∀ i, points (exhauster U i) ⊆ points (exhauster U (i+1)))
    (hc : Ray.consistent (exhauster U) γ) {s t : ℝ} (hst : s≤t) (ht : Ray.live U γ t) :
    (Ray.atClock U γ t).η s=(Ray.atClock U γ s).η s := by
  obtain ⟨n,hn⟩ := ht
  rw [selected_absolute_exit hV hc hn,selected_absolute_exit hV hc (hst.trans hn)]
  change (γ n).η (min t s)=(γ n).η (min s s)
  rw [min_eq_right hst,min_self]

end IGBlueprint.Lib.N28_2
