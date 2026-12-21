import IGBlueprint.Lib.N28_2ProperChains
import IGBlueprint.Lib.N28_2MaximalGeometry

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Restrict a witnessed return-chain carrier to a still earlier
actual absolute cut, retaining every rule used before that cut. -/
theorem prefixReturnChains_mono {a : PlaneRay} {S T : ℝ} (hST : S≤T)
    (h : prefixReturnChains a T) : prefixReturnChains (a.absolute S) S := by
  let b := a.absolute S
  have hU : EqOn a.U b.U (Iic S) := fun t ht => by change _=a.U (min S t); rw [min_eq_right ht]
  have hX : EqOn a.X b.X (Iic S) := fun t ht => by change _=a.X (min S t); rw [min_eq_right ht]
  have hη : EqOn a.η b.η (Iic S) := fun t ht => by change _=a.η (min S t); rw [min_eq_right ht]
  intro L R hRS
  obtain ⟨n,c,hc₀,hClean,hcn,hLoop,hRule,hInj⟩ := h L R (hRS.trans hST)
  have hmono : Monotone (fun i : ℕ => c (min i n)) := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i<n
    · rw [min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi)]
      obtain ⟨_,u,hu,_⟩ := hLoop i hi
      exact (hu.1.trans hu.2).le
    · rw [min_eq_right (le_of_not_gt hi),min_eq_right ((le_of_not_gt hi).trans (Nat.le_succ i))]
  have hci (i : ℕ) (hi : i≤n) : c i≤S := by
    have hh := hmono hi
    rw [min_eq_left hi,min_self] at hh
    exact hh.trans (hcn.trans hRS)
  refine ⟨n,c,hc₀,clean_of_prefix_eq hη (hci 0 (zero_le n)) hClean,hcn,?_,?_,?_⟩
  · intro i hi
    exact nextLoop_of_prefix_eq hη (hci (i+1) (Nat.succ_le_of_lt hi)) (hLoop i hi)
  · intro i hi
    have hh := hRule i hi
    refine ⟨by rwa [← hX (hci i hi)],?_⟩
    intro t hct ht hNo hInj
    have hNoA : ¬ a.repeats (c i) t := by
      rintro ⟨u,hu,he⟩
      exact hNo ⟨u,hu,by rwa [← hη (hu.2.le.trans ht),← hη ht]⟩
    have hIA : InjOn a.η (Icc (c i) t) := by
      intro u hu v hv he
      apply hInj hu hv
      rwa [← hη (hu.2.trans ht),← hη (hv.2.trans ht)] at he
    exact retained_of_marked_prefix hct.le ht hU hX (hh.2 t hct (ht.trans hST) hNoA hIA)
  · intro u hu v hv he
    apply hInj hu hv
    rwa [← hη (hu.2.trans hRS),← hη (hv.2.trans hRS)]

/-- Every live cursor of the actual maximal proper conic ray has
arbitrarily early clean closures and the corresponding finite
chain to its actual time. -/
theorem ae_maximal_return_chains {p : Seed} (hp : p.good) (hk : p.q<4) (hc : p.ρ<avoid p.q)
    {U : Window} {m : ℂ→ℝ} (hU : properData U m) :
    ∀ᵐ x ∂maximal p U m,∀ t,Ray.live U x.1 t → prefixReturnChains (Ray.atClock U x.1 t) t := by
  have hN := n22_1 p U m hp hU
  have hE : Exhausts U (exhauster U) := Classical.epsilon_spec hN.2.1
  have hMax := (maximal_reference_law hp hU).1
  have hAll : ∀ᵐ x ∂maximal p U m,∀ n,prefixReturnChains (x.1 n) (Ray.endTime U x.1 n) := by
    apply ae_all_iff.2
    intro n
    have h := hMax.2.2 n
    exact ae_of_ae_map h.1 (h.2.symm ▸ ae_proper_exit_return_chains hp hk hc hU (hE.1 n).1)
  filter_upwards [hAll] with x hx
  intro t ht
  let n := sInf {n | t≤Ray.endTime U x.1 n}
  have hn : t≤Ray.endTime U x.1 n := Nat.sInf_mem ht
  exact prefixReturnChains_mono hn (hx n)

end IGBlueprint.Lib.N28_2
