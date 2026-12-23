import IGBlueprint.Lib.N68_2FinCmp
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 68.2: the step `FlankStep`
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (exists_clocked)

variable {Z : BankPair} {X : Curve} {u : ℂ}

theorem run_rim (Z : BankPair) (s : Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (Z s).run t ∈ Z.rim := by
  cases s
  · exact Or.inl ⟨t, ht, rfl⟩
  · exact Or.inr ⟨t, ht, rfl⟩

/-- The projected bank is in the plane. -/
theorem path_pt (hp : pole ∉ coverIn u '' Z.rim) (s : Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : pt (path Z u s t) = coverIn u ((Z s).run t) :=
  N17_2Chart.pt_value fun e => hp ⟨_, run_rim Z s ht, e⟩

theorem path_cont (hu : u ∈ H) (hZ : Z.occupiedAt u X) (hp : pole ∉ coverIn u '' Z.rim) (s : Side) :
    ContinuousOn (fun t => coverIn u ((Z s).run t)) (Icc 0 1) ∧ ContinuousOn (path Z u s) (Icc 0 1) := by
  have h1 := (N67_2Fin.occ_facts hu hZ).2.1
  have h2 : ContinuousOn (fun t => coverIn u ((Z s).run t)) (Icc 0 1) :=
    h1.comp (N17_2Window.continuous_run _).continuousOn fun t ht => Or.inr (run_rim Z s ht)
  exact ⟨h2, fun t ht => ContinuousAt.comp_continuousWithinAt (f := fun t => coverIn u ((Z s).run t)) (g := value)
    (WindSwap.continuousAt_value fun e => hp ⟨_, run_rim Z s ht, e⟩) (h2 t ht)⟩

theorem two_of (hu : u ∈ H) (hZ : Z.occupiedAt u X) (h1 : X.start = pole) (h2 : X.finish = pt 0) (hp : pole ∉ coverIn u '' Z.rim) (hA : Arcs (path Z u)) :
    Two (path Z u) u := by
  refine ⟨hu, fun s => (path_cont hu hZ hp s).2, fun s => ?_, fun s => ?_, hA⟩
  · have h3 : (Z s).run 0 = pt 0 := (hZ.1.1.1 s).2.1.trans h2
    show value (coverIn u ((Z s).run 0)) = u
    rw [h3, N56_9Fin.coverIn_zero]; rfl
  · have h3 : (Z s).run 1 = pole := (hZ.1.1.1 s).2.2.trans h1
    show value (coverIn u ((Z s).run 1)) ∉ H
    rw [h3, N56_9Fin.coverIn_pole hu]
    exact fun h => lt_irrefl (0 : ℝ) h

theorem band_of (hu : u ∈ H) (hZ : Z.occupiedAt u X) (hp : pole ∉ coverIn u '' Z.rim) : Band (path Z u) := by
  intro z hz a ha
  have hz' : pt z ∉ coverIn u '' Z.rim := by
    rintro ⟨x, hx, e⟩
    obtain ⟨s, t, ht, rfl⟩ : ∃ s, ∃ t ∈ Icc (0 : ℝ) 1, (Z s).run t = x := by
      rcases hx with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
      exacts [⟨.left, t, ht, e⟩, ⟨.right, t, ht, e⟩]
    exact hz s t ht (OnePoint.coe_injective ((path_pt hp s ht).trans e))
  have := N67_2Fin.bandStep Z X u z hu hZ hp hz' a ha
  split_ifs at this
  · exact Or.inr this
  · exact Or.inl this

theorem pic_of (hu : u ∈ H) (hZ : Z.occupiedAt u X) (hp : pole ∉ coverIn u '' Z.rim) {τ : Side → ℝ} {Y : Side → Curve}
    (hY : ∀ s, τ s ∈ Ioo (0 : ℝ) 1 ∧ coverIn u ((Z s).run (τ s)) ∉ half ∧ Y s = ((Z s).part 0 (τ s)).map (coverIn u)) : Pic (path Z u) τ Y := by
  have hin : ∀ s, ∀ x ∈ Icc (0 : ℝ) 1, 0 + (τ s - 0) * x ∈ Icc (0 : ℝ) 1 := fun s x hx => by
    have h1 := (hY s).1
    rw [zero_add, sub_zero]
    exact ⟨mul_nonneg h1.1.le hx.1, (mul_le_of_le_one_right h1.1.le hx.2).trans h1.2.le⟩
  have hc : ∀ s, ContinuousOn (fun x => coverIn u ((Z s).run (0 + (τ s - 0) * x))) (Icc 0 1) := fun s =>
    (path_cont hu hZ hp s).1.comp (f := fun x => 0 + (τ s - 0) * x) (by fun_prop) (hin s)
  have he : ∀ s, Y s = Curve.ofFun fun x => coverIn u ((Z s).run (0 + (τ s - 0) * x)) := fun s => by
    rw [(hY s).2.2]
    refine N60_4Fin.part_map le_rfl (hY s).1.1.le (hY s).1.2.le ((N67_2Fin.occ_facts hu hZ).2.1.mono ?_)
    rintro _ ⟨t, ht, rfl⟩; exact Or.inr (run_rim Z s ht)
  refine ⟨fun s => (hY s).1, fun s h => (hY s).2.1 ?_, fun s => ?_, fun s v A hA => ?_⟩
  · rw [← path_pt hp s (Ioo_subset_Icc_self (hY s).1)]; exact pt_half.2 h
  · obtain ⟨φ, hφ⟩ := exists_clocked (hc s)
    refine ⟨φ, hφ.toClk, fun x hx => ?_⟩
    have h1 := hin s x hx
    have h2 := path_pt hp s h1
    rw [zero_add, sub_zero] at h2
    rw [he, hφ.run x hx, h2, zero_add, sub_zero]
  · have hm : MapsTo (fun x : ℝ => 0 + (τ s - 0) * x) (Icc 0 1) (Icc 0 (τ s)) := fun x hx => by
      show 0 + (τ s - 0) * x ∈ _
      rw [zero_add, sub_zero]; exact ⟨mul_nonneg (hY s).1.1.le hx.1, mul_le_of_le_one_right (hY s).1.1.le hx.2⟩
    have h1 := cturns_fun (v := v) (A := fun x => A (0 + (τ s - 0) * x)) (hc s) (fun x hx e => hp ⟨_, run_rim Z s (hin s x hx), e⟩)
      ⟨hA.1.comp (by fun_prop) hm, fun x hx => hA.2 _ (hm hx)⟩
    rw [he]
    simpa using h1

/-- **The step.** -/
theorem flankStep : FlankStep := by
  intro Z X u hu hZ h1 h2 hp hA τ Y hY C hC
  exact flank_of (two_of hu hZ h1 h2 hp hA) (band_of hu hZ hp) (pic_of hu hZ hp hY) hC

end IGBlueprint.Lib.N68_2Fin
