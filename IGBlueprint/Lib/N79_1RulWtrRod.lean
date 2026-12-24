import IGBlueprint.Lib.N79_1RulWtrHpa
import IGBlueprint.Lib.N79_1RulPasWlk

/-!
# Step 1b of 79.1, `TrackStep`: a walk in a disk

`walk_way`: a walk which ends far to the right is a path between the walls. `walk_complete`, `walk_last`: between the visits of the ends of a complete
disk, and after the visit of the entrance of the last disk, it is off the walls in the disk. `Read`: a walk read in the chart of a disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulWtr

open IGBlueprint N29_1 N29_5Fin N79_1RulPas N79_1RulHld N79_1Rul N79_1RulMov N79_1RulWll

variable {I : AnnularCut} {A L : Curve} {second : Bool} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' ρ σ : ℝ}

/-- The walk is off the walls at a dense set of times. -/
def Loose (I : AnnularCut) (A : Curve) (second : Bool) (L : Curve) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, ∃ z ∈ I.gap A second, 0 < z.re ∧ L.run r = pt z

section Walks

variable (S : N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ) (hL : Walk I A second L) (hfar : ρ < (value (L.run 1)).re)
include S hL hfar

theorem walk_way {s : ℝ} (hs : 0 ≤ s) (hsK : dev f s₀ H s ∈ range (dev g s₀' H)) :
    Way (dev f s₀ H) (dev g s₀' H) (fun t => value (L.run t)) (L.firstTime {pt (dev f s₀ H s)}) s := by
  obtain ⟨hp, hc, hi, h0, hin⟩ := S.path hL
  have hmid := mid_of_lane S.frame.X S.off S.off' hc hi h0 hin
    (Or.inr ⟨fun t ht => (S.capf t ht).trans_lt hfar, fun t ht => (S.capg t ht).trans_lt hfar⟩)
  obtain ⟨v1, v2⟩ := N17_2Step.firstTime_spec ((S.visit hL (Or.inl hfar)).1 s hs hsK)
  exact ⟨hc, hi, by rw [h0, dev_left le_rfl]; simp, hmid, fun t ht => (hin t ht).2, v1.1, v1.2, by simp only [v2]; rfl, hs, hsK⟩

theorem walk_loose (hT : Loose I A second L) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ r ∈ Ioo u v, value (L.run r) ∈ Gap (dev f s₀ H) (dev g s₀' H) := by
  obtain ⟨r, hr, z, hz, hz0, e⟩ := hT u v hu huv hv
  refine ⟨r, hr, ?_⟩
  by_contra hno
  have W := walk_way S hL hfar S.two.pos S.two.meet
  have e1 : value (L.run r) = z := by rw [e]; rfl
  rw [S.gap] at hz
  have X := S.frame.X
  have off : ∀ (k : ℝ → ℂ) (s : ℝ), (k s).re = 0 → ∀ x, z = dev k s H x → z ∈ range k := fun k s hk x hx => by
    rcases le_total x 1 with h | h
    · exfalso
      rcases le_total x 0 with h' | h'
      · rw [hx, dev_left h'] at hz0; simp at hz0; linarith
      · rw [hx, dev_mid h' h] at hz0; simp at hz0
    · exact ⟨_, by rw [hx, dev_right hk h]⟩
  rcases on_wall S.two W ⟨hu.trans hr.1.le, hr.2.le.trans hv⟩ hno with ⟨x, hx⟩ | ⟨x, hx⟩
  · obtain ⟨t, rfl⟩ := off f s₀ X.D.re0 x (e1 ▸ hx)
    exact (range_notMem_sides X.D.proper t).1 hz.1
  · obtain ⟨t, rfl⟩ := off g s₀' X.D'.re0 x (e1 ▸ hx)
    exact (range_notMem_sides X.D'.proper t).2 hz.2

/-- **In a complete disk.** -/
theorem walk_complete {D : Chamber} (hD : D ∈ complete I A second) :
    D.first L ∈ Icc (0 : ℝ) 1 ∧ D.last L ∈ Icc (0 : ℝ) 1 ∧ L.run (D.first L) = D.enter ∧ L.run (D.last L) = D.leave ∧ D.first L < D.last L ∧
      ∀ t ∈ Ioo (D.first L) (D.last L), value (L.run t) ∈ Gap (dev f s₀ H) (dev g s₀' H) → L.run t ∈ D.U := by
  obtain ⟨s, s', W, hR, d0, d1, d2⟩ := S.complete_spec hD
  have R := S.two.room_facts hR
  obtain ⟨hit, ord⟩ := S.visit hL (Or.inl hfar)
  have hs' := R.pos.trans R.lt.le
  obtain ⟨v1, v2⟩ := N17_2Step.firstTime_spec (hit s R.pos R.fst)
  obtain ⟨w1, w2⟩ := N17_2Step.firstTime_spec (hit s' hs' R.snd)
  unfold Chamber.first Chamber.last
  rw [d1, d2]
  refine ⟨v1, w1, v2, w2, ord s s' R.pos R.lt R.fst R.snd, fun t ht hG => ?_⟩
  rw [d0, (S.path hL).1 t ⟨v1.1.trans ht.1.le, ht.2.le.trans w1.2⟩]
  exact ⟨_, in_room S.two hR (walk_way S hL hfar R.pos R.fst) (walk_way S hL hfar hs' R.snd) ht hG, rfl⟩

omit S hfar in
/-- A walk is left of the outer edge. -/
theorem walk_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hM : 0 < I.modulus) : (value (L.run t)).re < I.modulus := by
  rcases (hL.2.2 ⟨t, ht, rfl⟩).2 with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
  · rw [← he]; exact hz.2
  · rw [← he]; have hz : z.re = 0 := hz
    show z.re < _; rw [hz]; exact hM

/-- **In the last disk.** -/
theorem walk_last {D : Chamber} (hD : IsLast I A second D) (hM : 0 < I.modulus) :
    D.first L ∈ Ico (0 : ℝ) 1 ∧ L.run (D.first L) = D.enter ∧
      ∀ t ∈ Ioc (D.first L) 1, value (L.run t) ∈ Gap (dev f s₀ H) (dev g s₀' H) → L.run t ∈ D.U := by
  obtain ⟨d1, -, -⟩ := S.last_spec hD
  obtain ⟨V, hV, -, -, hU, -⟩ := last_region S hD
  obtain ⟨hit, -⟩ := S.visit hL (Or.inl hfar)
  obtain ⟨v1, v2⟩ := N17_2Step.firstTime_spec (hit σ S.two.pos S.two.meet)
  unfold Chamber.first
  rw [d1]
  refine ⟨⟨v1.1, lt_of_le_of_ne v1.2 fun h => ?_⟩, v2, fun t ht hG => ?_⟩
  · rw [h] at v2
    rw [v2] at hfar
    obtain ⟨u, hu⟩ := S.two.meet
    exact absurd ((S.two.cap σ u S.two.pos hu.symm).1 σ ⟨S.two.pos, le_rfl⟩) (not_le.2 hfar)
  · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨v1.1.trans ht.1.le, ht.2⟩
    rw [hU, (S.path hL).1 t htI]
    exact ⟨_, ⟨in_tail S.two hV (walk_way S hL hfar S.two.pos S.two.meet) hfar ht.1 ht.2 hG, walk_left hL htI hM⟩, rfl⟩

end Walks

/-! ### In the chart -/

/-- The point in the chart. -/
def back (D : Chamber) (L : Curve) (t : ℝ) : Sph := InverseOn D.chart (closure half) (L.run t)

theorem chart_onto {D : Chamber} (hD : D.marked) : D.chart '' closure half = closure D.U := by
  refine Subset.antisymm (chart_image hD) (closure_minimal ?_ (isCompact_half.image_of_continuousOn (chart_cont hD)).isClosed)
  rw [← (chart_strip hD).1.1.1.2.2.1.image_eq]
  exact image_mono subset_closure

/-- **A walk read in the chart**, on the times from `u` to `b`. -/
theorem read_chart {D : Chamber} (hD : D.marked) (hL : L.Simple) {u b : ℝ} (hu : 0 ≤ u) (hb : b ≤ 1) (h0 : L.run u = D.enter)
    (hub : u < b) (hd : ∀ x y : ℝ, u ≤ x → x < y → y ≤ b → ∃ r ∈ Ioo x y, L.run r ∈ D.U) :
    (∀ t ∈ Icc u b, back D L t ∈ closure half ∧ D.chart (back D L t) = L.run t) ∧ ContinuousOn (back D L) (Icc u b) ∧ InjOn (back D L) (Icc u b) ∧
      ∀ J ⊆ Icc u b, (∀ t ∈ J, L.run t ≠ D.leave) → (∀ t ∈ J, pt (value (back D L t)) = back D L t) ∧ Road (fun t => value (back D L t)) J u := by
  have hsub : Icc u b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu hb
  have hrc : ContinuousOn L.run (Icc u b) := (N60_4Fin.run_cont L).continuousOn
  have hcl : MapsTo L.run (Icc u b) (closure D.U) := by
    intro t ht
    have h1 : t ∈ closure ({r | L.run r ∈ D.U} ∩ Icc u b) := by
      refine Metric.mem_closure_iff.2 fun δ hδ => ?_
      rcases ht.2.lt_or_eq with h | h
      · obtain ⟨r, hr, hr'⟩ := hd t (min b (t + δ)) ht.1 (lt_min h (by linarith)) (min_le_left _ _)
        have h2 := hr.2.trans_le (min_le_right _ _)
        exact ⟨r, ⟨hr', ht.1.trans hr.1.le, hr.2.le.trans (min_le_left _ _)⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1]⟩
      · obtain ⟨r, hr, hr'⟩ := hd (max u (t - δ)) t (le_max_left _ _) (max_lt (by rw [h]; exact hub) (by linarith)) ht.2
        have h2 := (le_max_right _ _).trans_lt hr.1
        exact ⟨r, ⟨hr', (le_max_left _ _).trans hr.1.le, hr.2.le.trans ht.2⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2]⟩
    exact closure_mono (by rintro _ ⟨r, hr, rfl⟩; exact hr.1) ((N60_4Fin.run_cont L).continuousAt.continuousWithinAt.mem_closure_image h1)
  have hspec : ∀ t ∈ Icc u b, back D L t ∈ closure half ∧ D.chart (back D L t) = L.run t := fun t ht =>
    N14_1.inverseOn_spec (by rw [chart_onto hD]; exact hcl ht)
  have hc : ContinuousOn (back D L) (Icc u b) :=
    (N14_1.continuousOn_inverseOn isCompact_half (chart_cont hD) (chart_inj hD)).comp hrc fun t ht => by rw [chart_onto hD]; exact hcl ht
  have hi : InjOn (back D L) (Icc u b) := fun s hs t ht h => hL (hsub hs) (hsub ht) (by rw [← (hspec s hs).2, ← (hspec t ht).2, h])
  refine ⟨hspec, hc, hi, fun J hJ hne => ?_⟩
  have hv : ∀ t ∈ J, pt (value (back D L t)) = back D L t := fun t ht => N17_2Chart.pt_value fun h => hne t ht (by
    rw [← (hspec t (hJ ht)).2, h]; exact (chart_strip hD).1.2.2)
  refine ⟨hv, ?_, fun s hs t ht h => hi (hJ hs) (hJ ht) ?_, ?_, fun t ht => ?_, fun x y hx hy hxy => ?_⟩
  · rw [pt_emb.isInducing.continuousOn_iff]
    exact (hc.mono hJ).congr hv
  · rw [← hv s hs, ← hv t ht]; exact congrArg pt h
  · have h1 := hspec u ⟨le_rfl, hub.le⟩
    have h2 : back D L u = pt 0 := chart_inj hD h1.1 (N59_2Fin.pt_mem_closure (by simp)) (by rw [h1.2, h0, chart_zero hD])
    show value (back D L u) = 0; rw [h2]; rfl
  · exact N59_2Fin.closure_half_im (by rw [hv t ht]; exact (hspec t (hJ ht)).1)
  · obtain ⟨r, hr, hr'⟩ := hd x y (hJ hx).1 hxy (hJ hy).2
    refine ⟨r, hr, ?_⟩
    have h1 := hspec r ⟨(hJ hx).1.trans hr.1.le, hr.2.le.trans (hJ hy).2⟩
    rw [← (chart_strip hD).1.1.1.2.2.1.image_eq] at hr'
    obtain ⟨w, ⟨z, hz, rfl⟩, hw⟩ := hr'
    have h2 : back D L r = pt z := chart_inj hD h1.1 (subset_closure ⟨z, hz, rfl⟩) (h1.2.trans hw.symm)
    show 0 < (value (back D L r)).im
    rw [h2]; exact hz

end IGBlueprint.Lib.N79_1RulWtr
