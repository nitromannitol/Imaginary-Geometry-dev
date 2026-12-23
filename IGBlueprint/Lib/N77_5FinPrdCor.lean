import IGBlueprint.Lib.N77_5FinPrdRun
import IGBlueprint.Lib.N77_5Second
import IGBlueprint.Lib.N77_2FinPas

/-!
# 77.5, the product clause: the first part (`CoreStep`)

No path runs along the stubs for a while: the first path would then read an interval of its lift on its other translates, and the
second path would share a piece with a translate of the first one. So a confined path has its flank points in the closed ribbon.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint IGBlueprint.Lib

local notation "𝕀" => unitInterval

theorem first_mem (c : Curve) (S : Set Sph) : c.firstTime S ∈ 𝕀 :=
  ⟨le_csInf (insert_nonempty _ _) (by rintro b (rfl | h); exacts [zero_le_one, h.1.1]),
    csInf_le ⟨0, by rintro b (rfl | h); exacts [zero_le_one, h.1.1]⟩ (mem_insert _ _)⟩

theorem last_mem (c : Curve) (x : Sph) : c.lastTime x ∈ 𝕀 :=
  ⟨Real.sSup_nonneg fun _ ht => ht.1.1, Real.sSup_le (fun _ ht => ht.1.2) zero_le_one⟩

/-- No nonconstant piece of `c` between the times `a` and `b` runs in `R`. -/
def Free (c : Curve) (a b : ℝ) (R : Set Sph) : Prop :=
  ∀ x y, x < y → x ∈ Icc (min a b) (max a b) → y ∈ Icc (min a b) (max a b) → c.run x ≠ c.run y → ¬ c.run '' Icc x y ⊆ R

/-- **Confined paths which do not run along the stubs.** -/
theorem confined_core {B : Ribbon} {R : Region} (hB : B.valid) (hs : B.endFlanks ⊆ R) {c : Curve} {a b : ℝ} (ha : a ∈ 𝕀) (hb : b ∈ 𝕀)
    (hf : Free c a b R) : B.confined (c.part a b) ↔ c.part a b ∈ core B := by
  obtain ⟨hch, -, hcl, hfr, -, hms, -, hmo⟩ := hB
  have ho : IsOpen B.outer := hch.1.1.2.1.1
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases h2 ⟨t, ht, rfl⟩ with h | h
    · exact .inl h
    refine .inr ⟨?_, fun h' => ?_⟩
    · by_contra hn
      have hst : (c.part a b).start ∈ closure B.inner := by
        rw [h0, ← hms]
        have hc := N17_2Window.continuous_run B.model
        refine mem_closure_of_tendsto (f := B.model.run) (b := 𝓝[>] (0:ℝ)) ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
        exact hmo ⟨u, hu, rfl⟩
      obtain ⟨x, y, k1, k2, k3, k4, k5⟩ := run_part ha hb (R := R) isClosed_closure hst
        (fun u hu h3 => (h2 ⟨u, hu, rfl⟩).elim (fun h4 => absurd (subset_closure h4) h3) fun h4 => hs h4) ht hn
      exact hf x y k1 k2 k3 k4 k5
    · have := hfr h
      rw [ho.frontier_eq] at this
      exact this.2 h'
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, h2.trans (union_subset_union_right _ ?_)⟩
    intro z hz
    by_contra h
    exact hz.2 (hcl ⟨hz.1, h⟩)

theorem deck_of_exp {z w : ℂ} (h : Complex.exp z = Complex.exp w) : ∃ n : ℤ, z = deck n w := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, hn.trans ?_⟩
  unfold deck fullTurn
  push_cast; ring

theorem trace_fill (A : Curve) : A.trace ⊆ innerFill A := fun _ hz h => connectedComponentIn_subset _ _ h hz

theorem trace_fill' (D : Curve) : D.trace ⊆ outerFill D := fun _ hz h => connectedComponentIn_subset _ _ h hz

variable {A D : Curve} {j : ℤ} {x : DirectedPair}

/-- The first path does not run along its own stubs. -/
theorem free_first (hd : Disjoint (innerFill A) (outerFill D)) (h : keepsStubs A D j x) :
    Free x.1 (x.1.firstTime {A.finish}) (x.1.firstTime {D.start}) (A.trace ∪ D.trace) := by
  obtain ⟨h1, h2, h3, h4⟩ := stub_times h
  have hle : x.1.firstTime {A.finish} ≤ x.1.firstTime {D.start} := by
    by_contra hn
    have hDt : D.start ∈ D.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h5 : D.start ∈ x.1.trace := by
      obtain ⟨t, ht, e⟩ := h4 hDt
      exact ⟨t, ⟨h2.1.trans ht.1, ht.2⟩, e⟩
    have h6 : D.start ∈ A.trace := by
      rw [h3]; exact ⟨_, ⟨h2.1, (not_le.1 hn).le⟩, (N17_2Step.firstTime_spec h5).2⟩
    exact disjoint_left.1 hd (trace_fill A h6) (trace_fill' D hDt)
  intro u v huv hu hv hne hsub
  rw [min_eq_left hle, max_eq_right hle] at hu hv
  have ho := h.2.2.2.2.2.2.2
  obtain ⟨s, t, hst, H⟩ := run_lift (N77_5Tips.properLine_of_line ho.1.1) ho.1.2 (x := u) (y := v)
    ⟨h1.1.trans hu.1, hu.2.trans h2.2⟩ ⟨h1.1.trans hv.1, hv.2.trans h2.2⟩ huv hne
  obtain ⟨r, hr, hoff⟩ := (N77_2Fin.cuts_of_ordered ho).1.thin s t hst
  obtain ⟨k1, k2⟩ := H r (Ioo_subset_Icc_self hr)
  have k3 : pt (Complex.exp ((heldLift x.1).pos r)) ∈ x.1.run '' Icc 0 u ∪ x.1.run '' Icc v 1 := by
    rcases hsub k1 with k | k
    · rw [h3] at k; exact .inl (image_mono (Icc_subset_Icc_right hu.1) k)
    · exact .inr (image_mono (Icc_subset_Icc_left hv.2) (h4 k))
  obtain ⟨r', hr', e⟩ := k2 k3
  obtain ⟨n, hn⟩ := deck_of_exp e.symm
  refine hoff n ?_ ⟨r', hn.symm⟩
  rintro rfl
  refine hr' (ho.1.1.2.2.1 ?_)
  rw [hn]; simp [deck]

/-- A point of the second lift on a translate of the first one is on one of the two neighbours. -/
theorem near_level {a b : Passage} (ha : N34_3.ProperLine a) (h : N77_5Tips.Ordered a b) {w : ℂ} {n : ℤ}
    (hwn : w ∈ range (a.translate n).pos) (hwb : w ∈ range b.pos) : w ∈ range a.pos ∪ range (a.translate 1).pos := by
  have mb : Monotone fun i : ℤ => (a.translate i).below := monotone_int_of_le_succ fun i => (h i).1.1.trans (h i).2.1
  have ma : Antitone fun i : ℤ => (a.translate i).above := antitone_int_of_succ_le fun i => (h i).2.2.1.trans (h i).1.2.1
  have hwb0 : w ∈ range (b.translate 0).pos := by rw [N77_5Tips.translate_zero]; exact hwb
  have c1 : w ∈ closure (a.translate (0+1)).below := (h 0).2.2.2.1 hwb0
  have c0 : w ∈ closure (a.translate 0).above := (h 0).1.2.2.2 hwb0
  have ha0 := N77_5Tips.translate_line ha 0
  have ha1 := N77_5Tips.translate_line ha (0+1)
  by_contra hc
  rw [mem_union, not_or] at hc
  rcases le_or_gt n 0 with hn | hn
  · have h0 := N77_5Tips.mem_above_of_closure ha0 c0 (by rw [N77_5Tips.translate_zero]; exact hc.1)
    exact N77_5Tips.above_off (N77_5Tips.translate_line ha n) (ma hn h0) hwn
  · have h1 := N77_5Tips.mem_below_of_closure ha1 c1 hc.2
    exact N77_5Tips.below_off (N77_5Tips.translate_line ha n) (mb (show (0:ℤ)+1 ≤ n by omega) h1) hwn

/-- The second path does not run along the stubs. -/
theorem free_second (h : keepsStubs A D j x) {a b : ℝ} (ha : a ∈ 𝕀) (hb : b ∈ 𝕀) : Free x.2 a b (A.trace ∪ D.trace) := by
  obtain ⟨h1, h2, h3, h4⟩ := stub_times h
  have ho := h.2.2.2.2.2.2.2
  have hR : A.trace ∪ D.trace ⊆ x.1.trace := by
    refine union_subset ?_ ?_
    · rw [h3]; exact image_mono (Icc_subset_Icc_right h1.2)
    · exact h4.trans (image_mono (Icc_subset_Icc_left h2.1))
  intro u v huv hu hv hne hsub
  have hI : Icc (min a b) (max a b) ⊆ 𝕀 := Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
  obtain ⟨s, t, hst, H⟩ := run_lift (N77_5Tips.properLine_of_line ho.2.1.1) ho.2.1.2 (hI hu) (hI hv) huv hne
  have hpa := N77_5Tips.properLine_of_line ho.1.1
  refine N77_5Second.no_run (N77_5Second.triple_of ho).1 hst ?_
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨q, hq⟩ := N77_5Tips.mem_trace_lift hpa ho.1.2 (Complex.exp_ne_zero _) (hR (hsub (H r hr).1))
  obtain ⟨n, hn⟩ := deck_of_exp hq.symm
  exact near_level hpa (N77_5Tips.ordered_of ho) (n := n) ⟨q, hn.symm⟩ ⟨r, rfl⟩

/-- **The first part.** -/
theorem coreStep : CoreStep := by
  intro p hp P hP s t hm hn K hKm hK hkeep
  filter_upwards [hkeep] with w hw hd
  filter_upwards [hw] with x hx B C hr
  exact ⟨confined_core hr.1 hr.2.2.1.2.1.2.1 (first_mem _ _) (first_mem _ _) (free_first hd hx),
    confined_core hr.2.1 hr.2.2.2.1.2.1.2.1 (last_mem _ _) (first_mem _ _) (free_second hx (last_mem _ _) (first_mem _ _))⟩

end IGBlueprint.Lib.N77_5FinPrd
