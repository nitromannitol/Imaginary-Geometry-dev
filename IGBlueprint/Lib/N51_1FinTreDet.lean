import IGBlueprint.Lib.N51_1FinDefs
import IGBlueprint.Lib.N36_2FinTarDet
import IGBlueprint.Lib.N49_3FinSpl
import IGBlueprint.Lib.StrongMarkovPrefix

/-!
# Node 51.1, the branches: comparison of two branches with a common past

`Av v w B`: the targets `v` and `w` are not visited by `B` and both lie at one component off `B`. `Cut c A q`: `A` is the beginning of the
branch `c` to `q` up to the time at which the component of `q` has no untouched boundary point.

`split_prefix`: two curves with the same beginning up to the split share each beginning at which both targets are available.
`cut_le`: the cut of `q` is determined by the branches to a dense set of boundary points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N51_1Fin.Tre

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg part_part part_run part_zero_one)
open IGBlueprint.Lib.N36_2Fin (Sv Cell exists_cell exists_near isOpen_half)
open IGBlueprint.Lib.N49_3Fin (trace_part trace_prefix compact_trace isOpen_off)
open IGBlueprint.Lib.StrongMarkov (prefix_trans prefix_part prefix_self_part)

local notation "I" => unitInterval

/-- Both targets are unvisited and lie at one component off `B`. -/
def Av (v w : Sph) (B : Curve) : Prop := v ∉ B.trace ∧ w ∉ B.trace ∧ ∃ A, IsComp (half \ B.trace) A ∧ v ∈ closure A ∧ w ∈ closure A

theorem av_time {v w : Sph} {c : Curve} {t : ℝ} : availableTogether half v w c t ↔ Av v w (c.part 0 t) := Iff.rfl

theorem closed_trace (B : Curve) : IsClosed B.trace := (compact_trace B).isClosed

theorem mem_atPoint {B : Curve} {q : ℂ} (hq : q ∈ H) (h : pt q ∉ B.trace) : pt q ∈ B.atPoint q :=
  mem_connectedComponentIn ⟨⟨q, hq, rfl⟩, h⟩

theorem atPoint_sub {B : Curve} {q : ℂ} : B.atPoint q ⊆ half \ B.trace := connectedComponentIn_subset _ _

theorem atPoint_open {B : Curve} {q : ℂ} : IsOpen (B.atPoint q) := (isOpen_off B).connectedComponentIn

theorem atPoint_anti {B B' : Curve} (h : B'.trace ⊆ B.trace) (q : ℂ) : B.atPoint q ⊆ B'.atPoint q :=
  connectedComponentIn_mono _ fun _ hx => ⟨hx.1, fun h' => hx.2 (h h')⟩

/-- For an interior target the common component is its component. -/
theorem av_iff {v : Sph} {q : ℂ} (hq : q ∈ H) {B : Curve} (h : pt q ∉ B.trace) :
    Av v (pt q) B ↔ v ∉ B.trace ∧ v ∈ closure (B.atPoint q) := by
  have hm := mem_atPoint hq h
  constructor
  · rintro ⟨h1, -, A, ⟨z, hz, rfl⟩, h2, h3⟩
    refine ⟨h1, ?_⟩
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 h3 _ atPoint_open hm
    have : B.atPoint q = connectedComponentIn (half \ B.trace) z :=
      (connectedComponentIn_eq hp).trans (connectedComponentIn_eq hp').symm
    rwa [this]
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h, _, ⟨pt q, atPoint_sub hm, rfl⟩, h2, subset_closure hm⟩

theorem av_anti {v : Sph} {q : ℂ} (hq : q ∈ H) {B B' : Curve} (h : B'.trace ⊆ B.trace) (hv : Av v (pt q) B) : Av v (pt q) B' := by
  have h1 : pt q ∉ B'.trace := fun h' => hv.2.1 (h h')
  obtain ⟨h2, h3⟩ := (av_iff hq hv.2.1).1 hv
  exact (av_iff hq h1).2 ⟨fun h' => h2 (h h'), closure_mono (atPoint_anti h q) h3⟩

/-- **An untouched boundary point gives an available target of the dense list.** -/
theorem exists_free {S : Set Sph} (hS : frontier half ⊆ closure S) (hS' : S ⊆ closure half) {B : Curve} {q : ℂ} (hq : q ∈ H)
    (h : pt q ∉ B.trace) (hc : B.collarAt (B.atPoint q)) : ∃ e ∈ S, Av e (pt q) B := by
  obtain ⟨x, ⟨hx, hxB⟩, hxU⟩ := hc
  have c := exists_cell (closed_trace B) (frontier_subset_closure hx) hxB
  obtain ⟨N, n1, n2, n3⟩ := c.near
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 hxU N n1 n2
  have e1 : Sv B.trace x = B.atPoint q := by
    rw [c.comp_eq (n3 ⟨hp, (atPoint_sub hp').1⟩)]
    exact (connectedComponentIn_eq hp').symm
  obtain ⟨e, he, heS⟩ := mem_closure_iff.1 (hS hx) _ (n1.inter (closed_trace B).isOpen_compl) ⟨n2, hxB⟩
  refine ⟨e, heS, (av_iff hq h).2 ⟨he.2, ?_⟩⟩
  rw [mem_closure_iff]
  intro O hO hOe
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (hS' heS) _ (hO.inter n1) ⟨hOe, he.1⟩
  exact ⟨y, hy.1, e1 ▸ n3 ⟨hy.2, hy'⟩⟩

/-- **A beginning before the split is common to both curves.** -/
theorem split_prefix {T c : Curve} {v w : Sph} (h : T.toSplit half v w = c.toSplit half v w) {B : Curve} (hB : B.Prefix c)
    (ha : Av v w B) : B.Prefix T := by
  obtain ⟨t, ht, rfl⟩ := hB
  obtain ⟨h1, -⟩ := N36_2Fin.split_facts T v w
  obtain ⟨h1', h2'⟩ := N36_2Fin.split_facts c v w
  have h3 := prefix_part (c := c) ht h1' (h2' t ht (av_time.2 ha))
  have h4 : (c.part 0 t).Prefix (T.toSplit half v w) := by rw [h]; exact h3
  exact prefix_trans h4 (prefix_self_part h1)

/-! ### Comparison of prefixes -/

theorem strict_part {A : Curve} (hA : 0 < Lc A) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : (A.part 0 t).StrictPrefix A := by
  refine ⟨⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, fun h => ?_⟩
  have h1 := congrArg Lc h
  rw [Lc_part A ⟨ht.1, ht.2.le⟩] at h1
  nlinarith [ht.2]

theorem ext_run {A B : Curve} (h : ∀ u ∈ I, A.run u = B.run u) : A = B := by
  rw [← N1_2.ofFun_run (N4_3Rep.hasRep A), ← N1_2.ofFun_run (N4_3Rep.hasRep B)]
  exact N1_2.ofFun_congr h

/-- A curve whose proper beginnings are beginnings of `B` is a beginning of `B`. -/
theorem prefix_of_strict {A B : Curve} (hA : 0 < Lc A) (h : ∀ t ∈ Ico (0:ℝ) 1, (A.part 0 t).Prefix B) : A.Prefix B := by
  have key : ∀ t ∈ Ioo (0:ℝ) 1, 0 < Lc B ∧ t * (Lc A / Lc B) ∈ I ∧ A.part 0 t = B.part 0 (t * (Lc A / Lc B)) := by
    intro t ht
    obtain ⟨s, hs, e⟩ := h t ⟨ht.1.le, ht.2⟩
    have h1 := congrArg Lc e
    rw [Lc_part B hs, Lc_part A ⟨ht.1.le, ht.2.le⟩] at h1
    have h2 : 0 < Lc B := by
      refine lt_of_le_of_ne (Lc_nonneg B) fun h' => ?_
      rw [← h', mul_zero] at h1
      exact (mul_pos ht.1 hA).ne h1
    have h3 : s = t * (Lc A / Lc B) := by rw [← mul_div_assoc, ← h1, mul_div_cancel_right₀ _ h2.ne']
    exact ⟨h2, h3 ▸ hs, by rw [← h3]; exact e.symm⟩
  have hB : 0 < Lc B := (key (1/2) ⟨by norm_num, by norm_num⟩).1
  set ρ := Lc A / Lc B with hρ
  have h0 : 0 ≤ ρ := div_nonneg hA.le hB.le
  have h1 : ρ ≤ 1 := by
    by_contra hn
    have hn' := not_le.1 hn
    obtain ⟨t, h2, h3⟩ := exists_between ((div_lt_one (zero_lt_one.trans hn')).2 hn')
    have h4 := (key t ⟨lt_of_le_of_lt (div_nonneg zero_le_one h0) h2, h3⟩).2.1.2
    rw [div_lt_iff₀ (zero_lt_one.trans hn')] at h2
    exact absurd h4 (not_le.2 h2)
  have hI : ρ ∈ I := ⟨h0, h1⟩
  have hrun : ∀ u ∈ Ico (0:ℝ) 1, A.run u = B.run (ρ * u) := by
    intro u hu
    obtain ⟨t, h2, h3⟩ := exists_between hu.2
    have ht : t ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans_lt h2, h3⟩
    have hut : u / t ∈ I := ⟨div_nonneg hu.1 ht.1.le, (div_le_one ht.1).2 h2.le⟩
    obtain ⟨-, h4, h5⟩ := key t ht
    have h6 := congrArg (fun c : Curve => c.run (u / t)) h5
    simp only [part_run A ⟨ht.1.le, ht.2.le⟩ hut, part_run B h4 hut] at h6
    rw [mul_div_cancel₀ _ ht.1.ne'] at h6
    rw [h6]; congr 1
    have := ht.1.ne'
    field_simp
  refine ⟨ρ, hI, ext_run fun u hu => ?_⟩
  rw [part_run B hI hu]
  rcases hu.2.lt_or_eq with h2 | rfl
  · exact (hrun u ⟨hu.1, h2⟩).symm
  · have c1 : Continuous A.run := N17_2Window.continuous_run A
    have c2 : Continuous fun u => B.run (ρ * u) := (N17_2Window.continuous_run B).comp (by fun_prop)
    have h3 : EqOn (fun u => B.run (ρ * u)) A.run (closure (Ico (0:ℝ) 1)) :=
      EqOn.closure (fun u hu => (hrun u hu).symm) c2 c1
    exact h3 (by rw [closure_Ico zero_ne_one]; exact hu)

theorem prefix_antisymm {A B : Curve} (hA : 0 < Lc A) (h : A.Prefix B) (h' : B.Prefix A) : A = B := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, e⟩ := h'
  have h1 := congrArg Lc e
  rw [part_part B hs ht, Lc_part B (unitInterval.mul_mem hs ht)] at h1
  rw [Lc_part B hs] at hA
  have h2 : 0 < Lc B := lt_of_le_of_ne (Lc_nonneg B) fun h' => by rw [← h', mul_zero] at hA; exact lt_irrefl _ hA
  have h3 : s * t = 1 := by
    have : (s * t - 1) * Lc B = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h2.ne')
  have h4 : s = 1 := le_antisymm hs.2 (by nlinarith [hs.1, ht.1, ht.2])
  rw [h4, part_zero_one]

/-! ### The cut of an interior target -/

/-- `A` is the beginning of the branch `c` up to the full fusion for the target `q`. -/
structure Cut (c A : Curve) (q : ℂ) : Prop where
  hq : q ∈ H
  pre : A.Prefix c
  side : A.start ∈ frontier half
  mem : pt q ∈ A.atPoint q
  no : ¬ A.collarAt (A.atPoint q)
  yes : ∀ B : Curve, B.StrictPrefix A → B.collarAt (B.atPoint q)

variable {c c' A A' : Curve} {q : ℂ}

theorem Cut.off (h : Cut c A q) : pt q ∉ A.trace := (atPoint_sub h.mem).2

theorem Cut.len (h : Cut c A q) : 0 < Lc A := by
  refine lt_of_le_of_ne (Lc_nonneg A) fun h0 => h.no ?_
  have h1 : A.trace = {A.start} := by
    ext x
    constructor
    · rintro ⟨t, -, rfl⟩; exact N10_9Fin.run_const h0.symm t 0
    · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h2 : half \ A.trace = half := by
    rw [h1]
    refine sdiff_singleton_eq_self fun h' => ?_
    have := h.side
    rw [isOpen_half.frontier_eq] at this
    exact this.2 h'
  have h3 : A.atPoint q = half := by
    unfold Curve.atPoint
    rw [h2]
    exact (N1_2.isRegion_half.2.isPreconnected).connectedComponentIn ⟨q, h.hq, rfl⟩
  have h4 : pt 0 ∈ frontier half := by simpa using N17_2Far.pt_real_mem 0
  have h5 : pole ∈ frontier half := N17_2Far.pole_mem_frontier
  rw [h3]
  by_cases h6 : pt 0 = A.start
  · exact ⟨pole, ⟨h5, by rw [h1, ← h6]; exact fun h' => OnePoint.infty_ne_coe _ h'⟩, frontier_subset_closure h5⟩
  · exact ⟨pt 0, ⟨h4, by rw [h1]; exact h6⟩, frontier_subset_closure h4⟩

/-- No boundary target is available at the cut. -/
theorem Cut.none (h : Cut c A q) {v : Sph} (hv : v ∈ frontier half) : ¬ Av v (pt q) A := fun h' => by
  obtain ⟨h1, h2⟩ := (av_iff h.hq h.off).1 h'
  exact h.no ⟨v, ⟨hv, h1⟩, h2⟩

/-- A time at which a boundary target is available is before the cut. -/
theorem Cut.time (h : Cut c A q) {v : Sph} (hv : v ∈ frontier half) {a t : ℝ} (ha : a ∈ I) (hA : c.part 0 a = A) (ht : t ∈ I)
    (hav : Av v (pt q) (c.part 0 t)) : t ≤ a := by
  by_contra hn
  refine h.none hv (av_anti h.hq ?_ hav)
  rw [← hA]
  exact trace_prefix (prefix_part ha ht (not_le.1 hn).le)

theorem Cut.before (h : Cut c A q) {v : Sph} (hv : v ∈ frontier half) {B : Curve} (hB : B.Prefix c) (hav : Av v (pt q) B) : B.Prefix A := by
  obtain ⟨a, ha, e⟩ := h.pre
  obtain ⟨t, ht, rfl⟩ := hB
  have := prefix_part (c := c) ht ha (h.time hv ha e ht hav)
  rwa [e] at this

/-- **Each proper beginning of the cut has an available target of the list.** -/
theorem Cut.free (h : Cut c A q) {S : Set Sph} (hS : frontier half ⊆ closure S) (hS' : S ⊆ closure half) {B : Curve} (hB : B.StrictPrefix A) :
    ∃ e ∈ S, Av e (pt q) B :=
  exists_free hS hS' h.hq (fun h' => h.off (trace_prefix hB.1 h')) (h.yes B hB)

section List

variable {e : ℕ → Sph} {T : ℕ → Curve} (he : BoundaryList.good e)
include he

theorem good_dense : frontier half ⊆ closure (range e) := he.2.2
theorem good_sub : range e ⊆ closure half := he.1.trans frontier_subset_closure
theorem good_mem (i : ℕ) : e i ∈ frontier half := he.1 (mem_range_self i)

/-- **The proper beginnings of the cut are beginnings of the boundary branches.** -/
theorem Cut.reads (h : Cut c A q) (hs : ∀ i, (T i).toSplit half (e i) (pt q) = c.toSplit half (e i) (pt q)) {B : Curve}
    (hB : B.StrictPrefix A) : ∃ i, Av (e i) (pt q) B ∧ B.Prefix (T i) := by
  obtain ⟨_, ⟨i, rfl⟩, h1⟩ := h.free (good_dense he) (good_sub he) hB
  exact ⟨i, h1, split_prefix (hs i) (prefix_trans hB.1 h.pre) h1⟩

theorem cut_le (h : Cut c A q) (h' : Cut c' A' q) (hs : ∀ i, (T i).toSplit half (e i) (pt q) = c.toSplit half (e i) (pt q))
    (hs' : ∀ i, (T i).toSplit half (e i) (pt q) = c'.toSplit half (e i) (pt q)) : A.Prefix A' := by
  refine prefix_of_strict h.len fun t ht => ?_
  obtain ⟨i, h1, h2⟩ := h.reads he hs (strict_part h.len ht)
  exact h'.before (good_mem he i) (split_prefix (hs' i).symm h2 h1) h1

/-- **The boundary branches determine the cut.** -/
theorem cut_unique (h : Cut c A q) (h' : Cut c' A' q) (hs : ∀ i, (T i).toSplit half (e i) (pt q) = c.toSplit half (e i) (pt q))
    (hs' : ∀ i, (T i).toSplit half (e i) (pt q) = c'.toSplit half (e i) (pt q)) : A = A' :=
  prefix_antisymm h.len (cut_le he h h' hs hs') (cut_le he h' h hs' hs)

/-- The cut lies in the skeleton. -/
theorem Cut.trace_sub (h : Cut c A q) (hs : ∀ i, (T i).toSplit half (e i) (pt q) = c.toSplit half (e i) (pt q)) :
    A.trace ⊆ closure (⋃ i, (T i).trace) := by
  have h1 : ∀ u ∈ Ico (0:ℝ) 1, A.run u ∈ ⋃ i, (T i).trace := fun u hu => by
    obtain ⟨i, -, h2⟩ := h.reads he hs (strict_part h.len hu)
    refine mem_iUnion.2 ⟨i, trace_prefix h2 ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩⟩
    rw [part_run A ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩, mul_one]
  rintro _ ⟨u, hu, rfl⟩
  have h2 : u ∈ closure (Ico (0:ℝ) 1) := by rw [closure_Ico zero_ne_one]; exact hu
  exact map_mem_closure (N17_2Window.continuous_run A) h2 h1

end List

end IGBlueprint.Lib.N51_1Fin.Tre
