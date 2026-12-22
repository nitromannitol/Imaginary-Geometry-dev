import IGBlueprint.Lib.N25_1FinOn

/-!
# Node 25.1: replaying the requests inside a window

`replay`: on a space where the rays stopped at the exits of windows inside `O` are measurable, and
where the rules of an adapted schedule hold everywhere, the state of the requests is measurable on
the event that all observed sets lie in `O`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin N30_2Rec N30_2Meas

variable {X : Type} [MeasurableSpace X] {p : Seed} {U O V : Window} {z : ℂ} {g : X → Ray}
  {W : ℕ → Window}

theorem measurable_cutOf : Measurable (RayCut.cut : ℝ → RayCut) := by
  rintro _ ⟨B, hB, rfl⟩
  exact (measurable_some'.comp measurable_some') hB

theorem on_pi {D : Set X} {f : X → Ray} (h : ∀ m, On D fun x => f x m) : On D f :=
  measurable_pi_iff.2 h

section One

variable (hr : ∀ x, Rg p V (g x)) (hW : Wins O z W) (hV : ∀ k, insideCompactly (W k) V)
  (hm : ∀ k, Measurable fun x => Ray.stop V (W k) (g x))
include hr hW hV hm

omit hm in
theorem good_stop (k : ℕ) (x : X) : Ray.stop V (W k) (g x) ∈ Good :=
  ((hr x).adm_stop (hW.zero k) (hV k)).good

theorem measurable_T (k : ℕ) : Measurable fun x => (Ray.stop V (W k) (g x)).exitTime (W k) :=
  (measurable_exitTime (W k)).comp (Measurable.subtype_mk (hm k) (h := good_stop hr hW hV k))

theorem measurableSet_leaves (k m : ℕ) :
    MeasurableSet {x | Leaves (exhauster V m) (Ray.stop V (W k) (g x))} := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact Subsingleton.measurableSet
  have := On.leaves (D := univ) MeasurableSet.univ (On.of (hm k)) (fun x _ => good_stop hr hW hV k x)
    (fun x _ => ((hr x).adm_stop (hW.zero k) (hV k)).tendsto) ((hr x₀).ex.1 m).1.1
  simpa using this

theorem measurable_exit (k m : ℕ) :
    Measurable fun x => (Ray.stop V (W k) (g x)).exitRay (exhauster V m) :=
  (N22_1Fin.measurable_exitRay _).comp
    (Measurable.subtype_mk (hm k) (h := good_stop hr hW hV k))

theorem measurable_lev (k m : ℕ) : Measurable fun x => Rg.lev V (Ray.stop V (W k) (g x)) m :=
  Measurable.ite (measurableSet_leaves hr hW hV hm k m) (measurable_exit hr hW hV hm k m) (hm k)

theorem good_lev (k m : ℕ) (x : X) : Rg.lev V (Ray.stop V (W k) (g x)) m ∈ Good := by
  unfold Rg.lev
  split_ifs
  · exact good_absolute (good_stop hr hW hV k x) _
  · exact good_stop hr hW hV k x

/-- Samples and integers of cuts before the exit of an inner window. -/
theorem on_cut {D : Set X} (k : ℕ) {τ : X → ℝ} (hτ : On D τ)
    (hle : ∀ x ∈ D, τ x ≤ (Ray.stop V (W k) (g x)).exitTime (W k)) :
    On D fun x => ((RayCut.cut (τ x)).sample (g x), (RayCut.cut (τ x)).index V (g x)) := by
  have h1 : ∀ m, On D fun x => (g x m).absolute (τ x) := fun m =>
    (On.absolute (On.of (measurable_lev hr hW hV hm k m)) (fun x _ => good_lev hr hW hV hm k m x)
      hτ).congr fun x hx => (hr x).absolute_eq (hW.zero k) (hV k) (hle x hx) m
  refine On.prodMk (on_pi h1) ?_
  refine (((h1 0).prodMk hτ).comp (measurable_idxv.comp measurable_evalU)).congr fun x _ => ?_
  have hg := ((hr x).adm 0).good
  have hg' := good_absolute hg (τ x)
  show (g x 0).index (min (τ x) ((g x 0).exitTime (exhauster V 0))) = _
  rw [index_baseTime ((hr x).cons 0).1.2.2, index_eq_idxv]
  show _ = idxv (evalU ((g x 0).absolute (τ x), τ x))
  unfold evalU
  rw [ite_eq_left (show Cont ((g x 0).absolute (τ x)) from ⟨hg'.1, hg'.2.1⟩)]
  show _ = idxv ((g x 0).U (min (τ x) (τ x)))
  rw [min_self]

end One

/-- **One request that is not a seed.** -/
theorem step_cut (hr : ∀ x, Rg p (around U z) (g x)) (hW : Wins O z W)
    (hV : ∀ k, insideCompactly (W k) (around U z))
    (hm : ∀ k, Measurable fun x => Ray.stop (around U z) (W k) (g x))
    {D : Set X} (hD : MeasurableSet D) {c : X → RayCut} (hc : ∀ x ∈ D, c x ≠ .seed)
    (hv : ∀ x ∈ D, (c x).valid (around U z) (g x))
    (hq : ∀ (q : ℚ) (k : ℕ), MeasurableSet {x | x ∈ D ∧
      (q : ℝ) ≤ (Ray.stop (around U z) (W k) (g x)).exitTime (W k) ∧
      (c x).byTime (around U z) (g x) q}) :
    MeasurableSet {x | x ∈ D ∧ (c x).pointsSeen U z (g x) ⊆ points O} ∧
      On {x | x ∈ D ∧ (c x).pointsSeen U z (g x) ⊆ points O} fun x =>
        (c x, (c x).sample (g x), (c x).index (around U z) (g x)) := by
  let T : ℕ → X → ℝ := fun k x => (Ray.stop (around U z) (W k) (g x)).exitTime (W k)
  let H : ℚ → ℕ → Set X := fun q k => {x | x ∈ D ∧ (q : ℝ) ≤ T k x ∧
    (c x).byTime (around U z) (g x) q}
  have hTT : ∀ k x, T k x < T (k + 1) x := fun k x =>
    (hr x).lt_exit (hW.zero k) (hV (k + 1)) (hW.succ k)
  let C : ℕ → Set X := fun k => ⋃ q, H q k
  have hCm : ∀ k, MeasurableSet (C k) := fun k => MeasurableSet.iUnion fun q => hq q k
  have hC1 : ∀ k, ∀ x ∈ C k, ∃ t, c x = .cut t ∧ ∃ q : ℚ, t ≤ q ∧ (q : ℝ) ≤ T k x := by
    intro k x hx
    obtain ⟨q, hxD, hqT, hb⟩ := mem_iUnion.1 hx
    rcases h : c x with _ | t | _
    · exact absurd h (hc x hxD)
    · rw [h] at hb; exact ⟨t, rfl, q, hb, hqT⟩
    · rw [h] at hb; exact absurd ((hr x).live_of_le (hW.zero k) (hV k) hqT) hb
  have hC2 : ∀ k x t, x ∈ D → c x = .cut t → t < T k x → x ∈ C k := by
    intro k x t hx h ht
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn ht
    exact mem_iUnion.2 ⟨q, hx, h2.le, by rw [h]; exact h1.le⟩
  let F : Set X := (D ∩ ⋂ m, ⋃ k, {x | Leaves (exhauster (around U z) m)
    (Ray.stop (around U z) (W k) (g x))}) \ ⋃ k, C k
  have hFm : MeasurableSet F := (hD.inter (MeasurableSet.iInter fun m => MeasurableSet.iUnion
    fun k => measurableSet_leaves hr hW hV hm k m)).diff (MeasurableSet.iUnion hCm)
  have hF1 : ∀ x ∈ F, c x = .full := by
    rintro x ⟨⟨hxD, hx⟩, hxC⟩
    rcases h : c x with _ | t | _
    · exact absurd h (hc x hxD)
    · exfalso
      have h1 := hv x hxD
      rw [h] at h1
      obtain ⟨m, hm'⟩ := h1
      obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hx m)
      have h2 := ((hr x).level_of_leaves (hW.zero k) (hV k) hk).2
      exact hxC (mem_iUnion.2 ⟨k + 1, hC2 _ _ _ hxD h ((hm'.trans h2).trans_lt (hTT k x))⟩)
    · rfl
  have hset : {x | x ∈ D ∧ (c x).pointsSeen U z (g x) ⊆ points O} = (⋃ k, C k) ∪ F := by
    ext x
    constructor
    · rintro ⟨hxD, hs⟩
      rcases h : c x with _ | t | _
      · exact absurd h (hc x hxD)
      · left
        rw [h] at hs
        have h1 := hv x hxD
        rw [h] at h1
        obtain ⟨k, hk⟩ := ((hr x).front_sub_iff hW hV h1).1 hs
        exact mem_iUnion.2 ⟨k, hC2 _ _ _ hxD h hk⟩
      · right
        rw [h] at hs
        refine ⟨⟨hxD, mem_iInter.2 fun m => mem_iUnion.2 (((hr x).range_sub_iff hW hV).1 hs m)⟩, ?_⟩
        intro hx
        obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        obtain ⟨t, ht, -⟩ := hC1 k x hk
        rw [h] at ht; exact absurd ht (by simp)
    · rintro (hx | hx)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        obtain ⟨t, ht, q, h1, h2⟩ := hC1 k x hk
        obtain ⟨q', hxD, -, -⟩ := mem_iUnion.1 hk
        refine ⟨hxD, ?_⟩
        have h3 := hv x hxD
        rw [ht] at h3 ⊢
        exact ((hr x).front_sub_iff hW hV h3).2 ⟨k + 1, (h1.trans h2).trans_lt (hTT k x)⟩
      · refine ⟨hx.1.1, ?_⟩
        rw [hF1 x hx]
        exact ((hr x).range_sub_iff hW hV).2 fun m => mem_iUnion.1 (mem_iInter.1 hx.1.2 m)
  rw [hset]
  refine ⟨(MeasurableSet.iUnion hCm).union hFm, On.union (MeasurableSet.iUnion hCm) hFm
    (On.iUnion hCm fun k => ?_) ?_⟩
  · -- cuts
    have hτ : On (C k) fun x => tcv (c x) := by
      refine On.of_lt fun a => ?_
      have : {x | x ∈ C k ∧ tcv (c x) < a} = ⋃ q : {q : ℚ // (q : ℝ) < a}, H q.1 k := by
        ext x
        constructor
        · rintro ⟨hx, ha⟩
          obtain ⟨t, ht, q, h1, h2⟩ := hC1 k x hx
          obtain ⟨q', hxD, -, -⟩ := mem_iUnion.1 hx
          rw [ht] at ha
          have ha' : t < a := ha
          rcases lt_or_ge (q : ℝ) a with h3 | h3
          · exact mem_iUnion.2 ⟨⟨q, h3⟩, hxD, h2, by rw [ht]; exact h1⟩
          · obtain ⟨q₂, h4, h5⟩ := exists_rat_btwn ha'
            exact mem_iUnion.2 ⟨⟨q₂, h5⟩, hxD, (h5.le.trans h3).trans h2, by rw [ht]; exact h4.le⟩
        · intro hx
          obtain ⟨⟨q, hqa⟩, hx⟩ := mem_iUnion.1 hx
          have hxC : x ∈ C k := mem_iUnion.2 ⟨q, hx⟩
          obtain ⟨t, ht, -⟩ := hC1 k x hxC
          refine ⟨hxC, ?_⟩
          have h1 := hx.2.2
          rw [ht] at h1 ⊢
          exact lt_of_le_of_lt h1 hqa
      rw [this]
      exact MeasurableSet.iUnion fun q => hq q.1 k
    have h1 := hτ.comp measurable_cutOf
    have h2 := on_cut hr hW hV hm k hτ fun x hx => by
      obtain ⟨t, ht, q, h1, h2⟩ := hC1 k x hx
      rw [ht]; exact h1.trans h2
    refine (h1.prodMk h2).congr fun x hx => ?_
    obtain ⟨t, ht, -⟩ := hC1 k x hx
    rw [ht]; rfl
  · -- the full path
    have h1 : ∀ m, On F fun x => g x m := fun m => by
      have hk : ∀ k, MeasurableSet (F ∩ {x | Leaves (exhauster (around U z) m)
          (Ray.stop (around U z) (W k) (g x))}) := fun k =>
        hFm.inter (measurableSet_leaves hr hW hV hm k m)
      refine (On.iUnion hk (f := fun x => g x m) fun k => ?_).mono fun x hx => ?_
      · exact (On.of (measurable_exit hr hW hV hm k m)).congr fun x hx =>
          ((hr x).level_of_leaves (hW.zero k) (hV k) hx.2).1.symm
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hx.1.2 m)
        exact mem_iUnion.2 ⟨k, hx, hk⟩
    have h2 : On F fun x => idxv (evalU (g x 0, (g x 0).exitTime (exhauster (around U z) 0))) :=
      ((h1 0).prodMk (On.exitTime (h1 0) (fun x _ => ((hr x).adm 0).good) _)).comp
        (measurable_idxv.comp measurable_evalU)
    refine ((On.of (measurable_const (a := RayCut.full))).prodMk ((on_pi h1).prodMk h2)).congr
      fun x hx => ?_
    rw [hF1 x hx]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (g x 0).index ((g x 0).exitTime (exhauster (around U z) 0)) = _
    have hg := ((hr x).adm 0).good
    rw [index_eq_idxv]
    unfold evalU
    rw [ite_eq_left (show Cont (g x 0) from ⟨hg.1, hg.2.1⟩)]

end IGBlueprint.Lib.N25_1Fin
