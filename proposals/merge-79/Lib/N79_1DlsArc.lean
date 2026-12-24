import IGBlueprint.Lib.N79_1SndXForce

/-!
# 79.1, `TailSame`: line 2 is off the translates of the grown piece on a dense set of times

`dense_off`: in every interval of times there is a smaller one on which line 2 of `I` meets no translate of the grown piece of
line 1. The two lines are ordered and share no arc, and the order puts every translate but two away from line 2.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dls

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Root79XCover Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge IGBlueprint.Lib.N29_1
open scoped Real Classical

/-- A path which spends no interval in a closed set is off it on a part of every interval. -/
theorem shrink {v : ℝ → ℂ} (vc : ContinuousOn v (Icc (0:ℝ) 1)) {R : Set ℂ} (hR : IsClosed R)
    (no : ∀ s u : ℝ, 0 ≤ s → s < u → u ≤ 1 → ¬ ∀ t ∈ Icc s u, v t ∈ R) {s u : ℝ} (s0 : 0 ≤ s) (su : s < u) (u1 : u ≤ 1) :
    ∃ s' u' : ℝ, s ≤ s' ∧ s' < u' ∧ u' ≤ u ∧ ∀ t ∈ Icc s' u', v t ∉ R := by
  have h := no s u s0 su u1
  push Not at h
  obtain ⟨t, ht, nt⟩ := h
  have sub : Icc s u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc s0 u1
  have : ∀ᶠ x in 𝓝[Icc s u] t, v x ∉ R := ((vc.mono sub) t ht).eventually (hR.isOpen_compl.mem_nhds nt)
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhdsWithin_iff.1 this
  refine ⟨max s (t - r / 2), min u (t + r / 2), le_max_left _ _, ?_, min_le_left _ _, fun x hx => ?_⟩
  · rcases ht with ⟨h1, h2⟩
    refine max_lt (lt_min su (by linarith)) (lt_min ?_ (by linarith))
    linarith
  · refine hr ⟨?_, (le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 := (le_max_right _ _).trans hx.1
    have h2 := hx.2.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩

/-- Between a line and its next translate there is no point of any translate. -/
theorem off_all {F G : ℤ → ℝ → ℂ} (pF : ∀ n, ProperLine (F n))
    (h1 : ∀ n, downSet (F n) ⊆ downSet (G n) ∧ upSet (G n) ⊆ upSet (F n) ∧ range (F n) ⊆ closure (downSet (G n)))
    (h2 : ∀ n, downSet (G n) ⊆ downSet (F (n+1)) ∧ upSet (F (n+1)) ⊆ upSet (G n) ∧
      range (F (n+1)) ⊆ closure (upSet (G n)))
    {z : ℂ} (z0 : z ∈ upSet (F 0)) (z1 : z ∈ downSet (F 1)) (n : ℤ) : z ∉ range (F n) := by
  have dn : Monotone fun n => downSet (F n) := monotone_int_of_le_succ fun n => (h1 n).1.trans (h2 n).1
  have up : Antitone fun n => upSet (F n) := antitone_int_of_succ_le fun n => (h2 n).2.1.trans (h1 n).2.1
  have n0 : z ∉ range (F 0) := by
    obtain ⟨-, -, -, hcov, -⟩ := (pF 0).sides
    exact (hcov ▸ Or.inl z0 : z ∈ (range (F 0))ᶜ)
  have n1 : z ∉ range (F 1) := by
    obtain ⟨-, -, -, hcov, -⟩ := (pF 1).sides
    exact (hcov ▸ Or.inr z1 : z ∈ (range (F 1))ᶜ)
  intro hz
  rcases lt_trichotomy n 0 with h | h | h
  · have a : z ∈ closure (downSet (F 0)) :=
      closure_mono ((h2 n).1.trans (dn (show n + 1 ≤ 0 by omega))) ((h1 n).2.2 hz)
    exact n0 (mem_range_of_sides (pF 0) (subset_closure z0) a)
  · exact n0 (h ▸ hz)
  · rcases (show 1 ≤ n by omega).eq_or_lt with h' | h'
    · exact n1 (h' ▸ hz)
    · have e : n - 1 + 1 = n := by ring
      have hz' : z ∈ range (F (n - 1 + 1)) := by rw [e]; exact hz
      have a : z ∈ closure (upSet (F 1)) :=
        closure_mono ((h1 (n-1)).2.1.trans (up (show 1 ≤ n - 1 by omega))) ((h2 (n-1)).2.2 hz')
      exact n1 (mem_range_of_sides (pF 1) a (subset_closure z1))

/-- **Dense times off the grown piece.** -/
theorem dense_off {I : AnnularCut} {A B G : Curve} {T : ℝ} (hI : I.marked) (hB : A.Prefix B) (ho : I.ordered (B, G))
    (hfin : LineFinite B) (gfin : LineFinite G) (hT : T ∈ Ioo (0:ℝ) 1) {s u : ℝ} (s0 : 0 ≤ s) (su : s < u) (u1 : u ≤ 1) :
    ∃ s' u' : ℝ, s ≤ s' ∧ s' < u' ∧ u' ≤ u ∧ ∀ x ∈ Icc s' u', ∀ n : ℤ, ∀ w ∈ Icc (0:ℝ) 1,
      value ((A.part 0 T).run w) + n * τ ≠ value (G.run x) := by
  have pa : ProperLine (I.extendedLine B).pos := by
    have hb := ho.1 false
    simp only [Bool.false_eq_true, ite_false] at hb
    exact properLine_ext' hI hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hfin
  have hb := ho.1 true
  simp only [ite_true] at hb
  have pb : ProperLine (I.extendedLine G).pos := properLine_ext' hI hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 gfin
  set a := I.extendedLine B with ha
  set b := I.extendedLine G with hbd
  set v : ℝ → ℂ := fun t => value (G.run t) with hv
  have vc : ContinuousOn v (Icc (0:ℝ) 1) := by
    intro t ht
    refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 ?_
    have gt : Tendsto G.run (𝓝[Icc 0 1] t) (𝓝 (G.run t)) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run G).tendsto t).mono_left nhdsWithin_le_nhds
    rw [gfin t ht] at gt
    exact gt.congr' (eventually_mem_nhdsWithin.mono fun s hs => gfin s hs)
  have vi : InjOn v (Icc (0:ℝ) 1) := fun x hx y hy e =>
    hb.1 hx hy (by rw [gfin x hx, gfin y hy]; exact congrArg pt e)
  have pF : ∀ n : ℤ, ProperLine (a.translate n).pos := fun n => IGBlueprint.Lib.N29_2.properLine_deck pa n
  have pG : ∀ n : ℤ, ProperLine (b.translate n).pos := fun n => IGBlueprint.Lib.N29_2.properLine_deck pb n
  have ext_at : ∀ (C : Curve) (t : ℝ), t ∈ Icc (0:ℝ) 1 → (I.extendedLine C).pos t = value (C.run t) := by
    intro C t ht
    show (if t < 0 then value C.start + t else if t ≤ 1 then value (C.run t) else value C.finish + (t - 1 : ℝ)) = _
    rw [ite_eq_right (not_lt.2 ht.1), ite_eq_left ht.2]
  have onG : ∀ t ∈ Icc (0:ℝ) 1, v t ∈ range (b.translate 0).pos := by
    intro t ht
    refine ⟨t, ?_⟩
    show deck 0 (b.pos t) = v t
    rw [ext_at G t ht]; simp [deck, hv]
  have ord := ho.2.2
  have o0 := ord 0
  simp only [zero_add] at o0
  obtain ⟨low0, low1, ns0, ns1⟩ := o0
  set w : ℝ → ℂ := fun t => v (projIcc 0 1 zero_le_one t) with hw
  have wc : Continuous w := (vc.comp_continuous continuous_subtype_val fun x => x.2).comp continuous_projIcc
  have wI : ∀ t ∈ Icc (0 : ℝ) 1, w t = v t := fun t ht => by
    show v (projIcc 0 1 zero_le_one t) = v t
    rw [projIcc_of_mem zero_le_one ht]
  have arc : ∀ (n : ℤ), ((a.translate n).sharedAny (b.translate 0) → False) → ∀ s u : ℝ, 0 ≤ s → s < u → u ≤ 1 →
      ¬ ∀ t ∈ Icc s u, v t ∈ range (a.translate n).pos := by
    intro n hn s u s0 su u1 h
    have sub : Icc s u ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc s0 u1
    refine hn (arc_shared (pF n) (pG 0) rfl rfl wc su ?_ ?_ ?_)
    · intro x hx y hy e
      rw [wI x (sub hx), wI y (sub hy)] at e
      exact vi (sub hx) (sub hy) e
    · intro t ht; rw [wI t (sub ht)]; exact h t ht
    · intro t ht; rw [wI t (sub ht)]; exact onG t (sub ht)
  have arc1 : ∀ s u : ℝ, 0 ≤ s → s < u → u ≤ 1 → ¬ ∀ t ∈ Icc s u, v t ∈ range (a.translate 1).pos := by
    intro s u s0 su u1 h
    have sub : Icc s u ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc s0 u1
    refine ns1 (arc_shared (pG 0) (pF 1) rfl rfl wc su ?_ ?_ ?_)
    · intro x hx y hy e
      rw [wI x (sub hx), wI y (sub hy)] at e
      exact vi (sub hx) (sub hy) e
    · intro t ht; rw [wI t (sub ht)]; exact onG t (sub ht)
    · intro t ht; rw [wI t (sub ht)]; exact h t ht
  have clo : ∀ n : ℤ, IsClosed (range (a.translate n).pos) := by
    intro n
    obtain ⟨hU, hD, -, hcov, -⟩ := (pF n).sides
    rw [← isOpen_compl_iff, ← hcov]
    exact hU.union hD
  obtain ⟨s1, t1, e1, e2, e3, off0⟩ := shrink vc (clo 0) (arc 0 ns0) s0 su u1
  obtain ⟨s2, t2, f1, f2, f3, off1⟩ := shrink vc (clo 1) arc1 (s0.trans e1) e2 (e3.trans u1)
  refine ⟨s2, t2, e1.trans f1, f2, f3.trans e3, fun x hx n y hy e => ?_⟩
  have x01 : x ∈ Icc (0:ℝ) 1 := ⟨(s0.trans e1).trans (f1.trans hx.1), hx.2.trans (f3.trans (e3.trans u1))⟩
  have m0 : v x ∈ upSet (a.translate 0).pos :=
    mem_up (pF 0) (low0.2.2.2 (onG x x01)) (off0 x ⟨f1.trans hx.1, hx.2.trans f3⟩)
  have m1 : v x ∈ downSet (a.translate 1).pos := mem_down (pF 1) (low1.2.2.1 (onG x x01)) (off1 x hx)
  refine off_all (F := fun n => (a.translate n).pos) (G := fun n => (b.translate n).pos) pF
    (fun n => ⟨(ord n).1.1, (ord n).1.2.1, (ord n).1.2.2.1⟩)
    (fun n => ⟨(ord n).2.1.1, (ord n).2.1.2.1, (ord n).2.1.2.2.2⟩) m0 m1 n ?_
  obtain ⟨S, hS, eS⟩ : (A.part 0 T).Prefix B := IGBlueprint.Lib.StrongMarkov.prefix_trans
    (show (A.part 0 T).Prefix A from ⟨T, ⟨hT.1.le, hT.2.le⟩, rfl⟩) hB
  have Sy : S * y ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hS.1 hy.1, mul_le_one₀ hS.2 hy.1 hy.2⟩
  refine ⟨S * y, ?_⟩
  show deck n (a.pos (S * y)) = v x
  rw [ext_at B _ Sy, ← IGBlueprint.Lib.N1_1.part_run B hS hy, eS]
  refine Eq.trans ?_ e
  simp only [deck, τ, fullTurn]
  push_cast
  ring

end IGBlueprint.Lib.N79_1Dls
