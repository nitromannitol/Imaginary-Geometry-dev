import IGBlueprint.Lib.N12_2FinLocDefs
import IGBlueprint.Lib.N12_2FinMes

/-!
# Node 12.2: the decision in a window

`pickStep`: off a set of small measure the selected copy is read from the visible paths in a window of rows, and on the reversed paths the
turned copy is read. The cuts of the visible mask in a window are the full cuts by `rel_all` and `n10_10_fix`; reversal of time reflects the
mask at the edge between the rows (`levV_back`), and the turned copy is selected at the exchanged levels (`sel_turn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-! ### Reversal of time -/

theorem vis_back (c : Tr) : c.back.vis = BandTests.reverse fun i => c.vis (i + 1) := by
  funext i
  show ((c (1 - i)).1, shields (c (-i)).2, (c (1 - (i + 1))).1) =
    ((c (-i - 1 + 1 + 1)).1, shields (c (-i - 1 + 1)).2, (c (-i - 1 + 1)).1)
  rw [show (1 : ℤ) - (i + 1) = -i by ring, show -i - 1 + 1 + 1 = 1 - i by ring, show -i - 1 + 1 = -i by ring]

theorem vmask_shift (T : BandTests) (e : End) (L D : ℝ) (v : ℤ → Visible) (j : ℤ) :
    T.visibleMask e L D (fun i => v (i + j)) = (T.visibleMask e L D v).shift j := by
  funext z
  unfold BandTests.visibleMask BadMask.shift
  simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left, sub_add_eq_add_sub]

/-- The cut in a window, after a reflection at the edge from `0` to `1`. -/
theorem cut_window (M : BadMask) (m : ℕ) {j i : ℤ} (h : j + i = 1) : (((M.shift 1).reflect).limitTo j m).cut j = (M.limitTo i m).cut i := by
  have e : ((M.shift 1).reflect).limitTo j m = ((M.limitTo i m).shift 1).reflect := by
    funext z
    show (if |z.1 - j| ≤ (m : ℤ) ∧ z.2 ≤ m then M (-z.1 + 1, z.2) else false) =
      if |-z.1 + 1 - i| ≤ (m : ℤ) ∧ z.2 ≤ m then M (-z.1 + 1, z.2) else false
    rw [show -z.1 + 1 - i = -(z.1 - j) by linarith, abs_neg]
  rw [e, N10_10Fin.cut_reflect, N10_10Fin.cut_shift, show -j + 1 = i by linarith]

theorem levV_back (S : Sys k p) (hs : ∀ e v, v ∈ (S.T e).accept ↔ v.swap ∈ (S.T e).accept) (D : ℝ) (m : ℕ) (c : Tr) {j i : ℤ}
    (h : j + i = 1) : S.levV D m c.back j = S.levV D m c i := by
  funext e
  show (((S.T e).visibleMask e S.L D c.back.vis).limitTo j m).cut j = _
  rw [vis_back, N10_10Fin.visible_reverse (hs e), vmask_shift, cut_window _ m h]
  rfl

/-! ### The turned copy -/

theorem sel_turn' {S : Sys k p} {D : ℝ} {a b : End → ℕ} {u : Update} {C : Copy S.A} (h : S.Sel D a b u C) :
    S.Sel D b a u.swap (turn C) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, fun e => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h3 e
  refine ⟨g2, g1, ?_⟩
  have key : (fun h => (S.A e).fits (C.j e) h (C.i e) (b e - min (b e) (a e)) (a e - min (b e) (a e)) ∧
      ∀ s, e.wallValue (p.wall s) ≠ 0 →
        ((S.A e).edge h s).fits e (max (D + b e * S.L) (D + a e * S.L)) false (walkArc u.draws s false)) =
      fun h => (S.A e).fits (C.i e) h (C.j e) (a e - min (a e) (b e)) (b e - min (a e) (b e)) ∧
      ∀ s, e.wallValue (p.wall s) ≠ 0 →
        ((S.A e).edge h s).fits e (max (D + a e * S.L) (D + b e * S.L)) false (walkArc u.draws s false) := by
    funext h
    rw [min_comm (b e), max_comm (D + b e * S.L), ← propext ((S.av e).2.2 (C.i e) (C.j e) h _ _)]
  exact key ▸ g3

theorem pickAt_of {S : Sys k p} [Nonempty (Copy S.A)] {D : ℝ} {a b : End → ℕ} {u : Update} {C : Copy S.A} (h : S.Sel D a b u C) :
    S.pickAt D a b u = C := sel_unique (Classical.epsilon_spec (p := S.Sel D a b u) ⟨C, h⟩) h

theorem pickAt_turn {S : Sys k p} [Nonempty (Copy S.A)] {D : ℝ} {a b : End → ℕ} {u : Update} (h : ∃ C, S.Sel D a b u C) :
    S.pickAt D b a u.swap = turn (S.pickAt D a b u) := by
  obtain ⟨C, h⟩ := h
  rw [pickAt_of h, pickAt_of (sel_turn' h)]

/-! ### The step -/

theorem mask_false (T : BandTests) (e : End) (L D : ℝ) (X : Chain) :
    T.mask p k e L D false X = T.visibleMask e L D (X.visible p k) := by
  funext z; simp [BandTests.mask]

/-- **The decision in a window.** -/
theorem pickStep (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (S : Sys k p) : PickStep S := by
  intro hN A P hP ε hε
  have hPr := hP.1.1
  obtain ⟨n, a, hv⟩ := S.tests
  have hsy : ∀ e v, v ∈ (S.T e).accept ↔ v.swap ∈ (S.T e).accept := fun e => (hv e).2.2.2.2.2.2.2.1
  obtain ⟨C, c, D₁, hC, hc, h1⟩ := rel_all hk hp hw S
  obtain ⟨D₂, h2⟩ := selStep hk hp hw S A P hP
  have hq : 2 * Real.sqrt (1 / 4096) < 1 / 16 := by
    rw [show (1 / 4096 : ℝ) = (1 / 64) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have h3 : ∀ e, ∃ D₃ : ℝ, ∀ D, D₃ ≤ D → P.real {X | ∃ j ∈ ({0, 1} : Finset ℤ),
      ((S.T e).mask p k e S.L D true X).cut j ≠ ((S.T e).mask p k e S.L D false X).cut j} < ε / 16 := fun e => by
    obtain ⟨-, -, -, -, h⟩ := N10_10Fin.n10_10_fix (S.T e) p k e S.L (1 / 4096) hp hw hk (hv e).2.2.2.2.2.2.1
      (hsy e) (S.works e) (one_pos.trans_le S.hL) (by norm_num) hq
    exact eventually_atTop.1 ((h P hP.1 {0, 1}).eventually_lt_const (by positivity))
  choose D₃ h3 using h3
  obtain ⟨m, hm⟩ : ∃ m : ℕ, C * Real.exp (-c * m) < ε / 16 := by
    have t1 : Tendsto (fun m : ℕ => -c * (m : ℝ)) atTop atBot := tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
    have t2 := (Real.tendsto_exp_atBot.comp t1).const_mul C
    rw [mul_zero] at t2
    exact (t2.eventually_lt_const (show 0 < ε / 16 by positivity)).exists
  refine ⟨m, max (max D₁ D₂) (max (D₃ .bottom) (D₃ .top)), fun D hD => ?_⟩
  have d1 := (le_max_left _ _).trans ((le_max_left _ _).trans hD)
  have d2 := (le_max_right _ _).trans ((le_max_left _ _).trans hD)
  have d3 : ∀ e, D₃ e ≤ D := fun e => by
    cases e
    exacts [(le_max_left _ _).trans ((le_max_right _ _).trans hD), (le_max_right _ _).trans ((le_max_right _ _).trans hD)]
  -- the three bad events at one end
  let U : End → Set Chain := fun e => ({X | (((S.T e).mask p k e S.L D false X).limitTo 0 m).cut 0 ≠ ((S.T e).mask p k e S.L D false X).cut 0} ∪
    {X | (((S.T e).mask p k e S.L D false X).limitTo 1 m).cut 1 ≠ ((S.T e).mask p k e S.L D false X).cut 1}) ∪
    {X | ∃ j ∈ ({0, 1} : Finset ℤ), ((S.T e).mask p k e S.L D true X).cut j ≠ ((S.T e).mask p k e S.L D false X).cut j}
  have hU : ∀ e, P (U e) ≤ ENNReal.ofReal (ε / 2) := fun e => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have r := (h1 D d1 P hP.1 e false).2.2
    have b1 : P.real (U e) ≤ _ := measureReal_union_le _ _
    have b2 := measureReal_union_le (μ := P)
      {X | (((S.T e).mask p k e S.L D false X).limitTo 0 m).cut 0 ≠ ((S.T e).mask p k e S.L D false X).cut 0}
      {X | (((S.T e).mask p k e S.L D false X).limitTo 1 m).cut 1 ≠ ((S.T e).mask p k e S.L D false X).cut 1}
    have b3 := h3 e D (d3 e)
    show P.real (U e) ≤ _
    linarith [(r 0 m).2, (r 1 m).2]
  calc _ ≤ P (U .bottom ∪ U .top) := by
        refine measure_mono_ae ?_
        filter_upwards [h2 D d2] with X hX hbad
        by_contra hn
        refine hbad ?_
        have hn' : ∀ e, X ∉ U e := fun e h => hn (by cases e; exacts [.inl h, .inr h])
        have lv : ∀ j ∈ ({0, 1} : Finset ℤ), S.levV D m (trk k p X) j = S.lev k p D true X j := fun j hj => by
          funext e
          show (((S.T e).visibleMask e S.L D (X.visible p k)).limitTo j m).cut j = ((S.T e).mask p k e S.L D true X).cut j
          rw [← mask_false]
          have u1 : ((S.T e).mask p k e S.L D true X).cut j = ((S.T e).mask p k e S.L D false X).cut j :=
            not_not.1 fun h => hn' e (.inr ⟨j, hj, h⟩)
          rw [u1]
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact not_not.1 fun h => hn' e (.inl (.inl h))
          · obtain rfl := Finset.mem_singleton.1 hj
            exact not_not.1 fun h => hn' e (.inl (.inr h))
        have l0 := lv 0 (by simp)
        have l1 := lv 1 (by simp)
        obtain ⟨C', hC', -⟩ := hX
        refine ⟨?_, ?_⟩
        · show S.pickAt D _ _ _ = S.pickAt D _ _ _
          rw [l0, l1]; rfl
        · show S.pickAt D (S.levV D m (trk k p X).back 0) (S.levV D m (trk k p X).back 1) (Sys.upd k p X).swap = _
          rw [levV_back S hsy D m _ (show (0 : ℤ) + 1 = 1 by norm_num), levV_back S hsy D m _ (show (1 : ℤ) + 0 = 1 by norm_num), l0, l1]
          exact pickAt_turn ⟨C', hC'⟩
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := (measure_union_le _ _).trans (add_le_add (hU _) (hU _))
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end IGBlueprint.Lib.N12_2Fin
