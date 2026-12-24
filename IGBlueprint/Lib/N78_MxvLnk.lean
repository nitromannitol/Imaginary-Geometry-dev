import IGBlueprint.Lib.N78_MxvPlc
import IGBlueprint.Lib.N78_MxvSam
import IGBlueprint.Lib.N78_TrlFin
import IGBlueprint.Lib.N78_MxfTxt

/-!
# Node 78.1, `WorldStep`: a trial in the words of the experiment

`Logs`: logarithms of the two seeds which lie in one lens of the held path. `logs_of_base`: on `Base` there are such logarithms. `logs_unique`: at most one pair.
`lines4 x γ`: the traversal and the two auxiliaries of a trial. **`link`**: for a pair with `Logs` and with the lenses of the two seeds, the law of `lines4`
under the rays of the trial is `expLines`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mxv
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mof (Hel measurable_pr)

attribute [-instance] IGBlueprint.curveTopology

variable {e : Exp} {j : Bool} {x : DirectedPair} {sm sh : ℂ}

/-- Logarithms of the two seeds in one lens of the held path `q`. -/
def Logs (e : Exp) (j : Bool) (q : Curve) (sm sh : ℂ) : Prop :=
  Complex.exp sm = e.seed (!j) ∧ Complex.exp sh = e.seed j ∧ Same q sm sh

/-- The two sides are different. -/
theorem near_not (h : e.side false ≠ e.side true) : near e j j = !near e j (!j) := by
  unfold near
  cases j <;> cases h1 : e.side false <;> cases h2 : e.side true <;> simp_all

theorem flag_side : flag j (near e j (!j)) = e.side (!j) := by
  unfold near flag
  cases j <;> cases e.side false <;> cases e.side true <;> simp

theorem flag_other (h : e.side false ≠ e.side true) : flag j (!near e j (!j)) = e.side j := by
  unfold near flag
  cases j <;> cases h1 : e.side false <;> cases h2 : e.side true <;> simp_all

theorem good_lifts (hG : SeedM.Good (sj j x)) :
    orderedLifts (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))) (pr x j, pr x (!j)) := hG

/-- The two logarithms are unique. -/
theorem logs_unique (hG : SeedM.Good (sj j x)) {sm' sh' : ℂ} (h : Logs e j (pr x j) sm sh) (h' : Logs e j (pr x j) sm' sh') : sm = sm' ∧ sh = sh' := by
  have hi := N78_Mlp.exp_inj (good_lifts hG)
  obtain ⟨h1, h2, l, a, b⟩ := h
  obtain ⟨h1', h2', l', a', b'⟩ := h'
  have key : ∀ {s : ℂ} {l : Lens}, gapLensProp (heldLift (pr x j)) s l → s ∈ (heldLift (pr x j)).gapRegion ((heldLift (pr x j)).translate 1) := fun {s l} g => by
    obtain ⟨q, -, hq⟩ := g.1.2.1
    have := g.2.2.1
    rw [hq] at this; exact connectedComponentIn_subset _ _ this
  exact ⟨hi (key a) (key a') (h1.trans h1'.symm), hi (key b) (key b') (h2.trans h2'.symm)⟩

/-- A seed is not 0 on `Base`. -/
theorem seed_ne {γ : Ray × Ray} (hB : Base e x γ) (i : Bool) : e.seed i ≠ 0 := by
  intro h0
  obtain ⟨-, c2, -⟩ := N78_Mxi.aux_open hB i
  have h1 : (aux e x γ i).run 0 = pt (e.seed i) := by
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
    exact (h7 i).2.2.2.2.1
  refine disjoint_left.1 c2 ⟨0, ⟨le_rfl, zero_lt_one⟩, h1⟩ (Or.inl ?_)
  rw [h0]
  have h2 : x.1 ∈ properCurves := hB.1
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, h2.1⟩

theorem exp_logSeed {i : Bool} (h : e.seed i ≠ 0) : Complex.exp (e.logSeed i) = e.seed i := by
  unfold Exp.logSeed
  rw [Complex.exp_add, Complex.exp_log h]
  have : Complex.exp ((e.2.2.2.1 i : ℝ) * (fullTurn : ℝ) * Complex.I) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨e.2.2.2.1 i, ?_⟩
    unfold fullTurn; push_cast; ring
  rw [this, mul_one]

/-- **On `Base` the two seeds have logarithms in one lens of the held path.** -/
theorem logs_of_base {p : PairParameters} (hp : p.good) {γ : Ray × Ray} (hB : Base e x γ) (hG : SeedM.Good (sj j x)) : ∃ sm sh, Logs e j (pr x j) sm sh := by
  have ho := good_lifts hG
  have hl := fun i => (hB.2.2.2.2.2.2.1 i).1
  obtain ⟨sm, e1, l1, -⟩ := place hp hB.2.2.1 ho (hl (!j))
  obtain ⟨sh, e2, l2, -⟩ := place hp hB.2.2.1 ho (hl j)
  rw [exp_logSeed (seed_ne hB _)] at e1 e2
  obtain ⟨-, l, g⟩ := gap_hel ho l1
  obtain ⟨-, l', g'⟩ := gap_hel ho l2
  have m1 : pt (e.seed (!j)) ∈ N78_SlnFin.phys l := ⟨_, ⟨sm, g.2.2.1, rfl⟩, by rw [e1]⟩
  have m2 : pt (e.seed (!!j)) ∈ N78_SlnFin.phys l' := ⟨_, ⟨sh, g'.2.2.1, rfl⟩, by rw [e2, Bool.not_not]⟩
  have hd := same_gap hB ho g.1 g'.1 m1 m2
  have hs : sh ∈ points l.dom := by rw [hd]; exact g'.2.2.1
  exact ⟨sm, sh, e1, e2, l, g, g.1, g.2.1, hs, (N77_1Fin.Lin.lift_ok (N77_2Fin.core_of_ordered ho) g.1).surj hs⟩

/-- **`SameLens` in the words of the logarithms.** -/
theorem logs_lens (hG : SeedM.Good (sj j x)) (h : Logs e j (pr x j) sm sh) :
    N78_Mxf.SameLens e j (pr x j) ∧ N78_Mxf.liftSeed (heldLift (pr x j)) (e.seed (!j)) = sm ∧ N78_Mxf.liftSeed (heldLift (pr x j)) (e.seed j) = sh := by
  have ho := good_lifts hG
  have hi := N78_Mlp.exp_inj ho
  obtain ⟨h1, h2, hS⟩ := h
  obtain ⟨a1, a2, a3⟩ := (same_iff ho).1 hS
  have key : ∀ {s z : ℂ}, Complex.exp s = z → pr x j ∈ Hel s → N78_Mxf.liftSeed (heldLift (pr x j)) z = s := fun {s z} hs hH => by
    have h3 := Classical.epsilon_spec (p := fun s => Complex.exp s = z ∧ ∃ l, gapLensProp (heldLift (pr x j)) s l) ⟨s, hs, hH⟩
    have hg : ∀ {s : ℂ}, (∃ l, gapLensProp (heldLift (pr x j)) s l) → s ∈ (heldLift (pr x j)).gapRegion ((heldLift (pr x j)).translate 1) := fun {s} ⟨l, g⟩ => by
      obtain ⟨q, -, hq⟩ := g.1.2.1
      have := g.2.2.1
      rw [hq] at this; exact connectedComponentIn_subset _ _ this
    exact hi (hg h3.2) (hg hH) (h3.1.trans hs.symm)
  have k1 := key h1 a1
  have k2 := key h2 a2
  refine ⟨⟨⟨sm, h1, a1⟩, ⟨sh, h2, a2⟩, ?_⟩, k1, k2⟩
  unfold N78_Mxf.lensAtSeed
  rw [k1, k2]; exact a3

/-- The traversal and the two auxiliaries of a trial. -/
def lines4 (e : Exp) (j : Bool) (sm sh : ℂ) (x : DirectedPair) (γ : Ray × Ray) : Four :=
  (trv sm (sj j x), aux e x γ (!j), aux e x γ j, trv sh (sj j x))

/-- The two rays, the moving one first. -/
theorem turn_rays (μ : Bool → Measure Ray) [∀ i, SFinite (μ i)] (A : Set (Ray × Ray)) :
    ((μ false).prod (μ true)) {γ | (rayOf γ (!j), rayOf γ j) ∈ A} = ((μ (!j)).prod (μ j)) A := by
  cases j
  · have h := (MeasurableEquiv.prodComm (α := Ray) (β := Ray)).map_apply (μ := (μ false).prod (μ true)) A
    have h1 : ((μ false).prod (μ true)).map (MeasurableEquiv.prodComm (α := Ray) (β := Ray)) = (μ true).prod (μ false) := Measure.prod_swap
    rw [h1] at h
    exact h.symm
  · rfl

/-- Two maps of the plane which agree on the closed half plane. -/
theorem map_plane {c : Curve} (hc : c.trace ⊆ closure half) {f g : ℂ → ℂ} (h : ∀ z ∈ closure H, f z = g z) : c.map (atInfinity f) = c.map (atInfinity g) := by
  refine N78_Mof.map_congr' fun w hw => ?_
  have hw := hc hw
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (f z) = pt (g z)
    rw [h z (N29_7Fin.mem_clH.2 ((N11_1FinFin.mem_shut).1 hw))]

/-- **The law of the lines of a trial.** -/
theorem link {p : PairParameters} (hp : p.good) (h0 : SeedM.Good x) (hG : SeedM.Good (sj j x)) (hs : e.side false ≠ e.side true)
    (hz : ∀ i, e.seed i ≠ 0) (hl : ∀ i, ∃ l, lensProp e x i l) (hL : Logs e j (pr x j) sm sh) (B : Set Four) :
    ((auxLaw p e x false).prod (auxLaw p e x true)) {γ | lines4 e j sm sh x γ ∈ B} = expLines p j (near e j (!j)) sm sh B x := by
  have ho := good_lifts hG
  have hi := N78_Mlp.exp_inj ho
  obtain ⟨s₁, e1, l1, u1, v1, p1, q1⟩ := place hp h0 ho (hl (!j))
  obtain ⟨s₂, e2, l2, u2, v2, p2, q2⟩ := place hp h0 ho (hl j)
  rw [exp_logSeed (hz _)] at e1 e2
  obtain ⟨a1, a2, a3⟩ := (same_iff ho).1 hL.2.2
  have hg : ∀ {s : ℂ}, (∃ l, gapLensProp (heldLift (pr x j)) s l) → s ∈ (heldLift (pr x j)).gapRegion ((heldLift (pr x j)).translate 1) := fun {s} ⟨l, g⟩ => by
    obtain ⟨q, -, hq⟩ := g.1.2.1
    have := g.2.2.1
    rw [hq] at this; exact connectedComponentIn_subset _ _ this
  obtain rfl : s₁ = sm := hi (gap_hel ho l1).1 (hg a1) (e1.trans hL.1.symm)
  obtain rfl : s₂ = sh := hi (gap_hel ho l2).1 (hg a2) (e2.trans hL.2.1.symm)
  rw [near_not hs] at l2 u2 p2
  have pr1 : ∀ i, IsProbabilityMeasure (auxLaw p e x i) := fun i => by
    unfold auxLaw; rw [ite_eq_left ⟨hl i, (N78_Bon.flow_both hp (hl i)).1⟩]; exact (N78_Bon.flow_both hp (hl i)).1
  unfold expLines
  dsimp only
  rw [ite_eq_left ⟨l1, l2⟩, u1, u2, flag_side, flag_other hs, ← q1, ← q2]
  have t1 : ∀ i, chartSeed e x i ∈ H → auxLaw p e x i = sideRayLaw p (e.side i) i (chartSeed e x i) →
      ∀ᵐ γ ∂auxLaw p e x i, (Ray.limitPath hWin (chartSeed e x i) γ).trace ⊆ closure half := fun i hu hq => by
    rw [hq]; exact (N78_Mof.ae_gd hp _ _ hu).mono fun γ h => h.1
  have t2 := (Measure.quasiMeasurePreserving_fst (μ := auxLaw p e x (!j)) (ν := auxLaw p e x j)).ae (t1 (!j) v1 q1)
  have t3 := (Measure.quasiMeasurePreserving_snd (μ := auxLaw p e x (!j)) (ν := auxLaw p e x j)).ae (t1 j v2 q2)
  have h4 := turn_rays (j := j) (fun i => auxLaw p e x i) {γ : Ray × Ray | (trv s₁ (sj j x),
    auxPath e x (!j) γ.1, auxPath e x j γ.2, trv s₂ (sj j x)) ∈ B}
  refine h4.trans (measure_congr ?_)
  filter_upwards [t2, t3] with γ c1 c2
  refine propext ?_
  show (_, auxPath e x (!j) γ.1, auxPath e x j γ.2, _) ∈ B ↔ (_, _, _, _) ∈ B
  unfold auxPath
  rw [map_plane c1 p1, map_plane c2 p2]
  exact Iff.rfl

end IGBlueprint.Lib.N78_Mxv
