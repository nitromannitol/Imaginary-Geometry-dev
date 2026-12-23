import IGBlueprint.Lib.N40_2RepStaB

/-!
# Node 40.2, repaired form: the start of an aligned lift

`start_det`: let `b` be a good disk sample at the time `s ≤ 0` whose reduction is the field in the chart of the ray `e`. The
field in the chart at the time `0` fixes the integer of the aligned lifts, and this integer agrees with the integer of the
sample. So for every aligned lift the state and the disk field at the time `s` avoid `N`, and `F` reads the lift after `s`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N29_1 (cutExteriorField)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)

variable {p : Seed} {K : ℝ} {F : CircleWord → DiskField → Radial} {N : Set (St × DiskField)} {E : Set DiskField}
  {e : PlaneRay}

/-- The state of a ray at the time `s`. -/
def rayS (ρ s : ℝ) (e : PlaneRay) : St := ((e.absolute s).U, (e.absolute s).X, s, [], e.lifted ρ s)

/-- The start at the time `s` of the ray `e` with the field `g`. -/
def Starts (p : Seed) (F : CircleWord → DiskField → Radial) (N : Set (St × DiskField)) (s : ℝ) (e : PlaneRay)
    (g : PlaneField) : Prop :=
  (rayS p.ρ s e, e.inDisk p s g) ∉ N ∧ Held [(p.ρ, 1)] 0 (rayS p.ρ s e) e ∧
    crd (glued 0 e s (F (e.lifted p.ρ s) (e.inDisk p s g))) = crd e ∧
    ∀ t : ℝ≥0, (F (e.lifted p.ρ s) (e.inDisk p s g)).atCut (e.lifted p.ρ s) t = e.lifted p.ρ (s + t)

theorem gen_addIndex (he : e.generated) (i : ℤ) : (e.addIndex i).generated :=
  fun T => N26_1Fin.geometricTo_addIndex e i (he T)

theorem held_rayS (hp : p.good) (he : e.generated) (hn : RayNice e) (s : ℝ) : Held [(p.ρ, 1)] 0 (rayS p.ρ s e) e where
  gen := he
  nice := hn
  U t := congrArg e.U (min_comm s t)
  X t := congrArg e.X (min_comm s t)
  w := rfl
  v x hx := by
    have h : some (-e.V s, p.ρ, (1 : ℤ)) = some x := hx
    rw [← Option.some.inj h]
    show -(e.U s + e.X s) = -e.U s - e.X s
    ring
  ord := (N29_2.legal_lifted_of_generated he hp.2 s).1
  shp := rfl

/-- The turned inward path is the path of the lift. -/
theorem read_lift (he : e.generated) (ρ s : ℝ) {m i : ℤ} (h : (e.addIndex i).U s = -e.w s + m * fullTurn) :
    crd (glued 0 (e.addIndex i) s (turnA 1 (2 * π * (-m : ℤ)) (e.inward s))) = crd (e.addIndex i) ∧
      ∀ t : ℝ≥0, (turnA 1 (2 * π * (-m : ℤ)) (e.inward s)).atCut ((e.addIndex i).lifted ρ s) t =
        (e.addIndex i).lifted ρ (s + t) := by
  have h' : e.U s + i * fullTurn = -e.w s + m * fullTurn := h
  have hW (u : ℝ≥0) : (turnA 1 (2 * π * (-m : ℤ)) (e.inward s)).W u = -(e.addIndex i).U (s + u) := by
    show e.w s - (e.U (s + u) - e.U s) + 2 * π * ((-m : ℤ) : ℝ) = -(e.U (s + u) + i * fullTurn)
    unfold fullTurn at h' ⊢
    push_cast; linarith
  have hV (u : ℝ≥0) : (turnA 1 (2 * π * (-m : ℤ)) (e.inward s)).V 0 u = -(e.addIndex i).U (s + u) - e.X (s + u) := by
    rw [turnA_V one_pos, ← hW]
    show e.w s - (e.U (s + u) - e.U s) - e.X (s + u) + _ = e.w s - (e.U (s + u) - e.U s) + _ - _
    ring
  have hu {t : ℝ} (ht : ¬ t < s) : s + ((t - s).toNNReal : ℝ) = t := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 (not_lt.1 ht))]; ring
  constructor
  · refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (funext fun t => ?_))
    · show (if t < s then _ else -(turnA 1 _ (e.inward s)).W (t - s).toNNReal) = _
      split_ifs with ht
      · rfl
      · rw [hW, hu ht, neg_neg]; rfl
    · show (if t < s then _ else (turnA 1 _ (e.inward s)).W (t - s).toNNReal -
        (turnA 1 _ (e.inward s)).V 0 (t - s).toNNReal) = _
      split_ifs with ht
      · rfl
      · rw [hV, hW, hu ht, sub_sub_cancel]; rfl
    · show (if t < s then _ else value (e.inv s (pt ((turnA 1 _ (e.inward s)).tip (t - s).toNNReal)))) = _
      split_ifs with ht
      · rfl
      · rw [tip_turnA, (N24_5.step_of_generated he s _).2.1, hu ht]; rfl
  · intro t
    rw [atCut_reciprocal (ρ := ρ) rfl, hW, hV]
    show _ = CircleWord.reciprocal _ (-((e.addIndex i).U (s + t) + e.X (s + t))) ρ
    congr 1; ring

/-- The lift which belongs to the word of a good sample is aligned with the field of the sample. -/
theorem aligned_of_noise (hp : p.good) (he : e.generated) {s : ℝ} {v : ℝ≥0} (hv : s + v = 0) {k : ℤ}
    (hk : e.U s = -e.w s + k * fullTurn) {H : PlaneField} {b : DiskField}
    (hb : cutExteriorField p e s H = restrictField punctured b) (hd : e.inward s ∈ N21_3.Cset)
    (hE : noise p v (e.inward s, b) ∈ E) (hEg : ∀ (p : Seed), p.good → ∀ (U X : ℝ), X ∈ Icc 0 fullTurn → ∀ K : DiskField,
        K - regular dWin ((CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C) ∈ E →
        ∀ o : Opening, o.a = CircleWord.reciprocal (-U) (-(U+X)) p.ρ → o.valid → o.unforced →
        o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (restrictField punctured K))) :
    (e.addIndex (-k)).aligned p H := by
  have h1 := cut_rechart he p s v H hb (d := e.inward s) fun _ => rfl
  rw [hv] at h1
  have hc : wdV p.ρ v (e.inward s) =
      CircleWord.reciprocal (-(e.addIndex (-k)).U 0) (-((e.addIndex (-k)).U 0 + e.X 0)) p.ρ := by
    have e1 : (e.inward s).W v = -(e.addIndex (-k)).U 0 := by
      show e.w s - (e.U (s + v) - e.U s) = -(e.U 0 + ((-k : ℤ) : ℝ) * fullTurn)
      rw [hv]; push_cast; linarith
    have e2 : (e.inward s).V 0 v = -((e.addIndex (-k)).U 0 + e.X 0) := by
      have : (e.inward s).V 0 v = (e.inward s).W v - e.X (s + v) := rfl
      rw [this, e1, hv]; ring
    unfold wdV
    rw [radC_of_mem hd, e1, e2]
  have h2 : (e.inward s).rechart p.a p.σ p.b v b -
      regular dWin ((CircleWord.reciprocal (-(e.addIndex (-k)).U 0) (-((e.addIndex (-k)).U 0 + e.X 0)) p.ρ).harmonic
        p.q p.C) ∈ E := by
    have h3 := hE
    unfold noise at h3
    rwa [radC_of_mem hd, hc] at h3
  have hw : (CircleWord.reciprocal (-(e.addIndex (-k)).U 0) (-(e.addIndex (-k)).V 0) p.ρ).legal :=
    N29_2.legal_lifted_of_generated (gen_addIndex he (-k)) hp.2 0
  obtain ⟨hv', hu', -⟩ := N29_2.openingCodeIndex_spec hw
  refine ⟨⟨PlaneTurn.before _ _ p.ρ _ _ _, rfl, hv', hu'⟩, fun o ho hv hu => ?_⟩
  have h4 := hEg p hp _ (e.X 0) (N73_1Fin.mem_Icc_of_generated he 0) _ h2 o ho hv hu
  rw [← h1] at h4
  exact h4

theorem start_det (hp : p.good) (he : e.generated) (hn : ∀ i : ℤ, RayNice (e.addIndex i)) {s : ℝ} {v : ℝ≥0}
    (hv : s + v = 0) (hNf : ∀ y b, (y, b) ∉ N → Fills b)
    (hEg : ∀ (p : Seed), p.good → ∀ (U X : ℝ), X ∈ Icc 0 fullTurn → ∀ K : DiskField,
        K - regular dWin ((CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C) ∈ E →
        ∀ o : Opening, o.a = CircleWord.reciprocal (-U) (-(U+X)) p.ρ → o.valid → o.unforced →
        o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (restrictField punctured K)))
    {H : PlaneField} {b : DiskField} {m₀ : ℤ} (hb : cutExteriorField p e s H = shift (restrictField punctured b) (m₀ * p.r))
    (hg : (e.record p.ρ s, (e.inward s, b)) ∈ GoodS p F s v N E) (i l : ℤ)
    (ha : (e.addIndex i).aligned p (shift H (l * p.r))) : Starts p F N s (e.addIndex i) (shift H (l * p.r)) := by
  obtain ⟨hg1, hg2, hg3⟩ := hg
  have hU := (N20_0.continuous_of_generated he).1
  have hf := (N24_5Ray.atTip_of_generated he 0).1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, e.U s = -e.w s + k * fullTurn := by
    obtain ⟨n, hn⟩ := N22_1Fin.exists_turn (e.U s)
    exact ⟨n, by unfold PlaneRay.w; linarith⟩
  have hd : e.inward s ∈ N21_3.Cset := by
    have h1 := (hg2 0).2.1
    exact continuous_turnA_iff.1 h1
  have h1 : (e.addIndex (-k)).aligned p (shift H ((-m₀ : ℤ) * p.r)) := by
    refine aligned_of_noise hp he hv hk ?_ hd hg3 hEg
    rw [cut_shift he, hb, N25_2Pin.shift_shift]
    have : (m₀ : ℝ) * p.r + ((-m₀ : ℤ) : ℝ) * p.r = 0 := by push_cast; ring
    rw [this, N25_2Pin.shift_zero]
  have h2 : i = -k + (m₀ + l) := by
    refine N29_1.aligned_index_add hf (N21_2.seed_r_pos hp) h1 ?_
    rw [N25_2Pin.shift_shift]
    have : ((-m₀ : ℤ) : ℝ) * p.r + ((m₀ + l : ℤ) : ℝ) * p.r = l * p.r := by push_cast; ring
    rw [this]; exact ha
  set m := m₀ + l with hm
  have h3 : (e.addIndex i).U s = -e.w s + m * fullTurn := by
    show e.U s + (i : ℝ) * fullTurn = _
    rw [hk, h2]; push_cast; ring
  have h4 : stR p.ρ s m (e.record p.ρ s) = rayS p.ρ s (e.addIndex i) := stR_eq hU p.ρ s h3
  have h5 := hg1 m
  have h6 := eq_of_radEq (hg2 m)
  simp only at h5 h6
  rw [h4] at h5 h6
  have h7 : (e.addIndex i).inDisk p s (shift H (l * p.r)) = shift b (m * p.r) := by
    refine inDisk_eq (hNf _ _ h5) ?_
    show cutExteriorField p e s _ = _
    rw [cut_shift he, hb, N25_2Pin.shift_shift, restrict_shift']
    congr 1
    rw [hm]; push_cast; ring
  have h8 : F ((e.addIndex i).lifted p.ρ s) (shift b (m * p.r)) = turnA 1 (2 * π * (-m : ℤ)) (e.inward s) := h6
  unfold Starts
  rw [h7, h8]
  exact ⟨h5, held_rayS hp (gen_addIndex he i) (hn i) s, read_lift he p.ρ s h3⟩

end IGBlueprint.Lib.N40_2Rep
