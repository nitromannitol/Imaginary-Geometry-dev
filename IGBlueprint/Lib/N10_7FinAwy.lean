import IGBlueprint.Lib.N10_7FinJnt
import IGBlueprint.Lib.N7_3FinFld

/-!
# Node 10.7: the first piece away from the tested end and its fresh sample

`away_leg`: when the bank is high from the first mark on, the first piece is coupled with a sample of the
chordal law with one force on each side at the origin, which is independent of the past, such that both
have the same part up to the first exit from a ball and do not come low after it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht Near' near_iff measurableSet_near)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (bk fill_bk)
open IGBlueprint.Lib.N8_2Fin (outB isClosed_outB)
open IGBlueprint.Lib.N8_4Fin (pw_side pw_cum pw_ready)
open IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N6_1 (massTot absMass)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- A family of passes with fresh fields, read in outer charts, with finitely many lists of weights. -/
structure Fam (k : ℝ) (s : Side) (B : ℝ) (G : Set (List ℝ)) (N₀ : ℕ) {Ω X₀ Z : Type} [MeasurableSpace Ω]
    [MeasurableSpace X₀] [MeasurableSpace Z] (P : Measure Ω) (prior : Ω → X₀) (F : Ω → Pass)
    (e : X₀ → Z) (φ : Z → BankMap) : Prop where
  fresh : Pass.fresh P k prior F
  hk : ∀ ω, (F ω).k = k
  hs : ∀ ω, (F ω).side = s
  he : Measurable e
  hφ : Measurable φ
  good : ∀ᵐ ω ∂P, Regular (F ω) ∧ (F ω).data.valid ∧ (∀ t, 0 ≤ t → (F ω).data.val t ≤ B) ∧
    Cht (fillChart (φ (e (prior ω)))) ∧
    ∀ m ≤ N₀, ((F ω).cursor m).done = false → ∀ σ, wts ((F ω).cursor m).w σ ∈ G

/-- The word with one force on each side at the origin. -/
def v0 (k : ℝ) (s : Side) (β : ℝ) : Word := passWord k s (Wall.constant β)

theorem const_valid (β : ℝ) : (Wall.constant β).valid := by
  rw [N7_3Fin.valid_iff]; exact ⟨List.Pairwise.nil, fun m hm => absurd hm List.not_mem_nil⟩

theorem v0_eq (k : ℝ) (s : Side) (β : ℝ) :
    v0 k s β = .two (s.select (-2 + β) (avoid k)) (s.select (avoid k) (-2 + β)) 0 0 := by
  cases s <;> simp [v0, passWord, Wall.constant, Wall.change, Wall.marks, Word.two, Side.select]

/-- The sample and the piece have the same first part and do not come low after it. -/
def OutGood (p : Pass) (Φ : SphereMap) (b : ℝ) (c : Curve) : Prop :=
  c.Simple ∧ c.trace ⊆ closure half ∧ ∃ ρ, 0 < ρ ∧ (pth p 0).through (outB ρ) = c.through (outB ρ) ∧
    pth p 0 ∉ Esc Φ ρ b ∧ c ∉ Esc Φ ρ b

theorem absMass_wts (w : Word) (s : Side) : absMass (w.atSide s) = ((wts w s).map fun x => |x|).sum := by
  unfold absMass wts
  rw [← List.sum_ofFn, List.map_map]
  congr 1
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp

theorem massTot_sides (w v : Word) (s : Side) : massTot w v =
    absMass (w.atSide s) + absMass (w.atSide s.opp) + (absMass (v.atSide s) + absMass (v.atSide s.opp)) := by
  cases s
  · show _ = absMass w.left + absMass w.right + (absMass v.left + absMass v.right)
    unfold massTot; ring
  · show _ = absMass w.right + absMass w.left + (absMass v.right + absMass v.left)
    unfold massTot; ring

theorem sum_bound {G : Set (List ℝ)} (hG : G.Finite) :
    ∃ M, 0 ≤ M ∧ ∀ l ∈ G, (l.map fun x => |x|).sum ≤ M := by
  obtain ⟨M, hM⟩ := (hG.image fun l : List ℝ => (l.map fun x => |x|).sum).bddAbove
  exact ⟨max M 0, le_max_right _ _, fun l hl => (hM (mem_image_of_mem _ hl)).trans (le_max_left _ _)⟩

theorem cum_abs (w : Word) (s : Side) (r : ℝ) : |w.cum s r| ≤ ((wts w s).map fun x => |x|).sum := by
  rw [N14_1.cum_list']
  unfold wts
  rw [List.map_map]
  generalize w.atSide s = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs
    · exact le_rfl
    · simp

theorem cursor_zero (p : Pass) : p.cursor 0 = Cursor.beginPass p.k p.side p.data p.field := rfl

/-- The forward sums of the first word. -/
theorem zero_cum {p : Pass} (hu : p.data.valid) {X r : ℝ} (hr : 0 ≤ r) (hrX : r < X)
    (hX : ∀ m ∈ (p.cursor 0).w.sites p.side, 0 < p.side.sign * m → X ≤ p.side.sign * m) :
    (p.cursor 0).w.cum p.side r = -2 + p.data.bottom ∧
      (p.cursor 0).w.cum p.side.opp r = avoid p.k := by
  have h := pw_cum (k := p.k) p.side hu hr
  refine ⟨h.1.trans ?_, h.2⟩
  rw [val_before fun i hi => ?_]
  have hi0 := ((N7_3Fin.valid_iff _).1 hu).2 i hi
  have h1 : p.side.sign * i.1 ∈ (p.cursor 0).w.sites p.side := by
    refine ⟨i.2, ?_⟩
    show _ ∈ (passWord p.k p.side p.data).atSide p.side
    rw [(pw_side p.side hu).1]
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, hi, rfl⟩)
  have h2 := hX _ h1 (by rw [sgn]; exact hi0)
  rw [sgn] at h2
  exact hrX.trans_le h2

theorem measurable_agate {X₀ Z : Type} [MeasurableSpace X₀] [MeasurableSpace Z] {e : X₀ → Z}
    (he : Measurable e) {φ : Z → BankMap} (hφ : Measurable φ) (s : Side) (L r b : ℝ) :
    MeasurableSet {z : Ob X₀ | AGate s L r (fillChart (φ (e z.1))) z.2.2 b} := by
  have h1 : MeasurableSet {z : Ob X₀ | ∀ p ∈ z.2.2.atSide s, 0 < s.sign * p.1 →
      40 * Real.exp L * b ≤ s.sign * p.1} := by
    have h2 := measurableSet_forall_mem (measurable_atSide s)
      (P := {p | 0 < s.sign * p.2.1 → 40 * Real.exp L * b ≤ s.sign * p.2.1}) (by
        have hm : Measurable fun p : Word × (ℝ × ℝ) => s.sign * p.2.1 :=
          measurable_const.mul (measurable_fst.comp measurable_snd)
        exact (measurableSet_lt measurable_const hm).imp (measurableSet_le measurable_const hm))
    exact (measurable_snd.comp measurable_snd) h2
  have h3 : MeasurableSet {z : Ob X₀ | ∀ q : ℚ, Real.exp (-(L + 1)) * b ≤ q →
      fillChart (φ (e z.1)) (realPt (s.sign * q)) ∉ lowC r} := by
    simp_rw [ofPred_forall]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
    have h4 : Measurable fun z : Ob X₀ => fillChart (φ (e z.1)) (realPt (s.sign * q)) :=
      measurable_fillChart.comp ((hφ.comp (he.comp measurable_fst)).prodMk measurable_const)
    exact (h4 (isClosed_lowC r).measurableSet).compl
  refine (h1.inter h3).congr ?_
  ext z
  refine and_congr ⟨fun h m ⟨b, hb⟩ => h (m, b) hb, fun h p hp => h p.1 ⟨p.2, hp⟩⟩ Iff.rfl

theorem sites_finite (w : Word) (s : Side) : (w.sites s).Finite :=
  ((w.atSide s).map Prod.fst).toFinset.finite_toSet.subset fun m ⟨b, hb⟩ =>
    Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map.2 ⟨(m, b), hb, rfl⟩))

/-- The scale of a pass that is high from the first mark on. -/
theorem agate_pass {p : Pass} {Φ : SphereMap} (hu : p.data.valid) (hΦ : Cht Φ) {r L : ℝ} (hr : 0 < r)
    (hL : 0 ≤ L) (h1 : FarHigh p Φ r) (h2 : BankMono p.side Φ r) :
    ∃ n, AGate p.side L (Real.exp (-dep L) * r) Φ (p.cursor 0).w (bs n) := by
  refine agate_exists hΦ hr hL (fun m hm hm0 x hx => ?_) h1.1 h2 (sites_finite _ _)
  obtain ⟨i, hi, rfl⟩ := first_marks hu hm hm0
  rw [sgn] at hx
  exact h1.2 i hi x hx

/-- The first piece does not come low after it leaves the ball of an admissible scale. -/
theorem agate_esc {k : ℝ} (hk : ordinary k) {β BB : ℝ} (hβ : 0 < β) (hBB : 0 ≤ BB) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ {w : Word} {s : Side} {Φ : SphereMap} {b r L : ℝ}, w.ready →
      (∀ z, 0 ≤ z → w.cum s.opp z = avoid k) → (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ BB) →
      (∀ z, 0 ≤ z → z < 40 * Real.exp L * b → w.cum s z = -2 + β) →
      (∀ m ∈ w.sites s, 0 < s.sign * m → 40 * Real.exp L * b ≤ s.sign * m) → 0 < b → Cht Φ → 0 < r → 0 ≤ L →
      (∀ q : ℚ, Real.exp (-(L + 1)) * b ≤ q → Φ (realPt (s.sign * q)) ∉ lowC r) →
      chordal k w (Esc Φ b (Real.exp (-L) * (Real.exp (-1) * r))) ≤ ENNReal.ofReal (K * Real.exp (-c * L)) := by
  obtain ⟨K, c, hK, hc, h⟩ := esc_le hk (r₀ := -2 + β) (by linarith) hBB
  refine ⟨K, c, hK, hc, ?_⟩
  intro w s Φ b r L hw hopp hB hin hmk hb hΦ hr hL hq
  obtain ⟨g1, g2⟩ := rat_high hΦ hr hq
  refine h hw (fun z hz => (hopp z hz).ge) hB (fun z hz => (hin z hz.1 hz.2).ge) hmk hb ?_ hΦ
    (by positivity) hL (fun x hx => g1 x ?_) g2
  · have := Real.one_le_exp hL
    nlinarith
  · refine le_trans (le_of_eq ?_) hx
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring

end IGBlueprint.Lib.N10_7Fin
