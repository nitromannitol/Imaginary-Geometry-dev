import IGBlueprint.Lib.N78_MzdTxt

/-!
# Node 78.1, `cx_mass`: the heights on the edge (`N78_Mzd.EdgeWordStepC joined`), the cut in three parts

On a witness let `m` be the two observed lines, `D₀` the last chamber, `φ` the coordinate of its chart in the lens. A point `t` of the edge has a height `y` on the edge of the strip and a disk angle
`I.edgeAngle y`. `ReadAt … t i k up`: next to this angle the boundary of the region runs along the line `i`, on the sheet `k` of its lift, forward (`up`) or backward.
* `ReadPart` (observation): off finitely many `t` there is such a run, and the terminal word has its height.
* `MovingPart` (lens): a run of the moving line has the sheet 0, and `φ` runs along `L` or `Cn` in the same direction.
* `HeldPart` (lens): a run of the held line is a run of `φ` along `Lh`, on the sheet `sheetL`, or `φ` is on the right wall (forward, sheet `sheetR`) or on the left wall (backward, sheet `sheetR + 1`).
`edgeWord_of`: the three parts give the text. The arithmetic of the sheets is `heights_table`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzc
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz IGBlueprint.Lib.N78_Mzd
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- The two observed lines. -/
abbrev two (e : Exp) (x : DirectedPair) (γ : Ray × Ray) : Curve × Curve := (line e x γ false, line e x γ true)

/-- Next to the angle `a` the boundary of the region runs along the line `i` at the times `τ`, on the sheet `k` of its lift. -/
def RunAt (e : Exp) (m : Curve × Curve) (i : Bool) (k : ℤ) (up : Bool) (a : ℝ) : Prop :=
  ∃ ε > 0, ∃ τ : ℝ → ℝ,
    (∀ b ∈ Ioo (a - ε) (a + ε), τ b ∈ Ico (0 : ℝ) 1 ∧ Datum.edgeLog e m b = Datum.lineLift e m i (τ b) + (k : ℂ) * (fullTurn : ℂ) * Complex.I) ∧
    if up then StrictMonoOn τ (Ioo (a - ε) (a + ε)) else StrictAntiOn τ (Ioo (a - ε) (a + ε))

/-- The same at the point `t` of the edge of the chamber `D₀`. -/
def ReadAt (e : Exp) (m : Curve × Curve) (I : AnnularCut) (D₀ : Chamber) (t : ℝ) (i : Bool) (k : ℤ) (up : Bool) : Prop :=
  ∃ y : ℝ, D₀.chart (realPt t) = pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∧ RunAt e m i k up (I.edgeAngle y)

/-- The value of a run: the left side of a line which goes up, the right side of a line which goes down. -/
def runVal (p : PairParameters) (i : Bool) (k : ℤ) (up : Bool) : ℝ := (if up then Datum.leftValue p else Datum.rightValue p) - Datum.colour p i - (k : ℝ) * p.r

/-- The sheet of the right wall if `j` is held. The left wall has the next one. -/
def sheetR (j : Bool) : ℤ := if j then -1 else 0

/-- The sheet of the held line `Lh` on the side `σ`. -/
def sheetL (j σ : Bool) : ℤ := if σ then 0 else if j then -1 else 1

/-! ### The frame -/

/-- `N78_Myz.OnCham` with the pair and the two rays of the trial. -/
def OnTrial (K : Cond) (p : PairParameters) (u : ℝ) (δ : Decor) (e : Exp) (D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (x : DirectedPair)
    (Cn : HField → Curve) (S : Stop) (R : HField → DirectedPair → Ray × Ray → Chamber → Word → SphereMap → Prop) : Prop :=
  OnWitC K p u δ e D j G x fun h x' γ =>
    let w := wOf e δ u D j x' γ
    let E := edgeOf (lensM e j x) (obs e δ x' γ)
    let r := recAt p e j x Cn S h
    GoesOn (zM e j x) (threeAt p e j x Cn h) → EdgeOK (zM e j x) (zH e j x) (threeAt p e j x Cn h) E →
    S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
      ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty → ∀ v, w.1.terminalWord p (!j) w.2 D₀ v →
        ∀ F, ChamberFits (lensM e j x) w.1 D₀ (recSet (zM e j x) (zH e j x) r) E r.2.finish F → R h x' γ D₀ v F

/-- `OnTrial` for almost every pair, with the quantifiers of the claims. -/
def OnTrials (K : Cond) (R : PairParameters → ℝ → Decor → Exp → ℝ → Bool → DirectedPair → (HField → Curve) →
    HField → DirectedPair → Ray × Ray → Chamber → Word → SphereMap → Prop) : Prop :=
  ForPairs fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn → ∀ S : Stop, S.good →
    OnTrial K p u δ e D j G x Cn S (R p u δ e D j x Cn)

/-! ### The three parts -/

/-- **Open** (observation, no lens). Off finitely many points of the edge there is a run of one of the two lines, and the terminal word has its height. -/
def ReadPart (K : Cond) : Prop := OnTrials K fun p u δ e D j _ _ _ x' γ D₀ v _ =>
  let I := (wOf e δ u D j x' γ).1
  ∃ E₀ : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E₀ → D₀.chart (realPt t) ∈ I.oneEdge → ∃ (i : Bool) (k : ℤ) (up : Bool), ReadAt e (two e x' γ) I D₀ t i k up ∧
    v.heights p.q t = runVal p i k up + Datum.colour p (!j) - chi p.q * (if 0 < t then π / 2 else -(3 * π / 2))

/-- **Open** (lens). A run of the moving line on the edge: it has the sheet 0, and it is a run along `L` or `Cn`. -/
def MovingPart (K : Cond) : Prop := OnTrials K fun p u δ e D j x Cn h x' γ D₀ _ F =>
  let I := (wOf e δ u D j x' γ).1
  let k₀ := threeAt p e j x Cn h
  let L := Ray.limitPath hWin (zM e j x) k₀.1
  let φ := localCoord F
  ∃ E₀ : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E₀ → D₀.chart (realPt t) ∈ I.oneEdge → ∀ (k : ℤ) (up : Bool), ReadAt e (two e x' γ) I D₀ t (!j) k up →
    k = 0 ∧ if up then FwdT φ L t ∨ FwdT φ k₀.2.1 t else BwdT φ L t ∨ BwdT φ k₀.2.1 t

/-- **Open** (lens). A run of the held line on the edge: along `Lh`, or on one of the two walls. -/
def HeldPart (K : Cond) : Prop := OnTrials K fun p u δ e D j x Cn h x' γ D₀ _ F =>
  let I := (wOf e δ u D j x' γ).1
  let Lh := Ray.limitPath hWin (zH e j x) (threeAt p e j x Cn h).2.2
  let φ := localCoord F
  ∃ E₀ : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E₀ → D₀.chart (realPt t) ∈ I.oneEdge → ∀ (k : ℤ) (up : Bool), ReadAt e (two e x' γ) I D₀ t j k up →
    (k = sheetL j (e.side j) ∧ if up then FwdT φ Lh t else BwdT φ Lh t) ∨
    (WallAt φ t ∧ 0 < (φ t).re ∧ k = sheetR j ∧ up = true) ∨
    (WallAt φ t ∧ (φ t).re < 0 ∧ k = sheetR j + 1 ∧ up = false)

/-! ### The arithmetic of the sheets -/

theorem moving_heights {p : PairParameters} (hp : p.good) (j : Bool) {x : ℝ} : (0 < x → (movingWord p j).heights p.q x = (if j then p.r - p.d else p.d) - lam p.q) ∧
    (x < 0 → (movingWord p j).heights p.q x = lam p.q - (if j then p.d else p.r - p.d)) := by
  have hl : lam p.q ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)).ne'
  have key : ∀ a b : ℝ, (0 < x → (Word.adjacent (a / lam p.q - 2) (b / lam p.q - 2)).heights p.q x = b - lam p.q) ∧
      (x < 0 → (Word.adjacent (a / lam p.q - 2) (b / lam p.q - 2)).heights p.q x = lam p.q - a) := fun a b => by
    have h1 : ∀ c : ℝ, lam p.q * (1 + (c / lam p.q - 2)) = c - lam p.q := fun c => by field_simp; ring
    constructor <;> intro hx
    · rw [Word.adjacent, N79_1Rul.one_heights, ite_eq_right (not_lt.2 hx.le), ite_eq_left hx.le]
      exact h1 b
    · rw [Word.adjacent, N79_1Rul.one_heights, ite_eq_left hx, ite_eq_left hx]
      show -lam p.q * (1 + (a / lam p.q - 2)) = _
      rw [neg_mul, h1]; ring
  cases j
  · exact key (p.r - p.d) p.d
  · have h := key (p.r - (p.r - p.d)) (p.r - p.d)
    rw [sub_sub_cancel] at h
    have e : movingWord p true = Word.adjacent (p.d / lam p.q - 2) ((p.r - p.d) / lam p.q - 2) := by
      show Word.adjacent ((p.r - (p.r - p.d)) / lam p.q - 2) _ = _
      rw [sub_sub_cancel]; rfl
    rw [e]; exact h

theorem chi_ne {p : PairParameters} (hp : p.good) : chi p.q ≠ 0 := by
  have h0 := Real.sqrt_pos.2 hp.1.1
  have h1 : Real.sqrt p.q < 2 := (Real.sqrt_lt' two_pos).2 (by have := hp.1.2; norm_num; exact this)
  have h2 : Real.sqrt p.q / 2 < 1 := by linarith
  have h3 : 1 < 2 / Real.sqrt p.q := (one_lt_div h0).2 h1
  exact (sub_pos.2 (h2.trans h3)).ne'

theorem turn_up (q : ℝ) {t : ℝ} (ht : t ≠ 0) : π * chi q / 2 - chi q * (if 0 < t then π / 2 else -(3 * π / 2)) = turnF q t := by
  unfold turnF
  rcases lt_or_gt_of_ne ht with h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]; ring
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]; ring

theorem turn_down (q : ℝ) {t : ℝ} (ht : t ≠ 0) : -(3 * π * chi q / 2) - chi q * (if 0 < t then π / 2 else -(3 * π / 2)) = turnB q t := by
  unfold turnB
  rcases lt_or_gt_of_ne ht with h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.le)]; ring
  · rw [ite_eq_left h, ite_eq_left h]; ring

/-- The value of a run at `t`, with the turn at the end of the chart. -/
theorem run_value (p : PairParameters) (i j : Bool) (k : ℤ) {t : ℝ} (ht : t ≠ 0) :
    (runVal p i k true + Datum.colour p (!j) - chi p.q * (if 0 < t then π / 2 else -(3 * π / 2)) =
      -lam p.q + turnF p.q t + (Datum.colour p (!j) - Datum.colour p i - k * p.r)) ∧
    (runVal p i k false + Datum.colour p (!j) - chi p.q * (if 0 < t then π / 2 else -(3 * π / 2)) =
      lam p.q + turnB p.q t + (Datum.colour p (!j) - Datum.colour p i - k * p.r)) := by
  rw [← turn_up p.q ht, ← turn_down p.q ht]
  constructor
  · show Datum.leftValue p - _ - _ + _ - _ = _
    unfold Datum.leftValue; ring
  · show Datum.rightValue p - _ - _ + _ - _ = _
    unfold Datum.rightValue; ring

/-- The angle of the held line and its sheet. -/
theorem turn_sheet {p : PairParameters} (hc : chi p.q ≠ 0) (j σ : Bool) :
    Datum.colour p (!j) - Datum.colour p j - (sheetL j σ : ℝ) * p.r = -(turn p j σ * chi p.q) := by
  cases j <;> cases σ <;> simp [Datum.colour, sheetL, turn, rayAngle] <;> field_simp <;> ring

/-- **The table** from the two kinds of runs. -/
theorem table_moving {p : PairParameters} (j σ : Bool) (zm zh : ℂ) (k₀ : Three) (φ : ℂ → ℂ) {t : ℝ} (h0 : t ≠ 0) (up : Bool)
    (hd : if up then FwdT φ (Ray.limitPath hWin zm k₀.1) t ∨ FwdT φ k₀.2.1 t else BwdT φ (Ray.limitPath hWin zm k₀.1) t ∨ BwdT φ k₀.2.1 t) :
    EdgeTabC p j σ zm zh k₀ φ t (runVal p (!j) 0 up + Datum.colour p (!j) - chi p.q * (if 0 < t then π / 2 else -(3 * π / 2))) := by
  have hv := run_value p (!j) j 0 h0
  rw [Int.cast_zero, zero_mul, sub_self, sub_zero, add_zero, add_zero] at hv
  cases up
  · exact .inr (.inl ⟨hd, hv.2⟩)
  · exact .inl ⟨hd, hv.1⟩

theorem table_held {p : PairParameters} (hp : p.good) (j σ : Bool) (zm zh : ℂ) (k₀ : Three) (φ : ℂ → ℂ) {t : ℝ} (h0 : t ≠ 0) (k : ℤ) (up : Bool)
    (h : (k = sheetL j σ ∧ if up then FwdT φ (Ray.limitPath hWin zh k₀.2.2) t else BwdT φ (Ray.limitPath hWin zh k₀.2.2) t) ∨
      (WallAt φ t ∧ 0 < (φ t).re ∧ k = sheetR j ∧ up = true) ∨ (WallAt φ t ∧ (φ t).re < 0 ∧ k = sheetR j + 1 ∧ up = false)) :
    EdgeTabC p j σ zm zh k₀ φ t (runVal p j k up + Datum.colour p (!j) - chi p.q * (if 0 < t then π / 2 else -(3 * π / 2))) := by
  have hv := run_value p j j k h0
  rcases h with ⟨hk, hd⟩ | ⟨hd, hx, hk, rfl⟩ | ⟨hd, hx, hk, rfl⟩
  · have e1 := turn_sheet (chi_ne hp) j σ
    rw [← hk] at e1
    cases up
    · exact .inr (.inr (.inr (.inl ⟨hd, by rw [hv.2, e1]; ring⟩)))
    · exact .inr (.inr (.inl ⟨hd, by rw [hv.1, e1]; ring⟩))
  · refine .inr (.inr (.inr (.inr (.inl ⟨hd, hx, ?_⟩))))
    rw [hv.1, (moving_heights hp j).1 hx, hk]
    cases j
    · show _ + (p.d - 0 - ((0 : ℤ) : ℝ) * p.r) = p.d - lam p.q + _
      push_cast; ring
    · show _ + (0 - p.d - ((-1 : ℤ) : ℝ) * p.r) = p.r - p.d - lam p.q + _
      push_cast; ring
  · refine .inr (.inr (.inr (.inr (.inr ⟨hd, hx, ?_⟩))))
    rw [hv.2, (moving_heights hp j).2 hx, hk]
    cases j
    · show _ + (p.d - 0 - ((0 + 1 : ℤ) : ℝ) * p.r) = lam p.q - (p.r - p.d) + _
      push_cast; ring
    · show _ + (0 - p.d - ((-1 + 1 : ℤ) : ℝ) * p.r) = lam p.q - p.d + _
      push_cast; ring

/-! ### The assembly -/

section Asm
attribute [local irreducible] edgeOf Curve.through Curve.firstTime FwdT BwdT WallAt ReadAt runVal EdgeTabC Datum.colour

theorem edgeWord_of {K : Cond} (h₁ : ReadPart K) (h₂ : MovingPart K) (h₃ : HeldPart K) : EdgeWordStepC K := by
  intro p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₁, c₁, o₁⟩ := h₁ p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₂, c₂, o₂⟩ := h₂ p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₃, c₃, o₃⟩ := h₃ p P hp hP u hu δ hm hf ht e D j
  refine ⟨G₁ ∩ (G₂ ∩ G₃), conull_inter c₁ (conull_inter c₂ c₃), ?_⟩
  filter_upwards [o₁, o₂, o₃] with x a₁ a₂ a₃ hs Cn hCn S hS
  filter_upwards [a₁ hs Cn hCn S hS, a₂ hs Cn hCn S hS, a₃ hs Cn hCn S hS] with h b₁ b₂ b₃
  intro hK x' γ hW w E r g₁ g₂ g₃ g₄ D₀ hD₀ hE v hv F hF
  obtain ⟨E₁, d₁⟩ := b₁ hK x' γ (witness_mono (fun _ h => h.1) hW) g₁ g₂ g₃ g₄ D₀ hD₀ hE v hv F hF
  obtain ⟨E₂, d₂⟩ := b₂ hK x' γ (witness_mono (fun _ h => h.2.1) hW) g₁ g₂ g₃ g₄ D₀ hD₀ hE v hv F hF
  obtain ⟨E₃, d₃⟩ := b₃ hK x' γ (witness_mono (fun _ h => h.2.2) hW) g₁ g₂ g₃ g₄ D₀ hD₀ hE v hv F hF
  refine ⟨E₁ ∪ (E₂ ∪ E₃), fun t h0 hn he => ?_⟩
  obtain ⟨n₁, n₂⟩ := not_or.1 (mt Finset.mem_union.2 hn)
  obtain ⟨n₂, n₃⟩ := not_or.1 (mt Finset.mem_union.2 n₂)
  obtain ⟨i, k, up, hr, hval⟩ := d₁ t h0 n₁ he
  rw [hval]
  by_cases hi : i = j
  · rw [hi] at hr ⊢
    exact table_held hp j _ _ _ _ _ h0 k up (d₃ t h0 n₃ he k up hr)
  · obtain rfl : i = !j := by cases i <;> cases j <;> first | rfl | exact absurd rfl hi
    obtain ⟨hk, hd⟩ := d₂ t h0 n₂ he k up hr
    rw [hk]
    exact table_moving j _ _ _ _ _ h0 up hd

end Asm

end IGBlueprint.Lib.N78_Mzc
