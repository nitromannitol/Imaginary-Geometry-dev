import IGBlueprint.Lib.N78_MugTrm

/-!
# Node 78.1, `means_exist`: the words of the chambers have bounded cumulative weights

`chamberWord_cum_bound` (`IGBlueprint/QScratch/MeansFlowRoot.lean`, commit 8e0a8bb3a3db). A complete chamber has one of three words. In a chamber at the outer
edge the cumulative weights are those of that word off the edge, and on the edge they are read from `rightHeight` at a height of the edge between the two
ends `h₀`, `h₁` of the lifts of the held path, which are the same for all these chambers.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Real
open scoped Classical

namespace IGBlueprint.Lib.N78_Mxc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mpq IGBlueprint.Lib.N78_Mhd
open IGBlueprint.E3 (HeldPath ChamberWord)

variable {I : AnnularCut} {A B : Curve} {D : Chamber} {p : PairParameters}

/-- A bound for the three words of the complete chambers. -/
def wordBd (p : PairParameters) : ℝ := |p.left| + |p.right| + |p.swap.left| + |p.swap.right|

theorem cum_two (a b l r : ℝ) (s : Side) (ρ : ℝ) : |(⟨[(a, l)], [(b, r)]⟩ : Word).cum s ρ| ≤ |l| + |r| := by
  have h1 := abs_nonneg l; have h2 := abs_nonneg r
  rw [QWrap.cum_start]
  split_ifs <;> first | linarith | (rw [abs_zero]; linarith)

theorem word_bd (p : PairParameters) (second : Bool) (I : AnnularCut) (A : Curve) (D : Chamber) (s : Side) (r : ℝ) :
    |(I.word p second A D).cum s r| ≤ wordBd p := by
  have h1 := abs_nonneg p.left; have h2 := abs_nonneg p.right; have h3 := abs_nonneg p.swap.left; have h4 := abs_nonneg p.swap.right
  unfold AnnularCut.word wordBd
  dsimp only
  split_ifs
  · exact (cum_two 0 0 p.left p.right s r).trans (by linarith)
  · exact (cum_two _ _ p.right p.left s r).trans (by linarith)
  · exact (cum_two 0 0 p.swap.left p.swap.right s r).trans (by linarith)

/-- The outer datum is bounded. -/
theorem bank_bd (I : AnnularCut) : ∃ C, 0 ≤ C ∧ ∀ y, |I.rightBank.value y| ≤ C := by
  have key : ∀ (l : Marks) (x : ℝ), |(l.map fun m => if m.1 ≤ x then m.2 else 0).sum| ≤ (l.map fun m => |m.2|).sum := fun l x => by
    induction l with
    | nil => simp
    | cons m l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih)
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
  have h0 : 0 ≤ (I.outer.jumps.map fun m => |m.2|).sum := (abs_nonneg _).trans (key _ 0)
  refine ⟨_, h0, fun y => ?_⟩
  show |if y ∈ Ioo 0 fullTurn then I.outer.boundary.value (I.edgeAngle y) else 0| ≤ _
  split_ifs
  · exact key _ _
  · rw [abs_zero]; exact h0

/-- The heights of the outer edge are bounded between two ends. -/
theorem right_bd (p : PairParameters) (I : AnnularCut) (h₀ h₁ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ y ∈ Icc h₀ h₁, |I.rightHeight p y| ≤ C := by
  obtain ⟨C, hC, h⟩ := bank_bd I
  have ft : 0 < fullTurn := turn_pos
  set N : ℝ := (|h₀| + |h₁|) / fullTurn + 1 with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨C + N * |p.r|, by positivity, fun y hy => ?_⟩
  have hn : |((⌊y / fullTurn⌋ : ℤ) : ℝ)| ≤ N := by
    have a1 := Int.floor_le (y / fullTurn)
    have a2 := Int.lt_floor_add_one (y / fullTurn)
    have a3 : |y| ≤ |h₀| + |h₁| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le h₀, hy.1, abs_nonneg h₁]
      · linarith [le_abs_self h₁, hy.2, abs_nonneg h₀]
    have a4 : |y / fullTurn| ≤ (|h₀| + |h₁|) / fullTurn := by
      rw [abs_div, abs_of_pos ft]; exact div_le_div_of_nonneg_right a3 ft.le
    have a5 := abs_le.1 a4
    rw [abs_le]
    constructor <;> linarith [a5.1, a5.2]
  show |I.rightBank.value (y - fullTurn * (⌊y / fullTurn⌋ : ℤ)) - (⌊y / fullTurn⌋ : ℤ) * p.r| ≤ _
  refine (abs_sub _ _).trans (add_le_add (h _) ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)

/-- **The cumulative weights of a terminal word**, from a bound of the heights on the edge of the chamber. -/
theorem term_bd (hq : 0 < p.q) (hM : D.marked) (h0 : D.enter ∉ I.oneEdge) {s : Bool}
    (hup : ∀ x t : ℝ, D.chart (realPt x) ∈ I.oneEdge → 1 ≤ t → D.chart (realPt (t*x)) ∈ I.oneEdge) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y : ℝ, pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∈ closure D.U → |I.rightHeight p y| ≤ C) {w : Word}
    (h : I.terminalWord p s A D w) (σ : Side) (r : ℝ) :
    |w.cum σ r| ≤ wordBd p + ((C + |p.d| + |chi p.q| * (3 * π / 2)) / (π / Real.sqrt p.q) + 1) := by
  have c0 : 0 < π / Real.sqrt p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
  have hb0 : 0 ≤ wordBd p := by unfold wordBd; positivity
  have hE0 : 0 ≤ (C + |p.d| + |chi p.q| * (3 * π / 2)) / (π / Real.sqrt p.q) := by positivity
  rcases lt_or_ge r 0 with hr | hr
  · have : w.cum σ r = 0 := by
      unfold Word.cum
      exact Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => absurd ((abs_nonneg _).trans hi) (not_le.2 hr)
    rw [this, abs_zero]; linarith
  by_cases he : D.chart (realPt (σ.sign * r)) ∈ I.oneEdge
  swap
  · rw [h.2.1 σ r hr he]
    exact (word_bd p s I A D σ r).trans (by linarith)
  have r0 : 0 < r := by
    refine hr.lt_of_ne fun e => h0 ?_
    rw [← e, mul_zero] at he
    rwa [← N79_1Rul.chart_zero hM]
  have far : ∀ t, r ≤ t → ∃ y : ℝ, D.chart (realPt (σ.sign * t)) = pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) := fun t hle => by
    have h1 := hup _ (t / r) he ((one_le_div r0).2 hle)
    rw [show t / r * (σ.sign * r) = σ.sign * t by field_simp] at h1
    obtain ⟨z, hz, e⟩ := h1
    refine ⟨z.im, e.symm.trans (congrArg pt (Complex.ext (by simpa using hz) (by simp)))⟩
  choose! y hy using far
  have sg : ∀ {a b : ℝ}, σ.sign * a = σ.sign * b → a = b := fun {a b} e => by
    cases σ <;> simp only [Side.sign] at e <;> linarith
  have yinj : InjOn y (Ici r) := fun t ht u hu e => by
    have h1 : D.chart (realPt (σ.sign * t)) = D.chart (realPt (σ.sign * u)) := by rw [hy t ht, hy u hu, e]
    have h2 := N79_1Rul.chart_inj hM (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) h1
    exact sg (Complex.ofReal_injective (OnePoint.coe_injective h2))
  have cC : {u : ℝ | u - fullTurn * (⌊u / fullTurn⌋ : ℤ) ∈ I.rightBank.changes}.Countable := by
    refine ((countable_univ (α := ℤ)).biUnion fun n _ => (I.rightBank.changes.countable_toSet.image fun c => c + fullTurn * (n : ℝ))).mono fun u hu => ?_
    exact mem_iUnion₂.2 ⟨⌊u / fullTurn⌋, trivial, _, hu, by simp⟩
  have bad : ({t ∈ Ici r | y t - fullTurn * (⌊y t / fullTurn⌋ : ℤ) ∈ I.rightBank.changes} ∪
      (fun t => σ.sign * t) ⁻¹' (w.breaks : Finset ℝ)).Countable := by
    refine Countable.union ?_ ((w.breaks.countable_toSet).preimage fun _ _ e => sg e)
    exact MapsTo.countable_of_injOn (f := y) (fun t h => h.2) (yinj.mono fun t h => h.1) cC
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (N78_Mhg.cum_right w σ r)
  obtain ⟨t, htb, ht1⟩ := (bad.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (show r < δ from hδ))
  have e1 : w.cum σ t = w.cum σ r := hs ⟨ht1.1.le, ht1.2⟩
  have hb : σ.sign * t ∉ w.breaks := fun k => htb (Or.inr k)
  have hc : y t - fullTurn * (⌊y t / fullTurn⌋ : ℤ) ∉ I.rightBank.changes := fun k => htb (Or.inl ⟨ht1.1.le, k⟩)
  have k := h.2.2 _ hb _ (hy t ht1.1.le) hc
  have t0 : 0 < t := r0.trans ht1.1
  -- the height is bounded
  have hcl : pt ((I.modulus : ℂ) + (y t : ℂ) * Complex.I) ∈ closure D.U := by
    rw [← hy t ht1.1.le]; exact N79_1Rul.chart_image hM ⟨_, N9_8.realPt_mem_closure_half _, rfl⟩
  have hR := hC _ hcl
  have hpi := Real.pi_pos
  have k2 : |w.heights p.q (σ.sign * t)| ≤ C + |p.d| + |chi p.q| * (3 * π / 2) := by
    rw [k]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hR ?_)) ?_)
    · split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      split_ifs
      · rw [abs_of_pos (by positivity)]; linarith
      · rw [abs_neg, abs_of_pos (by positivity)]
  have k3 : |w.heights p.q (σ.sign * t)| = π / Real.sqrt p.q * |1 + w.cum σ t| := by
    rw [N78_2Mark.heights_eq_cum h.1.1 _ hb]
    cases σ
    · have a : Side.sign .left * t = -t := by simp [Side.sign]
      rw [a, ite_eq_left (by linarith), neg_neg, abs_mul, abs_neg, abs_of_pos c0]
    · have a : Side.sign .right * t = t := by simp [Side.sign]
      rw [a, ite_eq_right (by linarith), abs_mul, abs_of_pos c0]
  have k4 : |1 + w.cum σ t| ≤ (C + |p.d| + |chi p.q| * (3 * π / 2)) / (π / Real.sqrt p.q) := by
    rw [le_div_iff₀ c0, mul_comm, ← k3]; exact k2
  rw [← e1]
  have k5 : |w.cum σ t| ≤ |1 + w.cum σ t| + 1 := by
    have := abs_sub (1 + w.cum σ t) 1
    rwa [add_sub_cancel_left, abs_one] at this
  linarith

end IGBlueprint.Lib.N78_Mxc

namespace IGBlueprint.E3

open IGBlueprint.Lib IGBlueprint.Lib.N78_Mxc

/-- **The words of the chambers of one held path have bounded cumulative weights.** -/
theorem chamberWord_cum_bound (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) : ∃ M : ℝ, ∀ D ∈ I.disks A second, ∀ v : Word,
      ChamberWord p I A second D v → ∀ s r, |v.cum s r| ≤ M := by
  obtain ⟨B, o⟩ := hA
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := N78_Mpq.exists_fr I hI (N78_Mub.sep_of hI o) A B second o
  obtain ⟨C, hC0, hC⟩ := right_bd p I h₀ h₁
  have c0 : 0 < π / Real.sqrt p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hpi := Real.pi_pos
  have hE0 : 0 ≤ (C + |p.d| + |chi p.q| * (3 * π / 2)) / (π / Real.sqrt p.q) := by positivity
  refine ⟨wordBd p + ((C + |p.d| + |chi p.q| * (3 * π / 2)) / (π / Real.sqrt p.q) + 1), ?_⟩
  rintro D hD v (⟨-, rfl⟩ | ⟨h, ht, -⟩) s r
  · exact (word_bd p second I A D s r).trans (by linarith)
  · have lf := N78_Mto.last_facts hI o hD h
    obtain ⟨P, -⟩ := R.pocket D hD h
    refine term_bd hp.1.1 hD.2.1 ?_ lf.2.1 hC0 (fun y hy => hC y ?_) ht s r
    · exact (IGBlueprint.PassesProof.passes_at I hI (N78_Mub.sep_of hI o) A B second o _ hD.2.2.2.1).2
    · have := P.heights ((I.modulus : ℂ) + y * Complex.I) (by simp) hy
      simpa using this

end IGBlueprint.E3
