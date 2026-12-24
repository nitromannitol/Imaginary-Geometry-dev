import IGBlueprint.Lib.N79_1FedSid
import IGBlueprint.Lib.N79_1FedSnd
import IGBlueprint.Lib.N79_1ForceTip

/-!
# Second line of node 79.1: the good radial paths of `foreWord`

`foreWord`: the word of the other group. `Rs p I r`: what is used of a path of this word. `ae_rs`: almost every path is good.
`arc_one` to `arc_four`, `no_low`, `no_high`: a real point of the cover at the time `s` which is not read into the earlier path lies, at the start, on the same arc between the
driver, the tip and the turn of the driver. `edge_two`: the data of the inner edge, plus `p.d`, on the four arcs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

/-- the word of the second line: it starts at the force point, and the tip of the stub is a force point of weight 2 -/
def foreWord (p : PairParameters) (I : AnnularCut) : CircleWord :=
  IGBlueprint.Lib.N79_1F.forceWord ((refRay I).w I.time) (refForce I) p.right p.left

end IGBlueprint.QLines

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)

variable {p : PairParameters} {I : AnnularCut} {r : Radial} {s : ℝ≥0} {β : ℝ}

/-- What is used of a path of the word `foreWord`. -/
structure Rs (p : PairParameters) (I : AnnularCut) (r : Radial) : Prop where
  gp : Gp p.q (0/Real.sqrt p.q) (foreWord p I) r
  gen : AllGen r.W
  zero : r.W 0 = refForce I
  low : ForceEq r.W fun t => r.V 0 t - r.W t
  mid : ForceEq r.W fun t => r.V 1 t - r.W t
  high : ForceEq r.W fun t => r.V 2 t + 2 * π - r.W t
  m0 : r.V 0 0 = refForce I
  m1 : r.V 1 0 = (refRay I).w I.time
  m2 : r.V 2 0 = refForce I
  cont : Continuous (radialCoverTip r.W)
  inj : Function.Injective (radialCoverTip r.W)
  exp : ∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t
  leg : ∀ s, (r.atCut (foreWord p I) s).legal

theorem cut_word (p : PairParameters) (I : AnnularCut) (r : Radial) (s : ℝ≥0) :
    r.atCut (foreWord p I) s = ⟨r.W s, [(r.V 0 s, p.right, 0), (r.V 1 s, 2, 0), (r.V 2 s, p.left, 1)]⟩ := rfl

theorem gap_mem' (hI : I.marked) (hs : I.separated) (ht : TipRead I) : (refRay I).w I.time - refForce I ∈ Ioo 0 (2 * π) := by
  have h := (ref_force_mem hI ht).2 hs
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem fore_ends (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) : N79_1S.Ends (foreWord p I) := by
  obtain ⟨h1, h2⟩ := N79_1FedSnd.weights_gt p hp
  exact N79_1F.forceWord_ends h1 h2 (Ioo_subset_Icc_self (gap_mem' hI hs ht))

theorem fore_legal (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) : (foreWord p I).legal := (fore_ends hp hI hs ht).legal

theorem ae_path (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) :
    ∀ᵐ r ∂radial p.q (0/Real.sqrt p.q) (foreWord p I), Rs p I r := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls (fore_legal hp hI hs ht)
  obtain ⟨g1, g2⟩ := N79_1FedSnd.weights_gt p hp
  have h2 := N79_1F.ae_forceWord hp.1 g1 g2 (Ioo_subset_Icc_self (gap_mem' hI hs ht))
  have h2' : ∀ᵐ r ∂radial p.q (0/Real.sqrt p.q) (foreWord p I), AllGen r.W ∧ Continuous (radialCoverTip r.W) ∧
      Function.Injective (radialCoverTip r.W) ∧ (∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = refForce I := by rw [zero_div]; exact h2
  filter_upwards [ae_rg (μ := 0/Real.sqrt p.q) hp.1.1 hε hcl, h2'] with r a1 a2
  obtain ⟨B, -, -, hrun, hWB⟩ := a1.good.run
  have f : ∀ i : (foreWord p I).Idx, ForceEq r.W (r.gap (foreWord p I) i) := fun i => N47_2Fin.run_force hrun hWB i
  have f0 : r.gap (foreWord p I) (0 : Fin 3) = fun t => r.V 0 t - r.W t := by
    funext t; show r.V 0 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = _; push_cast; ring
  have f1 : r.gap (foreWord p I) (1 : Fin 3) = fun t => r.V 1 t - r.W t := by
    funext t; show r.V 1 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = _; push_cast; ring
  have f2 : r.gap (foreWord p I) (2 : Fin 3) = fun t => r.V 2 t + 2 * π - r.W t := by
    funext t; show r.V 2 t + 2 * π * ((1 : ℤ) : ℝ) - r.W t = _; push_cast; ring
  have hst := a1.start
  rw [cut_word] at hst
  have hd := congrArg CircleWord.data hst
  simp only [foreWord, N79_1F.forceWord, List.cons.injEq, Prod.mk.injEq] at hd
  exact ⟨a1.gp, a2.1, a2.2.2.2.2.2, f0 ▸ f (0 : Fin 3), f1 ▸ f (1 : Fin 3), f2 ▸ f (2 : Fin 3), hd.1.1, hd.2.1.1, hd.2.2.1.1,
    a2.2.1, a2.2.2.1, a2.2.2.2.1, fun s => legal_of_cls hε (a1.good.cut s)⟩

/-- **Almost every path of the disk kernel is good.** -/
theorem ae_rs (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {C : ℝ} {L : CircleWord → Measure DiskPair} (hL : DiskKernels p.q 0 C L) :
    ∀ᵐ y ∂L (foreWord p I), Rs p I y.1 :=
  ae_of_ae_map measurable_fst.aemeasurable (by
    rw [(hL.2 _ (fore_legal hp hI hs ht).1).1.1]; exact ae_path hp hI hs ht)

/-! ### The arcs -/

theorem deck_real (hA : AllGen r.W) (β : ℝ) (n : ℤ) :
    radialCoverInv r.W s ((β + n * (2 * π) : ℝ) : ℂ) = radialCoverInv r.W s β + n * (2 * π) := by
  have h := deck_at hA s (β : ℂ) n
  push_cast at h ⊢
  exact h

theorem off_turn (hA : AllGen r.W) (hb : OffT r s (radialCoverInv r.W s β)) (n : ℤ) :
    OffT r s (radialCoverInv r.W s ((β + n * (2 * π) : ℝ) : ℂ)) := by
  intro u hu k e
  rw [deck_real hA] at e
  exact hb u hu (k - n) (by push_cast; linear_combination e)

variable (h : Rs p I r) (hb : OffT r s (radialCoverInv r.W s β))
include h hb

omit h in
theorem not_tip {t : ℝ≥0} (ht : t ≤ s) (e : radialCoverTip r.W t = radialCoverInv r.W s β) : False := hb t ht 0 (by simpa using e.symm)

theorem not_start (e : ((refForce I : ℝ) : ℂ) = radialCoverInv r.W s β) : False := by
  refine not_tip hb (t := 0) zero_le ?_
  rw [← e, ← h.zero]
  unfold radialCoverTip
  exact N23_1.radialCoverInv_zero h.gen.cont (h.gen.gen0 0) (by simp)

theorem no_low (h1 : r.W s ≤ β) (h2 : β ≤ r.V 0 s) : False := by
  rcases N80_3Fin.Loc.arc_left h.gen h.low s β ⟨h1, by linarith⟩ with ⟨u, hu, e⟩ | ⟨y, hy, e⟩
  · exact not_tip hb hu.2 e
  · simp only [h.zero, h.m0] at hy
    have : y = refForce I := le_antisymm (by linarith [hy.2]) hy.1
    exact not_start h hb (this ▸ e)

theorem no_high (h1 : r.V 2 s ≤ β) (h2 : β ≤ r.W s) : False := by
  rcases N80_3Fin.Loc.arc_right h.gen h.high s β ⟨by linarith, h2⟩ with ⟨u, hu, e⟩ | ⟨y, hy, e⟩
  · exact not_tip hb hu.2 e
  · simp only [h.zero, h.m2] at hy
    have : y = refForce I := le_antisymm hy.2 (by linarith [hy.1])
    exact not_start h hb (this ▸ e)

theorem arc_one (h1 : r.W s ≤ β) (h2 : β ≤ r.V 1 s) : ∃ b : ℝ, radialCoverInv r.W s β = b ∧ b ∈ Icc (refForce I) ((refRay I).w I.time) := by
  rcases N80_3Fin.Loc.arc_left h.gen h.mid s β ⟨h1, by linarith⟩ with ⟨u, hu, e⟩ | ⟨y, hy, e⟩
  · exact (not_tip hb hu.2 e).elim
  · simp only [h.zero, h.m1] at hy
    exact ⟨y, e.symm, hy.1, by linarith [hy.2]⟩

theorem arc_two (h1 : r.V 1 s - 2 * π ≤ β) (h2 : β ≤ r.W s) :
    ∃ b : ℝ, radialCoverInv r.W s β = b ∧ b ∈ Icc ((refRay I).w I.time - 2 * π) (refForce I) := by
  rcases N80_3Fin.Loc.arc_right h.gen h.mid s β ⟨by linarith, h2⟩ with ⟨u, hu, e⟩ | ⟨y, hy, e⟩
  · exact (not_tip hb hu.2 e).elim
  · simp only [h.zero, h.m1] at hy
    exact ⟨y, e.symm, by linarith [hy.1], hy.2⟩

theorem arc_three (h1 : r.V 1 s ≤ β) (h2 : β ≤ r.W s + 2 * π) :
    ∃ b : ℝ, radialCoverInv r.W s β = b ∧ b ∈ Icc ((refRay I).w I.time) (refForce I + 2 * π) := by
  obtain ⟨b, e, hb1, hb2⟩ := arc_two h (off_turn h.gen hb (-1)) (by push_cast; linarith) (by push_cast; linarith)
  rw [deck_real h.gen] at e
  exact ⟨b + 2 * π, by push_cast at e ⊢; linear_combination e, by linarith, by linarith⟩

theorem arc_four (h1 : r.W s - 2 * π ≤ β) (h2 : β ≤ r.V 1 s - 2 * π) :
    ∃ b : ℝ, radialCoverInv r.W s β = b ∧ b ∈ Icc (refForce I - 2 * π) ((refRay I).w I.time - 2 * π) := by
  obtain ⟨b, e, hb1, hb2⟩ := arc_one h (off_turn h.gen hb 1) (by push_cast; linarith) (by push_cast; linarith)
  rw [deck_real h.gen] at e
  exact ⟨b - 2 * π, by push_cast at e ⊢; linear_combination e, by linarith, by linarith⟩

theorem no_low' (h1 : r.W s - 2 * π ≤ β) (h2 : β ≤ r.V 0 s - 2 * π) : False :=
  no_low h (off_turn h.gen hb 1) (by push_cast; linarith) (by push_cast; linarith)

theorem no_high' (h1 : r.V 2 s + 2 * π ≤ β) (h2 : β ≤ r.W s + 2 * π) : False :=
  no_high h (off_turn h.gen hb (-1)) (by push_cast; linarith) (by push_cast; linarith)

omit h hb

/-! ### The data of the inner edge -/

theorem height_one {y : ℝ} (h1 : I.driver + 2 * π ≤ y) (h2 : y < I.driver + 4 * π) :
    I.leftHeight p y + π * chi p.q / 2 = if y - 2 * π < I.force then -lam p.q - p.r else lam p.q - 2 * p.r := by
  have hn : ⌊(y - I.driver) / fullTurn⌋ = 1 := by
    rw [Int.floor_eq_iff]
    unfold fullTurn
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ Real.two_pi_pos]; push_cast; linarith
    · rw [div_lt_iff₀ Real.two_pi_pos]; push_cast; linarith
  unfold AnnularCut.leftHeight
  simp only [hn]
  rw [show y - fullTurn * ((1 : ℤ) : ℝ) = y - 2 * π by unfold fullTurn; push_cast; ring]
  push_cast
  split_ifs <;> ring

theorem lam_right (hp : p.good) : lam p.q * (1 + p.right) = p.d - lam p.q := by
  have hl := (lam_pos hp).ne'
  unfold PairParameters.right
  field_simp; ring

theorem lam_left (hp : p.good) : lam p.q * (1 + p.left) = p.r - p.d - lam p.q := by
  have hl := (lam_pos hp).ne'
  unfold PairParameters.left
  field_simp; ring

/-- **The data of the inner edge plus `p.d`**, on the four arcs. -/
theorem edge_two (hp : p.good) (hs : I.separated) {α : ℝ → ℝ} (hanti : StrictAnti α) (hper : ∀ y, α (y + 2 * π) = α y - 2 * π) (y : ℝ) :
    (α y ∈ Ioo (α I.force) (α I.driver) → I.leftHeight p y + π * chi p.q / 2 + p.d = lam p.q * (1 + p.right)) ∧
    (α y ∈ Ioo (α I.driver - 2 * π) (α I.force) → I.leftHeight p y + π * chi p.q / 2 + p.d = -(lam p.q * (1 + p.left))) ∧
    (α y ∈ Ioo (α I.driver) (α I.force + 2 * π) → I.leftHeight p y + π * chi p.q / 2 + p.d = lam p.q * (1 + (p.right + 2))) ∧
    (α y ∈ Ioo (α I.force - 2 * π) (α I.driver - 2 * π) → I.leftHeight p y + π * chi p.q / 2 + p.d = -(lam p.q * (1 + (2 + p.left)))) := by
  obtain ⟨e1, e2, e3, -⟩ := edge_data (I := I) hp hs hanti hper y
  have g1 := lam_right hp
  have g2 := lam_left hp
  have g3 := lam_rho hp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [e1 h, g1]; ring
  · rw [e2 h, g2, g3]; ring
  · rw [e3 h]; linarith
  · have hsep : I.force - I.driver ∈ Ioo (0 : ℝ) (2 * π) := hs
    rw [← hper, ← hper] at h
    have a1 := hanti.lt_iff_gt.1 h.1
    have a2 := hanti.lt_iff_gt.1 h.2
    rw [height_one a2.le (by linarith [hsep.2]), ite_eq_left (by linarith)]; linarith

end IGBlueprint.Lib.N79_1FedSnf
