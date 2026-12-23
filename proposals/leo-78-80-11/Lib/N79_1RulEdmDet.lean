import IGBlueprint.Lib.N79_1FedStyLin
import IGBlueprint.Lib.N79_1CloFin
import IGBlueprint.Lib.N79_1Nest
import IGBlueprint.Lib.N79_1PosInsLoc

/-!
# `EdgeMeanStep`, the deterministic part

`Fit`: what holds for the line of the edge in a half disc for almost every field. `same_line`: two fields with `Fit`, which agree near the line of
the first one, have the same line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Edm

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeWord)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N79_1Cov (Good)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf)
open IGBlueprint.Lib.N79_1Pos (discRay)
open IGBlueprint.Lib.N79_1Nest (NoBranch nested_of_pieces part_one)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {j : Bool} {c ε y : ℝ}

/-- The line from `y'` in a half disc inside the half disc of the field. -/
def lineAt (p : PairParameters) (I : AnnularCut) (j : Bool) {c ε : ℝ} (c' ε' y' : ℝ) (K : Fld (halfDisc c ε)) : Curve :=
  lineIn p I j c' ε' y' (restrictField (halfDisc c' ε') K)

/-- A disc ray with the angle of the line. -/
def rayAt (p : PairParameters) (j : Bool) {c ε : ℝ} (a z : ℂ) (δ η e : ℝ) (K : Fld (halfDisc c ε)) : Curve :=
  discRay p.q a z δ η e (shift K (pathAngle p j * chi p.q))

/-- The name of a piece: a line from `y'` in a half disc about `y'`, or a part of a disc ray. -/
abbrev Name := (ℚ × ℚ) ⊕ (ℂ × ℂ × ℚ × ℚ × ℚ) × ℝ × ℝ

def piece (p : PairParameters) (I : AnnularCut) (j : Bool) {c ε : ℝ} (K : Fld (halfDisc c ε)) : Name → Curve
  | .inl d => lineAt p I j d.1 d.2 d.1 K
  | .inr d => (rayAt p j d.1.1 d.1.2.1 d.1.2.2.1 d.1.2.2.2.1 d.1.2.2.2.2 K).part d.2.1 d.2.2

/-- The points of the window where a piece reads the field. -/
def reads : Name → Set ℂ
  | .inl d => points (halfDisc d.1 d.2)
  | .inr d => ball d.1.1 (d.1.2.2.2.2 : ℝ)

/-- A half disc about a rational height, inside the half disc `c, ε`. -/
def OkLine (p : PairParameters) (I : AnnularCut) (j : Bool) (c ε : ℝ) (d : ℚ × ℚ) : Prop :=
  (0:ℝ) < d.2 ∧ |(d.1:ℝ) - c| + d.2 ≤ ε ∧ (edgeWord p I j c ε d.1).ready

/-- Rational discs inside the half disc `c, ε`. -/
def OkRay (c ε : ℝ) (d : ℂ × ℂ × ℚ × ℚ × ℚ) : Prop :=
  ratPoint d.1 ∧ ratPoint d.2.1 ∧ d.2.1 ∈ ball d.1 (d.2.2.1 : ℝ) ∧ (d.2.2.1 : ℝ) < d.2.2.2.1 ∧ (d.2.2.2.1 : ℝ) < d.2.2.2.2 ∧
    closedBall d.1 (d.2.2.2.2 : ℝ) ⊆ points (halfDisc c ε)

/-- Lines are used at real points and rays at points of the open half-plane. -/
def Use (p : PairParameters) (I : AnnularCut) (j : Bool) (c ε : ℝ) (x : Sph) : Name → Prop
  | .inl d => OkLine p I j c ε d ∧ ∃ Y : ℝ, x = pt (Y : ℂ)
  | .inr d => (OkRay c ε d.1 ∧ 0 ≤ d.2.1 ∧ d.2.1 < d.2.2 ∧ d.2.2 ≤ 1) ∧ ∃ w : ℂ, 0 < w.im ∧ x = pt w

/-- What holds for the line of the edge for almost every field. -/
structure Fit (p : PairParameters) (I : AnnularCut) (j : Bool) (c ε y : ℝ) (K : Fld (halfDisc c ε)) : Prop where
  base : InHalf c ε y (lineIn p I j c ε y K)
  last : (lineIn p I j c ε y K).run 1 ∈ halfD c ε →
    ∃ Y : ℝ, (lineIn p I j c ε y K).run 1 = pt (Y : ℂ) ∧ ¬ Good (I.edgeSteps p c ε) p.q (pathAngle p j) Y
  touch : ∀ τ ∈ Ioo (0:ℝ) 1, ∀ Y : ℝ, (lineIn p I j c ε y K).run τ = pt (Y : ℂ) → Good (I.edgeSteps p c ε) p.q (pathAngle p j) Y
  near : ∀ τ ∈ Ioo (0:ℝ) 1, ∀ (v : ℂ) (r : ℝ), 0 < r → (lineIn p I j c ε y K).run τ = pt v →
    ∃ i a b, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧ Use p I j c ε (pt v) i ∧ (piece p I j K i).Simple ∧ reads i ⊆ ball v r ∧
      ((lineIn p I j c ε y K).part a b).subarc (piece p I j K i)
  beg : ∀ c' ε' : ℚ, (0:ℝ) < ε' → |(c':ℝ) - c| + ε' ≤ ε → |y - c'| < ε' →
    lineAt p I j c' ε' y K = (lineIn p I j c ε y K).through (halfD c' ε')ᶜ
  apart : ∀ x i i', Use p I j c ε x i → Use p I j c ε x i' → (piece p I j K i).Simple → (piece p I j K i').Simple →
    NoBranch (piece p I j K i) (piece p I j K i')

variable {K K' : Fld (halfDisc c ε)}

/-- The fields agree in the windows inside `F`. -/
def Agree (F : Set ℂ) (K K' : Fld (halfDisc c ε)) : Prop :=
  ∀ V : Window, V ≤ halfDisc c ε → points V ⊆ F → restrictField V K = restrictField V K'

theorem lineAt_same {F : Set ℂ} (h : Agree F K K') {c' ε' : ℝ} (hd : |c' - c| + ε' ≤ ε) (hF : points (halfDisc c' ε') ⊆ F) (y' : ℝ) :
    lineAt p I j c' ε' y' K = lineAt p I j c' ε' y' K' := by
  unfold lineAt; rw [h _ (N79_1Clo.disc_sub hd) hF]

theorem rayAt_same {F : Set ℂ} (h : Agree F K K') {a z : ℂ} {δ η e : ℝ} (h2 : η < e) (hd : closedBall a e ⊆ points (halfDisc c ε))
    (hF : ball a e ⊆ F) : rayAt p j a z δ η e K = rayAt p j a z δ η e K' := by
  have hs : ball a η ⊆ ball a e := ball_subset_ball h2.le
  have hV : win (ball a η) ≤ halfDisc c ε := by
    change points _ ⊆ points _
    rw [N79_1.points_disc]; exact (hs.trans ball_subset_closedBall).trans hd
  have e1 := h _ hV (by rw [N79_1.points_disc]; exact hs.trans hF)
  unfold rayAt discRay
  rw [N29_12Fin.restrict_shift hV, N29_12Fin.restrict_shift hV, e1]

theorem piece_same {F : Set ℂ} (h : Agree F K K') {x : Sph} {i : Name} (hi : Use p I j c ε x i) (hF : reads i ⊆ F) :
    piece p I j K i = piece p I j K' i := by
  rcases i with d | d
  · exact lineAt_same h hi.1.2.1 hF _
  · show Curve.part _ _ _ = Curve.part _ _ _
    rw [rayAt_same h hi.1.1.2.2.2.2.1 hi.1.1.2.2.2.2.2 hF]

/-- One line inside another is the whole line. -/
theorem end_eq (h : Fit p I j c ε y K) (h' : Fit p I j c ε y K') (hP : (lineIn p I j c ε y K).Prefix (lineIn p I j c ε y K')) :
    lineIn p I j c ε y K = lineIn p I j c ε y K' := by
  obtain ⟨t, ht, e⟩ := hP
  have h1 : (lineIn p I j c ε y K).run 1 = (lineIn p I j c ε y K').run t := by
    rw [← e]; exact (N1_1.part_run _ ht ⟨zero_le_one, le_rfl⟩).trans (by rw [mul_one])
  rcases ht.2.lt_or_eq with h2 | h2
  swap
  · rw [← e, h2, part_one]
  exfalso
  have h0 : t ≠ 0 := fun h0 => by
    have h3 : (lineIn p I j c ε y K).run 1 = (lineIn p I j c ε y K).run 0 := by rw [h1, h0, h.base.start, h'.base.start]
    exact zero_ne_one (h.base.simple ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h3.symm)
  obtain ⟨Y, h3, h4⟩ := h.last (h1 ▸ h'.base.live t ⟨ht.1, h2⟩)
  exact h4 (h'.touch t ⟨lt_of_le_of_ne ht.1 h0.symm, h2⟩ Y (h1 ▸ h3))

/-- A rational half disc about a real point. -/
theorem exists_half (hy : |y - c| < ε) {r : ℝ} (hr : 0 < r) : ∃ c' ε' : ℚ, (0:ℝ) < ε' ∧ |(c':ℝ) - c| + ε' ≤ ε ∧ |y - c'| < ε' ∧
    points (halfDisc c' ε') ⊆ ball ((-y : ℝ) : ℂ) r := by
  have h0 : 0 < min (r / 2) ((ε - |y - c|) / 2) := lt_min (by linarith) (by linarith)
  obtain ⟨e, he0, he⟩ := exists_rat_btwn h0
  obtain ⟨c', h1, h2⟩ := exists_rat_btwn (show y - e < y by linarith)
  have h3 : |y - c'| < e := by rw [abs_lt]; constructor <;> linarith
  have h4 := he.trans_le (min_le_left _ _)
  have h5 := he.trans_le (min_le_right _ _)
  refine ⟨c', e, he0, ?_, h3, fun z hz => ?_⟩
  · have := abs_sub_le (c':ℝ) y c
    rw [abs_sub_comm (c':ℝ) y] at this
    linarith
  · rw [N79_1Clo.points_half] at hz
    rw [mem_ball_iff_norm]
    have h6 := norm_add_le (z + ((c':ℝ):ℂ)) ((y - c' : ℝ) : ℂ)
    rw [show z + ((c':ℝ):ℂ) + ((y - c' : ℝ) : ℂ) = z - ((-y : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h6
    linarith [hz.2]

/-- **Two fields which agree near the line of the first one have the same line.** -/
theorem same_line (hy : |y - c| < ε) (h : Fit p I j c ε y K) (h' : Fit p I j c ε y K') {F : Set ℂ} (hF : Agree F K K')
    (hn : ∀ τ ∈ Ico (0:ℝ) 1, ∀ v : ℂ, (lineIn p I j c ε y K).run τ = pt v → ∃ r > 0, ball v r ∩ points (halfDisc c ε) ⊆ F) :
    lineIn p I j c ε y K = lineIn p I j c ε y K' := by
  have sub : ∀ (x : Sph) (i : Name), Use p I j c ε x i → reads i ⊆ points (halfDisc c ε) := by
    rintro x (d | d) hi
    · exact N79_1Clo.disc_sub hi.1.2.1
    · exact ball_subset_closedBall.trans hi.1.1.2.2.2.2.2
  have hbeg : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
      (lineIn p I j c ε y K).run '' Icc 0 u = (lineIn p I j c ε y K').run '' Icc 0 v := by
    obtain ⟨r, hr, hrF⟩ := hn 0 ⟨le_rfl, one_pos⟩ _ h.base.start
    obtain ⟨c', ε', g1, g2, g3, g4⟩ := exists_half hy hr
    have e1 := lineAt_same (p := p) (I := I) (j := j) hF g2 (fun z hz => hrF ⟨g4 hz, N79_1Clo.disc_sub g2 hz⟩) y
    rw [h.beg c' ε' g1 g2 g3, h'.beg c' ε' g1 g2 g3] at e1
    have hu := N37_3.firstTime_mem (lineIn p I j c ε y K) (halfD c' ε')ᶜ
    have hv := N37_3.firstTime_mem (lineIn p I j c ε y K') (halfD c' ε')ᶜ
    refine ⟨(lineIn p I j c ε y K).firstTime (halfD c' ε')ᶜ, ⟨N79Edges.firstTime_pos h.base.start h.base.half (N79_1Clo.neg_near g3), hu.2⟩,
      (lineIn p I j c ε y K').firstTime (halfD c' ε')ᶜ, ⟨N79Edges.firstTime_pos h'.base.start h'.base.half (N79_1Clo.neg_near g3), hv.2⟩, ?_⟩
    rw [← N15_1.trace_part _ le_rfl hu.1 hu.2, ← N15_1.trace_part _ le_rfl hv.1 hv.2]
    exact congrArg Curve.trace e1
  have hfin : ∀ {L : Curve}, InHalf c ε y L → ∀ s ∈ Ioo (0:ℝ) 1, ∃ v : ℂ, L.run s = pt v := fun hL s hs => by
    obtain ⟨v, -, e⟩ := hL.live s ⟨hs.1.le, hs.2⟩
    exact ⟨v, e.symm⟩
  rcases nested_of_pieces (piece p I j K') (Use p I j c ε) h.base.simple h'.base.simple (h.base.start.trans h'.base.start.symm) hbeg
    (fun s hs => by
      obtain ⟨v, e⟩ := hfin h.base s hs
      obtain ⟨r, hr, hrF⟩ := hn s ⟨hs.1.le, hs.2⟩ v e
      obtain ⟨i, a, b, k1, k2, k3, k4, k5, k6, k7, k8⟩ := h.near s hs v r hr e
      have e1 := piece_same hF k5 fun z hz => hrF ⟨k7 hz, sub _ _ k5 hz⟩
      rw [e1] at k6 k8
      exact ⟨i, a, b, k1, k2, k3, k4, by rw [e]; exact k5, k6, k8⟩)
    (fun s hs => by
      obtain ⟨v, e⟩ := hfin h'.base s hs
      obtain ⟨i, a, b, k1, k2, k3, k4, k5, k6, k7, k8⟩ := h'.near s hs v 1 one_pos e
      exact ⟨i, a, b, k1, k2, k3, k4, by rw [e]; exact k5, k6, k8⟩)
    h'.apart with hP | hP
  · exact end_eq h h' hP
  · exact (end_eq h' h hP).symm

end IGBlueprint.Lib.N79_1Edm

#print axioms IGBlueprint.Lib.N79_1Edm.same_line
