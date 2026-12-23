import IGBlueprint.Lib.N79_1CloChg
import IGBlueprint.Lib.N79_1CovPts
import IGBlueprint.Lib.N79_1GwgCrv

/-!
# Node 79.1, lines in small windows: the contacts with the inner edge

`MarkHalf`: a flow line of a half-plane field does not meet the real line at a jump of the data, after its start and before its end.
`coverEdge`: from `CoverHalf` and `MarkHalf`, near each contact with the inner edge a line of the edge, first or second, runs along lines
which start near the contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (rot halfD)
open IGBlueprint.Lib.N79_1Pos (capOut time_in part_subarc)
open IGBlueprint.Lib.N79_1Cov (CoverHalf discOut)
open IGBlueprint.Lib.N5_2Fin (limL limR)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {j : Bool} {c ε y : ℝ}

/-- **No contact at a jump.** After its start and before its end a flow line does not meet the real line at a true jump of the data. -/
def MarkHalf : Prop := ∀ k : ℝ, flowing k → ∀ b : Steps, b.valid → ∀ x θ : ℝ, (b.word k x θ).ready →
  ∀ᵐ h ∂b.law, ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (b.line k x θ h).run τ = realPt y₀ → limL b.value y₀ = limR b.value y₀

theorem discOut_eq (y r : ℝ) : discOut (-y) r = (halfD y r)ᶜ := by
  unfold discOut halfD
  congr 3; ext ζ
  rw [show ζ - ((-y : ℝ) : ℂ) = ζ + y by push_cast; ring]

/-- Near a contact at `x₀` the stopped line `L`, read as `F y`, runs along a line `F y'` from a height near the contact. -/
def CoverAt (c ε : ℝ) (R : ℝ → Prop) (F : ℚ → Curve) (L : Curve) : Prop :=
  ∀ τ ∈ Ioo (0:ℝ) 1, ∀ x₀ : ℝ, L.run τ = realPt x₀ → |x₀ + c| < ε ∧ ∀ r : ℝ, 0 < r → ∃ y' : ℚ, |y' + x₀| < r ∧ |y' - c| < ε ∧ R y' ∧
    ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧ (L.part a b).subarc ((F y').through (halfD y' r)ᶜ)

theorem cover_half (hCov : CoverHalf) (hMk : MarkHalf) (hp : p.good) (hy : |y - c| < ε) (hW : (edgeWord p I j c ε y).ready) :
    ∀ᵐ g ∂(I.edgeSteps p c ε).law, CoverAt c ε (fun y' => (edgeWord p I j c ε y').ready)
      (fun y' => lineIn p I j c ε y' (restrictField (halfDisc c ε) g)) (lineIn p I j c ε y (restrictField (halfDisc c ε) g)) := by
  have hb := (edgeSteps_spec p I c ε).1
  have h1 : ∀ᵐ g ∂(I.edgeSteps p c ε).law, ∀ y' : ℚ, |(y':ℝ) - c| < ε → (edgeWord p I j c ε y').ready →
      lineIn p I j c ε y' (restrictField (halfDisc c ε) g) = ((I.edgeSteps p c ε).line p.q (-y') (pathAngle p j) g).through (halfD c ε)ᶜ := by
    simp only [ae_all_iff]
    exact fun y' h h' => (lineIn_spec hp h h').2
  filter_upwards [(lineIn_spec hp hy hW).2, line_geom hp.1 hb hW, hCov p.q hp.1 _ hb (-y) (pathAngle p j) hW,
    hMk p.q hp.1 _ hb (-y) (pathAngle p j) hW, h1, ae_lineIn hp hy hW] with g g1 g2 g3 g4 g5 g6
  intro τ hτ x₀ hx₀
  set M := (I.edgeSteps p c ε).line p.q (-y) (pathAngle p j) g with hM
  set L := lineIn p I j c ε y (restrictField (halfDisc c ε) g) with hL
  have hLM : (L.part 0 1).subarc M := by
    rw [N1_1.part_zero_one, g1]
    exact N63_1Fin.subarc_of_prefix ⟨_, N37_3.firstTime_mem M _, rfl⟩
  have hx : |x₀ + c| < ε := by
    obtain ⟨z, ⟨-, hz⟩, e⟩ := g6.live τ ⟨hτ.1.le, hτ.2⟩
    obtain rfl : z = (x₀ : ℂ) := OnePoint.coe_injective (e.trans hx₀)
    rwa [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at hz
  refine ⟨hx, fun r hr => ?_⟩
  obtain ⟨σ, hσ, hrun, hback⟩ := time_in g6.simple g2.1 le_rfl hτ.1 hτ.2 le_rfl hLM
  set r₀ := min r ((ε - |x₀ + c|) / 2) with hr₀
  have hr0 : 0 < r₀ := lt_min hr (by linarith)
  have hr1 : r₀ ≤ r := min_le_left _ _
  have hr2 : r₀ ≤ (ε - |x₀ + c|) / 2 := min_le_right _ _
  obtain ⟨x', k1, k2, a, a', k3, k4, k5, k6, k7⟩ := g3.2 σ hσ x₀ (hrun.trans hx₀) (g4 σ hσ x₀ (hrun.trans hx₀)) r₀ hr0
  obtain ⟨a₁, b₁, l1, l2, l3, l4, l5⟩ := hback a a' k3 k4 k5 k6
  have e1 : |(((-x' : ℚ) : ℝ)) + x₀| < r₀ := by
    rw [show ((-x' : ℚ) : ℝ) + x₀ = -(x' - x₀) by push_cast; ring, abs_neg]; exact k1
  have e2 : |((-x' : ℚ) : ℝ) - c| + r₀ ≤ ε := by
    have h2 := abs_sub_le ((-x' : ℚ) : ℝ) (-x₀) c
    rw [show ((-x' : ℚ) : ℝ) - -x₀ = ((-x' : ℚ) : ℝ) + x₀ by ring, show -x₀ - c = -(x₀ + c) by ring, abs_neg] at h2
    linarith
  have e3 : (x' : ℝ) = -((-x' : ℚ) : ℝ) := by push_cast; ring
  have e4 : |((-x' : ℚ) : ℝ) - c| < ε := by linarith
  have e5 : (edgeWord p I j c ε ((-x' : ℚ) : ℝ)).ready := by unfold edgeWord; rw [← e3]; exact k2
  refine ⟨-x', e1.trans_le hr1, e4, e5, a₁, b₁, l1, l2, l3, l4, N63_1Fin.subarc_trans l5 (N63_1Fin.subarc_trans k7 ?_)⟩
  show Curve.subarc _ ((lineIn p I j c ε ((-x' : ℚ) : ℝ) (restrictField (halfDisc c ε) g)).through _)
  rw [g5 (-x') e4 e5, e3, discOut_eq, ← N77_3Fin.Sup.through_through (compl_subset_compl.2 (halfD_sub e2))]
  refine through_subarc _ (compl_subset_compl.2 (image_mono fun z hz => ⟨hz.1, hz.2.trans_le hr1⟩))

/-- A cover passes through the quarter turn. -/
theorem cover_rot {R : ℝ → Prop} {F : ℚ → Curve} {L : Curve} (hL : InHalf c ε y L) (hF : ∀ y' : ℚ, |(y':ℝ) - c| < ε → R y' → InHalf c ε y' (F y'))
    (h : CoverAt c ε R F L) : ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (L.map rot).run τ = pt (y₀ * Complex.I) → |y₀ - c| < ε ∧
      ∀ r : ℝ, 0 < r → ∃ y' : ℚ, |y' - y₀| < r ∧ |y' - c| < ε ∧ R y' ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧ ((L.map rot).part a b).subarc (((F y').map rot).through (capOut y' r)) := by
  intro τ hτ y₀ hy₀
  obtain ⟨φ, hm, hs, h0, h1, hr⟩ := N79_1Edge.exists_rot_clock hL.simple
  obtain ⟨t, ht⟩ := hs ⟨τ, hτ.1.le, hτ.2.le⟩
  have hφ : (φ t : ℝ) = τ := congrArg Subtype.val ht
  have t0 : (0:ℝ) < t := by
    refine lt_of_le_of_ne t.2.1 fun e => ?_
    have : t = 0 := Subtype.ext e.symm
    rw [this, h0] at hφ; exact hτ.1.ne hφ
  have t1 : (t:ℝ) < 1 := by
    refine lt_of_le_of_ne t.2.2 fun e => ?_
    have : t = 1 := Subtype.ext e
    rw [this, h1] at hφ; exact hτ.2.ne' hφ
  have hrun : L.run t = realPt (-y₀) := by
    have h2 := hr t
    rw [hφ, hy₀, ← rot_end] at h2
    exact (N79_1Edge.injective_rot h2).symm
  obtain ⟨h3, h4⟩ := h t ⟨t0, t1⟩ (-y₀) hrun
  refine ⟨by rwa [show -y₀ + c = -(y₀ - c) by ring, abs_neg] at h3, fun r hr' => ?_⟩
  obtain ⟨y', k1, k2, k3, a, b, k4, k5, k6, k7, k8⟩ := h4 r hr'
  have ha : a ∈ unitInterval := ⟨k4, k5.le.trans t.2.2⟩
  have hb : b ∈ unitInterval := ⟨t.2.1.trans k6.le, k7⟩
  have hy' := hF y' k2 k3
  refine ⟨y', by simpa [sub_eq_add_neg] using k1, k2, k3, φ ⟨a, ha⟩, φ ⟨b, hb⟩, (φ _).2.1, ?_, ?_, (φ _).2.2, ?_⟩
  · rw [← hφ]; exact hm (show (⟨a, ha⟩ : unitInterval) < t from k5)
  · rw [← hφ]; exact hm (show t < (⟨b, hb⟩ : unitInterval) from k6)
  · rw [rot_through hy'.half (fun x hx => half_ne (hy'.near hx))]
    have e : (L.map rot).part (φ ⟨a, ha⟩) (φ ⟨b, hb⟩) = (L.part a b).map rot := by
      obtain ⟨κ, -, -, -, hκ, hκr, hκp⟩ := N79_1Gwg.map_parts (A := L) (Φ := rot) N79_1Edge.continuous_rot.continuousOn
      have e1 : ∀ u : unitInterval, (φ u : ℝ) = κ u := fun u =>
        (rot_run hL.simple).1 (φ u).2 (hκ u.2) ((hr u).trans (hκr u u.2).symm)
      rw [e1, e1]
      exact hκp a b k4 (k5.trans k6).le k7
    rw [e]
    exact N60_1Fin.subarc_map k8 N79_1Edge.continuous_rot.continuousOn

/-- **The cover for the lines of the edge**, both lines, all contacts. -/
theorem coverEdge (hCov : CoverHalf) (hMk : MarkHalf) (hp : p.good) (hI : I.marked) (j : Bool) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus)
    (hy : |y - c| < ε) (hW : (edgeWord p I j c ε y).ready) : ∀ᵐ h ∂I.gaussian p, (I.edgeLine p j c ε y h).Simple ∧
      ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (I.edgeLine p j c ε y h).run τ = pt (y₀ * Complex.I) → |y₀ - c| < ε ∧
        ∀ r : ℝ, 0 < r → ∃ y' : ℚ, |y' - y₀| < r ∧ |(y':ℝ) - c| < ε ∧ (edgeWord p I j c ε y').ready ∧
          ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧
            ((I.edgeLine p j c ε y h).part a b).subarc ((I.edgeLine p j c ε y' h).through (capOut y' r)) := by
  have h1 : ∀ᵐ h ∂I.gaussian p, ∀ y' : ℚ, |(y':ℝ) - c| < ε → (edgeWord p I j c ε y').ready →
      InHalf c ε y' (lineIn p I j c ε y' (I.edgeField p h c ε)) := by
    simp only [ae_all_iff]
    exact fun y' e1 e2 => edge_transfer hI h0 hε (P := fun k => InHalf c ε y' (lineIn p I j c ε y' k)) (ae_lineIn hp e1 e2)
  filter_upwards [h1, edge_transfer hI h0 hε (P := fun k => InHalf c ε y (lineIn p I j c ε y k)) (ae_lineIn hp hy hW),
    edge_transfer hI h0 hε (P := fun k => CoverAt c ε (fun y' => (edgeWord p I j c ε y').ready) (fun y' => lineIn p I j c ε y' k)
      (lineIn p I j c ε y k)) (cover_half hCov hMk hp hy hW)] with h h2 h3 h4
  rw [edgeLine_rot h3]
  refine ⟨(rot_run h3.simple).1, fun τ hτ y₀ hy₀ => ?_⟩
  obtain ⟨g1, g2⟩ := cover_rot h3 h2 h4 τ hτ y₀ hy₀
  refine ⟨g1, fun r hr => ?_⟩
  obtain ⟨y', k1, k2, k3, k⟩ := g2 r hr
  exact ⟨y', k1, k2, k3, by rw [edgeLine_rot (h2 y' k2 k3)]; exact k⟩

end IGBlueprint.Lib.N79_1Clo

#print axioms IGBlueprint.Lib.N79_1Clo.coverEdge
