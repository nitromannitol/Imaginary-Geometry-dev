import MoTWeld.CurveReversal
import MoTWeld.StripTurn
import IGBlueprint.Lib.N15_7FinGap
import IGBlueprint.Lib.N33_1FinBase
import MoT.S16RBA

/-!
# The turned bead has the geometry of the reversed curve
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Weld.Reversal

local notation "I" => unitInterval

/-- The bead `B` seen from its other end: the strip is turned, the shores change places. -/
def flip (θ : ℝ → ℝ) (B : QuantumBead) : QuantumBead where
  openDisk := B.openDisk
  strip q := B.strip (pt (turn (value q)))
  field := stripShore B.field .left
  bank s y := θ (B.bank s.opp y)

theorem exchange_exp (z : ℂ) : exchange (pt (Complex.exp z)) = pt (Complex.exp (turn z)) := by
  rw [Lib.N33_1Fin.exchange_pt (Complex.exp_ne_zero z)]
  congr 1
  unfold turn
  rw [Complex.exp_sub, Complex.exp_pi_mul_I, neg_div, one_div]

variable {A : Curve}

/-- The reversed curve starts at the other end, and its projection has the opposite sign. -/
theorem projection_rev (h : (A.start = pt 0 ∧ A.finish = pole) ∨ (A.start = pole ∧ A.finish = pt 0)) (w : ℂ) :
    beadProjection A.rev w = beadProjection A (-w) := by
  have e : A.rev.start = A.finish := Lib.N7_4.start_rev_curve A
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [beadProjection_pole (e.trans h2), beadProjection_zero h1]
  · rw [beadProjection_zero (e.trans h2), beadProjection_pole h1, neg_neg]

theorem projection_period (A : Curve) (w : ℂ) : beadProjection A (w + fullTurn * Complex.I) = beadProjection A w := by
  have hf : (fullTurn : ℂ) * Complex.I = 2 * π * Complex.I := by simp [fullTurn]
  unfold beadProjection
  congr 1
  split_ifs
  · rw [neg_add, hf, Complex.exp_add, Complex.exp_neg (2 * π * Complex.I), Complex.exp_two_pi_mul_I, inv_one, mul_one]
  · rw [hf, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The walls of the turned bead. -/
theorem wall_flip (p : ℝ → ℂ) (η : ℝ → ℝ) (s : Side) (t : ℝ) :
    beadWall (fun x => -p (η x) - fullTurn * Complex.I) s t = -beadWall p s.opp (η t) := by
  cases s
  · simp [beadWall, Side.opp]
  · simp [beadWall, Side.opp]; ring

theorem stripChart_flip {F : SphereMap} {U : Set ℂ} {x y : ℂ} (h : StripChart F (pt '' U) (pt x) (pt y)) :
    StripChart (S16RB.mul (-1) ∘ (F ∘ exchange)) (pt '' (Neg.neg ⁻¹' U)) (pt (-y)) (pt (-x)) := by
  have hb : (-1 : ℂ) ≠ 0 := by norm_num
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := Lib.N15_7Fin.chart_exchange h
  have e : pt '' (Neg.neg ⁻¹' U) = S16RB.mul (-1) '' (pt '' U) := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨-z, hz, rfl⟩, by rw [S16RB.mul_pt, neg_one_mul, neg_neg]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨-z, ?_, by rw [S16RB.mul_pt, neg_one_mul]⟩
      show - -z ∈ U
      rwa [neg_neg]
  rw [e]
  refine ⟨⟨S16RB.extended_mul hb h1, ?_, ?_⟩, (S16RB.mul_inj hb).comp_injOn h4⟩
  · show S16RB.mul (-1) ((F ∘ exchange) (pt 0)) = _
    rw [h2, S16RB.mul_pt, neg_one_mul]
  · show S16RB.mul (-1) ((F ∘ exchange) pole) = _
    rw [h3, S16RB.mul_pt, neg_one_mul]

variable {θ η : ℝ → ℝ}

/-- **The geometry of the turned bead.** -/
theorem geometry_flip (T : Turn A θ η) {B : QuantumBead} (g : B.geometry A) : (flip θ B).geometry A.rev := by
  obtain ⟨hends, p, a, b, U, F, pc, pi, pr, hab, h1, h2, h3, h4, h5, h6, h7, h8⟩ := g
  have pj := projection_rev hends
  have oI : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t ∈ I := fun ht => Ioo_subset_Icc_self ht
  have ma : ∀ s, a s ∈ Ioo (0 : ℝ) 1 := fun s => ⟨(hab s).1, (hab s).2.1.trans (hab s).2.2⟩
  have mb : ∀ s, b s ∈ Ioo (0 : ℝ) 1 := fun s => ⟨(hab s).1.trans (hab s).2.1, (hab s).2.2⟩
  have hopen : η '' Ioo 0 1 ⊆ Ioo 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact T.openη ht
  have hw : ∀ s t, t ∈ I → beadWall (fun x => -p (η x) - fullTurn * Complex.I) s (θ t) = -beadWall p s.opp t := fun s t ht => by
    rw [wall_flip, T.ηθ t ht]
  refine ⟨?_, fun x => -p (η x) - fullTurn * Complex.I, fun s => θ (b s.opp), fun s => θ (a s.opp), Neg.neg ⁻¹' U,
    S16RB.mul (-1) ∘ (F ∘ exchange), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : A.rev.start = A.finish := Lib.N7_4.start_rev_curve A
    have e2 : A.rev.finish = A.start := Lib.N7_4.finish_rev_curve A
    rw [e1, e2]
    exact hends.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩
  · exact ((pc.comp T.contη.continuousOn fun t ht => T.openη ht).neg).sub continuousOn_const
  · intro s hs t ht e
    have e' : p (η s) = p (η t) := by simpa using e
    exact T.antiη.injOn (oI hs) (oI ht) (pi (T.openη hs) (T.openη ht) e')
  · intro t ht
    rw [pj, show -(-p (η t) - fullTurn * Complex.I) = p (η t) + fullTurn * Complex.I by ring, projection_period, pr _ (T.openη ht),
      T.run' (oI ht)]
  · exact fun s => ⟨(T.openθ (mb _)).1, T.antiθ (oI (ma _)) (oI (mb _)) (hab _).2.1, (T.openθ (ma _)).2⟩
  · show beadWall _ .right (θ (b .left)) = beadWall _ .left (θ (b .right))
    rw [hw _ _ (oI (mb _)), hw _ _ (oI (mb _))]
    exact congrArg _ h2.symm
  · show beadWall _ .right (θ (a .left)) = beadWall _ .left (θ (a .right))
    rw [hw _ _ (oI (ma _)), hw _ _ (oI (ma _))]
    exact congrArg _ h1.symm
  · intro s
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, e⟩
    have ht' := ht
    rw [← T.image_Ioo (oI (ma _)) (oI (mb _))] at ht'
    obtain ⟨t', m, rfl⟩ := ht'
    have mt : t' ∈ I := ⟨(ma _).1.le.trans m.1.le, m.2.le.trans (mb _).2.le⟩
    rw [hw _ _ mt, wall_flip] at e
    exact Set.disjoint_left.1 (h3 s.opp) ⟨t', m, rfl⟩ ⟨η u, T.openη hu, neg_injective e⟩
  · have e1 : beadWall (fun x => -p (η x) - fullTurn * Complex.I) .right (θ (b Side.right.opp)) = -beadWall p .right (b .right) := by
      rw [hw _ _ (oI (mb _))]; exact congrArg _ h2.symm
    have e2 : beadWall (fun x => -p (η x) - fullTurn * Complex.I) .right (θ (a Side.right.opp)) = -beadWall p .right (a .right) := by
      rw [hw _ _ (oI (ma _))]; exact congrArg _ h1.symm
    show StripChart _ _ (pt (beadWall _ .right (θ (b Side.right.opp)))) (pt (beadWall _ .right (θ (a Side.right.opp))))
    rw [e1, e2]
    exact stripChart_flip h4
  · refine ⟨fun w hw' => ?_, fun w hw' v hv e => ?_, fun q hq => ?_⟩
    · rw [pj]; exact h5.mapsTo hw'
    · rw [pj, pj] at e
      exact neg_injective (h5.injOn hw' hv e)
    · obtain ⟨w, hw', rfl⟩ := h5.surjOn hq
      refine ⟨-w, ?_, by rw [pj, neg_neg]⟩
      show - -w ∈ U
      rwa [neg_neg]
  · rw [Lib.N14_1.trace_rev_eq]
    exact h6
  · intro z hz
    show B.strip (pt (turn z)) = beadProjection A.rev (value (S16RB.mul (-1) (F (exchange (pt (Complex.exp z))))))
    rw [h7 _ (turn_closure hz), exchange_exp, S16RB.value_mul, pj, neg_one_mul, neg_neg]
  · intro s
    obtain ⟨u, uc, um, ur, ub, uF⟩ := h8 s.opp
    have hu : ∀ x, u x ∈ Ioo (a s.opp) (b s.opp) := fun x => ur ▸ mem_range_self x
    have hu' : ∀ x, u x ∈ I := fun x => ⟨(ma _).1.le.trans (hu x).1.le, (hu x).2.le.trans (mb _).2.le⟩
    refine ⟨fun x => θ (u (-x)), T.contθ.comp (uc.comp continuous_neg), fun x y hxy => T.antiθ (hu' _) (hu' _) (um (neg_lt_neg hxy)),
      ?_, fun y => ?_, fun x => ?_⟩
    · rw [← T.image_Ioo (oI (ma _)) (oI (mb _)), ← ur]
      ext q
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨_, ⟨-x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨-x, by simp⟩
    · show θ (B.bank s.opp y) = _
      rw [ub]
      cases s <;> simp [Side.opp]
    · show S16RB.mul (-1) (F (exchange (pt (Complex.exp _)))) = _
      rw [exchange_exp, hw _ _ (hu' _), ← neg_one_mul (beadWall p _ _), ← S16RB.mul_pt, ← uF]
      congr 5
      unfold turn
      cases s
      · simp [Side.opp]
      · simp [Side.opp]; ring

end MoT.Weld.Reversal
