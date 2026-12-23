import IGBlueprint.Lib.N79_1CloMrk
import IGBlueprint.Lib.N79_1RulLocTop

/-!
# Node 79.1: both lines in windows as small as one likes

`near_both`: both lines follow the rays and the lines of the edge in windows as small as one likes, from `RayStep` and `CoverHalf`.
`nearLines_of_ray`: `NearLines` from the same two parts. `nearStep_of`: `NearStep` (first line only).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Pos (capOut time_in part_subarc subarc_eq)
open IGBlueprint.Lib.N79_1Cov (CoverHalf)
open IGBlueprint.Lib.N79_1PosSta (edgeWord)

variable {p : PairParameters} {I : AnnularCut}

theorem subarc_refl (A : Curve) : A.subarc A := ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one A⟩

/-- What `RayStep` gives for all rational data together. -/
def Rays (p : PairParameters) (I : AnnularCut) (j : Bool) (h : Fld I.window) : Prop :=
  ∀ (c z : ℂ) (δ η ε : ℚ), ratPoint c → ratPoint z → z ∈ ball c (δ:ℝ) → δ < η → η < ε → 2 * (ε:ℝ) < π → ball c (ε:ℝ) ⊆ I.openStrip →
    ∀ C R : Curve, R = I.localRay p j (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h → C.Simple →
      (∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ R.part u v = C) → ∀ τ ∈ Ioo (0:ℝ) 1, ∀ r : ℝ, 0 < r →
        ∃ (c' z' : ℂ) (δ' η' ε' : ℚ) (a b : ℝ), ratPoint c' ∧ ratPoint z' ∧ δ' < η' ∧ η' < ε' ∧ 2 * (ε':ℝ) < π ∧ z' ∈ ball c' (δ':ℝ) ∧
          ball c' (ε':ℝ) ⊆ I.openStrip ∧ ball c' (ε':ℝ) ⊆ ball (value (C.run τ)) r ∧ 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧
          (C.part a b).subarc (I.localRay p j (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' h)

theorem ae_rays (hR : RayStep) (hp : p.good) (hI : I.marked) (j : Bool) : ∀ᵐ h ∂I.gaussian p, Rays p I j h := by
  have key : ∀ᵐ h ∂I.gaussian p, ∀ x y x' y' δ η ε : ℚ, ∀ c z : ℂ, c = (x:ℂ) + (y:ℂ) * Complex.I → z = (x':ℂ) + (y':ℂ) * Complex.I →
      z ∈ ball c (δ:ℝ) → δ < η → η < ε → 2 * (ε:ℝ) < π → ball c (ε:ℝ) ⊆ I.openStrip →
      ∀ C R : Curve, R = I.localRay p j (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h → C.Simple →
      (∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ R.part u v = C) → ∀ τ ∈ Ioo (0:ℝ) 1, ∀ r : ℝ, 0 < r →
        ∃ (c' z' : ℂ) (δ' η' ε' : ℚ) (a b : ℝ), ratPoint c' ∧ ratPoint z' ∧ δ' < η' ∧ η' < ε' ∧ 2 * (ε':ℝ) < π ∧ z' ∈ ball c' (δ':ℝ) ∧
          ball c' (ε':ℝ) ⊆ I.openStrip ∧ ball c' (ε':ℝ) ⊆ ball (value (C.run τ)) r ∧ 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧
          (C.part a b).subarc (I.localRay p j (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' h) := by
    simp only [ae_all_iff]
    intro x y x' y' δ η ε
    by_cases hc : ((x':ℂ) + (y':ℂ) * Complex.I) ∈ ball ((x:ℂ) + (y:ℂ) * Complex.I) (δ:ℝ) ∧ δ < η ∧ η < ε ∧ 2 * (ε:ℝ) < π ∧
        ball ((x:ℂ) + (y:ℂ) * Complex.I) (ε:ℝ) ⊆ I.openStrip
    · filter_upwards [hR p I hp hI j _ _ δ η ε hc.1 (by exact_mod_cast hc.2.1) (by exact_mod_cast hc.2.2.1) hc.2.2.2.1 hc.2.2.2.2] with h hh
      rintro c z rfl rfl - - - - - C R rfl hC ⟨u, v, hu, huv, hv, rfl⟩ τ hτ r hr
      exact hh u v hu huv hv hC τ hτ r hr
    · refine .of_forall fun h c z e1 e2 h1 h2 h3 h4 h5 => absurd ?_ hc
      subst e1 e2
      exact ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [key] with h hh
  rintro c z δ η ε ⟨x, y, e1⟩ ⟨x', y', e2⟩
  exact hh x y x' y' δ η ε c z e1 e2

/-- What `coverEdge` and `changeStep` give for all rational data together. -/
def Edges (p : PairParameters) (I : AnnularCut) (j : Bool) (h : Fld I.window) : Prop :=
  (∀ c ε y : ℚ, (0:ℝ) < ε → 2 * (ε:ℝ) < min π I.modulus → |(y:ℝ) - c| < ε → (edgeWord p I j c ε y).ready →
    (I.edgeLine p j c ε y h).Simple ∧ ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (I.edgeLine p j c ε y h).run τ = pt (y₀ * Complex.I) →
      |y₀ - c| < ε ∧ ∀ r : ℝ, 0 < r → ∃ y' : ℚ, |y' - y₀| < r ∧ |(y':ℝ) - c| < ε ∧ (edgeWord p I j c ε y').ready ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧
          ((I.edgeLine p j c ε y h).part a b).subarc ((I.edgeLine p j c ε y' h).through (capOut y' r))) ∧
  (∀ c ε c' ε' : ℚ, (0:ℝ) < ε → 2 * (ε:ℝ) < min π I.modulus → (0:ℝ) < ε' → |(c':ℝ) - c| + ε' ≤ ε →
    ∀ y : ℝ, (y = (if j then I.force else I.driver) ∨ ∃ x : ℚ, y = x) → |y - c'| < ε' → (edgeWord p I j c ε y).ready →
      (edgeWord p I j c' ε' y).ready ∧ (I.edgeLine p j c ε y h).Simple ∧ (I.edgeLine p j c ε y h).run 0 = pt (y * Complex.I) ∧
        I.edgeLine p j c' ε' y h = (I.edgeLine p j c ε y h).through (capOut c' ε'))

theorem ae_edges (hCov : CoverHalf) (hp : p.good) (hI : I.marked) (j : Bool) : ∀ᵐ h ∂I.gaussian p, Edges p I j h := by
  refine Filter.Eventually.and ?_ ?_
  · simp only [ae_all_iff]
    intro c ε y h0 h1 h2 h3
    exact coverEdge hCov markHalf hp hI j h0 h1 h2 h3
  · have one : ∀ y : ℝ, ∀ᵐ h ∂I.gaussian p, ∀ c ε c' ε' : ℚ, (0:ℝ) < ε → 2 * (ε:ℝ) < min π I.modulus → (0:ℝ) < ε' →
        |(c':ℝ) - c| + ε' ≤ ε → |y - c'| < ε' → (edgeWord p I j c ε y).ready →
        (edgeWord p I j c' ε' y).ready ∧ (I.edgeLine p j c ε y h).Simple ∧ (I.edgeLine p j c ε y h).run 0 = pt (y * Complex.I) ∧
          I.edgeLine p j c' ε' y h = (I.edgeLine p j c ε y h).through (capOut c' ε') := fun y => by
      simp only [ae_all_iff]
      intro c ε c' ε' h0 h1 h2 h3 h4 h5
      obtain ⟨h6, h7⟩ := changeStep p I hp hI j c ε c' ε' y h0 h1 h2 h3 h4 h5
      exact h7.mono fun h hh => ⟨h6, hh⟩
    filter_upwards [one (if j then I.force else I.driver), ae_all_iff.2 fun x : ℚ => one x] with h a1 a2
    rintro c ε c' ε' h0 h1 h2 h3 y (rfl | ⟨x, rfl⟩) h4 h5
    · exact a1 c ε c' ε' h0 h1 h2 h3 h4 h5
    · exact a2 x c ε c' ε' h0 h1 h2 h3 h4 h5

/-- The interior clause. -/
theorem near_strip {j : Bool} {h : Fld I.window} (hh : Rays p I j h) {A : Curve} (hA : A.Simple) (hF : I.follows p h j A) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hst : A.run t ∈ I.strip) {N : Set ℂ} (hN : N ∈ 𝓝 (value (A.run t))) :
      ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
        z ∈ points (win (ball c (δ:ℝ))) ∧ onSphere (win (ball c (ε:ℝ))) ⊆ I.strip ∧ ball c (ε : ℝ) ⊆ N ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
          (A.part a b).subarc (I.localRay p j (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h) := by
  have hpt : ∀ (c : ℂ) (r : ℝ), points (win (ball c r)) = ball c r := fun c r => isOpen_ball.interior_eq
  have hsp : ∀ (c : ℂ) (r : ℝ), onSphere (win (ball c r)) ⊆ I.strip ↔ ball c r ⊆ I.openStrip := fun c r => by
    unfold onSphere
    rw [hpt]
    exact image_subset_image_iff OnePoint.coe_injective
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hF.1 t ht hst
  have hab := h9.trans h10
  have hC := N4_5B.simple_part hA h8.le hab h11.le
  obtain ⟨u, v, hu, huv, hv, e⟩ := subarc_eq hA h8.le hab h11.le h12
  obtain ⟨τ, hτ, hrun, hback⟩ := time_in hA hC h8.le h9 h10 h11.le (subarc_refl _)
  obtain ⟨c', z', δ', η', ε', a', b', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
    hh c z δ η ε h1 h2 (by rw [← hpt]; exact h6) h3 h4 h5 ((hsp _ _).1 h7) _ _ rfl hC ⟨u, v, hu, huv, hv, e⟩ τ hτ r hr
  obtain ⟨a₁, b₁, k1, k2, k3, k4, k5⟩ := hback a' b' g9 g10 g11 g12
  obtain ⟨a₂, b₂, l1, l2, l3, l4, l5⟩ := trim ht k2 k3 (N63_1Fin.subarc_trans k5 g13)
  exact ⟨c', z', δ', η', ε', a₂, b₂, g1, g2, g3, g4, g5, by rw [hpt]; exact g6, (hsp _ _).2 g7, (g8.trans (by rw [hrun])).trans hrN,
    l1, l2, l3, l4, l5⟩

/-- The turned half disc is near the height. -/
theorem turn_near {c ε y₀ r : ℝ} (h : ε + |c - y₀| < r) {ζ : ℂ} (hζ : ‖ζ + c‖ < ε) : -Complex.I * ζ ∈ ball ((y₀:ℂ) * Complex.I) r := by
  rw [mem_ball_iff_norm]
  have e : -Complex.I * ζ - (y₀:ℂ) * Complex.I = -Complex.I * (ζ + c) + ((c - y₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- The clause of the edge. -/
theorem near_base (hM : 0 < I.modulus) {j : Bool} {h : Fld I.window} (hh : Edges p I j h) {A : Curve} (hA : A.Simple) (hs : A.start = I.start j)
    (htr : A.trace ⊆ I.strip ∪ I.base) (hF : I.follows p h j A) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hst : A.run t ∈ I.base) {N : Set ℂ}
    (hN : N ∈ 𝓝 (value (A.run t))) :
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
        (∀ ζ : ℂ, 0 < ζ.im → ‖ζ + ((c : ℝ) : ℂ)‖ < ε → -Complex.I * ζ ∈ N) ∧
        ((t = 0 ∧ a = 0 ∧ y = if j then I.force else I.driver) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p j)).ready ∧ t < b ∧ b < 1 ∧
          (A.part a b).subarc (I.edgeLine p j c ε y h) := by
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hF.2 t ht hst
  have hε : (0:ℝ) < ε := by exact_mod_cast h1
  obtain ⟨w₀, hw0, hw1⟩ := hst
  obtain ⟨y₀, rfl⟩ : ∃ y₀ : ℝ, w₀ = y₀ * Complex.I := ⟨w₀.im, by apply Complex.ext <;> simp [show w₀.re = 0 from hw0]⟩
  have hval : value (A.run t) = y₀ * Complex.I := by rw [← hw1]; rfl
  rw [hval] at hrN
  rcases h4 with ⟨rfl, rfl, hy⟩ | ⟨ha, hat, x, rfl⟩
  · -- the start
    have hy0 : y₀ = y := by
      have e1 : pt ((y₀:ℂ) * Complex.I) = pt ((y:ℂ) * Complex.I) := by
        rw [hw1, show A.run 0 = I.start j from hs, hy]; cases j <;> rfl
      have e2 := OnePoint.coe_injective e1
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero e2)
    subst hy0
    obtain ⟨c', ε', e0, e1, e2, e3, e4⟩ := small_disc h3 hr
    have e5 : |y₀ - (c':ℝ)| < ε' := by linarith
    obtain ⟨g1, g2, g3, g4⟩ := hh.2 c ε c' ε' hε h2 e0 e2 y₀ (Or.inl hy) e5 h5
    -- the time for which `A` stays in the small half disc
    obtain ⟨p₁, q₁, m1, m2, m3, m4, g, m5, m6, m7, m8, m9, m10, -⟩ := N79_1Nest.piece_change hA g2 le_rfl h6 h7.le h8
    have hp0 : p₁ = 0 := g2 ⟨m1, m2.le.trans m3⟩ ⟨le_rfl, zero_le_one⟩ (by rw [m4, g3, hw1])
    subst hp0
    have hcont : ContinuousOn (fun s => value (A.run s)) (Icc 0 1) := N79_1Gwg.run_contOn hM htr
    have hnear : ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] 0, value (A.run s) ∈ ball ((c':ℂ) * Complex.I) ε' := by
      refine (hcont 0 ⟨le_rfl, zero_le_one⟩).eventually (isOpen_ball.mem_nhds ?_)
      change value (A.run 0) ∈ _
      rw [hval, mem_ball_iff_norm, show (y₀:ℂ) * Complex.I - (c':ℂ) * Complex.I = ((y₀ - (c':ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact e5
    obtain ⟨κ, hκ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
    set x₀ := min (κ / 2) (b / 2) with hx0
    have k0 : 0 < x₀ := lt_min (by linarith) (by linarith)
    have k1 : x₀ < b := (min_le_right _ _).trans_lt (by linarith)
    have k2 : x₀ < κ := (min_le_left _ _).trans_lt (by linarith)
    have i0 : (0:ℝ) ∈ Icc (0:ℝ) b := ⟨le_rfl, h6.le⟩
    have ix : x₀ ∈ Icc (0:ℝ) b := ⟨k0.le, k1.le⟩
    have hgpos : 0 < g x₀ := m5 ▸ m8 i0 ix k0
    have hg1 : g x₀ ≤ 1 := (m9 ix).2.trans m3
    have himg : g '' Icc 0 x₀ = Icc 0 (g x₀) := by
      have hsub : Icc (0:ℝ) x₀ ⊆ Icc 0 b := Icc_subset_Icc_right k1.le
      have := (m7.mono hsub).image_Icc_of_monotoneOn k0.le (m8.monotoneOn.mono hsub)
      rwa [m5] at this
    have hle : g x₀ ≤ (I.edgeLine p j c ε y₀ h).firstTime (capOut c' ε') := by
      refine le_firstTime hg1 fun u hu hcap => ?_
      obtain ⟨s, hs', rfl⟩ : u ∈ g '' Icc 0 x₀ := by rw [himg]; exact ⟨hu.1, hu.2.le⟩
      have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs'.1, hs'.2.trans (k1.le.trans h7.le)⟩
      rw [m10 s ⟨hs'.1, hs'.2.trans k1.le⟩] at hcap
      have hl := N79_1Gwg.run_left hM htr hs1
      refine hcap ⟨value (A.run s), ⟨hl.1.1, ?_⟩, hl.2⟩
      have hb' := hball (a := s) ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs'.1]; linarith [hs'.2], hs1⟩
      exact mem_ball_iff_norm.1 hb'
    have hpart : A.part 0 x₀ = (I.edgeLine p j c ε y₀ h).part 0 (g x₀) := by
      refine N79_1Nest.part_eq_part hA g2 ⟨k0, k1.le.trans h7.le⟩ ⟨hgpos, hg1⟩ ?_ (by rw [g3, hw1])
      rw [← himg, image_image]
      exact image_congr fun s hs' => (m10 s ⟨hs'.1, hs'.2.trans k1.le⟩).symm
    refine ⟨c', ε', y₀, 0, x₀, by exact_mod_cast e0, by linarith, e5, fun ζ _ hζ => hrN (turn_near (c := c') e4 hζ), Or.inl ⟨rfl, rfl, hy⟩, g1, k0,
      k1.trans h7, ?_⟩
    rw [g4, hpart]
    set L := I.edgeLine p j c ε y₀ h
    exact part_subarc L le_rfl hgpos.le hle (hgpos.trans_le hle)
  · -- a later contact
    have ht0 : t ∈ Ioo (0:ℝ) 1 := ⟨ha.trans hat, ht.2⟩
    obtain ⟨hL, hcov⟩ := hh.1 c ε x hε h2 h3 h5
    obtain ⟨τ, hτ, hrun, hback⟩ := time_in hA hL ha.le hat h6 h7.le h8
    obtain ⟨hy0, hsm⟩ := hcov τ hτ y₀ (hrun.trans hw1.symm)
    obtain ⟨c', ε', e0, e1, e2, e3, e4⟩ := small_disc hy0 hr
    obtain ⟨y', f1, f2, f3, a', b', f4, f5, f6, f7, f8⟩ := hsm (ε' / 4) (by linarith)
    have e6 : |(y':ℝ) - c'| + ε' / 4 ≤ ε' := by
      have := abs_sub_le (y':ℝ) y₀ c'
      linarith
    obtain ⟨g1, -, -, g4⟩ := hh.2 c ε c' ε' hε h2 e0 e2 y' (Or.inr ⟨y', rfl⟩) (by linarith) f3
    obtain ⟨a₁, b₁, k1, k2, k3, k4, k5⟩ := hback a' b' f4 f5 f6 f7
    have hsub : ((I.edgeLine p j c ε y' h).through (capOut y' (ε' / 4))).subarc (I.edgeLine p j c' ε' y' h) := by
      rw [g4]; exact through_subarc _ (capOut_sub e6)
    obtain ⟨a₂, b₂, l1, l2, l3, l4, l5⟩ := trim ht0 k2 k3 (N63_1Fin.subarc_trans (N63_1Fin.subarc_trans k5 f8) hsub)
    exact ⟨c', ε', y', a₂, b₂, by exact_mod_cast e0, by linarith, by linarith, fun ζ _ hζ => hrN (turn_near (c := c') e4 hζ),
      Or.inr ⟨l1, l2, y', rfl⟩, g1, l3, l4, l5⟩

/-- **Both lines in windows as small as one likes.** -/
theorem near_both (hR : RayStep) (hCov : CoverHalf) : ∀ p : PairParameters, p.good → ∀ I : AnnularCut, I.marked → I.separated →
    ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (A : Curve), I.lineBefore p h s A → FollowsNear p I h s A := by
  intro p hp I hI _
  filter_upwards [ae_all_iff.2 fun s : Bool => ae_rays hR hp hI s, ae_all_iff.2 fun s : Bool => ae_edges hCov hp hI s] with h h1 h2 s A hA
  exact ⟨fun t ht hst N hN => near_strip (h1 s) hA.1 hA.2.2.2.2 ht hst hN, fun t ht hst N hN =>
    near_base hI.2.2.2.1 (h2 s) hA.1 hA.2.1 hA.2.2.2.1 hA.2.2.2.2 ht hst hN⟩

/-- `NearStep`: the first line. -/
theorem nearStep_of (hR : RayStep) (hCov : CoverHalf) : NearStep := fun p hp I hI hs =>
  (near_both hR hCov p hp I hI hs).mono fun _ hh A hA => hh false A hA

/-- **`NearLines` from `RayStep` and `CoverHalf`.** -/
theorem nearLines_of_ray (hR : RayStep) (hCov : CoverHalf) : N79_1Rul.Loc.NearLines :=
  N79_1Rul.Loc.nearLines_of_before (near_both hR hCov)

end IGBlueprint.Lib.N79_1Clo

#print axioms IGBlueprint.Lib.N79_1Clo.nearLines_of_ray
#print axioms IGBlueprint.Lib.N79_1Clo.nearStep_of
