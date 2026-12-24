import IGBlueprint.Lib.N11_4AvgUni
import IGBlueprint.Lib.N11_4RomFar

/-!
# Node 11.4, the arrival gates: the disc of one mark, with constants which do not depend on the key

`side_uniform`: for every key the mark on the side `s` has a disc chart whose inner half disc holds the component of the mark over
the levels from `5L` on, whose disc keeps off the component of the end over the levels up to `4L`, and whose gate has a width
and a level which are bounded by constants of the junction.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Avg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4FrG (radius_params)
open IGBlueprint.Lib.N11_4Rga (Dsk Apart Serves lsph relC relC_pos uniform fin_lower fin_upper chain mem_ball_I)

/-- What the disc chart `L` with the radius `ρ` and the width `α` does for the mark on the side `s`. -/
structure Cap (J : Junction) (a : ChordData) (b : Side → ℝ) (s : Side) (δ H : ℝ) (L : ℂ → ℂ) (ρ α : ℝ) : Prop where
  dsc : Dsc L
  mark : L 0 = (s.sign * b s : ℝ)
  pos : 0 < ρ
  lt : ρ < 1
  wpos : 0 < α
  wle : α ≤ 1
  out : ρ * Real.exp (4 * Real.pi * α) < 1
  off : Disjoint (Tn J a) (lsph L '' ball 0 1)
  hold : ∀ p ∈ Wn J a b s, ∃ w : ℂ, 0 ≤ w.im ∧ ‖w‖ < inr ρ α ∧ lsph L w = p
  wide : δ ≤ α
  der : δ ≤ ‖deriv (localCoord a.f) (L (ρ * I))‖ * (‖deriv L (ρ * I)‖ * (ρ * Real.pi)) / ‖localCoord a.f (L (ρ * I))‖
  lev : |Real.log ‖localCoord a.f (L (ρ * I))‖| ≤ H

theorem side_uniform {J : Junction} (hJ : J.OK) (s : Side) : ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧
    ∀ (r : Side → ℝ) (k : Key) (a : ChordData) (b ℓ : Side → ℝ), SlitKey J k → SlitDomain J k → SlitChart J r k a b ℓ →
      ∃ L ρ α, Cap J a b s δ H L ρ α := by
  obtain ⟨P, σ, B, O, A, V, P', X⟩ := corner_place hJ (t := (departSide J.e (arriveSide J.e s)).sign)
    (by cases departSide J.e (arriveSide J.e s) <;> simp [Side.sign])
  have hσ := X.pos
  obtain ⟨u₁, E₁, c₀, c₁, h1, hc, h1O, h1S⟩ := R11w.Rom.sep_fn (O5_closed J) (isClosed_closure : IsClosed (S4 J)) (O5_S4 hJ)
  obtain ⟨u₂, E₂, b₀, b₁, h2, hb, h2B, h2O⟩ := R11w.Rom.sep_fn X.bclosed X.oopen.isClosed_compl
    (disjoint_left.2 fun p hp hn => hn (X.sub hp))
  obtain ⟨ι, hι, L, R, hL, hserve⟩ := uniform (relC_pos E₁)
  choose ρ α hρ hρ1 ha ha1 hout hin hrρ using fun i => radius_params (hL i).2.1 (hL i).2.2.1
  set q : ι → ℂ := fun i => L i (ρ i * I) with hq
  have hqb : ∀ i, (ρ i : ℂ) * I ∈ ball (0 : ℂ) 1 := fun i => mem_ball_I (hρ i) (hρ1 i)
  have hqi : ∀ i, 0 < (q i).im := fun i => ((hL i).1.up _ (hqb i)).2 (by simpa using hρ i)
  have hdL : ∀ i, 0 < ‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi) := fun i => mul_pos (norm_pos_iff.2
    (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (hL i).1.diff (hL i).1.inj (hqb i))) (mul_pos (hρ i) Real.pi_pos)
  obtain ⟨m1, hm1, hm1'⟩ := fin_lower (fun i => (q i).im) hqi
  obtain ⟨m2, hm2, hm2'⟩ := fin_lower _ hdL
  obtain ⟨m3, hm3, hm3'⟩ := fin_lower α ha
  obtain ⟨M, hM1, hM⟩ := fin_upper fun i => ‖q i‖
  have hκ : 0 < relC E₂ * relC E₁ := mul_pos (relC_pos _) (relC_pos _)
  obtain ⟨K, hK1, hK⟩ := chain (m := min m1 (relC E₂ * relC E₁)) (R := M) (lt_min hm1 hκ) (by linarith)
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < ‖P‖ := norm_pos_iff.2 X.ne
  refine ⟨min m3 (σ / 2 / K * m2 / (K * ‖P‖)), Real.log K + |Real.log ‖P‖| + 1, lt_min hm3 (by positivity),
    by have := Real.log_nonneg hK1; positivity, fun r k a b ℓ hk hd C => ?_⟩
  obtain ⟨l, z, T', W', hl, hz, hzP, hzl, hzi, hA, hser⟩ := scaled₂ hJ hk hd C (s := s) rfl X h1 hc h1O h1S h2 hb h2B
    (fun p hp => h2O p hp)
  obtain ⟨i, hi⟩ := hserve _ _ hA
  obtain ⟨hoff, hhold⟩ := hser _ _ hi
  have hreg : a.f '' half = (acut J k)ᶜ := C.region
  obtain ⟨n1, n2, n3⟩ := center_bounds₂ hl hσ C.good hz hzP (hreg ▸ X.ball k hk) hzl (hqi i) fun g g1 g2 g3 => by
    have i1 : min m1 (relC E₂ * relC E₁) ≤ ((l : ℂ)⁻¹ * (z - (s.sign * b s : ℝ))).im := by
      refine (min_le_right _ _).trans ?_
      rw [← ofReal_inv, im_ofReal_mul, ← div_eq_inv_mul, le_div_iff₀ hl, sub_im, ofReal_im, sub_zero]
      linarith
    have i2 : min m1 (relC E₂ * relC E₁) ≤ (q i).im := (min_le_left _ _).trans (hm1' i)
    have i3 : ‖(l : ℂ)⁻¹ * (z - (s.sign * b s : ℝ))‖ ≤ M := by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl]
      nlinarith
    exact ⟨hK g g1 g2 g3 _ _ i1 i2 i3 (hM i), (hK g g1 g2 g3 _ _ i2 i1 (hM i) i3).1⟩
  set c : ℂ := ((s.sign * b s : ℝ) : ℂ) + (l : ℂ) * q i with hcdef
  have hfp : 0 < ‖localCoord a.f c‖ := by
    by_contra h
    have : ‖localCoord a.f c‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this, mul_zero] at n2
    linarith
  refine ⟨aff (s.sign * b s) l (L i), ρ i, α i, ⟨Dsc.of_dsk (hL i).1 hl _, ?_, hρ i, hρ1 i, ha i, ha1 i, hout i, hoff,
    fun p hp => ?_, (min_le_left _ _).trans (hm3' i), ?_, ?_⟩⟩
  · show ((s.sign * b s : ℝ) : ℂ) + (l : ℂ) * L i 0 = _
    rw [(hL i).1.zero, mul_zero, add_zero]
  · obtain ⟨w, hw, e⟩ := hhold p hp
    exact ⟨w, hw.1, hw.2.trans_lt (hin i), e⟩
  · refine (min_le_right _ _).trans ?_
    have e1 : deriv (aff (s.sign * b s) l (L i)) (ρ i * I) = l * deriv (L i) (ρ i * I) :=
      ((((hL i).1.diff.differentiableAt (isOpen_ball.mem_nhds (hqb i))).hasDerivAt.const_mul _).const_add _).deriv
    rw [e1, norm_mul, norm_real, Real.norm_of_nonneg hl.le]
    show _ ≤ ‖deriv (localCoord a.f) c‖ * (l * ‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi)) / ‖localCoord a.f c‖
    have e2 : ‖deriv (localCoord a.f) c‖ * (l * ‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi)) =
      ‖deriv (localCoord a.f) c‖ * l * (‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi)) := by ring
    rw [e2]
    have h5 : σ / 2 / K ≤ ‖deriv (localCoord a.f) c‖ * l := by rw [div_le_iff₀ hK0]; linarith
    exact div_le_div₀ (mul_nonneg (by positivity) (hdL i).le) (mul_le_mul h5 (hm2' i) hm2.le (by positivity)) hfp n1
  · show |Real.log ‖localCoord a.f c‖| ≤ _
    have l1 := Real.log_le_log hfp n1
    have l2 := Real.log_le_log hP0 n2
    rw [Real.log_mul hK0.ne' hP0.ne'] at l1
    rw [Real.log_mul hK0.ne' hfp.ne'] at l2
    have l3 := neg_abs_le (Real.log ‖P‖)
    have l4 := le_abs_self (Real.log ‖P‖)
    exact abs_le.2 ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N11_4Avg
