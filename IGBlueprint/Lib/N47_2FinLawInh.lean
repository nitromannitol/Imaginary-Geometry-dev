import IGBlueprint.Lib.N47_2FinLawFit
import IGBlueprint.Lib.N47_2FinLawWor

/-!
# Node 47.2, step `LawStep`: the data on the sides of a cell in the disc

`cell_inherits`: the data of the word of a code, dilated, with enough marks, are inherited from the word of the round chart. The two
walks are the only other sides: there the cumulative is critical.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie

variable {d : Candidate} {u : ℂ} {f : SphereMap} {q : Curve} {Z : BankPair} {Y : Curve} {l : ℂ → ℝ} {L : ℂ → ℂ → ℝ}
  {K : ℝ} {p : Word × ℝ} {n : ℕ} {c : Cod} {ρ : ℝ} {b : Steps} {D : Chamber} {w : Word}

theorem front_iff {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ frontier half ↔ z.im = 0 := by
  constructor
  · intro h
    by_contra h1
    exact N19_1Rep.frontier_not_half h ⟨z, lt_of_le_of_ne hz (Ne.symm h1), rfl⟩
  · intro h
    have e : z = (z.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h)
    rw [e]; exact N17_2Far.pt_real_mem _

theorem outer_valid (K : ℝ) (v : Word) : (v.outerSteps K).valid := N47_2Fin.outS_eq K v ▸ N19_1Cor.outS_valid

/-- A free interval around a point off the marks. -/
theorem free_near {F : Finset ℝ} {s : Side} {t : ℝ} (ht : t ∈ s.ray) (hF : t ∉ F) :
    ∃ p q : ℝ, p < t ∧ t < q ∧ Icc p q ⊆ s.ray ∧ Disjoint (Icc p q) (F : Set ℝ) := by
  have h1 : IsOpen (s.ray ∩ (F : Set ℝ)ᶜ) := (N14_1.isOpen_ray s).inter F.finite_toSet.isClosed.isOpen_compl
  obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1 t ⟨ht, hF⟩
  have h3 : Icc (t - ε / 2) (t + ε / 2) ⊆ s.ray ∩ (F : Set ℝ)ᶜ := fun x hx => h2 (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  exact ⟨t - ε / 2, t + ε / 2, by linarith, by linarith, fun x hx => (h3 hx).1, disjoint_left.2 fun x hx h => (h3 hx).2 h⟩

namespace Stp

variable (h : Stp d u f q Z Y l) (hc : Rel K p (Z .left) (Z .right) n c)
include h hc

/-- The sides of a cell do not return to the origin. -/
theorem side_ne {t : ℝ} (ht : t ≠ 0) : c.f t ≠ 0 := by
  intro e
  obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or ht
  have hL := h.half_walk .left
  have hR := h.half_walk .right
  have h1 := hc.geom.times hL.1 hR.1 s (x := 0) (y := t) (by rw [mul_zero]) hs.le (by rw [abs_zero]; exact abs_pos.2 ht)
  have h2 : (s.select (Z .left) (Z .right)).run 0 = pt (c.f t) := by
    rw [e]; cases s; exacts [hL.2.1, hR.2.1]
  exact absurd h1 (not_lt.2 ((N4_1.firstTime_le ⟨le_rfl, zero_le_one⟩ h2).trans (N37_3.firstTime_mem _ _).1))

/-- The chart on the real sides. -/
theorem side_real {t : ℝ} (ht : t ≠ 0) (hi : (c.f t).im = 0) : ∃ y : ℝ, c.f t = ((c.f t).re : ℂ) ∧ (c.f t).re ≠ 0 ∧
    f (realPt (c.f t).re) = realPt y ∧ realPt y ∉ q.trace ∧ Gx d f (c.f t) = ((y + root d : ℝ) : ℂ) := by
  have e : c.f t = ((c.f t).re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hi)
  have h0 : (c.f t).re ≠ 0 := fun h1 => h.side_ne hc ht (by rw [e, h1, Complex.ofReal_zero])
  have h2 : realPt (c.f t).re ∈ N42_1Fin.Seen f q := by
    have := h.code_seen hc (real_cl t)
    rw [e] at this; exact this
  rcases h.geo.seen_cases h2 with ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨s, x, -, y, -, hx, hy, hn⟩
  · exact absurd h3 (N7_3Fin.realPt_not_half _)
  · exact absurd h3 (N42_1Fin.realPt_ne_pole _)
  · exact absurd (Complex.ofReal_injective (OnePoint.coe_injective (h3.trans N7_3Fin.realPt_zero.symm))) h0
  · refine ⟨y, e, h0, hy, hy ▸ hn, ?_⟩
    have h4 : localCoord f (c.f t) = y := by
      show value (f (pt (c.f t))) = y
      rw [e]
      show value (f (realPt (c.f t).re)) = y
      rw [hy]; rfl
    show localCoord f (c.f t) + (root d : ℂ) = _
    rw [h4, Complex.ofReal_add]

/-- The chart on the sides. -/
theorem side_im {t : ℝ} (ht : t ≠ 0) : (Gx d f (c.f t)).im = 0 ↔ (c.f t).im = 0 := by
  constructor
  · intro h1
    by_contra h2
    have h3 : c.f t ∈ H := lt_of_le_of_ne (hc.geom.gim (real_cl t)) (Ne.symm h2)
    exact (h.farx.up h3).ne' h1
  · intro h1
    obtain ⟨y, -, -, -, -, e⟩ := h.side_real hc ht h1
    rw [e, Complex.ofReal_im]

theorem side_inj {t t' : ℝ} (e : Gx d f (c.f t) = Gx d f (c.f t')) : t = t' := by
  have h1 := h.gx_inj (code_cl hc (real_cl t)) (code_cl hc (real_cl t')) (h.code_seen hc (real_cl t)) (h.code_seen hc (real_cl t')) e
  exact Complex.ofReal_injective (hc.geom.ginj (real_cl t) (real_cl t') h1)

theorem side_front (hρ : 0 < ρ) {x : ℝ} (hx : x ≠ 0) :
    (cellAt d u f L c ρ b).chart u (realPt x) ∈ frontier half ↔ (c.f ((ρ * x : ℝ) : ℂ)).im = 0 := by
  have h1 := h.cell_chart (L := L) (b := b) hc hρ (real_cl x)
  have h2 : ((ρ * x : ℝ) : ℂ) = (ρ : ℂ) * (x : ℂ) := Complex.ofReal_mul _ _
  rw [← h2] at h1
  have h3 : (cellAt d u f L c ρ b).chart u (realPt x) = pt (Gx d f (c.f ((ρ * x : ℝ) : ℂ))) := h1
  rw [h3, ← h.side_im hc (mul_ne_zero hρ.ne' hx)]
  refine front_iff ?_
  have h4 := h.farx.hol
  rcases (hc.geom.gim (real_cl (ρ * x))).lt_or_eq with h5 | h5
  · exact (h.farx.up h5).le
  · exact ((h.side_im hc (mul_ne_zero hρ.ne' hx)).2 h5.symm).ge

/-- **The two kinds of sides.** -/
theorem side_cases (hρ : 0 < ρ) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hn : ρ * x ∉ (c.v.outerSteps K).changes) :
    (x ∈ (cellAt d u f L c ρ b).genuine u ∧ (c.f ((ρ * x : ℝ) : ℂ)).im = 0 ∧
      (c.v.outerSteps K).value (ρ * x) = (tipB K p).value (c.f ((ρ * x : ℝ) : ℂ)).re) ∨
    (x ∉ closure ((cellAt d u f L c ρ b).genuine u) ∧ (c.v.outerSteps K).value (ρ * x) = -s.sign * lam K) := by
  have hx' : ρ * x ∈ s.ray := by
    have h1 : 0 < s.sign * x := hx
    show 0 < s.sign * (ρ * x)
    rw [mul_left_comm]; exact mul_pos hρ h1
  obtain ⟨a, a', h1, h2, h3, h4⟩ := free_near hx' hn
  have hO : IsOpen {t : ℝ | ρ * t ∈ Ioo a a'} := isOpen_Ioo.preimage (continuous_const.mul continuous_id)
  have hne : ∀ t, ρ * t ∈ Ioo a a' → t ≠ 0 := fun t ht e => by
    have h5 : 0 < s.sign * (ρ * t) := h3 (Ioo_subset_Icc_self ht)
    rw [e, mul_zero, mul_zero] at h5; exact lt_irrefl _ h5
  rcases hc.wrd s a a' (h1.trans h2) h3 h4 with h5 | ⟨h5, h6⟩
  · have h7 := h5 _ ⟨h1.le, h2.le⟩
    refine Or.inl ⟨mem_interior.2 ⟨_, fun t ht => (h.side_front hc hρ (hne t ht)).2 (h5 _ (Ioo_subset_Icc_self ht)).1, hO, h1, h2⟩, h7.1, h7.2.2⟩
  · refine Or.inr ⟨fun h7 => ?_, h6 _ ⟨h1.le, h2.le⟩⟩
    obtain ⟨t, ht, hj⟩ := _root_.mem_closure_iff.1 h7 _ hO ⟨h1, h2⟩
    have hW : IsOpen ({t : ℝ | ρ * t ∈ Ioo a a'} ∩ (cellAt d u f L c ρ b).genuine u) := hO.inter isOpen_interior
    obtain ⟨ε, hε, h8⟩ := Metric.isOpen_iff.1 hW t ⟨ht, hj⟩
    rw [Real.ball_eq_Ioo] at h8
    have e1 : t - ε / 2 ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    have e2 : t + ε / 2 ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    obtain ⟨x', hx', hi⟩ := h5 (ρ * (t - ε / 2)) (ρ * (t + ε / 2)) (h8 e1).1.1.le
      (mul_lt_mul_of_pos_left (by linarith) hρ) (h8 e2).1.2.le
    have h9 : x' / ρ ∈ Ioo (t - ε) (t + ε) := by
      constructor
      · rw [lt_div_iff₀ hρ]; nlinarith [hx'.1]
      · rw [div_lt_iff₀ hρ]; nlinarith [hx'.2]
    have h11 : (cellAt d u f L c ρ b).chart u (realPt (x' / ρ)) ∈ frontier half := by
      have h12 := (h8 h9).2
      unfold RoundCell.genuine at h12
      have h13 := interior_subset (s := {x : ℝ | (cellAt d u f L c ρ b).chart u (realPt x) ∈ frontier half}) h12
      exact h13
    have h10 := (h.side_front hc hρ (hne _ (h8 h9).1)).1 h11
    rw [mul_div_cancel₀ _ hρ.ne'] at h10
    exact hi.ne' h10

/-- **The data of the cell are inherited.** -/
theorem cell_inherits (hK : 4 < K) (hρ : 0 < ρ) (hE : ∃ E : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E → ∀ y, f (realPt t) = realPt y → realPt y ∉ q.trace →
      (tipB K p).value t = (w.outerSteps K).value (y + root d)) :
    ∃ b : Steps, (∀ x, b.value x = (c.v.outerSteps K).value (ρ * x)) ∧ b.valid ∧ (∀ x ∉ b.changes, x ≠ 0 ∧ ρ * x ∉ (c.v.outerSteps K).changes) ∧
      ∀ L, (cellAt d u f L c ρ b).inherits K w u := by
  obtain ⟨E, hE⟩ := hE
  have hK0 : 0 < K := by linarith
  have hl : 0 < lam K := N17_1Fin.lam_pos hK0
  have hγ : Function.Injective fun x : ℝ => Gx d f (c.f ((ρ * x : ℝ) : ℂ)) := fun x y e => mul_left_cancel₀ hρ.ne' (h.side_inj hc e)
  have hδ : Function.Injective fun x : ℝ => c.f ((ρ * x : ℝ) : ℂ) := fun x y e => hγ (congrArg (Gx d f) e)
  have hμ : Function.Injective fun x : ℝ => ρ * x := fun x y e => mul_left_cancel₀ hρ.ne' e
  have hfin : ({0} ∪ (fun x : ℝ => ρ * x) ⁻¹' ((c.v.outerSteps K).changes : Set ℝ) ∪
      (fun x : ℝ => c.f ((ρ * x : ℝ) : ℂ)) ⁻¹' ((fun t : ℝ => (t : ℂ)) '' (E : Set ℝ)) ∪
      (fun x : ℝ => Gx d f (c.f ((ρ * x : ℝ) : ℂ))) ⁻¹' ((fun t : ℝ => (t : ℂ)) '' ((w.outerSteps K).changes : Set ℝ))).Finite :=
    (((finite_singleton _).union (((Finset.finite_toSet _)).preimage hμ.injOn)).union
      (((Finset.finite_toSet _).image _).preimage hδ.injOn)).union (((Finset.finite_toSet _).image _).preimage hγ.injOn)
  set b : Steps := ⟨fun x => (c.v.outerSteps K).value (ρ * x), hfin.toFinset⟩ with hb
  have hoff : ∀ x ∉ b.changes, x ≠ 0 ∧ ρ * x ∉ (c.v.outerSteps K).changes ∧ (∀ t ∈ E, c.f ((ρ * x : ℝ) : ℂ) ≠ t) ∧
      ∀ y ∈ (w.outerSteps K).changes, Gx d f (c.f ((ρ * x : ℝ) : ℂ)) ≠ y := fun x hx => by
    have h1 := fun h => hx (hfin.mem_toFinset.2 h)
    refine ⟨fun e => h1 (Or.inl (Or.inl (Or.inl e))), fun e => h1 (Or.inl (Or.inl (Or.inr e))), fun t ht e => h1 (Or.inl (Or.inr ⟨t, ht, e.symm⟩)),
      fun y hy e => h1 (Or.inr ⟨y, hy, e.symm⟩)⟩
  have hbv : b.valid := fun x hx => by
    have h1 := outer_valid K c.v (ρ * x) (hoff x hx).2.1
    exact (((continuous_const.mul continuous_id).tendsto x).eventually h1 :)
  have hside : ∀ x : ℝ, x ≠ 0 → ∃ s : Side, x ∈ s.ray := fun x hx => N9_3Fin.sign_pos_or hx
  have hbd : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ b.changes →
      -(lam K * (crit K + 3)) < s.sign * b.value x ∧ s.sign * b.value x ≤ -lam K := fun s x hx hn => by
    have hx' : ρ * x ∈ s.ray := by
      have h1 : 0 < s.sign * x := hx
      show 0 < s.sign * (ρ * x)
      rw [mul_left_comm]; exact mul_pos hρ h1
    have h1 := N47_2Fin.outer_value (K := K) hc.leg.1 hx' (hoff x hn).2.1
    have h2 : π * chi (dual K) = (crit K + 2) * lam K := N17_1Fin.chi_crit hK0
    have h3 := hc.leg.2 s.opp |ρ * x|⁻¹ (inv_nonneg.2 (abs_nonneg _))
    have h4 := hc.fil s.opp |ρ * x|⁻¹ (inv_nonneg.2 (abs_nonneg _))
    show -(lam K * (crit K + 3)) < s.sign * (c.v.outerSteps K).value (ρ * x) ∧ s.sign * (c.v.outerSteps K).value (ρ * x) ≤ -lam K
    rw [h1, h2]
    constructor <;> nlinarith
  have hfill : (b.innerWord K).filling K := by
    rw [N47_2Fin.Wal.inner_eq]
    refine N19_1Cor.fill_of_bounds hK0 hbv b.changes.finite_toSet (fun ξ hξ hn => ?_) fun ξ hξ hn => ?_
    · have h1 := hbd .left ξ (by show 0 < (-1 : ℝ) * ξ; linarith) hn
      have h2 : Side.left.sign = -1 := rfl
      rw [h2] at h1
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · have h1 := hbd .right ξ (by show 0 < (1 : ℝ) * ξ; linarith) hn
      have h2 : Side.right.sign = 1 := rfl
      rw [h2, one_mul] at h1
      exact h1
  -- off the genuine sides the cumulative is critical
  have hcum : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ b.changes → b.value x = -s.sign * lam K → (b.innerWord K).cum s.opp |x⁻¹| = crit K :=
    fun s x hx hn hv => by
      have h1 := inner_cum (K := K) hK0 hbv hx (fun h2 => by
        rcases Finset.mem_insert.1 h2 with h3 | h3
        · exact neg_ne_zero.2 (inv_ne_zero (hoff x hn).1) h3
        · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h3
          exact hn (inv_injective (neg_injective e) ▸ hy))
      rw [abs_inv, h1, hv]
      have h2 : s.sign * (-s.sign * lam K) / lam K = -1 := by
        rw [← mul_assoc, mul_neg, sign_sq]; field_simp
      rw [h2]; ring
  refine ⟨b, fun x => rfl, hbv, fun x hx => ⟨(hoff x hx).1, (hoff x hx).2.1⟩, fun L => ?_⟩
  have hcase := fun (s : Side) (x : ℝ) (hx : x ∈ s.ray) (hn : x ∉ b.changes) => h.side_cases (L := L) (b := b) hc hρ hx (hoff x hn).2.1
  refine ⟨hbv, hfill.1, hfill.2, fun x hx => ?_, fun x hx y hy => ⟨fun hyc => ?_, fun hn => ?_⟩, fun s x hx hn hj => ?_, fun hj => ?_⟩
  · by_contra hn
    obtain ⟨s, hs⟩ := hside x (hoff x hn).1
    rcases hcase s x hs hn with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hx.2 (by rw [RoundCell.genuine, interior_interior]; exact h1)
    · exact h1 hx.1
  · by_contra hn
    refine (hoff x hn).2.2.2 y hyc ?_
    have h1 := h.cell_chart (L := L) (b := b) hc hρ (real_cl x)
    rw [← Complex.ofReal_mul] at h1
    exact OnePoint.coe_injective (h1.symm.trans hy)
  · obtain ⟨s, hs⟩ := hside x (hoff x hn).1
    rcases hcase s x hs hn with ⟨-, h1, h2⟩ | ⟨h1, -⟩
    · obtain ⟨y', e1, e2, e3, e4, e5⟩ := h.side_real hc (mul_ne_zero hρ.ne' (hoff x hn).1) h1
      have h3 := h.cell_chart (L := L) (b := b) hc hρ (real_cl x)
      rw [← Complex.ofReal_mul] at h3
      have h4 : ((y' + root d : ℝ) : ℂ) = y := e5.symm.trans (OnePoint.coe_injective (h3.symm.trans hy))
      show (c.v.outerSteps K).value (ρ * x) = _
      rw [h2, hE _ e2 (fun h5 => (hoff x hn).2.2.1 _ h5 e1) y' e3 e4, Complex.ofReal_injective h4]
    · exact absurd (subset_closure hx) h1
  · rcases hcase s x hx hn with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd h1 hj
    · exact ⟨h1, hcum s x hx hn h1⟩
  · have ho := N47_2Fin.Wal.inner_ordered (K := K) b
    have ha := N3_2.ordered_adj (crit K) (crit K)
    show chordal K (b.innerWord K) = chordal K (.adjacent (crit K) (crit K))
    rw [← N15_6.paired_fst hK0 ho, ← N15_6.paired_fst hK0 ha]
    congr 1
    have hinv : Function.Injective fun y : ℝ => -y⁻¹ := fun a b h => inv_injective (neg_injective h)
    refine N33_1FinBd.paired_eq_of_heights hK0 ho ha (S := {0} ∪ (b.innerWord K).marks ∪ (Word.adjacent (crit K) (crit K)).marks ∪
      (fun y : ℝ => -y⁻¹) ⁻¹' (b.changes : Set ℝ)) ((((finite_singleton _).union (marks_finite _)).union (marks_finite _)).union
        ((Finset.finite_toSet _).preimage hinv.injOn)) fun y hy => ?_
    simp only [mem_union, not_or, mem_singleton_iff, mem_preimage, Finset.mem_coe] at hy
    obtain ⟨⟨⟨y0, y1⟩, y2⟩, y3⟩ := hy
    obtain ⟨s, hs⟩ := hside _ (hoff _ y3).1
    have hy' : y ∈ s.opp.ray := by
      have h1 : 0 < s.sign * -y⁻¹ := hs
      show 0 < s.opp.sign * y
      have h2 : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
      have h3 : s.opp.sign * y = s.sign * -y⁻¹ * y ^ 2 := by rw [h2]; field_simp
      rw [h3]; positivity
    have h4 : (b.innerWord K).cum s.opp |y| = crit K := by
      rcases hcase s _ hs y3 with ⟨h1, -⟩ | ⟨-, h1⟩
      · have hj' : (cellAt d u f L c ρ b).genuine u = ∅ := hj
        rw [hj'] at h1; exact absurd h1 (notMem_empty _)
      · have := hcum s _ hs y3 h1
        rwa [inv_neg, inv_inv, abs_neg] at this
    rw [N42_1Fin.heights_cum ho hy' y1, N42_1Fin.heights_cum ha hy' y2, h4, N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)]
    cases s <;> rfl

end Stp

end IGBlueprint.Lib.N47_2FinLaw
