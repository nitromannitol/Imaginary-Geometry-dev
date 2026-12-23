import IGBlueprint.Lib.N9_4Clipped
import IGBlueprint.Lib.N13_1FinCts

/-! # 11.4, `density_record`: the density of two chords with comparable side derivatives

`density_near`: if at every mark the side derivatives of two middle chords agree up to a factor `K`, their
densities agree up to a factor which depends on the profile, `k` and `K`. The ordered ratios need no hypothesis:
they are at most the ratio of the two positions. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.R11w.Dns
open IGBlueprint IGBlueprint.Lib

theorem rpow_near {a b K : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : b ≤ K * a) (h2 : a ≤ K * b) (e : ℝ) :
    b ^ e ≤ K ^ |e| * a ^ e := by
  have hK : 0 < K := pos_of_mul_pos_left (hb.trans_le h1) ha.le
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he, ← Real.mul_rpow hK.le ha.le]
    exact Real.rpow_le_rpow hb.le h1 he
  · rw [abs_of_nonpos he, Real.rpow_neg hK.le, ← Real.inv_rpow hK.le, ← Real.mul_rpow (inv_pos.2 hK).le ha.le]
    refine Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.2 hK) ha) ?_ he
    rw [inv_mul_le_iff₀ hK]
    exact h2

/-- The position of a mark on its side. -/
def mark (p : Profile) (s : Side) (i : (p.wall s).Idx) : ℝ := s.sign * (p.wall s).pos i

theorem factor_near {p : Profile} (hp : p.valid) (hw : p.one = none) (k : ℝ) {K : ℝ} (hK : 0 < K) (s : Side) :
    ∃ M : ℝ, 0 < M ∧ ∀ c c' : Curve, Middle c → Middle c' →
      (∀ i, sideD c' (mark p s i) ≤ K * sideD c (mark p s i)) →
      (∀ i, sideD c (mark p s i) ≤ K * sideD c' (mark p s i)) →
      0 ≤ p.factor k s c' ∧ p.factor k s c' ≤ M * p.factor k s c := by
  set u := p.wall s with hu
  have req : p.required s := Or.inl hw
  have pos : ∀ i, 0 < u.pos i := (hp.1 s).2
  let e : u.Idx → ℝ := fun i => hExponent k (u.diff i) - hExponent k (u.protectedDiff i)
  let f : u.Idx → u.Idx → ℝ := fun i j => (u.diff i * u.diff j - u.protectedDiff i * u.protectedDiff j) / (2*k)
  let q : u.Idx → u.Idx → ℝ := fun i j => (1 - u.pos i / u.pos j)⁻¹
  have hq : ∀ i j, i < j → 1 ≤ q i j := by
    intro i j hij
    have h1 : u.pos i / u.pos j < 1 := (div_lt_one (pos j)).2 ((hp.1 s).1 hij)
    exact (one_le_inv₀ (by linarith)).2 (by linarith [div_pos (pos i) (pos j)])
  let B : u.Idx → u.Idx → ℝ := fun i j => if i < j then q i j ^ |f i j| else 1
  have hB : ∀ i j, 0 < B i j := by
    intro i j
    show 0 < if i < j then _ else (1:ℝ)
    split_ifs with h
    · exact Real.rpow_pos_of_pos (zero_lt_one.trans_le (hq i j h)) _
    · exact one_pos
  refine ⟨(∏ i, K ^ |e i|) * ∏ i, ∏ j, B i j, mul_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos hK _)
    (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hB i j), fun c c' hM hM' h1 h2 => ?_⟩
  have mid : ∀ {d : Curve}, Middle d → d ∈ N9_4.Mid p := fun {d} hd => (N9_4Fin.isMiddle_iff hw).2 hd
  have D : ∀ {d : Curve}, Middle d → ∀ i, 0 < sideD d (mark p s i) := fun hd i =>
    zero_lt_one.trans_le (N9_4.one_le_D hw (mid hd) (pos i))
  let P : Curve → u.Idx → u.Idx → ℝ := fun d i j => if i < j then
      (1 - sideRatio d (mark p s i) (mark p s j)) ^ f i j else 1
  have R : ∀ {d : Curve}, Middle d → ∀ i j, i < j → 0 < 1 - sideRatio d (mark p s i) (mark p s j) ∧
      1 - sideRatio d (mark p s i) (mark p s j) ≤ 1 ∧
      1 ≤ q i j * (1 - sideRatio d (mark p s i) (mark p s j)) := by
    intro d hd i j hij
    have h3 : 0 ≤ sideRatio d (mark p s i) (mark p s j) ∧
        sideRatio d (mark p s i) (mark p s j) ≤ u.pos i / u.pos j := N9_4.ratio_bounds hw (mid hd) (s := s) (pos i) ((hp.1 s).1 hij)
    have h4 : u.pos i / u.pos j < 1 := (div_lt_one (pos j)).2 ((hp.1 s).1 hij)
    refine ⟨?_, by linarith [h3.1], ?_⟩
    · linarith [h3.2]
    · show 1 ≤ (1 - u.pos i / u.pos j)⁻¹ * _
      rw [← div_eq_inv_mul, one_le_div (by linarith)]
      linarith [h3.2]
  have hP : ∀ {d : Curve}, Middle d → ∀ i j, 0 < P d i j := by
    intro d hd i j
    show 0 < if i < j then _ else (1:ℝ)
    split_ifs with h
    · exact Real.rpow_pos_of_pos (R hd i j h).1 _
    · exact one_pos
  have form : ∀ d, p.factor k s d = (∏ i, sideD d (mark p s i) ^ e i) * ∏ i, ∏ j, P d i j := by
    intro d
    unfold Profile.factor
    exact ite_eq_left req
  have a1 : ∏ i, sideD c' (mark p s i) ^ e i ≤ (∏ i, K ^ |e i|) * ∏ i, sideD c (mark p s i) ^ e i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => (Real.rpow_pos_of_pos (D hM' i) _).le)
      fun i _ => rpow_near (D hM i) (D hM' i) (h1 i) (h2 i) _
  have a2 : ∏ i, ∏ j, P c' i j ≤ (∏ i, ∏ j, B i j) * ∏ i, ∏ j, P c i j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => (Finset.prod_pos fun j _ => hP hM' i j).le) fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => (hP hM' i j).le) fun j _ => ?_
    show (if i < j then _ else (1:ℝ)) ≤ (if i < j then _ else (1:ℝ)) * (if i < j then _ else (1:ℝ))
    split_ifs with h
    · obtain ⟨b1, b2, b3⟩ := R hM i j h
      obtain ⟨b1', b2', b3'⟩ := R hM' i j h
      exact rpow_near b1 b1' (b2'.trans b3) (b2.trans b3') _
    · norm_num
  have n1 : 0 ≤ ∏ i, sideD c' (mark p s i) ^ e i :=
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (D hM' i) _).le
  have n2 : 0 ≤ ∏ i, ∏ j, P c' i j := (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hP hM' i j).le
  rw [form, form]
  refine ⟨mul_nonneg n1 n2, (mul_le_mul a1 a2 n2 (n1.trans a1)).trans (le_of_eq ?_)⟩
  ring

theorem density_near {p : Profile} (hp : p.valid) (hw : p.one = none) (k : ℝ) {K : ℝ} (hK : 0 < K) :
    ∃ M : ℝ, 0 < M ∧ ∀ c c' : Curve, Middle c → Middle c' →
      (∀ s i, sideD c' (mark p s i) ≤ K * sideD c (mark p s i)) →
      (∀ s i, sideD c (mark p s i) ≤ K * sideD c' (mark p s i)) →
      p.density k c' ≤ M * p.density k c := by
  obtain ⟨M₁, h1, a⟩ := factor_near hp hw k hK .left
  obtain ⟨M₂, h2, b⟩ := factor_near hp hw k hK .right
  refine ⟨M₁ * M₂, mul_pos h1 h2, fun c c' hM hM' h h' => ?_⟩
  obtain ⟨a1, a2⟩ := a c c' hM hM' (h .left) (h' .left)
  obtain ⟨b1, b2⟩ := b c c' hM hM' (h .right) (h' .right)
  unfold Profile.density
  exact (mul_le_mul a2 b2 b1 (a1.trans a2)).trans (le_of_eq (by ring))

end IGBlueprint.R11w.Dns

#print axioms IGBlueprint.R11w.Dns.density_near
