import IGBlueprint.Lib.N72_8FinGorGlu
import IGBlueprint.Lib.N72_8FinSta
import IGBlueprint.Lib.N72_6FinPtA
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N61_3FinRed

/-!
# Node 72.8: `GoReal` from its three pieces

`look_go`: two looks at a common real point go on together: along the line, or as flow lines by `TwinStep`. `base_eq`: the fields in the plane of the banks agree close to `z`.
`goReal_of`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)

/-- **Two looks at a common real point go on together.** -/
theorem look_go (hT : TwinStep) {C : Set Sample} {k θ : ℝ} (hk : flowing k) {GG : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
    {Q : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside} (hC : Loaded k C GG Q E)
    {ht : ℝ → ℝ} {W : Window} {g : Fld W} {X Y : Curve} (hX : X.Simple) (hY : Y.Simple) {t v : ℝ} (h : X.part 0 t = Y.part 0 v) {σ : Side} {z : ℝ}
    {A : Curve} {b : Steps} {G : HField} {φ : ℂ → ℂ} {a : ℂ → ℝ} {o y ρ ε : ℝ} {κ : ℝ → ℝ} (L : Look C k θ ht g X σ t z A b G φ a o y ρ ε κ)
    {A' : Curve} {b' : Steps} {G' : HField} {φ' : ℂ → ℂ} {a' : ℂ → ℝ} {o' y' ρ' ε' : ℝ} {κ' : ℝ → ℝ} (L' : Look C k θ ht g Y σ v z A' b' G' φ' a' o' y' ρ' ε' κ') :
    Ahead X Y t v := by
  have hm : Meet X Y t v := ⟨0, ⟨le_rfl, L.tt.1⟩, 0, ⟨le_rfl, L'.tt.1⟩, h⟩
  have hne : (𝓝[{x : ℝ | 0 < σ.sign * (x - z)}] z).NeBot := by
    cases σ
    · have : {x : ℝ | 0 < Side.left.sign * (x - z)} = Iio z := by
        ext x; simp only [Side.sign, neg_one_mul, mem_ofPred_eq, mem_Iio]; constructor <;> intro h <;> linarith
      rw [this]; infer_instance
    · have : {x : ℝ | 0 < Side.right.sign * (x - z)} = Ioi z := by
        ext x; simp only [Side.sign, one_mul, mem_ofPred_eq, mem_Ioi]; constructor <;> intro h <;> linarith
      rw [this]; infer_instance
  rcases L.hit.go with ⟨n1, y₁, hy₁, g1⟩ | ⟨n1, q, hq, g1, g2⟩ <;> rcases L'.hit.go with ⟨m1, y₂, hy₂, f1⟩ | ⟨m1, q', hq', f1, f2⟩
  · -- along the line
    obtain ⟨p, hp, e1⟩ := g1 y₁ hy₁ (by simp)
    obtain ⟨p', hp', e2⟩ := f1 y₂ hy₂ (by simp)
    obtain ⟨x₁, h1, h2⟩ := L.line hX hy₁ hp e1
    obtain ⟨x₂, h3, h4⟩ := L'.line hY hy₂ hp' e2
    obtain ⟨x, h5, h6, h7⟩ : ∃ x : ℝ, 0 < σ.sign * (x - z) ∧ 0 ≤ σ.sign * (x₁ - x) ∧ 0 ≤ σ.sign * (x₂ - x) := by
      rcases le_total (σ.sign * (x₁ - z)) (σ.sign * (x₂ - z)) with h1' | h1'
      · exact ⟨x₁, h1, by simp, by nlinarith⟩
      · exact ⟨x₂, h3, by nlinarith, by simp⟩
    obtain ⟨r, hr, e3⟩ := h2 x h5 h6
    obtain ⟨r', hr', e4⟩ := h4 x h5 h7
    exact ⟨r, hr, r', hr', e3.trans e4.symm⟩
  · obtain ⟨x, h1, h2⟩ := ((L.near n1).and (L'.near m1)).exists
    exact absurd h1 (not_le.2 h2)
  · obtain ⟨x, h1, h2⟩ := ((L.near n1).and (L'.near m1)).exists
    exact absurd h2 (not_le.2 h1)
  -- both are flow lines
  refine hT k hk C GG Q E hC θ ht W g X Y hX hY t L.tt v L'.tt h σ z A b G φ a o y ρ ε κ L A' b' G' φ' a' o' y' ρ' ε' κ' L' q hq q' hq' fun m hmo m' hmo' => ?_
  by_cases hl : AccAt A o
  · have hl' : AccAt A' o' := (L'.acc hY).2 (acc_symm hX hY L.tt.2.le L'.tt.2.le hm ((L.acc hX).1 hl))
    obtain ⟨n2, c, hc, g3⟩ := g2 hl
    obtain ⟨m2, c', hc', f3⟩ := f2 hl'
    have hlo : o - ε < o := by linarith [L.tpos]
    have hlo' : o' - ε' < o' := by linarith [L'.tpos]
    have hd : max (max m c) (o - ε) < o := max_lt (max_lt hmo hc) hlo
    have hd' : max (max m' c') (o' - ε') < o' := max_lt (max_lt hmo' hc') hlo'
    set d := max (max m c) (o - ε) with hdd
    set d' := max (max m' c') (o' - ε') with hdd'
    have hdI : d ∈ Icc (o - ε) (o + ε) := ⟨le_max_right _ _, hd.le.trans L.mo.2⟩
    have hdI' : d' ∈ Icc (o' - ε') (o' + ε') := ⟨le_max_right _ _, hd'.le.trans L'.mo.2⟩
    obtain ⟨τ, hτ, τ', hτ', -, -, e, -, l1, l2, x, hx⟩ := acc_of_meet hX hY L.tt.2.le L'.tt.2.le hm ((L.acc hX).1 hl) (κ d) (L.mid ▸ L.incr hdI L.mo hd)
      (κ' d') (L'.mid ▸ L'.incr hdI' L'.mo hd')
    obtain ⟨u, hu, rfl⟩ := L.surj hdI L.mo hd.le ⟨hτ.1, by rw [L.mid]; exact hτ.2⟩
    obtain ⟨r, hr, rfl⟩ := L'.surj hdI' L'.mo hd'.le ⟨hτ'.1, by rw [L'.mid]; exact hτ'.2⟩
    have huI : u ∈ Ioc (o - ε) (o + ε) := ⟨(le_max_right _ _).trans_lt hu.1, hu.2.le.trans L.mo.2⟩
    have hrI : r ∈ Ioc (o' - ε') (o' + ε') := ⟨(le_max_right _ _).trans_lt hr.1, hr.2.le.trans L'.mo.2⟩
    obtain ⟨w, hw⟩ := L.back (Ioc_subset_Icc_self huI) hx
    obtain ⟨w', hw'⟩ := L'.back (Ioc_subset_Icc_self hrI) ((arc_run e).1 ▸ hx)
    have hu1 : max m c < u := (le_max_left _ _).trans_lt hu.1
    have hr1 : max m' c' < r := (le_max_left _ _).trans_lt hr.1
    exact ⟨u, ⟨(le_max_left _ _).trans_lt hu1, hu.2.le⟩, r, ⟨(le_max_left _ _).trans_lt hr1, hr.2.le⟩, w, w', e, Or.inr ⟨n2, m2⟩,
      g3 u ⟨(le_max_right _ _).trans_lt hu1, hu.2⟩ ((L.lands hX huI).2 l1) w hw, f3 r ⟨(le_max_right _ _).trans_lt hr1, hr.2⟩ ((L'.lands hY hrI).2 l2) w' hw'⟩
  · have hl' : ¬ AccAt A' o' := fun h' => hl ((L.acc hX).2 (acc_symm hY hX L'.tt.2.le L.tt.2.le (by
      obtain ⟨c, hc, c', hc', e⟩ := hm; exact ⟨c', hc', c, hc, e.symm⟩) ((L'.acc hY).1 h')))
    have h1 : LandsAt A o ∨ LineAt A 0 o y := by rcases L.hit.arr with h1 | h1 | h1; exacts [Or.inl h1, Or.inr h1, absurd h1 hl]
    have h2 : LandsAt A' o' ∨ LineAt A' 0 o' y' := by rcases L'.hit.arr with h1 | h1 | h1; exacts [Or.inl h1, Or.inr h1, absurd h1 hl']
    refine ⟨o, ⟨hmo, le_rfl⟩, o', ⟨hmo', le_rfl⟩, y, y', ?_, Or.inl ⟨rfl, rfl⟩, g1 h1, f1 h2⟩
    rw [L.mid, L'.mid]
    exact arc_point (arc_run h).2

/-- The projection near a real point. -/
theorem cone_val {w : ℂ} (hw : w ≠ 0) : coneProjection (pt w) = pt (Complex.exp (coverTurn w)) := N72_6Fin.cone_pt hw

/-- **The projection is one to one close to a real point `z ≠ 0`**, and it stays in a given open set. -/
theorem exists_ball {z : ℝ} (hz : z ≠ 0) {O : Set ℂ} (hO : IsOpen O) (h : Complex.exp (coverTurn (z : ℂ)) ∈ O) :
    ∃ δ > 0, InjOn (localCoord coneProjection) (H ∩ ball (z : ℂ) δ) ∧ ∀ w ∈ ball (z : ℂ) δ, w ≠ 0 ∧ Complex.exp (coverTurn w) ∈ O := by
  have hz' : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz
  have hd : HasStrictDerivAt (fun w : ℂ => Complex.exp (coverTurn w)) (Complex.exp (coverTurn z) * (Complex.I / (z : ℂ) ^ 2)) z := by
    have h1 : HasStrictDerivAt (fun w : ℂ => -Complex.I / w) (Complex.I / (z : ℂ) ^ 2) z := by
      have h2 := (hasStrictDerivAt_inv hz').const_mul (-Complex.I)
      have e : -Complex.I * -((z : ℂ) ^ 2)⁻¹ = Complex.I / (z : ℂ) ^ 2 := by rw [neg_mul_neg, div_eq_mul_inv]
      rw [e] at h2
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun w => (div_eq_mul_inv _ _).symm)
    exact h1.cexp
  have hne : Complex.exp (coverTurn z) * (Complex.I / (z : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hz'))
  have hs := hd.hasStrictFDerivAt_equiv hne
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hs.eventually_left_inverse.and
    ((isOpen_ne.eventually_mem hz').and (hd.hasDerivAt.continuousAt.eventually (hO.mem_nhds h))))
  refine ⟨δ, hδ, fun w hw w' hw' e => ?_, fun w hw => (h1 w hw).2⟩
  have e1 : ∀ w ∈ ball (z : ℂ) δ, localCoord coneProjection w = Complex.exp (coverTurn w) := fun w hw => by
    show value (coneProjection (pt w)) = _
    rw [cone_val (h1 w hw).2.1]; rfl
  rw [e1 w hw.2, e1 w' hw'.2] at e
  rw [← (h1 w hw.2).1, ← (h1 w' hw'.2).1]
  exact congrArg _ e

/-- **The fields in the plane of the banks agree** where the projection stays in a window on which the two samples agree. -/
theorem base_eq {p : ConeProfile} {U : Window} (hU : U ≤ dWin) {x y : DiskPair} (h : restrictField U (p.signed x) = restrictField U (p.signed y)) {z δ : ℝ}
    (hi : InjOn (localCoord coneProjection) (H ∩ ball (z : ℂ) δ)) (hz : ∀ w ∈ H ∩ ball (z : ℂ) δ, Complex.exp (coverTurn w) ∈ points U) :
    base p x (win (H ∩ ball (z : ℂ) δ)) = base p y (win (H ∩ ball (z : ℂ) δ)) := by
  have hp := N61_3Fin.pts (O := ball (z : ℂ) δ) isOpen_ball
  have h0 : ∀ w ∈ H, w ≠ 0 := fun w hw e => by rw [e] at hw; exact lt_irrefl (0 : ℝ) hw
  have e1 : ∀ w ∈ H, localCoord coneProjection w = Complex.exp (coverTurn w) := fun w hw => by
    show value (coneProjection (pt w)) = _
    rw [cone_val (h0 w hw)]; rfl
  have ht : DifferentiableOn ℂ coverTurn (H ∩ ball (z : ℂ) δ) := fun w hw => by
    unfold coverTurn
    exact ((differentiableAt_const _).div differentiableAt_id (h0 w hw.1)).differentiableWithinAt
  have hd : DifferentiableOn ℂ (localCoord coneProjection) (points (win (H ∩ ball (z : ℂ) δ))) := by
    rw [hp]; exact ht.cexp.congr fun w hw => e1 w hw.1
  have hm : MapsTo (localCoord coneProjection) (points (win (H ∩ ball (z : ℂ) δ))) (points U) := by
    rw [hp]; intro w hw; rw [e1 w hw.1]; exact hz w hw
  have ha : ContinuousOn (fun z : ℂ => period (dual p.K) / 2 - chi (dual p.K) * (π / 2 - 2 * z.arg + (coverTurn z).im) -
      p.circular.strength p.K * (coverTurn z).im + p.b * (coverTurn z).re) (points (win (H ∩ ball (z : ℂ) δ))) := by
    rw [hp]
    have h1 : ContinuousOn (fun w : ℂ => w.arg) (H ∩ ball (z : ℂ) δ) := fun w hw =>
      (Complex.continuousAt_arg (Or.inr (ne_of_gt hw.1))).continuousWithinAt
    have h2 := Complex.continuous_im.comp_continuousOn ht.continuousOn
    have h3 := Complex.continuous_re.comp_continuousOn ht.continuousOn
    exact ((continuousOn_const.sub (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul h1)).add h2))).sub (continuousOn_const.mul h2)).add
      (continuousOn_const.mul h3)
  unfold base
  rw [← N25_6Fin.pullAdd_restr hd (by rw [hp]; exact hi) hm hU ha (-x.2), ← N25_6Fin.pullAdd_restr hd (by rw [hp]; exact hi) hm hU ha (-y.2), field_eq p hU h]

/-- **`GoReal`** from the three pieces. -/
theorem goReal_of (h1 : HitStep) (h2 : LookStep) (h3 : TwinStep) : GoReal := by
  intro p hp _
  have hk := N47_2Fin.dual_flowing hp.1
  obtain ⟨C, hC, GG, Q, E, hL⟩ := exists_loaded hk.1
  refine ⟨hitWalk C (dual p.K), h1 p.K hp.1 C hC, univ, Filter.univ_mem, ?_⟩
  rintro x - y - s X Y hX hY U e t ht v hv e1 ⟨z, hz, hzt⟩ hU
  have hz : z ≠ 0 := hz
  have hzt : X.run t = realPt z := hzt.symm
  have hzv : Y.run v = realPt z := (arc_run e1).2 ▸ hzt
  rw [hzt, show realPt z = pt (z : ℂ) from rfl, cone_val (Complex.ofReal_ne_zero.2 hz)] at hU
  obtain ⟨w, hw, e2⟩ := hU
  obtain rfl : w = Complex.exp (coverTurn (z : ℂ)) := OnePoint.coe_injective e2
  obtain ⟨δ, hδ, hi, hb⟩ := exists_ball hz U.isOpen hw
  obtain ⟨σ, hσ⟩ := N9_3Fin.sign_pos_or hz
  have hD : ∀ w ∈ H, Complex.exp (coverTurn w) ∈ points dWin := fun w hw => by
    show _ ∈ interior D
    have hD : IsOpen D := isOpen_ball
    rw [hD.interior_eq]
    refine mem_ball_zero_iff.2 ?_
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    unfold coverTurn
    rw [Complex.div_re]
    have h1 : 0 < w.im := hw
    have h2 : 0 < Complex.normSq w := Complex.normSq_pos.2 fun e => by rw [e] at h1; exact lt_irrefl _ h1
    simp only [Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im, neg_zero, zero_mul, zero_div, zero_add]
    rw [neg_one_mul, neg_div]
    exact neg_neg_of_pos (div_pos h1 h2)
  have hbase := base_eq (p := p) (U := U ⊓ dWin) inf_le_right e hi fun w hw => ⟨(hb w hw.2).2, hD w hw.1⟩
  obtain ⟨A, b, G, φ, a, o, y₀, ρ, ε, κ, L⟩ := h2 p hp C x s X hX t ht z hzt σ hσ δ hδ hi
  obtain ⟨A', b', G', φ', a', o', y₀', ρ', ε', κ', L'⟩ := h2 p hp C y s Y hY v hv z hzv σ hσ δ hδ hi
  rw [← hbase] at L'
  exact look_go h3 hk hL hX.simple hY.simple e1 L L'

end IGBlueprint.Lib.N72_8Fin
