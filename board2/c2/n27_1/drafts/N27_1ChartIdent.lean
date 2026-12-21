import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N4_6PullCongr

/-! Node 27.1 (board draft, igc-c2): the step identity (G2-id).

`InteriorTests` reads the field after a ray exit stop through
`F = localCoord (inv s) ∘ o.f` with the additive term `windowTerm − chartTerm ∘ F`.
Here that term is computed. Up to one additive constant on the (connected) closed outer
cap, it is `−A·θ − b·log‖F‖ − σ·φ`, where θ is any continuous lift of `arg F` and φ any
continuous lift of `arg F′` (`exists_window_chart_const`). Hence the ray read is the plain
flow-line coordinate change of the total field `h + (−A·arg − b·log‖·‖)`, the same kind of read
as the chordal restart (`fromExit_read_eq`).

Ingredients:
- `strength (lifted word) = Seed.a`, the hypothesis `hstr`, proved separately from
  `lam = π/√q`;
- the extLog specs (`N21_3.extLog_Q_spec`, `extLog_L_spec`) and the inverse-chart identities
  (`jCoord_chart`, `hasDerivAt_jCoord`);
- integer-turn constancy on a preconnected set (`N4_5.isDiscrete_TT`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- An argument of an inverse. -/
theorem argOf_inv_ci {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (-x) z⁻¹ := by
  have h1 : ArgOf 0 ((1 : ℝ) : ℂ) := N4_5X.argOf_pos one_pos
  have h2 := N5_3LiftDivide.argOf_quotient h1 h
  rw [zero_sub, Complex.ofReal_one, one_div] at h2
  exact h2

/-- `π` is an argument of `−1`. -/
theorem argOf_neg_one : ArgOf π (-1 : ℂ) := by
  refine ⟨by norm_num, ?_⟩
  simp [cis, Complex.exp_pi_mul_I]

/-- **The argument and modulus of a normalised logarithm.** If `exp G = u / eˢ`, then `Im G` is an
argument of `u` and `Re G = log‖u‖ − s`. -/
theorem argOf_re_of_exp_eq {G u : ℂ} {s : ℝ} (h : Complex.exp G = u / (Real.exp s : ℂ)) :
    ArgOf G.im u ∧ G.re = Real.log ‖u‖ - s := by
  have hs : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  have hu : u = Complex.exp G * (Real.exp s : ℂ) := by rw [h, div_mul_cancel₀ _ hs]
  refine ⟨?_, ?_⟩
  · have h3 := N29_1.argOf_product (N29_1.argOf_exp_im G) (N4_5X.argOf_pos (Real.exp_pos s))
    rw [add_zero] at h3
    rw [hu]; exact h3
  · have hn : ‖u‖ = Real.exp G.re * Real.exp s := by
      rw [hu, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos s)]
    rw [hn, Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring

/-- **The lifted word has the seed's strength.** `strength = χ + (2 + ρ)/(2√q)` and
`Seed.a = 2σ + A = χ + (ρ + 2)·λ/(2π)` with `λ = π/√q`. -/
theorem strength_lifted (p : Seed) (e : PlaneRay) (s : ℝ) (hq : 0 < p.q) :
    (e.lifted p.ρ s).strength p.q = p.a := by
  have ht : (e.lifted p.ρ s).total = p.ρ := by
    simp [PlaneRay.lifted, CircleWord.reciprocal, CircleWord.total, CircleWord.ρ]
  have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq
  rw [CircleWord.strength, ht]
  show chi p.q + (2 + p.ρ) / (2 * Real.sqrt p.q) =
    2 * chi p.q + ((p.ρ + 2) * InteractingSLE.sleLambda p.q / fullTurn - chi p.q)
  rw [InteractingSLE.sleLambda, fullTurn]
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hs' : Real.sqrt p.q ≠ 0 := hsq.ne'
  field_simp
  ring

section Chart

variable {e : PlaneRay} {s : ℝ}

theorem chart_mem_exterior (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w : ℂ}
    (hw : w ∈ (N21_3.puncDisc : Set ℂ)) : N21_3.chart (e.inv s) w ∈ e.exterior s := by
  rw [← N21_3.exterior_eq hf]; exact mem_image_of_mem _ hw

/-- **The chart term at a chart point.** With `x = F(w)`: `Im Q(x)` is an argument of `x·w`,
`Re Q(x) = log‖x‖ + log‖w‖ − s`, and `Im L(x)` is an argument of `−x²/F′(w)`. -/
theorem chartTerm_phase (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w : ℂ}
    (hw : w ∈ (N21_3.puncDisc : Set ℂ)) :
    ArgOf (e.extLog s (fun x => x * e.jCoord s x / Real.exp s)
        (N21_3.chart (e.inv s) w)).im (N21_3.chart (e.inv s) w * w) ∧
      (e.extLog s (fun x => x * e.jCoord s x / Real.exp s) (N21_3.chart (e.inv s) w)).re =
        Real.log ‖N21_3.chart (e.inv s) w‖ + Real.log ‖w‖ - s ∧
      ArgOf (e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s)
        (N21_3.chart (e.inv s) w)).im
        (-(N21_3.chart (e.inv s) w) ^ 2 * (deriv (N21_3.chart (e.inv s)) w)⁻¹) := by
  have hx := chart_mem_exterior hf hw
  have hj : e.jCoord s (N21_3.chart (e.inv s) w) = w := N21_3.jCoord_chart hf hw
  have hQ := (N21_3.extLog_Q_spec hf).2.2 _ hx
  have hL := (N21_3.extLog_L_spec hf).2.2 _ hx
  have hd : deriv (e.jCoord s) (N21_3.chart (e.inv s) w) = (deriv (N21_3.chart (e.inv s)) w)⁻¹ := by
    rw [(N21_3.hasDerivAt_jCoord hf hx).deriv, hj]
  rw [hj] at hQ
  rw [hd] at hL
  obtain ⟨hQa, hQr⟩ := argOf_re_of_exp_eq hQ
  obtain ⟨hLa, -⟩ := argOf_re_of_exp_eq hL
  have hne := mul_ne_zero_iff.1 hQa.1
  refine ⟨hQa, ?_, hLa⟩
  rw [hQr, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hne.1) (norm_ne_zero_iff.2 hne.2)]

/-- An integer-turn difference that is continuous on a preconnected set is constant. -/
theorem turn_const {K : Set ℂ} (hK : IsPreconnected K) {d : ℂ → ℝ} (hd : ContinuousOn d K)
    (hT : ∀ z ∈ K, ∃ n : ℤ, d z = n * fullTurn) {z z₀ : ℂ} (hz : z ∈ K) (hz₀ : z₀ ∈ K) :
    d z = d z₀ := by
  refine hK.constant_of_mapsTo N4_5.isDiscrete_TT hd (fun y hy => ?_) hz hz₀
  obtain ⟨n, hn⟩ := hT y hy
  rw [hn]; exact N4_5.mem_TT n

/-- **(G2-id): the window term minus the chart term is the singular total-field term plus a
constant.** `θ` lifts `arg F`, `φ` lifts `arg F′ = arg (chart′ ∘ o.f · o.f′)`, on a preconnected
set `S` where `o.f` lands in the punctured disc. Typically `S` is the open outer cap: on its real
boundary `o.f` is unimodular, outside `puncDisc`. -/
theorem exists_window_chart_const (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    (o : Opening) (N : Nest) {S : Set ℂ} (hK : IsPreconnected S)
    (hstr : o.a.strength p.q = p.a)
    (hfc : ContinuousOn o.f S)
    (hfK : MapsTo o.f (S) (N21_3.puncDisc : Set ℂ))
    (h₁ : ContinuousOn (Opening.sameBranch N o.f o.a.w) S)
    (h₁a : ∀ z ∈ S,
      ArgOf (Opening.sameBranch N o.f o.a.w z) (o.f z))
    (h₂ : ContinuousOn (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2))
      S)
    (h₂a : ∀ z ∈ S,
      ArgOf (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) z) (deriv o.f z))
    {θ φ : ℂ → ℝ} (hθ : ContinuousOn θ S)
    (hθa : ∀ z ∈ S, ArgOf (θ z) (N21_3.chart (e.inv s) (o.f z)))
    (hφ : ContinuousOn φ S)
    (hφa : ∀ z ∈ S,
      ArgOf (φ z) (deriv (N21_3.chart (e.inv s)) (o.f z) * deriv o.f z)) :
    ∃ c : ℝ, ∀ z ∈ S,
      o.windowTerm N p.q p.b z - e.chartTerm p s (N21_3.chart (e.inv s) (o.f z)) =
        -p.A * θ z - p.b * Real.log ‖N21_3.chart (e.inv s) (o.f z)‖ - p.σ * φ z + c := by
  set Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s) with hQdef
  set L := e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) with hLdef
  set α₁ := Opening.sameBranch N o.f o.a.w
  set α₂ := Opening.sameBranch N (deriv o.f) (o.a.w + π / 2)
  rcases S.eq_empty_or_nonempty with hE | ⟨z₀, hz₀⟩
  · exact ⟨0, fun z hz => by rw [hE] at hz; exact absurd hz (notMem_empty z)⟩
  have hch := (N21_3.isConformalBijection_chart hf).1.continuousOn
  have hFc : ContinuousOn (fun z => N21_3.chart (e.inv s) (o.f z)) S := hch.comp hfc hfK
  have hFx : MapsTo (fun z => N21_3.chart (e.inv s) (o.f z)) S (e.exterior s) :=
    fun z hz => chart_mem_exterior hf (hfK hz)
  have hQc : ContinuousOn (fun z => (Q (N21_3.chart (e.inv s) (o.f z))).im) S :=
    Complex.continuous_im.comp_continuousOn ((N21_3.extLog_Q_spec hf).1.continuousOn.comp hFc hFx)
  have hLc : ContinuousOn (fun z => (L (N21_3.chart (e.inv s) (o.f z))).im) S :=
    Complex.continuous_im.comp_continuousOn ((N21_3.extLog_L_spec hf).1.continuousOn.comp hFc hFx)
  -- the two integer-turn differences
  set d₁ : ℂ → ℝ := fun z => (Q (N21_3.chart (e.inv s) (o.f z))).im - (θ z + α₁ z) with hd₁
  set d₂ : ℂ → ℝ := fun z =>
    (L (N21_3.chart (e.inv s) (o.f z))).im - (π + (θ z + θ z) + -(φ z - α₂ z)) with hd₂
  have hd₁T : ∀ z ∈ S, ∃ n : ℤ, d₁ z = n * fullTurn := fun z hz =>
    ArcTurn.argOf_sub (chartTerm_phase hf (hfK hz)).1 (N29_1.argOf_product (hθa z hz) (h₁a z hz))
  have hd₂T : ∀ z ∈ S, ∃ n : ℤ, d₂ z = n * fullTurn := by
    intro z hz
    have hne : deriv o.f z ≠ 0 := (h₂a z hz).1
    have hc : ArgOf (φ z - α₂ z) (deriv (N21_3.chart (e.inv s)) (o.f z)) := by
      have := N5_3LiftDivide.argOf_quotient (hφa z hz) (h₂a z hz)
      rwa [mul_div_cancel_right₀ _ hne] at this
    have hsq : ArgOf (π + (θ z + θ z)) (-(N21_3.chart (e.inv s) (o.f z)) ^ 2) := by
      have := N29_1.argOf_product argOf_neg_one (N29_1.argOf_product (hθa z hz) (hθa z hz))
      have e2 : (-1 : ℂ) * (N21_3.chart (e.inv s) (o.f z) * N21_3.chart (e.inv s) (o.f z)) =
          -(N21_3.chart (e.inv s) (o.f z)) ^ 2 := by ring
      rwa [e2] at this
    exact ArcTurn.argOf_sub (chartTerm_phase hf (hfK hz)).2.2
      (N29_1.argOf_product hsq (argOf_inv_ci hc))
  have hd₁c : ContinuousOn d₁ S := hQc.sub (hθ.add h₁)
  have hd₂c : ContinuousOn d₂ S :=
    hLc.sub ((continuousOn_const.add (hθ.add hθ)).add (hφ.sub h₂).neg)
  refine ⟨2 * π * p.σ - p.a * d₁ z₀ + p.σ * d₂ z₀, fun z hz => ?_⟩
  have e₁ := turn_const hK hd₁c hd₁T hz hz₀
  have e₂ := turn_const hK hd₂c hd₂T hz hz₀
  have hQr : (Q (N21_3.chart (e.inv s) (o.f z))).re =
      Real.log ‖N21_3.chart (e.inv s) (o.f z)‖ + Real.log ‖o.f z‖ - s :=
    (chartTerm_phase hf (hfK hz)).2.1
  have hQi : (Q (N21_3.chart (e.inv s) (o.f z))).im = θ z + α₁ z + d₁ z₀ := by
    rw [← e₁]; simp only [hd₁]; ring
  have hLi : (L (N21_3.chart (e.inv s) (o.f z))).im = π + 2 * θ z - φ z + α₂ z + d₂ z₀ := by
    rw [← e₂]; simp only [hd₂]; ring
  have hσ : p.σ = chi p.q := rfl
  have ha : p.a = 2 * p.σ + p.A := rfl
  have hW : o.windowTerm N p.q p.b z =
      o.a.strength p.q * α₁ z + p.b * Real.log ‖o.f z‖ - chi p.q * α₂ z := rfl
  have hC : e.chartTerm p s (N21_3.chart (e.inv s) (o.f z)) =
      p.a * (Q (N21_3.chart (e.inv s) (o.f z))).im - p.σ * (L (N21_3.chart (e.inv s) (o.f z))).im +
        p.b * (Q (N21_3.chart (e.inv s) (o.f z))).re + p.b * s - π * p.σ := rfl
  rw [hW, hC]
  linear_combination α₁ z * hstr + α₂ z * hσ - θ z * ha - p.a * hQi + p.σ * hLi - p.b * hQr

/-- **Both lifts come from the extLog terms.** On `S`, `θ := Im Q∘F − α₁` lifts `arg F` and
`φ := π + 2θ − Im L∘F + α₂` lifts `arg F′ = arg (chart′ ∘ o.f · o.f′)`; no topology is needed beyond
the `sameBranch` lifts. -/
theorem exists_lifts_F (hf : reciprocalDisk (e.trace s) s (e.inv s)) (o : Opening) (N : Nest)
    {S : Set ℂ} (hfc : ContinuousOn o.f S) (hfK : MapsTo o.f S (N21_3.puncDisc : Set ℂ))
    (h₁ : ContinuousOn (Opening.sameBranch N o.f o.a.w) S)
    (h₁a : ∀ z ∈ S, ArgOf (Opening.sameBranch N o.f o.a.w z) (o.f z))
    (h₂ : ContinuousOn (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2)) S)
    (h₂a : ∀ z ∈ S,
      ArgOf (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) z) (deriv o.f z)) :
    ∃ θ φ : ℂ → ℝ, ContinuousOn θ S ∧
      (∀ z ∈ S, ArgOf (θ z) (N21_3.chart (e.inv s) (o.f z))) ∧ ContinuousOn φ S ∧
      ∀ z ∈ S, ArgOf (φ z) (deriv (N21_3.chart (e.inv s)) (o.f z) * deriv o.f z) := by
  set Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s) with hQdef
  set L := e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) with hLdef
  set α₁ := Opening.sameBranch N o.f o.a.w
  set α₂ := Opening.sameBranch N (deriv o.f) (o.a.w + π / 2)
  have hch := (N21_3.isConformalBijection_chart hf).1.continuousOn
  have hFc : ContinuousOn (fun z => N21_3.chart (e.inv s) (o.f z)) S := hch.comp hfc hfK
  have hFx : MapsTo (fun z => N21_3.chart (e.inv s) (o.f z)) S (e.exterior s) :=
    fun z hz => chart_mem_exterior hf (hfK hz)
  have hQc : ContinuousOn (fun z => (Q (N21_3.chart (e.inv s) (o.f z))).im) S :=
    Complex.continuous_im.comp_continuousOn ((N21_3.extLog_Q_spec hf).1.continuousOn.comp hFc hFx)
  have hLc : ContinuousOn (fun z => (L (N21_3.chart (e.inv s) (o.f z))).im) S :=
    Complex.continuous_im.comp_continuousOn ((N21_3.extLog_L_spec hf).1.continuousOn.comp hFc hFx)
  set θ : ℂ → ℝ := fun z => (Q (N21_3.chart (e.inv s) (o.f z))).im - α₁ z with hθdef
  have hθa : ∀ z ∈ S, ArgOf (θ z) (N21_3.chart (e.inv s) (o.f z)) := by
    intro z hz
    have h := N5_3LiftDivide.argOf_quotient (chartTerm_phase hf (hfK hz)).1 (h₁a z hz)
    rwa [mul_div_cancel_right₀ _ (h₁a z hz).1] at h
  refine ⟨θ, fun z => π + (θ z + θ z) - (L (N21_3.chart (e.inv s) (o.f z))).im + α₂ z,
    hQc.sub h₁, hθa,
    ((continuousOn_const.add ((hQc.sub h₁).add (hQc.sub h₁))).sub hLc).add h₂, ?_⟩
  intro z hz
  have hsq : ArgOf (π + (θ z + θ z)) (-(N21_3.chart (e.inv s) (o.f z)) ^ 2) := by
    have := N29_1.argOf_product argOf_neg_one (N29_1.argOf_product (hθa z hz) (hθa z hz))
    have e2 : (-1 : ℂ) * (N21_3.chart (e.inv s) (o.f z) * N21_3.chart (e.inv s) (o.f z)) =
        -(N21_3.chart (e.inv s) (o.f z)) ^ 2 := by ring
    rwa [e2] at this
  have hci : ArgOf ((L (N21_3.chart (e.inv s) (o.f z))).im - (π + (θ z + θ z)))
      (deriv (N21_3.chart (e.inv s)) (o.f z))⁻¹ := by
    have h := N5_3LiftDivide.argOf_quotient (chartTerm_phase hf (hfK hz)).2.2 hsq
    rwa [mul_div_cancel_left₀ _ hsq.1] at h
  have hc := argOf_inv_ci hci
  rw [inv_inv] at hc
  have h := N29_1.argOf_product hc (h₂a z hz)
  have e3 : -((L (N21_3.chart (e.inv s) (o.f z))).im - (π + (θ z + θ z))) + α₂ z =
      π + (θ z + θ z) - (L (N21_3.chart (e.inv s) (o.f z))).im + α₂ z := by ring
  rwa [e3] at h

/-- **The ray read is the total-field coordinate change.** On the middle cap, `fromExit`'s field
part is the pullback of `x.2` through `F` with additive term `−A·θ − b·log‖F‖ − σ·φ + c`. -/
theorem fromExit_read_eq {U : Window} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    (o : Opening) (N : Nest) (x : ExitPair U) (hx : x.1 = e)
    {S : Set ℂ} (hMK : points N.middle.inside ⊆ S)
    {θ φ : ℂ → ℝ} {c : ℝ}
    (hc : ∀ z ∈ S,
      o.windowTerm N p.q p.b z - e.chartTerm p s (N21_3.chart (e.inv s) (o.f z)) =
        -p.A * θ z - p.b * Real.log ‖N21_3.chart (e.inv s) (o.f z)‖ - p.σ * φ z + c) :
    (o.fromExit N p s x).2 = pullAdd N.middle.inside (fun z => N21_3.chart (e.inv s) (o.f z))
      (fun z => -p.A * θ z - p.b * Real.log ‖N21_3.chart (e.inv s) (o.f z)‖ - p.σ * φ z + c)
      x.2 := by
  subst hx
  show pullAdd N.middle.inside (localCoord (x.1.inv s) ∘ o.f)
      (fun z => o.windowTerm N p.q p.b z - x.1.chartTerm p s ((localCoord (x.1.inv s) ∘ o.f) z))
      x.2 = _
  exact N4_6FieldRead.pullAdd_congr_on x.2 (fun z _ => rfl) (fun z hz => hc z (hMK hz))

end Chart

end IGBlueprint.Lib.N27_1
