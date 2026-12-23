import IGBlueprint.Lib.N46_3FinRdXArc
import IGBlueprint.Lib.N46_3FinRdXRes

/-!
# Node 46.3, `ReadStep`: the mean at a visit of one field

**`read_one`**: if the field minus `N` has no boundary values in the chart, then `N` is, in the coordinates of the chart, the harmonic function of the two marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_3Fin
open IGBlueprint.Lib.N45_1Fin (Chart chart lift)
open IGBlueprint.Lib.N53_3Fin (res cy_eq harm_eq noi diff lim_of_bank read_of_arc read_iff mean_cont arg_turn arg_turn')

variable {K : ℝ} {p : Seed}

/-- The constants of the exterior seed for `K ≥ 8`; `ext_const` of node 53.3 has the same text for `K < 8`. -/
theorem ext_num (hK : 8 ≤ K) (hp : p.sector K) :
    0 < Real.sqrt K ∧ (p.exteriorSeed K).q = K ∧ (p.exteriorSeed K).ρ = p.r * Real.sqrt K / π - 2 ∧ lam p.q = π * Real.sqrt K / 4 ∧
    p.σ = Real.sqrt K / 2 - 2 / Real.sqrt K ∧ period p.q = 2 * π * (Real.sqrt K / 2 - 2 / Real.sqrt K) ∧
    p.A = p.r / (2 * π) - (Real.sqrt K / 2 - 2 / Real.sqrt K) ∧
    (p.exteriorSeed K).C + (p.exteriorSeed K).P =
      π * (Real.sqrt K / 2 - 2 / Real.sqrt K) * (3 / 2) - (p.r * Real.sqrt K / π - 2) * π / (2 * Real.sqrt K) := by
  have hK0 : 0 < K := by linarith
  have hs := Real.sqrt_pos.2 hK0
  have hq : p.q = dual K := hp.2.1
  have hσ : p.σ = Real.sqrt K / 2 - 2 / Real.sqrt K := by
    show chi p.q = _
    rw [hq, N41_1Fin.chi_dual hK0]
    unfold chi QuantumZipper.chiC; ring
  have hρ : (p.exteriorSeed K).ρ = p.r * Real.sqrt K / π - 2 := by
    show p.r / lam K - 2 = _
    unfold lam InteractingSLE.sleLambda
    field_simp
  refine ⟨hs, rfl, hρ, by rw [hq, N41_1Fin.lam_dual hK0], hσ, by rw [hq, N41_1Fin.period_dual hK0], ?_, ?_⟩
  · show p.r / fullTurn - p.σ = _
    rw [hσ]; rfl
  · unfold Seed.C Seed.P
    rw [hρ]
    show π * chi K / 2 - _ + period (dual K) = _
    rw [N41_1Fin.period_dual hK0]
    unfold chi QuantumZipper.chiC
    show π * (2 / Real.sqrt K - Real.sqrt K / 2) / 2 - (p.r * Real.sqrt K / π - 2) * π / (2 * Real.sqrt K) + _ = _
    ring

theorem mean_lo (hK : 8 ≤ K) (hp : p.sector K) {o : OuterView} (ho : o.w - o.v ∈ Icc 0 fullTurn) {x : ℝ} (hx : x ∈ Ioo o.v o.w) :
    o.mean (p.exteriorSeed K) (cis x) + p.A * x = -p.σ * x - lam p.q + period p.q := by
  obtain ⟨hs, e1, e2, e3, e4, e5, e6, e7⟩ := ext_num hK hp
  have hf : fullTurn = 2 * π := rfl
  rw [hf] at ho
  unfold OuterView.mean
  rw [harm_eq, arg_turn' ⟨by linarith [ho.2, hx.1], by linarith [hx.2]⟩, arg_turn ⟨by linarith [hx.1], by linarith [ho.2, hx.2]⟩,
    e7, e1, e2, e3, e4, e5, e6]
  have := Real.pi_pos
  field_simp
  ring

theorem mean_hi (hK : 8 ≤ K) (hp : p.sector K) {o : OuterView} (ho : o.w - o.v ∈ Icc 0 fullTurn) {x : ℝ} (hx : x ∈ Ioo o.w (o.v + fullTurn)) :
    o.mean (p.exteriorSeed K) (cis x) + p.A * x = -p.σ * x + lam p.q + period p.q / 2 := by
  obtain ⟨hs, e1, e2, e3, e4, e5, e6, e7⟩ := ext_num hK hp
  have hf : fullTurn = 2 * π := rfl
  rw [hf] at ho hx
  unfold OuterView.mean
  rw [harm_eq, arg_turn ⟨by linarith [hx.1], by linarith [hx.2, ho.1]⟩, arg_turn ⟨by linarith [hx.1, ho.1], by linarith [hx.2]⟩,
    e7, e1, e2, e3, e4, e5, e6]
  have := Real.pi_pos
  field_simp
  ring

/-- A circle point other than one is the image of a real point. -/
theorem real_over {a : ℂ} (ha : ‖a‖ = 1) (ha1 : a ≠ 1) : ∃ y : ℝ, cy y = a := by
  obtain ⟨b1, b2⟩ := N26_2.cay_invCayley ha1
  have hi : (N26_2.invCayley a).im = 0 := by
    refine le_antisymm (not_lt.1 fun hp => ?_) (not_lt.1 fun hn => ?_)
    · have := (N26_2.norm_cay_lt_iff b2).2 hp
      rw [b1, ha] at this; exact lt_irrefl _ this
    · have h6 : ‖N26_2.cay (N26_2.invCayley a)‖ ≠ 1 := by
        rw [N26_2.cay, norm_div, Ne, div_eq_one_iff_eq (norm_ne_zero_iff.2 b2)]
        intro e
        have e2 := congrArg (· ^ 2) e
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im] at e2
        nlinarith
      exact h6 (by rw [b1, ha])
  refine ⟨(N26_2.invCayley a).re, ?_⟩
  have e1 : (((N26_2.invCayley a).re : ℝ) : ℂ) = N26_2.invCayley a := Complex.ext (by simp) (by simp [hi])
  rw [cy_eq, e1, b1]

/-- A circle point has an angle in one turn. -/
theorem angle_in {a : ℂ} (ha : ‖a‖ = 1) (v : ℝ) (hv : a ≠ cis v) : ∃ x ∈ Ioo v (v + fullTurn), cis x = a := by
  have hft : 0 < fullTurn := ft_pos
  have h1 : cis a.arg = a := by have := Complex.norm_mul_exp_arg_mul_I a; rwa [ha, Complex.ofReal_one, one_mul] at this
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hft a.arg v
  have h2 : cis (a.arg + n • fullTurn) = a := by
    refine Eq.trans ?_ h1
    unfold cis
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    unfold fullTurn; push_cast [zsmul_eq_mul]; ring
  exact ⟨_, ⟨lt_of_le_of_ne hn.1 fun e => hv (by rw [e, h2]), hn.2⟩, h2⟩

variable {A B : Passage} {l : Lens} {c : Curve} {d : InwardLift} {θ : ℝ → ℝ} {w v : ℝ → ℝ} {a b : OffRay} {O : Set ℂ} {u : ℂ} {s : ℝ}
  {T N : PlaneField} {α β : ℝ → ℝ → ℝ}

/-- The view of the domain at a time. -/
def vw (d : InwardLift) (w v : ℝ → ℝ) (s : ℝ) : OuterView := ⟨s, d.f s, w s, v s⟩

/-- **The mean at a visit of one field.** -/
theorem read_one (hK : 8 ≤ K) (hp : p.sector K) (V : Lft A B l c d θ) (hO : Oc B.pos (deck 1 ∘ A.pos)) (hw : d.drives w) (hv : d.separator w v)
    (P : Fpt A B d (d.phys s) u a b O) (a1 : Ari a u) (a2 : Ari b u) (M : Ams p T a b O α β) (hJ : JordanDisk (onSphere (win (d.regionAt s))))
    (h1 : ∀ r ≤ d.phys s, d.X r = d.X (d.phys s) → r = d.phys s) (hg : fieldGrowth (win (d.regionAt s)) N)
    (hn : N62_1Fin.Good (noi (vw d w v s) (T - N))) :
    ∀ ζ ∈ D, -hvalue N (localCoord (d.f s) ζ) + N53_3Fin.tw (vw d w v s) p ζ = (vw d w v s).mean (p.exteriorSeed K) ζ := by
  set o := vw d w v s with ho
  have hC : Chart (win (d.regionAt s)) o.time o.f := chart hw.1 s
  obtain ⟨hwJ, hlo, hhi⟩ := arcs_of V hO hw hv P a1 a2 M hJ h1
  have hvw : o.w - o.v ∈ Icc 0 fullTurn := by
    constructor
    · show 0 ≤ w s - v s; linarith [hwJ.1]
    · show w s - v s ≤ _; linarith [hwJ.2]
  have hpe : period p.q = 2 * π * p.σ := rfl
  have key := read_of_arc (o := o) (p := p) (q := p.exteriorSeed K) hC.norm hg (S := {1, cis o.w, cis o.v}) (by simp) fun z hz hzS => by
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzS
    obtain ⟨z1, z2, z3⟩ := hzS
    obtain ⟨y, hy⟩ := real_over hz z1
    obtain ⟨x, hx, hxz⟩ := angle_in hz o.v z3
    have hxw : x ≠ o.w := fun e => z2 (by rw [← hxz, e])
    have hres : ∃ J : Set ℝ, IsOpen J ∧ y ∈ J ∧ boundaryValue (res o p (p.exteriorSeed K) T) J 0 := by
      rcases lt_or_gt_of_ne hxw with h | h
      · refine bank_res hC (hy.trans hxz.symm) (hlo x ⟨hx.1, h⟩) (hxz ▸ z2) (hxz ▸ z3) ?_
        filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo o.v o.w from ⟨hx.1, h⟩)] with x' hx'
        have := mean_lo hK hp hvw hx'
        rw [hpe] at this
        linarith
      · refine bank_res hC (hy.trans hxz.symm) (hhi x ⟨h, hx.2⟩) (hxz ▸ z2) (hxz ▸ z3) ?_
        filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo o.w (o.v + fullTurn) from ⟨h, hx.2⟩)] with x' hx'
        have := mean_hi hK hp hvw hx'
        rw [hpe] at this
        linarith
    obtain ⟨J, hJo, hyJ, hb⟩ := hres
    rw [← hy]
    exact lim_of_bank hC.norm hg hn hJo hyJ hb
  exact (read_iff hC.norm hg.1 (mean_cont _)).1 key

end IGBlueprint.Lib.N46_3Fin.RdX
