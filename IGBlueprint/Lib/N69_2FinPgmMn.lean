import IGBlueprint.Lib.N69_2FinPgmCut
import IGBlueprint.Lib.N36_3Order

/-!
# Node 69.2, `PortGerm`: the bank passes a joint

**`probe_angle`**, **`reading_port`**: the angle of the probes at a joint is the angle of the bank, and its reading at the port is the weight of the joint.
**`port_core`** (deterministic): a curve which arrives at the port as the walk of the copy `i`, and is there a walk from the outward field, goes on as the walk of the
copy `i + 1`, by the junction of 69.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open IGBlueprint.Lib.N65_4Fin (Spot)
open IGBlueprint.Lib.N67_1Fin (len_simple meet_trans ahead_trans)
open IGBlueprint.Lib.N69_3Fin (jS jB jG start_height)

variable {k α y ψ φ r t t' : ℝ} {b : Steps} {a : Arrival} {i m : ℕ} {σ s : Side} {X A S Y P W W' : Curve}

/-! ### Readings -/

theorem clean_free (hb : b.valid) (hy : y ∉ b.changes) : y ∉ (clean b).changes := fun h => by
  refine clean_jump hb (c := b.value y) h ?_
  have h1 : ∀ᶠ z in 𝓝 y, z ∉ b.changes := (b.changes.finite_toSet.isClosed.isOpen_compl.mem_nhds hy : (↑b.changes : Set ℝ)ᶜ ∈ 𝓝 y)
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (hb y hy)] with z h2 h3
  rw [clean_value hb h2, h3]

theorem read_const (hb : b.valid) (hy : y ∉ b.changes) : ∀ᶠ x in 𝓝 y, ∀ s, b.reading k α s x = b.reading k α s y := by
  filter_upwards [hb y hy] with x hx s
  unfold Steps.reading; rw [hx]

theorem near_val (hb : b.valid) (hy : y ∉ b.changes) {Q : ℝ → Prop} (h : Near b k α σ y Q) : Q (b.reading k α σ y) := by
  have h1 : (𝓝[{x | 0 < σ.sign * (x - y)}] y).NeBot := by
    cases σ
    · have : {x : ℝ | 0 < Side.left.sign * (x - y)} = Iio y := by ext x; simp only [Side.sign, mem_ofPred_eq, mem_Iio]; constructor <;> intro h <;> linarith
      rw [this]; infer_instance
    · have : {x : ℝ | 0 < Side.right.sign * (x - y)} = Ioi y := by ext x; simp only [Side.sign, mem_ofPred_eq, mem_Ioi]; constructor <;> intro h <;> linarith
      rw [this]; infer_instance
  obtain ⟨x, h2, h3⟩ := (h.and ((read_const (k := k) (α := α) hb hy).filter_mono nhdsWithin_le_nhds)).exists
  rw [← h3 σ]; exact h2

/-- The two readings at a point. -/
theorem read_opp (b : Steps) (k α : ℝ) (s : Side) (y : ℝ) : b.reading k α s.opp y = -2 - b.reading k α s y := by
  unfold Steps.reading; rw [N69_3Fin.opp_sign]; ring

/-- **The word of a line is ready**, if both readings are more than `-2`. -/
theorem lnW_ready (hk : flowing k) (hb : b.valid) (hy : y ∉ b.changes) (h : ∀ s, -2 < b.reading k α s y) : (lnW k b y α).ready := by
  refine N42_1Fin.ready_iff.2 ⟨N42_1Fin.turnW_ordered (N5_2.word_ordered _ k 0 0) _, fun s => ?_⟩
  have hm := N47_2Fin.moved_valid hb y
  have hy' : (0:ℝ) ∉ (b.moved y).changes := fun h => by
    obtain ⟨z, hz, e⟩ := Finset.mem_image.1 (show (0:ℝ) ∈ b.changes.image (fun t => t - y) from h)
    exact hy ((sub_eq_zero.1 e) ▸ hz)
  have h1 := near_val hm hy' (N69_3Fin.cum_root hk hm α s)
  show -2 < (N42_1Fin.turnW k ((b.moved y).word k 0 0) (α - 0)).cum s 0
  rw [← h1]
  have h2 : (b.moved y).reading k α s 0 = b.reading k α s y := by
    show -1 + s.sign * (b.value (0 + y) + α * chi k) / lam k = _
    rw [zero_add]; rfl
  rw [h2]; exact h s

/-- The weight of a jump is negative. -/
theorem fw_neg (hk : flowing a.k) (hj : a.jumpLaw) (s : Side) : a.forwardWeight s < 0 := by
  have hl := N4_3.lam_pos hk.1
  have hP : 0 < period a.k := by have := mul_pos Real.two_pi_pos (N47_3Fin.chi_pos' hk); unfold period; linarith
  have h1 : a.jump s < 2 * lam a.k := (hj.2.2.1 s).2.trans (by linarith)
  rw [hj.2.2.2.2 s, sub_neg, div_lt_iff₀ hl]
  exact h1

/-- **The angle of the probes at the joint** is the angle of the bank. -/
theorem probe_angle (hc : chi a.k ≠ 0) (hθ : a.θ = Side.right.θ) (ht : (turnV a (i+1) : ℝ) = -((jS a).sign * m)) (ψ : ℝ) :
    a.θ + (a.cornerShift (jS a) - (jS a).sign * jB a i ψ) / chi a.k = ψ + (jS a).sign * (2 * π * m) := by
  have h := start_height (a := a) hθ ψ i
  rw [ht] at h
  have h1 : a.cornerShift (jS a) - (jS a).sign * jB a i ψ = (ψ + (jS a).sign * (2 * π * m) - a.θ) * chi a.k := by
    have hs : (jS a).sign = 1 ∨ (jS a).sign = -1 := by cases jS a; exacts [Or.inr rfl, Or.inl rfl]
    rcases hs with hs | hs <;> rw [hs] at h ⊢
    · linear_combination -h
    · linear_combination h
  rw [h1, mul_div_cancel_right₀ _ hc]; ring

/-- **The reading at the port with the angle of the probes** is the weight of the joint. -/
theorem reading_port (hc : chi a.k ≠ 0) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) (hφ : φ = a.θ + (a.cornerShift (jS a) - (jS a).sign * jB a i ψ) / chi a.k) :
    (clean a.b).reading a.k φ (jS a) a.x = jG a i ψ := by
  unfold Steps.reading jG Arrival.forwardWeight
  have h1 : φ * chi a.k = a.θ * chi a.k + (a.cornerShift (jS a) - (jS a).sign * jB a i ψ) := by rw [hφ, add_mul, div_mul_cancel₀ _ hc]
  have hs : (jS a).sign * (jS a).sign = 1 := N69_3Fin.sg_sq _
  rw [clean_value hb hx, h1, show a.c = a.b.value a.x + a.θ * chi a.k from rfl]
  rw [show (jS a).sign * (a.b.value a.x + (a.θ * chi a.k + (a.cornerShift (jS a) - (jS a).sign * jB a i ψ))) =
    (jS a).sign * (a.b.value a.x + a.θ * chi a.k + a.cornerShift (jS a)) - jB a i ψ by linear_combination -(jB a i ψ) * hs, sub_div]
  ring

/-! ### Through the joint -/

theorem len_arc (hP : 0 < N1_1.Lc P) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) : 0 < N1_1.Lc (P.part p q) := by
  refine N36_3.Lc_pos_of_nontrivial ?_
  obtain ⟨x, hx, hne⟩ := len_move hP hp hpq hq
  unfold Curve.Nontrivial
  rw [N47_3Fin.trace_part P hp hpq.le hq]
  exact ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ ⟨le_rfl, hpq.le⟩, hne⟩

/-- **A simple curve through the joint** takes the bank from the walk `W` to the walk `W'`. -/
theorem joint_pass (hY : Y.Simple) (hW : 0 < N1_1.Lc W) (hW' : 0 < N1_1.Lc W') (hf : W.finish = realPt y) (hs : W'.start = realPt y)
    {p q r v : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (hr : r ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (h : Y.part p q = (W.part r 1).join (W'.part 0 v))
    (hXl : 0 < N1_1.Lc X) (hA : A.Simple) (ht : t ≤ 1) (ht' : 0 ≤ t') (hX : ∃ t₀ ∈ Ico 0 t, X.part t₀ t = W) (h1 : Meet X A t t') (h2 : Ahead X A t t') :
    ∃ e ∈ Ioo (0:ℝ) 1, Y.run e = realPt y ∧ Meet A Y t' e ∧ (Ahead A Y t' e → Ahead X W' t 0) := by
  obtain ⟨e, he, e1, e2⟩ := joint_cut hY (len_arc hW hr.1.le hr.2 le_rfl) (len_arc hW' le_rfl hv.1 hv.2.le)
    (by rw [N47_3Fin.run_part_one, N47_3Fin.run_part_zero]; exact hf.trans hs.symm) hp hpq hq h
  have he1 : e < 1 := he.2.trans_le hq
  have he0 : 0 < e := hp.trans_lt he.1
  obtain ⟨t₀, ht₀, e3⟩ := hX
  have m1 : Meet X W t 1 := ⟨t₀, ht₀, 0, ⟨le_rfl, one_pos⟩, e3.trans (N1_1.part_zero_one W).symm⟩
  have m2 : Meet W Y 1 e := ⟨r, ⟨hr.1.le, hr.2⟩, p, ⟨hp, he.1⟩, e1.symm⟩
  refine ⟨e, ⟨he0, he1⟩, (arc_run e1).2.trans hf, meet_trans hXl ht h1.symm (meet_trans hW le_rfl m1 m2), fun h3 => ?_⟩
  exact ahead_trans (len_simple hY) he0.le (ahead_trans (len_simple hA) ht' h2 h3) ⟨q, ⟨he.2, hq⟩, v, ⟨hv.1, hv.2.le⟩, e2⟩

variable {C : Set Sample} {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ _i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}

/-- The lines from the rational points with the angle `φ`, as flow stages. -/
def LinesOk (k : ℝ) (C : Set Sample) (b : Steps) (φ : ℝ) (h : HField) : Prop :=
  ∀ y : ℚ, (lnW k (clean b) y φ).ready → ∃ X κ, Flw k C (clean b) (lnT φ) y (shift h (φ * chi k)) (Curve.const (realPt y)) (b.line k y φ h) 0 1
    (translate ((0 : ℝ) : ℂ)) (Curve.const (realPt 0)) (((clean b).moved y).word k 0 0) 0 (fun z => z + ((y:ℝ) : ℂ)) (fun _ => 0) X κ

/-- **Through the joint.** -/
theorem port_core (hk : flowing a.k) (hL : Loaded a.k C G Q E) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) (hj : a.jumpLaw)
    (hφ : φ = a.θ + (a.cornerShift (jS a) - (jS a).sign * jB a i ψ) / chi a.k)
    (hW : 0 < N1_1.Lc W) (hW' : 0 < N1_1.Lc W') (hf : W.finish = realPt a.x) (hs : W'.start = realPt a.x)
    (hXl : 0 < N1_1.Lc X) (ht : t ≤ 1) (hX : ∃ t₀ ∈ Ico 0 t, X.part t₀ t = W) (h1 : Meet X A t t') (h2 : Ahead X A t t')
    (hA : Spot C a.k φ (clean a.b) (shift a.h (φ * chi a.k)) r S A (jS a) t' a.x) (hF : LinesOk a.k C a.b φ a.h)
    (hJ : (jG a i ψ ≤ -2 ∧ ∃ r ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1, ∃ v z : ℝ, 0 < (jS a).sign*(z-v) ∧ (W.part r 1).join (W'.part 0 t) = linePiece v z) ∨
      (-2 < jG a i ψ ∧ 0 < jB a i ψ ∧ N62_6Fin.witness a (jS a) (jB a i ψ) W W')) : Ahead X W' t 0 := by
  have hc : chi a.k ≠ 0 := (N47_3Fin.chi_pos' hk).ne'
  have hl : 0 < lam a.k := N4_3.lam_pos hk.1
  have hbc : (clean a.b).valid := clean_valid hb
  have hxc := clean_free hb hx
  have hread := reading_port (i := i) (ψ := ψ) hc hb hx hφ
  obtain ⟨hG, r₁, hr₁, v₁, hv₁, v, z, hvz, hj1⟩ | ⟨hG, hB, hwit⟩ := hJ
  · have hY : (linePiece v z).Simple := (line_simple (N69_3Fin.sg_lt (s := jS a) (by rw [mul_sub] at hvz; linarith))).1
    obtain ⟨e, he, e1, e2, e3⟩ := joint_pass hY hW hW' hf hs le_rfl zero_le_one le_rfl hr₁ hv₁ ((N1_1.part_zero_one _).trans hj1.symm) hXl hA.simple ht hA.time.1.le hX h1 h2
    refine e3 ?_
    rcases hA.go with ⟨-, y', hy', hgo⟩ | ⟨hn, -⟩
    swap
    · have := near_val hbc hxc hn
      rw [hread] at this; exact absurd this (not_lt.2 hG)
    obtain ⟨f1, f2⟩ := line_rest hvz he e1
    obtain ⟨x, g1, g2, q, hq, g3⟩ := line_both f2 hy'
    obtain ⟨q', hq', g4⟩ := hgo x g1 g2
    have hZ : ((linePiece v z).part e 1).Simple := arc_simple hY he.1.le he.2 le_rfl
    obtain ⟨θ, hθ⟩ := part_param hY he.1.le he.2 le_rfl
    have hqI : q ∈ Icc (0:ℝ) 1 := ⟨hq.1.le, hq.2⟩
    have g5 := hθ.part hY hZ he.1.le le_rfl le_rfl hq.1 hq.2
    rw [hθ.zero, f1, g3] at g5
    refine ⟨q', hq', θ q, ⟨?_, ?_⟩, g4.trans g5⟩
    · have := hθ.mono ⟨le_rfl, zero_le_one⟩ hqI hq.1
      rwa [hθ.zero] at this
    · have := hθ.mono.monotoneOn hqI ⟨zero_le_one, le_rfl⟩ hq.2
      rwa [hθ.one] at this
  · obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (read_const (k := a.k) (α := φ) hbc hxc)
    obtain ⟨y, hy, hyc, hj1, r₁, hr₁, v₁, hv₁, p, hp, q, hq, hj2⟩ := hwit ε hε
    have hyd : dist (y:ℝ) a.x < ε := by
      rw [Real.dist_eq, abs_lt]
      have hs : (jS a).sign = 1 ∨ (jS a).sign = -1 := by cases jS a; exacts [Or.inr rfl, Or.inl rfl]
      rcases hs with hs | hs <;> rw [hs] at hy <;> constructor <;> linarith [hy.1, hy.2]
    have hGn : jG a i ψ < 0 := by
      have h5 := fw_neg hk hj (jS a)
      have h6 := div_pos hB hl
      show a.forwardWeight (jS a) - jB a i ψ / lam a.k < 0
      linarith
    have hrd : (lnW a.k (clean a.b) y φ).ready := lnW_ready hk hbc (clean_free hb hyc) fun e => by
      rw [h3 hyd e]
      by_cases he : e = jS a
      · rw [he, hread]; exact hG
      · have : e = (jS a).opp := by revert he; cases e <;> cases jS a <;> simp [Side.opp]
        rw [this, read_opp, hread]; linarith
    obtain ⟨Xs, κ, hfl⟩ := hF y hrd
    rw [hφ] at hfl hA
    obtain ⟨e, he, e1, e2, e3⟩ := joint_pass hfl.simple hW hW' hf hs hp.1 hq.1 hq.2 hr₁ hv₁ hj2 hXl hA.simple ht hA.time.1.le hX h1 h2
    exact e3 (probe_go hL hbc hA hfl he e1 hy.1 hxc e2).2

end IGBlueprint.Lib.N69_2Fin
