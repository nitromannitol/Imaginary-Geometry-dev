import IGBlueprint.Lib.N78_MhdDef
import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N78_2Passes
import IGBlueprint.Lib.N78_2Copies
import IGBlueprint.Lib.N78_MpqTop
import IGBlueprint.Lib.N78_MpqBef
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N30_1Disk
import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.Lib.N33_1FinDsk
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.ExtYuBranch
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N27_5BankMatch
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N14_4ChartLaw
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N3_2Select
import IGBlueprint.Lib.N5_2FinL
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N78_2Measure
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N6_1C9M
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N77_4DeformGap
import IGBlueprint.Lib.N77_4DeformPole
import IGBlueprint.Lib.N77_4DeformCurve
import IGBlueprint.Lib.N29_1SideTranslate
import IGBlueprint.Lib.N29_5FinOrd
import QuantumZipper.Proofs.GFF.K3.Conformal
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N29_5FinCell
import IGBlueprint.Lib.N78_EdgeAngle
import IGBlueprint.Lib.N77_4StubLift
import IGBlueprint.Lib.N80_4MapAnalytic

/-!
# Node 78.1, `chambers_exist`: the geometry of the chambers

Taken over from the other group, `proposals/w1-decorlaw-root/DL78/PiecesChambers.lean`, commit 949428d3, proofs unchanged, under another name space.
`ChamberGeometry` from `GapFacts` and `PocketFacts`.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped Real Topology
open Filter

namespace IGBlueprint.Lib.N78_MxpB

open IGBlueprint IGBlueprint.E3 AnnularCut

/-- F1, planar: the chambers of a held crossing `A`, carried to the plane. -/
structure ChamberGeometry (I : AnnularCut) (A : Curve) (s : Bool) : Prop where
  isOpen : ∀ D ∈ I.disks A s, IsOpen (cellDomain I D)
  disj : ∀ D ∈ I.disks A s, ∀ E ∈ I.disks A s, D.U ≠ E.U → Disjoint (cellDomain I D) (cellDomain I E)
  sub : ∀ D ∈ I.disks A s, cellDomain I D ⊆ pt ⁻¹' (I.region \ inRegion I A)
  rest : IsOpen (pt ⁻¹' (I.region \ inRegion I A) \ ⋃ D ∈ I.disks A s, cellDomain I D)
  chart : ∀ D ∈ I.disks A s, ∃ f : ℂ → ℂ, QuantumZipper.K3.IsConformalOnto f QuantumZipper.H (cellDomain I D) ∧
    QuantumZipper.K3.IsConformalOnto (cellCoord I D) (cellDomain I D) QuantumZipper.H ∧
    (∀ z ∈ QuantumZipper.H, cellCoord I D (f z) = z) ∧ ∀ z ∈ cellDomain I D, f (cellCoord I D z) = z
  closed : ∀ D ∈ I.disks A s, IsClosed (cellStop I D)
  piece : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ D ∈ I.disks A s,
    pt ⁻¹' inRegion I B ∩ cellDomain I D =
      cellDomain I D ∩ cellCoord I D ⁻¹' (pt ⁻¹' (cellPiece I D B).trace)
  cover : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) →
    pt ⁻¹' inRegion I B ∩ pt ⁻¹' (I.region \ inRegion I A) ⊆ ⋃ D ∈ I.disks A s, cellDomain I D
  countable : ((fun D : Chamber => D.U) '' I.disks A s).Countable
  nopole : ∀ D ∈ I.disks A s, pole ∉ closure D.U
  /-- One domain and one entrance reach the far edge (`last_chamber` of 78.2). -/
  last : ∀ D ∈ I.disks A s, ∀ D' ∈ I.disks A s, (closure D.U ∩ I.oneEdge).Nonempty →
    (closure D'.U ∩ I.oneEdge).Nonempty → D.U = D'.U ∧ D.enter = D'.enter
  /-- The interior chambers are passed before the last entrance. -/
  before : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ D ∈ I.disks A s,
    Disjoint (closure D.U) I.oneEdge → ∀ D0 ∈ I.disks A s, (closure D0.U ∩ I.oneEdge).Nonempty →
    D.piece (B.through {D0.enter}) = D.piece B ∧ (D.piece B).trace ⊆ closure D.U

attribute [-instance] IGBlueprint.curveTopology

theorem cum_adjacent (l r : ℝ) (s : IGBlueprint.Side) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (Word.adjacent l r).cum s ρ = if s = .left then l else r := by
  rw [IGBlueprint.Lib.N61_1.cum_eq]
  cases s <;> simp [Word.adjacent, Word.atSide, Side.select, hρ]

theorem cum_start (a b l r : ℝ) (s : IGBlueprint.Side) (ρ : ℝ) :
    (⟨[(a, l)], [(b, r)]⟩ : Word).cum s ρ
      = if s = .left then (if |a| ≤ ρ then l else 0) else (if |b| ≤ ρ then r else 0) := by
  rw [IGBlueprint.Lib.N61_1.cum_eq]
  cases s <;> simp [Word.atSide, Side.select]

theorem word_gt (p : PairParameters) (hp : p.good) (second : Bool) (I : AnnularCut) (A : Curve)
    (D : Chamber) (s : IGBlueprint.Side) {r : ℝ} (hr : 0 ≤ r) : -2 < (I.word p second A D).cum s r := by
  have hl : 0 < lam p.q := IGBlueprint.Lib.N14_1.lam_pos' hp.1.1
  have h1 : 0 < p.d / lam p.q := div_pos hp.2.1 hl
  have h2 : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hl
  have a : -2 < p.left := by unfold PairParameters.left; linarith
  have b : -2 < p.right := by unfold PairParameters.right; linarith
  have c : -2 < p.swap.left := by
    have e : p.swap.left = p.d / lam p.q - 2 := by
      show (p.r - (p.r - p.d)) / lam p.q - 2 = _
      rw [sub_sub_cancel]
    rw [e]; linarith
  have d : -2 < p.swap.right := by
    have e : p.swap.right = (p.r - p.d) / lam p.q - 2 := rfl
    rw [e]; linarith
  unfold AnnularCut.word
  dsimp only
  split_ifs
  · rw [PairParameters.word, cum_adjacent _ _ _ hr]; split_ifs <;> assumption
  · rw [cum_start]; split_ifs <;> first | assumption | norm_num
  · rw [PairParameters.word, cum_adjacent _ _ _ hr]; split_ifs <;> assumption

/-- The closed half plane goes onto the closure of the chamber. -/
theorem chart_image {D : Chamber} (hD : D.marked) : D.chart '' closure half = closure D.U := by
  have h : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec hD
  have hb : BijOn D.chart half D.U := h.1.1.1.2.2.1
  have hc : ContinuousOn D.chart (closure half) := h.1.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  refine Subset.antisymm ?_ (closure_minimal ?_ (hK.image_of_continuousOn hc).isClosed)
  · rw [← hb.image_eq]; exact hc.image_closure
  · rw [← hb.image_eq]; exact image_mono subset_closure

/-! ### The logarithmic chart of the cut -/

section LogChart

variable (I : AnnularCut)

noncomputable def Lc (w : ℂ) : ℂ := value (I.logPoint w)

theorem pole_not_region (hI : I.marked) : pole ∉ I.region := by
  intro h
  have h1 : pole ∈ connectedComponentIn ((I.outer.paths.1.trace ∪ I.outer.paths.2.trace)ᶜ) (pt 0) := h.1
  apply connectedComponentIn_subset _ _ h1
  left
  have hf : I.outer.paths.1.finish = pole := hI.1.1
  have h2 : I.outer.paths.1.finish ∈ I.outer.paths.1.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  exact hf ▸ h2

theorem exp_mem_ring {w : ℂ} (hw : w ∈ I.openStrip) :
    Complex.exp (w - (I.modulus : ℂ)) ∈ AnnularCut.ring I.modulus := by
  have e : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
    rw [Complex.norm_exp]; simp
  have hw' : w.re ∈ Ioo 0 I.modulus := hw
  refine ⟨?_, ?_⟩
  · rw [e]; exact Real.exp_lt_exp.2 (by linarith [hw'.1])
  · rw [e, Real.exp_lt_one_iff]; linarith [hw'.2]

theorem log_region (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : I.logPoint w ∈ I.region :=
  (hI.2.2.2.2.1.1.2.2.1).mapsTo ⟨_, exp_mem_ring I hw, rfl⟩

theorem pt_Lc (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : pt (Lc I w) = I.logPoint w := by
  have h : I.logPoint w ≠ pole := fun e => pole_not_region I hI (e ▸ log_region I hI hw)
  unfold Lc
  induction hx : I.logPoint w using OnePoint.rec with
  | infty => exact absurd hx h
  | coe z => rfl

theorem openStrip_open : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re

theorem ring_open (s : ℝ) : IsOpen (AnnularCut.ring s) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem coord_diff (hI : I.marked) : DifferentiableOn ℂ (localCoord I.map) (AnnularCut.ring I.modulus) := by
  intro u hu
  have hm : pt u ∈ pt '' AnnularCut.ring I.modulus := ⟨u, hu, rfl⟩
  refine (hI.2.2.2.2.1.1.2.2.2.2 u hm ?_).differentiableWithinAt
  exact fun e => pole_not_region I hI (e ▸ (hI.2.2.2.2.1.1.2.2.1).mapsTo hm)

theorem coord_inj (hI : I.marked) : InjOn (localCoord I.map) (AnnularCut.ring I.modulus) := by
  intro u hu v hv e
  have hb := hI.2.2.2.2.1.1.2.2.1
  have key : ∀ x ∈ AnnularCut.ring I.modulus, I.map (pt x) = pt (localCoord I.map x) := by
    intro x hx
    have h : I.map (pt x) ≠ pole := fun e => pole_not_region I hI (e ▸ hb.mapsTo ⟨x, hx, rfl⟩)
    unfold localCoord
    induction hy : I.map (pt x) using OnePoint.rec with
    | infty => exact absurd hy h
    | coe z => simp [Function.comp, hy]; rfl
  have : I.map (pt u) = I.map (pt v) := by rw [key u hu, key v hv, e]
  exact OnePoint.coe_injective (hb.injOn ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ this)

theorem Lc_diff (hI : I.marked) : DifferentiableOn ℂ (Lc I) I.openStrip := by
  have h : Differentiable ℂ fun w : ℂ => Complex.exp (w - (I.modulus : ℂ)) :=
    Complex.differentiable_exp.comp (differentiable_id.sub_const _)
  exact (coord_diff I hI).comp h.differentiableOn fun w hw => exp_mem_ring I hw

theorem Lc_eq (hI : I.marked) {w v : ℂ} (hw : w ∈ I.openStrip) (hv : v ∈ I.openStrip)
    (e : Lc I w = Lc I v) : ∃ k : ℤ, w = v + (k : ℂ) * (2 * Real.pi * Complex.I) := by
  have h := coord_inj I hI (exp_mem_ring I hw) (exp_mem_ring I hv) e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, by linear_combination hn⟩

theorem log_periodic (w : ℂ) (k : ℤ) :
    I.logPoint (w + (k : ℂ) * (2 * Real.pi * Complex.I)) = I.logPoint w := by
  unfold AnnularCut.logPoint
  have : w + (k : ℂ) * (2 * Real.pi * Complex.I) - (I.modulus : ℂ)
      = w - I.modulus + (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem log_surj (hI : I.marked) {z : Sph} (hz : z ∈ I.region) :
    ∃ w ∈ I.openStrip, I.logPoint w = z := by
  obtain ⟨x, ⟨u, hu, rfl⟩, e⟩ := (hI.2.2.2.2.1.1.2.2.1).surjOn hz
  have u0 : 0 < ‖u‖ := (Real.exp_pos _).trans hu.1
  have un : u ≠ 0 := norm_pos_iff.1 u0
  refine ⟨Complex.log u + I.modulus, ?_, ?_⟩
  · show (Complex.log u + (I.modulus : ℂ)).re ∈ Ioo 0 I.modulus
    rw [Complex.add_re, Complex.log_re, Complex.ofReal_re]
    have a : -I.modulus < Real.log ‖u‖ := (Real.lt_log_iff_exp_lt u0).2 hu.1
    have b : Real.log ‖u‖ < 0 := Real.log_neg u0 hu.2
    exact ⟨by linarith, by linarith⟩
  · unfold AnnularCut.logPoint
    rw [add_sub_cancel_right, Complex.exp_log un, e]

theorem log_boundary (hI : I.marked) {w : ℂ} (hw : w.re ∈ Icc 0 I.modulus) (hn : w ∉ I.openStrip) :
    I.logPoint w ∉ I.region := by
  intro h
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨v, hv, ev⟩ := log_surj I hI h
  set e : ℂ → ℂ := fun w => Complex.exp (w - (I.modulus : ℂ)) with he
  have ec : Continuous e := by fun_prop
  have cl : w ∈ closure I.openStrip := by
    have : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [this, Complex.closure_preimage_re, closure_Ioo hm.ne]; exact hw
  haveI : (𝓝[I.openStrip] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 cl
  have into : Tendsto (fun x => pt (e x)) (𝓝[I.openStrip] w) (𝓝[closure (pt '' AnnularCut.ring I.modulus)] (pt (e w))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((OnePoint.continuous_coe.comp ec).tendsto w).mono_left nhdsWithin_le_nhds, ?_⟩
    exact eventually_nhdsWithin_of_forall fun x hx => subset_closure ⟨_, exp_mem_ring I hx, rfl⟩
  have mem : pt (e w) ∈ closure (pt '' AnnularCut.ring I.modulus) :=
    isClosed_closure.mem_of_tendsto (into.mono_right nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx => subset_closure ⟨_, exp_mem_ring I hx, rfl⟩)
  have lim : Tendsto I.logPoint (𝓝[I.openStrip] w) (𝓝 (I.logPoint w)) :=
    (hI.2.2.2.2.1.2 (pt (e w)) mem).tendsto.comp into
  have ne : e w ≠ e v := by
    intro q
    have n1 : ‖e w‖ = Real.exp (w.re - I.modulus) := by rw [he]; simp [Complex.norm_exp]
    have n2 : ‖e v‖ = Real.exp (v.re - I.modulus) := by rw [he]; simp [Complex.norm_exp]
    rw [q, n2] at n1
    have : v.re = w.re := by linarith [Real.exp_injective n1]
    exact hn (show w.re ∈ Ioo 0 I.modulus from this ▸ hv)
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, Metric.ball (e v) δ ⊆ AnnularCut.ring I.modulus ∧ e w ∉ Metric.closedBall (e v) δ := by
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (ring_open I.modulus) _ (exp_mem_ring I hv)
    have d : 0 < dist (e w) (e v) := dist_pos.2 ne
    refine ⟨min r (dist (e w) (e v) / 2), lt_min r0 (by linarith), ?_, ?_⟩
    · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hr
    · rw [Metric.mem_closedBall, not_le]
      exact (min_le_right _ _).trans_lt (by linarith)
  have op : IsOpen (localCoord I.map '' Metric.ball (e v) δ) :=
    (QuantumZipper.CA.univalentOPH Metric.isOpen_ball ((coord_diff I hI).mono hδ.1)
      ((coord_inj I hI).mono hδ.1)).open_target
  have Op : IsOpen (pt '' (localCoord I.map '' Metric.ball (e v) δ)) := OnePoint.isOpen_image_coe.2 op
  have inO : I.logPoint w ∈ pt '' (localCoord I.map '' Metric.ball (e v) δ) := by
    refine ⟨Lc I v, ⟨e v, Metric.mem_ball_self δ0, rfl⟩, ?_⟩
    rw [pt_Lc I hI hv, ev]
  have near : ∀ᶠ x in 𝓝[I.openStrip] w, e x ∈ Metric.closedBall (e v) δ := by
    filter_upwards [lim (Op.mem_nhds inO), self_mem_nhdsWithin] with x hx xs
    obtain ⟨_, ⟨u, hu, rfl⟩, q⟩ := hx
    have q' : Lc I x = localCoord I.map u := by
      apply OnePoint.coe_injective
      exact (pt_Lc I hI xs).trans q.symm
    have : e x = u := coord_inj I hI (exp_mem_ring I xs) (hδ.1 hu) q'
    exact this ▸ Metric.ball_subset_closedBall hu
  exact hδ.2 (Metric.isClosed_closedBall.mem_of_tendsto
    ((ec.tendsto w).mono_left nhdsWithin_le_nhds) near)

end LogChart

/-! ### What is left of the planar picture -/

/-- The strip between the two lifts of the held path. -/
structure GapFacts (I : AnnularCut) (A : Curve) (s : Bool) : Prop where
  isOpen : IsOpen (I.gap A s)
  fund : ∀ z ∈ I.gap A s, ∀ k : ℤ, z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ I.gap A s → k = 0
  inside : ∀ a ∈ A.trace, ∃ v : ℂ, a = pt v ∧ v.re ∈ Icc 0 I.modulus
  other : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) →
    ∀ b ∈ B.trace, ∃ v : ℂ, b = pt v ∧ v.re ∈ Icc 0 I.modulus
  off : ∀ z ∈ I.gap A s, z.re ∈ Ioo 0 I.modulus → ∀ a ∈ A.trace, ∀ k : ℤ,
    z ≠ value a + (k : ℂ) * (2 * Real.pi * Complex.I)
  cover : ∀ z : ℂ, z.re ∈ Ioo 0 I.modulus →
    (∀ a ∈ A.trace, ∀ k : ℤ, z ≠ value a + (k : ℂ) * (2 * Real.pi * Complex.I)) →
    ∃ k : ℤ, z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ I.gap A s
  bounded : Bornology.IsBounded (I.gap A s ∩ {z | z.re ∈ Ioo 0 I.modulus})
  path : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → B.Simple ∧ pole ∉ B.trace ∧
    B.firstTime (pt '' {z : ℂ | z.re = I.modulus}) = 1 ∧
    ∃ τ : ℝ, IGBlueprint.Lib.N77_4.Cross I.modulus τ (IGBlueprint.Lib.N77_4.uc B)
  lines : ∃ β γ : ℝ → ℂ, IGBlueprint.Lib.N29_1.ProperLine β ∧ IGBlueprint.Lib.N29_1.ProperLine γ ∧
    I.gap A s = IGBlueprint.Lib.N29_1.upSet β ∩ IGBlueprint.Lib.N29_1.downSet γ ∧
    (∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ t ∈ Icc (0 : ℝ) 1,
      IGBlueprint.Lib.N77_4.uc B t ∈ closure (IGBlueprint.Lib.N29_1.upSet β) ∧
      IGBlueprint.Lib.N77_4.uc B t ∈ closure (IGBlueprint.Lib.N29_1.downSet γ)) ∧
    ∃ p q : ℝ, ∀ y : ℂ, y.re = I.modulus →
      (y ∈ closure (IGBlueprint.Lib.N29_1.upSet β) ↔ p ≤ y.im) ∧
      (y ∈ closure (IGBlueprint.Lib.N29_1.downSet γ) ↔ y.im ≤ q)
  apart : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℤ,
    IGBlueprint.Lib.N77_4.uc B t + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ I.gap A s → k = 0

open Classical in
/-- The part of the moving path which belongs to a chamber. -/
noncomputable def chamberPiece (I : AnnularCut) (D : Chamber) (B : Curve) : Curve :=
  if Disjoint (closure D.U) I.oneEdge then D.piece B else B.after (B.through {D.enter})

/-- The pockets of the strip between the two lifts are the chambers, and the moving path goes through them. -/
structure PocketFacts (I : AnnularCut) (A : Curve) (s : Bool) : Prop where
  reach : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ z ∈ I.gap A s, z.re ∈ Ioo 0 I.modulus →
    (∃ b ∈ B.trace, ∃ k : ℤ, z = value b + (k : ℂ) * (2 * Real.pi * Complex.I)) → ∃ D ∈ I.disks A s, pt z ∈ D.U
  stays : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ D ∈ I.disks A s,
    (chamberPiece I D B).trace ⊆ closure D.U
  meets : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ D ∈ I.disks A s, ∀ w : ℂ, pt w ∈ D.U →
    ((∃ b ∈ B.trace, ∃ k : ℤ, w = value b + (k : ℂ) * (2 * Real.pi * Complex.I)) ↔
      pt w ∈ (chamberPiece I D B).trace)
  last : ∀ D ∈ I.disks A s, ∀ D' ∈ I.disks A s, (closure D.U ∩ I.oneEdge).Nonempty →
    (closure D'.U ∩ I.oneEdge).Nonempty → D.U = D'.U ∧ D.enter = D'.enter
  before : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ D ∈ I.disks A s,
    Disjoint (closure D.U) I.oneEdge → ∀ D0 ∈ I.disks A s, (closure D0.U ∩ I.oneEdge).Nonempty →
    D.piece (B.through {D0.enter}) = D.piece B ∧ (D.piece B).trace ⊆ closure D.U

theorem chamber_geometry_of (I : AnnularCut) (hI : I.marked) (A : Curve) (s : Bool)
    (G : GapFacts I A s) (P : PocketFacts I A s)
    (off : ∀ w ∈ I.gap A s, w.re ∈ Ioo 0 I.modulus →
      pt w ∉ (I.pieces A s).1.trace ∧ pt w ∉ (I.pieces A s).2.trace) : ChamberGeometry I A s := by
  -- a chamber lies in the open strip and in the gap
  have mem : ∀ D ∈ I.disks A s, ∀ w : ℂ, pt w ∈ D.U → w ∈ I.openStrip ∧ w ∈ I.gap A s := by
    intro D hD w hw
    refine ⟨?_, ?_⟩
    · obtain ⟨z, -, e⟩ := hD.1
      have := connectedComponentIn_subset _ _ (e ▸ hw)
      obtain ⟨v, hv, q⟩ := this.1
      exact OnePoint.coe_injective q ▸ hv
    · obtain ⟨v, hv, q⟩ := hD.2.2.1 hw
      exact OnePoint.coe_injective q ▸ hv
  have inj : ∀ w v : ℂ, w ∈ I.openStrip → w ∈ I.gap A s → v ∈ I.openStrip → v ∈ I.gap A s →
      Lc I w = Lc I v → w = v := by
    intro w v ws wg vs vg e
    obtain ⟨k, hk⟩ := Lc_eq I hI ws vs e
    have := G.fund v vg k (hk ▸ wg)
    rw [hk, this]; simp
  have dom : ∀ D ∈ I.disks A s, cellDomain I D = Lc I '' (pt ⁻¹' D.U) := by
    intro D hD
    ext z
    constructor
    · rintro ⟨w, hw, e⟩
      refine ⟨w, hw, ?_⟩
      apply OnePoint.coe_injective
      exact (pt_Lc I hI (mem D hD w hw).1).trans e
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, (pt_Lc I hI (mem D hD w hw).1).symm⟩
  have chartS : ∀ D ∈ I.disks A s, StripChart D.chart D.U D.enter D.leave :=
    fun D hD => Classical.epsilon_spec hD.2.1
  have Uopen : ∀ D ∈ I.disks A s, IsOpen D.U := fun D hD => (chartS D hD).1.1.1.2.1.1
  have U'open : ∀ D ∈ I.disks A s, IsOpen (pt ⁻¹' D.U) :=
    fun D hD => (Uopen D hD).preimage OnePoint.continuous_coe
  have U'sub : ∀ D ∈ I.disks A s, pt ⁻¹' D.U ⊆ I.openStrip := fun D hD w hw => (mem D hD w hw).1
  have Linj : ∀ D ∈ I.disks A s, InjOn (Lc I) (pt ⁻¹' D.U) := fun D hD w hw v hv e =>
    inj w v (mem D hD w hw).1 (mem D hD w hw).2 (mem D hD v hv).1 (mem D hD v hv).2 e
  have dopen : ∀ D ∈ I.disks A s, IsOpen (cellDomain I D) := by
    intro D hD
    rw [dom D hD]
    exact (QuantumZipper.CA.univalentOPH (U'open D hD) ((Lc_diff I hI).mono (U'sub D hD)) (Linj D hD)).open_target
  -- the uniformization of a chamber in the plane
  have phi : ∀ D ∈ I.disks A s, ∀ ζ ∈ QuantumZipper.H,
      D.chart (pt ζ) = pt (value (D.chart (pt ζ))) ∧ pt (value (D.chart (pt ζ))) ∈ D.U := by
    intro D hD ζ hζ
    have hu : D.chart (pt ζ) ∈ D.U := (chartS D hD).1.1.1.2.2.1.mapsTo ⟨ζ, hζ, rfl⟩
    have : ∃ v, pt v = D.chart (pt ζ) := by
      obtain ⟨z, -, e⟩ := hD.1
      have h := connectedComponentIn_subset _ _ (e ▸ hu)
      obtain ⟨v, -, q⟩ := h.1
      exact ⟨v, q⟩
    obtain ⟨v, hv⟩ := this
    have : value (D.chart (pt ζ)) = v := by rw [← hv]; rfl
    rw [this]
    exact ⟨hv.symm, hv ▸ hu⟩
  have coord : ∀ D ∈ I.disks A s, ∀ w : ℂ, pt w ∈ D.U → ∃ ζ ∈ QuantumZipper.H,
      D.chart (pt ζ) = pt w ∧ InverseOn D.chart (closure half) (pt w) = pt ζ ∧ cellCoord I D (Lc I w) = ζ := by
    intro D hD w hw
    obtain ⟨x, ⟨ζ, hζ, rfl⟩, e⟩ := (chartS D hD).1.1.1.2.2.1.surjOn hw
    have h1 : pt ζ ∈ closure half := subset_closure ⟨ζ, hζ, rfl⟩
    have inv : InverseOn D.chart (closure half) (pt w) = pt ζ := by
      have sp := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ D.chart x = pt w) ⟨_, h1, e⟩
      exact (chartS D hD).2 sp.1 h1 (sp.2.trans e.symm)
    refine ⟨ζ, hζ, e, inv, ?_⟩
    have ex : ∃ v, pt v ∈ D.U ∧ I.logPoint v = pt (Lc I w) := ⟨w, hw, (pt_Lc I hI (mem D hD w hw).1).symm⟩
    have sp := Classical.epsilon_spec ex
    have : Classical.epsilon (fun v => pt v ∈ D.U ∧ I.logPoint v = pt (Lc I w)) = w := by
      refine Linj D hD sp.1 hw ?_
      apply OnePoint.coe_injective
      exact (pt_Lc I hI (mem D hD _ sp.1).1).trans sp.2
    unfold cellCoord
    rw [this, inv]; rfl
  have chart : ∀ D ∈ I.disks A s, ∃ f : ℂ → ℂ,
      QuantumZipper.K3.IsConformalOnto f QuantumZipper.H (cellDomain I D) ∧
      QuantumZipper.K3.IsConformalOnto (cellCoord I D) (cellDomain I D) QuantumZipper.H ∧
      (∀ z ∈ QuantumZipper.H, cellCoord I D (f z) = z) ∧ ∀ z ∈ cellDomain I D, f (cellCoord I D z) = z := by
    intro D hD
    set φ : ℂ → ℂ := fun ζ => value (D.chart (pt ζ)) with hφ
    have oH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    have φU : MapsTo φ QuantumZipper.H (pt ⁻¹' D.U) := fun ζ hζ => (phi D hD ζ hζ).2
    have φd : DifferentiableOn ℂ φ QuantumZipper.H := by
      intro ζ hζ
      have hh : pt ζ ∈ half := ⟨ζ, hζ, rfl⟩
      refine ((chartS D hD).1.1.1.2.2.2.2 ζ hh ?_).differentiableWithinAt
      rw [(phi D hD ζ hζ).1]
      exact OnePoint.coe_ne_infty _
    have φi : InjOn φ QuantumZipper.H := by
      intro a ha b hb e
      have e' : D.chart (pt a) = D.chart (pt b) := by
        rw [(phi D hD a ha).1, (phi D hD b hb).1]
        exact congrArg pt e
      exact OnePoint.coe_injective ((chartS D hD).1.1.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ e')
    have fd : DifferentiableOn ℂ (Lc I ∘ φ) QuantumZipper.H :=
      (Lc_diff I hI).comp φd fun ζ hζ => U'sub D hD (φU hζ)
    have fi : InjOn (Lc I ∘ φ) QuantumZipper.H := fun a ha b hb e =>
      φi ha hb (Linj D hD (φU ha) (φU hb) e)
    have key : ∀ ζ ∈ QuantumZipper.H, cellCoord I D (Lc I (φ ζ)) = ζ := by
      intro ζ hζ
      obtain ⟨ζ', hζ', e, -, c⟩ := coord D hD (φ ζ) (φU hζ)
      rw [c]
      exact OnePoint.coe_injective ((chartS D hD).1.1.1.2.2.1.injOn ⟨ζ', hζ', rfl⟩ ⟨ζ, hζ, rfl⟩
        (e.trans (phi D hD ζ hζ).1.symm))
    have im : (Lc I ∘ φ) '' QuantumZipper.H = cellDomain I D := by
      rw [dom D hD, image_comp]
      congr 1
      refine Subset.antisymm (image_subset_iff.2 φU) fun w hw => ?_
      obtain ⟨ζ, hζ, e, -, -⟩ := coord D hD w hw
      exact ⟨ζ, hζ, by simp only [hφ, e]; rfl⟩
    have hf : QuantumZipper.K3.IsConformalOnto (Lc I ∘ φ) QuantumZipper.H (cellDomain I D) :=
      ⟨oH, fd, fi, im, fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn oH fd fi hz⟩
    have fg : ∀ z ∈ cellDomain I D, (Lc I ∘ φ) (cellCoord I D z) = z := by
      intro z hz
      rw [← im] at hz
      obtain ⟨ζ, hζ, rfl⟩ := hz
      rw [show cellCoord I D ((Lc I ∘ φ) ζ) = ζ from key ζ hζ]
    have hs := QuantumZipper.K3.isConformalOnto_symm hf
    set g := (QuantumZipper.CA.univalentOPH hf.isOpen hf.diffOn hf.injOn).symm with hg
    have eq : EqOn (cellCoord I D) g (cellDomain I D) := by
      intro z hz
      have a : g z ∈ QuantumZipper.H := hs.image_eq ▸ mem_image_of_mem _ hz
      have b : (Lc I ∘ φ) (g z) = z :=
        QuantumZipper.CA.univalentOPH_apply_symm_apply hf.isOpen hf.diffOn hf.injOn (hf.image_eq.symm ▸ hz)
      conv_lhs => rw [← b]
      exact key _ a
    have oD := dopen D hD
    refine ⟨_, hf, ⟨oD, hs.diffOn.congr eq, ?_, ?_, ?_⟩, key, fg⟩
    · intro a ha b hb e
      exact hs.injOn ha hb (by rw [← eq ha, ← eq hb, e])
    · rw [eq.image_eq]; exact hs.image_eq
    · intro z hz
      rw [(Filter.eventuallyEq_of_mem (oD.mem_nhds hz) eq).deriv_eq]
      exact hs.deriv_ne z hz
  have nopole : ∀ D ∈ I.disks A s, pole ∉ closure D.U := by
    intro D hD h
    have K : IsCompact (closure (I.gap A s ∩ {z | z.re ∈ Ioo 0 I.modulus})) := G.bounded.isCompact_closure
    have sub : D.U ⊆ pt '' closure (I.gap A s ∩ {z | z.re ∈ Ioo 0 I.modulus}) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := hD.2.2.1 hx
      exact ⟨v, subset_closure ⟨hv, (mem D hD v hx).1⟩, rfl⟩
    obtain ⟨v, -, q⟩ := closure_minimal sub (K.image OnePoint.continuous_coe).isClosed h
    exact OnePoint.coe_ne_infty _ q
  have Kc : ∀ D ∈ I.disks A s, D.chart '' closure half = closure D.U := fun D hD => chart_image hD.2.1
  have closedStop : ∀ D ∈ I.disks A s, IsClosed (cellStop I D) := by
    intro D hD
    have E : IsClosed (I.oneEdge ∪ {pole}) := by
      rw [OnePoint.isClosed_iff_of_mem (Or.inr rfl)]
      have : ((↑) : ℂ → Sph) ⁻¹' (I.oneEdge ∪ {pole}) = {z | z.re = I.modulus} := by
        ext z
        constructor
        · rintro (⟨v, hv, q⟩ | q)
          · exact OnePoint.coe_injective q ▸ hv
          · exact absurd q (OnePoint.coe_ne_infty _)
        · exact fun hz => Or.inl ⟨z, hz, rfl⟩
      rw [this]
      exact isClosed_eq Complex.continuous_re continuous_const
    have eq : cellStop I D = closure half ∩ D.chart ⁻¹' (closure D.U ∩ (I.oneEdge ∪ {pole})) := by
      ext y
      constructor
      · rintro ⟨t, ⟨tU, te⟩, rfl⟩
        have ex : ∃ x, x ∈ closure half ∧ D.chart x = t := by
          rw [← Kc D hD] at tU; exact tU
        have sp := Classical.epsilon_spec ex
        refine ⟨sp.1, ?_⟩
        have : D.chart (InverseOn D.chart (closure half) t) = t := sp.2
        rw [mem_preimage, this]
        exact ⟨tU, Or.inl te⟩
      · rintro ⟨hy, hU, hE⟩
        refine ⟨D.chart y, ⟨hU, hE.resolve_right fun q => ?_⟩, ?_⟩
        · exact nopole D hD (mem_singleton_iff.1 q ▸ hU)
        · have sp := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ D.chart x = D.chart y) ⟨y, hy, rfl⟩
          exact (chartS D hD).2 sp.1 hy sp.2
    rw [eq]
    exact (chartS D hD).1.1.2.preimage_isClosed_of_isClosed isClosed_closure (isClosed_closure.inter E)
  -- a point of a chamber is on the image of a path iff a lift of it is on the path
  have onPath : ∀ (B : Curve), (∀ b ∈ B.trace, ∃ v : ℂ, b = pt v ∧ v.re ∈ Icc 0 I.modulus) →
      ∀ w ∈ I.openStrip, (I.logPoint w ∈ inRegion I B ↔
        ∃ b ∈ B.trace, ∃ k : ℤ, w = value b + (k : ℂ) * (2 * Real.pi * Complex.I)) := by
    intro B hB w hw
    constructor
    · rintro ⟨b, hb, e⟩
      obtain ⟨v, rfl, hv⟩ := hB b hb
      have e' : I.logPoint v = I.logPoint w := e
      have vs : v ∈ I.openStrip := by
        by_contra n
        exact log_boundary I hI hv n (e' ▸ log_region I hI hw)
      obtain ⟨k, hk⟩ := Lc_eq I hI hw vs (congrArg value e'.symm)
      exact ⟨_, hb, k, hk⟩
    · rintro ⟨b, hb, k, hk⟩
      refine ⟨b, hb, ?_⟩
      show I.logPoint (value b) = I.logPoint w
      rw [hk, log_periodic]
  have shift : ∀ z : ℂ, pt z ∈ I.region → pt z ∉ inRegion I A → ∃ w : ℂ, w ∈ I.gap A s ∧ w.re ∈ Ioo 0 I.modulus ∧
      pt (Lc I w) = pt z := by
    intro z hz hA
    obtain ⟨w, hw, e⟩ := log_surj I hI hz
    have off' : ∀ a ∈ A.trace, ∀ k : ℤ, w ≠ value a + (k : ℂ) * (2 * Real.pi * Complex.I) :=
      fun a ha k q => hA (e ▸ (onPath A G.inside w hw).2 ⟨a, ha, k, q⟩)
    obtain ⟨k, hk⟩ := G.cover w hw off'
    have hw' : (w + (k : ℂ) * (2 * Real.pi * Complex.I)).re ∈ Ioo 0 I.modulus := by
      have : (w + (k : ℂ) * (2 * Real.pi * Complex.I)).re = w.re := by simp
      rw [this]; exact hw
    refine ⟨_, hk, hw', ?_⟩
    rw [pt_Lc I hI hw', log_periodic, ← pt_Lc I hI hw]
    rw [pt_Lc I hI hw, e]
  have sub : ∀ D ∈ I.disks A s, cellDomain I D ⊆ pt ⁻¹' (I.region \ inRegion I A) := by
    intro D hD z hz
    obtain ⟨w, hw, e⟩ := hz
    have ws := (mem D hD w hw).1
    refine ⟨e ▸ log_region I hI ws, fun h => ?_⟩
    obtain ⟨a, ha, k, q⟩ := (onPath A G.inside w ws).1 (e ▸ h)
    exact G.off w (mem D hD w hw).2 ws a ha k q
  refine
    { isOpen := dopen
      disj := ?_
      sub := sub
      rest := ?_
      chart := chart
      closed := closedStop
      piece := ?_
      cover := ?_
      countable := ?_
      nopole := nopole
      last := P.last
      before := P.before }
  · intro D hD E hE ne
    rw [Set.disjoint_left]
    intro z hD' hE'
    rw [dom D hD] at hD'
    rw [dom E hE] at hE'
    obtain ⟨w, hw, e⟩ := hD'
    obtain ⟨v, hv, e'⟩ := hE'
    have q : w = v := inj w v (mem D hD w hw).1 (mem D hD w hw).2 (mem E hE v hv).1 (mem E hE v hv).2 (e.trans e'.symm)
    subst q
    obtain ⟨x, -, a⟩ := hD.1
    obtain ⟨y, -, b⟩ := hE.1
    apply ne
    have a' : pt w ∈ connectedComponentIn (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) x := a ▸ hw
    have b' : pt w ∈ connectedComponentIn (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) y := b ▸ hv
    rw [a, b]
    exact (connectedComponentIn_eq a').trans (connectedComponentIn_eq b').symm
  · rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hnot⟩
    obtain ⟨w, wg, ws, e⟩ := shift z hz.1 hz.2
    have op : IsOpen (I.gap A s ∩ {v | v.re ∈ Ioo 0 I.modulus}) :=
      G.isOpen.inter (isOpen_Ioo.preimage Complex.continuous_re)
    obtain ⟨r, r0, rb⟩ := Metric.isOpen_iff.1 op w ⟨wg, ws⟩
    set V := pt '' Metric.ball w r
    have Vsub : V ⊆ I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace) := by
      rintro - ⟨v, hv, rfl⟩
      refine ⟨⟨v, (rb hv).2, rfl⟩, fun h => ?_⟩
      exact h.elim (off v (rb hv).1 (rb hv).2).1 (off v (rb hv).1 (rb hv).2).2
    have Vcon : IsPreconnected V :=
      (convex_ball w r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have none : ∀ D ∈ I.disks A s, ∀ v ∈ Metric.ball w r, pt v ∉ D.U := by
      intro D hD v hv h
      obtain ⟨x, -, q⟩ := hD.1
      have h' : pt v ∈ connectedComponentIn (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) x := q ▸ h
      have : V ⊆ connectedComponentIn (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) x := by
        rw [connectedComponentIn_eq h']
        exact Vcon.subset_connectedComponentIn (mem_image_of_mem _ hv) Vsub
      have wU : pt w ∈ D.U := q ▸ this (mem_image_of_mem _ (Metric.mem_ball_self r0))
      exact hnot (mem_iUnion₂.2 ⟨D, hD, w, wU, (pt_Lc I hI ws).symm.trans e⟩)
    have img : IsOpen (Lc I '' Metric.ball w r) :=
      (QuantumZipper.CA.univalentOPH Metric.isOpen_ball
        ((Lc_diff I hI).mono fun v hv => (rb hv).2)
        fun a ha b hb q => inj a b (rb ha).2 (rb ha).1 (rb hb).2 (rb hb).1 q).open_target
    have zmem : z ∈ Lc I '' Metric.ball w r := ⟨w, Metric.mem_ball_self r0, OnePoint.coe_injective e⟩
    refine Filter.mem_of_superset (img.mem_nhds zmem) ?_
    rintro - ⟨v, hv, rfl⟩
    have vs := (rb hv).2
    refine ⟨⟨by rw [pt_Lc I hI vs]; exact log_region I hI vs, fun h => ?_⟩, fun h => ?_⟩
    · rw [pt_Lc I hI vs] at h
      obtain ⟨a, ha, k, q⟩ := (onPath A G.inside v vs).1 h
      exact G.off v (rb hv).1 vs a ha k q
    · obtain ⟨D, hD, h⟩ := mem_iUnion₂.1 h
      rw [dom D hD] at h
      obtain ⟨u, hu, q⟩ := h
      have us := (mem D hD u hu).1
      have : u = v := inj u v us (mem D hD u hu).2 vs (rb hv).1 q
      exact none D hD v hv (this ▸ hu)
  · intro B hB D hD
    have stays := P.stays B hB D hD
    have Kh : IsCompact (closure half) := isClosed_closure.isCompact
    have cont : ContinuousOn (InverseOn D.chart (closure half)) (closure D.U) :=
      Kc D hD ▸ IGBlueprint.Lib.N14_1.continuousOn_inverseOn Kh (chartS D hD).1.1.2 (chartS D hD).2
    have trace : (cellPiece I D B).trace = InverseOn D.chart (closure half) '' (chamberPiece I D B).trace :=
      IGBlueprint.Lib.N4_1.trace_map_compact isClosed_closure.isCompact stays cont
    have step : ∀ w : ℂ, pt w ∈ D.U → (pt (Lc I w) ∈ inRegion I B ↔
        pt (cellCoord I D (Lc I w)) ∈ (cellPiece I D B).trace) := by
      intro w hw
      have ws := (mem D hD w hw).1
      obtain ⟨ζ, -, ec, inv, c⟩ := coord D hD w hw
      rw [pt_Lc I hI ws, onPath B (G.other B hB) w ws, P.meets B hB D hD w hw, c, trace]
      constructor
      · exact fun h => ⟨_, h, inv⟩
      · rintro ⟨t, ht, q⟩
        have ex : ∃ x, x ∈ closure half ∧ D.chart x = t := by
          have := stays ht
          rw [← Kc D hD] at this; exact this
        have sp := Classical.epsilon_spec ex
        have h2 : D.chart (InverseOn D.chart (closure half) t) = t := sp.2
        rw [q, ec] at h2
        exact h2 ▸ ht
    rw [dom D hD]
    ext z
    constructor
    · rintro ⟨h, w, hw, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (step w hw).1 h⟩
    · rintro ⟨⟨w, hw, rfl⟩, h⟩
      exact ⟨(step w hw).2 h, w, hw, rfl⟩
  · intro B hB z hz
    obtain ⟨w, wg, ws, e⟩ := shift z hz.2.1 hz.2.2
    have hb : pt (Lc I w) ∈ inRegion I B := e.symm ▸ hz.1
    rw [pt_Lc I hI ws] at hb
    obtain ⟨D, hD, h⟩ := P.reach B hB w wg ws ((onPath B (G.other B hB) w ws).1 hb)
    exact mem_iUnion₂.2 ⟨D, hD, w, h, (pt_Lc I hI ws).symm.trans e⟩
  · refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun U : Set Sph => pt ⁻¹' U)
      (a := (fun D : Chamber => D.U) '' I.disks A s) ?_ ?_ ?_
    · rintro U ⟨D, hD, rfl⟩ V ⟨E, hE, rfl⟩ ne
      obtain ⟨x, -, a⟩ := hD.1
      obtain ⟨y, -, b⟩ := hE.1
      refine Set.disjoint_left.2 fun p hp hq => ne ?_
      have hp' : pt p ∈ connectedComponentIn (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) x := a ▸ hp
      have hq' : pt p ∈ connectedComponentIn (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) y := b ▸ hq
      show D.U = E.U
      rw [a, b]
      exact (connectedComponentIn_eq hp').trans (connectedComponentIn_eq hq').symm
    · rintro U ⟨D, hD, rfl⟩; exact U'open D hD
    · rintro U ⟨D, hD, rfl⟩
      obtain ⟨x, hx⟩ := ((chartS D hD).1.1.1.2.1.2).nonempty
      obtain ⟨v, -, rfl⟩ := hD.2.2.1 hx
      exact ⟨v, hx⟩


end IGBlueprint.Lib.N78_MxpB
