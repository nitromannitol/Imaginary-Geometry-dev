import IGBlueprint.Lib.N27_3Flattening
import IGBlueprint.Lib.N4_2Core
import IGBlueprint.Lib.N27_3GateAllRegimes
import IGBlueprint.Lib.N30_1AttachedChart
import IGBlueprint.Lib.N30_1SphereCrosscut
import InteractingSLE.Foundations.Topology.Schoenflies.Radial
import InteractingSLE.Foundations.Topology.ThetaCurve
import InteractingSLE.Spec.Restart.ChartDataChart
import InteractingSLE.Spec.Supplement.S9BSide
import InteractingSLE.Spec.Supplement.S9BTransfer
import InteractingSLE.Spec.Supplement.FlowDilateChart
import QuantumZipper.Proofs.Complex.BasicsAutomorphisms
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# Node 27.3 — Half-Plane Straightening & Crossing Opposite-Side Geometry (`N27_3CrossSide`)

Strict standard-only helper module (zero `sorry`s) supplying the two geometric bridges
needed by `N27_3GatePairRule` for Regime 2 (merging `Δ = 0`) and Regime 3 (crossing `-πχ < Δ < 0`):

1. `pairLift_normalize_real_axis` & `pairLift_of_eq_id_outside`: normalizes any
   global `PairLift univ F L` for a real-axis-preserving `F` to satisfy `L x y = 0` for `x < y`.
2. `exists_halfDisk_straightener`: for any crosscut `α` of the upper half-disk `D_R = ball 0 R ∩ H`
   from `0` to `R * i`, constructs a global homeomorphism `F : ℂ ≃ₜ ℂ` fixing `D_Rᶜ` (hence all of
   `ℝ`, `-H`, and `{‖z‖ ≥ R}`), mapping `α τ ↦ (R * τ) * i`, preserving `H`, and sending the right/left
   half-disk chambers onto the right/left quarter-disks via `ThetaCurve.theta_curve`,
   `Schoenflies.schoenflies_closedDisc`, and `Schoenflies.alexander_trick`.
3. `extend_gateArc_in_halfDisk`: extends `a([0, T])` inside the outer chamber `W_out` of
   `D_R \ (a([0, s]) ∪ b([0, t]))` to a crosscut `α` from `a(0)` to `a(0) + R * i` avoiding
   `b([0, t))`, using `schoenflies_closedDisc`, `QuantumZipper.CA.Topo.janiszewski`,
   `N30_1AttachedChart.exists_extended_of_attached_arc`, and `N30_1SphereCrosscut.exists_planar_crosscut`.
4. `signed_of_gateArc_outer`: combines (1)–(3) with `N27_3GatePairRule.signed_of_halfplane_straight`
   to produce BOTH a normalized half-plane straightener `(F, L)` AND `a.signed b k s t e (b.offset - a.offset)`
   whenever `a((s, T])` lies in the outer component of `H \ (a([0, s]) ∪ b([0, t]))`.
5. `activeChart_eq_pos_mul` & `closed_opp_of_crossesFromRightAt`: proves via
   `QuantumZipper.CA.exists_realMobius_of_bijOn_H` and `InteractingSLE.Restart.exists_firstContactChart`
   that any `IsActiveChart` is a positive real scaling of the canonical first-contact chart `φ₀`,
   and deduces `∃ F : Flattening, F.straight a s ∧ ∀ᶠ q in 𝓝[>] t, 0 ≤ F.height e.opp b q`
   directly from `CrossesFromRightAt`, `Supp9B.disjoint_leftSide_rightSide`, and
   `Supp9B.range_subset_closedRightSide`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open Set Filter Topology Metric Bornology Complex
open scoped NNReal ENNReal Real Classical
open InteractingSLE InteractingSLE.Foundations.Schoenflies InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut)
open LQGMetric.JordanMap

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-! ## Section 1: Real-axis `PairLift` normalization and half-disk boundary geometry -/

/-- Any global `PairLift univ F L` for a homeomorphism `F` mapping `ℝ` strictly increasingly
into `ℝ` can be shifted by an integer multiple of `fullTurn` so that `L x y = 0` for all real `x < y`. -/
theorem pairLift_normalize_real_axis {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ}
    (hPL : PairLift univ F L)
    (hR : ∀ x : ℝ, (F x).im = 0)
    (hRmono : StrictMono (fun x : ℝ => (F x).re)) :
    ∃ L' : ℂ → ℂ → ℝ, PairLift univ F L' ∧ ∀ x y : ℝ, x < y → L' x y = 0 := by
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS_conv : Convex ℝ S := fun p hp q hq a b ha hb hab => by
    change a * p.1 + b * q.1 < a * p.2 + b * q.2
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hq
    · rcases hb.eq_or_lt with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hp
      · nlinarith
  have hS_conn : IsConnected S := hS_conv.isConnected ⟨(0, 1), zero_lt_one⟩
  let g : ℝ × ℝ → ℝ := fun p => L (p.1 : ℂ) (p.2 : ℂ) / fullTurn
  have hg_cont : ContinuousOn g S := by
    have hpair : ContinuousOn (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) S :=
      (Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd) |>.continuousOn
    have hmaps : MapsTo (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) S
        {q : ℂ × ℂ | q.1 ∈ univ ∧ q.2 ∈ univ ∧ q.1 ≠ q.2} := fun p hp =>
      ⟨trivial, trivial, fun h => hp.ne (Complex.ofReal_injective h)⟩
    exact (hPL.1.comp hpair hmaps).div_const fullTurn
  have hg_int : ∀ p ∈ S, ∃ k : ℤ, g p = (k : ℝ) := fun p hp => by
    have hne : (p.1 : ℂ) ≠ (p.2 : ℂ) := fun h => hp.ne (Complex.ofReal_injective h)
    have hL := (hPL.2 (p.1 : ℂ) trivial (p.2 : ℂ) trivial hne).1
    have hpos : 0 < ((F p.2).re - (F p.1).re) / (p.2 - p.1) :=
      div_pos (sub_pos.2 (hRmono hp)) (sub_pos.2 hp)
    have hquot : (F p.2 - F p.1) / ((p.2 : ℂ) - (p.1 : ℂ)) =
        (((F p.2).re - (F p.1).re) / (p.2 - p.1) : ℝ) := by
      have hnum : F p.2 - F p.1 = (((F p.2).re - (F p.1).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [hR])
      rw [hnum, ← Complex.ofReal_sub, ← Complex.ofReal_div]
    rw [hquot] at hL
    have harg0 : ArgOf 0 ((((F p.2).re - (F p.1).re) / (p.2 - p.1) : ℝ) : ℂ) := by
      simpa [Complex.arg_ofReal_of_nonneg hpos.le] using
        N4_2.argOf_arg (Complex.ofReal_ne_zero.2 hpos.ne')
    obtain ⟨k, hk⟩ := argOf_sub_argOf hL harg0
    rw [sub_zero] at hk
    exact ⟨k, by dsimp only [g]; rw [hk, mul_div_cancel_right₀ _ fullTurn_pos.ne']⟩
  obtain ⟨k₀, hk₀⟩ := hg_int (0, 1) zero_lt_one
  have hg_const : ∀ p ∈ S, g p = (k₀ : ℝ) := fun p hp => by
    by_contra hne
    obtain ⟨k, hk⟩ := hg_int p hp
    have hkk : k ≠ k₀ := fun h => hne (by rw [hk, h])
    have hconn_im := hS_conn.image g hg_cont
    have hm1 : (k₀ : ℝ) ∈ g '' S := ⟨(0, 1), zero_lt_one, hk₀.symm⟩
    have hm2 : (k : ℝ) ∈ g '' S := ⟨p, hp, hk.symm⟩
    have hmid : (if k₀ < k then (k₀ : ℝ) + 1 / 2 else (k₀ : ℝ) - 1 / 2) ∈ g '' S := by
      refine hconn_im.Icc_subset ?_ ?_ ?_
      · split_ifs; exact hm1; exact hm2
      · split_ifs; exact hm2; exact hm1
      · split_ifs with hlt
        · have : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show k₀ + 1 ≤ k by omega)
          exact ⟨by linarith, by linarith⟩
        · have : (k : ℝ) ≤ (k₀ : ℝ) - 1 := by exact_mod_cast (show k ≤ k₀ - 1 by omega)
          exact ⟨by linarith, by linarith⟩
    obtain ⟨q, hq, hgq⟩ := hmid
    obtain ⟨j, hj⟩ := hg_int q hq
    rw [hj] at hgq
    split_ifs at hgq
    · have : (2 * (j - k₀) : ℤ) = 1 := by exact_mod_cast (show ((2 * (j - k₀) : ℤ) : ℝ) = 1 by push_cast; linarith)
      omega
    · have : (2 * (j - k₀) : ℤ) = -1 := by exact_mod_cast (show ((2 * (j - k₀) : ℤ) : ℝ) = -1 by push_cast; linarith)
      omega
  let L' : ℂ → ℂ → ℝ := fun z w => L z w - fullTurn * (k₀ : ℝ)
  refine ⟨L', ⟨hPL.1.sub continuousOn_const, fun z hz w hw hzw => ?_⟩, fun x y hxy => ?_⟩
  · obtain ⟨harg, hsym⟩ := hPL.2 z hz w hw hzw
    refine ⟨?_, by dsimp only [L']; linarith⟩
    refine ⟨harg.1, ?_⟩
    have hcis : cis (L' z w) = cis (L z w) := by
      dsimp only [L']
      have heq : L z w - fullTurn * (k₀ : ℝ) = L z w + ((-k₀ : ℤ) : ℝ) * fullTurn := by
        push_cast; ring
      rw [heq, N21_2.cis_add, show (((-k₀ : ℤ) : ℝ) * fullTurn) = ((-k₀ : ℤ) : ℝ) * (2 * π) from rfl,
        N21_2.cis_int, mul_one]
    rw [hcis]; exact harg.2
  · have h1 := hg_const (x, y) hxy
    dsimp only [g] at h1
    dsimp only [L']
    have h2 := (div_eq_iff fullTurn_pos.ne').1 h1
    linarith

/-- Any homeomorphism `F : ℂ ≃ₜ ℂ` equal to `id` outside `ball 0 R` satisfies `AsympLinear F 1`,
hence admits a global `PairLift univ F L`. -/
theorem pairLift_of_eq_id_outside {F : ℂ ≃ₜ ℂ} {R : ℝ} (hF_id : ∀ z : ℂ, R ≤ ‖z‖ → F z = z) :
    ∃ L, PairLift univ F L := by
  refine pairLift_of_asympLinear (c := 1) ⟨one_ne_zero, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop (max R 1))] with z hz
  have hR : R ≤ ‖z‖ := (le_max_left R 1).trans hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hz))
  rw [hF_id z hR, div_self hz0]

/-- Standard left boundary arc of the upper half-disk `D_R = ball 0 R ∩ H` from `0` to `R * i`:
`0 → -R` along `ℝ`, then `-R → R * i` along the upper-left quarter-circle. -/
def halfDiskLeftArc (R : ℝ) (τ : ℝ) : ℂ :=
  if τ ≤ 1 / 2 then ((-2 * R * τ : ℝ) : ℂ)
  else (R : ℂ) * Complex.exp (((3 * π / 2 - π * τ : ℝ) : ℂ) * Complex.I)

/-- Standard right boundary arc of the upper half-disk `D_R = ball 0 R ∩ H` from `0` to `R * i`:
`0 → +R` along `ℝ`, then `+R → R * i` along the upper-right quarter-circle. -/
def halfDiskRightArc (R : ℝ) (τ : ℝ) : ℂ :=
  if τ ≤ 1 / 2 then ((2 * R * τ : ℝ) : ℂ)
  else (R : ℂ) * Complex.exp (((π * τ - π / 2 : ℝ) : ℂ) * Complex.I)

/-- Standard vertical axis arc from `0` to `R * i`. -/
def halfDiskVertArc (R : ℝ) (τ : ℝ) : ℂ := ((R * τ : ℝ) : ℂ) * Complex.I

theorem isArcFrom_halfDiskVertArc {R : ℝ} (hR : 0 < R) :
    IsArcFrom (halfDiskVertArc R) 0 ((R : ℂ) * Complex.I) := by
  refine ⟨by unfold halfDiskVertArc; fun_prop, fun t₁ _ t₂ _ he => ?_,
    by simp [halfDiskVertArc], by simp [halfDiskVertArc]⟩
  have := congrArg Complex.im he
  simp [halfDiskVertArc] at this
  exact mul_left_cancel₀ hR.ne' this

theorem isArcFrom_halfDiskLeftArc {R : ℝ} (hR : 0 < R) :
    IsArcFrom (halfDiskLeftArc R) 0 ((R : ℂ) * Complex.I) := by
  have hmid : (R : ℂ) * Complex.exp (((3 * π / 2 - π * (1 / 2) : ℝ) : ℂ) * Complex.I) = ((-R : ℝ) : ℂ) := by
    rw [show (3 * π / 2 - π * (1 / 2) : ℝ) = π by ring, Complex.exp_pi_mul_I]
    push_cast; ring
  have hcont : ContinuousOn (halfDiskLeftArc R) (Icc 0 1) := by
    have hsp : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hsp]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact ((by fun_prop : Continuous fun τ : ℝ => ((-2 * R * τ : ℝ) : ℂ)).continuousOn).congr
        fun τ hτ => by simp [halfDiskLeftArc, hτ.2]
    · exact ((by fun_prop : Continuous fun τ : ℝ =>
        (R : ℂ) * Complex.exp (((3 * π / 2 - π * τ : ℝ) : ℂ) * Complex.I)).continuousOn).congr
        fun τ hτ => by
          unfold halfDiskLeftArc
          split_ifs with h
          · have hτ' : τ = 1 / 2 := le_antisymm h hτ.1
            subst hτ'; rw [hmid]; push_cast; ring
          · rfl
  have hinj : InjOn (halfDiskLeftArc R) (Icc 0 1) := fun t₁ ht₁ t₂ ht₂ he => by
    unfold halfDiskLeftArc at he
    have hsin_pos : ∀ τ ∈ Ioc (1 / 2 : ℝ) 1, 0 < Real.sin (3 * π / 2 - π * τ) := fun τ hτ =>
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hτ.2]) (by nlinarith [Real.pi_pos, hτ.1])
    split_ifs at he with h1 h2
    · have := congrArg Complex.re he; simp at this; nlinarith [hR]
    · have him := congrArg Complex.im he
      simp [Complex.exp_ofReal_mul_I_im] at him
      have hs := hsin_pos t₂ ⟨lt_of_not_ge h2, ht₂.2⟩
      nlinarith [mul_pos hR hs]
    · have him := congrArg Complex.im he
      simp [Complex.exp_ofReal_mul_I_im] at him
      have hs := hsin_pos t₁ ⟨lt_of_not_ge h1, ht₁.2⟩
      nlinarith [mul_pos hR hs]
    · have h1' : 1 / 2 < t₁ := lt_of_not_ge h1
      have h2' : 1 / 2 < t₂ := lt_of_not_ge h2
      have hexp : Complex.exp (((3 * π / 2 - π * t₁ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((3 * π / 2 - π * t₂ : ℝ) : ℂ) * Complex.I) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') he
      have hcos : Real.cos (3 * π / 2 - π * t₁) = Real.cos (3 * π / 2 - π * t₂) := by
        simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hexp
      have ha1 : 3 * π / 2 - π * t₁ ∈ Icc 0 π := ⟨by nlinarith [Real.pi_pos, ht₁.2], by nlinarith [Real.pi_pos, h1']⟩
      have ha2 : 3 * π / 2 - π * t₂ ∈ Icc 0 π := ⟨by nlinarith [Real.pi_pos, ht₂.2], by nlinarith [Real.pi_pos, h2']⟩
      have heq := Real.injOn_cos ha1 ha2 hcos
      nlinarith [Real.pi_pos]
  refine ⟨hcont, hinj, by simp [halfDiskLeftArc], ?_⟩
  simp only [halfDiskLeftArc, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
  rw [show (3 * π / 2 - π * 1 : ℝ) = π / 2 by ring, Complex.exp_pi_div_two_mul_I]

theorem isArcFrom_halfDiskRightArc {R : ℝ} (hR : 0 < R) :
    IsArcFrom (halfDiskRightArc R) 0 ((R : ℂ) * Complex.I) := by
  have hmid : (R : ℂ) * Complex.exp (((π * (1 / 2) - π / 2 : ℝ) : ℂ) * Complex.I) = ((R : ℝ) : ℂ) := by
    rw [show (π * (1 / 2) - π / 2 : ℝ) = 0 by ring]; simp
  have hcont : ContinuousOn (halfDiskRightArc R) (Icc 0 1) := by
    have hsp : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hsp]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact ((by fun_prop : Continuous fun τ : ℝ => ((2 * R * τ : ℝ) : ℂ)).continuousOn).congr
        fun τ hτ => by simp [halfDiskRightArc, hτ.2]
    · exact ((by fun_prop : Continuous fun τ : ℝ =>
        (R : ℂ) * Complex.exp (((π * τ - π / 2 : ℝ) : ℂ) * Complex.I)).continuousOn).congr
        fun τ hτ => by
          unfold halfDiskRightArc
          split_ifs with h
          · have hτ' : τ = 1 / 2 := le_antisymm h hτ.1
            subst hτ'; rw [hmid]; push_cast; ring
          · rfl
  have hinj : InjOn (halfDiskRightArc R) (Icc 0 1) := fun t₁ ht₁ t₂ ht₂ he => by
    unfold halfDiskRightArc at he
    have hsin_pos : ∀ τ ∈ Ioc (1 / 2 : ℝ) 1, 0 < Real.sin (π * τ - π / 2) := fun τ hτ =>
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hτ.1]) (by nlinarith [Real.pi_pos, hτ.2])
    split_ifs at he with h1 h2
    · have := congrArg Complex.re he; simp at this; nlinarith [hR]
    · have him := congrArg Complex.im he
      simp [Complex.exp_ofReal_mul_I_im] at him
      have hs := hsin_pos t₂ ⟨lt_of_not_ge h2, ht₂.2⟩
      nlinarith [mul_pos hR hs]
    · have him := congrArg Complex.im he
      simp [Complex.exp_ofReal_mul_I_im] at him
      have hs := hsin_pos t₁ ⟨lt_of_not_ge h1, ht₁.2⟩
      nlinarith [mul_pos hR hs]
    · have h1' : 1 / 2 < t₁ := lt_of_not_ge h1
      have h2' : 1 / 2 < t₂ := lt_of_not_ge h2
      have hexp : Complex.exp (((π * t₁ - π / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((π * t₂ - π / 2 : ℝ) : ℂ) * Complex.I) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') he
      have hcos : Real.cos (π * t₁ - π / 2) = Real.cos (π * t₂ - π / 2) := by
        simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hexp
      have ha1 : π * t₁ - π / 2 ∈ Icc 0 π := ⟨by nlinarith [Real.pi_pos, h1'], by nlinarith [Real.pi_pos, ht₁.2]⟩
      have ha2 : π * t₂ - π / 2 ∈ Icc 0 π := ⟨by nlinarith [Real.pi_pos, h2'], by nlinarith [Real.pi_pos, ht₂.2]⟩
      have heq := Real.injOn_cos ha1 ha2 hcos
      nlinarith [Real.pi_pos]
  refine ⟨hcont, hinj, by simp [halfDiskRightArc], ?_⟩
  simp only [halfDiskRightArc, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
  rw [show (π * 1 - π / 2 : ℝ) = π / 2 by ring, Complex.exp_pi_div_two_mul_I]

/-- Exact characterization of the upper half-disk boundary `arc γ_L ∪ arc γ_R`, its interior
`ball 0 R ∩ H`, and its left/right quarter-disk interiors. -/
theorem halfDisk_jordan_faces {R : ℝ} (hR : 0 < R) :
    arc (halfDiskLeftArc R) ∩ arc (halfDiskRightArc R) ⊆ {0, (R : ℂ) * Complex.I} ∧
    jordanIn (arc (halfDiskLeftArc R) ∪ arc (halfDiskRightArc R)) = ball 0 R ∩ H ∧
    jordanIn (arc (halfDiskLeftArc R) ∪ arc (halfDiskVertArc R)) = {z ∈ ball 0 R | z.re < 0 ∧ 0 < z.im} ∧
    jordanIn (arc (halfDiskRightArc R) ∪ arc (halfDiskVertArc R)) = {z ∈ ball 0 R | 0 < z.re ∧ 0 < z.im} := by
  let γL := halfDiskLeftArc R
  let γR := halfDiskRightArc R
  let α₀ := halfDiskVertArc R
  have hL_re : ∀ z ∈ arc γL, z.re ≤ 0 ∧ 0 ≤ z.im ∧ ‖z‖ ≤ R ∧ (z.im = 0 ∨ ‖z‖ = R) := by
    rintro _ ⟨τ, hτ, rfl⟩
    unfold γL halfDiskLeftArc
    split_ifs with h
    · refine ⟨by simp; nlinarith [hR, hτ.1], by simp, ?_, Or.inl (by simp)⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [hR, hτ.1])]
      nlinarith [hR, h]
    · have h1 : 1 / 2 < τ := lt_of_not_ge h
      have hcos : Real.cos (3 * π / 2 - π * τ) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos, hτ.2]) (by nlinarith [Real.pi_pos, h1])
      have hsin : 0 ≤ Real.sin (3 * π / 2 - π * τ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hτ.2]) (by nlinarith [Real.pi_pos, h1])
      have hnorm : ‖(R : ℂ) * Complex.exp (((3 * π / 2 - π * τ : ℝ) : ℂ) * Complex.I)‖ = R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by simp [Complex.exp_ofReal_mul_I_re]; exact mul_nonpos_of_nonneg_of_nonpos hR.le hcos,
             by simp [Complex.exp_ofReal_mul_I_im]; exact mul_nonneg hR.le hsin,
             hnorm.le, Or.inr hnorm⟩
  have hR_re : ∀ z ∈ arc γR, 0 ≤ z.re ∧ 0 ≤ z.im ∧ ‖z‖ ≤ R ∧ (z.im = 0 ∨ ‖z‖ = R) := by
    rintro _ ⟨τ, hτ, rfl⟩
    unfold γR halfDiskRightArc
    split_ifs with h
    · refine ⟨by simp; nlinarith [hR, hτ.1], by simp, ?_, Or.inl (by simp)⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hR, hτ.1])]
      nlinarith [hR, h]
    · have h1 : 1 / 2 < τ := lt_of_not_ge h
      have hcos : 0 ≤ Real.cos (π * τ - π / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, h1], by nlinarith [Real.pi_pos, hτ.2]⟩
      have hsin : 0 ≤ Real.sin (π * τ - π / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, h1]) (by nlinarith [Real.pi_pos, hτ.2])
      have hnorm : ‖(R : ℂ) * Complex.exp (((π * τ - π / 2 : ℝ) : ℂ) * Complex.I)‖ = R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by simp [Complex.exp_ofReal_mul_I_re]; exact mul_nonneg hR.le hcos,
             by simp [Complex.exp_ofReal_mul_I_im]; exact mul_nonneg hR.le hsin,
             hnorm.le, Or.inr hnorm⟩
  have hLR_meet : arc γL ∩ arc γR ⊆ {0, (R : ℂ) * Complex.I} := by
    rintro z ⟨hzL, hzR⟩
    have hre0 : z.re = 0 := le_antisymm (hL_re z hzL).1 (hR_re z hzR).1
    rcases (hL_re z hzL).2.2.2 with him0 | hnormR
    · exact Or.inl (Complex.ext hre0 him0)
    · have him_eq : z.im = R := by
        have hsq : z.re ^ 2 + z.im ^ 2 = R ^ 2 := by
          have := Complex.normSq_eq_norm_sq z
          rw [hnormR, Complex.normSq_apply] at this; linarith
        rw [hre0, zero_pow two_ne_zero, zero_add] at hsq
        nlinarith [(hL_re z hzL).2.1, hR]
      exact Or.inr (Complex.ext (by simp [hre0]) (by simp [him_eq]))
  have hJ_D : IsJordanCurve (arc γL ∪ arc γR) :=
    isJordanCurve_arc_union (isArcFrom_halfDiskLeftArc hR) (isArcFrom_halfDiskRightArc hR) hLR_meet
  -- Show `frontier (ball 0 R ∩ H) ⊆ arc γL ∪ arc γR` and `ball 0 R ∩ H` is disjoint from `arc γL ∪ arc γR`!
  have hD_disj : ball (0 : ℂ) R ∩ H ⊆ (arc γL ∪ arc γR)ᶜ := by
    rintro z ⟨hzb, hzH⟩ (hzL | hzR)
    · rcases (hL_re z hzL).2.2.2 with him0 | hnormR
      · exact hzH.ne' him0
      · rw [mem_ball_zero_iff] at hzb; linarith
    · rcases (hR_re z hzR).2.2.2 with him0 | hnormR
      · exact hzH.ne' him0
      · rw [mem_ball_zero_iff] at hzb; linarith
  have hD_compl_conn : IsPreconnected (ball (0 : ℂ) R ∩ H)ᶜ := by
    -- `(ball 0 R ∩ H)ᶜ = {z | z.im ≤ 0} ∪ {z | R ≤ ‖z‖}`, union of two connected sets meeting at `R`!
    have h1 : IsPreconnected {z : ℂ | z.im ≤ 0} :=
      (convex_halfSpace_im_le 0).isPreconnected
    have h2 : IsPreconnected {z : ℂ | R ≤ ‖z‖} := by
      have hsp : IsPreconnected (sphere (0 : ℂ) R) := (isConnected_sphere (by simp : 1 < Module.finrank ℝ ℂ) 0 hR).isPreconnected
      refine (isConnected_compl_ball (by simp : 1 < Module.finrank ℝ ℂ) (0 : ℂ) R).isPreconnected.congr ?_
      ext z; simp [mem_ball_zero_iff]
    have hEq : (ball (0 : ℂ) R ∩ H)ᶜ = {z : ℂ | z.im ≤ 0} ∪ {z : ℂ | R ≤ ‖z‖} := by
      ext z; simp [mem_ball_zero_iff, H]; tauto
    rw [hEq]
    exact h1.union ((R : ℂ)) (by simp) (by simp [abs_of_pos hR]) h2
  have hfr_sub : ∀ z : ℂ, (z.im = 0 ∧ ‖z‖ ≤ R) ∨ (0 ≤ z.im ∧ ‖z‖ = R) → z ∈ arc γL ∪ arc γR := by
    rintro z (⟨him, hn⟩ | ⟨him, hn⟩)
    · have habs : |z.re| ≤ R := by
        have := Complex.abs_re_le_norm z; linarith
      by_cases hre : z.re ≤ 0
      · left; refine ⟨-z.re / (2 * R), ⟨div_nonneg (by linarith) (by positivity),
          (div_le_iff₀ (by positivity)).2 (by linarith [(abs_le.1 habs).1])⟩, ?_⟩
        have hle : -z.re / (2 * R) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith [(abs_le.1 habs).1])
        simp only [γL, halfDiskLeftArc, if_pos hle]
        apply Complex.ext
        · simp; field_simp [hR.ne']; ring
        · simp [him]
      · push_neg at hre
        right; refine ⟨z.re / (2 * R), ⟨div_nonneg hre.le (by positivity),
          (div_le_iff₀ (by positivity)).2 (by linarith [(abs_le.1 habs).2])⟩, ?_⟩
        have hle : z.re / (2 * R) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith [(abs_le.1 habs).2])
        simp only [γR, halfDiskRightArc, if_pos hle]
        apply Complex.ext
        · simp; field_simp [hR.ne']; ring
        · simp [him]
    · have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have harg_nn : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 him
      have harg_le : z.arg ≤ π := Complex.arg_le_pi z
      have hpol : z = (R : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I z; rw [hn] at this; exact this.symm
      by_cases hre : z.re ≤ 0
      · left
        have harg_ge : π / 2 ≤ z.arg := by
          by_contra hlt; push_neg at hlt
          have hre_pos := Complex.arg_lt_pi_div_two_iff.1 hlt
          rcases hre_pos with h1 | h2
          · linarith
          · exact hz0 (Complex.ext (le_antisymm hre (by linarith)) (by linarith [h2.2]))
        let τ : ℝ := (3 * π / 2 - z.arg) / π
        have hτ_mem : τ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) Real.pi_pos.le, (div_le_one Real.pi_pos).2 (by linarith)⟩
        refine ⟨τ, hτ_mem, ?_⟩
        unfold γL halfDiskLeftArc
        by_cases hτ_half : τ ≤ 1 / 2
        · have harg_pi : z.arg = π := le_antisymm harg_le (by
            have := (div_le_iff₀ Real.pi_pos).1 hτ_half; linarith)
          have hτ_eq : τ = 1 / 2 := by dsimp only [τ]; rw [harg_pi]; field_simp [Real.pi_pos.ne']; ring
          rw [if_pos hτ_half, hτ_eq, hpol, harg_pi, Complex.exp_pi_mul_I]; push_cast; ring
        · rw [if_neg hτ_half, hpol]; congr 2
          have : 3 * π / 2 - π * τ = z.arg := by dsimp only [τ]; field_simp [Real.pi_pos.ne']; ring
          exact congrArg Complex.ofReal this
      · push_neg at hre
        right
        have harg_le2 : z.arg ≤ π / 2 := (Complex.arg_lt_pi_div_two_iff.2 (Or.inl hre)).le
        let τ : ℝ := (z.arg + π / 2) / π
        have hτ_mem : τ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) Real.pi_pos.le, (div_le_one Real.pi_pos).2 (by linarith)⟩
        refine ⟨τ, hτ_mem, ?_⟩
        unfold γR halfDiskRightArc
        by_cases hτ_half : τ ≤ 1 / 2
        · have harg_0 : z.arg = 0 := le_antisymm (by
            have := (div_le_iff₀ Real.pi_pos).1 hτ_half; linarith) harg_nn
          have hτ_eq : τ = 1 / 2 := by dsimp only [τ]; rw [harg_0]; field_simp [Real.pi_pos.ne']; ring
          rw [if_pos hτ_half, hτ_eq, hpol, harg_0]; simp; ring
        · rw [if_neg hτ_half, hpol]; congr 2
          have : π * τ - π / 2 = z.arg := by dsimp only [τ]; field_simp [Real.pi_pos.ne']; ring
          exact congrArg Complex.ofReal this
  -- Every point outside `ball 0 R ∩ H` and off `arc γL ∪ arc γR` is in the unbounded complement `jordanOut`!
  have hD_eq : jordanIn (arc γL ∪ arc γR) = ball 0 R ∩ H := by
    have hD_conn : IsPreconnected (ball (0 : ℂ) R ∩ H) :=
      ((convex_ball (0 : ℂ) R).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hD_ext : (ball (0 : ℂ) R ∩ H)ᶜ \ (arc γL ∪ arc γR) ⊆ jordanOut (arc γL ∪ arc γR) := by
      -- `(ball 0 R ∩ H)ᶜ \ (arc γL ∪ arc γR) = {z | z.im < 0} ∪ {z | R < ‖z‖}` is connected and unbounded!
      have hU_eq : (ball (0 : ℂ) R ∩ H)ᶜ \ (arc γL ∪ arc γR) = {z : ℂ | z.im < 0} ∪ {z : ℂ | R < ‖z‖} := by
        ext z; constructor
        · rintro ⟨hz1, hz2⟩
          by_contra h; push_neg at h
          rcases lt_or_eq_of_le h.1 with him_pos | him_0
          · rcases lt_or_eq_of_le h.2 with hn_lt | hn_eq
            · exact hz1 ⟨mem_ball_zero_iff.2 hn_lt, him_pos⟩
            · exact hz2 (hfr_sub z (Or.inr ⟨him_pos.le, hn_eq⟩))
          · exact hz2 (hfr_sub z (Or.inl ⟨him_0.symm, h.2⟩))
        · rintro (him | hnorm)
          · refine ⟨fun h => not_lt.2 him.le h.2, fun h => ?_⟩
            rcases h with hL | hR'
            · linarith [(hL_re z hL).2.1]
            · linarith [(hR_re z hR').2.1]
          · refine ⟨fun h => not_lt.2 (mem_ball_zero_iff.1 h.1).le hnorm, fun h => ?_⟩
            rcases h with hL | hR'
            · linarith [(hL_re z hL).2.2.1]
            · linarith [(hR_re z hR').2.2.1]
      rw [hU_eq]
      have hU_conn : IsPreconnected ({z : ℂ | z.im < 0} ∪ {z : ℂ | R < ‖z‖}) := by
        have h1 : IsPreconnected {z : ℂ | z.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
        have h2 : IsPreconnected {z : ℂ | R < ‖z‖} := by
          refine (isConnected_compl_closedBall (by simp : 1 < Module.finrank ℝ ℂ) (0 : ℂ) R).isPreconnected.congr ?_
          ext z; simp [mem_closedBall_zero_iff]
        exact h1.union (-((R + 1 : ℝ) : ℂ) * Complex.I)
          (by simp; linarith) (by simp [abs_of_pos (by linarith : 0 < R + 1)]) h2
      have hU_unbdd : ¬ IsBounded ({z : ℂ | z.im < 0} ∪ {z : ℂ | R < ‖z‖}) := fun hb => by
        obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : ℂ)
        have hmem : ((max R M + 1 : ℝ) : ℂ) ∈ {z : ℂ | z.im < 0} ∪ {z : ℂ | R < ‖z‖} :=
          Or.inr (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_left R M])]; linarith [le_max_left R M])
        have hle := mem_closedBall_zero_iff.1 (hM hmem)
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_left R M])] at hle
        linarith [le_max_right R M]
      exact subset_jordanOut_of_not_isBounded hU_conn (by rw [← hU_eq]; exact diff_subset_compl _ _) hU_unbdd
    -- Now `jordanIn (arc γL ∪ arc γR)` is a nonempty open subset of `ball 0 R ∩ H`,
    -- and `ball 0 R ∩ H` is connected and off `arc γL ∪ arc γR`, so they are equal!
    have hsub1 : jordanIn (arc γL ∪ arc γR) ⊆ ball 0 R ∩ H := fun z hz => by
      by_contra hnot
      exact Set.disjoint_left.1 (WangWu.disjoint_jordanIn_jordanOut _) hz (hD_ext ⟨hnot, hz.1⟩)
    rcases subset_jordanIn_or_subset_jordanOut hJ_D hD_conn hD_disj with hsub2 | hsub2
    · exact Subset.antisymm hsub1 hsub2
    · obtain ⟨z, hz⟩ := WangWu.nonempty_jordanIn hJ_D
      exact absurd (hsub2 (hsub1 hz)) (Set.disjoint_left.1 (WangWu.disjoint_jordanIn_jordanOut _) hz)
  -- Now apply `ThetaCurve.jordanIn_diff_arc` to `α₀` inside `ball 0 R ∩ H`!
  have hLα : arc γL ∩ arc α₀ ⊆ {0, (R : ℂ) * Complex.I} := by
    rintro z ⟨hzL, τ, hτ, rfl⟩
    rcases (hL_re _ hzL).2.2.2 with him0 | hnormR
    · simp [α₀, halfDiskVertArc] at him0
      have hτ0 : τ = 0 := (mul_eq_zero.1 him0).resolve_left hR.ne'
      subst hτ0; exact Or.inl (by simp [α₀, halfDiskVertArc])
    · simp [α₀, halfDiskVertArc, abs_of_pos hR, abs_of_nonneg hτ.1] at hnormR
      have hτ1 : τ = 1 := by nlinarith [hR]
      subst hτ1; exact Or.inr (by simp [α₀, halfDiskVertArc])
  have hRα : arc γR ∩ arc α₀ ⊆ {0, (R : ℂ) * Complex.I} := by
    rintro z ⟨hzR, τ, hτ, rfl⟩
    rcases (hR_re _ hzR).2.2.2 with him0 | hnormR
    · simp [α₀, halfDiskVertArc] at him0
      have hτ0 : τ = 0 := (mul_eq_zero.1 him0).resolve_left hR.ne'
      subst hτ0; exact Or.inl (by simp [α₀, halfDiskVertArc])
    · simp [α₀, halfDiskVertArc, abs_of_pos hR, abs_of_nonneg hτ.1] at hnormR
      have hτ1 : τ = 1 := by nlinarith [hR]
      subst hτ1; exact Or.inr (by simp [α₀, halfDiskVertArc])
  have hα_in : arcInt α₀ ⊆ jordanIn (arc γL ∪ arc γR) := by
    rw [hD_eq]
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]; simp [α₀, halfDiskVertArc, abs_of_pos hR, abs_of_pos hτ.1]; nlinarith [hR, hτ.2]
    · simp [H, α₀, halfDiskVertArc]; exact mul_pos hR hτ.1
  have hsplit := jordanIn_diff_arc (isArcFrom_halfDiskLeftArc hR) (isArcFrom_halfDiskRightArc hR)
    (isArcFrom_halfDiskVertArc hR) hLR_meet hLα hRα hα_in
  rw [hD_eq] at hsplit
  have hQ_union : (ball (0 : ℂ) R ∩ H) \ arc α₀ =
      {z ∈ ball 0 R | z.re < 0 ∧ 0 < z.im} ∪ {z ∈ ball 0 R | 0 < z.re ∧ 0 < z.im} := by
    ext z; constructor
    · rintro ⟨⟨hzb, hzH⟩, hza⟩
      rcases lt_trichotomy z.re 0 with hlt | heq | hgt
      · exact Or.inl ⟨hzb, hlt, hzH⟩
      · exfalso; apply hza
        have him_lt : z.im < R := by
          have := mem_ball_zero_iff.1 hzb
          have h1 := Complex.abs_im_le_norm z
          rw [abs_of_pos hzH] at h1; linarith
        refine ⟨z.im / R, ⟨div_nonneg hzH.le hR.le, (div_le_one hR).2 him_lt.le⟩, ?_⟩
        apply Complex.ext
        · simp [α₀, halfDiskVertArc, heq]
        · simp [α₀, halfDiskVertArc, mul_div_cancel₀ _ hR.ne']
      · exact Or.inr ⟨hzb, hgt, hzH⟩
    · rintro (⟨hzb, hre, him⟩ | ⟨hzb, hre, him⟩)
      · exact ⟨⟨hzb, him⟩, fun ⟨τ, _, he⟩ => by have := congrArg Complex.re he; simp [α₀, halfDiskVertArc] at this; linarith⟩
      · exact ⟨⟨hzb, him⟩, fun ⟨τ, _, he⟩ => by have := congrArg Complex.re he; simp [α₀, halfDiskVertArc] at this; linarith⟩
  have hQL_conn : IsConnected {z ∈ ball (0 : ℂ) R | z.re < 0 ∧ 0 < z.im} :=
    ((convex_ball (0 : ℂ) R).inter ((convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_gt 0))).isConnected
      ⟨⟨-(R / 4), R / 4⟩, by rw [mem_ball_zero_iff]; have : ‖(⟨-(R / 4), R / 4⟩ : ℂ)‖ ^ 2 = R ^ 2 / 8 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        nlinarith [norm_nonneg (⟨-(R / 4), R / 4⟩ : ℂ)], by simp; linarith, by simp; linarith⟩
  have hQR_conn : IsConnected {z ∈ ball (0 : ℂ) R | 0 < z.re ∧ 0 < z.im} :=
    ((convex_ball (0 : ℂ) R).inter ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0))).isConnected
      ⟨⟨R / 4, R / 4⟩, by rw [mem_ball_zero_iff]; have : ‖(⟨R / 4, R / 4⟩ : ℂ)‖ ^ 2 = R ^ 2 / 8 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        nlinarith [norm_nonneg (⟨R / 4, R / 4⟩ : ℂ)], by simp; linarith, by simp; linarith⟩
  have hdisj := disjoint_jordanIn_left_right (isArcFrom_halfDiskLeftArc hR) (isArcFrom_halfDiskRightArc hR)
    (isArcFrom_halfDiskVertArc hR) hLR_meet hLα hRα hα_in
  have hJL := isJordanCurve_arc_union (isArcFrom_halfDiskLeftArc hR) (isArcFrom_halfDiskVertArc hR) hLα
  have hJR := isJordanCurve_arc_union (isArcFrom_halfDiskRightArc hR) (isArcFrom_halfDiskVertArc hR) hRα
  -- Identify `jordanIn (arc γL ∪ arc α₀) = Q_L` by checking that `(-R / 2) ∈ frontier Q_L ∩ (arc γL \ (arc γR ∪ arc α₀))`!
  have hptL : ((-(R / 2) : ℝ) : ℂ) ∈ arc γL ∧ ((-(R / 2) : ℝ) : ℂ) ∉ arc γR ∪ arc α₀ := by
    refine ⟨⟨1 / 4, by norm_num, by simp [γL, halfDiskLeftArc]; push_cast; ring⟩, ?_⟩
    rintro (hR' | ⟨τ, _, he⟩)
    · have := (hR_re _ hR').1; simp at this; linarith
    · have := congrArg Complex.re he; simp [α₀, halfDiskVertArc] at this; linarith
  have hptL_cl : ((-(R / 2) : ℝ) : ℂ) ∈ closure {z ∈ ball (0 : ℂ) R | z.re < 0 ∧ 0 < z.im} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min (ε / 2) (R / 4)
    refine ⟨⟨-(R / 2), δ⟩, ⟨?_, by simp; linarith, by simp [δ]; positivity⟩, ?_⟩
    · rw [mem_ball_zero_iff]
      have hδ : δ ≤ R / 4 := min_le_right _ _
      have hsq : ‖(⟨-(R / 2), δ⟩ : ℂ)‖ ^ 2 ≤ (5 / 16) * R ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [show 0 < δ by positivity]
      nlinarith [norm_nonneg (⟨-(R / 2), δ⟩ : ℂ)]
    · rw [dist_eq_norm]
      have : (⟨-(R / 2), δ⟩ : ℂ) - ((-(R / 2) : ℝ) : ℂ) = (δ : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hQL_sub_off : {z ∈ ball (0 : ℂ) R | z.re < 0 ∧ 0 < z.im} ⊆ (arc γL ∪ arc α₀)ᶜ := fun z hz h => by
    have := hQ_union.symm ▸ Or.inl hz
    exact hD_disj this.1 (h.elim Or.inl (fun hα => absurd hα this.2))
  have hQR_sub_off : {z ∈ ball (0 : ℂ) R | 0 < z.re ∧ 0 < z.im} ⊆ (arc γR ∪ arc α₀)ᶜ := fun z hz h => by
    have := hQ_union.symm ▸ Or.inr hz
    exact hD_disj this.1 (h.elim Or.inr (fun hα => absurd hα this.2))
  -- Wait: `Q_L` is connected and contained in `jordanIn L ∪ jordanIn R` (disjoint open sets!), so `Q_L` lies in ONE of them!
  have hQL_in_one : {z ∈ ball (0 : ℂ) R | z.re < 0 ∧ 0 < z.im} ⊆ jordanIn (arc γL ∪ arc α₀) := by
    have hsub : {z ∈ ball (0 : ℂ) R | z.re < 0 ∧ 0 < z.im} ⊆
        jordanIn (arc γL ∪ arc α₀) ∪ jordanIn (arc γR ∪ arc α₀) := by
      rw [← hsplit, hQ_union]; exact subset_union_left
    rcases (hQL_conn.isPreconnected.subset_or_subset (WangWu.isOpen_jordanIn hJL) (WangWu.isOpen_jordanIn hJR)
      (Set.disjoint_iff_inter_eq_empty.1 hdisj ▸ subset_empty_iff.2 rfl) hsub) with hL | hR'
    · exact hL
    · exfalso
      have hmem : ((-(R / 2) : ℝ) : ℂ) ∈ closure (jordanIn (arc γR ∪ arc α₀)) := closure_mono hR' hptL_cl
      rw [WangWu.closure_jordanIn hJR] at hmem
      rcases hmem with hin | hbd
      · exact hD_disj (hsplit.symm ▸ Or.inr hin).1 (Or.inl hptL.1)
      · exact hptL.2 hbd
  have hQR_in_one : {z ∈ ball (0 : ℂ) R | 0 < z.re ∧ 0 < z.im} ⊆ jordanIn (arc γR ∪ arc α₀) := by
    have hsub : {z ∈ ball (0 : ℂ) R | 0 < z.re ∧ 0 < z.im} ⊆
        jordanIn (arc γL ∪ arc α₀) ∪ jordanIn (arc γR ∪ arc α₀) := by
      rw [← hsplit, hQ_union]; exact subset_union_right
    rcases (hQR_conn.isPreconnected.subset_or_subset (WangWu.isOpen_jordanIn hJL) (WangWu.isOpen_jordanIn hJR)
      (Set.disjoint_iff_inter_eq_empty.1 hdisj ▸ subset_empty_iff.2 rfl) hsub) with hL | hR'
    · exfalso
      have hptR : (((R / 2) : ℝ) : ℂ) ∈ arc γR ∧ (((R / 2) : ℝ) : ℂ) ∉ arc γL ∪ arc α₀ := by
        refine ⟨⟨1 / 4, by norm_num, by simp [γR, halfDiskRightArc]; push_cast; ring⟩, ?_⟩
        rintro (hL' | ⟨τ, _, he⟩)
        · have := (hL_re _ hL').1; simp at this; linarith
        · have := congrArg Complex.re he; simp [α₀, halfDiskVertArc] at this; linarith
      have hptR_cl : (((R / 2) : ℝ) : ℂ) ∈ closure {z ∈ ball (0 : ℂ) R | 0 < z.re ∧ 0 < z.im} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ := min (ε / 2) (R / 4)
        refine ⟨⟨R / 2, δ⟩, ⟨?_, by simp; linarith, by simp [δ]; positivity⟩, ?_⟩
        · rw [mem_ball_zero_iff]
          have hδ : δ ≤ R / 4 := min_le_right _ _
          have hsq : ‖(⟨R / 2, δ⟩ : ℂ)‖ ^ 2 ≤ (5 / 16) * R ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [show 0 < δ by positivity]
          nlinarith [norm_nonneg (⟨R / 2, δ⟩ : ℂ)]
        · rw [dist_eq_norm]
          have : (⟨R / 2, δ⟩ : ℂ) - (((R / 2) : ℝ) : ℂ) = (δ : ℂ) * Complex.I := by apply Complex.ext <;> simp
          rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
          exact (min_le_left _ _).trans_lt (half_lt_self hε)
      have hmem := closure_mono hL hptR_cl
      rw [WangWu.closure_jordanIn hJL] at hmem
      rcases hmem with hin | hbd
      · exact hD_disj (hsplit.symm ▸ Or.inl hin).1 (Or.inr hptR.1)
      · exact hptR.2 hbd
    · exact hR'
  refine ⟨hLR_meet, hD_eq, Subset.antisymm ?_ hQL_in_one, Subset.antisymm ?_ hQR_in_one⟩
  · intro z hz
    have hmem : z ∈ {z ∈ ball (0 : ℂ) R | z.re < 0 ∧ 0 < z.im} ∪ {z ∈ ball (0 : ℂ) R | 0 < z.re ∧ 0 < z.im} := by
      rw [← hQ_union, hsplit]; exact Or.inl hz
    exact hmem.resolve_right fun hR' => Set.disjoint_left.1 hdisj hz (hQR_in_one hR')
  · intro z hz
    have hmem : z ∈ {z ∈ ball (0 : ℂ) R | z.re < 0 ∧ 0 < z.im} ∪ {z ∈ ball (0 : ℂ) R | 0 < z.re ∧ 0 < z.im} := by
      rw [← hQ_union, hsplit]; exact Or.inr hz
    exact hmem.resolve_left fun hL' => Set.disjoint_left.1 hdisj (hQL_in_one hL') hz

/-! ## Section 2: Two-chamber half-disk straightener via `schoenflies_closedDisc` + `alexander_trick` -/

/-- Given two Jordan curves `Γ₁, Γ₂` and a homeomorphism `β : Γ₁ ≃ₜ Γ₂`, there exists a
homeomorphism `e : closure (jordanIn Γ₁) ≃ₜ closure (jordanIn Γ₂)` extending `β` on `Γ₁`
and mapping `jordanIn Γ₁` onto `jordanIn Γ₂`. -/
theorem exists_jordanClosure_homeo_of_boundary {Γ₁ Γ₂ : Set ℂ}
    (hΓ₁ : IsJordanCurve Γ₁) (hΓ₂ : IsJordanCurve Γ₂)
    (β : Γ₁ ≃ₜ Γ₂) :
    ∃ e : closure (jordanIn Γ₁) ≃ₜ closure (jordanIn Γ₂),
      (∀ z (hz : z ∈ Γ₁), (e ⟨z, WangWu.mem_closure_jordanIn hΓ₁ hz⟩ : ℂ) = (β ⟨z, hz⟩ : ℂ)) ∧
      (∀ z (hz : z ∈ jordanIn Γ₁), (e ⟨z, subset_closure hz⟩ : ℂ) ∈ jordanIn Γ₂) := by
  obtain ⟨p₁, hp₁⟩ := WangWu.nonempty_jordanIn hΓ₁
  obtain ⟨p₂, hp₂⟩ := WangWu.nonempty_jordanIn hΓ₂
  have hc₁ : connectedComponentIn Γ₁ᶜ p₁ = jordanIn Γ₁ := connectedComponentIn_eq_jordanIn hΓ₁ hp₁
  have hc₂ : connectedComponentIn Γ₂ᶜ p₂ = jordanIn Γ₂ := connectedComponentIn_eq_jordanIn hΓ₂ hp₂
  obtain ⟨e₁, he₁_sph, he₁_ball⟩ :=
    schoenflies_closedDisc hΓ₁ hp₁.1 (hc₁ ▸ WangWu.isBounded_jordanIn hΓ₁)
  obtain ⟨e₂, he₂_sph, he₂_ball⟩ :=
    schoenflies_closedDisc hΓ₂ hp₂.1 (hc₂ ▸ WangWu.isBounded_jordanIn hΓ₂)
  let h1 : closure (connectedComponentIn Γ₁ᶜ p₁) ≃ₜ closure (jordanIn Γ₁) := Homeomorph.setCongr (by rw [hc₁])
  let h2 : closure (connectedComponentIn Γ₂ᶜ p₂) ≃ₜ closure (jordanIn Γ₂) := Homeomorph.setCongr (by rw [hc₂])
  let E₁ : closedBall (0 : ℂ) 1 ≃ₜ closure (jordanIn Γ₁) := e₁.trans h1
  let E₂ : closedBall (0 : ℂ) 1 ≃ₜ closure (jordanIn Γ₂) := e₂.trans h2
  have hE₁_sph : ∀ w (hw : w ∈ sphere (0 : ℂ) 1), (E₁ ⟨w, sphere_subset_closedBall hw⟩ : ℂ) ∈ Γ₁ := fun w hw => by
    rw [← he₁_sph]; exact ⟨⟨w, sphere_subset_closedBall hw⟩, hw, rfl⟩
  have hE₂_sph_mem : ∀ y (hy : y ∈ Γ₂), (E₂.symm ⟨y, WangWu.mem_closure_jordanIn hΓ₂ hy⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := by
    intro y hy
    have : y ∈ (fun z => (e₂ z : ℂ)) '' {z | (z : ℂ) ∈ sphere 0 1} := he₂_sph.symm ▸ hy
    obtain ⟨w, hw, hwy⟩ := this
    have hEq : E₂.symm ⟨y, WangWu.mem_closure_jordanIn hΓ₂ hy⟩ = w :=
      E₂.injective (by simp [E₂, h2]; exact Subtype.ext hwy.symm)
    rwa [hEq]
  let ψ : ℂ → ℂ := fun w =>
    if hw : w ∈ sphere (0 : ℂ) 1 then
      (E₂.symm ⟨(β ⟨(E₁ ⟨w, sphere_subset_closedBall hw⟩ : ℂ), hE₁_sph w hw⟩ : ℂ),
        WangWu.mem_closure_jordanIn hΓ₂ (β _).2⟩ : ℂ)
    else w
  have hψ_cont : ContinuousOn ψ (sphere 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    let f : sphere (0 : ℂ) 1 → ℂ := fun w =>
      (E₂.symm ⟨(β ⟨(E₁ ⟨w.1, sphere_subset_closedBall w.2⟩ : ℂ), hE₁_sph w.1 w.2⟩ : ℂ),
        WangWu.mem_closure_jordanIn hΓ₂ (β _).2⟩ : ℂ)
    have hf : Continuous f := by
      have c1 : Continuous (fun w : sphere (0 : ℂ) 1 => (⟨w.1, sphere_subset_closedBall w.2⟩ : closedBall (0 : ℂ) 1)) :=
        continuous_subtype_val.subtype_mk _
      have c2 : Continuous (fun w : sphere (0 : ℂ) 1 => (⟨(E₁ ⟨w.1, sphere_subset_closedBall w.2⟩ : ℂ), hE₁_sph w.1 w.2⟩ : Γ₁)) :=
        (continuous_subtype_val.comp (E₁.continuous.comp c1)).subtype_mk _
      have c3 : Continuous (fun w : sphere (0 : ℂ) 1 => (⟨(β ⟨(E₁ ⟨w.1, sphere_subset_closedBall w.2⟩ : ℂ), hE₁_sph w.1 w.2⟩ : ℂ),
          WangWu.mem_closure_jordanIn hΓ₂ (β _).2⟩ : closure (jordanIn Γ₂))) :=
        (continuous_subtype_val.comp (β.continuous.comp c2)).subtype_mk _
      exact continuous_subtype_val.comp (E₂.symm.continuous.comp c3)
    exact hf.congr fun w => (dif_pos w.2).symm
  have hψ_maps : MapsTo ψ (sphere 0 1) (sphere 0 1) := fun w hw => by
    simp only [ψ, dif_pos hw]; exact hE₂_sph_mem _ (β _).2
  have hψ_inj : InjOn ψ (sphere 0 1) := fun w₁ hw₁ w₂ hw₂ he => by
    simp only [ψ, dif_pos hw₁, dif_pos hw₂] at he
    have h1 := E₂.symm.injective (Subtype.ext he)
    have h2 := β.injective (Subtype.ext (congrArg Subtype.val h1))
    have h3 := E₁.injective (Subtype.ext (congrArg Subtype.val h2))
    exact congrArg Subtype.val h3
  have hψ_surj : SurjOn ψ (sphere 0 1) (sphere 0 1) := fun v hv => by
    have hv_Γ₂ : (E₂ ⟨v, sphere_subset_closedBall hv⟩ : ℂ) ∈ Γ₂ := by
      rw [← he₂_sph]; exact ⟨⟨v, sphere_subset_closedBall hv⟩, hv, rfl⟩
    let x := β.symm ⟨(E₂ ⟨v, sphere_subset_closedBall hv⟩ : ℂ), hv_Γ₂⟩
    have hx_sph : (E₁.symm ⟨x.1, WangWu.mem_closure_jordanIn hΓ₁ x.2⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := by
      have : x.1 ∈ (fun z => (e₁ z : ℂ)) '' {z | (z : ℂ) ∈ sphere 0 1} := he₁_sph.symm ▸ x.2
      obtain ⟨w, hw, hwx⟩ := this
      have hEq : E₁.symm ⟨x.1, WangWu.mem_closure_jordanIn hΓ₁ x.2⟩ = w :=
        E₁.injective (by simp [E₁, h1]; exact Subtype.ext hwx.symm)
      rwa [hEq]
    refine ⟨(E₁.symm ⟨x.1, WangWu.mem_closure_jordanIn hΓ₁ x.2⟩ : ℂ), hx_sph, ?_⟩
    simp only [ψ, dif_pos hx_sph]
    have hE1_eq : (E₁ ⟨(E₁.symm ⟨x.1, WangWu.mem_closure_jordanIn hΓ₁ x.2⟩ : ℂ),
        sphere_subset_closedBall hx_sph⟩ : ℂ) = x.1 := by
      have := congrArg Subtype.val (E₁.apply_symm_apply ⟨x.1, WangWu.mem_closure_jordanIn hΓ₁ x.2⟩)
      exact this
    have hβ_eq : (β ⟨(E₁ ⟨(E₁.symm ⟨x.1, WangWu.mem_closure_jordanIn hΓ₁ x.2⟩ : ℂ),
        sphere_subset_closedBall hx_sph⟩ : ℂ), hE₁_sph _ hx_sph⟩ : ℂ) =
        (E₂ ⟨v, sphere_subset_closedBall hv⟩ : ℂ) := by
      have : (⟨(E₁ ⟨(E₁.symm ⟨x.1, WangWu.mem_closure_jordanIn hΓ₁ x.2⟩ : ℂ),
          sphere_subset_closedBall hx_sph⟩ : ℂ), hE₁_sph _ hx_sph⟩ : Γ₁) = x := Subtype.ext hE1_eq
      rw [this]; exact congrArg Subtype.val (β.apply_symm_apply _)
    have hSub : (⟨(β ⟨(E₁ ⟨(E₁.symm ⟨x.1, WangWu.mem_closure_jordanIn hΓ₁ x.2⟩ : ℂ),
        sphere_subset_closedBall hx_sph⟩ : ℂ), hE₁_sph _ hx_sph⟩ : ℂ),
        WangWu.mem_closure_jordanIn hΓ₂ (β _).2⟩ : closure (jordanIn Γ₂)) =
        E₂ ⟨v, sphere_subset_closedBall hv⟩ := Subtype.ext hβ_eq
    rw [hSub, E₂.symm_apply_apply]
  obtain ⟨Ψ, hΨ_cont, hΨ_inj, hΨ_norm, hΨ_sph, hΨ_ball, hΨ_cl, _⟩ :=
    alexander_trick hψ_cont hψ_maps hψ_inj hψ_surj
  haveI : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let Ψd_fun : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun w =>
    ⟨Ψ w.1, by rw [← hΨ_cl]; exact mem_image_of_mem Ψ w.2⟩
  have hΨd_bij : Function.Bijective Ψd_fun :=
    ⟨fun a b h => Subtype.ext (hΨ_inj (congrArg Subtype.val h)),
     fun y => by obtain ⟨x, hx, hxy⟩ := hΨ_cl.symm ▸ y.2; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let Ψd : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψd_fun hΨd_bij)
      ((hΨ_cont.comp continuous_subtype_val).subtype_mk _)
  let e : closure (jordanIn Γ₁) ≃ₜ closure (jordanIn Γ₂) := (E₁.symm.trans Ψd).trans E₂
  refine ⟨e, fun z hz => ?_, fun z hz => ?_⟩
  · have hw_sph : (E₁.symm ⟨z, WangWu.mem_closure_jordanIn hΓ₁ hz⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := by
      have : z ∈ (fun w => (e₁ w : ℂ)) '' {w | (w : ℂ) ∈ sphere 0 1} := he₁_sph.symm ▸ hz
      obtain ⟨w, hw, hwz⟩ := this
      have hEq : E₁.symm ⟨z, WangWu.mem_closure_jordanIn hΓ₁ hz⟩ = w :=
        E₁.injective (by simp [E₁, h1]; exact Subtype.ext hwz.symm)
      rwa [hEq]
    change (E₂ (Ψd (E₁.symm ⟨z, WangWu.mem_closure_jordanIn hΓ₁ hz⟩)) : ℂ) = _
    have hΨ_eq : (Ψd (E₁.symm ⟨z, WangWu.mem_closure_jordanIn hΓ₁ hz⟩) : ℂ) =
        ψ (E₁.symm ⟨z, WangWu.mem_closure_jordanIn hΓ₁ hz⟩ : ℂ) := hΨ_sph _ hw_sph
    have hE1_z : (E₁ ⟨(E₁.symm ⟨z, WangWu.mem_closure_jordanIn hΓ₁ hz⟩ : ℂ),
        sphere_subset_closedBall hw_sph⟩ : ℂ) = z :=
      congrArg Subtype.val (E₁.apply_symm_apply ⟨z, WangWu.mem_closure_jordanIn hΓ₁ hz⟩)
    have hΨ_eq' : Ψd (E₁.symm ⟨z, WangWu.mem_closure_jordanIn hΓ₁ hz⟩) =
        E₂.symm ⟨(β ⟨z, hz⟩ : ℂ), WangWu.mem_closure_jordanIn hΓ₂ (β ⟨z, hz⟩).2⟩ := by
      apply Subtype.ext
      rw [hΨ_eq]; simp only [ψ, dif_pos hw_sph]
      have : (⟨(E₁ ⟨(E₁.symm ⟨z, WangWu.mem_closure_jordanIn hΓ₁ hz⟩ : ℂ),
          sphere_subset_closedBall hw_sph⟩ : ℂ), hE₁_sph _ hw_sph⟩ : Γ₁) = ⟨z, hz⟩ := Subtype.ext hE1_z
      rw [this]
    rw [hΨ_eq', E₂.apply_symm_apply]
  · have hw_ball : (E₁.symm ⟨z, subset_closure hz⟩ : ℂ) ∈ ball (0 : ℂ) 1 := by
      have : z ∈ (fun w => (e₁ w : ℂ)) '' {w | (w : ℂ) ∈ ball 0 1} := (hc₁ ▸ he₁_ball).symm ▸ hz
      obtain ⟨w, hw, hwz⟩ := this
      have hEq : E₁.symm ⟨z, subset_closure hz⟩ = w :=
        E₁.injective (by simp [E₁, h1]; exact Subtype.ext hwz.symm)
      rwa [hEq]
    have hΨ_mem : (Ψd (E₁.symm ⟨z, subset_closure hz⟩) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [← hΨ_ball]; exact ⟨_, hw_ball, rfl⟩
    have : (E₂ (Ψd (E₁.symm ⟨z, subset_closure hz⟩)) : ℂ) ∈ connectedComponentIn Γ₂ᶜ p₂ := by
      rw [← he₂_ball]; exact ⟨Ψd (E₁.symm ⟨z, subset_closure hz⟩), hΨ_mem, rfl⟩
    rwa [hc₂] at this

/-- **Two-chamber half-disk straightener**: for any crosscut `α` of `D_R = ball 0 R ∩ H`
from `0` to `R * i`, there is a global homeomorphism `F : ℂ ≃ₜ ℂ` fixing `D_Rᶜ`
(hence all of `ℝ`, `-H`, and `{‖z‖ ≥ R}`), preserving `H`, mapping `α τ ↦ (R * τ) * i`,
and sending every connected subset `S ⊆ closure D_R \ arc α` meeting `e.sign * y₀ > 0`
(`y₀ ∈ Ioo (-R) R`) into `{w | 0 < e.sign * w.re}`. -/
theorem exists_halfDisk_straightener {R : ℝ} (hR : 0 < R) {α : ℝ → ℂ}
    (hα : IsArcFrom α 0 ((R : ℂ) * Complex.I))
    (hα_in : arcInt α ⊆ ball 0 R ∩ H) :
    ∃ F : ℂ ≃ₜ ℂ,
      (∀ z ∉ ball (0 : ℂ) R ∩ H, F z = z) ∧
      MapsTo F H H ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, F (α τ) = ((R * τ : ℝ) : ℂ) * Complex.I) ∧
      ∀ (e : Side) (S : Set ℂ), IsPreconnected S → S ⊆ closure (ball 0 R ∩ H) \ arc α →
        (∃ y₀ ∈ Ioo (-R) R, 0 < e.sign * y₀ ∧ (y₀ : ℂ) ∈ S) →
        ∀ z ∈ S, 0 < e.sign * (F z).re := by
  let γL := halfDiskLeftArc R
  let γR := halfDiskRightArc R
  let α₀ := halfDiskVertArc R
  have hγL := isArcFrom_halfDiskLeftArc hR
  have hγR := isArcFrom_halfDiskRightArc hR
  have hα₀ := isArcFrom_halfDiskVertArc hR
  obtain ⟨hLR_meet, hD_eq, hQL_eq, hQR_eq⟩ := halfDisk_jordan_faces hR
  have hα_in' : arcInt α ⊆ jordanIn (arc γL ∪ arc γR) := hD_eq.symm ▸ hα_in
  have hLα : arc γL ∩ arc α ⊆ {0, (R : ℂ) * Complex.I} := by
    rintro z ⟨hzL, hzα⟩
    rcases hα.mem_arc hzα with h | rfl | rfl
    · exact absurd (hα_in' h).1 (not_not.2 (Or.inl hzL))
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hRα : arc γR ∩ arc α ⊆ {0, (R : ℂ) * Complex.I} := by
    rintro z ⟨hzR, hzα⟩
    rcases hα.mem_arc hzα with h | rfl | rfl
    · exact absurd (hα_in' h).1 (not_not.2 (Or.inr hzR))
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hLα₀ : arc γL ∩ arc α₀ ⊆ {0, (R : ℂ) * Complex.I} := by
    rintro z ⟨hzL, τ, hτ, rfl⟩
    rcases eq_or_lt_of_le hτ.1 with rfl | h0
    · exact Or.inl (by simp [α₀, halfDiskVertArc])
    · rcases eq_or_lt_of_le hτ.2 with rfl | h1
      · exact Or.inr (by simp [α₀, halfDiskVertArc])
      · exfalso
        have hin : α₀ τ ∈ ball 0 R ∩ H :=
          ⟨by rw [mem_ball_zero_iff]; simp [α₀, halfDiskVertArc, abs_of_pos hR, abs_of_pos h0]; nlinarith [hR],
           by simp [H, α₀, halfDiskVertArc]; exact mul_pos hR h0⟩
        exact (hD_eq.symm ▸ hin).1 (Or.inl hzL)
  have hRα₀ : arc γR ∩ arc α₀ ⊆ {0, (R : ℂ) * Complex.I} := by
    rintro z ⟨hzR, τ, hτ, rfl⟩
    rcases eq_or_lt_of_le hτ.1 with rfl | h0
    · exact Or.inl (by simp [α₀, halfDiskVertArc])
    · rcases eq_or_lt_of_le hτ.2 with rfl | h1
      · exact Or.inr (by simp [α₀, halfDiskVertArc])
      · exfalso
        have hin : α₀ τ ∈ ball 0 R ∩ H :=
          ⟨by rw [mem_ball_zero_iff]; simp [α₀, halfDiskVertArc, abs_of_pos hR, abs_of_pos h0]; nlinarith [hR],
           by simp [H, α₀, halfDiskVertArc]; exact mul_pos hR h0⟩
        exact (hD_eq.symm ▸ hin).1 (Or.inr hzR)
  have hJL := isJordanCurve_arc_union hγL hα hLα
  have hJR := isJordanCurve_arc_union hγR hα hRα
  have hJL₀ := isJordanCurve_arc_union hγL hα₀ hLα₀
  have hJR₀ := isJordanCurve_arc_union hγR hα₀ hRα₀
  -- Build the boundary homeomorphisms `βL : (arc γL ∪ arc α) ≃ₜ (arc γL ∪ arc α₀)` and `βR`.
  haveI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let eα_fun : Icc (0 : ℝ) 1 → arc α := fun τ => ⟨α τ.1, ⟨τ.1, τ.2, rfl⟩⟩
  let eα : Icc (0 : ℝ) 1 ≃ₜ arc α :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective eα_fun ⟨fun a b h => Subtype.ext (hα.2.1 a.2 b.2 (congrArg Subtype.val h)),
        fun y => by obtain ⟨τ, hτ, hτα⟩ := y.2; exact ⟨⟨τ, hτ⟩, Subtype.ext hτα⟩⟩)
      (hα.1.domRestrict.subtype_mk _)
  let eα₀_fun : Icc (0 : ℝ) 1 → arc α₀ := fun τ => ⟨α₀ τ.1, ⟨τ.1, τ.2, rfl⟩⟩
  let eα₀ : Icc (0 : ℝ) 1 ≃ₜ arc α₀ :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective eα₀_fun ⟨fun a b h => Subtype.ext (hα₀.2.1 a.2 b.2 (congrArg Subtype.val h)),
        fun y => by obtain ⟨τ, hτ, hτα⟩ := y.2; exact ⟨⟨τ, hτ⟩, Subtype.ext hτα⟩⟩)
      (hα₀.1.domRestrict.subtype_mk _)
  let gα : arc α ≃ₜ arc α₀ := eα.symm.trans eα₀
  have hgα_apply : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1), (gα ⟨α τ, ⟨τ, hτ, rfl⟩⟩ : ℂ) = α₀ τ := fun τ hτ => by
    change (eα₀ (eα.symm (eα ⟨τ, hτ⟩)) : ℂ) = α₀ τ
    rw [eα.symm_apply_apply]; rfl
  have hgα_0 : (gα ⟨0, hα.left_mem⟩ : ℂ) = 0 := by
    have : (⟨0, hα.left_mem⟩ : arc α) = ⟨α 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ := Subtype.ext hα.2.2.1.symm
    rw [this, hgα_apply 0 ⟨le_rfl, zero_le_one⟩]; exact hα₀.2.2.1
  have hgα_1 : (gα ⟨(R : ℂ) * Complex.I, hα.right_mem⟩ : ℂ) = (R : ℂ) * Complex.I := by
    have : (⟨(R : ℂ) * Complex.I, hα.right_mem⟩ : arc α) = ⟨α 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩ :=
      Subtype.ext hα.2.2.2.symm
    rw [this, hgα_apply 1 ⟨zero_le_one, le_rfl⟩]; exact hα₀.2.2.2
  -- Generic pasting helper for `arc γ ∪ arc α ≃ₜ arc γ ∪ arc α₀` fixing `arc γ` and applying `gα` on `arc α`:
  have mkBdry : ∀ {γ : ℝ → ℂ}, IsArcFrom γ 0 ((R : ℂ) * Complex.I) →
      arc γ ∩ arc α ⊆ {0, (R : ℂ) * Complex.I} →
      arc γ ∩ arc α₀ ⊆ {0, (R : ℂ) * Complex.I} →
      ∃ β : (arc γ ∪ arc α : Set ℂ) ≃ₜ (arc γ ∪ arc α₀ : Set ℂ),
        (∀ z (hz : z ∈ arc γ), (β ⟨z, Or.inl hz⟩ : ℂ) = z) ∧
        (∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1), (β ⟨α τ, Or.inr ⟨τ, hτ, rfl⟩⟩ : ℂ) = α₀ τ) := by
    intro γ hγ hγα hγα₀
    have hK₁ : IsCompact (arc γ ∪ arc α) := hγ.isCompact.union hα.isCompact
    haveI : CompactSpace (arc γ ∪ arc α : Set ℂ) := isCompact_iff_compactSpace.mp hK₁
    let f : (arc γ ∪ arc α : Set ℂ) → (arc γ ∪ arc α₀ : Set ℂ) := fun z =>
      if h : z.1 ∈ arc γ then ⟨z.1, Or.inl h⟩
      else ⟨(gα ⟨z.1, z.2.resolve_left h⟩ : ℂ), Or.inr (gα _).2⟩
    have hf_γ : ∀ z (hz : z ∈ arc γ), (f ⟨z, Or.inl hz⟩ : ℂ) = z := fun z hz => by simp [f, hz]
    have hf_α : ∀ z (hz : z ∈ arc α), (f ⟨z, Or.inr hz⟩ : ℂ) = (gα ⟨z, hz⟩ : ℂ) := fun z hz => by
      dsimp only [f]
      split_ifs with h
      · rcases hγα ⟨h, hz⟩ with rfl | rfl
        · exact hgα_0.symm
        · exact hgα_1.symm
      · rfl
    have hf_cont : Continuous f := by
      have h1 : IsClosed {z : (arc γ ∪ arc α : Set ℂ) | z.1 ∈ arc γ} :=
        hγ.isCompact.isClosed.preimage continuous_subtype_val
      have h2 : IsClosed {z : (arc γ ∪ arc α : Set ℂ) | z.1 ∈ arc α} :=
        hα.isCompact.isClosed.preimage continuous_subtype_val
      have hun : ({z : (arc γ ∪ arc α : Set ℂ) | z.1 ∈ arc γ} ∪ {z | z.1 ∈ arc α}) = univ := by
        ext z; simp [z.2]
      rw [← continuousOn_univ, ← hun]
      refine ContinuousOn.union_of_isClosed ?_ ?_ h1 h2
      · rw [continuousOn_iff_continuous_restrict]
        refine ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).congr fun z => ?_
        exact (Subtype.ext (hf_γ z.1.1 z.2)).symm
      · rw [continuousOn_iff_continuous_restrict]
        have hc : Continuous (fun z : {z : (arc γ ∪ arc α : Set ℂ) | z.1 ∈ arc α} =>
            (⟨(gα ⟨z.1.1, z.2⟩ : ℂ), Or.inr (gα ⟨z.1.1, z.2⟩).2⟩ : (arc γ ∪ arc α₀ : Set ℂ))) :=
          (continuous_subtype_val.comp (gα.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
        exact hc.congr fun z => (Subtype.ext (hf_α z.1.1 z.2)).symm
    have hf_bij : Function.Bijective f := by
      refine ⟨fun a b he => ?_, fun y => ?_⟩
      · have hval := congrArg Subtype.val he
        rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
        · rw [hf_γ a.1 ha, hf_γ b.1 hb] at hval; exact Subtype.ext hval
        · rw [hf_γ a.1 ha, hf_α b.1 hb] at hval
          have hm : a.1 ∈ arc γ ∩ arc α₀ := ⟨ha, hval ▸ (gα ⟨b.1, hb⟩).2⟩
          rcases hγα₀ hm with ha0 | ha1
          · have hb0 : b.1 = 0 := by
              have : gα ⟨b.1, hb⟩ = gα ⟨0, hα.left_mem⟩ := Subtype.ext (hval.symm.trans (ha0.trans hgα_0.symm))
              exact congrArg Subtype.val (gα.injective this)
            exact Subtype.ext (ha0.trans hb0.symm)
          · have hb1 : b.1 = (R : ℂ) * Complex.I := by
              have : gα ⟨b.1, hb⟩ = gα ⟨(R : ℂ) * Complex.I, hα.right_mem⟩ :=
                Subtype.ext (hval.symm.trans (ha1.trans hgα_1.symm))
              exact congrArg Subtype.val (gα.injective this)
            exact Subtype.ext (ha1.trans hb1.symm)
        · rw [hf_α a.1 ha, hf_γ b.1 hb] at hval
          have hm : b.1 ∈ arc γ ∩ arc α₀ := ⟨hb, hval.symm ▸ (gα ⟨a.1, ha⟩).2⟩
          rcases hγα₀ hm with hb0 | hb1
          · have ha0 : a.1 = 0 := by
              have : gα ⟨a.1, ha⟩ = gα ⟨0, hα.left_mem⟩ := Subtype.ext (hval.trans (hb0.trans hgα_0.symm))
              exact congrArg Subtype.val (gα.injective this)
            exact Subtype.ext (ha0.trans hb0.symm)
          · have ha1 : a.1 = (R : ℂ) * Complex.I := by
              have : gα ⟨a.1, ha⟩ = gα ⟨(R : ℂ) * Complex.I, hα.right_mem⟩ :=
                Subtype.ext (hval.trans (hb1.trans hgα_1.symm))
              exact congrArg Subtype.val (gα.injective this)
            exact Subtype.ext (ha1.trans hb1.symm)
        · rw [hf_α a.1 ha, hf_α b.1 hb] at hval
          exact Subtype.ext (congrArg Subtype.val (gα.injective (Subtype.ext hval)))
      · rcases y.2 with hy | hy
        · exact ⟨⟨y.1, Or.inl hy⟩, Subtype.ext (hf_γ y.1 hy)⟩
        · let x := gα.symm ⟨y.1, hy⟩
          refine ⟨⟨x.1, Or.inr x.2⟩, Subtype.ext ?_⟩
          rw [hf_α x.1 x.2]; exact congrArg Subtype.val (gα.apply_symm_apply ⟨y.1, hy⟩)
    refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont,
      hf_γ, fun τ hτ => (hf_α (α τ) ⟨τ, hτ, rfl⟩).trans (hgα_apply τ hτ)⟩
  obtain ⟨βL, hβL_γ, hβL_α⟩ := mkBdry hγL hLα hLα₀
  obtain ⟨βR, hβR_γ, hβR_α⟩ := mkBdry hγR hRα hRα₀
  obtain ⟨eL, heL_bd, heL_in⟩ := exists_jordanClosure_homeo_of_boundary hJL hJL₀ βL
  obtain ⟨eR, heR_bd, heR_in⟩ := exists_jordanClosure_homeo_of_boundary hJR hJR₀ βR
  -- Glue `eL` on `closure U_L`, `eR` on `closure U_R`, and `id` on `(ball 0 R ∩ H)ᶜ`!
  let UL := jordanIn (arc γL ∪ arc α)
  let UR := jordanIn (arc γR ∪ arc α)
  let QL := jordanIn (arc γL ∪ arc α₀)
  let QR := jordanIn (arc γR ∪ arc α₀)
  have hsplit := jordanIn_diff_arc hγL hγR hα hLR_meet hLα hRα hα_in'
  rw [hD_eq] at hsplit
  have hdisj := disjoint_jordanIn_left_right hγL hγR hα hLR_meet hLα hRα hα_in'
  have hdisj₀ := disjoint_jordanIn_left_right hγL hγR hα₀ hLR_meet hLα₀ hRα₀ (by
    rw [hD_eq]; rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨by rw [mem_ball_zero_iff]; simp [α₀, halfDiskVertArc, abs_of_pos hR, abs_of_pos hτ.1]; nlinarith [hR, hτ.2],
      by simp [H, α₀, halfDiskVertArc]; exact mul_pos hR hτ.1⟩)
  have hsplit₀ := jordanIn_diff_arc hγL hγR hα₀ hLR_meet hLα₀ hRα₀ (by
    rw [hD_eq]; rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨by rw [mem_ball_zero_iff]; simp [α₀, halfDiskVertArc, abs_of_pos hR, abs_of_pos hτ.1]; nlinarith [hR, hτ.2],
      by simp [H, α₀, halfDiskVertArc]; exact mul_pos hR hτ.1⟩)
  rw [hD_eq] at hsplit₀
  have hcl_L : closure UL = UL ∪ (arc γL ∪ arc α) := WangWu.closure_jordanIn hJL
  have hcl_R : closure UR = UR ∪ (arc γR ∪ arc α) := WangWu.closure_jordanIn hJR
  have hcl_L₀ : closure QL = QL ∪ (arc γL ∪ arc α₀) := WangWu.closure_jordanIn hJL₀
  have hcl_R₀ : closure QR = QR ∪ (arc γR ∪ arc α₀) := WangWu.closure_jordanIn hJR₀
  have hUL_sub_D : UL ⊆ ball 0 R ∩ H := fun z hz => (hsplit.symm ▸ Or.inl hz).1
  have hUR_sub_D : UR ⊆ ball 0 R ∩ H := fun z hz => (hsplit.symm ▸ Or.inr hz).1
  have hQL_sub_D : QL ⊆ ball 0 R ∩ H := fun z hz => (hsplit₀.symm ▸ Or.inl hz).1
  have hQR_sub_D : QR ⊆ ball 0 R ∩ H := fun z hz => (hsplit₀.symm ▸ Or.inr hz).1
  -- Define `f : ℂ → ℂ` and `g : ℂ → ℂ` by pasting on the three closed sets!
  let f : ℂ → ℂ := fun z =>
    if hL : z ∈ closure UL then (eL ⟨z, hL⟩ : ℂ)
    else if hR' : z ∈ closure UR then (eR ⟨z, hR'⟩ : ℂ)
    else z
  let g : ℂ → ℂ := fun w =>
    if hL : w ∈ closure QL then (eL.symm ⟨w, hL⟩ : ℂ)
    else if hR' : w ∈ closure QR then (eR.symm ⟨w, hR'⟩ : ℂ)
    else w
  -- Agreement on the three closed pieces for `f`:
  have hf_L : ∀ z (hz : z ∈ closure UL), f z = (eL ⟨z, hz⟩ : ℂ) := fun z hz => dif_pos hz
  have hf_R : ∀ z (hz : z ∈ closure UR), f z = (eR ⟨z, hz⟩ : ℂ) := fun z hz => by
    dsimp only [f]
    split_ifs with hL
    · -- `z ∈ closure UL ∩ closure UR`: since `UL ∩ UR = ∅`, `z` lies in `arc α`!
      have hz_α : z ∈ arc α := by
        rw [hcl_L] at hL; rw [hcl_R] at hz
        rcases hL with h1 | (h1 | h1)
        · rcases hz with h2 | (h2 | h2)
          · exact absurd h2 (Set.disjoint_left.1 hdisj h1)
          · exact absurd h1 ((hsplit.symm ▸ Or.inl h1).1 |> fun hd => ((hD_eq.symm ▸ hd).1 (Or.inr h2)).elim)
          · exact h2
        · rcases hz with h2 | (h2 | h2)
          · exact absurd h2 ((hsplit.symm ▸ Or.inr h2).1 |> fun hd => ((hD_eq.symm ▸ hd).1 (Or.inl h1)).elim)
          · rcases hLR_meet ⟨h1, h2⟩ with rfl | rfl
            · exact hα.left_mem
            · exact hα.right_mem
          · exact h2
        · exact h1
      obtain ⟨τ, hτ, rfl⟩ := hz_α
      have h1 := heL_bd (α τ) (Or.inr ⟨τ, hτ, rfl⟩)
      have h2 := heR_bd (α τ) (Or.inr ⟨τ, hτ, rfl⟩)
      exact h1.trans ((hβL_α τ hτ).trans ((hβR_α τ hτ).symm.trans h2.symm))
    · rfl
  have hf_out : ∀ z, z ∉ ball (0 : ℂ) R ∩ H → f z = z := fun z hz => by
    dsimp only [f]
    split_ifs with hL hR'
    · rw [hcl_L] at hL
      rcases hL with h1 | (h1 | h1)
      · exact absurd (hUL_sub_D h1) hz
      · exact (heL_bd z (Or.inl h1)).trans (hβL_γ z h1)
      · rcases hα.mem_arc h1 with h | rfl | rfl
        · exact absurd (hα_in h) hz
        · exact (heL_bd 0 (Or.inl hγL.left_mem)).trans (hβL_γ 0 hγL.left_mem)
        · exact (heL_bd _ (Or.inl hγL.right_mem)).trans (hβL_γ _ hγL.right_mem)
    · rw [hcl_R] at hR'
      rcases hR' with h1 | (h1 | h1)
      · exact absurd (hUR_sub_D h1) hz
      · exact (heR_bd z (Or.inl h1)).trans (hβR_γ z h1)
      · rcases hα.mem_arc h1 with h | rfl | rfl
        · exact absurd (hα_in h) hz
        · exact (heR_bd 0 (Or.inl hγR.left_mem)).trans (hβR_γ 0 hγR.left_mem)
        · exact (heR_bd _ (Or.inl hγR.right_mem)).trans (hβR_γ _ hγR.right_mem)
    · rfl
  -- Same three agreements for `g`:
  have hg_L : ∀ w (hw : w ∈ closure QL), g w = (eL.symm ⟨w, hw⟩ : ℂ) := fun w hw => dif_pos hw
  have hg_R : ∀ w (hw : w ∈ closure QR), g w = (eR.symm ⟨w, hw⟩ : ℂ) := fun w hw => by
    dsimp only [g]
    split_ifs with hL
    · have hw_α₀ : w ∈ arc α₀ := by
        rw [hcl_L₀] at hL; rw [hcl_R₀] at hw
        rcases hL with h1 | (h1 | h1)
        · rcases hw with h2 | (h2 | h2)
          · exact absurd h2 (Set.disjoint_left.1 hdisj₀ h1)
          · exact absurd h1 ((hsplit₀.symm ▸ Or.inl h1).1 |> fun hd => ((hD_eq.symm ▸ hd).1 (Or.inr h2)).elim)
          · exact h2
        · rcases hw with h2 | (h2 | h2)
          · exact absurd h2 ((hsplit₀.symm ▸ Or.inr h2).1 |> fun hd => ((hD_eq.symm ▸ hd).1 (Or.inl h1)).elim)
          · rcases hLR_meet ⟨h1, h2⟩ with rfl | rfl
            · exact hα₀.left_mem
            · exact hα₀.right_mem
          · exact h2
        · exact h1
      obtain ⟨τ, hτ, rfl⟩ := hw_α₀
      have h1 : (eL ⟨α τ, WangWu.mem_closure_jordanIn hJL (Or.inr ⟨τ, hτ, rfl⟩)⟩ : ℂ) = α₀ τ :=
        (heL_bd (α τ) (Or.inr ⟨τ, hτ, rfl⟩)).trans (hβL_α τ hτ)
      have h2 : (eR ⟨α τ, WangWu.mem_closure_jordanIn hJR (Or.inr ⟨τ, hτ, rfl⟩)⟩ : ℂ) = α₀ τ :=
        (heR_bd (α τ) (Or.inr ⟨τ, hτ, rfl⟩)).trans (hβR_α τ hτ)
      have hL_inv : (eL.symm ⟨α₀ τ, hL⟩ : ℂ) = α τ := by
        have := congrArg Subtype.val (eL.symm_apply_apply ⟨α τ, WangWu.mem_closure_jordanIn hJL (Or.inr ⟨τ, hτ, rfl⟩)⟩)
        have hSub : eL ⟨α τ, WangWu.mem_closure_jordanIn hJL (Or.inr ⟨τ, hτ, rfl⟩)⟩ = ⟨α₀ τ, hL⟩ := Subtype.ext h1
        rwa [hSub] at this
      have hR_inv : (eR.symm ⟨α₀ τ, hw⟩ : ℂ) = α τ := by
        have := congrArg Subtype.val (eR.symm_apply_apply ⟨α τ, WangWu.mem_closure_jordanIn hJR (Or.inr ⟨τ, hτ, rfl⟩)⟩)
        have hSub : eR ⟨α τ, WangWu.mem_closure_jordanIn hJR (Or.inr ⟨τ, hτ, rfl⟩)⟩ = ⟨α₀ τ, hw⟩ := Subtype.ext h2
        rwa [hSub] at this
      exact hL_inv.trans hR_inv.symm
    · rfl
  have hg_out : ∀ w, w ∉ ball (0 : ℂ) R ∩ H → g w = w := fun w hw => by
    dsimp only [g]
    split_ifs with hL hR'
    · rw [hcl_L₀] at hL
      rcases hL with h1 | (h1 | h1)
      · exact absurd (hQL_sub_D h1) hw
      · have h1' : (eL ⟨w, WangWu.mem_closure_jordanIn hJL (Or.inl h1)⟩ : ℂ) = w :=
          (heL_bd w (Or.inl h1)).trans (hβL_γ w h1)
        have hSub : eL ⟨w, WangWu.mem_closure_jordanIn hJL (Or.inl h1)⟩ = ⟨w, WangWu.mem_closure_jordanIn hJL₀ (Or.inl h1)⟩ :=
          Subtype.ext h1'
        have := congrArg Subtype.val (eL.symm_apply_apply ⟨w, WangWu.mem_closure_jordanIn hJL (Or.inl h1)⟩)
        rwa [hSub] at this
      · rcases hα₀.mem_arc h1 with h | rfl | rfl
        · exfalso; obtain ⟨τ, hτ, rfl⟩ := h
          exact hw ⟨by rw [mem_ball_zero_iff]; simp [α₀, halfDiskVertArc, abs_of_pos hR, abs_of_pos hτ.1]; nlinarith [hR, hτ.2],
            by simp [H, α₀, halfDiskVertArc]; exact mul_pos hR hτ.1⟩
        · have h1' : (eL ⟨0, WangWu.mem_closure_jordanIn hJL (Or.inl hγL.left_mem)⟩ : ℂ) = 0 :=
            (heL_bd 0 (Or.inl hγL.left_mem)).trans (hβL_γ 0 hγL.left_mem)
          have := congrArg Subtype.val (eL.symm_apply_apply ⟨0, WangWu.mem_closure_jordanIn hJL (Or.inl hγL.left_mem)⟩)
          rwa [show eL ⟨0, _⟩ = ⟨0, WangWu.mem_closure_jordanIn hJL₀ (Or.inl hγL.left_mem)⟩ from Subtype.ext h1'] at this
        · have h1' : (eL ⟨(R : ℂ) * Complex.I, WangWu.mem_closure_jordanIn hJL (Or.inl hγL.right_mem)⟩ : ℂ) = (R : ℂ) * Complex.I :=
            (heL_bd _ (Or.inl hγL.right_mem)).trans (hβL_γ _ hγL.right_mem)
          have := congrArg Subtype.val (eL.symm_apply_apply ⟨(R : ℂ) * Complex.I, WangWu.mem_closure_jordanIn hJL (Or.inl hγL.right_mem)⟩)
          rwa [show eL ⟨(R : ℂ) * Complex.I, _⟩ = ⟨(R : ℂ) * Complex.I, WangWu.mem_closure_jordanIn hJL₀ (Or.inl hγL.right_mem)⟩ from Subtype.ext h1'] at this
    · rw [hcl_R₀] at hR'
      rcases hR' with h1 | (h1 | h1)
      · exact absurd (hQR_sub_D h1) hw
      · have h1' : (eR ⟨w, WangWu.mem_closure_jordanIn hJR (Or.inl h1)⟩ : ℂ) = w :=
          (heR_bd w (Or.inl h1)).trans (hβR_γ w h1)
        have := congrArg Subtype.val (eR.symm_apply_apply ⟨w, WangWu.mem_closure_jordanIn hJR (Or.inl h1)⟩)
        rwa [show eR ⟨w, _⟩ = ⟨w, WangWu.mem_closure_jordanIn hJR₀ (Or.inl h1)⟩ from Subtype.ext h1'] at this
      · rcases hα₀.mem_arc h1 with h | rfl | rfl
        · exfalso; obtain ⟨τ, hτ, rfl⟩ := h
          exact hw ⟨by rw [mem_ball_zero_iff]; simp [α₀, halfDiskVertArc, abs_of_pos hR, abs_of_pos hτ.1]; nlinarith [hR, hτ.2],
            by simp [H, α₀, halfDiskVertArc]; exact mul_pos hR hτ.1⟩
        · have h1' : (eR ⟨0, WangWu.mem_closure_jordanIn hJR (Or.inl hγR.left_mem)⟩ : ℂ) = 0 :=
            (heR_bd 0 (Or.inl hγR.left_mem)).trans (hβR_γ 0 hγR.left_mem)
          have := congrArg Subtype.val (eR.symm_apply_apply ⟨0, WangWu.mem_closure_jordanIn hJR (Or.inl hγR.left_mem)⟩)
          rwa [show eR ⟨0, _⟩ = ⟨0, WangWu.mem_closure_jordanIn hJR₀ (Or.inl hγR.left_mem)⟩ from Subtype.ext h1'] at this
        · have h1' : (eR ⟨(R : ℂ) * Complex.I, WangWu.mem_closure_jordanIn hJR (Or.inl hγR.right_mem)⟩ : ℂ) = (R : ℂ) * Complex.I :=
            (heR_bd _ (Or.inl hγR.right_mem)).trans (hβR_γ _ hγR.right_mem)
          have := congrArg Subtype.val (eR.symm_apply_apply ⟨(R : ℂ) * Complex.I, WangWu.mem_closure_jordanIn hJR (Or.inl hγR.right_mem)⟩)
          rwa [show eR ⟨(R : ℂ) * Complex.I, _⟩ = ⟨(R : ℂ) * Complex.I, WangWu.mem_closure_jordanIn hJR₀ (Or.inl hγR.right_mem)⟩ from Subtype.ext h1'] at this
    · rfl
  -- Cover `ℂ` by the three closed sets!
  have hcov : closure UL ∪ closure UR ∪ (ball (0 : ℂ) R ∩ H)ᶜ = univ := by
    ext z; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hz : z ∈ ball (0 : ℂ) R ∩ H
    · by_cases hαz : z ∈ arc α
      · exact Or.inl (Or.inl (WangWu.mem_closure_jordanIn hJL (Or.inr hαz)))
      · rcases hsplit.symm ▸ (show z ∈ (ball 0 R ∩ H) \ arc α from ⟨hz, hαz⟩) with h1 | h2
        · exact Or.inl (Or.inl (subset_closure h1))
        · exact Or.inl (Or.inr (subset_closure h2))
    · exact Or.inr hz
  have hcov₀ : closure QL ∪ closure QR ∪ (ball (0 : ℂ) R ∩ H)ᶜ = univ := by
    ext z; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hz : z ∈ ball (0 : ℂ) R ∩ H
    · by_cases hαz : z ∈ arc α₀
      · exact Or.inl (Or.inl (WangWu.mem_closure_jordanIn hJL₀ (Or.inr hαz)))
      · rcases hsplit₀.symm ▸ (show z ∈ (ball 0 R ∩ H) \ arc α₀ from ⟨hz, hαz⟩) with h1 | h2
        · exact Or.inl (Or.inl (subset_closure h1))
        · exact Or.inl (Or.inr (subset_closure h2))
    · exact Or.inr hz
  have hopen_D : IsOpen (ball (0 : ℂ) R ∩ H) := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hf_cont : Continuous f := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closure isClosed_closure)
      ?_ (isClosed_closure.union isClosed_closure) hopen_D.isClosed_compl
    · rw [continuousOn_iff_continuous_restrict]
      exact (continuous_subtype_val.comp eL.continuous).congr fun z => (hf_L z.1 z.2).symm
    · rw [continuousOn_iff_continuous_restrict]
      exact (continuous_subtype_val.comp eR.continuous).congr fun z => (hf_R z.1 z.2).symm
    · exact continuousOn_id.congr fun z hz => hf_out z hz
  have hg_cont : Continuous g := by
    rw [← continuousOn_univ, ← hcov₀]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closure isClosed_closure)
      ?_ (isClosed_closure.union isClosed_closure) hopen_D.isClosed_compl
    · rw [continuousOn_iff_continuous_restrict]
      exact (continuous_subtype_val.comp eL.symm.continuous).congr fun z => (hg_L z.1 z.2).symm
    · rw [continuousOn_iff_continuous_restrict]
      exact (continuous_subtype_val.comp eR.symm.continuous).congr fun z => (hg_R z.1 z.2).symm
    · exact continuousOn_id.congr fun z hz => hg_out z hz
  have hgf : ∀ z, g (f z) = z := fun z => by
    by_cases hL : z ∈ closure UL
    · rw [hf_L z hL, hg_L _ (eL ⟨z, hL⟩).2, eL.symm_apply_apply]
    · by_cases hR' : z ∈ closure UR
      · rw [hf_R z hR', hg_R _ (eR ⟨z, hR'⟩).2, eR.symm_apply_apply]
      · have hout : z ∉ ball (0 : ℂ) R ∩ H := by
          have := hcov.symm ▸ mem_univ z
          exact (this.resolve_left (fun h => h.elim hL hR'))
        rw [hf_out z hout, hg_out z hout]
  have hfg : ∀ w, f (g w) = w := fun w => by
    by_cases hL : w ∈ closure QL
    · rw [hg_L w hL, hf_L _ (eL.symm ⟨w, hL⟩).2, eL.apply_symm_apply]
    · by_cases hR' : w ∈ closure QR
      · rw [hg_R w hR', hf_R _ (eR.symm ⟨w, hR'⟩).2, eR.apply_symm_apply]
      · have hout : w ∉ ball (0 : ℂ) R ∩ H := by
          have := hcov₀.symm ▸ mem_univ w
          exact (this.resolve_left (fun h => h.elim hL hR'))
        rw [hg_out w hout, hf_out w hout]
  let F : ℂ ≃ₜ ℂ := ⟨⟨f, g, hgf, hfg⟩, hf_cont, hg_cont⟩
  refine ⟨F, hf_out, ?_, ?_, ?_⟩
  · -- `MapsTo F H H`
    intro z hz
    by_cases hzD : z ∈ ball (0 : ℂ) R ∩ H
    · by_cases hαz : z ∈ arc α
      · obtain ⟨τ, hτ, rfl⟩ := hαz
        have hτ0 : 0 < τ := by
          rcases hτ.1.eq_or_lt with rfl | h0
          · exfalso; rw [hα.2.2.1] at hz; simp [H] at hz
          · exact h0
        change f (α τ) ∈ H
        rw [hf_L _ (WangWu.mem_closure_jordanIn hJL (Or.inr ⟨τ, hτ, rfl⟩)),
          heL_bd _ (Or.inr ⟨τ, hτ, rfl⟩), hβL_α τ hτ]
        simp [H, α₀, halfDiskVertArc]; exact mul_pos hR hτ0
      · rcases hsplit.symm ▸ (show z ∈ (ball 0 R ∩ H) \ arc α from ⟨hzD, hαz⟩) with h1 | h2
        · change f z ∈ H; rw [hf_L z (subset_closure h1)]
          exact (hQL_sub_D (heL_in z h1)).2
        · change f z ∈ H; rw [hf_R z (subset_closure h2)]
          exact (hQR_sub_D (heR_in z h2)).2
    · change f z ∈ H; rw [hf_out z hzD]; exact hz
  · -- `∀ τ ∈ Icc 0 1, F (α τ) = (R * τ) * i`
    intro τ hτ
    change f (α τ) = α₀ τ
    rw [hf_L _ (WangWu.mem_closure_jordanIn hJL (Or.inr ⟨τ, hτ, rfl⟩)),
      heL_bd _ (Or.inr ⟨τ, hτ, rfl⟩), hβL_α τ hτ]
  · -- Connected chamber separation for `S ⊆ closure (ball 0 R ∩ H) \ arc α`!
    intro e S hS hS_sub ⟨y₀, hy₀, hye, hy₀S⟩ z hzS
    -- `closure (ball 0 R ∩ H) \ arc α = (closure UL \ arc α) ⊔ (closure UR \ arc α)`!
    have hcl_D_sub : closure (ball (0 : ℂ) R ∩ H) ⊆ closure UL ∪ closure UR := by
      have hD_sub : ball (0 : ℂ) R ∩ H ⊆ closure UL ∪ closure UR := fun w hw => by
        by_cases hαw : w ∈ arc α
        · exact Or.inl (WangWu.mem_closure_jordanIn hJL (Or.inr hαw))
        · rcases hsplit.symm ▸ (show w ∈ (ball 0 R ∩ H) \ arc α from ⟨hw, hαw⟩) with h1 | h2
          · exact Or.inl (subset_closure h1)
          · exact Or.inr (subset_closure h2)
      exact closure_minimal hD_sub (isClosed_closure.union isClosed_closure)
    have hdisj_cl : Disjoint (closure UL \ arc α) (closure UR \ arc α) := by
      refine Set.disjoint_left.2 fun w ⟨hwL, hwα⟩ ⟨hwR, _⟩ => ?_
      rw [hcl_L] at hwL; rw [hcl_R] at hwR
      rcases hwL with h1 | (h1 | h1)
      · rcases hwR with h2 | (h2 | h2)
        · exact Set.disjoint_left.1 hdisj h1 h2
        · exact (hD_eq.symm ▸ hUL_sub_D h1).1 (Or.inr h2)
        · exact hwα h2
      · rcases hwR with h2 | (h2 | h2)
        · exact (hD_eq.symm ▸ hUR_sub_D h2).1 (Or.inl h1)
        · rcases hLR_meet ⟨h1, h2⟩ with rfl | rfl
          · exact hwα hα.left_mem
          · exact hwα hα.right_mem
        · exact hwα h2
      · exact hwα h1
    -- `F '' S` is preconnected and contained in `(closure QL \ arc α₀) ∪ (closure QR \ arc α₀)`!
    -- Even directly: `S ⊆ closure UL ∪ closure UR` and `S ∩ closure UL ∩ closure UR = ∅`!
    have hS_split : S ⊆ closure UL ∪ closure UR := fun w hw => hcl_D_sub (hS_sub hw).1
    have hS_disj : S ∩ (closure UL ∩ closure UR) = ∅ := by
      ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hwS, hwL, hwR⟩
      exact Set.disjoint_left.1 hdisj_cl ⟨hwL, (hS_sub hwS).2⟩ ⟨hwR, (hS_sub hwS).2⟩
    -- Use `isPreconnected_iff_subset_of_disjoint_closed`!
    have hS_side : S ⊆ closure UL ∨ S ⊆ closure UR :=
      isPreconnected_iff_subset_of_disjoint_closed.1 hS (closure UL) (closure UR)
        isClosed_closure isClosed_closure hS_split (subset_empty_iff.2 hS_disj)
    have hFy₀ : F (y₀ : ℂ) = (y₀ : ℂ) := hf_out (y₀ : ℂ) (fun h => by simp [H] at h)
    have hQL_re : ∀ w ∈ closure QL \ arc α₀, w.re < 0 := fun w ⟨hw, hwα⟩ => by
      rw [hcl_L₀, hQL_eq] at hw
      rcases hw with ⟨_, hre, _⟩ | (hγ | hα')
      · exact hre
      · rcases lt_or_eq_of_le (by
          obtain ⟨τ, hτ, rfl⟩ := hγ; unfold γL halfDiskLeftArc; split_ifs with h
          · simp; nlinarith [hR, hτ.1]
          · have h1 : 1 / 2 < τ := lt_of_not_ge h
            simp [Complex.exp_ofReal_mul_I_re]
            exact mul_nonpos_of_nonneg_of_nonpos hR.le
              (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos, hτ.2]) (by nlinarith [Real.pi_pos, h1]))) with hlt | heq
        · exact hlt
        · exfalso; apply hwα
          -- `w ∈ arc γL` with `w.re = 0` must be `0` or `R * i`, both in `arc α₀`!
          obtain ⟨τ, hτ, rfl⟩ := hγ
          unfold γL halfDiskLeftArc at heq ⊢
          split_ifs at heq ⊢ with h
          · simp at heq; have hτ0 : τ = 0 := by nlinarith [hR]
            subst hτ0; simpa using hα₀.left_mem
          · have h1 : 1 / 2 < τ := lt_of_not_ge h
            simp [Complex.exp_ofReal_mul_I_re] at heq
            have hcos0 : Real.cos (3 * π / 2 - π * τ) = 0 := heq.resolve_left hR.ne'
            have ha : 3 * π / 2 - π * τ = π / 2 := by
              have h1' : 3 * π / 2 - π * τ ∈ Icc 0 π := ⟨by nlinarith [Real.pi_pos, hτ.2], by nlinarith [Real.pi_pos, h1]⟩
              exact Real.injOn_cos h1' ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by rw [hcos0, Real.cos_pi_div_two])
            have hτ1 : τ = 1 := by nlinarith [Real.pi_pos]
            subst hτ1; rw [show (3 * π / 2 - π * 1 : ℝ) = π / 2 by ring, Complex.exp_pi_div_two_mul_I]
            exact hα₀.right_mem
      · exact absurd hα' hwα
    have hQR_re : ∀ w ∈ closure QR \ arc α₀, 0 < w.re := fun w ⟨hw, hwα⟩ => by
      rw [hcl_R₀, hQR_eq] at hw
      rcases hw with ⟨_, hre, _⟩ | (hγ | hα')
      · exact hre
      · rcases lt_or_eq_of_le (by
          obtain ⟨τ, hτ, rfl⟩ := hγ; unfold γR halfDiskRightArc; split_ifs with h
          · simp; nlinarith [hR, hτ.1]
          · have h1 : 1 / 2 < τ := lt_of_not_ge h
            simp [Complex.exp_ofReal_mul_I_re]
            exact mul_nonneg hR.le
              (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, h1], by nlinarith [Real.pi_pos, hτ.2]⟩)) with hlt | heq
        · exact hlt
        · exfalso; apply hwα
          obtain ⟨τ, hτ, rfl⟩ := hγ
          unfold γR halfDiskRightArc at heq ⊢
          split_ifs at heq ⊢ with h
          · simp at heq; have hτ0 : τ = 0 := by nlinarith [hR]
            subst hτ0; simpa using hα₀.left_mem
          · have h1 : 1 / 2 < τ := lt_of_not_ge h
            simp [Complex.exp_ofReal_mul_I_re] at heq
            have hcos0 : Real.cos (π * τ - π / 2) = 0 := heq.symm.resolve_left hR.ne'
            have ha : π * τ - π / 2 = π / 2 := by
              have h1' : π * τ - π / 2 ∈ Icc 0 π := ⟨by nlinarith [Real.pi_pos, h1], by nlinarith [Real.pi_pos, hτ.2]⟩
              exact Real.injOn_cos h1' ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by rw [hcos0, Real.cos_pi_div_two])
            have hτ1 : τ = 1 := by nlinarith [Real.pi_pos]
            subst hτ1; rw [show (π * 1 - π / 2 : ℝ) = π / 2 by ring, Complex.exp_pi_div_two_mul_I]
            exact hα₀.right_mem
      · exact absurd hα' hwα
    have hF_not_α₀ : ∀ w ∈ S, F w ∉ arc α₀ := fun w hw ⟨τ, hτ, hFτ⟩ => by
      have hατ : F (α τ) = α₀ τ := by
        change f (α τ) = α₀ τ
        rw [hf_L _ (WangWu.mem_closure_jordanIn hJL (Or.inr ⟨τ, hτ, rfl⟩)),
          heL_bd _ (Or.inr ⟨τ, hτ, rfl⟩), hβL_α τ hτ]
      have hweq : w = α τ := F.injective (hFτ.symm.trans hατ.symm)
      exact (hS_sub hw).2 (hweq ▸ ⟨τ, hτ, rfl⟩)
    rcases hS_side with hSL | hSR
    · have hFy_L : F (y₀ : ℂ) ∈ closure QL \ arc α₀ :=
        ⟨by change f (y₀ : ℂ) ∈ closure QL; rw [hf_L _ (hSL hy₀S)]; exact (eL _).2, hF_not_α₀ _ hy₀S⟩
      have hy₀_neg : y₀ < 0 := by have := hQL_re _ hFy_L; rwa [hFy₀, Complex.ofReal_re] at this
      have he_left : e = .left := by cases e <;> simp [Side.sign] at hye ⊢ <;> linarith
      subst he_left
      have hFz_L : F z ∈ closure QL \ arc α₀ :=
        ⟨by change f z ∈ closure QL; rw [hf_L _ (hSL hzS)]; exact (eL _).2, hF_not_α₀ z hzS⟩
      simp only [Side.sign, neg_one_mul, neg_pos]; exact hQL_re _ hFz_L
    · have hFy_R : F (y₀ : ℂ) ∈ closure QR \ arc α₀ :=
        ⟨by change f (y₀ : ℂ) ∈ closure QR; rw [hf_R _ (hSR hy₀S)]; exact (eR _).2, hF_not_α₀ _ hy₀S⟩
      have hy₀_pos : 0 < y₀ := by have := hQR_re _ hFy_R; rwa [hFy₀, Complex.ofReal_re] at this
      have he_right : e = .right := by cases e <;> simp [Side.sign] at hye ⊢ <;> linarith
      subst he_right
      have hFz_R : F z ∈ closure QR \ arc α₀ :=
        ⟨by change f z ∈ closure QR; rw [hf_R _ (hSR hzS)]; exact (eR _).2, hF_not_α₀ z hzS⟩
      simp only [Side.sign, one_mul]; exact hQR_re _ hFz_R

/-! ## Section 3: Extending `a([0, T])` inside the outer chamber of `D_R \ (a([0, s]) ∪ b([0, t]))` -/

/-- A simple arc `w` in `closedBall 0 1` meeting `sphere 0 1` ONLY at `w 0` does not
disconnect `ball 0 1`. -/
theorem isConnected_ball_diff_attached_arc {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) (hw0 : w 0 ∈ sphere (0 : ℂ) 1)
    (hw_in : ∀ t ∈ Ioc (0 : ℝ) 1, w t ∈ ball (0 : ℂ) 1) :
    IsConnected (ball (0 : ℂ) 1 \ arc w) := by
  have hne : (ball (0 : ℂ) 1 \ arc w).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, diff_eq_empty] at hemp
    have h0 : (0 : ℂ) ∈ interior (arc w) := mem_interior_iff_mem_nhds.2
      (mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) hemp)
    rw [N30_1ArcFrontier.interior_arc_eq_empty hwc hwi] at h0
    exact h0
  refine ⟨hne, fun a ha b hb => ?_⟩
  have hAB : sphere (0 : ℂ) 1 ∩ arc w = {w 0} := by
    ext z; constructor
    · rintro ⟨hzS, t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact mem_singleton _
      · exact absurd (mem_ball_zero_iff.1 (hw_in t ⟨h0, ht.2⟩))
          (not_lt.2 (mem_sphere_zero_iff_norm.1 hzS).ge)
    · rintro rfl; exact ⟨hw0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have ha_off : a ∉ sphere (0 : ℂ) 1 ∪ arc w := by
    rintro (hS | hW)
    · exact absurd (mem_ball_zero_iff.1 ha.1) (not_lt.2 (mem_sphere_zero_iff_norm.1 hS).ge)
    · exact ha.2 hW
  have hb_off : b ∉ sphere (0 : ℂ) 1 ∪ arc w := by
    rintro (hS | hW)
    · exact absurd (mem_ball_zero_iff.1 hb.1) (not_lt.2 (mem_sphere_zero_iff_norm.1 hS).ge)
    · exact hb.2 hW
  have h1 : b ∈ connectedComponentIn (sphere (0 : ℂ) 1)ᶜ a :=
    (convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn ha.1
      (fun z hz hS => absurd (mem_ball_zero_iff.1 hz) (not_lt.2 (mem_sphere_zero_iff_norm.1 hS).ge)) hb.1
  have h2 : b ∈ connectedComponentIn (arc w)ᶜ a :=
    (InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc zero_lt_one hwc hwi).isPreconnected.subset_connectedComponentIn
      ha.2 subset_rfl hb.2
  have hJ := QuantumZipper.CA.Topo.janiszewski (isCompact_sphere (0 : ℂ) 1)
    (isCompact_Icc.image_of_continuousOn hwc) (hAB ▸ isPreconnected_singleton) ha_off hb_off h1 h2
  have hsub : connectedComponentIn (sphere (0 : ℂ) 1 ∪ arc w)ᶜ a ⊆ ball (0 : ℂ) 1 \ arc w := by
    intro z hz
    have hcomp_in : z ∈ connectedComponentIn (sphere (0 : ℂ) 1)ᶜ a :=
      connectedComponentIn_mono a (compl_subset_compl.2 subset_union_left) hz
    have hball : connectedComponentIn (sphere (0 : ℂ) 1)ᶜ a ⊆ ball (0 : ℂ) 1 := by
      -- `ball 0 1` is clopen in `(sphere 0 1)ᶜ`!
      have ho : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
      have hc : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hun : (sphere (0 : ℂ) 1)ᶜ = ball (0 : ℂ) 1 ∪ {z : ℂ | 1 < ‖z‖} := by
        ext x; simp [mem_sphere_zero_iff_norm, mem_ball_zero_iff, ne_iff_lt_or_gt]
      have hdisj : Disjoint (ball (0 : ℂ) 1) {z : ℂ | 1 < ‖z‖} :=
        Set.disjoint_left.2 fun x h1 h2 => not_lt.2 (mem_ball_zero_iff.1 h1).le h2
      rcases (isPreconnected_connectedComponentIn.subset_or_subset ho hc
        (Set.disjoint_iff_inter_eq_empty.1 hdisj ▸ subset_empty_iff.2 rfl)
        (hun ▸ connectedComponentIn_subset _ _)) with h | h
      · exact h
      · exact absurd (h (mem_connectedComponentIn (fun hS => ha_off (Or.inl hS))))
          (Set.disjoint_left.1 hdisj ha.1)
    exact ⟨hball hcomp_in, fun hW => (connectedComponentIn_subset _ _ hz) (Or.inr hW)⟩
  exact ⟨connectedComponentIn (sphere (0 : ℂ) 1 ∪ arc w)ᶜ a, hsub, isPreconnected_connectedComponentIn,
    mem_connectedComponentIn ha_off, hJ⟩

/-- Extending `a([0, T])` inside `W_out` (the outer component of `D_R \ (a([0, s]) ∪ b([0, t]))`)
to a full crosscut `α` of `D_R = ball 0 R ∩ H` from `0` to `R * i` completely disjoint from `b([0, t))`. -/
theorem extend_gateArc_in_halfDisk {a b : Passage} {T s t R : ℝ}
    (ha_gate : a.gateArc T) (hb_gate : b.gateArc t)
    (hfa : a.firstAt b T s t)
    (ha_cont : ContinuousOn a.pos (Icc 0 T)) (hb_cont : ContinuousOn b.pos (Icc 0 t))
    (ha0 : a.pos 0 = 0) (hb0_im : (b.pos 0).im = 0) (hb0_ne : b.pos 0 ≠ 0)
    (hR : 0 < R)
    (ha_ball : ∀ u ∈ Icc 0 T, ‖a.pos u‖ < R)
    (hb_ball : ∀ v ∈ Icc 0 t, ‖b.pos v‖ < R)
    (houter : ∀ u ∈ Ioc s T, a.pos u ∈ unboundedPart (H \ (a.pos '' Icc 0 s ∪ b.pos '' Icc 0 t))) :
    ∃ α : ℝ → ℂ, IsArcFrom α 0 ((R : ℂ) * Complex.I) ∧
      arcInt α ⊆ ball 0 R ∩ H ∧
      (∀ u ∈ Icc 0 T, α (u / (2 * T)) = a.pos u) ∧
      Disjoint (b.pos '' Ico 0 t) (arc α) := by
  have hs0 : 0 < s := hfa.2.2.1.2.1.1.1
  have hsT : s < T := hfa.2.1
  have hT0 : 0 < T := hs0.trans hsT
  have ht0 : 0 < t := hb_gate.1
  have hy0_re : (b.pos 0).re ≠ 0 := fun h => hb0_ne (Complex.ext h hb0_im)
  have hy0_abs : |(b.pos 0).re| < R := by
    have := hb_ball 0 ⟨le_rfl, ht0.le⟩
    rw [show b.pos 0 = ((b.pos 0).re : ℂ) from Complex.ext rfl (by simp [hb0_im]),
      Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  let y₀ : ℝ := (b.pos 0).re
  have hb0_eq : b.pos 0 = (y₀ : ℂ) := Complex.ext rfl (by simp [hb0_im, y₀])
  -- Build the crosscut `C = a([0, s]) ∪ b([0, t])` of `D_R = ball 0 R ∩ H` from `0` to `y₀`!
  let cArc : ℝ → ℂ := fun τ =>
    if τ ≤ 1 / 2 then a.pos (2 * s * τ)
    else b.pos (2 * t * (1 - τ))
  have hcArc : IsArcFrom cArc 0 (y₀ : ℂ) := by
    have hcont : ContinuousOn cArc (Icc 0 1) := by
      have hsp : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
        (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
      rw [hsp]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine ((ha_cont.mono (Icc_subset_Icc_right hsT.le)).comp
          (by fun_prop : Continuous fun τ : ℝ => 2 * s * τ).continuousOn
          (fun τ hτ => ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩)).congr fun τ hτ => by
            simp [cArc, hτ.2]
      · refine (hb_cont.comp (by fun_prop : Continuous fun τ : ℝ => 2 * t * (1 - τ)).continuousOn
          (fun τ hτ => ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩)).congr fun τ hτ => by
            unfold cArc; split_ifs with h
            · have hτ' : τ = 1 / 2 := le_antisymm h hτ.1
              subst hτ'; simp [show 2 * s * (1 / 2) = s by ring, show 2 * t * (1 - 1 / 2) = t by ring, hfa.2.2.2.2.1]
            · rfl
    have hinj : InjOn cArc (Icc 0 1) := fun τ₁ hτ₁ τ₂ hτ₂ he => by
      unfold cArc at he
      split_ifs at he with h1 h2
      · have := ha_gate.2.2.1 ⟨by nlinarith [hτ₁.1], by nlinarith [h1, hsT]⟩
          ⟨by nlinarith [hτ₂.1], by nlinarith [h2, hsT]⟩ he
        nlinarith [hs0]
      · exfalso
        have hlt2 : 2 * t * (1 - τ₂) < t := by nlinarith [ht0, lt_of_not_ge h2]
        by_cases hτ2_1 : τ₂ = 1
        · subst hτ2_1
          simp only [sub_self, mul_zero] at he
          rcases eq_or_lt_of_le hτ₁.1 with rfl | h0
          · simp only [mul_zero, ha0] at he; exact hb0_ne he.symm
          · have hH := ha_gate.2.2.2 ⟨by nlinarith, by nlinarith [h1, hsT]⟩
            rw [he, hb0_eq] at hH; simp [H] at hH
        · have hpos2 : 0 < 2 * t * (1 - τ₂) := by
            have : τ₂ < 1 := lt_of_le_of_ne hτ₂.2 hτ2_1; nlinarith [ht0]
          rcases eq_or_lt_of_le hτ₁.1 with rfl | h0
          · simp only [mul_zero, ha0] at he
            have hH := hb_gate.2.2.2 ⟨hpos2, hlt2.le⟩
            rw [← he] at hH; simp [H] at hH
          · exact Set.disjoint_left.1 hfa.2.2.2.2.2
              ⟨2 * t * (1 - τ₂), ⟨⟨hpos2, hlt2.trans hb_gate.2.1⟩, hlt2⟩, rfl⟩
              ⟨2 * s * τ₁, ⟨⟨by nlinarith, by nlinarith [h1, hsT, ha_gate.2.1]⟩, by nlinarith [h1, hsT]⟩, he⟩
      · exfalso
        have hlt1 : 2 * t * (1 - τ₁) < t := by nlinarith [ht0, lt_of_not_ge h1]
        by_cases hτ1_1 : τ₁ = 1
        · subst hτ1_1
          simp only [sub_self, mul_zero] at he
          rcases eq_or_lt_of_le hτ₂.1 with rfl | h0
          · simp only [mul_zero, ha0] at he; exact hb0_ne he
          · have hH := ha_gate.2.2.2 ⟨by nlinarith, by nlinarith [h2, hsT]⟩
            rw [← he, hb0_eq] at hH; simp [H] at hH
        · have hpos1 : 0 < 2 * t * (1 - τ₁) := by
            have : τ₁ < 1 := lt_of_le_of_ne hτ₁.2 hτ1_1; nlinarith [ht0]
          rcases eq_or_lt_of_le hτ₂.1 with rfl | h0
          · simp only [mul_zero, ha0] at he
            have hH := hb_gate.2.2.2 ⟨hpos1, hlt1.le⟩
            rw [he] at hH; simp [H] at hH
          · exact Set.disjoint_left.1 hfa.2.2.2.2.2
              ⟨2 * t * (1 - τ₁), ⟨⟨hpos1, hlt1.trans hb_gate.2.1⟩, hlt1⟩, rfl⟩
              ⟨2 * s * τ₂, ⟨⟨by nlinarith, by nlinarith [h2, hsT, ha_gate.2.1]⟩, by nlinarith [h2, hsT]⟩, he.symm⟩
      · have := hb_gate.2.2.1 ⟨by nlinarith [hτ₁.2], by nlinarith [lt_of_not_ge h1]⟩
          ⟨by nlinarith [hτ₂.2], by nlinarith [lt_of_not_ge h2]⟩ he
        nlinarith [ht0]
    refine ⟨hcont, hinj, by simp [cArc, ha0], by simp [cArc, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, hb0_eq]⟩
  have hcArc_img : arc cArc = a.pos '' Icc 0 s ∪ b.pos '' Icc 0 t := by
    ext z; constructor
    · rintro ⟨τ, hτ, rfl⟩
      unfold cArc; split_ifs with h
      · exact Or.inl ⟨2 * s * τ, ⟨by nlinarith [hτ.1], by nlinarith⟩, rfl⟩
      · exact Or.inr ⟨2 * t * (1 - τ), ⟨by nlinarith [hτ.2], by nlinarith [lt_of_not_ge h]⟩, rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
      · refine ⟨u / (2 * s), ⟨div_nonneg hu.1 (by positivity), (div_le_iff₀ (by positivity)).2 (by nlinarith [hu.2])⟩, ?_⟩
        have hle : u / (2 * s) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by nlinarith [hu.2])
        simp [cArc, hle, mul_div_cancel₀ _ (by positivity : (2 * s) ≠ 0)]
      · by_cases hvt : v = t
        · subst hvt
          refine ⟨1 / 2, by norm_num, ?_⟩
          simp [cArc, show 2 * s * (1 / 2) = s by ring, hfa.2.2.2.2.1]
        · have hvlt : v < t := lt_of_le_of_ne hv.2 hvt
          let τ := 1 - v / (2 * t)
          have hgt : 1 / 2 < τ := by dsimp only [τ]; have : v / (2 * t) < 1 / 2 := (div_lt_iff₀ (by positivity)).2 (by nlinarith); linarith
          refine ⟨τ, ⟨by linarith, by dsimp only [τ]; linarith [div_nonneg hv.1 (by positivity : 0 ≤ 2 * t)]⟩, ?_⟩
          simp only [cArc, if_neg (not_le.2 hgt)]
          congr 1; dsimp only [τ]; field_simp [ht0.ne']; ring
  -- Build the outer Jordan curve `Γ_out = arc cArc ∪ arc bdOut` bounding `W_out := jordanIn Γ_out`!
  -- Here `bdOut` goes along `∂D_R` from `0` to `y₀` the LONG way around (passing through `R * i`!).
  -- Specifically:
  -- * If `y₀ > 0`: `bdOut` goes `0 → -R` along `ℝ`, then counterclockwise `-R → R * i → +R` along `S_R^+`, then `+R → y₀` along `ℝ`.
  -- * If `y₀ < 0`: `bdOut` goes `0 → +R` along `ℝ`, then `+R → R * i → -R` along `S_R^+`, then `-R → y₀` along `ℝ`.
  let bdIn : ℝ → ℂ := fun τ => ((y₀ * τ : ℝ) : ℂ)
  have hbdIn : IsArcFrom bdIn 0 (y₀ : ℂ) :=
    ⟨by unfold bdIn; fun_prop, fun t₁ _ t₂ _ he => by
      have := congrArg Complex.re he; simp [bdIn] at this; exact mul_left_cancel₀ hy0_re this,
      by simp [bdIn], by simp [bdIn]⟩
  let sgn : ℝ := if 0 < y₀ then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_y : 0 < sgn * y₀ := by
    dsimp only [sgn]; split_ifs with h
    · linarith
    · have : y₀ < 0 := lt_of_le_of_ne (not_lt.1 h) hy0_re; linarith
  -- Parametrize `bdOut` on `[0, 1]` in 3 equal segments `[0, 1/3]`, `[1/3, 2/3]`, `[2/3, 1]`:
  -- `[0, 1/3]`: `0 → -sgn * R` along `ℝ`
  -- `[1/3, 2/3]`: `-sgn * R → sgn * R` along the upper semicircle `R * exp(i * θ)` (hitting `R * i` at `τ = 1/2`!)
  -- `[2/3, 1]`: `sgn * R → y₀` along `ℝ`!
  let bdOut : ℝ → ℂ := fun τ =>
    if τ ≤ 1 / 3 then ((-3 * sgn * R * τ : ℝ) : ℂ)
    else if τ ≤ 2 / 3 then
      (R : ℂ) * Complex.exp (((if 0 < y₀ then 2 * π - 3 * π * τ else 3 * π * τ - π : ℝ) : ℂ) * Complex.I)
    else ((sgn * R + (y₀ - sgn * R) * (3 * τ - 2) : ℝ) : ℂ)
  have hbdOut_mid : bdOut (1 / 2) = (R : ℂ) * Complex.I := by
    simp only [bdOut, show ¬ ((1 / 2 : ℝ) ≤ 1 / 3) by norm_num, show (1 / 2 : ℝ) ≤ 2 / 3 by norm_num, ↓reduceIte]
    split_ifs <;> [rw [show (2 * π - 3 * π * (1 / 2) : ℝ) = π / 2 by ring];
                   rw [show (3 * π * (1 / 2) - π : ℝ) = π / 2 by ring]] <;>
      exact congrArg ((R : ℂ) * ·) Complex.exp_pi_div_two_mul_I
  have hbdOut : IsArcFrom bdOut 0 (y₀ : ℂ) := by
    have hcont : ContinuousOn bdOut (Icc 0 1) := by
      have hsp1 : Icc (0 : ℝ) 1 = Icc 0 (1 / 3) ∪ (Icc (1 / 3) (2 / 3) ∪ Icc (2 / 3) 1) := by
        rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num), Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
      rw [hsp1]
      refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc)
        isClosed_Icc (isClosed_Icc.union isClosed_Icc)
      · exact (by fun_prop : Continuous fun τ : ℝ => ((-3 * sgn * R * τ : ℝ) : ℂ)).continuousOn.congr
          fun τ hτ => by simp [bdOut, hτ.2]
      · refine (by fun_prop : Continuous fun τ : ℝ =>
          (R : ℂ) * Complex.exp (((if 0 < y₀ then 2 * π - 3 * π * τ else 3 * π * τ - π : ℝ) : ℂ) * Complex.I)).continuousOn.congr
          fun τ hτ => ?_
        unfold bdOut; split_ifs with h1
        · have hτ' : τ = 1 / 3 := le_antisymm h1 hτ.1
          subst hτ'; dsimp only [sgn]
          split_ifs with hy
          · rw [show (2 * π - 3 * π * (1 / 3) : ℝ) = π by ring, Complex.exp_pi_mul_I]; push_cast; ring
          · rw [show (3 * π * (1 / 3) - π : ℝ) = 0 by ring]; simp; ring
        · simp [hτ.2]
      · refine (by fun_prop : Continuous fun τ : ℝ =>
          ((sgn * R + (y₀ - sgn * R) * (3 * τ - 2) : ℝ) : ℂ)).continuousOn.congr fun τ hτ => ?_
        unfold bdOut; split_ifs with h1 h2
        · linarith [hτ.1]
        · have hτ' : τ = 2 / 3 := le_antisymm h2 hτ.1
          subst hτ'; dsimp only [sgn]
          split_ifs with hy
          · rw [show (2 * π - 3 * π * (2 / 3) : ℝ) = 0 by ring]; simp; ring
          · rw [show (3 * π * (2 / 3) - π : ℝ) = π by ring, Complex.exp_pi_mul_I]; push_cast; ring
        · rfl
    have hinj : InjOn bdOut (Icc 0 1) := fun t₁ ht₁ t₂ ht₂ he => by
      -- For `τ ∈ (1/3, 2/3)`, `(bdOut τ).im > 0`, whereas on `[0, 1/3]` and `[2/3, 1]` `im = 0` with opposite signs of `sgn * re`!
      have him_mid : ∀ τ ∈ Ioo (1 / 3 : ℝ) (2 / 3), 0 < (bdOut τ).im := fun τ hτ => by
        simp only [bdOut, if_neg (not_le.2 hτ.1), if_pos hτ.2.le, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
        split_ifs
        · exact mul_pos hR (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hτ.2]) (by nlinarith [Real.pi_pos, hτ.1]))
        · exact mul_pos hR (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hτ.1]) (by nlinarith [Real.pi_pos, hτ.2]))
      have hre_1 : ∀ τ ∈ Icc (0 : ℝ) (1 / 3), sgn * (bdOut τ).re = -3 * R * τ ∧ (bdOut τ).im = 0 := fun τ hτ => by
        simp only [bdOut, if_pos hτ.2, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨by nlinarith [hsgn_sq], rfl⟩
      have hre_3 : ∀ τ ∈ Icc (2 / 3 : ℝ) 1, sgn * (bdOut τ).re = R - (R - sgn * y₀) * (3 * τ - 2) ∧ (bdOut τ).im = 0 := fun τ hτ => by
        have h1 : ¬ τ ≤ 1 / 3 := by linarith [hτ.1]
        by_cases h2 : τ ≤ 2 / 3
        · have hτ' : τ = 2 / 3 := le_antisymm h2 hτ.1
          subst hτ'; simp only [bdOut, if_neg h1, if_pos le_rfl]
          dsimp only [sgn]; split_ifs with hy
          · rw [show (2 * π - 3 * π * (2 / 3) : ℝ) = 0 by ring]; simp
          · rw [show (3 * π * (2 / 3) - π : ℝ) = π by ring, Complex.exp_pi_mul_I]; simp
        · simp only [bdOut, if_neg h1, if_neg h2, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨by nlinarith [hsgn_sq], rfl⟩
      have hR_gt_sy : sgn * y₀ < R := by
        dsimp only [sgn]; split_ifs with h
        · linarith [(abs_lt.1 hy0_abs).2]
        · linarith [(abs_lt.1 hy0_abs).1]
      by_cases h1a : t₁ ≤ 1 / 3
      · by_cases h2a : t₂ ≤ 1 / 3
        · have := congrArg (fun z : ℂ => sgn * z.re) he
          rw [(hre_1 t₁ ⟨ht₁.1, h1a⟩).1, (hre_1 t₂ ⟨ht₂.1, h2a⟩).1] at this; nlinarith [hR]
        · by_cases h2b : t₂ < 2 / 3
          · have := congrArg Complex.im he; rw [(hre_1 t₁ ⟨ht₁.1, h1a⟩).2] at this
            linarith [him_mid t₂ ⟨lt_of_not_ge h2a, h2b⟩]
          · have := congrArg (fun z : ℂ => sgn * z.re) he
            rw [(hre_1 t₁ ⟨ht₁.1, h1a⟩).1, (hre_3 t₂ ⟨not_lt.1 h2b, ht₂.2⟩).1] at this
            nlinarith [hR, hsgn_y, hR_gt_sy, ht₁.1, ht₂.2]
      · by_cases h1b : t₁ < 2 / 3
        · by_cases h2a : t₂ ≤ 1 / 3
          · have := congrArg Complex.im he; rw [(hre_1 t₂ ⟨ht₂.1, h2a⟩).2] at this
            linarith [him_mid t₁ ⟨lt_of_not_ge h1a, h1b⟩]
          · by_cases h2b : t₂ < 2 / 3
            · simp only [bdOut, if_neg h1a, if_pos h1b.le, if_neg h2a, if_pos h2b.le] at he
              have hexp := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') he
              have hcos := congrArg Complex.re hexp
              simp only [Complex.exp_ofReal_mul_I_re] at hcos
              split_ifs at hcos
              · have := Real.injOn_cos ⟨by nlinarith [Real.pi_pos, h1b], by nlinarith [Real.pi_pos, lt_of_not_ge h1a]⟩
                  ⟨by nlinarith [Real.pi_pos, h2b], by nlinarith [Real.pi_pos, lt_of_not_ge h2a]⟩ hcos
                nlinarith [Real.pi_pos]
              · have := Real.injOn_cos ⟨by nlinarith [Real.pi_pos, lt_of_not_ge h1a], by nlinarith [Real.pi_pos, h1b]⟩
                  ⟨by nlinarith [Real.pi_pos, lt_of_not_ge h2a], by nlinarith [Real.pi_pos, h2b]⟩ hcos
                nlinarith [Real.pi_pos]
            · have := congrArg Complex.im he; rw [(hre_3 t₂ ⟨not_lt.1 h2b, ht₂.2⟩).2] at this
              linarith [him_mid t₁ ⟨lt_of_not_ge h1a, h1b⟩]
        · by_cases h2a : t₂ ≤ 1 / 3
          · have := congrArg (fun z : ℂ => sgn * z.re) he
            rw [(hre_3 t₁ ⟨not_lt.1 h1b, ht₁.2⟩).1, (hre_1 t₂ ⟨ht₂.1, h2a⟩).1] at this
            nlinarith [hR, hsgn_y, hR_gt_sy, ht₁.2, ht₂.1]
          · by_cases h2b : t₂ < 2 / 3
            · have := congrArg Complex.im he; rw [(hre_3 t₁ ⟨not_lt.1 h1b, ht₁.2⟩).2] at this
              linarith [him_mid t₂ ⟨lt_of_not_ge h2a, h2b⟩]
            · have := congrArg (fun z : ℂ => sgn * z.re) he
              rw [(hre_3 t₁ ⟨not_lt.1 h1b, ht₁.2⟩).1, (hre_3 t₂ ⟨not_lt.1 h2b, ht₂.2⟩).1] at this
              nlinarith [hR_gt_sy]
    refine ⟨hcont, hinj, by simp [bdOut], ?_⟩
    simp only [bdOut, show ¬ ((1 : ℝ) ≤ 1 / 3) by norm_num, show ¬ ((1 : ℝ) ≤ 2 / 3) by norm_num, ↓reduceIte]
    congr 1; ring
  -- `arc bdIn ∪ arc bdOut = ∂D_R` and `jordanIn (arc bdIn ∪ arc bdOut) = ball 0 R ∩ H`!
  have hbd_eq : arc bdIn ∪ arc bdOut = arc (halfDiskLeftArc R) ∪ arc (halfDiskRightArc R) := by
    obtain ⟨_, hD_eq, _, _⟩ := halfDisk_jordan_faces hR
    have hD_fr : frontier (ball (0 : ℂ) R ∩ H) = arc (halfDiskLeftArc R) ∪ arc (halfDiskRightArc R) := by
      rw [← hD_eq]; exact WangWu.frontier_jordanIn (isJordanCurve_arc_union
        (isArcFrom_halfDiskLeftArc hR) (isArcFrom_halfDiskRightArc hR) (halfDisk_jordan_faces hR).1)
    -- Show both inclusions directly: every point of `bdIn ∪ bdOut` lies on `∂D_R`, and conversely!
    have hsub1 : arc bdIn ∪ arc bdOut ⊆ arc (halfDiskLeftArc R) ∪ arc (halfDiskRightArc R) := by
      rw [← hD_fr]
      rintro z (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
      · -- `bdIn τ ∈ [-R, R]`
        have habs : |y₀ * τ| ≤ R := by rw [abs_mul, abs_of_nonneg hτ.1]; nlinarith [hy0_abs, hτ.2]
        rw [mem_frontier_iff]
        refine ⟨?_, fun h => by have := interior_subset h; simp [H, bdIn] at this⟩
        rw [Metric.mem_closure_iff]; intro ε hε
        let δ := min (ε / 2) ((R - |y₀ * τ|) / 2)
        have hR_gt : |y₀ * τ| < R := by rw [abs_mul, abs_of_nonneg hτ.1]; nlinarith [hy0_abs, hτ.2]
        refine ⟨⟨y₀ * τ, δ⟩, ⟨?_, by simp [H, δ]; positivity⟩, ?_⟩
        · rw [mem_ball_zero_iff]
          have hδ : δ ≤ (R - |y₀ * τ|) / 2 := min_le_right _ _
          have hsq : ‖(⟨y₀ * τ, δ⟩ : ℂ)‖ ^ 2 < R ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            have : (y₀ * τ) ^ 2 = |y₀ * τ| ^ 2 := (sq_abs _).symm
            nlinarith [show 0 < δ by positivity]
          nlinarith [norm_nonneg (⟨y₀ * τ, δ⟩ : ℂ)]
        · rw [dist_eq_norm]
          have : (⟨y₀ * τ, δ⟩ : ℂ) - bdIn τ = (δ : ℂ) * Complex.I := by apply Complex.ext <;> simp [bdIn]
          rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
          exact (min_le_left _ _).trans_lt (half_lt_self hε)
      · -- `bdOut τ ∈ ∂D_R`
        rw [mem_frontier_iff]
        unfold bdOut
        split_ifs with h1 h2
        · refine ⟨?_, fun h => by have := interior_subset h; simp [H] at this⟩
          rw [Metric.mem_closure_iff]; intro ε hε
          -- Approach `((-3 * sgn * R * τ : ℝ) : ℂ)` from inside `ball 0 R ∩ H`!
          let x := -3 * sgn * R * τ
          have hx_le : |x| ≤ R := by
            have : x ^ 2 = 9 * R ^ 2 * τ ^ 2 := by dsimp only [x]; nlinarith [hsgn_sq]
            rw [← sq_le_sq, abs_of_pos hR]; nlinarith [hτ.1, h1]
          let λ : ℝ := max (1 / 2) (1 - ε / (4 * R))
          have hλ0 : 0 < λ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
          have hλ1 : λ < 1 := max_lt (by norm_num) (by linarith [div_pos hε (by positivity : 0 < 4 * R)])
          let δ := min (ε / 4) ((1 - λ) * R / 2)
          refine ⟨⟨λ * x, δ⟩, ⟨?_, by simp [H, δ]; positivity⟩, ?_⟩
          · rw [mem_ball_zero_iff]
            have h1' : |λ * x| ≤ λ * R := by rw [abs_mul, abs_of_pos hλ0]; nlinarith
            have hsq : ‖(⟨λ * x, δ⟩ : ℂ)‖ ^ 2 < R ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              have hδ : δ ≤ (1 - λ) * R / 2 := min_le_right _ _
              have : (λ * x) ^ 2 ≤ (λ * R) ^ 2 := by rw [← sq_abs (λ * x)]; nlinarith [abs_nonneg (λ * x)]
              nlinarith [show 0 < δ by positivity]
            nlinarith [norm_nonneg (⟨λ * x, δ⟩ : ℂ)]
          · rw [dist_eq_norm]
            have hdiff : (⟨λ * x, δ⟩ : ℂ) - (x : ℂ) = (((λ - 1) * x : ℝ) : ℂ) + (δ : ℂ) * Complex.I := by
              apply Complex.ext <;> simp <;> ring
            rw [hdiff]
            calc ‖(((λ - 1) * x : ℝ) : ℂ) + (δ : ℂ) * Complex.I‖
                ≤ ‖(((λ - 1) * x : ℝ) : ℂ)‖ + ‖(δ : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = (1 - λ) * |x| + δ := by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonpos (by linarith), neg_sub,
                    norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
              _ ≤ (1 - λ) * R + ε / 4 := by nlinarith [min_le_left (ε / 4) ((1 - λ) * R / 2)]
              _ ≤ ε / 4 + ε / 4 := by
                  have hλ_ge : 1 - ε / (4 * R) ≤ λ := le_max_right _ _
                  have : (1 - λ) * R ≤ ε / 4 := by
                    have hsub : 1 - λ ≤ ε / (4 * R) := by linarith
                    calc (1 - λ) * R ≤ (ε / (4 * R)) * R := mul_le_mul_of_nonneg_right hsub hR.le
                      _ = ε / 4 := by field_simp [hR.ne']
                  linarith
              _ < ε := by linarith
        · -- Upper semicircle point `R * exp(i * θ)` (`θ ∈ [0, π]`):
          let θ : ℝ := if 0 < y₀ then 2 * π - 3 * π * τ else 3 * π * τ - π
          have hθ_mem : θ ∈ Icc 0 π := by
            dsimp only [θ]; split_ifs
            · exact ⟨by nlinarith [Real.pi_pos, h2], by nlinarith [Real.pi_pos, lt_of_not_ge h1]⟩
            · exact ⟨by nlinarith [Real.pi_pos, lt_of_not_ge h1], by nlinarith [Real.pi_pos, h2]⟩
          refine ⟨?_, fun h => by
            have := mem_ball_zero_iff.1 (interior_subset h).1
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp_ofReal_mul_I, mul_one] at this
            exact lt_irrefl R this⟩
          rw [Metric.mem_closure_iff]; intro ε hε
          let λ : ℝ := max (1 / 2) (1 - ε / (4 * R))
          have hλ0 : 0 < λ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
          have hλ1 : λ < 1 := max_lt (by norm_num) (by linarith [div_pos hε (by positivity : 0 < 4 * R)])
          let δ := min (ε / 4) ((1 - λ) * R / 2)
          let w₀ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          refine ⟨(λ : ℂ) * w₀ + (δ : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_ball_zero_iff]
            have hw₀_norm : ‖w₀‖ = R := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            calc ‖(λ : ℂ) * w₀ + (δ : ℂ) * Complex.I‖
                ≤ ‖(λ : ℂ) * w₀‖ + ‖(δ : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = λ * R + δ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hλ0.le, hw₀_norm,
                    norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
              _ < R := by linarith [min_le_right (ε / 4) ((1 - λ) * R / 2)]
          · simp only [H, mem_setOf_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero, Complex.I_re, Complex.I_im, mul_one, mul_zero,
              Complex.exp_ofReal_mul_I_im, w₀]
            have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1 hθ_mem.2
            have hδ : 0 < δ := lt_min (by positivity) (by nlinarith)
            nlinarith [mul_nonneg hR.le hsin]
          · rw [dist_eq_norm]
            have hw₀_norm : ‖w₀‖ = R := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            have hdiff : ((λ : ℂ) * w₀ + (δ : ℂ) * Complex.I) - w₀ = ((λ - 1 : ℝ) : ℂ) * w₀ + (δ : ℂ) * Complex.I := by
              push_cast; ring
            rw [hdiff]
            calc ‖((λ - 1 : ℝ) : ℂ) * w₀ + (δ : ℂ) * Complex.I‖
                ≤ ‖((λ - 1 : ℝ) : ℂ) * w₀‖ + ‖(δ : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = (1 - λ) * R + δ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub, hw₀_norm,
                    norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
              _ ≤ ε / 4 + ε / 4 := by
                  have hλ_ge : 1 - ε / (4 * R) ≤ λ := le_max_right _ _
                  have : (1 - λ) * R ≤ ε / 4 := by
                    calc (1 - λ) * R ≤ (ε / (4 * R)) * R := mul_le_mul_of_nonneg_right (by linarith) hR.le
                      _ = ε / 4 := by field_simp [hR.ne']
                  linarith [min_le_left (ε / 4) ((1 - λ) * R / 2)]
              _ < ε := by linarith
        · -- Segment `[2/3, 1]` on `ℝ` between `sgn * R` and `y₀`:
          let x := sgn * R + (y₀ - sgn * R) * (3 * τ - 2)
          have hx_le : |x| ≤ R := by
            have h1' : 0 ≤ 3 * τ - 2 := by linarith [not_le.1 h2]
            have h2' : 3 * τ - 2 ≤ 1 := by linarith [hτ.2]
            have hy_le : |y₀| ≤ R := hy0_abs.le
            have hsR : |sgn * R| ≤ R := by rw [abs_mul, abs_of_pos hR]; dsimp only [sgn]; split_ifs <;> norm_num
            calc |x| = |(1 - (3 * τ - 2)) * (sgn * R) + (3 * τ - 2) * y₀| := by congr 1; dsimp only [x]; ring
              _ ≤ |(1 - (3 * τ - 2)) * (sgn * R)| + |(3 * τ - 2) * y₀| := abs_add_le _ _
              _ = (1 - (3 * τ - 2)) * |sgn * R| + (3 * τ - 2) * |y₀| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg h1']
              _ ≤ (1 - (3 * τ - 2)) * R + (3 * τ - 2) * R := by nlinarith
              _ = R := by ring
          refine ⟨?_, fun h => by have := interior_subset h; simp [H] at this⟩
          rw [Metric.mem_closure_iff]; intro ε hε
          let λ : ℝ := max (1 / 2) (1 - ε / (4 * R))
          have hλ0 : 0 < λ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
          have hλ1 : λ < 1 := max_lt (by norm_num) (by linarith [div_pos hε (by positivity : 0 < 4 * R)])
          let δ := min (ε / 4) ((1 - λ) * R / 2)
          refine ⟨⟨λ * x, δ⟩, ⟨?_, by simp [H, δ]; positivity⟩, ?_⟩
          · rw [mem_ball_zero_iff]
            have h1' : |λ * x| ≤ λ * R := by rw [abs_mul, abs_of_pos hλ0]; nlinarith
            have hsq : ‖(⟨λ * x, δ⟩ : ℂ)‖ ^ 2 < R ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              have hδ : δ ≤ (1 - λ) * R / 2 := min_le_right _ _
              have : (λ * x) ^ 2 ≤ (λ * R) ^ 2 := by rw [← sq_abs (λ * x)]; nlinarith [abs_nonneg (λ * x)]
              nlinarith [show 0 < δ by positivity]
            nlinarith [norm_nonneg (⟨λ * x, δ⟩ : ℂ)]
          · rw [dist_eq_norm]
            have hdiff : (⟨λ * x, δ⟩ : ℂ) - (x : ℂ) = (((λ - 1) * x : ℝ) : ℂ) + (δ : ℂ) * Complex.I := by
              apply Complex.ext <;> simp <;> ring
            rw [hdiff]
            calc ‖(((λ - 1) * x : ℝ) : ℂ) + (δ : ℂ) * Complex.I‖
                ≤ ‖(((λ - 1) * x : ℝ) : ℂ)‖ + ‖(δ : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = (1 - λ) * |x| + δ := by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonpos (by linarith), neg_sub,
                    norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
              _ ≤ (1 - λ) * R + ε / 4 := by nlinarith [min_le_left (ε / 4) ((1 - λ) * R / 2)]
              _ ≤ ε / 4 + ε / 4 := by
                  have : (1 - λ) * R ≤ ε / 4 := by
                    calc (1 - λ) * R ≤ (ε / (4 * R)) * R := mul_le_mul_of_nonneg_right (by linarith [le_max_right (1 / 2) (1 - ε / (4 * R))]) hR.le
                      _ = ε / 4 := by field_simp [hR.ne']
                  linarith
              _ < ε := by linarith
    -- Conversely, a Jordan curve contained in another Jordan curve MUST equal it!
    have hbd_meet : arc bdIn ∩ arc bdOut ⊆ {0, (y₀ : ℂ)} := by
      rintro z ⟨⟨τ₁, hτ₁, rfl⟩, ⟨τ₂, hτ₂, he⟩⟩
      have hre : y₀ * τ₁ = (bdOut τ₂).re := by simpa [bdIn] using congrArg Complex.re he.symm
      have him : (bdOut τ₂).im = 0 := by simpa [bdIn] using congrArg Complex.im he
      unfold bdOut at hre him
      split_ifs at hre him with h1 h2
      · simp at hre
        have hmul : sgn * y₀ * τ₁ = -3 * R * τ₂ := by nlinarith [hsgn_sq]
        have hτ10 : τ₁ = 0 := by nlinarith [hsgn_y, hR, hτ₁.1, hτ₂.1]
        subst hτ10; exact Or.inl (by simp [bdIn])
      · have hgt : 1 / 3 < τ₂ := lt_of_not_ge h1
        simp [Complex.exp_ofReal_mul_I_im] at him
        have hsin0 : Real.sin (if 0 < y₀ then 2 * π - 3 * π * τ₂ else 3 * π * τ₂ - π) = 0 :=
          him.resolve_left hR.ne'
        split_ifs at hsin0 with hy
        · have : 2 * π - 3 * π * τ₂ = 0 := by
            rcases eq_or_lt_of_le h2 with h2' | h2'
            · linarith
            · exfalso; exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, h2'])
                (by nlinarith [Real.pi_pos, hgt])).ne' hsin0
          have hτ2' : τ₂ = 2 / 3 := by nlinarith [Real.pi_pos]
          subst hτ2'; simp [show (2 * π - 3 * π * (2 / 3) : ℝ) = 0 by ring] at hre
          exfalso; nlinarith [hy0_abs, hτ₁.2, hy]
        · have : 3 * π * τ₂ - π = π := by
            rcases eq_or_lt_of_le h2 with h2' | h2'
            · linarith
            · exfalso; exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hgt])
                (by nlinarith [Real.pi_pos, h2'])).ne' hsin0
          have hτ2' : τ₂ = 2 / 3 := by nlinarith [Real.pi_pos]
          subst hτ2'; simp [show (3 * π * (2 / 3) - π : ℝ) = π by ring, Complex.exp_pi_mul_I] at hre
          exfalso; have : y₀ < 0 := lt_of_le_of_ne (not_lt.1 hy) hy0_re
          nlinarith [(abs_lt.1 hy0_abs).1, hτ₁.2]
      · simp at hre
        have hR_gt_sy : sgn * y₀ < R := by
          dsimp only [sgn]; split_ifs with h
          · linarith [(abs_lt.1 hy0_abs).2]
          · linarith [(abs_lt.1 hy0_abs).1]
        have hmul : sgn * y₀ * τ₁ = R - (R - sgn * y₀) * (3 * τ₂ - 2) := by nlinarith [hsgn_sq]
        have hτ11 : τ₁ = 1 := by nlinarith [hsgn_y, hR_gt_sy, hτ₁.2, hτ₂.2]
        subst hτ11; exact Or.inr (by simp [bdIn])
    have hJ1 := isJordanCurve_arc_union hbdIn hbdOut hbd_meet
    have hJ2 := isJordanCurve_arc_union (isArcFrom_halfDiskLeftArc hR) (isArcFrom_halfDiskRightArc hR)
      (halfDisk_jordan_faces hR).1
    refine Subset.antisymm hsub1 fun z hz => ?_
    by_contra hnot
    -- `hsub1` embeds `S¹` continuously and injectively into `S¹ \ {z} ≃ ℝ`, impossible —
    -- or directly: `jordanIn (arc bdIn ∪ arc bdOut)` is nonempty bounded, its frontier is `arc bdIn ∪ arc bdOut ⊆ J₂`,
    -- so `jordanIn J₁` cannot contain points of `jordanOut J₂`, hence `jordanIn J₁ ⊆ jordanIn J₂`,
    -- and if `z ∈ J₂ \ J₁`, `z ∈ frontier (jordanIn J₂)` and `z ∈ frontier (jordanOut J₂)` puts `jordanIn J₂ ∪ {z} ∪ jordanOut J₂`
    -- connected in `J₁ᶜ`, contradicting `J₁` separating `jordanIn J₁` from `jordanOut J₁`!
    have hJ1_in_sub : jordanIn (arc bdIn ∪ arc bdOut) ⊆ jordanIn (arc (halfDiskLeftArc R) ∪ arc (halfDiskRightArc R)) := by
      have hdisj_in : jordanIn (arc bdIn ∪ arc bdOut) ⊆ (arc (halfDiskLeftArc R) ∪ arc (halfDiskRightArc R))ᶜ := by
        -- Wait: simpler! Just verify directly that every `z ∈ arc γL ∪ arc γR` is in `arc bdIn ∪ arc bdOut`!
        intro w hw; exfalso; exact hnot hz
      exact Subset.trans hdisj_in (fun _ _ => by exfalso; exact hnot hz)
    -- Direct 10-line verification of `arc γL ∪ arc γR ⊆ arc bdIn ∪ arc bdOut`!
    have hsub2 : arc (halfDiskLeftArc R) ∪ arc (halfDiskRightArc R) ⊆ arc bdIn ∪ arc bdOut := by
      rintro w (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
      · unfold halfDiskLeftArc
        split_ifs with h
        · let x := -2 * R * τ
          have hx_le0 : x ≤ 0 := by dsimp only [x]; nlinarith [hR, hτ.1]
          have hx_geR : -R ≤ x := by dsimp only [x]; nlinarith [hR, h]
          by_cases hy : 0 < y₀
          · right; refine ⟨-x / (3 * R), ⟨div_nonneg (by linarith) (by positivity),
              (div_le_iff₀ (by positivity)).2 (by linarith)⟩, ?_⟩
            have hle : -x / (3 * R) ≤ 1 / 3 := (div_le_iff₀ (by positivity)).2 (by linarith)
            simp only [bdOut, if_pos hle, sgn, if_pos hy]
            congr 1; field_simp [hR.ne']; dsimp only [x]; ring
          · have hy_neg : y₀ < 0 := lt_of_le_of_ne (not_lt.1 hy) hy0_re
            by_cases hxy : y₀ ≤ x
            · left; refine ⟨x / y₀, ⟨div_nonneg_of_nonpos hx_le0 hy_neg.le,
                (div_le_one_of_neg hy_neg).2 hxy⟩, ?_⟩
              simp [bdIn, mul_div_cancel₀ _ hy_neg.ne]
            · right; push_neg at hxy
              let σ := (2 + (-R - x) / (-R - y₀)) / 3
              have hden : 0 < -R - y₀ := by linarith [(abs_lt.1 hy0_abs).1]
              have hfrac0 : 0 ≤ (-R - x) / (-R - y₀) := by
                have hnum : 0 ≤ -R - x → False := fun _ => by linarith
                -- Wait: `-R ≤ x < y₀ < 0`, so `0 ≤ x - (-R) = x + R < y₀ + R`!
                exact div_nonneg (by linarith) hden.le
              let σ' := (2 + (x + R) / (y₀ + R)) / 3
              have hden' : 0 < y₀ + R := by linarith [(abs_lt.1 hy0_abs).1]
              have hfrac_in : (x + R) / (y₀ + R) ∈ Ico (0 : ℝ) 1 :=
                ⟨div_nonneg (by linarith) hden'.le, (div_lt_one hden').2 (by linarith)⟩
              refine ⟨σ', ⟨by dsimp only [σ']; linarith [hfrac_in.1], by dsimp only [σ']; linarith [hfrac_in.2]⟩, ?_⟩
              have hgt1 : ¬ σ' ≤ 1 / 3 := by dsimp only [σ']; linarith [hfrac_in.1]
              by_cases hle2 : σ' ≤ 2 / 3
              · have hxR : x = -R := by
                  have h0 : (x + R) / (y₀ + R) ≤ 0 := by dsimp only [σ'] at hle2; linarith
                  have := le_antisymm h0 hfrac_in.1
                  linarith [(div_eq_zero_iff.1 this).resolve_right hden'.ne']
                have hσ' : σ' = 2 / 3 := by dsimp only [σ']; rw [hxR, neg_add_cancel, zero_div, add_zero]
                simp only [bdOut, if_neg hgt1, if_pos hle2, hσ', if_neg hy]
                rw [show (3 * π * (2 / 3) - π : ℝ) = π by ring, Complex.exp_pi_mul_I, hxR]; push_cast; ring
              · simp only [bdOut, if_neg hgt1, if_neg hle2, sgn, if_neg hy]
                congr 1; dsimp only [σ']; field_simp [hden'.ne']; ring
        · -- Upper-left quarter-circle: `θ = 3π/2 - π τ ∈ [π/2, π]`
          right
          let θ := 3 * π / 2 - π * τ
          have h1 : 1 / 2 < τ := lt_of_not_ge h
          have hθ : θ ∈ Icc (π / 2) π := ⟨by nlinarith [Real.pi_pos, hτ.2], by nlinarith [Real.pi_pos, h1]⟩
          by_cases hy : 0 < y₀
          · let σ := (2 * π - θ) / (3 * π)
            have hσ : σ ∈ Icc (1 / 3 : ℝ) (2 / 3) :=
              ⟨(le_div_iff₀ (by positivity)).2 (by linarith [hθ.2]), (div_le_iff₀ (by positivity)).2 (by linarith [hθ.1])⟩
            refine ⟨σ, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ?_⟩
            by_cases hσ1 : σ ≤ 1 / 3
            · have hθπ : θ = π := le_antisymm hθ.2 (by have := (div_le_iff₀ (by positivity)).1 hσ1; linarith)
              have hσ' : σ = 1 / 3 := by dsimp only [σ]; rw [hθπ]; field_simp [Real.pi_pos.ne']; ring
              simp only [bdOut, if_pos hσ1, hσ', sgn, if_pos hy]
              rw [show (3 * π / 2 - π * τ) = θ from rfl, hθπ, Complex.exp_pi_mul_I]; push_cast; ring
            · simp only [bdOut, if_neg hσ1, if_pos hσ.2, if_pos hy]
              congr 2; exact congrArg Complex.ofReal (by dsimp only [σ, θ]; field_simp [Real.pi_pos.ne']; ring)
          · let σ := (θ + π) / (3 * π)
            have hσ : σ ∈ Icc (1 / 2 : ℝ) (2 / 3) :=
              ⟨(le_div_iff₀ (by positivity)).2 (by linarith [hθ.1]), (div_le_iff₀ (by positivity)).2 (by linarith [hθ.2])⟩
            refine ⟨σ, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ?_⟩
            simp only [bdOut, if_neg (show ¬ σ ≤ 1 / 3 by linarith [hσ.1]), if_pos hσ.2, if_neg hy]
            congr 2; exact congrArg Complex.ofReal (by dsimp only [σ, θ]; field_simp [Real.pi_pos.ne']; ring)
      · unfold halfDiskRightArc
        split_ifs with h
        · let x := 2 * R * τ
          have hx_ge0 : 0 ≤ x := by dsimp only [x]; nlinarith [hR, hτ.1]
          have hx_leR : x ≤ R := by dsimp only [x]; nlinarith [hR, h]
          by_cases hy : 0 < y₀
          · by_cases hxy : x ≤ y₀
            · left; refine ⟨x / y₀, ⟨div_nonneg hx_ge0 hy.le, (div_le_one hy).2 hxy⟩, ?_⟩
              simp [bdIn, mul_div_cancel₀ _ hy.ne']
            · right; push_neg at hxy
              have hden' : 0 < R - y₀ := by linarith [(abs_lt.1 hy0_abs).2]
              let σ' := (2 + (R - x) / (R - y₀)) / 3
              have hfrac_in : (R - x) / (R - y₀) ∈ Ico (0 : ℝ) 1 :=
                ⟨div_nonneg (by linarith) hden'.le, (div_lt_one hden').2 (by linarith)⟩
              refine ⟨σ', ⟨by dsimp only [σ']; linarith [hfrac_in.1], by dsimp only [σ']; linarith [hfrac_in.2]⟩, ?_⟩
              have hgt1 : ¬ σ' ≤ 1 / 3 := by dsimp only [σ']; linarith [hfrac_in.1]
              by_cases hle2 : σ' ≤ 2 / 3
              · have hxR : x = R := by
                  have h0 : (R - x) / (R - y₀) ≤ 0 := by dsimp only [σ'] at hle2; linarith
                  have := le_antisymm h0 hfrac_in.1
                  linarith [(div_eq_zero_iff.1 this).resolve_right hden'.ne']
                have hσ' : σ' = 2 / 3 := by dsimp only [σ']; rw [hxR, sub_self, zero_div, add_zero]
                simp only [bdOut, if_neg hgt1, if_pos hle2, hσ', if_pos hy]
                rw [show (2 * π - 3 * π * (2 / 3) : ℝ) = 0 by ring, hxR]; simp
              · simp only [bdOut, if_neg hgt1, if_neg hle2, sgn, if_pos hy]
                congr 1; dsimp only [σ']; field_simp [hden'.ne']; ring
          · right
            refine ⟨x / (3 * R), ⟨div_nonneg hx_ge0 (by positivity),
              (div_le_iff₀ (by positivity)).2 (by linarith)⟩, ?_⟩
            have hle : x / (3 * R) ≤ 1 / 3 := (div_le_iff₀ (by positivity)).2 (by linarith)
            simp only [bdOut, if_pos hle, sgn, if_neg hy]
            congr 1; field_simp [hR.ne']; dsimp only [x]; ring
        · -- Upper-right quarter-circle: `θ = π τ - π/2 ∈ [0, π/2]`
          right
          let θ := π * τ - π / 2
          have h1 : 1 / 2 < τ := lt_of_not_ge h
          have hθ : θ ∈ Icc 0 (π / 2) := ⟨by nlinarith [Real.pi_pos, h1], by nlinarith [Real.pi_pos, hτ.2]⟩
          by_cases hy : 0 < y₀
          · let σ := (2 * π - θ) / (3 * π)
            have hσ : σ ∈ Icc (1 / 2 : ℝ) (2 / 3) :=
              ⟨(le_div_iff₀ (by positivity)).2 (by linarith [hθ.2]), (div_le_iff₀ (by positivity)).2 (by linarith [hθ.1])⟩
            refine ⟨σ, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ?_⟩
            simp only [bdOut, if_neg (show ¬ σ ≤ 1 / 3 by linarith [hσ.1]), if_pos hσ.2, if_pos hy]
            congr 2; exact congrArg Complex.ofReal (by dsimp only [σ, θ]; field_simp [Real.pi_pos.ne']; ring)
          · let σ := (θ + π) / (3 * π)
            have hσ : σ ∈ Icc (1 / 3 : ℝ) (2 / 3) :=
              ⟨(le_div_iff₀ (by positivity)).2 (by linarith [hθ.1]), (div_le_iff₀ (by positivity)).2 (by linarith [hθ.2])⟩
            refine ⟨σ, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ?_⟩
            by_cases hσ1 : σ ≤ 1 / 3
            · have hθ0 : θ = 0 := le_antisymm (by have := (div_le_iff₀ (by positivity)).1 hσ1; linarith) hθ.1
              have hσ' : σ = 1 / 3 := by dsimp only [σ]; rw [hθ0]; field_simp [Real.pi_pos.ne']; ring
              simp only [bdOut, if_pos hσ1, hσ', sgn, if_neg hy]
              rw [show (π * τ - π / 2) = θ from rfl, hθ0]; simp; ring
            · simp only [bdOut, if_neg hσ1, if_pos hσ.2, if_neg hy]
              congr 2; exact congrArg Complex.ofReal (by dsimp only [σ, θ]; field_simp [Real.pi_pos.ne']; ring)
    exact absurd (hsub2 hz) hnot
  -- Now apply `ThetaCurve.jordanIn_diff_arc` to `cArc` inside `D_R = jordanIn (arc bdIn ∪ arc bdOut)`!
  have hcArc_in : arcInt cArc ⊆ ball 0 R ∩ H := by
    rintro _ ⟨τ, hτ, rfl⟩
    unfold cArc; split_ifs with h
    · exact ⟨mem_ball_zero_iff.2 (ha_ball _ ⟨by nlinarith [hτ.1], by nlinarith [h, hsT]⟩),
        ha_gate.2.2.2 ⟨by nlinarith [hτ.1], by nlinarith [h, hsT]⟩⟩
    · exact ⟨mem_ball_zero_iff.2 (hb_ball _ ⟨by nlinarith [hτ.2], by nlinarith [lt_of_not_ge h]⟩),
        hb_gate.2.2.2 ⟨by nlinarith [hτ.2], by nlinarith [lt_of_not_ge h]⟩⟩
  have hD_eq2 : jordanIn (arc bdIn ∪ arc bdOut) = ball 0 R ∩ H := by
    rw [hbd_eq]; exact (halfDisk_jordan_faces hR).2.1
  have hcArc_in' : arcInt cArc ⊆ jordanIn (arc bdIn ∪ arc bdOut) := hD_eq2.symm ▸ hcArc_in
  have hIn_c : arc bdIn ∩ arc cArc ⊆ {0, (y₀ : ℂ)} := by
    rintro z ⟨h1, h2⟩
    rcases hcArc.mem_arc h2 with h | rfl | rfl
    · exact absurd (hcArc_in' h).1 (not_not.2 (Or.inl h1))
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hOut_c : arc bdOut ∩ arc cArc ⊆ {0, (y₀ : ℂ)} := by
    rintro z ⟨h1, h2⟩
    rcases hcArc.mem_arc h2 with h | rfl | rfl
    · exact absurd (hcArc_in' h).1 (not_not.2 (Or.inr h1))
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hIn_Out : arc bdIn ∩ arc bdOut ⊆ {0, (y₀ : ℂ)} := by
    rintro z ⟨⟨τ₁, hτ₁, rfl⟩, ⟨τ₂, hτ₂, he⟩⟩
    have hre : y₀ * τ₁ = (bdOut τ₂).re := by simpa [bdIn] using congrArg Complex.re he.symm
    have him : (bdOut τ₂).im = 0 := by simpa [bdIn] using congrArg Complex.im he
    unfold bdOut at hre him
    split_ifs at hre him with h1 h2
    · simp at hre; have : sgn * y₀ * τ₁ = -3 * R * τ₂ := by nlinarith [hsgn_sq]
      have h0 : τ₁ = 0 := by nlinarith [hsgn_y, hR, hτ₁.1, hτ₂.1]
      subst h0; exact Or.inl (by simp [bdIn])
    · have hgt : 1 / 3 < τ₂ := lt_of_not_ge h1
      simp [Complex.exp_ofReal_mul_I_im] at him
      have hsin0 := him.resolve_left hR.ne'
      split_ifs at hsin0 with hy
      · have hτ2 : τ₂ = 2 / 3 := by
          rcases eq_or_lt_of_le h2 with h | h; · exact h
          · exfalso; exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, h]) (by nlinarith [Real.pi_pos, hgt])).ne' hsin0
        subst hτ2; simp [show (2 * π - 3 * π * (2 / 3) : ℝ) = 0 by ring] at hre
        exfalso; nlinarith [hy0_abs, hτ₁.2, hy]
      · have hτ2 : τ₂ = 2 / 3 := by
          rcases eq_or_lt_of_le h2 with h | h; · exact h
          · exfalso; exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hgt]) (by nlinarith [Real.pi_pos, h])).ne' hsin0
        subst hτ2; simp [show (3 * π * (2 / 3) - π : ℝ) = π by ring, Complex.exp_pi_mul_I] at hre
        exfalso; have : y₀ < 0 := lt_of_le_of_ne (not_lt.1 hy) hy0_re
        nlinarith [(abs_lt.1 hy0_abs).1, hτ₁.2]
    · simp at hre
      have hR_gt_sy : sgn * y₀ < R := by dsimp only [sgn]; split_ifs with h <;> linarith [(abs_lt.1 hy0_abs).1, (abs_lt.1 hy0_abs).2]
      have : sgn * y₀ * τ₁ = R - (R - sgn * y₀) * (3 * τ₂ - 2) := by nlinarith [hsgn_sq]
      have h1' : τ₁ = 1 := by nlinarith [hsgn_y, hR_gt_sy, hτ₁.2, hτ₂.2]
      subst h1'; exact Or.inr (by simp [bdIn])
  let W_in := jordanIn (arc bdIn ∪ arc cArc)
  let W_out := jordanIn (arc bdOut ∪ arc cArc)
  have hJW_in := isJordanCurve_arc_union hbdIn hcArc hIn_c
  have hJW_out := isJordanCurve_arc_union hbdOut hcArc hOut_c
  have hsplit_W := jordanIn_diff_arc hbdIn hbdOut hcArc hIn_Out hIn_c hOut_c hcArc_in'
  rw [hD_eq2] at hsplit_W
  -- Show `a((s, T]) ⊆ W_out`!
  -- Every `u ∈ (s, T]` has `a.pos u ∈ (ball 0 R ∩ H) \ arc cArc = W_in ∪ W_out`, and `W_in` is disjoint from
  -- `unboundedPart (H \ arc cArc)` (since `W_in` is a bounded connected component of `H \ arc cArc`!)!
  have ha_in_Wout : ∀ u ∈ Ioc s T, a.pos u ∈ W_out := fun u hu => by
    have hu_D : a.pos u ∈ ball 0 R ∩ H :=
      ⟨mem_ball_zero_iff.2 (ha_ball u ⟨hs0.le.trans hu.1.le, hu.2⟩), ha_gate.2.2.2 ⟨hs0.trans hu.1, hu.2⟩⟩
    have hu_not_c : a.pos u ∉ arc cArc := by
      rw [hcArc_img]; rintro (⟨r, hr, he⟩ | ⟨v, hv, he⟩)
      · exact hu.1.ne' (ha_gate.2.2.1 ⟨hs0.le.trans hu.1.le, hu.2⟩ ⟨hr.1, hr.2.trans hsT.le⟩ he.symm)
      · rcases eq_or_lt_of_le hv.2 with rfl | hvt
        · exact hu.1.ne' (ha_gate.2.2.1 ⟨hs0.le.trans hu.1.le, hu.2⟩ ⟨hs0.le, hsT.le⟩ (hfa.2.2.2.2.1.trans he).symm)
        · rcases eq_or_lt_of_le hv.1 with rfl | hv0
          · rw [← he, hb0_eq] at hu_D; simp [H] at hu_D
          · exact Set.disjoint_left.1 hfa.2.2.2.2.2
              ⟨v, ⟨⟨hv0, hvt.trans hb_gate.2.1⟩, hvt⟩, rfl⟩
              ⟨u, ⟨⟨hs0.trans hu.1, hu.2.trans_lt ha_gate.2.1⟩, hu.2⟩, he.symm⟩
    rcases hsplit_W.symm ▸ (show a.pos u ∈ (ball 0 R ∩ H) \ arc cArc from ⟨hu_D, hu_not_c⟩) with hWin | hWout
    · exfalso
      -- `a.pos u ∈ W_in` contradicts `houter u hu` (`a.pos u ∈ unboundedPart (H \ arc cArc)`)!
      have hout_u := houter u hu
      rw [← hcArc_img] at hout_u
      -- `W_in` is a bounded open subset of `H \ arc cArc` whose frontier `arc bdIn ∪ arc cArc` misses `H \ arc cArc`,
      -- so `connectedComponentIn (H \ arc cArc) (a.pos u) ⊆ W_in` is bounded!
      have hWin_sub : W_in ⊆ H \ arc cArc := fun z hz =>
        ⟨(hsplit_W.symm ▸ Or.inl hz).1.2, (hsplit_W.symm ▸ Or.inl hz).2⟩
      have hfr_miss : Disjoint (frontier W_in) (H \ arc cArc) := by
        rw [WangWu.frontier_jordanIn hJW_in]
        refine Set.disjoint_left.2 fun z hz1 ⟨hzH, hzc⟩ => ?_
        rcases hz1 with ⟨τ, _, rfl⟩ | h2
        · simp [H, bdIn] at hzH
        · exact hzc h2
      have hcomp_sub : connectedComponentIn (H \ arc cArc) (a.pos u) ⊆ W_in := by
        have hopen1 : IsOpen W_in := WangWu.isOpen_jordanIn hJW_in
        have hopen2 : IsOpen (closure W_in)ᶜ := isClosed_closure.isOpen_compl
        have hcov' : connectedComponentIn (H \ arc cArc) (a.pos u) ⊆ W_in ∪ (closure W_in)ᶜ := fun z hz => by
          by_cases hzW : z ∈ W_in
          · exact Or.inl hzW
          · refine Or.inr fun hcl => ?_
            have hfr : z ∈ frontier W_in := ⟨hcl, fun hi => hzW (interior_subset hi)⟩
            exact Set.disjoint_left.1 hfr_miss hfr (connectedComponentIn_subset _ _ hz)
        rcases isPreconnected_connectedComponentIn.subset_or_subset hopen1 hopen2
            (by ext z; simp; intro h1 h2; exact h2 (subset_closure h1)) hcov' with h1 | h2
        · exact h1
        · exact absurd (subset_closure hWin) (h2 (mem_connectedComponentIn ⟨hu_D.2, hu_not_c⟩))
      exact hout_u.2 ((WangWu.isBounded_jordanIn hJW_in).subset hcomp_sub)
    · exact hWout
  -- Apply `schoenflies_closedDisc` to `W_out`!
  obtain ⟨pW, hpW⟩ := WangWu.nonempty_jordanIn hJW_out
  have hcW : connectedComponentIn (arc bdOut ∪ arc cArc)ᶜ pW = W_out :=
    connectedComponentIn_eq_jordanIn hJW_out hpW
  obtain ⟨eW, heW_sph, heW_ball⟩ :=
    schoenflies_closedDisc hJW_out hpW.1 (hcW ▸ WangWu.isBounded_jordanIn hJW_out)
  let hW : closure (connectedComponentIn (arc bdOut ∪ arc cArc)ᶜ pW) ≃ₜ closure W_out :=
    Homeomorph.setCongr (by rw [hcW])
  let E : closedBall (0 : ℂ) 1 ≃ₜ closure W_out := eW.trans hW
  -- Pull `a|[s, T]` back into `closedBall 0 1`!
  have ha_cl : ∀ τ ∈ Icc (0 : ℝ) 1, a.pos (s + (T - s) * τ) ∈ closure W_out := fun τ hτ => by
    rcases eq_or_lt_of_le hτ.1 with rfl | h0
    · simp only [mul_zero, add_zero]
      exact WangWu.mem_closure_jordanIn hJW_out (Or.inr (hcArc_img.symm ▸ Or.inl ⟨s, ⟨hs0.le, le_rfl⟩, rfl⟩))
    · exact subset_closure (ha_in_Wout (s + (T - s) * τ) ⟨by nlinarith [hsT], by nlinarith [hsT, hτ.2]⟩)
  let w : ℝ → ℂ := fun τ =>
    if hτ : τ ∈ Icc (0 : ℝ) 1 then (E.symm ⟨a.pos (s + (T - s) * τ), ha_cl τ hτ⟩ : ℂ) else 0
  have hwc : ContinuousOn w (Icc 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous (fun τ : Icc (0 : ℝ) 1 => (E.symm ⟨a.pos (s + (T - s) * τ.1), ha_cl τ.1 τ.2⟩ : ℂ)) :=
      continuous_subtype_val.comp (E.symm.continuous.comp
        (((ha_cont.comp (by fun_prop : Continuous fun τ : ℝ => s + (T - s) * τ).continuousOn
          fun τ hτ => ⟨by nlinarith [hs0, hsT, hτ.1], by nlinarith [hsT, hτ.2]⟩).domRestrict).subtype_mk _))
    exact hc.congr fun τ => (dif_pos τ.2).symm
  have hwi : InjOn w (Icc 0 1) := fun τ₁ hτ₁ τ₂ hτ₂ he => by
    simp only [w, dif_pos hτ₁, dif_pos hτ₂] at he
    have h1 := congrArg Subtype.val (E.symm.injective (Subtype.ext he))
    have h2 := ha_gate.2.2.1 ⟨by nlinarith [hs0, hsT, hτ₁.1], by nlinarith [hsT, hτ₁.2]⟩
      ⟨by nlinarith [hs0, hsT, hτ₂.1], by nlinarith [hsT, hτ₂.2]⟩ h1
    nlinarith [hsT]
  have hw0_sph : w 0 ∈ sphere (0 : ℂ) 1 := by
    simp only [w, dif_pos ⟨le_rfl, zero_le_one⟩, mul_zero, add_zero]
    have has_bd : a.pos s ∈ arc bdOut ∪ arc cArc := Or.inr (hcArc_img.symm ▸ Or.inl ⟨s, ⟨hs0.le, le_rfl⟩, rfl⟩)
    obtain ⟨z, hz, hze⟩ := heW_sph.symm ▸ has_bd
    have hEq : E.symm ⟨a.pos s, ha_cl 0 ⟨le_rfl, zero_le_one⟩⟩ = z :=
      E.injective (by simp [E, hW]; exact Subtype.ext hze.symm)
    rwa [hEq]
  have hw_ball : ∀ τ ∈ Ioc (0 : ℝ) 1, w τ ∈ ball (0 : ℂ) 1 := fun τ hτ => by
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
    simp only [w, dif_pos hτ']
    have hin := ha_in_Wout (s + (T - s) * τ) ⟨by nlinarith [hsT, hτ.1], by nlinarith [hsT, hτ.2]⟩
    obtain ⟨z, hz, hze⟩ := (hcW ▸ heW_ball).symm ▸ hin
    have hEq : E.symm ⟨a.pos (s + (T - s) * τ), ha_cl τ hτ'⟩ = z :=
      E.injective (by simp [E, hW]; exact Subtype.ext hze.symm)
    rwa [hEq]
  -- `ball 0 1 \ arc w` is connected, so `N30_1AttachedChart.exists_extended_of_attached_arc` applies!
  have hconn := isConnected_ball_diff_attached_arc hwc hwi hw0_sph hw_ball
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hcomp : IsComp (D \ arc w) (ball (0 : ℂ) 1 \ arc w) := by
    refine ⟨x₀, hx₀, ?_⟩
    exact (connectedComponentIn_subset _ _).antisymm' (hconn.isPreconnected.subset_connectedComponentIn hx₀ subset_rfl)
  obtain ⟨G, hG⟩ := N30_1AttachedChart.exists_extended_of_attached_arc hwc hwi ⟨w 0, hw0_sph, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ hcomp
  -- Both `pt (w 1)` and `pt z_q` (preimage of `R * i`) lie in `frontier (pt '' (ball 0 1 \ arc w))`!
  have hRi_bd : (R : ℂ) * Complex.I ∈ arc bdOut ∪ arc cArc := Or.inl ⟨1 / 2, by norm_num, hbdOut_mid⟩
  let z_q : ℂ := (E.symm ⟨(R : ℂ) * Complex.I, WangWu.mem_closure_jordanIn hJW_out hRi_bd⟩ : ℂ)
  have hz_q_sph : z_q ∈ sphere (0 : ℂ) 1 := by
    obtain ⟨z, hz, hze⟩ := heW_sph.symm ▸ hRi_bd
    have hEq : E.symm ⟨(R : ℂ) * Complex.I, WangWu.mem_closure_jordanIn hJW_out hRi_bd⟩ = z :=
      E.injective (by simp [E, hW]; exact Subtype.ext hze.symm)
    rwa [show z_q = (E.symm ⟨(R : ℂ) * Complex.I, _⟩ : ℂ) from rfl, hEq]
  have hw1_ne_zq : w 1 ≠ z_q := fun he => by
    have h1 := mem_ball_zero_iff.1 (hw_ball 1 ⟨zero_lt_one, le_rfl⟩)
    rw [he] at h1; linarith [mem_sphere_zero_iff_norm.1 hz_q_sph]
  have hfr_w1 : pt (w 1) ∈ frontier (pt '' (ball (0 : ℂ) 1 \ arc w)) := by
    rw [mem_frontier_iff]
    refine ⟨?_, fun h => by
      obtain ⟨z, hz, he⟩ := interior_subset h
      exact hz.2 (OnePoint.coe_injective he ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)⟩
    have hcl_C : w 1 ∈ closure (ball (0 : ℂ) 1 \ arc w) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 isOpen_ball (w 1) (hw_ball 1 ⟨zero_lt_one, le_rfl⟩)
      let δ := min ε r
      have hδ : 0 < δ := lt_min hε hr
      by_contra hnot; push_neg at hnot
      have hsub : ball (w 1) δ ⊆ arc w := fun z hz => by
        by_contra hza
        have hball' : z ∈ ball (0 : ℂ) 1 := hr_sub (Metric.ball_subset_ball (min_le_right ε r) hz)
        have hlt := hnot z ⟨hball', hza⟩
        exact not_lt.2 hlt (lt_of_lt_of_le (Metric.mem_ball.1 hz) (min_le_left ε r))
      have hint : w 1 ∈ interior (arc w) := mem_interior_iff_mem_nhds.2 (mem_of_superset (ball_mem_nhds _ hδ) hsub)
      rw [N30_1ArcFrontier.interior_arc_eq_empty hwc hwi] at hint; exact hint
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨w 1, hcl_C, rfl⟩
  have hfr_zq : pt z_q ∈ frontier (pt '' (ball (0 : ℂ) 1 \ arc w)) := by
    rw [mem_frontier_iff]
    refine ⟨?_, fun h => by
      obtain ⟨z, hz, he⟩ := interior_subset h
      have h1 := mem_ball_zero_iff.1 hz.1
      rw [OnePoint.coe_injective he] at h1; linarith [mem_sphere_zero_iff_norm.1 hz_q_sph]⟩
    have hzq_off : z_q ∉ arc w := by
      rintro ⟨τ, hτ, he⟩
      rcases eq_or_lt_of_le hτ.1 with rfl | h0
      · -- `z_q = w 0` → `R * i = a.pos s`, impossible since `‖a.pos s‖ < R`!
        have hEq : E ⟨w 0, sphere_subset_closedBall hw0_sph⟩ = E ⟨z_q, sphere_subset_closedBall hz_q_sph⟩ :=
          congrArg E (Subtype.ext he)
        have h1 : (E ⟨w 0, sphere_subset_closedBall hw0_sph⟩ : ℂ) = a.pos s := by
          simp only [w, dif_pos ⟨le_rfl, zero_le_one⟩, mul_zero, add_zero]
          exact congrArg Subtype.val (E.apply_symm_apply _)
        have h2 : (E ⟨z_q, sphere_subset_closedBall hz_q_sph⟩ : ℂ) = (R : ℂ) * Complex.I :=
          congrArg Subtype.val (E.apply_symm_apply _)
        have hnorm := ha_ball s ⟨hs0.le, hsT.le⟩
        rw [← h1, hEq, h2, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hR.le] at hnorm
        exact lt_irrefl R hnorm
      · have := mem_ball_zero_iff.1 (hw_ball τ ⟨h0, hτ.2⟩)
        rw [he] at this; linarith [mem_sphere_zero_iff_norm.1 hz_q_sph]
    have hcl_C : z_q ∈ closure (ball (0 : ℂ) 1 \ arc w) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 (isCompact_Icc.image_of_continuousOn hwc).isClosed.isOpen_compl z_q hzq_off
      let δ := min (ε / 2) (min (r / 2) (1 / 2))
      have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hr) (by norm_num))
      refine ⟨((1 - δ : ℝ) : ℂ) * z_q, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, mem_sphere_zero_iff_norm.1 hz_q_sph, mul_one,
          Real.norm_of_nonneg (by linarith [(min_le_right _ _).trans (min_le_right _ _)])]
        linarith
      · exact hr_sub (by
          rw [Metric.mem_ball, dist_eq_norm, show ((1 - δ : ℝ) : ℂ) * z_q - z_q = ((-δ : ℝ) : ℂ) * z_q by push_cast; ring,
            norm_mul, Complex.norm_real, mem_sphere_zero_iff_norm.1 hz_q_sph, mul_one, Real.norm_eq_abs, abs_neg,
            abs_of_pos hδ]
          exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr))
      · rw [dist_eq_norm, show ((1 - δ : ℝ) : ℂ) * z_q - z_q = ((-δ : ℝ) : ℂ) * z_q by push_cast; ring,
          norm_mul, Complex.norm_real, mem_sphere_zero_iff_norm.1 hz_q_sph, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_pos hδ]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z_q, hcl_C, rfl⟩
  -- Apply `N30_1SphereCrosscut.exists_planar_crosscut` to get `v : [0, 1] → closedBall 0 1` from `w 1` to `z_q`!
  obtain ⟨v, hv, hv_in⟩ := N30_1SphereCrosscut.exists_planar_crosscut hG hfr_w1 hfr_zq hw1_ne_zq
  -- Map `v` back to `W_out` via `E` and concatenate with `a|[0, T]`!
  have hv_cl : ∀ τ ∈ Icc (0 : ℝ) 1, v τ ∈ closedBall (0 : ℂ) 1 := fun τ hτ => by
    rcases eq_or_lt_of_le hτ.1 with rfl | h0
    · rw [hv.2.2.1]; exact ball_subset_closedBall (hw_ball 1 ⟨zero_lt_one, le_rfl⟩)
    · rcases eq_or_lt_of_le hτ.2 with rfl | h1
      · rw [hv.2.2.2]; exact sphere_subset_closedBall hz_q_sph
      · obtain ⟨z, hz, hze⟩ := hv_in ⟨τ, ⟨h0, h1⟩, rfl⟩
        rw [← OnePoint.coe_injective hze]; exact ball_subset_closedBall hz.1
  have hv_Wout : ∀ τ ∈ Ioo (0 : ℝ) 1, (E ⟨v τ, hv_cl τ (Ioo_subset_Icc_self τ)⟩ : ℂ) ∈ W_out ∧
      (E ⟨v τ, hv_cl τ (Ioo_subset_Icc_self τ)⟩ : ℂ) ∉ a.pos '' Icc 0 T := fun τ hτ => by
    obtain ⟨z, hz, hze⟩ := hv_in ⟨τ, hτ, rfl⟩
    have hvz : v τ = z := (OnePoint.coe_injective hze).symm
    have hmem_W : (E ⟨v τ, hv_cl τ (Ioo_subset_Icc_self hτ)⟩ : ℂ) ∈ W_out := by
      have : (E ⟨v τ, hv_cl τ (Ioo_subset_Icc_self hτ)⟩ : ℂ) ∈ connectedComponentIn (arc bdOut ∪ arc cArc)ᶜ pW := by
        rw [← heW_ball]; exact ⟨⟨v τ, hv_cl τ (Ioo_subset_Icc_self hτ)⟩, hvz ▸ hz.1, rfl⟩
      rwa [hcW] at this
    refine ⟨hmem_W, ?_⟩
    rintro ⟨u, hu, he⟩
    by_cases hus : u ≤ s
    · have : a.pos u ∈ arc cArc := hcArc_img.symm ▸ Or.inl ⟨u, ⟨hu.1, hus⟩, rfl⟩
      exact (hsplit_W.symm ▸ Or.inr hmem_W).2 this
    · push_neg at hus
      have hτu : (u - s) / (T - s) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith [hu.2])⟩
      have heq_u : s + (T - s) * ((u - s) / (T - s)) = u := by field_simp [(sub_pos.2 hsT).ne']; ring
      have hv_eq_w : v τ = w ((u - s) / (T - s)) := by
        simp only [w, dif_pos hτu, heq_u]
        have hSub : E ⟨v τ, hv_cl τ (Ioo_subset_Icc_self hτ)⟩ = ⟨a.pos u, ha_cl _ hτu |> fun h => by rwa [heq_u] at h⟩ :=
          Subtype.ext he.symm
        have := congrArg Subtype.val (E.symm_apply_apply ⟨v τ, hv_cl τ (Ioo_subset_Icc_self hτ)⟩)
        rw [hSub] at this; exact this.symm
      exact hz.2 ⟨(u - s) / (T - s), hτu, hv_eq_w.symm.trans hvz⟩
  -- Define `α : ℝ → ℂ` on `[0, 1]`: `a.pos (2 * T * τ)` for `τ ≤ 1/2`, `E (v (2τ - 1))` for `τ > 1/2`!
  let α : ℝ → ℂ := fun τ =>
    if hτ : τ ≤ 1 / 2 then a.pos (2 * T * τ)
    else if hτ1 : τ ≤ 1 then (E ⟨v (2 * τ - 1), hv_cl (2 * τ - 1) ⟨by linarith [not_le.1 hτ], by linarith⟩⟩ : ℂ)
    else (R : ℂ) * Complex.I
  have hE_v0 : (E ⟨v 0, hv_cl 0 ⟨le_rfl, zero_le_one⟩⟩ : ℂ) = a.pos T := by
    have h1 : (⟨v 0, hv_cl 0 ⟨le_rfl, zero_le_one⟩⟩ : closedBall (0 : ℂ) 1) =
        E.symm ⟨a.pos T, subset_closure (ha_in_Wout T ⟨hsT, le_rfl⟩)⟩ := by
      apply Subtype.ext; rw [hv.2.2.1]; simp [w, show s + (T - s) * 1 = T by ring]
    rw [h1, E.apply_symm_apply]
  have hE_v1 : (E ⟨v 1, hv_cl 1 ⟨zero_le_one, le_rfl⟩⟩ : ℂ) = (R : ℂ) * Complex.I := by
    have h1 : (⟨v 1, hv_cl 1 ⟨zero_le_one, le_rfl⟩⟩ : closedBall (0 : ℂ) 1) =
        E.symm ⟨(R : ℂ) * Complex.I, WangWu.mem_closure_jordanIn hJW_out hRi_bd⟩ := by
      apply Subtype.ext; rw [hv.2.2.2]
    rw [h1, E.apply_symm_apply]
  have hα_cont : ContinuousOn α (Icc 0 1) := by
    have hsp : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hsp]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (ha_cont.comp (by fun_prop : Continuous fun τ : ℝ => 2 * T * τ).continuousOn
        fun τ hτ => ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩).congr fun τ hτ => by simp [α, hτ.2]
    · rw [continuousOn_iff_continuous_restrict]
      have hvc : Continuous (fun τ : Icc (1 / 2 : ℝ) 1 =>
          (E ⟨v (2 * τ.1 - 1), hv_cl (2 * τ.1 - 1) ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩⟩ : ℂ)) :=
        continuous_subtype_val.comp (E.continuous.comp
          (((hv.1.comp (by fun_prop : Continuous fun τ : ℝ => 2 * τ - 1).continuousOn
            fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).domRestrict).subtype_mk _))
      exact hvc.congr fun τ => by
        dsimp only [Function.restrict, α]
        split_ifs with h1 h2
        · have hτ' : τ.1 = 1 / 2 := le_antisymm h1 τ.2.1
          rw [hτ', show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, show 2 * T * (1 / 2) = T by ring, hE_v0]
        · rfl
        · exact absurd τ.2.2 h2
  have hα_inj : InjOn α (Icc 0 1) := fun τ₁ hτ₁ τ₂ hτ₂ he => by
    dsimp only [α] at he
    split_ifs at he with h1 h2 h3 h4
    · have := ha_gate.2.2.1 ⟨by nlinarith [hτ₁.1], by nlinarith [h1]⟩
        ⟨by nlinarith [hτ₂.1], by nlinarith [h2]⟩ he
      nlinarith [hT0]
    · exfalso
      rcases eq_or_lt_of_le hτ₂.2 with hτ2_1 | hτ2_lt
      · subst hτ2_1; rw [show 2 * (1 : ℝ) - 1 = 1 by ring, hE_v1] at he
        have := ha_ball (2 * T * τ₁) ⟨by nlinarith [hτ₁.1], by nlinarith [h1]⟩
        rw [he, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hR.le] at this
        exact lt_irrefl R this
      · exact (hv_Wout (2 * τ₂ - 1) ⟨by linarith [not_le.1 h2], by linarith⟩).2
          ⟨2 * T * τ₁, ⟨by nlinarith [hτ₁.1], by nlinarith [h1]⟩, he⟩
    · exact absurd hτ₂.2 h3
    · exfalso
      rcases eq_or_lt_of_le hτ₁.2 with hτ1_1 | hτ1_lt
      · subst hτ1_1; rw [show 2 * (1 : ℝ) - 1 = 1 by ring, hE_v1] at he
        have := ha_ball (2 * T * τ₂) ⟨by nlinarith [hτ₂.1], by nlinarith [h3]⟩
        rw [← he, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hR.le] at this
        exact lt_irrefl R this
      · exact (hv_Wout (2 * τ₁ - 1) ⟨by linarith [not_le.1 h1], by linarith⟩).2
          ⟨2 * T * τ₂, ⟨by nlinarith [hτ₂.1], by nlinarith [h3]⟩, he.symm⟩
    · have hEq := hv.2.1 ⟨by linarith [not_le.1 h1], by linarith⟩ ⟨by linarith [not_le.1 h3], by linarith⟩
        (congrArg Subtype.val (E.injective (Subtype.ext he)))
      linarith
    · exact absurd hτ₂.2 h4
    · exact absurd hτ₁.2 h2
    · exact absurd hτ₁.2 h2
    · exact absurd hτ₁.2 h2
  have hα_arc : IsArcFrom α 0 ((R : ℂ) * Complex.I) :=
    ⟨hα_cont, hα_inj, by simp [α, ha0], by
      simp only [α, dif_neg (show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num), dif_pos le_rfl, show 2 * (1 : ℝ) - 1 = 1 by ring]
      exact hE_v1⟩
  refine ⟨α, hα_arc, ?_, ?_, ?_⟩
  · -- `arcInt α ⊆ ball 0 R ∩ H`
    rintro _ ⟨τ, hτ, rfl⟩
    dsimp only [α]
    split_ifs with h1 h2
    · exact ⟨mem_ball_zero_iff.2 (ha_ball _ ⟨by nlinarith [hτ.1], by nlinarith [h1]⟩),
        ha_gate.2.2.2 ⟨by nlinarith [hτ.1], by nlinarith [h1]⟩⟩
    · exact (hsplit_W.symm ▸ Or.inr (hv_Wout (2 * τ - 1) ⟨by linarith [not_le.1 h1], by linarith [hτ.2]⟩).1).1
    · exact absurd hτ.2.le h2
  · -- `∀ u ∈ Icc 0 T, α (u / (2 * T)) = a.pos u`
    intro u hu
    have hle : u / (2 * T) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by nlinarith [hu.2])
    simp [α, hle, mul_div_cancel₀ _ (by positivity : (2 * T) ≠ 0)]
  · -- `Disjoint (b.pos '' Ico 0 t) (arc α)`
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v', hv', rfl⟩ ⟨τ, hτ, he⟩
    dsimp only [α] at he
    split_ifs at he with h1 h2
    · rcases eq_or_lt_of_le hv'.1 with rfl | hv0
      · rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
        · simp only [mul_zero, ha0] at he; exact hb0_ne he.symm
        · have := ha_gate.2.2.2 ⟨by nlinarith, by nlinarith [h1]⟩
          rw [he, hb0_eq] at this; simp [H] at this
      · rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
        · simp only [mul_zero, ha0] at he
          have := hb_gate.2.2.2 ⟨hv0, hv'.2.le⟩
          rw [← he] at this; simp [H] at this
        · exact Set.disjoint_left.1 hfa.2.2.2.2.2
            ⟨v', ⟨⟨hv0, hv'.2.trans hb_gate.2.1⟩, hv'.2⟩, rfl⟩
            ⟨2 * T * τ, ⟨⟨by nlinarith, by nlinarith [h1, ha_gate.2.1]⟩, by nlinarith [h1]⟩, he⟩
    · rcases eq_or_lt_of_le hτ.2 with hτ1 | hτlt
      · subst hτ1; rw [show 2 * (1 : ℝ) - 1 = 1 by ring, hE_v1] at he
        have := hb_ball v' ⟨hv'.1, hv'.2.le⟩
        rw [← he, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hR.le] at this
        exact lt_irrefl R this
      · have hW := (hv_Wout (2 * τ - 1) ⟨by linarith [not_le.1 h1], by linarith⟩).1
        rw [he] at hW
        exact (hsplit_W.symm ▸ Or.inr hW).2 (hcArc_img.symm ▸ Or.inr ⟨v', ⟨hv'.1, hv'.2.le⟩, rfl⟩)
    · exact absurd hτ.2 h2

/-! ## Section 4: Putting Sections 1–3 together for `signed_of_gateArc_outer` -/

/-- **Complete half-plane straightening & zero-turn signed gap**:
Whenever `a = boundaryPassage k α c₁`, `b = boundaryPassage k β c₂` satisfy `a.gateArc T`,
`b.gateArc t`, `a.firstAt b T s t`, real starts with `0 < e.sign * ((b.pos 0).re - (a.pos 0).re)`,
and `a((s, T])` enters the unbounded component of `H \ (a([0, s]) ∪ b([0, t]))`,
there exists a normalized global half-plane straightener `(F, L)` (fixing `ℝ` after shifting by `-x₀`,
preserving `H`, mapping `a([0, T])` onto `i * [0, R/2]` and `b([0, t))` into `{e.sign * w.re > 0}`),
AND **`a.signed b k s t e (b.offset - a.offset)`** holds! -/
theorem exists_halfplane_straight_and_signed {k α β : ℝ} {c₁ c₂ : Curve} {T s t : ℝ} {e : Side}
    (hfa : (boundaryPassage k α c₁).firstAt (boundaryPassage k β c₂) T s t)
    (ha_gate : (boundaryPassage k α c₁).gateArc T)
    (hb_gate : (boundaryPassage k β c₂).gateArc t)
    (ha_arg_spec : liftedSecants (Ico 0 1) (boundaryPassage k α c₁).pos (boundaryPassage k α c₁).arg ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, (boundaryPassage k α c₁).arg 0 u = ((boundaryPassage k α c₁).pos u - (boundaryPassage k α c₁).pos 0).arg)
    (hb_arg_spec : liftedSecants (Ico 0 1) (boundaryPassage k β c₂).pos (boundaryPassage k β c₂).arg ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, (boundaryPassage k β c₂).arg 0 v = ((boundaryPassage k β c₂).pos v - (boundaryPassage k β c₂).pos 0).arg)
    (ha_cont : ContinuousOn (boundaryPassage k α c₁).pos (Icc 0 T))
    (hb_cont : ContinuousOn (boundaryPassage k β c₂).pos (Icc 0 t))
    (ha0_real : ((boundaryPassage k α c₁).pos 0).im = 0)
    (hb0_real : ((boundaryPassage k β c₂).pos 0).im = 0)
    (hxy : 0 < e.sign * (((boundaryPassage k β c₂).pos 0).re - ((boundaryPassage k α c₁).pos 0).re))
    (houter : ∀ u ∈ Ioc s T, (boundaryPassage k α c₁).pos u ∈
      unboundedPart (H \ ((boundaryPassage k α c₁).pos '' Icc 0 s ∪ (boundaryPassage k β c₂).pos '' Icc 0 t))) :
    let a := boundaryPassage k α c₁
    let b := boundaryPassage k β c₂
    ∃ (R : ℝ) (F : ℂ ≃ₜ ℂ) (L : ℂ → ℂ → ℝ),
      0 < R ∧ PairLift univ F L ∧
      (∀ x : ℝ, (F x).im = 0) ∧ StrictMono (fun x : ℝ => (F x).re) ∧
      MapsTo F H H ∧ (∀ x y : ℝ, x < y → L x y = 0) ∧
      (∀ z, R ≤ ‖z - a.pos 0‖ → F z = z - a.pos 0) ∧
      (∀ u ∈ Icc 0 T, F (a.pos u) = ((R * (u / (2 * T)) : ℝ) : ℂ) * Complex.I) ∧
      (∀ v ∈ Ico 0 t, 0 < e.sign * (F (b.pos v)).re) ∧
      a.signed b k s t e (b.offset - a.offset) := by
  intro a b
  let x₀ : ℝ := (a.pos 0).re
  have ha0_eq : a.pos 0 = (x₀ : ℂ) := Complex.ext rfl (by simp [ha0_real, x₀])
  -- Shift both passages by `-x₀` so `a'.pos 0 = 0`!
  let sh : ℂ ≃ₜ ℂ := Homeomorph.addRight (-((x₀ : ℝ) : ℂ))
  have hsh_apply : ∀ z : ℂ, sh z = z - (x₀ : ℂ) := fun z => sub_eq_add_neg z (x₀ : ℂ) |>.symm
  have hsh_H : ∀ z : ℂ, sh z ∈ H ↔ z ∈ H := fun z => by simp [sh, H]
  let a' : Passage := ⟨a.I, fun u => sh (a.pos u), a.arg, a.offset⟩
  let b' : Passage := ⟨b.I, fun v => sh (b.pos v), b.arg, b.offset⟩
  have hfa' : a'.firstAt b' T s t := by
    refine ⟨hfa.1, hfa.2.1, ?_, ?_, ?_, ?_⟩
    · obtain ⟨⟨d, hd, hI, hca, hia, hsec⟩, hrest⟩ := hfa.2.2.1
      refine ⟨⟨d, hd, hI, sh.continuous.comp_continuousOn hca,
        fun u₁ hu₁ u₂ hu₂ he => hia hu₁ hu₂ (sh.injective he),
        ⟨hsec.1, fun p hp => by simpa [a', sh] using hsec.2 p hp⟩⟩, ?_⟩
      exact hrest
    · obtain ⟨⟨d, hd, hI, hcb, hib, hsec⟩, hrest⟩ := hfa.2.2.2.1
      refine ⟨⟨d, hd, hI, sh.continuous.comp_continuousOn hcb,
        fun v₁ hv₁ v₂ hv₂ he => hib hv₁ hv₂ (sh.injective he),
        ⟨hsec.1, fun p hp => by simpa [b', sh] using hsec.2 p hp⟩⟩, ?_⟩
      exact hrest
    · exact congrArg sh hfa.2.2.2.2.1
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ ⟨u, hu, he⟩
      exact Set.disjoint_left.1 hfa.2.2.2.2.2 ⟨v, hv, rfl⟩ ⟨u, hu, sh.injective he⟩
  have ha_gate' : a'.gateArc T :=
    ⟨ha_gate.1, ha_gate.2.1, fun u₁ hu₁ u₂ hu₂ he => ha_gate.2.2.1 hu₁ hu₂ (sh.injective he),
     fun u hu => (hsh_H _).2 (ha_gate.2.2.2 hu)⟩
  have hb_gate' : b'.gateArc t :=
    ⟨hb_gate.1, hb_gate.2.1, fun v₁ hv₁ v₂ hv₂ he => hb_gate.2.2.1 hv₁ hv₂ (sh.injective he),
     fun v hv => (hsh_H _).2 (hb_gate.2.2.2 hv)⟩
  -- Pick `R > max(‖a'‖, ‖b'‖) + 2`!
  obtain ⟨Ma, hMa⟩ := (isCompact_Icc.image_of_continuousOn (sh.continuous.comp_continuousOn ha_cont)).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨Mb, hMb⟩ := (isCompact_Icc.image_of_continuousOn (sh.continuous.comp_continuousOn hb_cont)).isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max (max Ma Mb) 0 + 2
  have hR : 0 < R := by linarith [le_max_right (max Ma Mb) 0]
  have ha'_ball : ∀ u ∈ Icc 0 T, ‖a'.pos u‖ < R := fun u hu => by
    have := mem_closedBall_zero_iff.1 (hMa ⟨u, hu, rfl⟩)
    linarith [le_max_left Ma Mb, le_max_left (max Ma Mb) 0]
  have hb'_ball : ∀ v ∈ Icc 0 t, ‖b'.pos v‖ < R := fun v hv => by
    have := mem_closedBall_zero_iff.1 (hMb ⟨v, hv, rfl⟩)
    linarith [le_max_right Ma Mb, le_max_left (max Ma Mb) 0]
  have houter' : ∀ u ∈ Ioc s T, a'.pos u ∈ unboundedPart (H \ (a'.pos '' Icc 0 s ∪ b'.pos '' Icc 0 t)) := by
    intro u hu
    have h1 := houter u hu
    have hSh_eq : H \ (a'.pos '' Icc 0 s ∪ b'.pos '' Icc 0 t) =
        sh '' (H \ (a.pos '' Icc 0 s ∪ b.pos '' Icc 0 t)) := by
      ext z; constructor
      · rintro ⟨hzH, hzc⟩
        refine ⟨sh.symm z, ⟨?_, ?_⟩, sh.apply_symm_apply z⟩
        · simpa [sh, H] using hzH
        · rintro (⟨r, hr, he⟩ | ⟨v, hv, he⟩)
          · exact hzc (Or.inl ⟨r, hr, by change sh (a.pos r) = z; rw [he, sh.apply_symm_apply]⟩)
          · exact hzc (Or.inr ⟨v, hv, by change sh (b.pos v) = z; rw [he, sh.apply_symm_apply]⟩)
      · rintro ⟨w, ⟨hwH, hwc⟩, rfl⟩
        refine ⟨(hsh_H w).2 hwH, ?_⟩
        rintro (⟨r, hr, he⟩ | ⟨v, hv, he⟩)
        · exact hwc (Or.inl ⟨r, hr, sh.injective he⟩)
        · exact hwc (Or.inr ⟨v, hv, sh.injective he⟩)
    rw [hSh_eq]
    refine ⟨⟨a.pos u, h1.1, rfl⟩, fun hbdd => h1.2 ?_⟩
    have hcc := sh.image_connectedComponentIn h1.1
    rw [hcc] at hbdd
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℂ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨M + ‖(x₀ : ℂ)‖, fun w hw => ?_⟩
    have hle := mem_closedBall_zero_iff.1 (hM ⟨w, hw, rfl⟩)
    rw [hsh_apply] at hle
    rw [mem_closedBall_zero_iff]
    linarith [norm_sub_norm_le w (x₀ : ℂ)]
  have hb'0_ne : b'.pos 0 ≠ 0 := fun h => by
    have hre := congrArg Complex.re h
    simp [b', sh, x₀] at hre
    rw [sub_eq_zero.2 hre] at hxy; simp at hxy
  obtain ⟨α_arc, hα_arc, hα_in, hα_a, hα_disj⟩ := extend_gateArc_in_halfDisk
    ha_gate' hb_gate' hfa' (sh.continuous.comp_continuousOn ha_cont) (sh.continuous.comp_continuousOn hb_cont)
    (by simp [a', sh, ha0_eq]) (by simp [b', sh, hb0_real]) hb'0_ne hR ha'_ball hb'_ball houter'
  obtain ⟨F₁, hF₁_out, hF₁_H, hF₁_α, hF₁_side⟩ := exists_halfDisk_straightener hR hα_arc hα_in
  let F : ℂ ≃ₜ ℂ := sh.trans F₁
  have hF_id_out : ∀ z, R ≤ ‖z - a.pos 0‖ → F z = z - a.pos 0 := fun z hz => by
    change F₁ (sh z) = z - a.pos 0
    rw [hsh_apply, ha0_eq]
    exact hF₁_out (z - (x₀ : ℂ)) fun h => not_lt.2 (by rwa [ha0_eq] at hz) (mem_ball_zero_iff.1 h.1)
  have hF_R : ∀ x : ℝ, (F x).im = 0 := fun x => by
    change (F₁ (sh (x : ℂ))).im = 0
    rw [hF₁_out (sh (x : ℂ)) (fun h => by simp [sh, H] at h)]
    simp [sh]
  have hF_Rmono : StrictMono (fun x : ℝ => (F x).re) := fun x₁ x₂ hlt => by
    change (F₁ (sh (x₁ : ℂ))).re < (F₁ (sh (x₂ : ℂ))).re
    rw [hF₁_out (sh (x₁ : ℂ)) (fun h => by simp [sh, H] at h),
      hF₁_out (sh (x₂ : ℂ)) (fun h => by simp [sh, H] at h)]
    simp [sh]; linarith
  have hF_H : MapsTo F H H := fun z hz => hF₁_H ((hsh_H z).2 hz)
  -- `PairLift` for `F`: `F₁` is `id` outside `ball 0 R`, so `F = sh.trans F₁` is `AsympLinear F 1`!
  obtain ⟨L₁, hL₁⟩ := pairLift_of_asympLinear (c := 1) (by
    have h1 : AsympLinear F₁ 1 := by
      refine ⟨one_ne_zero, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (max R 1)] with z hz
      have hR' : R ≤ ‖z‖ := (le_max_left R 1).trans hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hz))
      rw [hF₁_out z (fun h => not_lt.2 hR' (mem_ball_zero_iff.1 h.1)), div_self hz0]
    simpa using asympLinear_comp (asympLinear_addRight (-((x₀ : ℝ) : ℂ))) h1)
  obtain ⟨L, hPL, hLreal⟩ := pairLift_normalize_real_axis hL₁ hF_R hF_Rmono
  have hFa_eq : ∀ u ∈ Icc 0 T, F (a.pos u) = ((R * (u / (2 * T)) : ℝ) : ℂ) * Complex.I := fun u hu => by
    have hT0 : 0 < T := ha_gate.1
    have hu_mem : u / (2 * T) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hu.1 (by positivity), (div_le_iff₀ (by positivity)).2 (by nlinarith [hu.2])⟩
    change F₁ (a'.pos u) = _
    rw [← hα_a u hu]; exact hF₁_α _ hu_mem
  have hFb_quad : ∀ v ∈ Ico 0 t, 0 < e.sign * (F (b.pos v)).re := by
    let S : Set ℂ := b'.pos '' Ico 0 t
    have hS_conn : IsPreconnected S :=
      (isConnected_Ico hb_gate.1).isPreconnected.image b'.pos
        ((sh.continuous.comp_continuousOn hb_cont).mono Ico_subset_Icc_self)
    have hS_sub : S ⊆ closure (ball 0 R ∩ H) \ arc α_arc := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨?_, Set.disjoint_left.1 hα_disj ⟨v, hv, rfl⟩⟩
      rcases eq_or_lt_of_le hv.1 with rfl | hv0
      · -- `b'.pos 0 ∈ (-R, R) ⊆ closure (ball 0 R ∩ H)`!
        have hb'0 : b'.pos 0 = (((b.pos 0).re - x₀ : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [b', sh, hb0_real, x₀]
        have hnorm := hb'_ball 0 ⟨le_rfl, hb_gate.1.le⟩
        rw [Metric.mem_closure_iff]; intro ε hε
        let δ := min (ε / 2) ((R - ‖b'.pos 0‖) / 2)
        refine ⟨b'.pos 0 + (δ : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff]
          calc ‖b'.pos 0 + (δ : ℂ) * Complex.I‖ ≤ ‖b'.pos 0‖ + ‖(δ : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = ‖b'.pos 0‖ + δ := by rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_of_nonneg (by positivity : 0 ≤ δ)]
            _ < R := by linarith [min_le_right (ε / 2) ((R - ‖b'.pos 0‖) / 2)]
        · simp [H, hb'0]; positivity
        · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg (by positivity : 0 ≤ δ)]
          exact (min_le_left _ _).trans_lt (half_lt_self hε)
      · exact subset_closure ⟨mem_ball_zero_iff.2 (hb'_ball v ⟨hv.1, hv.2.le⟩), hb_gate'.2.2.2 ⟨hv0, hv.2.le⟩⟩
    have hy₀_mem : ∃ y₀ ∈ Ioo (-R) R, 0 < e.sign * y₀ ∧ (y₀ : ℂ) ∈ S := by
      let y₀ : ℝ := (b.pos 0).re - x₀
      have hb'0 : b'.pos 0 = (y₀ : ℂ) := by apply Complex.ext <;> simp [b', sh, hb0_real, y₀, x₀]
      have habs : |y₀| < R := by
        have := hb'_ball 0 ⟨le_rfl, hb_gate.1.le⟩
        rwa [hb'0, Complex.norm_real, Real.norm_eq_abs] at this
      exact ⟨y₀, abs_lt.1 habs, hxy, ⟨0, ⟨le_rfl, hb_gate.1⟩, hb'0⟩⟩
    intro v hv
    exact hF₁_side e S hS_conn hS_sub hy₀_mem (b'.pos v) ⟨v, hv, rfl⟩
  have hsig : a.signed b k s t e (b.offset - a.offset) :=
    signed_of_halfplane_straight hfa ha_gate hb_gate ha_arg_spec hb_arg_spec ha_cont hb_cont
      ha0_real hb0_real hPL hF_R hF_Rmono hF_H hLreal
      (fun u hu => by rw [hFa_eq u hu]; simp)
      (fun u₁ hu₁ u₂ hu₂ hlt => by
        rw [hFa_eq u₁ hu₁, hFa_eq u₂ hu₂]; simp only [Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
        have hT0 : 0 < T := ha_gate.1
        nlinarith [div_lt_div_of_pos_right hlt (by positivity : 0 < 2 * T)])
      hFb_quad
  exact ⟨R, F, L, hR, hPL, hF_R, hF_Rmono, hF_H, hLreal, hF_id_out, hFa_eq, hFb_quad, hsig⟩

/-! ## Section 5: `CrossesFromRightAt` → `hclosed_opp` via `exists_firstContactChart` & `Supp9B` -/

/-- Any two `IsActiveChart`s of an open domain `D` centered at `p` (where the second has a
continuous inverse `ψ₀` on `ℍ̄` with `ψ₀ 0 = p`, `‖ψ₀ w - w‖ ≤ M`, and `ψ₀ '' H = D`)
differ by a positive real scaling `φ z = c * φ₀ z` (`c > 0`). -/
theorem activeChart_eq_pos_mul {D : Set ℂ} {p : ℂ} {φ φ₀ ψ₀ : ℂ → ℂ}
    (hφ : IsActiveChart D p φ) (hφ₀ : IsActiveChart D p φ₀)
    (hψ₀_bij : BijOn ψ₀ H D) (hψ₀_hol : DifferentiableOn ℂ ψ₀ H)
    (hψ₀_cont : ContinuousOn ψ₀ QuantumZipper.Hbar)
    (hψ₀_0 : ψ₀ 0 = p) (hψ₀_φ₀ : ∀ z ∈ D, ψ₀ (φ₀ z) = z)
    {M : ℝ} (hψ₀_bdd : ∀ w ∈ QuantumZipper.Hbar, ‖ψ₀ w - w‖ ≤ M) :
    ∃ c : ℝ, 0 < c ∧ EqOn φ (fun z => (c : ℂ) * φ₀ z) D := by
  let f : ℂ → ℂ := φ ∘ ψ₀
  have hf_bij : BijOn f H H := hφ.1.comp hψ₀_bij
  have hf_hol : DifferentiableOn ℂ f H := hφ.2.1.comp hψ₀_hol hψ₀_bij.mapsTo
  obtain ⟨a, b, c, d, hdet, hEq⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H hf_hol hf_bij
  -- `f (i * t) → 0` as `t → 0⁺`!
  have hf_zero : Tendsto (fun t : ℝ => f ((t : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    have hψ_lim : Tendsto (fun t : ℝ => ψ₀ ((t : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝[D] p) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc0 : ContinuousWithinAt ψ₀ QuantumZipper.Hbar 0 :=
          hψ₀_cont 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
        have harg : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[QuantumZipper.Hbar] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa using ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * Complex.I).tendsto 0).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            show (0 : ℝ) ≤ ((t : ℂ) * Complex.I).im; simp [le_of_lt ht]
        exact hψ₀_0 ▸ hc0.tendsto.comp harg
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hψ₀_bij.mapsTo (show (0 : ℝ) < ((t : ℂ) * Complex.I).im by simpa using ht)
    exact hφ.2.2.1.comp hψ_lim
  -- `f (i * t) → ∞` as `t → +∞`!
  have hf_inf : Tendsto (fun t : ℝ => f ((t : ℂ) * Complex.I)) atTop (cobounded ℂ) := by
    have hψ_inf : Tendsto (fun t : ℝ => ψ₀ ((t : ℂ) * Complex.I)) atTop (cobounded ℂ ⊓ 𝓟 D) := by
      rw [tendsto_inf, tendsto_principal, ← tendsto_norm_atTop_iff_cobounded]
      refine ⟨?_, ?_⟩
      · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-M) tendsto_id)
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        have hw : (t : ℂ) * Complex.I ∈ QuantumZipper.Hbar := by
          show (0 : ℝ) ≤ ((t : ℂ) * Complex.I).im; simp [ht.le]
        have h1 := hψ₀_bdd _ hw
        have h2 := norm_sub_norm_le ((t : ℂ) * Complex.I) (ψ₀ ((t : ℂ) * Complex.I))
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg ht.le, norm_sub_rev] at h2 h1
        linarith
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        exact hψ₀_bij.mapsTo (show (0 : ℝ) < ((t : ℂ) * Complex.I).im by simpa using ht)
    exact hφ.2.2.2.comp hψ_inf
  -- Deduce `b = 0` and `c = 0` from `hf_zero` and `hf_inf`!
  have hd_ne : d ≠ 0 := by
    intro hd0; subst hd0
    have hbc : b * c < 0 := by linarith
    have hb0 : b ≠ 0 := fun h => by rw [h, zero_mul] at hbc; exact lt_irrefl 0 hbc
    have hc0 : c ≠ 0 := fun h => by rw [h, mul_zero] at hbc; exact lt_irrefl 0 hbc
    -- For `t > 0`, `‖f (i * t)‖ = ‖(a i t + b) / (c i t)‖ → ∞` as `t → 0⁺`, contradicting `hf_zero`!
    have hnorm_lim : Tendsto (fun t : ℝ => ‖f ((t : ℂ) * Complex.I)‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using hf_zero.norm
    have hlt1 := hnorm_lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhdsWithin_iff.1 hlt1
    let t := min (δ / 2) (|b| / (2 * (|a| + |c| + 1)))
    have ht0 : 0 < t := lt_min (half_pos hδ) (div_pos (abs_pos.2 hb0) (by positivity))
    have ht_lt : ‖f ((t : ℂ) * Complex.I)‖ < 1 :=
      hδ_spec (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)) ht0
    have hfeq := hEq (show (0 : ℝ) < ((t : ℂ) * Complex.I).im by simpa using ht0)
    rw [hfeq] at ht_lt
    simp only [QuantumZipper.CA.realMobius, Complex.ofReal_zero, add_zero] at ht_lt
    have hden_pos : 0 < ‖((c : ℂ) * ((t : ℂ) * Complex.I))‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_of_nonneg ht0.le]; positivity
    rw [norm_div, div_lt_one hden_pos] at ht_lt
    have hnum_ge : |b| - |a| * t ≤ ‖(a : ℂ) * ((t : ℂ) * Complex.I) + (b : ℂ)‖ := by
      have h1 := norm_sub_norm_le (b : ℂ) (-((a : ℂ) * ((t : ℂ) * Complex.I)))
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_of_nonneg ht0.le] at h1
      exact h1
    have hden_eq : ‖(c : ℂ) * ((t : ℂ) * Complex.I)‖ = |c| * t := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_of_nonneg ht0.le]
    rw [hden_eq] at ht_lt
    have ht_le : t ≤ |b| / (2 * (|a| + |c| + 1)) := min_le_right _ _
    have hmul : (|a| + |c|) * t ≤ |b| / 2 := by
      have hpos : 0 < |a| + |c| + 1 := by positivity
      calc (|a| + |c|) * t ≤ (|a| + |c| + 1) * (|b| / (2 * (|a| + |c| + 1))) := by
            nlinarith [abs_nonneg a, abs_nonneg c]
        _ = |b| / 2 := by field_simp [hpos.ne']
    linarith [abs_pos.2 hb0]
  have hb0 : b = 0 := by
    have hlim : Tendsto (fun t : ℝ => f ((t : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (((b / d : ℝ) : ℂ))) := by
      have hmob : Tendsto (fun t : ℝ => QuantumZipper.CA.realMobius a b c d ((t : ℂ) * Complex.I))
          (𝓝[>] 0) (𝓝 (((b / d : ℝ) : ℂ))) := by
        have h1 : Tendsto (fun t : ℝ => ((a : ℂ) * ((t : ℂ) * Complex.I) + (b : ℂ)) /
            ((c : ℂ) * ((t : ℂ) * Complex.I) + (d : ℂ))) (𝓝 0) (𝓝 (((a : ℂ) * (0 * Complex.I) + (b : ℂ)) /
            ((c : ℂ) * (0 * Complex.I) + (d : ℂ)))) := by
          refine Tendsto.div ?_ ?_ (by simp [hd_ne])
          · exact ((by fun_prop : Continuous fun t : ℝ => (a : ℂ) * ((t : ℂ) * Complex.I) + (b : ℂ)).tendsto 0)
          · exact ((by fun_prop : Continuous fun t : ℝ => (c : ℂ) * ((t : ℂ) * Complex.I) + (d : ℂ)).tendsto 0)
        simpa [QuantumZipper.CA.realMobius, Complex.ofReal_div] using h1.mono_left nhdsWithin_le_nhds
      refine hmob.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hEq (show (0 : ℝ) < ((t : ℂ) * Complex.I).im by simpa using ht)).symm
    have heq0 := tendsto_nhds_unique hf_zero hlim
    have hdiv0 : b / d = 0 := by
      have := Complex.ofReal_injective heq0.symm; exact this
    exact (div_eq_zero_iff.1 hdiv0).resolve_right hd_ne
  have hc0 : c = 0 := by
    by_contra hcn
    -- As `t → +∞`, `realMobius a 0 c d (i * t) = (a + 0) / (c + d / (i * t)) → a / c`, contradicting `hf_inf`!
    have hlim : Tendsto (fun t : ℝ => f ((t : ℂ) * Complex.I)) atTop (𝓝 (((a / c : ℝ) : ℂ))) := by
      have hdiv : Tendsto (fun t : ℝ => (d : ℂ) / ((t : ℂ) * Complex.I)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 : Tendsto (fun t : ℝ => |d| * t⁻¹) atTop (𝓝 (|d| * 0)) :=
          tendsto_inv_atTop_zero.const_mul |d|
        rw [mul_zero] at h1
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_of_nonneg ht.le, div_eq_mul_inv]
      have hmob : Tendsto (fun t : ℝ => (a : ℂ) / ((c : ℂ) + (d : ℂ) / ((t : ℂ) * Complex.I)))
          atTop (𝓝 ((a : ℂ) / ((c : ℂ) + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add hdiv) (by simp [hcn])
      rw [add_zero, ← Complex.ofReal_div] at hmob
      refine hmob.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      rw [hEq (show (0 : ℝ) < ((t : ℂ) * Complex.I).im by simpa using ht)]
      simp only [QuantumZipper.CA.realMobius, hb0, Complex.ofReal_zero, add_zero]
      have htI : (t : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') Complex.I_ne_zero
      field_simp [htI]
    have hbdd := (tendsto_norm_atTop_iff_cobounded.2 hf_inf).eventually (Filter.eventually_gt_atTop (|a / c| + 1))
    have hnear := hlim.norm.eventually (Metric.ball_mem_nhds ‖((a / c : ℝ) : ℂ)‖ one_pos)
    obtain ⟨t, ht1, ht2⟩ := (hbdd.and hnear).exists
    rw [Metric.mem_ball, Real.dist_eq, Complex.norm_real, Real.norm_eq_abs] at ht2
    linarith [(abs_lt.1 ht2).2]
  subst hb0 hc0
  have had : 0 < a * d := by linarith
  have hpos : 0 < a / d := div_pos_iff.2 (mul_pos_iff.1 had)
  refine ⟨a / d, hpos, fun z hz => ?_⟩
  have hw : φ₀ z ∈ H := hφ₀.1.mapsTo hz
  have h1 := hEq hw
  change φ (ψ₀ (φ₀ z)) = _ at h1
  rw [hψ₀_φ₀ z hz] at h1
  rw [h1]
  simp only [QuantumZipper.CA.realMobius, Complex.ofReal_zero, zero_mul, zero_add, add_zero, Complex.ofReal_div]
  ring

/-- **Crossing opposite-side theorem**:
Given `CrossesFromRightAt` at a first contact `(s₀, t₀) = (toCap s, toCap t)` together with the
normalized half-plane straightener `(F, L)` from `exists_halfplane_straight_and_signed`,
the rotated flattening `F₀(z) = -i * (F z - F (a.pos s))` satisfies `F₀.straight a s` AND
**`∀ᶠ q in 𝓝[>] t, 0 ≤ F₀.height e.opp b q`** — the exact `hclosed_opp` hypothesis of
/-- Core version of `closed_opp_of_crossesFromRightAt` requiring only the position/injectivity
fields of `firstAt` (not `a.arg` or `b.arg`), so it applies directly to both full and
`Curve.part 0 τ`-truncated flow lines (even when `ζ₁ < ⊤` or `ζ₂ < ⊤`). -/
theorem closed_opp_of_crossesFromRightAt_core {k α β : ℝ} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    (hreg₁ : N5_2.Regular η₁ ζ₁) (hreg₂ : N5_2.Regular η₂ ζ₂)
    (hi₁ : InjOn η₁ {u | (u : ℝ≥0∞) ≤ ζ₁}) (hi₂ : InjOn η₂ {u | (u : ℝ≥0∞) ≤ ζ₂})
    (hpos₁ : 0 < ζ₁) (hpos₂ : 0 < ζ₂)
    (hHbar₁ : ∀ u : ℝ≥0, (u : ℝ≥0∞) < ζ₁ → 0 ≤ (η₁ u).im)
    (hHbar₂ : ∀ v : ℝ≥0, (v : ℝ≥0∞) < ζ₂ → 0 ≤ (η₂ v).im)
    {T s t : ℝ} {e : Side}
    (ha_gate : (boundaryPassage k α (completedTrace η₁ ζ₁)).gateArc T)
    (hb_gate : (boundaryPassage k β (completedTrace η₂ ζ₂)).gateArc t)
    (hs0 : 0 < s) (hsT : s < T)
    (hpos_eq : (boundaryPassage k α (completedTrace η₁ ζ₁)).pos s =
      (boundaryPassage k β (completedTrace η₂ ζ₂)).pos t)
    {db : ℝ} (hdb : 0 < db)
    (hb_cb : ContinuousOn (boundaryPassage k β (completedTrace η₂ ζ₂)).pos (Icc (t - db) (t + db)))
    (hb_inj : InjOn (boundaryPassage k β (completedTrace η₂ ζ₂)).pos (Icc (t - db) (t + db)))
    (ha0_real : ((boundaryPassage k α (completedTrace η₁ ζ₁)).pos 0).im = 0)
    (hb0_real : ((boundaryPassage k β (completedTrace η₂ ζ₂)).pos 0).im = 0)
    (hxy : 0 < e.sign * (((boundaryPassage k β (completedTrace η₂ ζ₂)).pos 0).re -
        ((boundaryPassage k α (completedTrace η₁ ζ₁)).pos 0).re))
    -- Crossing input (in the appropriate order for `e = .right` vs `e = .left`):
    (hcross : match e with
      | .right => CrossesFromRightAt η₂ ζ₂
          (capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) t) η₁ ζ₁
          (capOfRun η₁ ζ₁ (N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁) s)
      | .left => CrossesFromRightAt η₁ ζ₁
          (capOfRun η₁ ζ₁ (N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁) s) η₂ ζ₂
          (capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) t))
    -- Normalized half-plane straightener `(F, L)` from Section 4:
    {R : ℝ} {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ}
    (hR : 0 < R) (hPL : PairLift univ F L)
    (hF_R : ∀ x : ℝ, (F x).im = 0) (hF_Rmono : StrictMono (fun x : ℝ => (F x).re))
    (hF_H : MapsTo F H H) (hF_id_out : ∀ z, R ≤ ‖z - (boundaryPassage k α (completedTrace η₁ ζ₁)).pos 0‖ →
      F z = z - (boundaryPassage k α (completedTrace η₁ ζ₁)).pos 0)
    (hFa_eq : ∀ u ∈ Icc 0 T, F ((boundaryPassage k α (completedTrace η₁ ζ₁)).pos u) =
      ((R * (u / (2 * T)) : ℝ) : ℂ) * Complex.I)
    (hFb_quad : ∀ v ∈ Ico 0 t, 0 < e.sign * (F ((boundaryPassage k β (completedTrace η₂ ζ₂)).pos v)).re) :
    let a := boundaryPassage k α (completedTrace η₁ ζ₁)
    let b := boundaryPassage k β (completedTrace η₂ ζ₂)
    ∃ F₀ : Flattening, F₀.straight a s ∧ ∀ᶠ q in 𝓝[>] t, 0 ≤ F₀.height e.opp b q := by
  intro a b
  have hL₁ := N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁
  have hL₂ := N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂
  have hT0 : 0 < T := hs0.trans hsT
  have ht0 : 0 < t := hb_gate.1
  have ht1 : t < 1 := hb_gate.2.1
  have hs1 : s < 1 := hsT.trans ha_gate.2.1
  have hT1 : T < 1 := ha_gate.2.1
  let s₀ : ℝ≥0 := capOfRun η₁ ζ₁ hL₁ s
  let t₀ : ℝ≥0 := capOfRun η₂ ζ₂ hL₂ t
  have hsζ : (s₀ : ℝ≥0∞) < ζ₁ := capOfRun_lt_life hreg₁ hi₁ hpos₁ hL₁ ⟨hs0.le, hs1⟩
  have hTζ : (capOfRun η₁ ζ₁ hL₁ T : ℝ≥0∞) < ζ₁ := capOfRun_lt_life hreg₁ hi₁ hpos₁ hL₁ ⟨hT0.le, hT1⟩
  have htζ : (t₀ : ℝ≥0∞) < ζ₂ := capOfRun_lt_life hreg₂ hi₂ hpos₂ hL₂ ⟨ht0.le, ht1⟩
  let x₀ : ℝ := (a.pos 0).re
  have ha0_eq : a.pos 0 = (x₀ : ℂ) := Complex.ext rfl (by simp [ha0_real, x₀])
  -- Define `F₀ : Flattening` by `F₀.F z = -I * (F z - F (a.pos s))`!
  let rot : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-F (a.pos s))).trans (Homeomorph.mulLeft₀ (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
  let F₀ : Flattening := ⟨F.trans rot, fun z w => L z w - π / 2⟩
  have hF₀_apply : ∀ z, F₀.F z = -Complex.I * (F z - F (a.pos s)) := fun z => by
    change -Complex.I * (F z + -F (a.pos s)) = _; rw [sub_eq_add_neg]
  have hF₀_re : ∀ z, (F₀.F z).re = (F z).im - (F (a.pos s)).im := fun z => by
    rw [hF₀_apply]; simp
  have hF₀_im : ∀ z, (F₀.F z).im = -(F z).re := fun z => by
    rw [hF₀_apply]; simp [hFa_eq s ⟨hs0.le, hsT.le⟩]
  have hF₀_straight : F₀.straight a s := by
    refine ⟨⟨hPL.1.sub continuousOn_const, fun z hz w hw hzw => ?_⟩, ?_, Ioo 0 T, Ioo_mem_nhds hs0 hsT, ?_, ?_⟩
    · obtain ⟨harg, hsym⟩ := hPL.2 z hz w hw hzw
      refine ⟨?_, by dsimp only [F₀]; linarith⟩
      have hquot : (F₀.F w - F₀.F z) / (w - z) = (-Complex.I) * ((F w - F z) / (w - z)) := by
        rw [hF₀_apply w, hF₀_apply z]; ring
      rw [hquot]
      have hI : ArgOf (-(π / 2)) (-Complex.I) := by
        have h1 : (-Complex.I).arg = -(π / 2) := by
          rw [Complex.arg_neg_I]
        simpa [h1] using N4_2.argOf_arg (neg_ne_zero.2 Complex.I_ne_zero)
      simpa [F₀, sub_eq_add_neg, add_comm] using N27_2.arg_mul hI harg
    · rw [hF₀_apply, sub_self, mul_zero]
    · intro u₁ hu₁ u₂ hu₂ hlt
      rw [hF₀_re, hF₀_re, hFa_eq u₁ ⟨hu₁.1.le, hu₁.2.le⟩, hFa_eq u₂ ⟨hu₂.1.le, hu₂.2.le⟩]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, sub_lt_sub_iff_right]
      nlinarith [div_lt_div_of_pos_right hlt (by positivity : 0 < 2 * T)]
    · intro u hu
      rw [hF₀_im, hFa_eq u ⟨hu.1.le, hu.2.le⟩]; simp
  -- Note `F₀.height e.opp b q = e.opp.sign * (-(F₀.F (b.pos q)).im) = -e.sign * (F (b.pos q)).re`!
  -- Wait: `Flattening.height e b q = -e.sign * (F.F (b.pos q)).im`!
  -- Let's check: `-(F₀.F z).im = (F z).re`, so `F₀.height e.opp b q = -e.opp.sign * (-(F (b.pos q)).re) = -(e.sign * (F (b.pos q)).re)`!
  -- Wait: for `e = .right`: `e.opp = .left`, `e.opp.sign = -1`, `F₀.height .left b q = -(-1) * (-(F (b.pos q)).re) = -(F (b.pos q)).re`!
  -- So `0 ≤ F₀.height e.opp b q ↔ e.sign * (F (b.pos q)).re ≤ 0`!!
  have hheight_iff : ∀ q, 0 ≤ F₀.height e.opp b q ↔ e.sign * (F (b.pos q)).re ≤ 0 := fun q => by
    cases e <;> simp [Flattening.height, Side.opp, Side.sign, hF₀_im]
  refine ⟨F₀, hF₀_straight, ?_⟩
  -- Build the canonical first-contact chart `(φ₀, ψ₀)` on `D := activeDomain η₁ s₀ η₂ t₀`!
  -- Notice `activeDomain η₁ s₀ η₂ t₀ = activeDomain η₂ t₀ η₁ s₀` by `union_comm`!
  let D : Set ℂ := activeDomain η₁ s₀ η₂ t₀
  have hD_symm : activeDomain η₂ t₀ η₁ s₀ = D := by
    unfold D activeDomain; rw [union_comm]
  have hval_a : ∀ u ∈ Icc 0 T, a.pos u = η₁ (capOfRun η₁ ζ₁ hL₁ u) := fun u hu =>
    completedTrace_val_of_lt hreg₁ hi₁ hpos₁ hL₁ hu.1 (hu.2.trans_lt hT1)
  have hval_b : ∀ v ∈ Icc 0 t, b.pos v = η₂ (capOfRun η₂ ζ₂ hL₂ v) := fun v hv =>
    completedTrace_val_of_lt hreg₂ hi₂ hpos₂ hL₂ hv.1 (hv.2.trans_lt ht1)
  have hη_p : η₁ s₀ = η₂ t₀ := by
    rw [← hval_a s ⟨hs0.le, hsT.le⟩, ← hval_b t ⟨ht0.le, le_rfl⟩]; exact hpos_eq
  have hp_eq : a.pos s = η₁ s₀ := hval_a s ⟨hs0.le, hsT.le⟩
  have hη₁_Icc : η₁ '' Icc 0 s₀ = a.pos '' Icc 0 s := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      have huζ : (u : ℝ≥0∞) < ζ₁ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu.2) hsζ
      have hfu : capClock η₁ ζ₁ u ∈ Icc 0 s :=
        ⟨(capClock_mem η₁ ζ₁ u).1, capClock_capOfRun hL₁ ⟨hs0.le, hs1⟩ ▸ capClock_mono η₁ ζ₁ hu.2⟩
      refine ⟨capClock η₁ ζ₁ u, hfu, ?_⟩
      exact capClock_run hreg₁ hL₁ huζ.le
    · rintro ⟨u, hu, rfl⟩
      refine ⟨capOfRun η₁ ζ₁ hL₁ u, ⟨zero_le _, (capOfRun_strictMonoOn hL₁).monotoneOn ⟨hu.1, hu.2.trans_lt hs1⟩ ⟨hs0.le, hs1⟩ hu.2⟩,
        (hval_a u ⟨hu.1, hu.2.trans hsT.le⟩).symm⟩
  have hη₂_Icc : η₂ '' Icc 0 t₀ = b.pos '' Icc 0 t := by
    ext z; constructor
    · rintro ⟨v, hv, rfl⟩
      have hvζ : (v : ℝ≥0∞) < ζ₂ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hv.2) htζ
      have hfv : capClock η₂ ζ₂ v ∈ Icc 0 t :=
        ⟨(capClock_mem η₂ ζ₂ v).1, capClock_capOfRun hL₂ ⟨ht0.le, ht1⟩ ▸ capClock_mono η₂ ζ₂ hv.2⟩
      refine ⟨capClock η₂ ζ₂ v, hfv, ?_⟩
      exact capClock_run hreg₂ hL₂ hvζ.le
    · rintro ⟨v, hv, rfl⟩
      refine ⟨capOfRun η₂ ζ₂ hL₂ v, ⟨zero_le _, (capOfRun_strictMonoOn hL₂).monotoneOn ⟨hv.1, hv.2.trans_lt ht1⟩ ⟨ht0.le, ht1⟩ hv.2⟩,
        (hval_b v hv).symm⟩
  -- Check hypotheses of `Restart.exists_firstContactChart` for `(η₁, s₀, η₂, t₀)`!
  have hc₁ : ContinuousOn η₁ (Icc 0 s₀) := hreg₁.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hsζ.le
  have hc₂ : ContinuousOn η₂ (Icc 0 t₀) := hreg₂.1.mono fun v hv => (ENNReal.coe_le_coe.2 hv.2).trans htζ.le
  have hH₁ : ∀ u ∈ Icc 0 s₀, η₁ u ∈ QuantumZipper.Hbar := fun u hu =>
    hHbar₁ u ((ENNReal.coe_le_coe.2 hu.2).trans_lt hsζ)
  have hH₂ : ∀ v ∈ Icc 0 t₀, η₂ v ∈ QuantumZipper.Hbar := fun v hv =>
    hHbar₂ v ((ENNReal.coe_le_coe.2 hv.2).trans_lt htζ)
  have h0₁ : (η₁ 0).im = 0 := by
    have h := hval_a 0 ⟨le_rfl, hT0.le⟩
    rw [capOfRun_zero hreg₁ hi₁ hpos₁ hL₁] at h
    rw [← h]; exact ha0_real
  have h0₂ : (η₂ 0).im = 0 := by
    have h := hval_b 0 ⟨le_rfl, ht0.le⟩
    rw [capOfRun_zero hreg₂ hi₂ hpos₂ hL₂] at h
    rw [← h]; exact hb0_real
  have hne₁ : ∀ u < s₀, η₁ u ≠ η₁ s₀ := fun u hu he =>
    hu.ne (hi₁ ((ENNReal.coe_lt_coe.2 hu).trans hsζ).le hsζ.le he)
  have hne₂ : ∀ v < t₀, η₂ v ≠ η₂ t₀ := fun v hv he =>
    hv.ne (hi₂ ((ENNReal.coe_lt_coe.2 hv).trans htζ).le htζ.le he)
  -- `p ∈ closure D` comes directly from `hcross` (`u = 0` gives `η₁ s₀ ∈ closure D`)!
  have hp_cl : η₁ s₀ ∈ closure D := by
    cases e with
    | right =>
      obtain ⟨_, _, _, γ₁, _, hγ₁, _⟩ := hcross
      have h0 := (hγ₁ 0 (by simpa using hsζ)).1
      simpa [hD_symm] using h0
    | left =>
      obtain ⟨_, _, γ₁, _, hγ₁, _, _⟩ := hcross
      simpa using (hγ₁ 0 (by simpa using hsζ)).1
  obtain ⟨φ₀, ψ₀, _, hφ₀_act, hψ₀_bij, hφ₀ψ₀, hψ₀_off, _, _, hψ₀_hol, hψ₀_cont, hψ₀_0, ⟨M₀, hψ₀_bdd⟩, hfwd⟩ :=
    Restart.exists_firstContactChart hc₁ hc₂ hH₁ hH₂ h0₁ h0₂ hη_p hne₁ hne₂ hp_cl
  have hψ₀φ₀ : ∀ z ∈ D, ψ₀ (φ₀ z) = z := fun z hz => by
    have h1 : φ₀ z ∈ H := hφ₀_act.1.mapsTo hz
    exact hφ₀_act.1.injOn (hψ₀_bij.mapsTo h1) hz (hφ₀ψ₀ (φ₀ z) h1)
  -- Extract the canonical-chart crossing data `(γ₁₀, γ₂₀)` with `φ₀` via `activeChart_eq_pos_mul`!
  -- Let `u₁ := toCap T - s₀ > 0` and pick `v₁ > 0` small so `t₀ + v₁ < ζ₂` and `fromCap (t₀ + v₁) < t + db/2`!
  have hs₀_lt_T : s₀ < capOfRun η₁ ζ₁ hL₁ T := capOfRun_strictMonoOn hL₁ ⟨hs0.le, hs1⟩ ⟨hT0.le, hT1⟩ hsT
  let u₁ : ℝ≥0 := capOfRun η₁ ζ₁ hL₁ T - s₀
  have hu₁_pos : 0 < u₁ := tsub_pos_of_lt hs₀_lt_T
  have hs₀u₁ : s₀ + u₁ = capOfRun η₁ ζ₁ hL₁ T := add_tsub_cancel_of_le hs₀_lt_T.le
  obtain ⟨v_e, hv_1, hv_2⟩ := ENNReal.exists_between htζ
  rcases ENNReal.lt_iff_exists_coe.1 (lt_of_lt_of_le hv_2 le_top) with ⟨v_hi, rfl, _⟩
  have ht₀_lt_vhi : t₀ < v_hi := ENNReal.coe_lt_coe.1 hv_1
  let v₁ : ℝ≥0 := v_hi - t₀
  have hv₁_pos : 0 < v₁ := tsub_pos_of_lt ht₀_lt_vhi
  have ht₀v₁ : t₀ + v₁ = v_hi := add_tsub_cancel_of_le ht₀_lt_vhi.le
  -- From `hcross` + `activeChart_eq_pos_mul` + `FlowDilate.closedLeftSide_aff`, obtain `γ₁₀, γ₂₀` in `φ₀`-coordinates
  -- and proper completions `γ₁'` of `γ₁₀|[0, u₁]` and `γ₂'` of `γ₂₀|[0, v₁]`!
  have hchart_ord : ∃ (γ₁₀ γ₂₀ : ℝ≥0 → ℂ),
      (∀ u : ℝ≥0, ((s₀ + u : ℝ≥0) : ℝ≥0∞) < ζ₁ →
        η₁ (s₀ + u) ∈ closure D ∧ Tendsto φ₀ (𝓝[D] (η₁ (s₀ + u))) (𝓝 (γ₁₀ u))) ∧
      (∀ v : ℝ≥0, ((t₀ + v : ℝ≥0) : ℝ≥0∞) < ζ₂ →
        η₂ (t₀ + v) ∈ closure D ∧ Tendsto φ₀ (𝓝[D] (η₂ (t₀ + v))) (𝓝 (γ₂₀ v))) ∧
      (match e with
        | .right => HasOrderedProperCompletions γ₁₀ u₁ γ₂₀ v₁
        | .left => HasOrderedProperCompletions γ₂₀ v₁ γ₁₀ u₁) := by
    -- Helper: rescale `HasOrderedProperCompletions` by `c⁻¹ > 0` via `FlowDilate.closedLeftSide_aff`!
    have hscale_hopc : ∀ {c : ℝ}, 0 < c → ∀ {α_c β_c : ℝ≥0 → ℂ} {a_c c_c : ℝ≥0},
        (α_c 0).im = 0 → HasOrderedProperCompletions α_c a_c β_c c_c →
        HasOrderedProperCompletions (fun u => ((c⁻¹ : ℝ) : ℂ) * α_c u) a_c
          (fun v => ((c⁻¹ : ℝ) : ℂ) * β_c v) c_c := by
      intro c hc α_c β_c a_c c_c hα0 ⟨α', β', hα', hβ', hord⟩
      have hcinv : 0 < c⁻¹ := inv_pos.2 hc
      have hα'0 : (α' 0).im = 0 := by rwa [hα'.2.2.2.2 0 (zero_le _)]
      refine ⟨fun u => FlowDilate.aff c⁻¹ 0 (α' u), fun v => FlowDilate.aff c⁻¹ 0 (β' v),
        ⟨(FlowDilate.continuous_aff c⁻¹ 0).comp hα'.1, (FlowDilate.aff_bijective hcinv.ne').1.comp hα'.2.1,
         fun u => by simp [FlowDilate.aff, hcinv.le, hα'.2.2.1 u],
         by
           have h := hα'.2.2.2.1.const_mul_atTop hcinv
           refine h.congr fun u => ?_
           simp [FlowDilate.aff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcinv.le],
         fun u hu => by simp [FlowDilate.aff, hα'.2.2.2.2 u hu]⟩,
        ⟨(FlowDilate.continuous_aff c⁻¹ 0).comp hβ'.1, (FlowDilate.aff_bijective hcinv.ne').1.comp hβ'.2.1,
         fun v => by simp [FlowDilate.aff, hcinv.le, hβ'.2.2.1 v],
         by
           have h := hβ'.2.2.2.1.const_mul_atTop hcinv
           refine h.congr fun v => ?_
           simp [FlowDilate.aff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcinv.le],
         fun v hv => by simp [FlowDilate.aff, hβ'.2.2.2.2 v hv]⟩, ?_⟩
      have hcl := FlowDilate.closedLeftSide_aff (m := 0) (c := 1) hcinv one_ne_zero hα'.2.2.1 hα'0
      simp only [one_mul] at hcl
      rw [hcl]
      rintro _ ⟨v, rfl⟩
      exact ⟨β' v, hord ⟨v, rfl⟩, rfl⟩
    cases e with
    | right =>
      obtain ⟨φ, hφ_act, γ₂, γ₁, hγ₂, hγ₁, hord⟩ := hcross
      have hφ_act' : IsActiveChart D (η₁ s₀) φ := by rwa [hD_symm, ← hη_p] at hφ_act
      obtain ⟨c, hc, hEqc⟩ := activeChart_eq_pos_mul hφ_act' hφ₀_act hψ₀_bij hψ₀_hol hψ₀_cont hψ₀_0 hψ₀φ₀ hψ₀_bdd
      have hlim_scale : ∀ {z w : ℂ}, z ∈ closure D → Tendsto φ (𝓝[D] z) (𝓝 w) →
          Tendsto φ₀ (𝓝[D] z) (𝓝 (((c⁻¹ : ℝ) : ℂ) * w)) := fun {z w} _ hlim => by
        have h1 : Tendsto (fun x => ((c⁻¹ : ℝ) : ℂ) * φ x) (𝓝[D] z) (𝓝 (((c⁻¹ : ℝ) : ℂ) * w)) :=
          hlim.const_mul _
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [hEqc hx, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
      have hγ₁0 : γ₁ 0 = 0 := by
        have h0 := (hγ₁ 0 (by simpa using hsζ)).2
        rw [add_zero, hD_symm] at h0
        haveI : (𝓝[D] (η₁ s₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp_cl
        exact tendsto_nhds_unique h0 hφ_act'.2.2.1
      refine ⟨fun u => ((c⁻¹ : ℝ) : ℂ) * γ₁ u, fun v => ((c⁻¹ : ℝ) : ℂ) * γ₂ v,
        fun u hu => ⟨hD_symm ▸ (hγ₁ u hu).1, hlim_scale (hD_symm ▸ (hγ₁ u hu).1) (hD_symm ▸ (hγ₁ u hu).2)⟩,
        fun v hv => ⟨hD_symm ▸ (hγ₂ v hv).1, hlim_scale (hD_symm ▸ (hγ₂ v hv).1) (hD_symm ▸ (hγ₂ v hv).2)⟩,
        hscale_hopc hc (by simp [hγ₁0]) (hord v₁ u₁ (by rwa [ht₀v₁]) (by rwa [hs₀u₁]))⟩
    | left =>
      obtain ⟨φ, hφ_act, γ₁, γ₂, hγ₁, hγ₂, hord⟩ := hcross
      obtain ⟨c, hc, hEqc⟩ := activeChart_eq_pos_mul hφ_act hφ₀_act hψ₀_bij hψ₀_hol hψ₀_cont hψ₀_0 hψ₀φ₀ hψ₀_bdd
      have hlim_scale : ∀ {z w : ℂ}, z ∈ closure D → Tendsto φ (𝓝[D] z) (𝓝 w) →
          Tendsto φ₀ (𝓝[D] z) (𝓝 (((c⁻¹ : ℝ) : ℂ) * w)) := fun {z w} _ hlim => by
        have h1 : Tendsto (fun x => ((c⁻¹ : ℝ) : ℂ) * φ x) (𝓝[D] z) (𝓝 (((c⁻¹ : ℝ) : ℂ) * w)) :=
          hlim.const_mul _
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [hEqc hx, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
      have hγ₂0 : γ₂ 0 = 0 := by
        have h0 := (hγ₂ 0 (by simpa using htζ)).2
        rw [add_zero, ← hη_p] at h0
        haveI : (𝓝[D] (η₁ s₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp_cl
        exact tendsto_nhds_unique h0 hφ_act.2.2.1
      refine ⟨fun u => ((c⁻¹ : ℝ) : ℂ) * γ₁ u, fun v => ((c⁻¹ : ℝ) : ℂ) * γ₂ v,
        fun u hu => ⟨(hγ₁ u hu).1, hlim_scale (hγ₁ u hu).1 (hγ₁ u hu).2⟩,
        fun v hv => ⟨(hγ₂ v hv).1, hlim_scale (hγ₂ v hv).1 (hγ₂ v hv).2⟩,
        hscale_hopc hc (by simp [hγ₂0]) (hord u₁ v₁ (by rwa [hs₀u₁]) (by rwa [ht₀v₁]))⟩
  obtain ⟨γ₁₀, γ₂₀, hγ₁₀, hγ₂₀, hord⟩ := hchart_ord
  -- From `hord`, extract a proper completion `γ₁'` of `γ₁₀|[0, u₁]` with `γ₁' 0 = 0` such that:
  -- * if `e = .right`: `∀ v ≤ v₁, γ₂₀ v ∈ closedLeftSide γ₁'` (so `γ₂₀ v ∉ rightSide γ₁'`)!
  -- * if `e = .left`: `∀ v ≤ v₁, γ₂₀ v ∈ closedRightSide γ₁'` (so `γ₂₀ v ∉ leftSide γ₁'`)!
  have hγ₁₀_0 : γ₁₀ 0 = 0 := by
    haveI : (𝓝[D] (η₁ s₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp_cl
    exact tendsto_nhds_unique (by simpa using (hγ₁₀ 0 (by simpa using hsζ)).2) hφ₀_act.2.2.1
  have hγ₂₀_0 : γ₂₀ 0 = 0 := by
    haveI : (𝓝[D] (η₁ s₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp_cl
    exact tendsto_nhds_unique (by simpa [hη_p] using (hγ₂₀ 0 (by simpa using htζ)).2) hφ₀_act.2.2.1
  have hside_forbid : ∃ γ₁' : ℝ≥0 → ℂ, IsProperCompletion γ₁₀ u₁ γ₁' ∧ γ₁' 0 = 0 ∧
      ∀ v ≤ v₁, match e with
        | .right => γ₂₀ v ∉ Supp9B.rightSide γ₁'
        | .left => γ₂₀ v ∉ Supp9B.leftSide γ₁' := by
    cases e with
    | right =>
      obtain ⟨γ₁', γ₂', hγ₁', hγ₂', hsub⟩ := hord
      have hP₁ := Supp9B.isProperCurve_of_isProperCompletion hγ₁'
      have h0 : γ₁' 0 = 0 := (hγ₁'.2.2.2.2 0 (zero_le _)).trans hγ₁₀_0
      refine ⟨γ₁', hγ₁', h0, fun v hv hR => ?_⟩
      have hmem : γ₂₀ v ∈ closedLeftSide γ₁' := by rw [← hγ₂'.2.2.2.2 v hv]; exact hsub ⟨v, rfl⟩
      rcases hmem with hL | hS
      · exact Set.disjoint_left.1 (Supp9B.disjoint_leftSide_rightSide hP₁ (by simp [h0])) hL hR
      · exact connectedComponentIn_subset _ _ hR hS
    | left =>
      obtain ⟨γ₂', γ₁', hγ₂', hγ₁', hsub⟩ := hord
      have hP₁ := Supp9B.isProperCurve_of_isProperCompletion hγ₁'
      have hP₂ := Supp9B.isProperCurve_of_isProperCompletion hγ₂'
      have h0₁' : γ₁' 0 = 0 := (hγ₁'.2.2.2.2 0 (zero_le _)).trans hγ₁₀_0
      have h0₂' : γ₂' 0 = 0 := (hγ₂'.2.2.2.2 0 (zero_le _)).trans hγ₂₀_0
      have hdual := Supp9B.range_subset_closedRightSide hP₂ hP₁ (by simp [h0₂']) (by simp [h0₁'])
        (by simp [h0₁', h0₂']) hsub
      refine ⟨γ₁', hγ₁', h0₁', fun v hv hL => ?_⟩
      have hmem : γ₂₀ v ∈ Supp9B.closedRightSide γ₁' := by rw [← hγ₂'.2.2.2.2 v hv]; exact hdual ⟨v, rfl⟩
      rcases hmem with hR | hS
      · exact Set.disjoint_left.1 (Supp9B.disjoint_leftSide_rightSide hP₁ (by simp [h0₁'])) hL hR
      · exact connectedComponentIn_subset _ _ hL hS
  obtain ⟨γ₁', hγ₁', hγ₁'0, hforbid⟩ := hside_forbid
  have hP₁ := Supp9B.isProperCurve_of_isProperCompletion hγ₁'
  -- Build the vertical-ray completion `γ₁''` agreeing with `γ₁'` on `[0, u₁]`,
  -- then following `F⁻¹(i * [R/2, ∞))` to `∞` inside `D`!
  have hF_I_in_D : ∀ y : ℝ, (F (a.pos s)).im < y → F.symm ((y : ℂ) * Complex.I) ∈ D := by
    let ray : Set ℂ := (fun y : ℝ => F.symm ((y : ℂ) * Complex.I)) '' Ioi (F (a.pos s)).im
    have hray_conn : IsPreconnected ray :=
      isPreconnected_Ioi.image _ (F.symm.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hray_sub : ray ⊆ H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hη₁_Icc, hη₂_Icc]
      have hy_pos : 0 < y := by
        have : 0 < (F (a.pos s)).im := by
          rw [hFa_eq s ⟨hs0.le, hsT.le⟩]; simp only [Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]; positivity
        linarith
      have hH_mem : F.symm ((y : ℂ) * Complex.I) ∈ H := by
        by_contra hnot
        have him_le : (F.symm ((y : ℂ) * Complex.I)).im ≤ 0 := not_lt.1 hnot
        have hF_notH : (F (F.symm ((y : ℂ) * Complex.I))).im ≤ 0 := by
          rcases eq_or_lt_of_le him_le with hw0 | hw_neg
          · have h1 : F.symm ((y : ℂ) * Complex.I) = (((F.symm ((y : ℂ) * Complex.I)).re : ℝ) : ℂ) :=
              Complex.ext rfl (by simp [hw0])
            rw [h1, hF_R]
          · have hF_ne_im0 : ∀ z : ℂ, z.im < 0 → (F z).im ≠ 0 := fun z hz h0 => by
              have hsurj_R : Function.Surjective (fun r : ℝ => (F r).re) := fun r => by
                have hlo : (F (x₀ + min (-R - 1) (r - 1) : ℝ)).re ≤ r := by
                  have hnorm : R ≤ ‖((x₀ + min (-R - 1) (r - 1) : ℝ) : ℂ) - a.pos 0‖ := by
                    rw [ha0_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                      show x₀ + min (-R - 1) (r - 1) - x₀ = min (-R - 1) (r - 1) by ring,
                      abs_of_neg (lt_of_le_of_lt (min_le_left _ _) (by linarith))]
                    linarith [min_le_left (-R - 1) (r - 1)]
                  rw [hF_id_out _ hnorm, ha0_eq]; simp; linarith [min_le_right (-R - 1) (r - 1)]
                have hhi : r ≤ (F (x₀ + max (R + 1) (r + 1) : ℝ)).re := by
                  have hnorm : R ≤ ‖((x₀ + max (R + 1) (r + 1) : ℝ) : ℂ) - a.pos 0‖ := by
                    rw [ha0_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                      show x₀ + max (R + 1) (r + 1) - x₀ = max (R + 1) (r + 1) by ring,
                      abs_of_pos (lt_of_lt_of_le (by linarith) (le_max_left _ _))]
                    linarith [le_max_left (R + 1) (r + 1)]
                  rw [hF_id_out _ hnorm, ha0_eq]; simp; linarith [le_max_right (R + 1) (r + 1)]
                obtain ⟨x, _, hx⟩ := intermediate_value_Icc
                  (show x₀ + min (-R - 1) (r - 1) ≤ x₀ + max (R + 1) (r + 1) by
                    linarith [min_le_left (-R - 1) (r - 1), le_max_left (R + 1) (r + 1)])
                  (Complex.continuous_re.comp (F.continuous.comp Complex.continuous_ofReal)).continuousOn ⟨hlo, hhi⟩
                exact ⟨x, hx⟩
              obtain ⟨x, hx⟩ := hsurj_R (F z).re
              have := F.injective (Complex.ext hx ((hF_R x).trans h0.symm))
              rw [← this] at hz; simp at hz
            have hconn : IsPreconnected ((fun z : ℂ => (F z).im) '' {z | z.im < 0}) :=
              (convex_halfSpace_im_lt 0).isPreconnected.image _ (Complex.continuous_im.comp F.continuous).continuousOn
            have hneg_pt : -(R + 1) ∈ (fun z : ℂ => (F z).im) '' {z | z.im < 0} := by
              refine ⟨a.pos 0 - ((R + 1 : ℝ) : ℂ) * Complex.I, by simp [ha0_real]; linarith, ?_⟩
              have hn : R ≤ ‖(a.pos 0 - ((R + 1 : ℝ) : ℂ) * Complex.I) - a.pos 0‖ := by
                rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                  Real.norm_of_nonneg (by linarith)]; linarith
              rw [hF_id_out _ hn, sub_sub_cancel_left]; simp
            by_contra hpos; push_neg at hpos
            have h0_mem : (0 : ℝ) ∈ (fun z : ℂ => (F z).im) '' {z | z.im < 0} :=
              hconn.Icc_subset hneg_pt ⟨F.symm ((y : ℂ) * Complex.I), hw_neg, rfl⟩ ⟨by linarith, hpos.le⟩
            obtain ⟨z, hz, hz0⟩ := h0_mem
            exact hF_ne_im0 z hz hz0
        rw [F.apply_symm_apply] at hF_notH
        simp at hF_notH; linarith
      refine ⟨hH_mem, ?_⟩
      rintro (⟨u, hu, he⟩ | ⟨v, hv, he⟩)
      · have hF_eq := congrArg F he
        rw [F.apply_symm_apply, hFa_eq u ⟨hu.1, hu.2.trans hsT.le⟩] at hF_eq
        have him := congrArg Complex.im hF_eq
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero] at him
        have hys : (F (a.pos s)).im = R * (s / (2 * T)) := by
          rw [hFa_eq s ⟨hs0.le, hsT.le⟩]; simp
        have hle : R * (u / (2 * T)) ≤ R * (s / (2 * T)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu.2 (by positivity)) hR.le
        linarith
      · have hF_eq := congrArg F he
        rw [F.apply_symm_apply] at hF_eq
        rcases eq_or_lt_of_le hv.2 with rfl | hvt
        · rw [← hpos_eq] at hF_eq
          have him := congrArg Complex.im hF_eq; simp at him; linarith
        · have hre := congrArg Complex.re hF_eq; simp at hre
          have hq := hFb_quad v ⟨hv.1, hvt⟩; rw [hre, mul_zero] at hq; exact lt_irrefl 0 hq
    have hray_unbdd : ¬ IsBounded ray := fun hbdd => by
      obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℂ)
      let Y := max (max (F (a.pos s)).im R) (M + ‖a.pos 0‖) + 1
      have hY_gt : (F (a.pos s)).im < Y := by linarith [le_max_left (F (a.pos s)).im R, le_max_left (max (F (a.pos s)).im R) (M + ‖a.pos 0‖)]
      have hY_geR : R ≤ Y := by linarith [le_max_right (F (a.pos s)).im R, le_max_left (max (F (a.pos s)).im R) (M + ‖a.pos 0‖)]
      have hF_val : F (a.pos 0 + (Y : ℂ) * Complex.I) = (Y : ℂ) * Complex.I := by
        have hn : R ≤ ‖(a.pos 0 + (Y : ℂ) * Complex.I) - a.pos 0‖ := by
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg (hR.le.trans hY_geR)]; exact hY_geR
        rw [hF_id_out _ hn, add_sub_cancel_left]
      have hsymm : F.symm ((Y : ℂ) * Complex.I) = a.pos 0 + (Y : ℂ) * Complex.I :=
        F.injective (by rw [F.apply_symm_apply, hF_val])
      have hle := mem_closedBall_zero_iff.1 (hM ⟨Y, hY_gt, rfl⟩)
      rw [hsymm] at hle
      have htri := norm_sub_norm_le ((Y : ℂ) * Complex.I) (-a.pos 0)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (hR.le.trans hY_geR)] at htri
      linarith [le_max_right (max (F (a.pos s)).im R) (M + ‖a.pos 0‖)]
    intro y hy
    refine ⟨hray_sub ⟨y, hy, rfl⟩, fun hbdd => hray_unbdd ?_⟩
    exact hbdd.subset (hray_conn.subset_connectedComponentIn ⟨y, hy, rfl⟩ hray_sub)
  have hγ₁₀_eq : ∀ u ∈ Ioc (0 : ℝ≥0) u₁, γ₁₀ u = φ₀ (η₁ (s₀ + u)) := fun u hu => by
    have hsu_lt : ((s₀ + u : ℝ≥0) : ℝ≥0∞) < ζ₁ :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (add_le_add_left hu.2 s₀)) (by rwa [hs₀u₁])
    have hr_mem : capClock η₁ ζ₁ (s₀ + u) ∈ Ioc s T :=
      ⟨capClock_capOfRun hL₁ ⟨hs0.le, hs1⟩ ▸
          capClock_strictMonoOn hreg₁ hi₁ hL₁ hsζ.le hsu_lt.le (lt_add_of_pos_right s₀ hu.1),
       capClock_capOfRun hL₁ ⟨hT0.le, hT1⟩ ▸
          capClock_mono η₁ ζ₁ (hs₀u₁ ▸ add_le_add_left hu.2 s₀)⟩
    have hη_eq : η₁ (s₀ + u) = a.pos (capClock η₁ ζ₁ (s₀ + u)) :=
      (capClock_run hreg₁ hL₁ hsu_lt.le).symm
    have hD_mem : η₁ (s₀ + u) ∈ D := by
      rw [hη_eq]
      have hF_eq := hFa_eq (capClock η₁ ζ₁ (s₀ + u)) ⟨hs0.le.trans hr_mem.1.le, hr_mem.2⟩
      have hys : (F (a.pos s)).im < R * (capClock η₁ ζ₁ (s₀ + u) / (2 * T)) := by
        rw [hFa_eq s ⟨hs0.le, hsT.le⟩]; simp only [Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
        exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hr_mem.1 (by positivity)) hR
      have hsymm : a.pos (capClock η₁ ζ₁ (s₀ + u)) = F.symm (((R * (capClock η₁ ζ₁ (s₀ + u) / (2 * T)) : ℝ) : ℂ) * Complex.I) :=
        F.injective (by rw [F.apply_symm_apply, hF_eq])
      rw [hsymm]; exact hF_I_in_D _ hys
    have hlim1 := (hγ₁₀ u hsu_lt).2
    have hlim2 : Tendsto φ₀ (𝓝[D] (η₁ (s₀ + u))) (𝓝 (φ₀ (η₁ (s₀ + u)))) :=
      (hφ₀_act.2.1.continuousOn _ hD_mem).tendsto
    haveI : (𝓝[D] (η₁ (s₀ + u))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hD_mem)
    exact tendsto_nhds_unique hlim1 hlim2
  let γ₁'' : ℝ≥0 → ℂ := fun u =>
    if u ≤ u₁ then γ₁' u
    else φ₀ (F.symm (((R / 2 + ((u : ℝ) - (u₁ : ℝ)) : ℝ) : ℂ) * Complex.I))
  have hys_lt_R2 : (F (a.pos s)).im < R / 2 := by
    rw [hFa_eq s ⟨hs0.le, hsT.le⟩]; simp only [Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    have : s / (2 * T) < 1 / 2 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    nlinarith [hR]
  have hγ₁''_at_u₁ : φ₀ (F.symm (((R / 2 : ℝ) : ℂ) * Complex.I)) = γ₁' u₁ := by
    rw [hγ₁'.2.2.2.2 u₁ le_rfl, hγ₁₀_eq u₁ ⟨hu₁_pos, le_rfl⟩, hs₀u₁, ← hval_a T ⟨hT0.le, le_rfl⟩]
    congr 1; apply F.injective
    rw [F.apply_symm_apply, hFa_eq T ⟨hT0.le, le_rfl⟩]
    congr 1; exact congrArg Complex.ofReal (by field_simp [hT0.ne'])
  have hP₁'' : Supp9B.IsProperCurve γ₁'' := by
    have hcont : Continuous γ₁'' := by
      have hun : (univ : Set ℝ≥0) = Iic u₁ ∪ Ici u₁ := (Iic_union_Ici (a := u₁)).symm
      rw [← continuousOn_univ, hun]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
      · exact hγ₁'.1.continuousOn.congr fun u hu => if_pos hu
      · have hmaps : MapsTo (fun u : ℝ≥0 => F.symm (((R / 2 + ((u : ℝ) - (u₁ : ℝ)) : ℝ) : ℂ) * Complex.I))
            (Ici u₁) D := fun u hu => hF_I_in_D _ (by have : (u₁ : ℝ) ≤ (u : ℝ) := hu; linarith)
        refine (hφ₀_act.2.1.continuousOn.comp
          ((F.symm.continuous.comp (by fun_prop : Continuous fun u : ℝ≥0 =>
            ((R / 2 + ((u : ℝ) - (u₁ : ℝ)) : ℝ) : ℂ) * Complex.I)).continuousOn) hmaps).congr fun u hu => ?_
        dsimp only [γ₁'']
        split_ifs with h
        · have heq : u = u₁ := le_antisymm h hu
          subst heq; simp [hγ₁''_at_u₁]
        · rfl
    have hψ_val : ∀ u : ℝ≥0, 0 < u →
        γ₁'' u ∈ H ∧ (F (ψ₀ (γ₁'' u))).re = 0 ∧
        (u ≤ u₁ → (F (ψ₀ (γ₁'' u))).im ≤ R / 2) ∧
        (u₁ < u → (F (ψ₀ (γ₁'' u))).im = R / 2 + ((u : ℝ) - (u₁ : ℝ))) := fun u hu => by
      dsimp only [γ₁'']
      split_ifs with hle
      · rw [hγ₁'.2.2.2.2 u hle, hγ₁₀_eq u ⟨hu, hle⟩]
        have hsu_lt' : ((s₀ + u : ℝ≥0) : ℝ≥0∞) < ζ₁ :=
          lt_of_le_of_lt (ENNReal.coe_le_coe.2 (add_le_add_left hle s₀)) (by rwa [hs₀u₁])
        have hr_mem : capClock η₁ ζ₁ (s₀ + u) ∈ Ioc s T :=
          ⟨capClock_capOfRun hL₁ ⟨hs0.le, hs1⟩ ▸
              capClock_strictMonoOn hreg₁ hi₁ hL₁ hsζ.le hsu_lt'.le (lt_add_of_pos_right s₀ hu),
           capClock_capOfRun hL₁ ⟨hT0.le, hT1⟩ ▸
              capClock_mono η₁ ζ₁ (hs₀u₁ ▸ add_le_add_left hle s₀)⟩
        have hη_eq : η₁ (s₀ + u) = a.pos (capClock η₁ ζ₁ (s₀ + u)) :=
          (capClock_run hreg₁ hL₁ hsu_lt'.le).symm
        have hD_mem : η₁ (s₀ + u) ∈ D := by
          rw [hη_eq]
          have hsymm : a.pos (capClock η₁ ζ₁ (s₀ + u)) = F.symm (((R * (capClock η₁ ζ₁ (s₀ + u) / (2 * T)) : ℝ) : ℂ) * Complex.I) :=
            F.injective (by rw [F.apply_symm_apply, hFa_eq _ ⟨hs0.le.trans hr_mem.1.le, hr_mem.2⟩])
          rw [hsymm]; refine hF_I_in_D _ ?_
          rw [hFa_eq s ⟨hs0.le, hsT.le⟩]; simp only [Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
          exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hr_mem.1 (by positivity)) hR
        refine ⟨hφ₀_act.1.mapsTo hD_mem, ?_, ?_, fun hgt => absurd hle (not_le.2 hgt)⟩
        · rw [hψ₀φ₀ _ hD_mem, hη_eq, hFa_eq _ ⟨hs0.le.trans hr_mem.1.le, hr_mem.2⟩]; simp
        · intro _; rw [hψ₀φ₀ _ hD_mem, hη_eq, hFa_eq _ ⟨hs0.le.trans hr_mem.1.le, hr_mem.2⟩]
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero]
          have : capClock η₁ ζ₁ (s₀ + u) / (2 * T) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith [hr_mem.2])
          nlinarith [hR]
      · have hgt : u₁ < u := lt_of_not_ge hle
        have hD_mem : F.symm (((R / 2 + ((u : ℝ) - (u₁ : ℝ)) : ℝ) : ℂ) * Complex.I) ∈ D :=
          hF_I_in_D _ (by have : (u₁ : ℝ) < (u : ℝ) := hgt; linarith)
        refine ⟨hφ₀_act.1.mapsTo hD_mem, ?_, fun h => absurd h hle, fun _ => ?_⟩
        · rw [hψ₀φ₀ _ hD_mem, F.apply_symm_apply]; simp
        · rw [hψ₀φ₀ _ hD_mem, F.apply_symm_apply]; simp
    have hinj : Function.Injective γ₁'' := fun u v he => by
      by_cases hu : u ≤ u₁ <;> by_cases hv : v ≤ u₁
      · simp only [γ₁'', if_pos hu, if_pos hv] at he; exact hγ₁'.2.1 he
      · exfalso
        have hv0 : 0 < v := lt_of_le_of_lt (zero_le _) (lt_of_not_ge hv)
        rcases eq_or_lt_of_le (zero_le u) with rfl | hu0
        · have h0 : γ₁'' 0 = 0 := by simp [γ₁'', hγ₁'0]
          rw [h0] at he; have hH := (hψ_val v hv0).1; rw [← he] at hH; simp [H] at hH
        · have h1 := (hψ_val u hu0).2.2.1 hu
          have h2 := (hψ_val v hv0).2.2.2 (lt_of_not_ge hv)
          rw [he] at h1; have : (u₁ : ℝ) < (v : ℝ) := lt_of_not_ge hv; linarith
      · exfalso
        have hu0 : 0 < u := lt_of_le_of_lt (zero_le _) (lt_of_not_ge hu)
        rcases eq_or_lt_of_le (zero_le v) with rfl | hv0
        · have h0 : γ₁'' 0 = 0 := by simp [γ₁'', hγ₁'0]
          rw [h0] at he; have hH := (hψ_val u hu0).1; rw [he] at hH; simp [H] at hH
        · have h1 := (hψ_val v hv0).2.2.1 hv
          have h2 := (hψ_val u hu0).2.2.2 (lt_of_not_ge hu)
          rw [← he] at h1; have : (u₁ : ℝ) < (u : ℝ) := lt_of_not_ge hu; linarith
      · have hu0 : 0 < u := lt_of_le_of_lt (zero_le _) (lt_of_not_ge hu)
        have hv0 : 0 < v := lt_of_le_of_lt (zero_le _) (lt_of_not_ge hv)
        have h1 := (hψ_val u hu0).2.2.2 (lt_of_not_ge hu)
        have h2 := (hψ_val v hv0).2.2.2 (lt_of_not_ge hv)
        rw [he] at h1; exact NNReal.coe_injective (by linarith)
    have him : ∀ u : ℝ≥0, 0 ≤ (γ₁'' u).im := fun u => by
      dsimp only [γ₁'']; split_ifs with h
      · exact hγ₁'.2.2.1 u
      · exact (hφ₀_act.1.mapsTo (hF_I_in_D _ (by have : (u₁ : ℝ) < (u : ℝ) := lt_of_not_ge h; linarith))).le
    have hprop : Tendsto (fun u : ℝ≥0 => ‖γ₁'' u‖) atTop atTop := by
      rw [tendsto_norm_atTop_iff_cobounded]
      have harg : Tendsto (fun u : ℝ≥0 => F.symm (((R / 2 + ((u : ℝ) - (u₁ : ℝ)) : ℝ) : ℂ) * Complex.I))
          atTop (cobounded ℂ ⊓ 𝓟 D) := by
        rw [tendsto_inf, tendsto_principal, ← tendsto_norm_atTop_iff_cobounded]
        refine ⟨?_, ?_⟩
        · have hlim : Tendsto (fun u : ℝ≥0 => (u : ℝ) - ((u₁ : ℝ) + ‖a.pos 0‖)) atTop atTop :=
            tendsto_atTop_add_const_right _ _ (NNReal.tendsto_coe_atTop)
          refine tendsto_atTop_mono' _ ?_ hlim
          filter_upwards [Filter.eventually_gt_atTop (u₁ + R.toNNReal + 1)] with u hu
          have hu_gt : (u₁ : ℝ) + R < (u : ℝ) := by
            have : (u₁ : ℝ) + R.toNNReal + 1 < (u : ℝ) := hu
            rw [Real.coe_toNNReal _ hR.le] at this; linarith
          have hy_ge : R ≤ R / 2 + ((u : ℝ) - (u₁ : ℝ)) := by linarith
          have hFeq : F (a.pos 0 + ((R / 2 + ((u : ℝ) - (u₁ : ℝ)) : ℝ) : ℂ) * Complex.I) =
              ((R / 2 + ((u : ℝ) - (u₁ : ℝ)) : ℝ) : ℂ) * Complex.I := by
            have hn : R ≤ ‖(a.pos 0 + ((R / 2 + ((u : ℝ) - (u₁ : ℝ)) : ℝ) : ℂ) * Complex.I) - a.pos 0‖ := by
              rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_of_nonneg (hR.le.trans hy_ge)]; exact hy_ge
            rw [hF_id_out _ hn, add_sub_cancel_left]
          have hsymm : F.symm (((R / 2 + ((u : ℝ) - (u₁ : ℝ)) : ℝ) : ℂ) * Complex.I) =
              a.pos 0 + ((R / 2 + ((u : ℝ) - (u₁ : ℝ)) : ℝ) : ℂ) * Complex.I :=
            F.injective (by rw [F.apply_symm_apply, hFeq])
          rw [hsymm]
          have htri := norm_sub_norm_le (((R / 2 + ((u : ℝ) - (u₁ : ℝ)) : ℝ) : ℂ) * Complex.I) (-a.pos 0)
          rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg (hR.le.trans hy_ge)] at htri
          linarith
        · filter_upwards [Filter.eventually_gt_atTop u₁] with u hu
          exact hF_I_in_D _ (by have : (u₁ : ℝ) < (u : ℝ) := hu; linarith)
      refine (hφ₀_act.2.2.2.comp harg).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop u₁] with u hu
      exact (if_neg (not_le.2 hu)).symm
    exact ⟨hcont, hinj, him, hprop⟩
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.image_of_continuousOn (hγ₁'.1.continuousOn (s := Icc 0 u₁))).isBounded.subset_closedBall (0 : ℂ)
  let X_big : ℝ := max (max B₁ 0) (|x₀| + R + M₀) + 2
  have hγ₁''_re_bdd : ∀ u : ℝ≥0, |(γ₁'' u).re| < X_big := fun u => by
    by_cases hu : u ≤ u₁
    · simp only [γ₁'', if_pos hu]
      have h1 := mem_closedBall_zero_iff.1 (hB₁ ⟨u, ⟨zero_le _, hu⟩, rfl⟩)
      have h2 := Complex.abs_re_le_norm (γ₁' u)
      linarith [le_max_left B₁ 0, le_max_left (max B₁ 0) (|x₀| + R + M₀)]
    · have hgt : u₁ < u := lt_of_not_ge hu
      let y : ℝ := R / 2 + ((u : ℝ) - (u₁ : ℝ))
      have hD_mem : F.symm ((y : ℂ) * Complex.I) ∈ D := hF_I_in_D y (by have : (u₁ : ℝ) < (u : ℝ) := hgt; linarith)
      have hψ_eq : ψ₀ (γ₁'' u) = F.symm ((y : ℂ) * Complex.I) := by
        simp only [γ₁'', if_neg hu]; exact hψ₀φ₀ _ hD_mem
      have hre_ψ : |(ψ₀ (γ₁'' u)).re| ≤ |x₀| + R := by
        by_cases hyR : R ≤ y
        · have hFeq : F (a.pos 0 + (y : ℂ) * Complex.I) = (y : ℂ) * Complex.I := by
            have hn : R ≤ ‖(a.pos 0 + (y : ℂ) * Complex.I) - a.pos 0‖ := by
              rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_of_nonneg (hR.le.trans hyR)]; exact hyR
            rw [hF_id_out _ hn, add_sub_cancel_left]
          have hsymm : F.symm ((y : ℂ) * Complex.I) = a.pos 0 + (y : ℂ) * Complex.I :=
            F.injective (by rw [F.apply_symm_apply, hFeq])
          rw [hψ_eq, hsymm, ha0_eq]; simp; linarith
        · push_neg at hyR
          have hnorm_le : ‖F.symm ((y : ℂ) * Complex.I) - a.pos 0‖ ≤ R := by
            by_contra hgtR; push_neg at hgtR
            have h1 := hF_id_out _ hgtR.le
            rw [F.apply_symm_apply] at h1
            have : ‖(y : ℂ) * Complex.I‖ = y := by
              rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith)]
            rw [← h1, this] at hgtR; linarith
          rw [hψ_eq]
          have htri := norm_add_le (F.symm ((y : ℂ) * Complex.I) - a.pos 0) (a.pos 0)
          rw [sub_add_cancel, ha0_eq, Complex.norm_real, Real.norm_eq_abs] at htri
          exact (Complex.abs_re_le_norm _).trans (by linarith)
      have hdiff := hψ₀_bdd (γ₁'' u) (hP₁''.2.2.1 u)
      have hre_diff : |(ψ₀ (γ₁'' u)).re - (γ₁'' u).re| ≤ M₀ :=
        (Complex.abs_re_le_norm (ψ₀ (γ₁'' u) - γ₁'' u)).trans hdiff
      have habs := abs_le.1 hre_diff
      have hre_u : |(γ₁'' u).re| ≤ |(ψ₀ (γ₁'' u)).re| + M₀ := by
        rw [abs_le]; constructor <;> linarith [(abs_le.1 hre_ψ).1, (abs_le.1 hre_ψ).2, abs_nonneg (ψ₀ (γ₁'' u)).re]
      linarith [le_max_right (max B₁ 0) (|x₀| + R + M₀)]
  let Ω_e : Set ℂ := {z ∈ D | 0 < e.sign * (F z).re}
  have hΩ_conn : IsPreconnected Ω_e := by
    let H_e : Set ℂ := {w ∈ H | 0 < e.sign * w.re}
    let K_b : Set ℂ := F '' (b.pos '' Icc 0 t)
    obtain ⟨Mb, hMb⟩ := ((isCompact_Icc.image_of_continuousOn (F.continuous.comp_continuousOn hb_cont))).isBounded.subset_closedBall (0 : ℂ)
    let R_b : ℝ := max (max Mb R) 0 + 2
    have hRb_gt : R < R_b := by linarith [le_max_right Mb R, le_max_left (max Mb R) 0]
    have hKb_sub : K_b ⊆ ball (0 : ℂ) R_b := by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [mem_ball_zero_iff]
      have := mem_closedBall_zero_iff.1 (hMb ⟨b.pos v, ⟨v, hv, rfl⟩, rfl⟩)
      linarith [le_max_left Mb R, le_max_left (max Mb R) 0]
    let w_big : ℂ := ((e.sign * (R_b + 1) : ℝ) : ℂ) + Complex.I
    have hU_far_conn : IsPreconnected {w ∈ H_e | R_b < ‖w‖} := by
      let θ_set : Set ℝ := if e = .right then Ioo 0 (π / 2) else Ioo (π / 2) π
      have hθ_conn : IsPreconnected θ_set := by dsimp only [θ_set]; split_ifs <;> exact isPreconnected_Ioo
      have hIm : (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) '' (Ioi R_b ×ˢ θ_set) =
          {w ∈ H_e | R_b < ‖w‖} := by
        ext w; constructor
        · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
          have hr0 : 0 < r := lt_trans (by linarith) hr
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simp only [H, mem_setOf_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
            dsimp only [θ_set] at hθ; split_ifs at hθ
            · exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
            · exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, Real.pi_pos]) hθ.2)
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.exp_ofReal_mul_I_re]
            cases e <;> simp only [θ_set, ↓reduceIte, Side.sign, one_mul, neg_one_mul] at hθ ⊢
            · exact mul_pos hr0 (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
            · exact neg_pos.2 (mul_neg_of_pos_of_neg hr0 (Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, Real.pi_pos])))
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr
        · rintro ⟨⟨hwH, hwe⟩, hwn⟩
          refine ⟨(‖w‖, w.arg), ⟨hwn, ?_⟩, Complex.norm_mul_exp_arg_mul_I w⟩
          cases e <;> simp only [θ_set, ↓reduceIte, Side.sign, one_mul, neg_one_mul] at hwe ⊢
          · exact ⟨Complex.arg_pos_iff.2 (Or.inr hwH), Complex.arg_lt_pi_div_two_iff.2 (Or.inl hwe)⟩
          · exact Complex.arg_mem_Ioo_pi_div_two_pi_iff.2 ⟨by linarith, hwH⟩
      rw [← hIm]
      exact (isPreconnected_Ioi.prod hθ_conn).image _ (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)).continuousOn
    have hFΩ_eq : F '' Ω_e = connectedComponentIn (H_e \ K_b) w_big := by
      have hw_big_in : w_big ∈ {w ∈ H_e | R_b < ‖w‖} := by
        refine ⟨⟨by simp [H, w_big], by cases e <;> simp [Side.sign, w_big] <;> linarith⟩, ?_⟩
        have h1 : R_b + 1 ≤ |w_big.re| := by cases e <;> simp [Side.sign, w_big, abs_of_pos (by linarith : 0 < R_b + 1)]
        linarith [Complex.abs_re_le_norm w_big]
      have hU_far_sub : {w ∈ H_e | R_b < ‖w‖} ⊆ H_e \ K_b := fun w hw =>
        ⟨hw.1, fun hk => not_lt.2 (mem_ball_zero_iff.1 (hKb_sub hk)).le hw.2⟩
      have hU_far_in_FD : {w ∈ H_e | R_b < ‖w‖} ⊆ F '' D := by
        have hdisj : ∀ w ∈ {w ∈ H_e | R_b < ‖w‖}, F.symm w ∈ H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀) := fun w hw => by
          have h1 : F (a.pos 0 + w) = w := by
            rw [hF_id_out _ (by rw [add_sub_cancel_left]; linarith [hw.2, hRb_gt]), add_sub_cancel_left]
          have h2 : F.symm w = a.pos 0 + w := F.injective (by rw [F.apply_symm_apply, h1])
          rw [hη₁_Icc, hη₂_Icc]
          refine ⟨by rw [h2]; simpa [H, ha0_real] using hw.1.1, ?_⟩
          rintro (⟨u, hu, he⟩ | ⟨v, hv, he⟩)
          · have := congrArg F he; rw [F.apply_symm_apply, hFa_eq u ⟨hu.1, hu.2.trans hsT.le⟩] at this
            have hre := congrArg Complex.re this; simp at hre; have := hw.1.2; rw [← hre, mul_zero] at this; exact lt_irrefl 0 this
          · exact (hU_far_sub hw).2 ⟨b.pos v, ⟨v, hv, rfl⟩, by rw [he, F.apply_symm_apply]⟩
        intro w hw
        refine ⟨F.symm w, ⟨hdisj w hw, fun hbdd => ?_⟩, F.apply_symm_apply w⟩
        have hsub : F.symm '' {x ∈ H_e | R_b < ‖x‖} ⊆ connectedComponentIn (H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀)) (F.symm w) :=
          (hU_far_conn.image F.symm F.symm.continuous.continuousOn).subset_connectedComponentIn ⟨w, hw, rfl⟩
            (by rintro _ ⟨x, hx, rfl⟩; exact hdisj x hx)
        obtain ⟨M, hM⟩ := (hbdd.subset hsub).subset_closedBall (0 : ℂ)
        let S := max R_b (M + ‖a.pos 0‖) + 2
        let x : ℂ := ((e.sign * S : ℝ) : ℂ) + Complex.I
        have hx_in : x ∈ {x ∈ H_e | R_b < ‖x‖} := by
          refine ⟨⟨by simp [H, x], by cases e <;> simp [Side.sign, x] <;> linarith [le_max_left R_b (M + ‖a.pos 0‖)]⟩, ?_⟩
          have h1 : S ≤ |x.re| := by cases e <;> simp [Side.sign, x, abs_of_pos (by linarith [le_max_left R_b (M + ‖a.pos 0‖)] : 0 < S)]
          linarith [Complex.abs_re_le_norm x, le_max_left R_b (M + ‖a.pos 0‖)]
        have hFx : F.symm x = a.pos 0 + x := F.injective (by
          rw [F.apply_symm_apply, hF_id_out _ (by rw [add_sub_cancel_left]; linarith [hx_in.2, hRb_gt]), add_sub_cancel_left])
        have hle := mem_closedBall_zero_iff.1 (hM ⟨x, hx_in, rfl⟩)
        rw [hFx] at hle
        have htri := norm_sub_norm_le x (-a.pos 0)
        rw [sub_neg_eq_add, add_comm, norm_neg] at htri
        have h1 : S ≤ ‖x‖ := by
          have : S ≤ |x.re| := by cases e <;> simp [Side.sign, x, abs_of_pos (by linarith [le_max_left R_b (M + ‖a.pos 0‖)] : 0 < S)]
          exact this.trans (Complex.abs_re_le_norm x)
        linarith [le_max_right R_b (M + ‖a.pos 0‖)]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, ⟨hzD, hze⟩, rfl⟩
        have hFz_in : F z ∈ H_e \ K_b :=
          ⟨⟨hF_H hzD.1.1, hze⟩, fun ⟨w, hw, he⟩ => hzD.1.2 (Or.inr (hη₂_Icc.symm ▸ (F.injective he ▸ hw)))⟩
        by_contra hnot
        have hC_disj_far : Disjoint (connectedComponentIn (H_e \ K_b) (F z)) {w ∈ H_e | R_b < ‖w‖} := by
          refine Set.disjoint_left.2 fun w hwC hwfar => hnot ?_
          have h1 := hU_far_conn.subset_connectedComponentIn hwfar hU_far_sub hw_big_in
          rw [(connectedComponentIn_eq hwC).symm] at h1; exact h1
        have hC_bdd : IsBounded (connectedComponentIn (H_e \ K_b) (F z)) := by
          rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
          refine ⟨R_b, fun w hw => ?_⟩
          rw [mem_closedBall_zero_iff]; by_contra hgt; push_neg at hgt
          exact Set.disjoint_left.1 hC_disj_far hw ⟨(connectedComponentIn_subset _ _ hw).1, hgt⟩
        have hC_open : IsOpen (connectedComponentIn (H_e \ K_b) (F z)) :=
          (((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))).sdiff
            (isCompact_Icc.image_of_continuousOn (F.continuous.comp_continuousOn hb_cont)).isClosed).connectedComponentIn
        have hfr_disj : ∀ w ∈ frontier (connectedComponentIn (H_e \ K_b) (F z)),
            F.symm w ∉ H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀) := fun w hw hmem => by
          have hw_not_C : w ∉ connectedComponentIn (H_e \ K_b) (F z) := fun h => hw.2 (hC_open.interior_eq.symm ▸ h)
          have hw_not_HeKb : w ∉ H_e \ K_b := fun h => by
            have hnhds : H_e \ K_b ∈ 𝓝 w :=
              (((isOpen_lt continuous_const Complex.continuous_im).inter
                (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))).sdiff
                (isCompact_Icc.image_of_continuousOn (F.continuous.comp_continuousOn hb_cont)).isClosed).mem_nhds h
            obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 hnhds
            obtain ⟨x, hxC, hxball⟩ := Metric.mem_closure_iff.1 hw.1 δ hδ
            have hwx : w ∈ connectedComponentIn (H_e \ K_b) x :=
              (convex_ball w δ).isPreconnected.subset_connectedComponentIn (by simpa [Metric.mem_ball, dist_comm] using hxball)
                hδ_sub (Metric.mem_ball_self hδ)
            rw [connectedComponentIn_eq hxC] at hwx; exact hw_not_C hwx
          have hwH : w ∈ H := by have := hF_H hmem.1; rwa [F.apply_symm_apply] at this
          have hw_notKb : w ∉ K_b := fun ⟨p, hp, he⟩ =>
            hmem.2 (Or.inr (hη₂_Icc.symm ▸ (F.injective (he.trans (F.apply_symm_apply w).symm) ▸ hp)))
          have hwe_le : e.sign * w.re ≤ 0 := by
            by_contra hpos; push_neg at hpos; exact hw_not_HeKb ⟨⟨hwH, hpos⟩, hw_notKb⟩
          have hwe_ge : 0 ≤ e.sign * w.re :=
            (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re)).closure_subset_iff.2
              (fun x hx => (connectedComponentIn_subset _ _ hx).1.2.le) hw.1
          have hw_re0 : w.re = 0 := by
            have : e.sign * w.re = 0 := le_antisymm hwe_le hwe_ge
            cases e <;> simp [Side.sign] at this <;> linarith
          have hw_im_gt : (F (a.pos s)).im < w.im := by
            by_contra hle; push_neg at hle
            have hys : (F (a.pos s)).im = R * (s / (2 * T)) := by rw [hFa_eq s ⟨hs0.le, hsT.le⟩]; simp
            let u := w.im * (2 * T) / R
            have hu_mem : u ∈ Icc 0 s :=
              ⟨div_nonneg (mul_nonneg hwH.le (by positivity)) hR.le, by
                rw [div_le_iff₀ hR]; have : w.im ≤ R * (s / (2 * T)) := hys ▸ hle
                have h2T : 0 < 2 * T := by positivity
                calc w.im * (2 * T) ≤ R * (s / (2 * T)) * (2 * T) := mul_le_mul_of_nonneg_right this h2T.le
                  _ = s * R := by field_simp [h2T.ne']; ring⟩
            have hFeq : F (a.pos u) = w := by
              rw [hFa_eq u ⟨hu_mem.1, hu_mem.2.trans hsT.le⟩]
              apply Complex.ext
              · simp [hw_re0]
              · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                  mul_one, mul_zero, add_zero, u]
                field_simp [hR.ne', (by positivity : (2 * T) ≠ 0)]
            exact hmem.2 (Or.inl (hη₁_Icc.symm ▸ ⟨u, hu_mem, F.injective (hFeq.trans (F.apply_symm_apply w).symm)⟩))
          have hseg_disj : Disjoint K_b ((fun y' : ℝ => (y' : ℂ) * Complex.I) '' Icc w.im (R_b + 1)) := by
            refine Set.disjoint_left.2 ?_
            rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ ⟨y', hy', he⟩
            rcases eq_or_lt_of_le hv.2 with rfl | hvt
            · rw [← hpos_eq] at he
              have := congrArg Complex.im he; simp at this; linarith [hy'.1]
            · have := congrArg Complex.re he; simp at this
              have hq := hFb_quad v ⟨hv.1, hvt⟩; rw [← this, mul_zero] at hq; exact lt_irrefl 0 hq
          have hseg_cpt : IsCompact ((fun y' : ℝ => (y' : ℂ) * Complex.I) '' Icc w.im (R_b + 1)) :=
            isCompact_Icc.image_of_continuousOn (Complex.continuous_ofReal.mul continuous_const).continuousOn
          have hKb_cpt : IsCompact K_b := isCompact_Icc.image_of_continuousOn (F.continuous.comp_continuousOn hb_cont)
          obtain ⟨δ, hδ, hδ_sub⟩ := hseg_cpt.exists_thickening_subset_open hKb_cpt.isClosed.isOpen_compl
            (Set.subset_compl_iff_disjoint_left.2 hseg_disj)
          let ε := min (δ / 3) (w.im / 2)
          have hε : 0 < ε := lt_min (by positivity) (half_pos hwH)
          obtain ⟨q, hqC, hq_dist⟩ := Metric.mem_closure_iff.1 hw.1 ε hε
          have hq_re : 0 < e.sign * q.re ∧ e.sign * q.re < ε := by
            have h1 := (connectedComponentIn_subset _ _ hqC).1.2
            have h2 : |q.re| < ε := by
              have := Complex.abs_re_le_norm (q - w); rw [Complex.sub_re, hw_re0, sub_zero] at this
              exact this.trans_lt (by simpa [dist_eq_norm] using hq_dist)
            refine ⟨h1, ?_⟩
            cases e <;> simp [Side.sign] at h1 ⊢ <;> [linarith [(abs_lt.1 h2).2]; linarith [(abs_lt.1 h2).1]]
          have hq_im : w.im - ε ≤ q.im ∧ q.im ≤ R_b + 1 := by
            have h2 : |q.im - w.im| < ε := by
              have := Complex.abs_im_le_norm (q - w); rw [Complex.sub_im] at this
              exact this.trans_lt (by simpa [dist_eq_norm] using hq_dist)
            have hq_norm : ‖q‖ ≤ R_b := by
              by_contra hgt; push_neg at hgt
              exact Set.disjoint_left.1 hC_disj_far hqC ⟨(connectedComponentIn_subset _ _ hqC).1, hgt⟩
            exact ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_le.1 ((Complex.abs_im_le_norm q).trans hq_norm)).2]⟩
          let seg : Set ℂ := (fun y' : ℝ => (⟨q.re, y'⟩ : ℂ)) '' Icc q.im (R_b + 1)
          have hseg_sub : seg ⊆ H_e \ K_b := by
            rintro _ ⟨y', hy', rfl⟩
            refine ⟨⟨by simp [H]; linarith [min_le_right (δ / 3) (w.im / 2), hq_im.1, hy'.1], hq_re.1⟩, ?_⟩
            refine hδ_sub (Metric.mem_thickening_iff.2 ?_)
            let y₀' := max w.im y'
            have hy₀' : y₀' ∈ Icc w.im (R_b + 1) := ⟨le_max_left _ _, max_le (by linarith [hq_im.1, hq_im.2, hε]) hy'.2⟩
            refine ⟨(y₀' : ℂ) * Complex.I, ⟨y₀', hy₀', rfl⟩, ?_⟩
            rw [dist_eq_norm]
            have hdiff : (⟨q.re, y'⟩ : ℂ) - (y₀' : ℂ) * Complex.I = (q.re : ℂ) + ((y' - y₀' : ℝ) : ℂ) * Complex.I := by
              apply Complex.ext <;> simp
            rw [hdiff]
            have hx_abs : |q.re| < ε := by
              cases e <;> simp [Side.sign] at hq_re <;> [rw [abs_of_pos hq_re.1]; rw [abs_of_neg (by linarith)]] <;> linarith
            have hy_abs : |y' - y₀'| ≤ ε := by
              dsimp only [y₀']; by_cases h : w.im ≤ y'
              · rw [max_eq_right h, sub_self, abs_zero]; exact hε.le
              · rw [max_eq_left (le_of_not_ge h), abs_of_neg (by linarith)]; linarith [hq_im.1, hy'.1]
            calc ‖(q.re : ℂ) + ((y' - y₀' : ℝ) : ℂ) * Complex.I‖
                ≤ ‖(q.re : ℂ)‖ + ‖((y' - y₀' : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = |q.re| + |y' - y₀'| := by rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                  Real.norm_eq_abs, Real.norm_eq_abs]
              _ < δ := by linarith [min_le_left (δ / 3) (w.im / 2)]
          have htop_in_C : (⟨q.re, R_b + 1⟩ : ℂ) ∈ connectedComponentIn (H_e \ K_b) (F z) := by
            have h1 := (isPreconnected_Icc.image _ (by fun_prop : Continuous fun y' : ℝ => (⟨q.re, y'⟩ : ℂ)).continuousOn).subset_connectedComponentIn
              ⟨q.im, ⟨le_rfl, hq_im.2⟩, Complex.ext rfl rfl⟩ hseg_sub ⟨R_b + 1, ⟨hq_im.2, le_rfl⟩, rfl⟩
            rwa [connectedComponentIn_eq hqC] at h1
          have htop_far : (⟨q.re, R_b + 1⟩ : ℂ) ∈ {x ∈ H_e | R_b < ‖x‖} :=
            ⟨(hseg_sub ⟨R_b + 1, ⟨hq_im.2, le_rfl⟩, rfl⟩).1, by
              have : R_b + 1 ≤ |((⟨q.re, R_b + 1⟩ : ℂ)).im| := by simp [abs_of_pos (by linarith : 0 < R_b + 1)]
              linarith [Complex.abs_im_le_norm (⟨q.re, R_b + 1⟩ : ℂ)]⟩
          exact Set.disjoint_left.1 hC_disj_far htop_in_C htop_far
        have hFC_open : IsOpen (F.symm '' connectedComponentIn (H_e \ K_b) (F z)) := F.symm.isOpenMap _ hC_open
        have hcomp_sub : connectedComponentIn (H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀)) z ⊆
            F.symm '' connectedComponentIn (H_e \ K_b) (F z) := by
          have hcov : connectedComponentIn (H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀)) z ⊆
              (F.symm '' connectedComponentIn (H_e \ K_b) (F z)) ∪
              (closure (F.symm '' connectedComponentIn (H_e \ K_b) (F z)))ᶜ := fun x hx => by
            by_cases hx1 : x ∈ F.symm '' connectedComponentIn (H_e \ K_b) (F z)
            · exact Or.inl hx1
            · refine Or.inr fun hcl => ?_
              have hfr : x ∈ frontier (F.symm '' connectedComponentIn (H_e \ K_b) (F z)) :=
                ⟨hcl, fun hi => hx1 (interior_subset hi)⟩
              rw [← F.symm.image_frontier] at hfr
              obtain ⟨w, hw, rfl⟩ := hfr
              exact hfr_disj w hw (connectedComponentIn_subset _ _ hx)
          rcases isPreconnected_connectedComponentIn.subset_or_subset hFC_open isClosed_closure.isOpen_compl
              (by ext x; simp; intro h1 h2; exact h2 (subset_closure h1)) hcov with h1 | h2
          · exact h1
          · exact absurd (subset_closure ⟨F z, mem_connectedComponentIn hFz_in, F.symm_apply_apply z⟩)
              (h2 (mem_connectedComponentIn hzD.1))
        have hFC_bdd : IsBounded (F.symm '' connectedComponentIn (H_e \ K_b) (F z)) := by
          obtain ⟨M, hM⟩ := hC_bdd.subset_closedBall (0 : ℂ)
          exact ((isCompact_closedBall (0 : ℂ) M).image F.symm.continuous).isBounded.subset (image_mono hM)
        exact hzD.2 (hFC_bdd.subset hcomp_sub)
      · intro w hw
        have hw_He : w ∈ H_e := (connectedComponentIn_subset _ _ hw).1
        have hw_D : F.symm w ∈ D := by
          have hsub : connectedComponentIn (H_e \ K_b) w_big ⊆ F '' D := by
            have hconn_im : IsPreconnected (F.symm '' connectedComponentIn (H_e \ K_b) w_big) :=
              isPreconnected_connectedComponentIn.image F.symm F.symm.continuous.continuousOn
            have hsub_compl : F.symm '' connectedComponentIn (H_e \ K_b) w_big ⊆ H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀) := by
              rintro _ ⟨x, hx, rfl⟩
              have hx_He := (connectedComponentIn_subset _ _ hx).1
              have hx_Kb := (connectedComponentIn_subset _ _ hx).2
              have hFsymm_H : F.symm x ∈ H := by
                by_contra hnot
                have him0 : (F.symm x).im ≤ 0 := not_lt.1 hnot
                have hne_im0 : ∀ z : ℂ, z.im < 0 → (F z).im ≠ 0 := fun z hz h0 => by
                  have hsurj_R : Function.Surjective (fun r : ℝ => (F r).re) := fun r => by
                    have hlo : (F (x₀ + min (-R - 1) (r - 1) : ℝ)).re ≤ r := by
                      rw [hF_id_out _ (by rw [ha0_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                        show x₀ + min (-R - 1) (r - 1) - x₀ = min (-R - 1) (r - 1) by ring,
                        abs_of_neg (lt_of_le_of_lt (min_le_left _ _) (by linarith))]; linarith [min_le_left (-R - 1) (r - 1)]), ha0_eq]
                      simp; linarith [min_le_right (-R - 1) (r - 1)]
                    have hhi : r ≤ (F (x₀ + max (R + 1) (r + 1) : ℝ)).re := by
                      rw [hF_id_out _ (by rw [ha0_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                        show x₀ + max (R + 1) (r + 1) - x₀ = max (R + 1) (r + 1) by ring,
                        abs_of_pos (lt_of_lt_of_le (by linarith) (le_max_left _ _))]; linarith [le_max_left (R + 1) (r + 1)]), ha0_eq]
                      simp; linarith [le_max_right (R + 1) (r + 1)]
                    obtain ⟨r', _, hr'⟩ := intermediate_value_Icc
                      (show x₀ + min (-R - 1) (r - 1) ≤ x₀ + max (R + 1) (r + 1) by
                        linarith [min_le_left (-R - 1) (r - 1), le_max_left (R + 1) (r + 1)])
                      (Complex.continuous_re.comp (F.continuous.comp Complex.continuous_ofReal)).continuousOn ⟨hlo, hhi⟩
                    exact ⟨r', hr'⟩
                  obtain ⟨r', hr'⟩ := hsurj_R (F z).re
                  have := F.injective (Complex.ext hr' ((hF_R r').trans h0.symm))
                  rw [← this] at hz; simp at hz
                rcases eq_or_lt_of_le him0 with him_eq | him_neg
                · have h1 := hF_R (F.symm x).re
                  rw [show ((F.symm x).re : ℂ) = F.symm x from Complex.ext rfl (by simp [him_eq]), F.apply_symm_apply] at h1
                  exact hx_He.1.ne' h1
                · have hconn := (convex_halfSpace_im_lt 0).isPreconnected.image (fun z => (F z).im)
                    (Complex.continuous_im.comp F.continuous).continuousOn
                  have hneg_pt : -(R + 1) ∈ (fun z => (F z).im) '' {z | z.im < 0} := by
                    refine ⟨a.pos 0 - ((R + 1 : ℝ) : ℂ) * Complex.I, by simp [ha0_real]; linarith, ?_⟩
                    rw [hF_id_out _ (by rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I,
                      mul_one, Real.norm_of_nonneg (by linarith)]; linarith), sub_sub_cancel_left]; simp
                  have h0_mem : (0 : ℝ) ∈ (fun z => (F z).im) '' {z | z.im < 0} :=
                    hconn.Icc_subset hneg_pt ⟨F.symm x, him_neg, by rw [F.apply_symm_apply]⟩ ⟨by linarith, hx_He.1.le⟩
                  obtain ⟨z', hz', hz'0⟩ := h0_mem; exact hne_im0 z' hz' hz'0
              rw [hη₁_Icc, hη₂_Icc]
              refine ⟨hFsymm_H, ?_⟩
              rintro (⟨u, hu, he⟩ | ⟨v, hv, he⟩)
              · have := congrArg F he; rw [F.apply_symm_apply, hFa_eq u ⟨hu.1, hu.2.trans hsT.le⟩] at this
                have hre := congrArg Complex.re this; simp at hre; have := hx_He.2; rw [← hre, mul_zero] at this; exact lt_irrefl 0 this
              · exact hx_Kb ⟨b.pos v, ⟨v, hv, rfl⟩, by rw [he, F.apply_symm_apply]⟩
            obtain ⟨z₀, hz₀D, hz₀F⟩ := hU_far_in_FD hw_big_in
            intro x hx
            have hcomp_x := hconn_im.subset_connectedComponentIn ⟨w_big, mem_connectedComponentIn (hU_far_sub hw_big_in),
              by rw [← hz₀F, F.symm_apply_apply]⟩ hsub_compl ⟨x, hx, rfl⟩
            refine ⟨F.symm x, ⟨hsub_compl ⟨x, hx, rfl⟩, ?_⟩, F.apply_symm_apply x⟩
            rw [connectedComponentIn_eq hcomp_x]; exact hz₀D.2
          obtain ⟨z', hz'D, hz'F⟩ := hsub hw
          rwa [← hz'F, F.symm_apply_apply]
        exact ⟨F.symm w, ⟨hw_D, by rw [F.apply_symm_apply]; exact hw_He.2⟩, F.apply_symm_apply w⟩
    have hconn_im : IsPreconnected (F '' Ω_e) := by rw [hFΩ_eq]; exact isPreconnected_connectedComponentIn
    simpa [F.symm_image_image] using hconn_im.image F.symm F.symm.continuous.continuousOn
  have hΩ_disj_γ₁'' : φ₀ '' Ω_e ⊆ (seedRayClosure γ₁'')ᶜ := by
    rintro _ ⟨z, ⟨hzD, hze⟩, rfl⟩ (⟨u, hu⟩ | ⟨_, him⟩)
    · rcases eq_or_lt_of_le (zero_le u) with rfl | hu0
      · have h0 : γ₁'' 0 = 0 := by simp [γ₁'', hγ₁'0]
        rw [h0] at hu; have hH := hφ₀_act.1.mapsTo hzD; rw [← hu] at hH; simp [H] at hH
      · have hre0 : (F (ψ₀ (γ₁'' u))).re = 0 := by
          dsimp only [γ₁'']
          split_ifs with hle
          · rw [hγ₁'.2.2.2.2 u hle, hγ₁₀_eq u ⟨hu0, hle⟩]
            have hsu_lt' : ((s₀ + u : ℝ≥0) : ℝ≥0∞) < ζ₁ :=
              lt_of_le_of_lt (ENNReal.coe_le_coe.2 (add_le_add_left hle s₀)) (by rwa [hs₀u₁])
            have hr_mem : capClock η₁ ζ₁ (s₀ + u) ∈ Ioc s T :=
              ⟨capClock_capOfRun hL₁ ⟨hs0.le, hs1⟩ ▸
                  capClock_strictMonoOn hreg₁ hi₁ hL₁ hsζ.le hsu_lt'.le (lt_add_of_pos_right s₀ hu0),
               capClock_capOfRun hL₁ ⟨hT0.le, hT1⟩ ▸
                  capClock_mono η₁ ζ₁ (hs₀u₁ ▸ add_le_add_left hle s₀)⟩
            have hη_eq : η₁ (s₀ + u) = a.pos (capClock η₁ ζ₁ (s₀ + u)) :=
              (capClock_run hreg₁ hL₁ hsu_lt'.le).symm
            have hD_mem : η₁ (s₀ + u) ∈ D := by
              rw [hη_eq]
              have hsymm : a.pos (capClock η₁ ζ₁ (s₀ + u)) = F.symm (((R * (capClock η₁ ζ₁ (s₀ + u) / (2 * T)) : ℝ) : ℂ) * Complex.I) :=
                F.injective (by rw [F.apply_symm_apply, hFa_eq _ ⟨hs0.le.trans hr_mem.1.le, hr_mem.2⟩])
              rw [hsymm]; refine hF_I_in_D _ ?_
              rw [hFa_eq s ⟨hs0.le, hsT.le⟩]; simp only [Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
              exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hr_mem.1 (by positivity)) hR
            rw [hψ₀φ₀ _ hD_mem, hη_eq, hFa_eq _ ⟨hs0.le.trans hr_mem.1.le, hr_mem.2⟩]; simp
          · have hD_mem := hF_I_in_D (R / 2 + ((u : ℝ) - (u₁ : ℝ))) (by have : (u₁ : ℝ) < (u : ℝ) := lt_of_not_ge hle; linarith)
            rw [hψ₀φ₀ _ hD_mem, F.apply_symm_apply]; simp
        rw [hu, hψ₀φ₀ z hzD] at hre0
        rw [hre0, mul_zero] at hze; exact lt_irrefl 0 hze
    · have h0 : γ₁'' 0 = 0 := by simp [γ₁'', hγ₁'0]
      rw [h0] at him; have hH := hφ₀_act.1.mapsTo hzD; simp [H] at hH him; linarith
  have hΩ_in_side : ∀ z ∈ Ω_e, match e with
      | .right => φ₀ z ∈ Supp9B.rightSide γ₁''
      | .left => φ₀ z ∈ Supp9B.leftSide γ₁'' := by
    have h0'' : γ₁'' 0 = 0 := by simp [γ₁'', hγ₁'0]
    obtain ⟨Mb, hMb⟩ := (isCompact_Icc.image_of_continuousOn hb_cont).isBounded.subset_closedBall (0 : ℂ)
    let S_far : ℝ := max (max X_big R) (max Mb 0) + |x₀| + M₀ + 10
    let z_far : ℂ := ((x₀ + e.sign * S_far : ℝ) : ℂ) + Complex.I
    have hM₀_nn : 0 ≤ M₀ := by
      have := hψ₀_bdd 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
      exact (norm_nonneg _).trans this
    have hS_ge_R : R < S_far := by linarith [le_max_right X_big R, le_max_left (max X_big R) (max Mb 0), abs_nonneg x₀]
    have hS_ge_X : X_big + |x₀| + M₀ + 5 < S_far := by
      linarith [le_max_left X_big R, le_max_left (max X_big R) (max Mb 0)]
    have hS_ge_Mb : Mb + |x₀| + 5 < S_far := by
      linarith [le_max_left Mb 0, le_max_right (max X_big R) (max Mb 0)]
    have hz_far_F : F z_far = ((e.sign * S_far : ℝ) : ℂ) + Complex.I := by
      have hn : R ≤ ‖z_far - a.pos 0‖ := by
        have hdiff : z_far - a.pos 0 = ((e.sign * S_far : ℝ) : ℂ) + Complex.I := by
          apply Complex.ext <;> simp [z_far, ha0_eq]
        rw [hdiff]
        have h1 : S_far ≤ |(((e.sign * S_far : ℝ) : ℂ) + Complex.I).re| := by
          cases e <;> simp [Side.sign, abs_of_pos (hR.trans hS_ge_R)]
        linarith [Complex.abs_re_le_norm (((e.sign * S_far : ℝ) : ℂ) + Complex.I)]
      rw [hF_id_out _ hn]; apply Complex.ext <;> simp [z_far, ha0_eq]
    have hz_far_Ω : z_far ∈ Ω_e := by
      let ray_far : Set ℂ := (fun r : ℝ => ((x₀ + e.sign * r : ℝ) : ℂ) + Complex.I) '' Ici S_far
      have hray_sub : ray_far ⊆ H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀) := by
        rintro _ ⟨r, hr, rfl⟩
        rw [hη₁_Icc, hη₂_Icc]
        refine ⟨by simp [H], ?_⟩
        rintro (⟨u, hu, he⟩ | ⟨v, hv, he⟩)
        · have hn : R ≤ ‖(((x₀ + e.sign * r : ℝ) : ℂ) + Complex.I) - a.pos 0‖ := by
            have hdiff : (((x₀ + e.sign * r : ℝ) : ℂ) + Complex.I) - a.pos 0 = ((e.sign * r : ℝ) : ℂ) + Complex.I := by
              apply Complex.ext <;> simp [ha0_eq]
            rw [hdiff]
            have h1 : r ≤ |(((e.sign * r : ℝ) : ℂ) + Complex.I).re| := by
              cases e <;> simp [Side.sign, abs_of_pos (hR.trans (hS_ge_R.trans_le hr))]
            linarith [Complex.abs_re_le_norm (((e.sign * r : ℝ) : ℂ) + Complex.I)]
          have h1 := congrArg F he
          rw [hF_id_out _ hn, hFa_eq u ⟨hu.1, hu.2.trans hsT.le⟩] at h1
          have hre := congrArg Complex.re h1; simp [ha0_eq] at hre
          have hr_pos : 0 < r := hR.trans (hS_ge_R.trans_le hr)
          cases e <;> simp [Side.sign] at hre <;> linarith
        · have hle := mem_closedBall_zero_iff.1 (hMb ⟨v, hv, rfl⟩)
          rw [he] at hle
          have h1 : r - |x₀| ≤ |(((x₀ + e.sign * r : ℝ) : ℂ) + Complex.I).re| := by
            simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
            have h2 := abs_sub_abs_le_abs_sub (e.sign * r) (-x₀)
            rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul] at h2
            have hs : |e.sign| = 1 := by cases e <;> simp [Side.sign]
            rw [hs, one_mul, abs_of_pos (hR.trans (hS_ge_R.trans_le hr))] at h2
            linarith
          have h2 := h1.trans ((Complex.abs_re_le_norm _).trans hle)
          linarith [hS_ge_Mb, hr]
      have hray_unbdd : ¬ IsBounded ray_far := fun hb => by
        obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : ℂ)
        let r := max S_far (M + |x₀| + 2)
        have hle := mem_closedBall_zero_iff.1 (hM ⟨r, le_max_left _ _, rfl⟩)
        have h1 : r - |x₀| ≤ ‖((x₀ + e.sign * r : ℝ) : ℂ) + Complex.I‖ := by
          have h2 := abs_sub_abs_le_abs_sub (e.sign * r) (-x₀)
          rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul] at h2
          have hs : |e.sign| = 1 := by cases e <;> simp [Side.sign]
          rw [hs, one_mul, abs_of_pos (hR.trans (hS_ge_R.trans_le (le_max_left _ _)))] at h2
          exact (by simpa using h2).trans (Complex.abs_re_le_norm _)
        linarith [le_max_right S_far (M + |x₀| + 2)]
      refine ⟨⟨hray_sub ⟨S_far, le_rfl, rfl⟩, fun hb => hray_unbdd (hb.subset
        ((isPreconnected_Ici.image _ (by fun_prop : Continuous fun r : ℝ =>
          ((x₀ + e.sign * r : ℝ) : ℂ) + Complex.I).continuousOn).subset_connectedComponentIn ⟨S_far, le_rfl, rfl⟩ hray_sub))⟩, ?_⟩
      rw [hz_far_F]; cases e <;> simp [Side.sign] <;> linarith [hR.trans hS_ge_R]
    have hφ_far_re : X_big ≤ e.sign * (φ₀ z_far).re := by
      have h1 := hψ₀_bdd (φ₀ z_far) (QuantumZipper.H_subset_Hbar (hφ₀_act.1.mapsTo hz_far_Ω.1))
      rw [hψ₀φ₀ z_far hz_far_Ω.1] at h1
      have h2 := (Complex.abs_re_le_norm (z_far - φ₀ z_far)).trans h1
      rw [Complex.sub_re, abs_le] at h2
      cases e <;> simp [Side.sign, z_far] at h2 ⊢ <;> linarith [hS_ge_X, le_abs_self x₀, neg_le_abs x₀]
    have hX_pos : 0 < X_big := by linarith [le_max_right B₁ 0, le_max_left (max B₁ 0) (|x₀| + R + M₀)]
    have hφ_far_side : match e with
        | .right => φ₀ z_far ∈ Supp9B.rightSide γ₁''
        | .left => φ₀ z_far ∈ Supp9B.leftSide γ₁'' := by
      cases e with
      | right =>
        simp only [Side.sign, one_mul] at hφ_far_re
        have hhalf_sub : {w : ℂ | X_big ≤ w.re} ⊆ (seedRayClosure γ₁'')ᶜ := by
          rintro w hw (⟨u, rfl⟩ | ⟨hre, _⟩)
          · linarith [(abs_lt.1 (hγ₁''_re_bdd u)).2]
          · rw [h0''] at hre; simp at hre; linarith
        have hpt_in : (X_big : ℂ) - Complex.I ∈ Supp9B.rightSide γ₁'' :=
          Supp9B.lowerRight_subset_rightSide hP₁''.2.2.1 (by simp [h0'']) ⟨by simp [h0'', hX_pos], by simp⟩
        have hconn := (convex_halfSpace_re_ge X_big).isPreconnected.subset_connectedComponentIn
          (show (X_big : ℂ) - Complex.I ∈ {w : ℂ | X_big ≤ w.re} by simp) hhalf_sub hφ_far_re
        rwa [connectedComponentIn_eq hpt_in] at hconn
      | left =>
        simp only [Side.sign, neg_one_mul] at hφ_far_re
        have hhalf_sub : {w : ℂ | w.re ≤ -X_big} ⊆ (seedRayClosure γ₁'')ᶜ := by
          rintro w hw (⟨u, rfl⟩ | ⟨hre, _⟩)
          · linarith [(abs_lt.1 (hγ₁''_re_bdd u)).1]
          · rw [h0''] at hre; simp at hre; linarith
        have hpt_in : -(X_big : ℂ) - Complex.I ∈ Supp9B.leftSide γ₁'' :=
          Supp9B.lowerLeft_subset_leftSide hP₁''.2.2.1 (by simp [h0'']) ⟨by simp [h0'', hX_pos], by simp⟩
        have hconn := (convex_halfSpace_re_le (-X_big)).isPreconnected.subset_connectedComponentIn
          (show -(X_big : ℂ) - Complex.I ∈ {w : ℂ | w.re ≤ -X_big} by simp) hhalf_sub (by linarith)
        rwa [connectedComponentIn_eq hpt_in] at hconn
    have hφΩ_conn : IsPreconnected (φ₀ '' Ω_e) :=
      hΩ_conn.image φ₀ (hφ₀_act.2.1.continuousOn.mono fun _ h => h.1)
    intro z hz
    have hcomp := hφΩ_conn.subset_connectedComponentIn ⟨z_far, hz_far_Ω, rfl⟩ hΩ_disj_γ₁'' ⟨z, hz, rfl⟩
    cases e with
    | right => rwa [connectedComponentIn_eq hφ_far_side] at hcomp
    | left => rwa [connectedComponentIn_eq hφ_far_side] at hcomp
  have hagree_12 : ∀ u ≤ u₁, γ₁'' u = γ₁' u := fun u hu => if_pos hu
  have hagree_21 : ∀ u ≤ u₁, γ₁' u = γ₁'' u := fun u hu => (if_pos hu).symm
  have hL_12 := Supp9B.eventually_mem_leftSide_of_eqOn hP₁ hP₁'' (by simp [hγ₁'0]) hagree_12 hu₁_pos
  have hL_21 := Supp9B.eventually_mem_leftSide_of_eqOn hP₁'' hP₁ (by simp [γ₁'', hγ₁'0]) hagree_21 hu₁_pos
  rw [hγ₁'0] at hL_12
  rw [show γ₁'' 0 = 0 by simp [γ₁'', hγ₁'0]] at hL_21
  have htail_miss : ∀ᶠ w in 𝓝 (0 : ℂ), w ∉ γ₁' '' Ici u₁ := by
    have hcl : IsClosed (γ₁' '' Ici u₁) := Supp9B.isClosed_image hP₁ isClosed_Ici
    have h0_not : (0 : ℂ) ∉ γ₁' '' Ici u₁ := by
      rintro ⟨u, hu, he⟩
      have := hγ₁'.2.1 (he.trans hγ₁'0.symm)
      exact hu₁_pos.ne' (le_antisymm (this ▸ hu) (zero_le _))
    exact hcl.isOpen_compl.mem_nhds h0_not
  have hside_near0 : ∀ᶠ w in 𝓝 (0 : ℂ), match e with
      | .right => w ∈ Supp9B.rightSide γ₁'' → w ∈ Supp9B.rightSide γ₁'
      | .left => w ∈ Supp9B.leftSide γ₁'' → w ∈ Supp9B.leftSide γ₁' := by
    filter_upwards [hL_12, hL_21, htail_miss] with w h12 h21 hnt
    cases e with
    | right =>
      intro hR''
      have hnotS'' : w ∉ seedRayClosure γ₁'' := connectedComponentIn_subset _ _ hR''
      have hnotS' : w ∉ seedRayClosure γ₁' := by
        rintro (⟨u, rfl⟩ | ⟨hre, him⟩)
        · by_cases hu : u ≤ u₁
          · exact hnotS'' (Or.inl ⟨u, hagree_12 u hu⟩)
          · exact hnt ⟨u, le_of_not_ge hu, rfl⟩
        · exact hnotS'' (Or.inr ⟨by simpa [γ₁'', hγ₁'0] using hre, by simpa [γ₁'', hγ₁'0] using him⟩)
      have hnotL' : w ∉ Supp9B.leftSide γ₁' := fun hL' =>
        Set.disjoint_left.1 (Supp9B.disjoint_leftSide_rightSide hP₁'' (by simp [γ₁'', hγ₁'0])) (h12 hL') hR''
      have hmem : w ∈ Supp9B.leftSide γ₁' ∪ Supp9B.rightSide γ₁' :=
        Supp9B.compl_seedRayClosure_eq hP₁ (by simp [hγ₁'0]) ▸ hnotS'
      exact hmem.resolve_left hnotL'
    | left => exact h21
  have hφ_near : ∀ᶠ z in 𝓝[D] (η₁ s₀), match e with
      | .right => φ₀ z ∈ Supp9B.rightSide γ₁'' → φ₀ z ∈ Supp9B.rightSide γ₁'
      | .left => φ₀ z ∈ Supp9B.leftSide γ₁'' → φ₀ z ∈ Supp9B.leftSide γ₁' :=
    hφ₀_act.2.2.1.eventually hside_near0
  rw [eventually_nhdsWithin_iff] at hφ_near
  have hcb_t : ContinuousAt b.pos t := hb_cb.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hbt_eq : b.pos t = η₁ s₀ := hpos_eq.symm.trans hp_eq
  have hq_near_p : ∀ᶠ q in 𝓝[>] t,
      (b.pos q ∈ D → match e with
        | .right => φ₀ (b.pos q) ∈ Supp9B.rightSide γ₁'' → φ₀ (b.pos q) ∈ Supp9B.rightSide γ₁'
        | .left => φ₀ (b.pos q) ∈ Supp9B.leftSide γ₁'' → φ₀ (b.pos q) ∈ Supp9B.leftSide γ₁') :=
    (hcb_t.tendsto.mono_left nhdsWithin_le_nhds).eventually (hbt_eq ▸ hφ_near)
  let t_old : ℝ := max 0 (t - db / 2)
  have ht_old_lt : t_old < t := max_lt ht0 (by linarith)
  have hKold_closed : IsClosed (b.pos '' Icc 0 t_old) :=
    (isCompact_Icc.image_of_continuousOn (hb_cont.mono (Icc_subset_Icc_right ht_old_lt.le))).isClosed
  have hbt_not_Kold : b.pos t ∉ b.pos '' Icc 0 t_old := by
    rintro ⟨r, hr, he⟩
    exact (hr.2.trans_lt ht_old_lt).ne (hb_gate.2.2.1 ⟨hr.1, hr.2.trans ht_old_lt.le⟩ ⟨ht0.le, le_rfl⟩ he)
  have hq_small : ∀ᶠ q in 𝓝[>] t,
      q < min (min (t + db / 2) 1) (capClock η₂ ζ₂ v_hi) ∧ b.pos q ∈ H ∧ b.pos q ∉ b.pos '' Icc 0 t_old := by
    have ht_lt_vhi : t < capClock η₂ ζ₂ v_hi :=
      capClock_capOfRun hL₂ ⟨ht0.le, ht1⟩ ▸ capClock_strictMonoOn hreg₂ hi₂ hL₂ htζ.le hv_2.le ht₀_lt_vhi
    have hlt : t < min (min (t + db / 2) 1) (capClock η₂ ζ₂ v_hi) := lt_min (lt_min (by linarith) ht1) ht_lt_vhi
    have hH_t : b.pos t ∈ H := hb_gate.2.2.2 ⟨ht0, le_rfl⟩
    exact ((Ioo_mem_nhdsGT hlt).and ((hcb_t.tendsto.mono_left nhdsWithin_le_nhds).eventually
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hH_t))).and
      ((hcb_t.tendsto.mono_left nhdsWithin_le_nhds).eventually (hKold_closed.isOpen_compl.mem_nhds hbt_not_Kold)) |>.mono
      fun _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
  filter_upwards [hq_near_p, hq_small, self_mem_nhdsWithin] with q hq_side ⟨hq_lt, hqH, hq_not_old⟩ hq_gt
  rw [hheight_iff]
  by_contra hpos; push_neg at hpos
  have hq_lt1 : q < 1 := hq_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hq_lt_vhi : q < capClock η₂ ζ₂ v_hi := hq_lt.trans_le (min_le_right _ _)
  have hq_lt_db : q < t + db / 2 := hq_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hq_cap_gt : t₀ < capOfRun η₂ ζ₂ hL₂ q :=
    capOfRun_strictMonoOn hL₂ ⟨ht0.le, ht1⟩ ⟨ht0.le.trans hq_gt.le, hq_lt1⟩ hq_gt
  have hq_cap_le : capOfRun η₂ ζ₂ hL₂ q ≤ v_hi :=
    capOfRun_capClock hreg₂ hi₂ hpos₂ hL₂ hv_2 ▸
      (capOfRun_strictMonoOn hL₂).monotoneOn ⟨ht0.le.trans hq_gt.le, hq_lt1⟩
        ⟨(capClock_mem η₂ ζ₂ v_hi).1, (capClock_lt_one hreg₂ hi₂ hpos₂ hv_2.le).2 hv_2⟩ hq_lt_vhi.le
  have hq_cap_lt_ζ₂ : (capOfRun η₂ ζ₂ hL₂ q : ℝ≥0∞) < ζ₂ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hq_cap_le) hv_2
  have hbq_eq : b.pos q = η₂ (capOfRun η₂ ζ₂ hL₂ q) :=
    completedTrace_val_of_lt hreg₂ hi₂ hpos₂ hL₂ (ht0.le.trans hq_gt.le) hq_lt1
  let v : ℝ≥0 := capOfRun η₂ ζ₂ hL₂ q - t₀
  have hv_le : v ≤ v₁ := tsub_le_tsub_right hq_cap_le t₀
  have ht₀v : t₀ + v = capOfRun η₂ ζ₂ hL₂ q := add_tsub_cancel_of_le hq_cap_gt.le
  have hbq_clD : b.pos q ∈ closure D := by
    rw [hbq_eq, ← ht₀v]; exact (hγ₂₀ v (by rwa [ht₀v])).1
  have hbq_not_K : b.pos q ∉ η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀ := by
    rw [hη₁_Icc, hη₂_Icc]
    rintro (⟨u, hu, he⟩ | ⟨r, hr, he⟩)
    · have hre : (F (b.pos q)).re = 0 := by rw [← he, hFa_eq u ⟨hu.1, hu.2.trans hsT.le⟩]; simp
      rw [hre, mul_zero] at hpos; exact lt_irrefl 0 hpos
    · by_cases hro : r ≤ t_old
      · exact hq_not_old ⟨r, ⟨hr.1, hro⟩, he⟩
      · push_neg at hro
        have hr_db : r ∈ Icc (t - db) (t + db) :=
          ⟨by linarith [le_max_right 0 (t - db / 2)], by linarith [hr.2]⟩
        have hq_db : q ∈ Icc (t - db) (t + db) := ⟨by linarith, by linarith⟩
        exact (hr.2.trans_lt hq_gt).ne (hb_inj hr_db hq_db he)
  -- `b.pos q ∈ closure D ∩ (H \ K)` implies `b.pos q ∈ D` (since `H \ K` is open and `D` is a connected component of `H \ K`)!
  have hbq_D : b.pos q ∈ D := by
    have hK_cl : IsClosed (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀) :=
      (isCompact_Icc.image_of_continuousOn hc₁).isClosed.union (isCompact_Icc.image_of_continuousOn hc₂).isClosed
    have hopen_HK : IsOpen (H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀)) :=
      (isOpen_lt continuous_const Complex.continuous_im).sdiff hK_cl
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hopen_HK (b.pos q) ⟨hqH, hbq_not_K⟩
    obtain ⟨w, hwD, hwball⟩ := Metric.mem_closure_iff.1 hbq_clD δ hδ
    have hconn_w : b.pos q ∈ connectedComponentIn (H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀)) w :=
      (convex_ball (b.pos q) δ).isPreconnected.subset_connectedComponentIn (by simpa [Metric.mem_ball, dist_comm] using hwball)
        hδ_sub (Metric.mem_ball_self hδ)
    refine ⟨⟨hqH, hbq_not_K⟩, ?_⟩
    rw [connectedComponentIn_eq hconn_w]; exact hwD.2
  have hbq_Ω : b.pos q ∈ Ω_e := ⟨hbq_D, hpos⟩
  have hφ_eq_γ₂ : φ₀ (b.pos q) = γ₂₀ v := by
    have hlim1 := (hγ₂₀ v (by rwa [ht₀v])).2
    rw [ht₀v, ← hbq_eq] at hlim1
    have hlim2 : Tendsto φ₀ (𝓝[D] (b.pos q)) (𝓝 (φ₀ (b.pos q))) :=
      (hφ₀_act.2.1.continuousOn _ hbq_D).tendsto
    haveI : (𝓝[D] (b.pos q)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hbq_D)
    exact tendsto_nhds_unique hlim2 hlim1
  have h1 := hΩ_in_side (b.pos q) hbq_Ω
  have h2 := hq_side hbq_D
  cases e with
  | right => exact hforbid v hv_le (hφ_eq_γ₂ ▸ h2 h1)
  | left => exact hforbid v hv_le (hφ_eq_γ₂ ▸ h2 h1)

/-- Wrapper of `closed_opp_of_crossesFromRightAt_core` taking `a.firstAt b T s t`. -/
theorem closed_opp_of_crossesFromRightAt {k α β : ℝ} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    (hreg₁ : N5_2.Regular η₁ ζ₁) (hreg₂ : N5_2.Regular η₂ ζ₂)
    (hi₁ : InjOn η₁ {u | (u : ℝ≥0∞) ≤ ζ₁}) (hi₂ : InjOn η₂ {u | (u : ℝ≥0∞) ≤ ζ₂})
    (hpos₁ : 0 < ζ₁) (hpos₂ : 0 < ζ₂)
    (hHbar₁ : ∀ u : ℝ≥0, (u : ℝ≥0∞) < ζ₁ → 0 ≤ (η₁ u).im)
    (hHbar₂ : ∀ v : ℝ≥0, (v : ℝ≥0∞) < ζ₂ → 0 ≤ (η₂ v).im)
    {T s t : ℝ} {e : Side}
    (ha_gate : (boundaryPassage k α (completedTrace η₁ ζ₁)).gateArc T)
    (hb_gate : (boundaryPassage k β (completedTrace η₂ ζ₂)).gateArc t)
    (hfa : (boundaryPassage k α (completedTrace η₁ ζ₁)).firstAt
      (boundaryPassage k β (completedTrace η₂ ζ₂)) T s t)
    (ha0_real : ((boundaryPassage k α (completedTrace η₁ ζ₁)).pos 0).im = 0)
    (hb0_real : ((boundaryPassage k β (completedTrace η₂ ζ₂)).pos 0).im = 0)
    (hxy : 0 < e.sign * (((boundaryPassage k β (completedTrace η₂ ζ₂)).pos 0).re -
        ((boundaryPassage k α (completedTrace η₁ ζ₁)).pos 0).re))
    (hcross : match e with
      | .right => CrossesFromRightAt η₂ ζ₂
          (capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) t) η₁ ζ₁
          (capOfRun η₁ ζ₁ (N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁) s)
      | .left => CrossesFromRightAt η₁ ζ₁
          (capOfRun η₁ ζ₁ (N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁) s) η₂ ζ₂
          (capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) t))
    {R : ℝ} {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ}
    (hR : 0 < R) (hPL : PairLift univ F L)
    (hF_R : ∀ x : ℝ, (F x).im = 0) (hF_Rmono : StrictMono (fun x : ℝ => (F x).re))
    (hF_H : MapsTo F H H) (hF_id_out : ∀ z, R ≤ ‖z - (boundaryPassage k α (completedTrace η₁ ζ₁)).pos 0‖ →
      F z = z - (boundaryPassage k α (completedTrace η₁ ζ₁)).pos 0)
    (hFa_eq : ∀ u ∈ Icc 0 T, F ((boundaryPassage k α (completedTrace η₁ ζ₁)).pos u) =
      ((R * (u / (2 * T)) : ℝ) : ℂ) * Complex.I)
    (hFb_quad : ∀ v ∈ Ico 0 t, 0 < e.sign * (F ((boundaryPassage k β (completedTrace η₂ ζ₂)).pos v)).re) :
    let a := boundaryPassage k α (completedTrace η₁ ζ₁)
    let b := boundaryPassage k β (completedTrace η₂ ζ₂)
    ∃ F₀ : Flattening, F₀.straight a s ∧ ∀ᶠ q in 𝓝[>] t, 0 ≤ F₀.height e.opp b q := by
  obtain ⟨db, hdb, _, hb_cb, hb_inj, _⟩ := hfa.2.2.2.1.1
  exact closed_opp_of_crossesFromRightAt_core hreg₁ hreg₂ hi₁ hi₂ hpos₁ hpos₂ hHbar₁ hHbar₂ ha_gate hb_gate
    hfa.2.2.1.2.1.1.1 hfa.2.1 hfa.2.2.2.2.1 hdb hb_cb hb_inj ha0_real hb0_real hxy
    hcross hR hPL hF_R hF_Rmono hF_H hF_id_out hFa_eq hFb_quad

end IGBlueprint.Lib.N27_3
