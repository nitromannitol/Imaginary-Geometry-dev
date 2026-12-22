import IGBlueprint.Lib.N22_1FinIota
import IGBlueprint.Lib.N22_1FinMean

/-!
# Node 22.1: the pieces of a test chosen from the past

For a stop of the plane ray whose trace stays in a compact subset of `O`, every test `φ` of `U` is
a sum `χ + ξ + Lθ` with pieces chosen from the past at the stop: `θ` avoids the trace, `χ` lives in
`O` and has small Green norm off the trace, `ξ` has small Green norm in `U` (`exists_pieces`).
Along these pieces the grounded mean and the Green form of `φ` are limits (`piece_lim`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {U O : Window} {m : ℂ → ℝ} {p : Seed} {ν : Measure (PlanePair p)}

/-- The pieces of the test `φ`. -/
structure Pieces (ν : Measure (PlanePair p)) (τ : PlaneRay → ℝ) (U O : Window) (K : Set ℂ)
    (φ : Test U) where
  θ : ℕ → ℕ → zsSub (U : Set ℂ)
  χ : ℕ → ℕ → TestC
  ξ : ℕ → ℕ → TestC
  W : Set ℂ
  ι : ℕ → PlanePair p → ℕ
  opn : IsOpen W
  sub : K ⊆ W
  sum : ∀ k j, φ = toW U (χ k j) + toW U (ξ k j) + cmTestOn (θ k j)
  sχ : ∀ k j, tsupport (χ k j) ⊆ points O
  sξ : ∀ k j, tsupport (ξ k j) ⊆ points U
  zξ : ∀ k j, ∀ z ∈ W, ξ k j z = 0
  gξ : ∀ k j, greenCov (points U) (ξ k j) (ξ k j) ≤ (1 / 8) ^ (k + j)
  mι : ∀ k, Measurable[Fst ν τ] (ι k)
  good : ∀ᵐ x ∂ν, ∀ k, tsupport (θ k (ι k x)).1 ⊆ x.1.outside (τ x.1) ∧
    greenCov (x.1.outside (τ x.1)) (χ k (ι k x)) (χ k (ι k x)) ≤ (1 / 4) ^ k

theorem coe_toW {φ : TestC} (h : tsupport φ ⊆ points U) : (toW U φ : ℂ → ℝ) = φ :=
  funext (toW_apply h)

theorem exists_pieces (hp : p.good) (hJ : PlanePrescription p ν) (hU : properData U m)
    (hOU : insideCompactly O U) {K : Set ℂ} (hK : IsCompact K) (hKO : K ⊆ points O)
    {τ : PlaneRay → ℝ} {M : PlanePair p → PlaneField} {n : PlanePair p → ℤ} (h : StopData ν τ M n)
    (hτ : ∀ᵐ x ∂ν, x.1.trace (τ x.1) ⊆ K) (φ : Test U) : Nonempty (Pieces ν τ U O K φ) := by
  have := hJ.1
  have hOU' : points O ⊆ points U := subset_closure.trans hOU.2
  let φ' : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  obtain ⟨θ, χ, ξ, W, hW, hKW, hsum, hχ, hξ, hzξ, hgξ, hgood⟩ := exists_dict
    (anch_of_adm hU.1.2 hU.1.1) hU.1.1 hK O.isOpen hKO hOU' φ' φ.tsupport_subset
  -- the good events
  have hS : ∀ k j, ∃ S, MeasurableSet[Fst ν τ] S ∧ ∀ᵐ x ∂ν, x ∈ S ↔
      (tsupport (θ k j).1 ⊆ x.1.outside (τ x.1) ∧
        greenCov (x.1.outside (τ x.1)) (χ k j) (χ k j) ≤ (1 / 4) ^ k) := fun k j => by
    obtain ⟨S, hS, hSm⟩ := miss_set hp hJ h.stop (isClosed_tsupport (θ k j).1)
    have hv := (cg_index (F := hist τ) (r_pos hp) measurable_snd.aemeasurable h.green
      (ae_pit hp hJ τ) (χ k j)).vm
    have hT : MeasurableSet[Fst ν τ] {x | hv.mk _ x ≤ (1 / 4) ^ k} :=
      hv.stronglyMeasurable_mk.measurable measurableSet_Iic
    refine ⟨S ∩ {x | hv.mk _ x ≤ (1 / 4) ^ k}, @MeasurableSet.inter _ (Fst ν τ) _ _ hS hT, ?_⟩
    filter_upwards [hSm, hv.ae_eq_mk] with x h1 h2
    rw [mem_inter_iff, h1, mem_setOf_eq, ← h2]
  choose S hSm hSe using hS
  choose ι hι hιS using fun k => exists_first (F := Fst ν τ) (hSm k)
  refine ⟨⟨θ, χ, ξ, W, ι, hW, hKW, fun k j => ?_, hχ, hξ, hzξ, hgξ, hι, ?_⟩⟩
  · ext z
    show φ' z = toW U (χ k j) z + toW U (ξ k j) z + lapT (θ k j) z
    rw [toW_apply ((hχ k j).trans hOU'), toW_apply (hξ k j), hsum k j]
    rfl
  · filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 (hSe k), ae_pit hp hJ τ, hτ] with x h1 h2 h3 k
    have e : (x.1.outside (τ x.1))ᶜ = x.1.trace (τ x.1) := compl_compl _
    obtain ⟨j, hj⟩ := hgood _ h2.closed h2.conn h2.zero h2.pt (by rw [e]; exact h3) k
    rw [compl_compl] at hj
    exact (h1 k _).1 (hιS k x ⟨j, (h1 k j).2 ⟨hj.1, hj.2.1⟩⟩)

section Lim

variable {τ : PlaneRay → ℝ} {K : Set ℂ} {φ : Test U}

/-- The value of the mean read from the pieces. -/
def Pieces.val (P : Pieces ν τ U O K φ) (m : ℂ → ℝ) (M : PlanePair p → PlaneField) (k : ℕ)
    (x : PlanePair p) : ℝ := M x (P.χ k (P.ι k x)) + ∫ z, m z * toW U (P.ξ k (P.ι k x)) z

/-- The exponent read from the pieces. -/
def Pieces.ex (P : Pieces ν τ U O K φ) (k j : ℕ) : ℝ :=
  -(gradEnergy (P.θ k j).1 / 2) - ∫ z, (toW U (P.χ k j) + toW U (P.ξ k j)) z * (P.θ k j).1 z

/-- **The Green form of the test from the pieces.** -/
theorem Pieces.ex_eq (P : Pieces ν τ U O K φ) (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (hOU : points O ⊆ points U) {e : PlaneRay} {s : ℝ} (hc : IsClosed (e.trace s))
    (hne : (points U \ e.trace s).Nonempty) {k j : ℕ}
    (hθ : tsupport (P.θ k j).1 ⊆ e.outside s) :
    P.ex k j = -(greenCov (points U \ e.trace s) φ φ / 2) +
      greenCov (points U \ e.trace s) (P.χ k j + P.ξ k j : TestC) (P.χ k j + P.ξ k j : TestC) / 2 := by
  let A : Opens ℂ := N26_1Fin.sv U _ hc
  have hA : Anch A := (anch_of_adm hU hUne).mono (N26_1Fin.sv_le hc)
  let θ' : zsSub (A : Set ℂ) := ⟨(P.θ k j).1, (P.θ k j).2.1, (P.θ k j).2.2.1,
    fun z hz => ⟨(P.θ k j).2.2.2 hz, hθ hz⟩⟩
  have h1 := gc_add_lap hA hne (P.χ k j + P.ξ k j) θ'
  have e1 : (φ : ℂ → ℝ) = (P.χ k j + P.ξ k j + lapT θ' : TestC) := by
    funext z
    refine (DFunLike.congr_fun (P.sum k j) z).trans ?_
    show toW U (P.χ k j) z + toW U (P.ξ k j) z + _ = P.χ k j z + P.ξ k j z + _
    rw [toW_apply ((P.sχ k j).trans hOU), toW_apply (P.sξ k j)]
    rfl
  have e2 : ∫ z, (toW U (P.χ k j) + toW U (P.ξ k j)) z * (P.θ k j).1 z =
      ∫ z, θ'.1 z * (P.χ k j + P.ξ k j : TestC) z :=
    integral_congr_ae (Eventually.of_forall fun z => by
      show (toW U (P.χ k j) z + toW U (P.ξ k j) z) * (P.θ k j).1 z =
        (P.θ k j).1 z * (P.χ k j z + P.ξ k j z)
      rw [toW_apply ((P.sχ k j).trans hOU), toW_apply (P.sξ k j)]; ring)
  have e3 : greenCov (points U \ e.trace s) φ φ =
      greenCov (A : Set ℂ) (P.χ k j + P.ξ k j + lapT θ' : TestC)
        (P.χ k j + P.ξ k j + lapT θ' : TestC) := by rw [e1]; rfl
  unfold Pieces.ex
  rw [e2, e3, h1, en_eq_grad θ'.2]
  show _ = _ + greenCov (A : Set ℂ) _ _ / 2
  ring

/-- **The limits along the pieces.** -/
theorem piece_lim (hp : p.good) (hJ : PlanePrescription p ν) (hU : properData U m)
    (hOU : insideCompactly O U) (hKO : K ⊆ points O) {ψ : ℂ → ℝ} (hψ : plateau (points O) U ψ 1)
    {M : PlanePair p → PlaneField} {n : PlanePair p → ℤ} (h : StopData ν τ M n)
    (hτ : ∀ᵐ x ∂ν, x.1.trace (τ x.1) ⊆ K) (P : Pieces ν τ U O K φ) :
    ∀ᵐ x ∂ν, Tendsto (fun k => P.ex k (P.ι k x)) atTop
        (𝓝 (-(greenCov (points U \ x.1.trace (τ x.1)) φ φ / 2))) ∧
      (∀ k, P.ex k (P.ι k x) ≤ 2) ∧
      ∀ G : Fld U, IsGrd (x.1.addIndex (n x)) p (τ x.1) m (pl_smooth hψ) (M x) G →
        Tendsto (fun k => P.val m M k x) atTop (𝓝 (G φ)) := by
  have hOU' : points O ⊆ points U := subset_closure.trans hOU.2
  filter_upwards [P.good, hτ, ae_pit hp hJ τ, hJ.2.2.1, h.rep] with x hx hxK hpit hadm hrep
  have hc := isCompact_trace_of_admissible hadm (τ x.1)
  have hUne : (points U).Nonempty := hU.1.1
  have hZ := hU.1.2
  have hAnU := anch_of_adm hZ hUne
  let A : Opens ℂ := N26_1Fin.sv U _ hc.isClosed
  have hA : Anch A := hAnU.mono (N26_1Fin.sv_le hc.isClosed)
  have hAne : (A : Set ℂ).Nonempty := ne_diff (U := U) hUne hc ((hxK.trans hKO).trans hOU')
  have hAo : A ≤ hpit.op := fun z hz => hz.2
  -- the small Green norms
  set u : ℕ → ℝ := fun k => greenCov (points U \ x.1.trace (τ x.1))
    (P.χ k (P.ι k x) + P.ξ k (P.ι k x) : TestC) (P.χ k (P.ι k x) + P.ξ k (P.ι k x) : TestC) with hu
  have hu0 : ∀ k, 0 ≤ u k := fun k => gc_nonneg hA hAne _
  have hu1 : ∀ k, u k ≤ 4 * (1 / 4) ^ k := fun k => by
    have h1 := gc_add_le hA hAne (P.χ k (P.ι k x)) (P.ξ k (P.ι k x))
    have h2 := gc_mono hpit.anch hpit.ne hA hAo hAne (P.χ k (P.ι k x))
    have h3 := gc_mono hAnU hUne hA (N26_1Fin.sv_le hc.isClosed) hAne (P.ξ k (P.ι k x))
    have h4 := (hx k).2
    have h5 := P.gξ k (P.ι k x)
    have h6 : ((1 : ℝ) / 8) ^ (k + P.ι k x) ≤ (1 / 4) ^ k :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    have h2' : greenCov (A : Set ℂ) (P.χ k (P.ι k x)) (P.χ k (P.ι k x)) ≤ (1 / 4) ^ k := h2.trans h4
    have h3' : greenCov (A : Set ℂ) (P.ξ k (P.ι k x)) (P.ξ k (P.ι k x)) ≤ (1 / 4) ^ k :=
      h3.trans (h5.trans h6)
    refine h1.trans ?_
    linarith
  have hg : Tendsto (fun k : ℕ => ((1 : ℝ) / 4) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu2 : Tendsto u atTop (𝓝 0) :=
    squeeze_zero hu0 hu1 (by simpa using hg.const_mul 4)
  have hex : ∀ k, P.ex k (P.ι k x) =
      -(greenCov (points U \ x.1.trace (τ x.1)) φ φ / 2) + u k / 2 := fun k =>
    P.ex_eq hZ hUne hOU' hc.isClosed hAne (hx k).1
  have hφ0 : 0 ≤ greenCov (points U \ x.1.trace (τ x.1)) φ φ :=
    N26_1Fin.greenCov_nonneg hZ (N26_1Fin.sv_le hc.isClosed) φ
  refine ⟨?_, fun k => ?_, fun G hG => ?_⟩
  · simp only [hex]
    have := (hu2.div_const 2).const_add (-(greenCov (points U \ x.1.trace (τ x.1)) φ φ / 2))
    simpa using this
  · rw [hex]
    have h1 := hu1 k
    have h2 : ((1 : ℝ) / 4) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · -- the lifted ray
    set e := x.1.addIndex (n x) with he
    have htr : e.trace (τ x.1) = x.1.trace (τ x.1) := rfl
    have hop : IsOpen (x.1.outside (τ x.1)) := hc.isClosed.isOpen_compl
    have hbk := N26_1Fin.hasBanks_addIndex x.1 (n x) p hp.1 hrep.1 hop
    have hψ' : plateau (e.trace (τ x.1)) U ψ 1 := by
      obtain ⟨V, hV, hOV, h1⟩ := hψ.2.2.2
      exact ⟨hψ.1, hψ.2.1, hψ.2.2.1, V, hV, (hxK.trans hKO).trans hOV, h1⟩
    have hψ1 : ∀ z ∈ points O, ψ z = 1 := by
      obtain ⟨V, hV, hOV, h1⟩ := hψ.2.2.2
      exact fun z hz => h1 (hOV hz)
    have hM : Represents (M x) (e.outside (τ x.1)) (e.mean p (τ x.1)) := fun φ hφ => by
      rw [hrep.2 φ hφ]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show _ * φ z = _ * φ z
      by_cases hz : φ z = 0
      · rw [hz, mul_zero, mul_zero]
      · rw [N26_1Fin.mean_addIndex x.1 (n x) p hp.1 hrep.1 (hφ (subset_tsupport _ hz))]
    obtain ⟨C, hC, hcl⟩ := grd_close (e := e) hc.isClosed hU.2.2.2.2 hbk.1 hZ hUne hψ' hM hG hc
      P.opn (hxK.trans P.sub)
    have h1 : ∀ k, |P.val m M k x - G φ| ≤ C * (√((1 / 4) ^ k) + √(u k)) := fun k => by
      set j := P.ι k x
      have h2 := hcl (toW U (P.χ k j)) (toW U (P.ξ k j)) (P.θ k j) (hx k).1 (fun z hz => by
        rw [toW_apply ((P.sχ k j).trans hOU')] at hz
        exact hψ1 z (P.sχ k j (subset_tsupport _ hz))) fun z hz => by
          rw [toW_apply (P.sξ k j)]; exact P.zξ k j z hz
      rw [← P.sum k j, abs_sub_comm] at h2
      have e1 : restrictField U (M x) (toW U (P.χ k j)) = M x (P.χ k j) := by
        rw [N2_3R.restrictField_apply le_top]
        congr 1
        ext z
        rw [N4_7.asTest_apply le_top, toW_apply ((P.sχ k j).trans hOU')]
      rw [e1] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (le_of_eq ?_)) hC)
      · refine Real.sqrt_le_sqrt ?_
        rw [coe_toW (P.sξ k j)]
        exact (P.gξ k j).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.le_add_right _ _)).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _))
      · have : ((toW U (P.χ k j) + toW U (P.ξ k j) : Test U) : ℂ → ℝ) =
            (P.χ k j + P.ξ k j : TestC) := by
          funext z
          show toW U (P.χ k j) z + toW U (P.ξ k j) z = P.χ k j z + P.ξ k j z
          rw [toW_apply ((P.sχ k j).trans hOU'), toW_apply (P.sξ k j)]
        rw [this]; rfl
    have h3 : Tendsto (fun k => C * (√((1 / 4) ^ k) + √(u k))) atTop (𝓝 0) := by
      have h4 := ((hg.sqrt.add hu2.sqrt).const_mul C)
      simpa using h4
    have h5 := squeeze_zero_norm (f := fun k => P.val m M k x - G φ) h1 h3
    simpa using h5.add_const (G φ)

end Lim

end IGBlueprint.Lib.N22_1Fin
