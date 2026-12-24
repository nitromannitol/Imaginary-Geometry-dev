import IGBlueprint.Lib.N79_1FedRtdPts
import IGBlueprint.Lib.N79_1FedBas

/-!
# `RootDoor` of node 79.1: the past of the path in its own clock

`past_eq`: up to each time before `t` there is a rational radial time after it, whose past is a piece of the path which ends before `t`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1FedRtd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {I : AnnularCut} {x : ℝ} {r : Radial} {A : Curve}

/-- **The past at a rational time.** -/
theorem past_eq (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (h : RefLine I x r A) {t₀ t : ℝ} (h0 : 0 ≤ t₀) (h1 : t₀ < t) (h2 : t ≤ 1) :
    ∃ (s : ℚ≥0) (σ : ℝ), t₀ < σ ∧ σ < t ∧ Past I x r s = A.run '' Icc 0 σ := by
  obtain ⟨τ, Pt, hp⟩ := RefLine.path h
  obtain ⟨φ, hφ⟩ := hp.clock
  have hτ : (0:ℝ) < τ := by exact_mod_cast hp.pos
  set u₀ : unitInterval := ⟨t₀, h0, h1.le.trans h2⟩ with hu₀
  set u : unitInterval := ⟨t, h0.trans h1.le, h2⟩ with hu
  have h3 : (φ u₀ : ℝ) < φ u := φ.strictMono (show u₀ < u from h1)
  have h4 : ((φ u₀ : ℝ).toNNReal * τ) < ((φ u : ℝ).toNNReal * τ) := by
    refine mul_lt_mul_of_pos_right ?_ hp.pos
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg (φ u₀).2.1).2 h3
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℚ≥0, (φ u₀ : ℝ).toNNReal * τ < (s : ℝ≥0) ∧ (s : ℝ≥0) < (φ u : ℝ).toNNReal * τ := by
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show (((φ u₀ : ℝ).toNNReal * τ : ℝ≥0) : ℝ) < (((φ u : ℝ).toNNReal * τ : ℝ≥0) : ℝ) from by exact_mod_cast h4)
    have hq : 0 ≤ q := by exact_mod_cast (NNReal.coe_nonneg _).trans q1.le
    lift q to ℚ≥0 using hq
    exact ⟨q, by exact_mod_cast q1, by exact_mod_cast q2⟩
  have hsτ : (s : ℝ≥0) ≤ τ := hs2.le.trans (hp.mul_le (φ u).2).2
  have hv : ((s : ℝ≥0) : ℝ) / τ ∈ unitInterval := ⟨by positivity, (div_le_one hτ).2 (by exact_mod_cast hsτ)⟩
  set v : unitInterval := ⟨((s : ℝ≥0) : ℝ) / τ, hv⟩ with hvd
  have hvs : (v : ℝ).toNNReal * τ = s := by
    show (((s : ℝ≥0) : ℝ) / τ).toNNReal * τ = s
    rw [Real.toNNReal_div (by positivity), Real.toNNReal_coe, Real.toNNReal_coe, div_mul_cancel₀ _ hp.pos.ne']
  have hlt : ∀ {a b : unitInterval}, (a : ℝ).toNNReal * τ < (b : ℝ).toNNReal * τ → a < b := fun {a b} hab => by
    have := lt_of_mul_lt_mul_right hab (zero_le (a := τ))
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg a.2.1).1 this
  have hσ : φ (φ.symm v) = v := φ.apply_symm_apply v
  refine ⟨s, φ.symm v, ?_, ?_, ?_⟩
  · have := (φ.lt_symm_apply (x := u₀) (y := v)).2 (hlt (by rw [hvs]; exact hs1))
    exact this
  · have := (φ.symm_apply_lt (x := u) (y := v)).2 (hlt (by rw [hvs]; exact hs2))
    exact this
  · ext w
    constructor
    · rintro ⟨A', τ', Pt', hp', q, q1, q2, rfl⟩
      have hqτ : q ≤ τ := q1.trans hsτ
      have e : Pt' q = Pt q := by
        rcases le_total τ τ' with hl | hl
        · exact (path_eq hI ht hA hp hp' hl ⟨zero_le, hqτ⟩).symm
        · exact path_eq hI ht hA hp' hp hl ⟨zero_le, q2⟩
      have hq : (q : ℝ) / τ ∈ unitInterval := ⟨by positivity, (div_le_one hτ).2 (by exact_mod_cast hqτ)⟩
      set b : unitInterval := ⟨(q : ℝ) / τ, hq⟩ with hb
      have hbq : (b : ℝ).toNNReal * τ = q := by
        show ((q : ℝ) / τ).toNNReal * τ = q
        rw [Real.toNNReal_div (by positivity), Real.toNNReal_coe, Real.toNNReal_coe, div_mul_cancel₀ _ hp.pos.ne']
      refine ⟨φ.symm b, ⟨(φ.symm b).2.1, ?_⟩, ?_⟩
      · refine φ.symm.monotone (show (b : ℝ) ≤ v from ?_)
        exact div_le_div_of_nonneg_right (by exact_mod_cast q1) hτ.le
      · rw [hφ, φ.apply_symm_apply, hbq, e]
    · rintro ⟨q, hq, rfl⟩
      set b : unitInterval := ⟨q, hq.1, hq.2.trans (φ.symm v).2.2⟩ with hb
      refine ⟨A, τ, Pt, hp, (φ b : ℝ).toNNReal * τ, ?_, (hp.mul_le (φ b).2).2, hφ b⟩
      rw [← hvs, ← hσ]
      exact mul_le_mul_left (Real.toNNReal_le_toNNReal (φ.monotone (show b ≤ φ.symm v from hq.2))) τ

end IGBlueprint.Lib.N79_1FedRtd
