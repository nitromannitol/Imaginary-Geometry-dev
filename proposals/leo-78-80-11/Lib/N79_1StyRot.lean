import IGBlueprint.Lib.N79_1StyRep
import IGBlueprint.Lib.N79_1TrwMis

/-!
# Second line of node 79.1: `RootLateAt s₀` from `HostStepAt s₀` and `LiftOrderAt s₀`

`rootLateAt_of`: the proofs of `N79_1FedPtdRot` and `N79_1FedPteRot` for the line `s₀`. The chart of one side (`N79_1FedSdr.sideDoor`) is the one of the first line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Sty

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRtd
open IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1Trw
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N79_1Edge (rot continuous_rot injective_rot rot_pt)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N29_1 (upSet downSet ProperLine)
open IGBlueprint.Lib.N79_1RulBas (lowAngle Fits Along near_sides back)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N24_2Fin (pd measurable_pd)
open InteractingSLE (seedRayClosure)
open InteractingSLE.Supp9B (leftSide rightSide compl_seedRayClosure_eq)

attribute [local instance] N22_1Fin.fldStd
attribute [-instance] curveTopology

/-! ### The two parts -/

/-- What the lines of one half-plane field give at the repeated contact `z₀` of the time `t`, for the root `i.y` and the turn `i.m`. Here `E` is the line of the edge. -/
structure HostAt (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (g : HField) (A E : Curve) (t : ℝ) (y : ℚ) (k : ℤ) (z₀ : ℝ) : Prop where
  spot_eq : spot A t = z₀
  near : |(y : ℝ) - c| < ε
  ready : ((stepsAt s₀ p I c ε).word p.q (-(y : ℝ)) 0).ready
  ready' : ((stepsAt s₀ p I c ε).word p.q (-(y : ℝ)) (lowAngle p false k)).ready
  /-- the earlier contact -/
  back : ∃ t' ∈ Ioo 0 t, A.run t' = N79_1FedPsd.lift k z₀ ∧
    ∃ (γ : ℝ≥0 → ℂ) (a τ : ℝ) (S : Set ℂ) (ν : ℝ → ℝ≥0), a < 1 ∧ Fits ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) (lowAngle p false k) g) (-(y : ℝ)) a γ ∧ τ ∈ Ioo 0 a ∧
      ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) (lowAngle p false k) g).run τ = pt (z₀ : ℂ) ∧ Outer γ (-(y : ℝ)) z₀ S ∧
      ((k < 0 ∧ S = rightSide γ) ∨ (0 < k ∧ S = leftSide γ)) ∧ Along (deck (-k) ∘ ext A) γ t' 0 ν ∧
      (∀ᶠ ζ in 𝓝 (z₀ : ℂ), pt ζ ∈ ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) 0 g).trace → ζ ∈ S ∨ ζ ∈ range γ) ∧
      ∀ s < t, ∀ᶠ ζ in 𝓝 (z₀ : ℂ), ∀ j : ℤ, N79_1FedPsd.lift j ζ ∈ A.run '' Icc 0 s → ζ ∉ S
  /-- near the contact the copy of the past is the line `M` -/
  wall : ∀ᶠ ζ in 𝓝 (z₀ : ℂ), pt ζ ∈ ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) (lowAngle p false k) g).trace ↔ N79_1FedPsd.lift k ζ ∈ A.run '' Icc 0 t
  /-- the line `L` is near the contact the line of the edge, and the path has run along it -/
  line : ∃ τ ∈ Ioo (0:ℝ) 1, A.run t = rot (((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) 0 g).run τ) ∧
    (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) 0 g).trace) ∧
    ∃ O ∈ 𝓝 (A.run t), rot '' ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) 0 g).trace ∩ O ⊆ E.trace

/-- **Part (the lines of one field).** At a repeated contact the line of the edge does not end, and there is a host. -/
def HostStepAt (s₀ : Bool) : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (c ε : ℚ) (P : Measure (Cod × HField)), CoupledAt s₀ p I L c ε P →
    ∀ᵐ ω ∂P, ∀ A : Curve, RefLineAt I x (pd ω.1).1 s₀ A → ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (pd ω.1).2 →
      ∀ (y : ℚ) (a t τ : ℝ), AtRepeatAt s₀ p I x h A c ε y a t τ → τ < 1 ∧
        ∃ (y' : ℚ) (k : ℤ) (z₀ : ℝ), HostAt s₀ p I c ε ω.2 A (I.edgeLine p s₀ c ε y h) t y' k z₀

/-- **Part (the path alone): the copies of the path do not cross the path.** After a contact with an earlier turn the path is not on the side of this turn on which the
edge is. -/
def LiftOrderAt (s₀ : Bool) : Prop := InRefsAt s₀ fun _ I _ _ A => ∀ (t t' : ℝ) (k : ℤ), 0 < t' → t' < t → t < 1 → A.run t ∈ I.base →
  A.run t' = pt (value (A.run t) + (k * (2 * π) : ℝ) * Complex.I) →
    (k < 0 → ∀ᶠ u in 𝓝[>] t, value (A.run u) ∉ upSet (deck (-k) ∘ ext A)) ∧ (0 < k → ∀ᶠ u in 𝓝[>] t, value (A.run u) ∉ downSet (deck (-k) ∘ ext A))

section
variable {s₀ : Bool} {I : AnnularCut} {x κ : ℝ} {r : Radial} {A : Curve}

/-- **The past at a rational time.** -/
theorem past_eqS (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (h : RefLineAt I x r s₀ A) {t₀ t : ℝ} (h0 : 0 ≤ t₀) (h1 : t₀ < t) (h2 : t ≤ 1) :
    ∃ (s : ℚ≥0) (σ : ℝ), t₀ < σ ∧ σ < t ∧ Past I x r s = A.run '' Icc 0 σ := by
  obtain ⟨τ, Pt, hp⟩ := RefLineAt.path h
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

/-- **The past at a late rational time.** -/
theorem past_lateS (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (h : RefLineAt I x r s₀ A) (hκ : 0 < κ) {t₀ t : ℝ} (h0 : 0 ≤ t₀) (h1 : t₀ < t) (h2 : t ≤ 1) :
    ∃ (s b : ℚ≥0) (σ : ℝ), t₀ < σ ∧ σ < t ∧ Past I x r s = A.run '' Icc 0 σ ∧ (2 * b : ℝ) ≤ κ^2 ∧ Short κ s b r ∧
      A.run t ∈ Past I x r ((s : ℝ≥0) + (b : ℝ≥0)) := by
  obtain ⟨τ, Pt, hp⟩ := RefLineAt.path h
  obtain ⟨φ, hφ⟩ := hp.clock
  have hτ : (0:ℝ) < τ := by exact_mod_cast hp.pos
  set u : unitInterval := ⟨t, h0.trans h1.le, h2⟩ with hu
  set ut : ℝ≥0 := (φ u : ℝ).toNNReal * τ with hut
  have hutτ : ut ≤ τ := (hp.mul_le (φ u).2).2
  obtain ⟨η, hη, hW⟩ := Metric.continuousAt_iff.1 (hA.cont.continuousAt (x := ut)) (κ/2) (by linarith)
  obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn (show (0:ℝ) < min (η/2) (κ^2/2) from lt_min (by linarith) (by positivity))
  have hb' : 0 ≤ b' := by exact_mod_cast hb1.le
  lift b' to ℚ≥0 using hb'
  have hb1' : (0:ℝ) < (b' : ℝ) := by exact_mod_cast hb1
  have hb2' : ((b' : ℚ≥0) : ℝ) < min (η/2) (κ^2/2) := by exact_mod_cast hb2
  have l1 := hb2'.trans_le (min_le_left _ _)
  have l2 := hb2'.trans_le (min_le_right _ _)
  -- a time of the line shortly before
  obtain ⟨t₁, m1, m2, m3⟩ : ∃ t₁ : unitInterval, t₀ < t₁ ∧ (t₁ : ℝ) < t ∧ (ut : ℝ) - b' < (((φ t₁ : ℝ).toNNReal * τ : ℝ≥0) : ℝ) := by
    set u₀ : unitInterval := ⟨t₀, h0, h1.le.trans h2⟩ with hu₀
    have h3 : (φ u₀ : ℝ) < φ u := φ.strictMono (show u₀ < u from h1)
    have hutr : (ut : ℝ) = φ u * τ := by rw [hut, NNReal.coe_mul, Real.coe_toNNReal _ (φ u).2.1]
    obtain ⟨v, v1, v2⟩ := exists_between (max_lt h3 (show (φ u : ℝ) - b' / τ < φ u by have := div_pos hb1' hτ; linarith))
    have hv : v ∈ unitInterval := ⟨(φ u₀).2.1.trans ((le_max_left _ _).trans v1.le), v2.le.trans (φ u).2.2⟩
    refine ⟨φ.symm ⟨v, hv⟩, ?_, ?_, ?_⟩
    · exact (φ.lt_symm_apply (x := u₀) (y := ⟨v, hv⟩)).2 (show (φ u₀ : ℝ) < v from (le_max_left _ _).trans_lt v1)
    · exact (φ.symm_apply_lt (x := u) (y := ⟨v, hv⟩)).2 v2
    · have h4 : (((φ (φ.symm ⟨v, hv⟩) : ℝ).toNNReal * τ : ℝ≥0) : ℝ) = v * τ := by
        rw [φ.apply_symm_apply, NNReal.coe_mul]; exact congrArg (· * (τ : ℝ)) (Real.coe_toNNReal v hv.1)
      rw [h4, hutr]
      have h5 := (le_max_right _ _).trans_lt v1
      have h6 : (φ u : ℝ) - v < b' / τ := by linarith
      rw [lt_div_iff₀ hτ] at h6
      linarith
  obtain ⟨s, σ, k1, k2, k3⟩ := past_eqS hI ht hA h (h0.trans m1.le) m2 h2
  have hσ1 : 0 ≤ σ := h0.trans (m1.le.trans k1.le)
  have hAu : A.run t = pt (Pt ut) := hφ u
  have hlow : (φ t₁ : ℝ).toNNReal * τ ≤ (s : ℝ≥0) := by
    refine (mem_past hI ht hA hp (hp.mul_le (φ t₁).2).2).1 ?_
    rw [k3, ← hφ t₁]
    exact ⟨t₁, ⟨t₁.2.1, k1.le⟩, rfl⟩
  have hup : (s : ℝ≥0) < ut := by
    by_contra hn
    have h3 := (mem_past hI ht hA hp hutτ).2 (not_lt.1 hn)
    rw [k3, ← hAu] at h3
    obtain ⟨w, hw, e⟩ := h3
    have := h.1 ⟨hw.1, hw.2.trans (k2.le.trans h2)⟩ ⟨h0.trans h1.le, h2⟩ e
    linarith [hw.2]
  have hlow' : (((φ t₁ : ℝ).toNNReal * τ : ℝ≥0) : ℝ) ≤ ((s : ℝ≥0) : ℝ) := by exact_mod_cast hlow
  have hup' : ((s : ℝ≥0) : ℝ) < ut := by exact_mod_cast hup
  refine ⟨s, b', σ, m1.trans k1, k2, k3, by linarith, fun v hv => ?_, ?_⟩
  · have hv' : ((v : ℝ≥0) : ℝ) ≤ 2 * ((b' : ℝ≥0) : ℝ) := by exact_mod_cast hv
    have hv0 : (0:ℝ) ≤ ((v : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have e1 : ((b' : ℝ≥0) : ℝ) = (b' : ℝ) := rfl
    rw [e1] at hv'
    have q1 : |r.W ((s : ℝ≥0) + (v : ℝ≥0)) - r.W ut| < κ/2 := by
      have := hW (show dist ((s : ℝ≥0) + (v : ℝ≥0)) ut < η by
        rw [NNReal.dist_eq, NNReal.coe_add, abs_lt]; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    have q2 : |r.W (s : ℝ≥0) - r.W ut| < κ/2 := by
      have := hW (show dist (s : ℝ≥0) ut < η by rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    rw [abs_lt] at q1 q2
    rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
  · rw [hAu]
    refine (mem_past hI ht hA hp hutτ).2 ?_
    have h5 : (ut : ℝ) ≤ (((s : ℝ≥0) + (b' : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add]
      have e1 : ((b' : ℝ≥0) : ℝ) = (b' : ℝ) := rfl
      rw [e1]; linarith
    exact_mod_cast h5

end

variable {s₀ : Bool} {p : PairParameters} {I : AnnularCut} {x : ℝ} {c ε : ℚ} {ω : Cod × HField} {A E : Curve} {t : ℝ} {y : ℚ} {k : ℤ} {z₀ : ℝ}

/-- The radial path is a good driver, for either word. -/
theorem gen_at (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (s₀ : Bool) : ∀ᵐ y ∂L (refWordAt p I s₀), N23_1Fin.AllGen y.1.W := by
  cases s₀
  · exact (ae_rn hp hI hs ht hL).mono fun y h => h.run.gen
  · exact (launch_force hp hI hs ht hL).mono fun y h => h.1.gen

/-- `N79_1FedPtd.meets_late`; the index has `i.m = i.k`. -/
theorem meets_late_at {κ : ℝ} (hκ : 0 < κ) (g4 : SideDoor) (hp : p.good) (hI : I.marked) (ht : TipRead I) (hx : 0 < x) (hA : N23_1Fin.AllGen (pd ω.1).1.W) (hr : RefLineAt I x (pd ω.1).1 s₀ A)
    (ht1 : t < 1) (hc : A.run t ∈ N79_1Fed.disc c ε)
    (hM : ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) (lowAngle p false k) ω.2).Simple ∧
      ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) (lowAngle p false k) ω.2).trace ⊆ closure half)
    (hL : ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) 0 ω.2).trace ⊆ closure half)
    (H : HostAt s₀ p I c ε ω.2 A E t y k z₀)
    (hlift : ∀ t' ∈ Ioo 0 t, A.run t' = pt (value (A.run t) + (k * (2 * π) : ℝ) * Complex.I) →
      (k < 0 → ∀ᶠ u in 𝓝[>] t, value (A.run u) ∉ upSet (deck (-k) ∘ ext A)) ∧ (0 < k → ∀ᶠ u in 𝓝[>] t, value (A.run u) ∉ downSet (deck (-k) ∘ ext A))) :
    ∃ i : Idx, i.OkAt s₀ p I c ε ∧ i.m = i.k ∧ ∃ (b : ℚ≥0) (d : Door) (τ' : ℝ), (2 * b : ℝ) ≤ κ^2 ∧ MeetsLateAt s₀ p I x c ε κ i b ω A d t τ' ∧ ∃ O ∈ 𝓝 (A.run t), rot '' (i.linAt s₀ p I c ε ω.2).trace ∩ O ⊆ E.trace := by
  obtain ⟨t', ht', e1, γ, a, τM, S, ν, ha1, hfit, hτM, hMτ, hout, hS, hal, hLS, hcop⟩ := H.back
  obtain ⟨τ, hτ, e2, hbef, O, hO, hOE⟩ := H.line
  have gr := line_graphS hx hr
  have ht0 : 0 < t := ht'.1.trans ht'.2
  have it : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have it' : t' ∈ Icc (0:ℝ) 1 := ⟨ht'.1.le, (ht'.2.trans ht1).le⟩
  have hpt : ∀ u ∈ Icc (0:ℝ) 1, A.run u = pt (value (A.run u)) := fun u hu => N79_1FedSnd.line_pt hr hu
  have hz0 : z₀ ≠ -(y : ℝ) := by rcases hout with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h.ne; exact h.ne']
  -- the past
  obtain ⟨s, b, σ, hσ, hσt, hP, hb, hsh, hso⟩ := past_lateS hI ht hA hr hκ ht'.1.le ht'.2 ht1.le
  have hk0 : k ≠ 0 := by rcases hS with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h.ne; exact h.ne']
  have e1' : A.run t' = pt (value (A.run t) + (k * (2 * π) : ℝ) * Complex.I) := by rw [e1, ← H.spot_eq]; exact lift_eq _ _
  -- the copy is near the contact only near the time `t'`
  have hcl : Continuous fun ζ : ℂ => N79_1FedPsd.lift k ζ := OnePoint.continuous_coe.comp (by fun_prop)
  have hwall : ∀ᶠ ζ in 𝓝 (z₀ : ℂ), pt ζ ∈ ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) (lowAngle p false k) ω.2).trace ↔ N79_1FedPsd.lift k ζ ∈ A.run '' Icc 0 σ := by
    have hC : IsClosed (A.run '' Icc σ t) := (isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed
    have hn : N79_1FedPsd.lift k z₀ ∉ A.run '' Icc σ t := by
      rintro ⟨u, hu, e⟩
      rw [← e1] at e
      have := hr.1 ⟨(ht'.1.trans hσ).le.trans hu.1, hu.2.trans ht1.le⟩ it' e
      linarith [hu.1]
    filter_upwards [H.wall, (hC.isOpen_compl.preimage hcl).mem_nhds hn] with ζ h1 h2
    rw [h1]
    constructor
    · rintro ⟨u, hu, e⟩
      exact ⟨u, ⟨hu.1, le_of_not_gt fun h => h2 ⟨u, ⟨h.le, hu.2⟩, e⟩⟩, e⟩
    · rintro ⟨u, hu, e⟩
      exact ⟨u, ⟨hu.1, hu.2.trans hσt.le⟩, e⟩
  -- the ball
  obtain ⟨r₁, hr₁, hW⟩ := Metric.eventually_nhds_iff.1 (hwall.and (hcop σ hσt))
  have hzc : |z₀ + c| < ε := by
    obtain ⟨w, hw, e⟩ := hc
    have h1 : value (A.run t) = w := by rw [← e]; rfl
    have h2 : w = -Complex.I * z₀ := by
      have := H.spot_eq; unfold spot at this; rw [h1] at this
      rw [← this]; linear_combination w * Complex.I_mul_I
    rw [mem_ball_iff_norm, h2, show -Complex.I * (z₀ : ℂ) - (c : ℝ) * Complex.I = -Complex.I * ((z₀ + c : ℝ) : ℂ) by push_cast; ring, norm_mul, norm_neg,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hw
    exact hw
  set η := min (r₁ / 4) ((ε - |z₀ + c|) / 4) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show η < 2 * η by linarith)
  obtain ⟨o, ho1, ho2⟩ := exists_rat_btwn (show z₀ - η < z₀ by linarith)
  have hoz : |z₀ - o| < η := by rw [abs_lt]; constructor <;> linarith
  have hη1 := min_le_left (r₁ / 4) ((ε - |z₀ + c|) / 4)
  have hη2 := min_le_right (r₁ / 4) ((ε - |z₀ + c|) / 4)
  rw [← hη] at hη1 hη2
  have hball : ∀ ζ ∈ closedBall (((o : ℝ)) : ℂ) (ρ : ℝ), dist ζ (z₀ : ℂ) < r₁ := fun ζ hζ => by
    have h1 := dist_triangle ζ ((o : ℝ) : ℂ) z₀
    have h2 : dist ((o : ℝ) : ℂ) (z₀ : ℂ) = |z₀ - o| := by rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h3 := mem_closedBall.1 hζ
    linarith
  -- the door
  obtain ⟨d, don, dsm, dS, ⟨x₁, hx₁, ex₁⟩, dn⟩ := g4 _ γ _ a τM z₀ S hM.1 hM.2 ha1 hfit hτM hMτ hout o ρ r₁ (hoz.trans hρ1) hr₁
  obtain ⟨W, hWn, hWd⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 dn
  set i : Idx := ⟨y, k, s, k, o, ρ⟩ with hi
  have hturn : lowAngle p false k ≠ 0 := by
    have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
    have hχ : 0 < chi p.q := N43_1Fin.chi_pos hp.1
    unfold lowAngle
    show (0:ℝ) + -(k * p.r) / chi p.q ≠ 0
    rw [zero_add]
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (by exact_mod_cast hk0) hr0.ne')) hχ.ne'
  have hAt : A.run t = rot (pt (d.Θ x₁)) := by rw [ex₁, ← H.spot_eq]; exact (rot_spot (hpt t it)).symm
  have hLt : (i.linAt s₀ p I c ε ω.2).run τ = pt (d.Θ x₁) := injective_rot (e2.symm.trans hAt)
  have hcA : Tendsto (fun u => value (A.run u)) (𝓝 t) (𝓝 (value (A.run t))) := (value_cont hpt).continuousAt (Icc_mem_nhds ht0 ht1)
  have hcs : Tendsto (spot A) (𝓝 t) (𝓝 (z₀ : ℂ)) := by
    have := hcA.const_mul Complex.I
    rwa [show Complex.I * value (A.run t) = (z₀ : ℂ) from H.spot_eq] at this
  have him : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ (spot A u).im := fun u hu => by
    have h1 : 0 ≤ (ext A u).re := gr.re_nonneg hu.1
    rw [Graph.ext_mid hu] at h1
    show 0 ≤ (Complex.I * value (A.run u)).im
    simpa using h1
  have hev01 : ∀ᶠ u in 𝓝 t, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds ht0 ht1
  -- the path is in the closed side
  have hpath : ∀ᶠ u in 𝓝 t, spot A u ∈ S ∨ spot A u ∈ range γ := by
    obtain ⟨u₀, hu0, hut, hon⟩ := hbef
    have hle : ∀ᶠ u in 𝓝 t, u ≤ t → spot A u ∈ S ∨ spot A u ∈ range γ := by
      filter_upwards [hcs.eventually hLS, Ioi_mem_nhds hut, hev01] with u h1 h2 h3 h4
      refine h1 ?_
      obtain ⟨w, hw, e⟩ := hon u ⟨(show u₀ < u from h2).le, h4⟩
      have h5 : pt (spot A u) = w := injective_rot ((rot_spot (hpt u h3)).trans e.symm)
      rw [h5]; exact hw
    have hgt : ∀ᶠ u in 𝓝 t, t < u → spot A u ∈ S ∨ spot A u ∈ range γ := by
      obtain ⟨l1, l2⟩ := hlift t' ht' e1'
      have hft : (deck (-k) ∘ ext A) t' = value (A.run t) := by
        show deck (-k) (ext A t') = _
        rw [Graph.ext_mid it', e1', N79_1Cross.value_pt, N79_1RulOrd.deck_eq]
        unfold fullTurn; push_cast; ring
      have h1 := side_of (N79_1RulBas.lift_line gr (-k)).1 hal hfit.2.1 (by rw [hft]; exact H.spot_eq) hS hz0
      rw [hft] at h1
      have h2 : ∀ᶠ u in 𝓝[>] t, (k < 0 → value (A.run u) ∉ upSet (deck (-k) ∘ ext A)) ∧ (0 < k → value (A.run u) ∉ downSet (deck (-k) ∘ ext A)) := by
        rcases lt_or_gt_of_ne hk0 with h | h
        · exact (l1 h).mono fun u hu => ⟨fun _ => hu, fun h' => absurd h (not_lt.2 h'.le)⟩
        · exact (l2 h).mono fun u hu => ⟨fun h' => absurd h (not_lt.2 h'.le), fun _ => hu⟩
      have h3 := eventually_nhdsWithin_iff.1 h2
      filter_upwards [h3, hcA.eventually h1, hev01] with u q1 q2 q3 q4
      exact q2 (him u q3) (q1 q4)
    filter_upwards [hle, hgt] with u h1 h2
    rcases le_or_gt u t with h | h
    · exact h1 h
    · exact h2 h
  refine ⟨i, ⟨H.near, H.ready, H.ready', hturn, ?_, ?_⟩, rfl, b, d, τ, hb, ⟨⟨hr, ?_, don, ?_, ⟨ht0, ht1⟩, hτ, ?_, ⟨⟨x₁, hx₁, hAt⟩, ?_⟩, ⟨⟨x₁, hx₁, hLt⟩, ?_⟩, e2, hbef⟩, hsh, hso⟩, O, hO, hOE⟩
  · exact_mod_cast hη0.trans hρ1
  · show |(o : ℝ) + c| + ρ < ε
    have h1 : |(o : ℝ) + c| ≤ |z₀ + c| + |z₀ - o| := by
      have := abs_sub_abs_le_abs_sub ((o : ℝ) + c) (z₀ + c)
      rw [show (o : ℝ) + c - (z₀ + c) = -(z₀ - o) by ring, abs_neg] at this
      linarith
    linarith
  · -- the wall
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      rw [hP] at h2
      exact ⟨h1, (hW (hball ζ h1)).1.2 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [hP]; exact (hW (hball ζ h1)).1.1 h2⟩
  · -- free
    intro ζ hζ h0 j hj
    rw [hP] at hj
    exact (hW (show dist (d.Θ ζ) z₀ < r₁ by rw [dist_eq_norm]; exact dsm ζ hζ)).2 j hj (dS ζ hζ h0)
  · -- new
    rw [hP]
    rintro ⟨u, hu, e⟩
    have := hr.1 ⟨hu.1, hu.2.trans (hσt.trans ht1).le⟩ it e
    linarith [hu.2]
  · -- the path is in the door
    filter_upwards [hpath, hcs.eventually_mem hWn, hev01] with u h1 h2 h3
    obtain ⟨ζ, hζ, e⟩ := hWd ⟨h2, him u h3, h1⟩
    exact ⟨ζ, hζ, by show rot (pt (d.Θ ζ)) = _; rw [e]; exact rot_spot (hpt u h3)⟩
  · -- the line is in the door
    have hLz : (i.linAt s₀ p I c ε ω.2).run τ = pt (z₀ : ℂ) := by rw [hLt, ex₁]
    have hc2 := N17_2Window.continuous_run (i.linAt s₀ p I c ε ω.2)
    have h1 : ∀ᶠ v in 𝓝 τ, (i.linAt s₀ p I c ε ω.2).run v ∈ range pt := by
      refine hc2.continuousAt.eventually_mem ?_
      rw [hLz]
      exact OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨_, rfl⟩
    filter_upwards [h1, near_of emb_id hLz hWn, near_of emb_id hLz hLS, Icc_mem_nhds hτ.1 hτ.2] with v ⟨w, hw⟩ h2 h3 h4
    have hm : pt w ∈ (i.linAt s₀ p I c ε ω.2).trace := ⟨v, h4, hw.symm⟩
    have h5 : 0 ≤ w.im := by
      obtain ⟨w', e, h6⟩ := N79_1Clo.half_mem (hL hm) (OnePoint.coe_ne_infty w)
      rw [OnePoint.coe_injective e]; exact h6
    obtain ⟨ζ, hζ, e⟩ := hWd ⟨h2 w hw.symm, h5, h3 w hw.symm hm⟩
    exact ⟨ζ, hζ, by show id (pt (d.Θ ζ)) = _; rw [e]; exact hw⟩

/-- **`RootLateAt s₀` from two parts**; the third, `SideDoor`, is proved. -/
theorem rootLateAt_of (g1 : HostStepAt s₀) (g2 : LiftOrderAt s₀) {κ : ℝ} (hκ : 0 < κ) : RootLateAt s₀ κ := by
  intro p I hp hI hs ht x hx L hL c ε P hP
  have hb := stepsAt_valid s₀ p I (c : ℝ) ε
  have hc := cset_aeS (s₀ := s₀) hp hI hs ht hL
  have fst_ae : ∀ {Q : DiskPair → Prop}, (∀ᵐ w ∂L (refWordAt p I s₀), Q w) → ∀ᵐ ω ∂P, Q (pd ω.1) := fun {Q} h => by
    have h1 := ae_code hc h
    rw [← hP.fst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have k2 : ∀ᵐ ω ∂P, ∀ (y : ℚ) (θ : ℚ ⊕ ℤ), ((stepsAt s₀ p I c ε).word p.q (-(y : ℝ)) (θ.elim (fun _ => 0) (lowAngle p false))).ready →
      ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) (θ.elim (fun _ => 0) (lowAngle p false)) ω.2).Simple ∧
        ((stepsAt s₀ p I c ε).line p.q (-(y : ℝ)) (θ.elim (fun _ => 0) (lowAngle p false)) ω.2).trace ⊆ closure half := by
    refine ae_all_iff.2 fun y => ae_all_iff.2 fun θ => ?_
    by_cases hW : ((stepsAt s₀ p I c ε).word p.q (-(y : ℝ)) (θ.elim (fun _ => 0) (lowAngle p false))).ready
    · filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (hP.snd.ae_le (N79_1Clo.line_geom hp.1 hb hW))] with ω h _
      exact ⟨h.1, h.2.2⟩
    · exact .of_forall fun _ h => absurd h hW
  filter_upwards [g1 p I hp hI hs ht x hx L hL c ε P hP, fst_ae (g2 p I hp hI hs ht x hx L hL), fst_ae (gen_at hp hI hs ht hL s₀), k2] with ω w1 w2 w3 w4
  intro A hA h hh y a t τ hR
  obtain ⟨hτ, y', k, z₀, H⟩ := w1 A hA h hh y a t τ hR
  refine ⟨hτ, meets_late_at hκ N79_1FedSdr.sideDoor hp hI ht hx.1 w3 hA hR.lt1 hR.near (w4 y' (.inr k) H.ready') (w4 y' (.inl 0) H.ready).2 H fun t' ht' e => ?_⟩
  exact w2 A hA h hh t t' k ht'.1 ht'.2 hR.lt1 hR.base e

end IGBlueprint.Lib.N79_1Sty
