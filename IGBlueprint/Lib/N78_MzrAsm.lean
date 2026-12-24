import IGBlueprint.Lib.N78_MzrCut
import IGBlueprint.Lib.N78_MzrPck
import IGBlueprint.Lib.N78_MxuFin
import IGBlueprint.Lib.N78_Mxy

/-!
# Node 78.1, `BackStep`: the assembly

`rec_aem`: the record is a.e. measurable. **`backStepO_of`**: `BackStepO` from `JoinBackStep`, `TrialBackStep`, `EventStep` and `ObsStepJ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Mzf
open IGBlueprint.Lib.N78_Mzt (BackSet BackClaimO BackStepO)
open IGBlueprint.Lib.N78_Mxu (headRec headRec_meas ruleOf)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {j σ : Bool} {zm zh : ℂ} {Cn : HField → Curve} {S : Stop}

open IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mco IGBlueprint.Lib.N78_Mse IGBlueprint.Lib.N78_Mvt IGBlueprint.Lib.N78_Mxu in
/-- **The record is a.e. measurable.** -/
theorem rec_aem (hp : p.good) (hm : zm ∈ H) (hh : zh ∈ H) (hCn : Measurable Cn) (hS : S.good) :
    AEMeasurable (record p j σ zm zh Cn S) ((movingWord p j).field p.q) := by
  have hv : (ruleOf S).Valid := by
    cases S with
    | none => exact N78_Mxu.start_valid
    | some S => exact hS.1
  refine ⟨headRec p j σ zm zh Cn (ruleOf S), headRec_meas j σ hv hCn hp hm hh, ?_⟩
  filter_upwards [seedCurve_eq (w := movingWord p j) (θ := 0) hp.1 hm, seedCurve_eq (w := movingWord p j) (θ := turn p j σ) hp.1 hh,
    N79_1PosSta.ae_graph hp.1 (N78_Mst.moving_ready p hp j)] with h a b d
  have e1 : threeTrace zm zh (N78_Mxf.three p j σ zm zh Cn h) = triSet zm zh (N78_Mxf.three p j σ zm zh Cn h) := by
    show (seedCurve p.q (movingWord p j) zm 0 h).trace ∪ (Cn h).trace ∪ (seedCurve p.q (movingWord p j) zh (turn p j σ) h).trace = _
    rw [← a, ← b]; rfl
  have e2 : Stop.head S (graphPath p.q (movingWord p j) h) = headOf (ruleOf S) (graphPath p.q (movingWord p j) h) := by
    cases S with
    | none => exact (ite_eq_left (show (graphPath p.q (movingWord p j) h).start = pt 0 from d.2.1)).symm
    | some S => rfl
  show (N78_Mxf.three p j σ zm zh Cn h, (Stop.head S (graphPath p.q (movingWord p j) h)).through (threeTrace zm zh (N78_Mxf.three p j σ zm zh Cn h))) = _
  rw [e1, e2]; rfl

/-- Three readings in one. -/
theorem join_codes {X : Type} [MeasurableSpace X] {f g k : X → ℕ → Bool} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    ∃ φ : X → ℕ → Bool, Measurable φ ∧ ∀ x y, φ x = φ y → f x = f y ∧ g x = g y ∧ k x = k y := by
  let F : ℕ → X → ℕ → Bool := fun i => if i = 0 then f else if i = 1 then g else k
  have hF : ∀ i, Measurable (F i) := fun i => by
    show Measurable (if i = 0 then f else if i = 1 then g else k)
    split_ifs <;> assumption
  refine ⟨fun x n => F (Nat.unpair n).1 x (Nat.unpair n).2, measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp (hF _), fun x y h => ?_⟩
  have h3 : ∀ i, F i x = F i y := fun i => funext fun m => by
    have := congrFun h (Nat.pair i m)
    simpa using this
  exact ⟨h3 0, h3 1, h3 2⟩

theorem WitAt.mono {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {G G' : Set (DirectedPair × (Ray × Ray))} (hG : G' ⊆ G) {x : DirectedPair} {k₀ : ℕ} {h : HField}
    {x' : DirectedPair} {γ : Ray × Ray} (hw : WitAt p u δ e D j G' x S k₀ h x' γ) : WitAt p u δ e D j G x S k₀ h x' γ := ⟨witness_mono hG hw.1, hw.2⟩

/-- **One pair.** -/
theorem back_pair (hp : p.good) {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {G G₁ G₂ G₃ : Set (DirectedPair × (Ray × Ray))} {x : DirectedPair} (hs : SameLens e j (pr x j))
    (s₁ : G ⊆ G₁) (s₂ : G ⊆ G₂) (s₃ : G ⊆ G₃) (hJ : JoinBackClaim p u δ e D j G₁ x) (hT : TrialBackClaim p u δ e D j G₂ x) (hO : N78_Myu.ObsClaimJ p u δ e D j G₃ x)
    (hE : ∀ S : Stop, S.good → ∀ k₀ : ℕ, NullMeasurableSet {h | both p e j x h ∧ ∃ x' γ, WitAt p u δ e D j G x S k₀ h x' γ} ((movingWord p j).field p.q)) :
    BackClaimO p u δ e D j G x := by
  intro Cn hCn
  obtain ⟨O, hOm, hob⟩ := hO Cn hCn
  have hob' : N78_Myz.OnWitC both p u δ e D j G x (fun h x' γ => obs e δ x' γ = O (threeAt p e j x Cn h)) :=
    hob.mono fun h hh hb x' γ hw => hh hb.1 x' γ (witness_mono s₃ hw)
  refine ⟨O, hOm, hob', fun S hS k₀ => ?_⟩
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hpν : IsProbabilityMeasure ((movingWord p j).field p.q) := N7_1F.isProb_word _ _
  have hne : Nonempty HField := nonempty_of_isProbabilityMeasure ((movingWord p j).field p.q)
  obtain ⟨φ₁, N₁, m₁, n₁, c₁⟩ := hJ Cn hCn S hS k₀
  obtain ⟨φ₂, N₂, m₂, n₂, c₂⟩ := hT Cn hCn S hS k₀
  have mO : Measurable fun r : Three × Curve => MeasurableSpace.mapNatBool OuterObservation (O r.1) :=
    (MeasurableSpace.measurable_mapNatBool _).comp (hOm.comp measurable_fst)
  obtain ⟨φ, hφ, hc⟩ := join_codes m₁ m₂ mO
  obtain ⟨R, hR, hae⟩ := pick (rec_aem (σ := e.side j) hp (point_mem hs.1) (point_mem hs.2.1) hCn.1 hS) hφ (hE S hS k₀) (n₁.and (n₂.and hob'))
  refine ⟨R, hR, ?_⟩
  filter_upwards [hae, n₁, n₂] with h₂ a b₁ b₂
  refine ⟨fun hb x' γ hw hl ht => a.1 ⟨hb, x', γ, hw, hl, ht⟩, fun hr hal har => ?_⟩
  obtain ⟨h₁, ⟨⟨hb, x₁, γ₁, hw⟩, d₁, d₂, d₃⟩, hcode⟩ := a.2 hr
  obtain ⟨e₁, e₂, e₃⟩ := hc _ _ hcode
  have hOe : O (threeAt p e j x Cn h₁) = O (threeAt p e j x Cn h₂) := MeasurableSpace.injective_mapNatBool _ e₃
  have ho : obs e δ x₁ γ₁ = O (threeAt p e j x Cn h₂) := (d₃ hb x₁ γ₁ hw.1).trans hOe
  have hcm : Comes2 p e j x S (obs e δ x₁ γ₁) h₂ := by rw [ho]; exact ⟨hal, har⟩
  obtain ⟨f₁, f₂⟩ := c₁ h₁ d₁ h₂ b₁ e₁ hb x₁ γ₁ (hw.mono s₁) hcm
  exact ⟨f₁, f₂, fun x' γ hg => c₂ h₁ d₂ h₂ b₂ e₂ hb x₁ γ₁ (hw.mono s₂) hcm f₁ f₂ x' γ (s₂ hg)⟩

/-- **`BackStepO` from the three parts and `ObsStepJ`.** -/
theorem backStepO_of (hJ : JoinBackStep) (hT : TrialBackStep) (hE : EventStep) (hO : N78_Myu.ObsStepJ) : BackStepO := by
  intro p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₁, g₁, a₁⟩ := hJ p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₂, g₂, a₂⟩ := hT p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₃, g₃, a₃⟩ := hO p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G, hs, g, a⟩ := hE p P hp hP u hu δ hm hf ht e D j _ (conull_inter g₁ (conull_inter g₂ g₃))
  refine ⟨G, g, ?_⟩
  filter_upwards [a₁, a₂, a₃, a] with x b₁ b₂ b₃ b hx
  exact back_pair hp hx (fun _ h => (hs h).1) (fun _ h => (hs h).2.1) (fun _ h => (hs h).2.2) (b₁ hx) (b₂ hx) (b₃ hx) (b hx)

end IGBlueprint.Lib.N78_Mzr
