import IGBlueprint.Lib.N8_1FinSum
import IGBlueprint.Lib.N8_1FinLaw

/-!
# Node 13.2: means of tests of both passes

The analogue of `N8_1FinSum` for a measurable test `φ` of the pair of arcs: if the mean of `φ` is zero,
all truncated values are zero (`low_zero`), and conversely (`zero_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u : Wall}

/-- The payoff of the second pass for a test of the pair. -/
def dnJ (φ : WalkPair → ℝ≥0∞) (s : Side) (A D : Curve) : ℝ≥0∞ := φ (A, D.map (ret s A ∘ exchange))

/-- The value of the second pass given the arc of the first. -/
def ΨJ (k : ℝ) (s : Side) (φ : WalkPair → ℝ≥0∞) (m : ℕ) (u : Wall) (A : Curve) : ℝ≥0∞ :=
  val k s.opp (dnJ φ s A) m (ini k s.opp (remOf s u A).flip)

/-- The arcs of the first pass from which the second pass is regular. -/
def GJ (k : ℝ) (s : Side) (φ : WalkPair → ℝ≥0∞) (m : ℕ) (u : Wall) (A : Curve) : Prop :=
  (∃ h, (upPass k s u h).arc = A) ∧ gd k s.opp (dnJ φ s A)
    (fun D => ∃ h, (upPass k s.opp (remOf s u A).flip h).arc = D) (fun _ => True) m
    (ini k s.opp (remOf s u A).flip)

def WJ (k : ℝ) (s : Side) (φ : WalkPair → ℝ≥0∞) (n m : ℕ) (u : Wall) : ℝ≥0∞ :=
  val k s (ΨJ k s φ m u) n (ini k s u)

variable {φ : WalkPair → ℝ≥0∞}

theorem down_joint (hk : ordinary k) (hD : Dbl k s u) (hφ : Measurable φ) (m : ℕ) :
    AEMeasurable (fun h => ΨJ k s φ m u (upPass k s u h).arc) ((passWord k s u).field k) ∧
      ∫⁻ h, ΨJ k s φ m u (upPass k s u h).arc ∂(passWord k s u).field k =
        ∫⁻ h, (if ((upPass k s u h).down.cursor m).done = true then φ (bothPasses k s u h)
          else 0) ∂(passWord k s u).field k ∧
      ∀ᵐ h ∂(passWord k s u).field k, GJ k s φ m u (upPass k s u h).arc := by
  have := hD.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hC := chain_of_fresh (s := s.opp) hk hD.smp hD.dn (fun _ => rfl) (fun _ => rfl) measurable_arcH
  have e0 : ∀ N, Chain.run k s.opp (fun h => arcH (upPass k s u h).endHistory)
      (fun n h => st ((upPass k s u h).down.cursor n))
      (fun n h => ((upPass k s u h).down.cursor n).done = true)
      (fun n h => ((upPass k s u h).down.cursor n).past) (dnJ φ s) 0 N =
      fun h => if ((upPass k s u h).down.cursor N).done = true then φ (bothPasses k s u h)
        else 0 := by
    intro N
    funext h
    unfold Chain.run
    by_cases hd : ((upPass k s u h).down.cursor N).done = true
    · rw [ite_eq_left hd, ite_eq_left hd]
      beta_reduce
      rw [cursor_end hd]
      rfl
    · rw [ite_eq_right hd, ite_eq_right hd]
      rfl
  have hm0 : AEMeasurable (fun h => if ((upPass k s u h).down.cursor (0 + m)).done = true then
      φ (bothPasses k s u h) else 0) ((passWord k s u).field k) := by
    have h1 : AEMeasurable (fun h => φ (bothPasses k s u h)) ((passWord k s u).field k) :=
      hφ.comp_aemeasurable hD.meas
    exact (h1.indicator₀ (hC.dm (0 + m))).congr (.of_forall fun h => ind_ite _ _ h)
  rw [← e0] at hm0
  obtain ⟨h1, h2⟩ := hC.value hD.smp hk hm0
  have h3 := hC.good hD.smp hk
    (G := fun A D => ∃ h, (upPass k s.opp (remOf s u A).flip h).arc = D) (I := fun _ _ => True)
    (fun n => .of_forall fun h hd => by
      rw [cursor_end hd]
      exact ⟨(upPass k s u h).turnedField, rfl⟩) (fun n => .of_forall fun _ _ => trivial) hm0
  rw [e0, zero_add] at h2
  have e1 : Chain.run k s.opp (fun h => arcH (upPass k s u h).endHistory)
      (fun n h => st ((upPass k s u h).down.cursor n))
      (fun n h => ((upPass k s u h).down.cursor n).done = true)
      (fun n h => ((upPass k s u h).down.cursor n).past) (dnJ φ s) m 0 =
      fun h => ΨJ k s φ m u (upPass k s u h).arc := by
    funext h
    exact ite_eq_right Bool.false_ne_true
  rw [e1] at h1 h2
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h3] with h h4
  exact ⟨⟨h, rfl⟩, h4 Bool.false_ne_true⟩

theorem up_joint (hk : ordinary k) (hD : Dbl k s u) (hφ : Measurable φ) (n m : ℕ) :
    WJ k s φ n m u = ∫⁻ h, (if ((upPass k s u h).cursor n).done = true then
      ΨJ k s φ m u (upPass k s u h).arc else 0) ∂(passWord k s u).field k ∧
      gd k s (ΨJ k s φ m u) (GJ k s φ m u) (fun _ => True) n (ini k s u) := by
  have := hD.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨g1, -, g3⟩ := down_joint hk hD hφ m
  have hC := chain_of_fresh (s := s) hk hD.smp hD.up (fun _ => rfl) (fun _ => rfl)
    (measurable_id (α := Unit))
  have e0 : ∀ N, Chain.run k s (fun _ : HField => id ()) (fun n h => st ((upPass k s u h).cursor n))
      (fun n h => ((upPass k s u h).cursor n).done = true)
      (fun n h => ((upPass k s u h).cursor n).past) (fun _ => ΨJ k s φ m u) 0 N =
      fun h => if ((upPass k s u h).cursor N).done = true then ΨJ k s φ m u (upPass k s u h).arc
        else 0 := by
    intro N
    funext h
    unfold Chain.run
    by_cases hd : ((upPass k s u h).cursor N).done = true
    · rw [ite_eq_left hd, ite_eq_left hd]
      beta_reduce
      rw [cursor_end hd]
      rfl
    · rw [ite_eq_right hd, ite_eq_right hd]
      rfl
  have hm0 : AEMeasurable (fun h => if ((upPass k s u h).cursor (0 + n)).done = true then
      ΨJ k s φ m u (upPass k s u h).arc else 0) ((passWord k s u).field k) :=
    (g1.indicator₀ (hC.dm (0 + n))).congr (.of_forall fun h => ind_ite _ _ h)
  rw [← e0] at hm0
  obtain ⟨h1, h2⟩ := hC.value hD.smp hk hm0
  have h3 := hC.good hD.smp hk (G := fun _ => GJ k s φ m u) (I := fun _ _ => True)
    (fun n => by
      filter_upwards [g3] with h h4 hd
      rw [cursor_end hd]
      exact h4) (fun n => .of_forall fun _ _ => trivial) hm0
  rw [e0, zero_add] at h2
  have e1 : Chain.run k s (fun _ : HField => id ()) (fun n h => st ((upPass k s u h).cursor n))
      (fun n h => ((upPass k s u h).cursor n).done = true)
      (fun n h => ((upPass k s u h).cursor n).past) (fun _ => ΨJ k s φ m u) n 0 =
      fun _ => WJ k s φ n m u := by
    funext h
    exact ite_eq_right Bool.false_ne_true
  rw [e1, lintegral_const, measure_univ, mul_one] at h2
  refine ⟨h2, ?_⟩
  obtain ⟨h, h4⟩ := h3.exists
  exact h4 Bool.false_ne_true

theorem low_zero (hk : ordinary k) (hD : Dbl k s u) (hφ : Measurable φ)
    (h0 : ∫⁻ h, φ (bothPasses k s u h) ∂(passWord k s u).field k = 0) (n m : ℕ) :
    WJ k s φ n m u = 0 := by
  refine le_antisymm (le_trans ?_ h0.le) zero_le
  rw [(up_joint hk hD hφ n m).1]
  calc _ ≤ ∫⁻ h, ΨJ k s φ m u (upPass k s u h).arc ∂(passWord k s u).field k :=
        lintegral_mono fun h => by dsimp only; split_ifs; exacts [le_rfl, zero_le]
    _ ≤ _ := by
        rw [(down_joint hk hD hφ m).2.1]
        exact lintegral_mono fun h => by dsimp only; split_ifs; exacts [le_rfl, zero_le]

theorem zero_of (hk : ordinary k) (hD : Dbl k s u) (hφ : Measurable φ)
    (h0 : ∀ n m, WJ k s φ n m u = 0) :
    ∫⁻ h, φ (bothPasses k s u h) ∂(passWord k s u).field k = 0 := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have := hD.prob
  by_contra hne
  have hc := pos_iff_ne_zero.2 hne
  have h1 : AEMeasurable (fun h => φ (bothPasses k s u h)) ((passWord k s u).field k) :=
    hφ.comp_aemeasurable hD.meas
  have hC := chain_of_fresh (s := s.opp) hk hD.smp hD.dn (fun _ => rfl) (fun _ => rfl) measurable_arcH
  have hC' := chain_of_fresh (s := s) hk hD.smp hD.up (fun _ => rfl) (fun _ => rfl)
    (measurable_id (α := Unit))
  obtain ⟨m, hm⟩ := trunc_tendsto (hD.term.mono fun h h2 => h2.2)
    (fun n => (h1.indicator₀ (hC.dm n)).congr (.of_forall fun h => ind_ite _ _ h)) hc
  obtain ⟨h2, h3, -⟩ := down_joint hk hD hφ m
  rw [← h3] at hm
  obtain ⟨n, hn⟩ := trunc_tendsto (hD.term.mono fun h h2 => h2.1)
    (fun n => (h2.indicator₀ (hC'.dm n)).congr (.of_forall fun h => ind_ite _ _ h)) hm
  rw [← (up_joint hk hD hφ n m).1, h0 n m] at hn
  exact lt_irrefl _ hn

end IGBlueprint.Lib.N13_2Fin
