import IGBlueprint.Lib.N8_1FinChn
import IGBlueprint.Lib.N8_1FinPay

/-!
# Node 8.1: the mean of a test of the shield

`E k s g u`: the mean of `g` on the shield of the double pass along `u`. It is the increasing limit of
the values of the truncated passes (`low`, `reach`), which are continuous in the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- What is used of node 7.3 for the double pass along `u`. -/
structure Dbl (k : ℝ) (s : Side) (u : Wall) : Prop where
  valid : u.valid
  smp : Sampler sampleStage
  prob : IsProbabilityMeasure ((passWord k s u).field k)
  term : ∀ᵐ h ∂(passWord k s u).field k,
    (upPass k s u h).terminates ∧ (upPass k s u h).down.terminates
  up : Pass.fresh ((passWord k s u).field k) k (fun _ => ()) (upPass k s u)
  dn : Pass.fresh ((passWord k s u).field k) k (fun h => (upPass k s u h).endHistory)
    (fun h => (upPass k s u h).down)
  meas : AEMeasurable (bothPasses k s u) ((passWord k s u).field k)

/-! ### The arc is read off the history -/

abbrev Rec := Curve × Word × Bool × (Sph → Sph)

def endAt (H : ℕ → Rec) : ℕ := sInf {n | (H n).2.2.1 = true}

def arcH (H : ℕ → Rec) : Curve := (H (endAt H)).1

theorem measurable_endAt : Measurable endAt := by
  refine measurable_of_Iic fun n => ?_
  have hm : ∀ i, MeasurableSet {H : ℕ → Rec | (H i).2.2.1 = true} := fun i =>
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))))
      (measurableSet_singleton true)
  have e : endAt ⁻¹' Iic n = (⋃ i ∈ Iic n, {H : ℕ → Rec | (H i).2.2.1 = true}) ∪
      ⋂ i, {H : ℕ → Rec | (H i).2.2.1 = true}ᶜ := by
    ext H
    simp only [mem_preimage, mem_Iic, mem_union, mem_iUnion, mem_iInter, mem_compl_iff, exists_prop]
    constructor
    · intro h
      by_cases h1 : ∃ i, (H i).2.2.1 = true
      · exact Or.inl ⟨endAt H, h, Nat.sInf_mem (s := {n | (H n).2.2.1 = true}) h1⟩
      · exact Or.inr fun i hi => h1 ⟨i, hi⟩
    · rintro (⟨i, h1, h2⟩ | h)
      · exact (Nat.sInf_le h2).trans h1
      · have : {n | (H n).2.2.1 = true} = ∅ := eq_empty_of_forall_notMem fun i hi => h i hi
        show sInf _ ≤ n
        rw [this, Nat.sInf_empty]
        exact Nat.zero_le n
  rw [e]
  exact ((finite_Iic n).measurableSet_biUnion fun i _ => hm i).union (.iInter fun i => (hm i).compl)

theorem measurable_arcH : Measurable arcH := by
  have h1 : Measurable fun z : ℕ × (ℕ → Rec) => (z.2 z.1).1 :=
    measurable_from_prod_countable_right fun n => measurable_fst.comp (measurable_pi_apply n)
  exact h1.comp (measurable_endAt.prodMk measurable_id)

theorem cursor_end {p : Pass} {n : ℕ} (h : (p.cursor n).done = true) :
    p.cursor n = p.cursor p.length := by
  have h1 : (p.cursor p.length).done = true := Nat.sInf_mem (s := {n | (p.cursor n).done = true}) ⟨n, h⟩
  have h2 : p.length ≤ n := Nat.sInf_le h
  induction n, h2 using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h3 : ∀ m, p.length ≤ m → (p.cursor m).done = true ∧ p.cursor m = p.cursor p.length := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact ⟨h1, rfl⟩
      | succ m hm ih =>
        rw [cursor_succ, step_done ih.1]
        exact ih
    exact (h3 _ (Nat.le_succ_of_le hm)).2

/-! ### Values -/

theorem ind_ite {α : Type} (p : α → Bool) (f : α → ℝ≥0∞) (h : α) :
    {h | p h = true}.indicator f h = if p h = true then f h else 0 := by
  by_cases hh : p h = true
  · rw [ite_eq_left hh, indicator_of_mem (show h ∈ {h | p h = true} from hh)]
  · rw [ite_eq_right hh, indicator_of_notMem (show h ∉ {h | p h = true} from hh)]

variable {k : ℝ} {s : Side} {u : Wall}

/-- The mean of the test `g` on the shield. -/
def E (k : ℝ) (s : Side) (g : Curve → ℝ≥0∞) (u : Wall) : ℝ≥0∞ :=
  ∫⁻ h, g (shield (bothPasses k s u h)) ∂(passWord k s u).field k

/-- The value with at most `n` pieces up and `m` pieces down. -/
def W (k : ℝ) (s : Side) (g : Curve → ℝ≥0∞) (n m : ℕ) (u : Wall) : ℝ≥0∞ :=
  val k s (Ψ k s g m u) n (ini k s u)

variable {g : Curve → ℝ≥0∞}

/-- The second pass. -/
theorem down_value (hk : ordinary k) (hD : Dbl k s u) (hg : Continuous g) (m : ℕ) :
    AEMeasurable (fun h => Ψ k s g m u (upPass k s u h).arc) ((passWord k s u).field k) ∧
      ∫⁻ h, Ψ k s g m u (upPass k s u h).arc ∂(passWord k s u).field k =
        ∫⁻ h, (if ((upPass k s u h).down.cursor m).done = true then g (shield (bothPasses k s u h))
          else 0) ∂(passWord k s u).field k ∧
      ∀ᵐ h ∂(passWord k s u).field k, GG k s g m u (upPass k s u h).arc := by
  have := hD.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hC := chain_of_fresh (s := s.opp) hk hD.smp hD.dn (fun _ => rfl) (fun _ => rfl) measurable_arcH
  have e0 : ∀ N, Chain.run k s.opp (fun h => arcH (upPass k s u h).endHistory)
      (fun n h => st ((upPass k s u h).down.cursor n))
      (fun n h => ((upPass k s u h).down.cursor n).done = true)
      (fun n h => ((upPass k s u h).down.cursor n).past) (dnPay g s) 0 N =
      fun h => if ((upPass k s u h).down.cursor N).done = true then g (shield (bothPasses k s u h))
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
      g (shield (bothPasses k s u h)) else 0) ((passWord k s u).field k) := by
    have h1 : AEMeasurable (fun h => g (shield (bothPasses k s u h))) ((passWord k s u).field k) :=
      ((hg.comp N17_2Rev.continuous_rev).measurable.comp measurable_snd).comp_aemeasurable hD.meas
    exact (h1.indicator₀ (hC.dm (0 + m))).congr (.of_forall fun h => ind_ite _ _ h)
  rw [← e0] at hm0
  obtain ⟨h1, h2⟩ := hC.value hD.smp hk hm0
  have h3 := hC.good hD.smp hk (G := fun _ _ => True) (I := fun _ _ => True)
    (fun n => .of_forall fun _ _ => trivial) (fun n => .of_forall fun _ _ => trivial) hm0
  rw [e0, zero_add] at h2
  have e1 : Chain.run k s.opp (fun h => arcH (upPass k s u h).endHistory)
      (fun n h => st ((upPass k s u h).down.cursor n))
      (fun n h => ((upPass k s u h).down.cursor n).done = true)
      (fun n h => ((upPass k s u h).down.cursor n).past) (dnPay g s) m 0 =
      fun h => Ψ k s g m u (upPass k s u h).arc := by
    funext h
    exact ite_eq_right Bool.false_ne_true
  rw [e1] at h1 h2
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h3] with h h4
  exact ⟨⟨h, rfl⟩, h4 Bool.false_ne_true⟩

/-- The first pass. -/
theorem up_value (hk : ordinary k) (hD : Dbl k s u) (hg : Continuous g) (n m : ℕ) :
    W k s g n m u = ∫⁻ h, (if ((upPass k s u h).cursor n).done = true then
      Ψ k s g m u (upPass k s u h).arc else 0) ∂(passWord k s u).field k ∧
      gd k s (Ψ k s g m u) (GG k s g m u) (fun _ => True) n (ini k s u) := by
  have := hD.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨g1, -, g3⟩ := down_value hk hD hg m
  have hC := chain_of_fresh (s := s) hk hD.smp hD.up (fun _ => rfl) (fun _ => rfl)
    (measurable_id (α := Unit))
  have e0 : ∀ N, Chain.run k s (fun _ : HField => id ()) (fun n h => st ((upPass k s u h).cursor n))
      (fun n h => ((upPass k s u h).cursor n).done = true)
      (fun n h => ((upPass k s u h).cursor n).past) (fun _ => Ψ k s g m u) 0 N =
      fun h => if ((upPass k s u h).cursor N).done = true then Ψ k s g m u (upPass k s u h).arc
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
      Ψ k s g m u (upPass k s u h).arc else 0) ((passWord k s u).field k) :=
    (g1.indicator₀ (hC.dm (0 + n))).congr (.of_forall fun h => ind_ite _ _ h)
  rw [← e0] at hm0
  obtain ⟨h1, h2⟩ := hC.value hD.smp hk hm0
  have h3 := hC.good hD.smp hk (G := fun _ => GG k s g m u) (I := fun _ _ => True)
    (fun n => by
      filter_upwards [g3] with h h4 hd
      rw [cursor_end hd]
      exact h4) (fun n => .of_forall fun _ _ => trivial) hm0
  rw [e0, zero_add] at h2
  have e1 : Chain.run k s (fun _ : HField => id ()) (fun n h => st ((upPass k s u h).cursor n))
      (fun n h => ((upPass k s u h).cursor n).done = true)
      (fun n h => ((upPass k s u h).cursor n).past) (fun _ => Ψ k s g m u) n 0 =
      fun _ => W k s g n m u := by
    funext h
    exact ite_eq_right Bool.false_ne_true
  rw [e1, lintegral_const, measure_univ, mul_one] at h2
  refine ⟨h2, ?_⟩
  obtain ⟨h, h4⟩ := h3.exists
  exact h4 Bool.false_ne_true

theorem low (hk : ordinary k) (hD : Dbl k s u) (hg : Continuous g) (n m : ℕ) :
    W k s g n m u ≤ E k s g u := by
  rw [(up_value hk hD hg n m).1]
  calc _ ≤ ∫⁻ h, Ψ k s g m u (upPass k s u h).arc ∂(passWord k s u).field k :=
        lintegral_mono fun h => by dsimp only; split_ifs; exacts [le_rfl, zero_le]
    _ ≤ _ := by
        rw [(down_value hk hD hg m).2.1]
        exact lintegral_mono fun h => by dsimp only; split_ifs; exacts [le_rfl, zero_le]

theorem done_mono {p : Pass} {n m : ℕ} (h : n ≤ m) (hd : (p.cursor n).done = true) :
    (p.cursor m).done = true := by
  induction m, h using Nat.le_induction with
  | base => exact hd
  | succ m _ ih => rwa [cursor_succ, step_done ih]

/-- Truncations of a pass that ends exhaust the mean. -/
theorem trunc_tendsto {μ : Measure HField} {F : HField → Pass} (hF : ∀ᵐ h ∂μ, (F h).terminates)
    {f : HField → ℝ≥0∞} (hm : ∀ n, AEMeasurable (fun h => if ((F h).cursor n).done = true then f h
      else 0) μ) {c : ℝ≥0∞} (hc : c < ∫⁻ h, f h ∂μ) :
    ∃ n, c < ∫⁻ h, (if ((F h).cursor n).done = true then f h else 0) ∂μ := by
  have hmono : ∀ᵐ h ∂μ, Monotone fun n => if ((F h).cursor n).done = true then f h else 0 :=
    .of_forall fun h n m hnm => by
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (done_mono hnm h1) h2
      · exact zero_le
      · exact le_rfl
  have h1 : ∫⁻ h, f h ∂μ = ⨆ n, ∫⁻ h, (if ((F h).cursor n).done = true then f h else 0) ∂μ := by
    rw [← lintegral_iSup' hm hmono]
    refine lintegral_congr_ae ?_
    filter_upwards [hF] with h ⟨n, hn⟩
    refine le_antisymm (le_iSup_of_le n (by rw [ite_eq_left hn])) (iSup_le fun n => ?_)
    split_ifs
    exacts [le_rfl, zero_le]
  rw [h1] at hc
  exact lt_iSup_iff.1 hc

theorem reach (hk : ordinary k) (hD : Dbl k s u) (hg : Continuous g) {c : ℝ≥0∞}
    (hc : c < E k s g u) : ∃ n m, c < W k s g n m u := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have := hD.prob
  have h1 : AEMeasurable (fun h => g (shield (bothPasses k s u h))) ((passWord k s u).field k) :=
    ((hg.comp N17_2Rev.continuous_rev).measurable.comp measurable_snd).comp_aemeasurable hD.meas
  have hC := chain_of_fresh (s := s.opp) hk hD.smp hD.dn (fun _ => rfl) (fun _ => rfl) measurable_arcH
  have hC' := chain_of_fresh (s := s) hk hD.smp hD.up (fun _ => rfl) (fun _ => rfl)
    (measurable_id (α := Unit))
  obtain ⟨m, hm⟩ := trunc_tendsto (hD.term.mono fun h h2 => h2.2)
    (fun n => (h1.indicator₀ (hC.dm n)).congr (.of_forall fun h => ind_ite _ _ h)) hc
  obtain ⟨h2, h3, -⟩ := down_value hk hD hg m
  rw [← h3] at hm
  obtain ⟨n, hn⟩ := trunc_tendsto (hD.term.mono fun h h2 => h2.1)
    (fun n => (h2.indicator₀ (hC'.dm n)).congr (.of_forall fun h => ind_ite _ _ h)) hm
  exact ⟨n, m, by rwa [(up_value hk hD hg n m).1]⟩

/-- **The means are lower semicontinuous along moving walls.** -/
theorem lower (hk : ordinary k) (hF : ∀ s, AeFit k s) (hg : Continuous g) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hgM : ∀ c, g c ≤ M) {v : ℕ → Wall} (hv : Mov u v) (hD : Dbl k s u) (hDv : ∀ j, Dbl k s (v j))
    {c : ℝ≥0∞} (hc : c < E k s g u) : ∀ᶠ j in atTop, c < E k s g (v j) := by
  obtain ⟨n, m, h1⟩ := reach hk hD hg hc
  have h2 : Tendsto (fun j => W k s g n m (v j)) atTop (𝓝 (W k s g n m u)) :=
    val_lim hk (hF s) hM n (pay_up hk (hF s.opp) hg hM hgM m v u)
      (fun j A => val_le hk (fun D => hgM _) m _) (cv_ini hv) (fun j => inv_ini (hDv j).valid)
      (inv_ini hD.valid) (fun j => (up_value hk (hDv j) hg n m).2) (up_value hk hD hg n m).2
  filter_upwards [h2.eventually (lt_mem_nhds h1)] with j hj
  exact hj.trans_le (low hk (hDv j) hg n m)

end IGBlueprint.Lib.N8_1Fin
