import IGBlueprint.Lib.N7_4FinAJ
import IGBlueprint.Lib.N9_4FinBuf

/-!
# Node 7.4: the double pass as an increasing limit of values

`dbl_sup`: the mean of a measurable test over the two arcs of the double pass is the supremum of the values
of the truncated passes. `val_half`: a value depends on the payoff on curves of the closed half-plane only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Trav Emb Walk Fit)
open IGBlueprint.Lib.N9_4Fin (dnPay2 Ψ2 E2)

variable {k : ℝ} {s : Side}

/-- **The value sees the payoff on curves of the closed half-plane only.** -/
theorem val_half (hk : ordinary k) {Φ Φ' : Curve → ℝ≥0∞} (h : ∀ c : Curve, c.trace ⊆ closure half → c.start = pt 0 → Φ c = Φ' c)
    (n : ℕ) : ∀ {x : St}, Inw k s x → val k s Φ n x = val k s Φ' n x := by
  have hsub : ∀ {x : St}, Inw k s x → ∀ {c : Curve}, c.trace ⊆ closure half → c.start = pt 0 →
      (arcOf x c).trace ⊆ closure half := fun {x} hx {c} hc h0 =>
    (arcOf_pre (P := Curve.const (pt 0)) (g := id) continuousOn_id (N8_4Fin.const_ends _).2 hx hc h0).1
  have hst : ∀ {x : St}, Inw k s x → ∀ {c : Curve}, c.trace ⊆ closure half → c.start = pt 0 →
      (arcOf x c).start = pt 0 := fun {x} hx {c} hc h0 => by
    have h1 : x.1.finish = (c.map (ch x)).start := by
      rw [(N7_3Fin.map_facts hc hx.trav.emb.cont).1, h0]; exact hx.trav.tip
    exact (N42_1Fin.start_join h1).trans hx.trav.walk.start
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    show (if x.2.1.ready then _ else _) = if x.2.1.ready then _ else _
    by_cases hr : x.2.1.ready
    · rw [ite_eq_left hr, ite_eq_left hr]
      refine lintegral_congr_ae ?_
      filter_upwards [inw_fit hk hx hr] with c hc
      have hf : Fit s x.2.1 (rdr k x.2.1 c) := hc.2.2
      unfold outS
      split_ifs with hl
      · exact h _ (hsub hx hf.walk.sub hf.walk.start) (hst hx hf.walk.sub hf.walk.start)
      · exact ih (inw_act hk hx hf hl)
    · rw [ite_eq_right hr, ite_eq_right hr]
      split_ifs with hE
      · exact h _ (hsub hx (along_sub s) (alongRay_start s)) (hst hx (along_sub s) (alongRay_start s))
      · exact ih (inw_con hk hx hr hE).2

variable {u : Wall}

/-- The mean of a test at the end of the first pass, for passes with at most `n` pieces. -/
theorem up_gen (hk : ordinary k) (hD : Dbl k s u) {G : Curve → ℝ≥0∞} (hG : Measurable G) (n : ℕ) :
    AEMeasurable (fun h => if ((upPass k s u h).cursor n).done = true then G (upPass k s u h).arc else 0)
      ((passWord k s u).field k) ∧
    val k s G n (ini k s u) = ∫⁻ h, (if ((upPass k s u h).cursor n).done = true then
      G (upPass k s u h).arc else 0) ∂(passWord k s u).field k := by
  have := hD.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hC := chain_of_fresh (s := s) hk hD.smp hD.up (fun _ => rfl) (fun _ => rfl) (measurable_id (α := Unit))
  have e0 : ∀ N, Chain.run k s (fun _ : HField => id ()) (fun n h => st ((upPass k s u h).cursor n))
      (fun n h => ((upPass k s u h).cursor n).done = true)
      (fun n h => ((upPass k s u h).cursor n).past) (fun _ => G) 0 N =
      fun h => if ((upPass k s u h).cursor N).done = true then G (upPass k s u h).arc else 0 := by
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
  have g1 : AEMeasurable (fun h => G (upPass k s u h).arc) ((passWord k s u).field k) :=
    hG.comp_aemeasurable (measurable_fst.comp_aemeasurable hD.meas)
  have hm0 : AEMeasurable (fun h => if ((upPass k s u h).cursor (0 + n)).done = true then
      G (upPass k s u h).arc else 0) ((passWord k s u).field k) :=
    (g1.indicator₀ (hC.dm (0 + n))).congr (.of_forall fun h => ind_ite _ _ h)
  have hm1 := hm0
  rw [← e0] at hm0
  obtain ⟨h1, h2⟩ := hC.value hD.smp hk hm0
  rw [e0, zero_add] at h2
  have e1 : Chain.run k s (fun _ : HField => id ()) (fun n h => st ((upPass k s u h).cursor n))
      (fun n h => ((upPass k s u h).cursor n).done = true)
      (fun n h => ((upPass k s u h).cursor n).past) (fun _ => G) n 0 =
      fun _ => val k s G n (ini k s u) := by
    funext h
    exact ite_eq_right Bool.false_ne_true
  rw [e1, lintegral_const, measure_univ, mul_one] at h2
  rw [zero_add] at hm1
  exact ⟨hm1, h2⟩

variable {g : Curve × Curve → ℝ≥0∞}

/-- The second pass, for a measurable test. -/
theorem down_gen (hk : ordinary k) (hD : Dbl k s u) (hg : Measurable g) (m : ℕ) :
    AEMeasurable (fun h => if ((upPass k s u h).down.cursor m).done = true then g (bothPasses k s u h) else 0)
      ((passWord k s u).field k) ∧
      ∫⁻ h, Ψ2 k s g m u (upPass k s u h).arc ∂(passWord k s u).field k =
        ∫⁻ h, (if ((upPass k s u h).down.cursor m).done = true then g (bothPasses k s u h)
          else 0) ∂(passWord k s u).field k := by
  have := hD.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hC := chain_of_fresh (s := s.opp) hk hD.smp hD.dn (fun _ => rfl) (fun _ => rfl) measurable_arcH
  have e0 : ∀ N, Chain.run k s.opp (fun h => arcH (upPass k s u h).endHistory)
      (fun n h => st ((upPass k s u h).down.cursor n))
      (fun n h => ((upPass k s u h).down.cursor n).done = true)
      (fun n h => ((upPass k s u h).down.cursor n).past) (dnPay2 g s) 0 N =
      fun h => if ((upPass k s u h).down.cursor N).done = true then g (bothPasses k s u h)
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
      g (bothPasses k s u h) else 0) ((passWord k s u).field k) := by
    have h1 : AEMeasurable (fun h => g (bothPasses k s u h)) ((passWord k s u).field k) :=
      hg.comp_aemeasurable hD.meas
    exact (h1.indicator₀ (hC.dm (0 + m))).congr (.of_forall fun h => ind_ite _ _ h)
  have hm1 := hm0
  rw [← e0] at hm0
  obtain ⟨h1, h2⟩ := hC.value hD.smp hk hm0
  rw [e0, zero_add] at h2
  have e1 : Chain.run k s.opp (fun h => arcH (upPass k s u h).endHistory)
      (fun n h => st ((upPass k s u h).down.cursor n))
      (fun n h => ((upPass k s u h).down.cursor n).done = true)
      (fun n h => ((upPass k s u h).down.cursor n).past) (dnPay2 g s) m 0 =
      fun h => Ψ2 k s g m u (upPass k s u h).arc := by
    funext h
    exact ite_eq_right Bool.false_ne_true
  rw [e1] at h2
  rw [zero_add] at hm1
  exact ⟨hm1, h2⟩

/-- **The mean over the double pass is the supremum of the values of the truncated passes.** -/
theorem dbl_sup (hk : ordinary k) (hD : Dbl k s u) (hg : Measurable g) {G : ℕ → Curve → ℝ≥0∞}
    (hG : ∀ m, Measurable (G m)) (h : ∀ m, ∀ᵐ h ∂(passWord k s u).field k,
      Ψ2 k s g m u (upPass k s u h).arc = G m (upPass k s u h).arc) :
    ∫⁻ c, g c ∂directWalkLaw k s u = ⨆ m, ⨆ n, val k s (G m) n (ini k s u) := by
  have e0 : ∫⁻ c, g c ∂directWalkLaw k s u = ∫⁻ h, g (bothPasses k s u h) ∂(passWord k s u).field k :=
    lintegral_map' hg.aemeasurable hD.meas
  have e1 : ∀ m, ∫⁻ h, (if ((upPass k s u h).down.cursor m).done = true then g (bothPasses k s u h)
      else 0) ∂(passWord k s u).field k = ∫⁻ h, G m (upPass k s u h).arc ∂(passWord k s u).field k := fun m => by
    rw [← (down_gen hk hD hg m).2]
    exact lintegral_congr_ae (h m)
  rw [e0]
  refine le_antisymm (le_of_forall_lt fun c hc => ?_) (iSup_le fun m => iSup_le fun n => ?_)
  · obtain ⟨m, hm⟩ := trunc_tendsto (hD.term.mono fun h h2 => h2.2) (fun m => (down_gen hk hD hg m).1) hc
    rw [e1] at hm
    obtain ⟨n, hn⟩ := trunc_tendsto (hD.term.mono fun h h2 => h2.1) (fun n => (up_gen hk hD (hG m) n).1) hm
    rw [← (up_gen hk hD (hG m) n).2] at hn
    exact hn.trans_le (le_iSup_of_le m (le_iSup_of_le n le_rfl))
  · rw [(up_gen hk hD (hG m) n).2]
    calc _ ≤ ∫⁻ h, G m (upPass k s u h).arc ∂(passWord k s u).field k :=
          lintegral_mono fun h => by dsimp only; split_ifs; exacts [le_rfl, zero_le]
      _ ≤ _ := by
          rw [← e1]
          exact lintegral_mono fun h => by dsimp only; split_ifs; exacts [le_rfl, zero_le]

end IGBlueprint.Lib.N7_4Fin
