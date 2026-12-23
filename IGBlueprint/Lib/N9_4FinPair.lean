import IGBlueprint.Lib.N8_1FinWeak

/-!
# Node 9.4: tests of the whole pair of walks

The method of node 8.1 (`N8_1FinPay`, `N8_1FinSum`) for a test of both arcs of the double pass, instead of
a test of the shield alone. `lower2`: the mean of a continuous test is lower semicontinuous in the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Trav Emb Walk Fit)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The payoff of the second pass. -/
def dnPay2 (g : Curve × Curve → ℝ≥0∞) (s : Side) (A D : Curve) : ℝ≥0∞ :=
  g (A, D.map (ret s A ∘ exchange))

/-- The value of the second pass given the arc of the first. -/
def Ψ2 (k : ℝ) (s : Side) (g : Curve × Curve → ℝ≥0∞) (m : ℕ) (u : Wall) (A : Curve) : ℝ≥0∞ :=
  val k s.opp (dnPay2 g s A) m (ini k s.opp (remOf s u A).flip)

/-- The arcs of the first pass from which the second pass is regular. -/
def GG2 (k : ℝ) (s : Side) (g : Curve × Curve → ℝ≥0∞) (m : ℕ) (u : Wall) (A : Curve) : Prop :=
  (∃ h, (upPass k s u h).arc = A) ∧
    gd k s.opp (dnPay2 g s A) (fun _ => True) (fun _ => True) m (ini k s.opp (remOf s u A).flip)

variable {k : ℝ} {s : Side}

/-- The payoffs of the second pass converge with the charts. -/
theorem pay_dn2 {g : Curve × Curve → ℝ≥0∞} (hg : Continuous g) {us : ℕ → Wall} {u : Wall} {A : ℕ → Curve}
    {a : Curve} (hA : ∀ j, Emb (ret s (A j))) (ha : Emb (ret s a))
    (hR : CC (fun j => ret s (A j)) (ret s a)) (hAt : Tendsto A atTop (𝓝 a)) :
    Pay k s.opp us u (fun j => dnPay2 g s (A j)) (dnPay2 g s a) (fun _ _ => True) fun _ => True := by
  intro ns hns X x c hC hX hx hEX hEx _ _
  have hw := ends_walk hEx
  have h1 := arcOf_tendsto hC (fun j => (hX j).trav) hx.trav (tendsto_const_nhds (x := c)) (fun _ => hw) hw
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hcomp : ∀ {f : SphereMap}, Emb f → ContinuousOn (f ∘ exchange) (closure half) := fun hf =>
    hf.cont.comp hex N17_2Raw.mapsTo_exchange
  have h2 := ((hR.sub hns).comp (CC.const hex) (fun _ => N17_2Raw.mapsTo_exchange)
    N17_2Raw.mapsTo_exchange).map (fun j => hcomp (hA (ns j))) (hcomp ha) h1
    (fun j => arc_sub (hX j) hw) (arc_sub hx hw)
  exact (hg.tendsto _).comp ((hAt.comp hns).prodMk_nhds h2)

/-- **The payoffs of the first pass converge.** -/
theorem pay_up2 (hk : ordinary k) (hF : AeFit k s.opp) {g : Curve × Curve → ℝ≥0∞} (hg : Continuous g) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hgM : ∀ c, g c ≤ M) (m : ℕ) (us : ℕ → Wall) (u : Wall) :
    Pay k s us u (fun j => Ψ2 k s g m (us j)) (Ψ2 k s g m u) (fun j => GG2 k s g m (us j))
      (GG2 k s g m u) := by
  suffices key : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∀ (X : ℕ → St) (x : St) (c : Curve), Cv s X x →
      (∀ j, Inv k s (us (ns j)) (X j)) → Inv k s u x → (∀ j, N8_1Fin.Ends s (X j) c) → N8_1Fin.Ends s x c →
      (∀ j, GG2 k s g m (us (ns j)) (arcOf (X j) c)) → GG2 k s g m u (arcOf x c) →
      (∀ j, (X j).2.1.ready ↔ x.2.1.ready) →
      Tendsto (fun j => Ψ2 k s g m (us (ns j)) (arcOf (X j) c)) atTop (𝓝 (Ψ2 k s g m u (arcOf x c))) by
    intro ns hns X x c hC hX hx hEX hEx hGX hGx
    obtain ⟨T, hT, hw, -⟩ := id hC.word
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw.and hT.2)
    have hsh : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
    refine (tendsto_add_atTop_iff_nat N).1 (key (fun j => ns (j + N)) (hns.comp hsh) _ x c (hC.sub hsh)
      (fun j => hX _) hx (fun j => hEX _) hEx (fun j => hGX _) hGx fun j => ?_)
    obtain ⟨h1, h2⟩ := hN (j + N) (Nat.le_add_left _ _)
    show (X (j + N)).2.1.ready ↔ _
    rw [h1]
    exact mvW_ready h2 hx.ord
  intro ns hns X x c hC hX hx hEX hEx hGX hGx hrd
  -- the chart beyond the last piece
  obtain ⟨θ, Θ, B, hT, oX, ox⟩ : ∃ θ Θ B, Tip s c θ Θ B ∧ (∀ j, Ok k s (us (ns j)) θ B (X j)) ∧
      Ok k s u θ B x := by
    rcases hEx with ⟨h1, a, ha, hl, rfl⟩ | ⟨h1, h2, rfl⟩
    · obtain ⟨θ, Θ, B, h3, h4⟩ := tip_active k ha hl
      exact ⟨θ, Θ, B, h3, fun j => h4 _ _ (hX j), h4 _ _ hx⟩
    · obtain ⟨θ, Θ, B, h3, h4⟩ := tip_ray hk s
      refine ⟨θ, Θ, B, h3, fun j => ?_, h4 _ _ hx h1 h2⟩
      rcases hEX j with ⟨h7, -⟩ | ⟨h5, h6, -⟩
      · exact absurd ((hrd j).1 h7) h1
      · exact h4 _ _ (hX j) h5 h6
  obtain ⟨⟨h, hh⟩, hgx⟩ := hGx
  choose hs' hgX using hGX
  choose hs hhs using hs'
  obtain ⟨r1, r2, -, -, r5, r6, r7, T, hTn, hrem⟩ := turn hk hT hC hX hx oX ox
    (p := upPass k s u h) (ps := fun j => upPass k s (us (ns j)) (hs j)) ⟨rfl, rfl, rfl, hh⟩
    fun j => ⟨rfl, rfl, rfl, hhs j⟩
  have e0 : (upPass k s u h).remaining = remOf s u (arcOf x c) := by rw [remOf_eq, hh]; rfl
  have e1 : ∀ j, (upPass k s (us (ns j)) (hs j)).remaining = remOf s (us (ns j)) (arcOf (X j) c) :=
    fun j => by rw [remOf_eq, hhs j]; rfl
  have c0 : (upPass k s u h).retained.chart = ret s (arcOf x c) := by
    unfold Pass.retained ret; rw [hh]; rfl
  have c1 : ∀ j, (upPass k s (us (ns j)) (hs j)).retained.chart = ret s (arcOf (X j) c) :=
    fun j => by unfold Pass.retained ret; rw [hhs j]; rfl
  rw [e0] at r1 hrem
  simp only [e1] at r2 hrem
  rw [c0] at r5 r7
  simp only [c1] at r6 r7
  have hw := ends_walk hEx
  have hAr : Tendsto (fun j => arcOf (X j) c) atTop (𝓝 (arcOf x c)) :=
    arcOf_tendsto hC (fun j => (hX j).trav) hx.trav (tendsto_const_nhds (x := c)) (fun _ => hw) hw
  exact val_lim hk hF hM m (pay_dn2 hg r6 r5 r7 hAr) (fun j D => hgM _)
    (cv_ini (mov_mvU r1 hTn.1 hTn.2 hrem).flip) (fun j => inv_ini (flip_valid (r2 j)))
    (inv_ini (flip_valid r1)) hgX hgx

variable {u : Wall}

/-- The mean of the test `g` on the shield. -/
def E2 (k : ℝ) (s : Side) (g : Curve × Curve → ℝ≥0∞) (u : Wall) : ℝ≥0∞ :=
  ∫⁻ h, g (bothPasses k s u h) ∂(passWord k s u).field k

/-- The value with at most `n` pieces up and `m` pieces down. -/
def W2 (k : ℝ) (s : Side) (g : Curve × Curve → ℝ≥0∞) (n m : ℕ) (u : Wall) : ℝ≥0∞ :=
  val k s (Ψ2 k s g m u) n (ini k s u)

variable {g : Curve × Curve → ℝ≥0∞}

/-- The second pass. -/
theorem down_value2 (hk : ordinary k) (hD : Dbl k s u) (hg : Continuous g) (m : ℕ) :
    AEMeasurable (fun h => Ψ2 k s g m u (upPass k s u h).arc) ((passWord k s u).field k) ∧
      ∫⁻ h, Ψ2 k s g m u (upPass k s u h).arc ∂(passWord k s u).field k =
        ∫⁻ h, (if ((upPass k s u h).down.cursor m).done = true then g (bothPasses k s u h)
          else 0) ∂(passWord k s u).field k ∧
      ∀ᵐ h ∂(passWord k s u).field k, GG2 k s g m u (upPass k s u h).arc := by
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
      (hg.measurable).comp_aemeasurable hD.meas
    exact (h1.indicator₀ (hC.dm (0 + m))).congr (.of_forall fun h => ind_ite _ _ h)
  rw [← e0] at hm0
  obtain ⟨h1, h2⟩ := hC.value hD.smp hk hm0
  have h3 := hC.good hD.smp hk (G := fun _ _ => True) (I := fun _ _ => True)
    (fun n => .of_forall fun _ _ => trivial) (fun n => .of_forall fun _ _ => trivial) hm0
  rw [e0, zero_add] at h2
  have e1 : Chain.run k s.opp (fun h => arcH (upPass k s u h).endHistory)
      (fun n h => st ((upPass k s u h).down.cursor n))
      (fun n h => ((upPass k s u h).down.cursor n).done = true)
      (fun n h => ((upPass k s u h).down.cursor n).past) (dnPay2 g s) m 0 =
      fun h => Ψ2 k s g m u (upPass k s u h).arc := by
    funext h
    exact ite_eq_right Bool.false_ne_true
  rw [e1] at h1 h2
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h3] with h h4
  exact ⟨⟨h, rfl⟩, h4 Bool.false_ne_true⟩

/-- The first pass. -/
theorem up_value2 (hk : ordinary k) (hD : Dbl k s u) (hg : Continuous g) (n m : ℕ) :
    W2 k s g n m u = ∫⁻ h, (if ((upPass k s u h).cursor n).done = true then
      Ψ2 k s g m u (upPass k s u h).arc else 0) ∂(passWord k s u).field k ∧
      gd k s (Ψ2 k s g m u) (GG2 k s g m u) (fun _ => True) n (ini k s u) := by
  have := hD.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨g1, -, g3⟩ := down_value2 hk hD hg m
  have hC := chain_of_fresh (s := s) hk hD.smp hD.up (fun _ => rfl) (fun _ => rfl)
    (measurable_id (α := Unit))
  have e0 : ∀ N, Chain.run k s (fun _ : HField => id ()) (fun n h => st ((upPass k s u h).cursor n))
      (fun n h => ((upPass k s u h).cursor n).done = true)
      (fun n h => ((upPass k s u h).cursor n).past) (fun _ => Ψ2 k s g m u) 0 N =
      fun h => if ((upPass k s u h).cursor N).done = true then Ψ2 k s g m u (upPass k s u h).arc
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
      Ψ2 k s g m u (upPass k s u h).arc else 0) ((passWord k s u).field k) :=
    (g1.indicator₀ (hC.dm (0 + n))).congr (.of_forall fun h => ind_ite _ _ h)
  rw [← e0] at hm0
  obtain ⟨h1, h2⟩ := hC.value hD.smp hk hm0
  have h3 := hC.good hD.smp hk (G := fun _ => GG2 k s g m u) (I := fun _ _ => True)
    (fun n => by
      filter_upwards [g3] with h h4 hd
      rw [cursor_end hd]
      exact h4) (fun n => .of_forall fun _ _ => trivial) hm0
  rw [e0, zero_add] at h2
  have e1 : Chain.run k s (fun _ : HField => id ()) (fun n h => st ((upPass k s u h).cursor n))
      (fun n h => ((upPass k s u h).cursor n).done = true)
      (fun n h => ((upPass k s u h).cursor n).past) (fun _ => Ψ2 k s g m u) n 0 =
      fun _ => W2 k s g n m u := by
    funext h
    exact ite_eq_right Bool.false_ne_true
  rw [e1, lintegral_const, measure_univ, mul_one] at h2
  refine ⟨h2, ?_⟩
  obtain ⟨h, h4⟩ := h3.exists
  exact h4 Bool.false_ne_true

theorem low2 (hk : ordinary k) (hD : Dbl k s u) (hg : Continuous g) (n m : ℕ) :
    W2 k s g n m u ≤ E2 k s g u := by
  rw [(up_value2 hk hD hg n m).1]
  calc _ ≤ ∫⁻ h, Ψ2 k s g m u (upPass k s u h).arc ∂(passWord k s u).field k :=
        lintegral_mono fun h => by dsimp only; split_ifs; exacts [le_rfl, zero_le]
    _ ≤ _ := by
        rw [(down_value2 hk hD hg m).2.1]
        exact lintegral_mono fun h => by dsimp only; split_ifs; exacts [le_rfl, zero_le]


theorem reach2 (hk : ordinary k) (hD : Dbl k s u) (hg : Continuous g) {c : ℝ≥0∞}
    (hc : c < E2 k s g u) : ∃ n m, c < W2 k s g n m u := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have := hD.prob
  have h1 : AEMeasurable (fun h => g (bothPasses k s u h)) ((passWord k s u).field k) :=
    (hg.measurable).comp_aemeasurable hD.meas
  have hC := chain_of_fresh (s := s.opp) hk hD.smp hD.dn (fun _ => rfl) (fun _ => rfl) measurable_arcH
  have hC' := chain_of_fresh (s := s) hk hD.smp hD.up (fun _ => rfl) (fun _ => rfl)
    (measurable_id (α := Unit))
  obtain ⟨m, hm⟩ := trunc_tendsto (hD.term.mono fun h h2 => h2.2)
    (fun n => (h1.indicator₀ (hC.dm n)).congr (.of_forall fun h => ind_ite _ _ h)) hc
  obtain ⟨h2, h3, -⟩ := down_value2 hk hD hg m
  rw [← h3] at hm
  obtain ⟨n, hn⟩ := trunc_tendsto (hD.term.mono fun h h2 => h2.1)
    (fun n => (h2.indicator₀ (hC'.dm n)).congr (.of_forall fun h => ind_ite _ _ h)) hm
  exact ⟨n, m, by rwa [(up_value2 hk hD hg n m).1]⟩

/-- **The means are lower2 semicontinuous along moving walls.** -/
theorem lower2 (hk : ordinary k) (hF : ∀ s, AeFit k s) (hg : Continuous g) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hgM : ∀ c, g c ≤ M) {v : ℕ → Wall} (hv : Mov u v) (hD : Dbl k s u) (hDv : ∀ j, Dbl k s (v j))
    {c : ℝ≥0∞} (hc : c < E2 k s g u) : ∀ᶠ j in atTop, c < E2 k s g (v j) := by
  obtain ⟨n, m, h1⟩ := reach2 hk hD hg hc
  have h2 : Tendsto (fun j => W2 k s g n m (v j)) atTop (𝓝 (W2 k s g n m u)) :=
    val_lim hk (hF s) hM n (pay_up2 hk (hF s.opp) hg hM hgM m v u)
      (fun j A => val_le hk (fun D => hgM _) m _) (cv_ini hv) (fun j => inv_ini (hDv j).valid)
      (inv_ini hD.valid) (fun j => (up_value2 hk (hDv j) hg n m).2) (up_value2 hk hD hg n m).2
  filter_upwards [h2.eventually (lt_mem_nhds h1)] with j hj
  exact hj.trans_le (low2 hk (hDv j) hg n m)

end IGBlueprint.Lib.N9_4Fin
