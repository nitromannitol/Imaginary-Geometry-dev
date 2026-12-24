import IGBlueprint.Lib.N8_4FinLast
import IGBlueprint.Lib.N9_4FinPair

/-!
# Node 12.2: symmetric reference law, changing the bottom displacement

Node 8.4 with tests of both arcs of the double pass: `up_endB`, `up_lowB`, `fst_low2` (after `N8_4FinEnd`, `N8_4FinUp`, `N8_4FinLast`);
`bottom_lower2`: the means are lower semicontinuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.BalP

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin IGBlueprint.Lib.N8_4Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N7_3Fin (Emb Fit realPt_mem sign_ne sign_opp mem_opp)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {T : ℕ → ℝ ≃o ℝ} {I : ℕ → Set ℝ} {X : ℕ → St} {x : St} {y : ℝ} {n : ℕ → ℝ}
  {β : ℝ} {u : Wall} {g : Curve × Curve → ℝ≥0∞} {a : ℕ → ℝ}

/-- The payoffs of the second passes. -/
theorem payC_dn2 (hg : Continuous g) {A : ℕ → Curve} {a : Curve}
    (hA : ∀ j, Emb (ret s (A j))) (ha : Emb (ret s a)) (hAt : Tendsto A atTop (𝓝 a)) (hR : CC (fun j => ret s (A j)) (ret s a)) :
    PayC (fun j => dnPay2 g s (A j)) (dnPay2 g s a) := by
  intro ns hns D D₀ hD hDs hD₀
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hcomp : ∀ {f : SphereMap}, Emb f → ContinuousOn (f ∘ exchange) (closure half) := fun hf =>
    hf.cont.comp hex N17_2Raw.mapsTo_exchange
  have h2 := ((hR.sub hns).comp (CC.const hex) (fun _ => N17_2Raw.mapsTo_exchange)
    N17_2Raw.mapsTo_exchange).map (fun j => hcomp (hA (ns j))) (hcomp ha) hD hDs hD₀
  exact (hg.tendsto _).comp ((hAt.comp hns).prodMk_nhds h2)

/-- **The end of the first pass.** -/
theorem up_endB (hk : ordinary k) (hF : AeFit k s.opp) (hg : Continuous g) (m : ℕ)
    {us : ℕ → Wall} (hβ : β < 0) (h : Rl k s T I X x) (hb : Bt k s β T I X x y n)
    (hX : ∀ j, Inv k s (us j) (X j)) (hx : Inv k s u x) {c : Curve} (hq : Tq k s β us u T I X x y c)
    (hGX : ∀ j, GG2 k s g (1 + m) (us j) (arcOf (X j) c)) (hGx : GG2 k s g m u (arcOf x c)) :
    Ψ2 k s g m u (arcOf x c) ≤ liminf (fun j => Ψ2 k s g (1 + m) (us j) (arcOf (X j) c)) atTop := by
  obtain ⟨θ, Θ, B, hT, oX, ox, hB, hN⟩ := hq
  obtain ⟨⟨h₀, hh⟩, hgx⟩ := hGx
  choose hs' hgX using hGX
  choose hs hhs using hs'
  obtain ⟨r1, r2, r3, r5, r6, r7, T', α, hTn, hα, hrem⟩ := turn2 hk hβ.ne hT h hb hX hx oX ox hB hN
    (p := upPass k s u h₀) (ps := fun j => upPass k s (us j) (hs j)) ⟨rfl, rfl, rfl, hh⟩
    fun j => ⟨rfl, rfl, rfl, hhs j⟩
  have e0 : (upPass k s u h₀).remaining = remOf s u (arcOf x c) := by rw [remOf_eq, hh]; rfl
  have e1 : ∀ j, (upPass k s (us j) (hs j)).remaining = remOf s (us j) (arcOf (X j) c) :=
    fun j => by rw [remOf_eq, hhs j]; rfl
  have c0 : (upPass k s u h₀).retained.chart = ret s (arcOf x c) := by
    unfold Pass.retained ret; rw [hh]; rfl
  have c1 : ∀ j, (upPass k s (us j) (hs j)).retained.chart = ret s (arcOf (X j) c) :=
    fun j => by unfold Pass.retained ret; rw [hhs j]; rfl
  rw [e0] at r1 r3 hrem
  simp only [e1] at r2 hrem
  rw [c0] at r5 r7
  simp only [c1] at r6 r7
  have hw := hT.last.walk
  have hAt : Tendsto (fun j => arcOf (X j) c) atTop (𝓝 (arcOf x c)) := by
    refine tendsto_join h.past (h.chart.map (fun j => ch_cont _) (ch_cont x) (tendsto_const_nhds (x := c)) (fun j => hw.sub) hw.sub)
      (fun j => ?_) ?_
    · exact (arc_ends (hX j) hw).1
    · exact (arc_ends hx hw).1
  refine dn_low hk hF (c := -2 - (remOf s u (arcOf x c)).bottom) (by rw [r3]; linarith)
    (payC_dn2 hg r6 r5 hAt r7) m (dr_flip hk r1 hTn hα hrem) (fun j => inv_ini (flip_valid (r2 j)))
    (inv_ini (flip_valid r1)) hgX hgx

/-- **The first pass is lower semicontinuous.** -/
theorem up_lowB (hk : ordinary k) (hF : ∀ s, AeFit k s) (hg : Continuous g) (m : ℕ)
    {us : ℕ → Wall} {u : Wall} (hβ : β < 0) (n : ℕ) {X : ℕ → St} {x : St} (hR : Ur k s β X x)
    (hX : ∀ j, Inv k s (us j) (X j)) (hx : Inv k s u x)
    (hgX : ∀ j, gd k s (Ψ2 k s g (1 + m) (us j)) (GG2 k s g (1 + m) (us j)) (fun _ => True) n (X j))
    (hgx : gd k s (Ψ2 k s g m u) (GG2 k s g m u) (fun _ => True) n x) :
    val k s (Ψ2 k s g m u) n x ≤ liminf (fun j => val k s (Ψ2 k s g (1 + m) (us j)) n (X j)) atTop := by
  have key := val_low hk (hF s) (us := us) (u := u) (Φs := fun j => Ψ2 k s g (1 + m) (us j))
    (Φ := Ψ2 k s g m u) (Gs := fun j => GG2 k s g (1 + m) (us j)) (G := GG2 k s g m u) (e := 0)
    (R := Ur k s β) ?_ ?_ ?_ ?_ ?_ n id X x tendsto_id hR hX hx
  · simp only [Nat.zero_add] at key
    exact key hgX hgx
  · rintro X x ⟨T, I, y, n, h, -⟩
    exact h.rd
  · rintro X x ms hms ⟨T, I, y, n, h, hb⟩
    exact ⟨_, _, _, _, h.sub hms, hb.sub hms⟩
  · rintro ns X x ⟨T, I, y, n, h, hb⟩ hX hx hr hE
    obtain ⟨-, h1, h2⟩ := rl_con hk h (fun j => (hX j).trav) hx.trav hE
    exact ⟨h1.mono fun j hj => hj.1, _, _, _, _, h2, bt_con hk h hb (fun j => (hX j).trav) hx.trav hE⟩
  · rintro ns X x hns ⟨T, I, y, n, h, hb⟩ hX hx hr
    obtain ⟨N, hcp⟩ := up_cp hk (hF s) h hb hX hx hr
    have hNt : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
    refine ⟨N, _, _, hcp, ?_, ?_⟩
    · intro a ha hl ms hms d b hd0 hd hb' hs hp hz
      have hms' : Tendsto (fun i => ms i + N) atTop atTop := hNt.comp hms
      obtain ⟨φ, xa, A, -, h1, hA, -, h2⟩ := act_step (h.sub hms') (fun j => hX _) hx hr ha hl hb' hd0 hd hs hp
        {y} (fun z hz => by rw [Finset.mem_singleton.1 hz]; exact hb.yo) hz
      have h3 := (hb.sub hms').adj (φ := φ) (h1.mono fun j hj => hj y (Finset.mem_singleton_self y))
      exact ⟨_, _, _, _, h2, bt_act h3 hx.ord hr ha hl hb' hd0 hd hs hp hA⟩
    · intro a ha hl ms hms b hb' hp hE hG hGs m'
      have hms' : Tendsto (fun i => ms i + N) atTop atTop := hNt.comp hms
      obtain ⟨M, hM⟩ := eventually_atTop.1 hE
      have hMt : Tendsto (fun i => i + M) atTop atTop := tendsto_add_atTop_nat M
      have hM' : ∀ i, (b (i + M)).path = a.path := fun i => hM _ (Nat.le_add_left _ _)
      have hbl : ∀ i, (b (i + M)).life = ⊤ := fun i => by
        by_contra hl'
        exact fit_finish (hb' _) hl' (by rw [hM' i]; exact StrongMarkov.path_finish' ha.gen hl)
      rw [← liminf_nat_add _ M]
      have h1 := h.sub (hms'.comp hMt)
      have h2 := hb.sub (hms'.comp hMt)
      have h3 := up_endB hk (hF s.opp) hg m (us := fun i => us (ns (ms (i + M) + N))) hβ h1 h2 (fun j => hX _)
        hx (tq_active h1 h2 (fun j => hX _) hx hr ha hl) (fun i => by
          have := hGs (i + M) (hbl i)
          rwa [hM' i] at this) hG
      refine h3.trans (le_of_eq (congrArg (fun f => liminf f atTop) (funext fun i => ?_)))
      unfold outS
      rw [ite_eq_left (hbl i), hM' i]
      rfl
  · rintro ns X x hns ⟨T, I, y, n, h, hb⟩ hX hx hr hrX hE hG hGs m'
    obtain ⟨M, hM⟩ := eventually_atTop.1 (sit_empty h hb hE)
    have hMt : Tendsto (fun i => i + M) atTop atTop := tendsto_add_atTop_nat M
    have hEX : ∀ i, sit s (X (i + M)).2.1 = ∅ := fun i => hM _ (Nat.le_add_left _ _)
    rw [← liminf_nat_add _ M]
    have h1 := h.sub hMt
    have h2 := hb.sub hMt
    have h3 := up_endB hk (hF s.opp) hg m (us := fun i => us (ns (i + M))) hβ h1 h2 (fun j => hX _) hx
      (tq_ray hk h1 h2 (fun j => hX _) hx hr hE (fun j => hrX _) hEX) (fun i => hGs _ (hEX i)) hG
    refine h3.trans (le_of_eq (congrArg (fun f => liminf f atTop) (funext fun i => ?_)))
    rw [val, ite_eq_right (hrX _), ite_eq_left (hEX i)]

theorem fst_low2 (hk : ordinary k) (hF : ∀ s, AeFit k s) (hg : Continuous g) (hβ : u.bottom < 0)
    (ha : ∀ j, 0 < a j ∧ ∀ m ∈ u.steps, a j < m.1) (ha0 : Tendsto a atTop (𝓝 0)) (hD : Dbl k s u)
    (hDv : ∀ j, Dbl k s (u.changeBottom (a j))) (n m : ℕ) :
    W2 k s g n m u ≤ liminf (fun j => W2 k s g (n + 1) (1 + m) (u.changeBottom (a j))) atTop := by
  have hu := hD.valid
  have hv := fun j => (hDv j).valid
  have hr : ∀ j, (passWord k s (u.changeBottom (a j))).ready := fun j =>
    (pw_ready hk s (hv j)).2 (by show 0 < -u.bottom; linarith)
  have hP : IsProbabilityMeasure (chordal k (tw k s u.bottom 1)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (tw_ready hk s hβ one_pos).1
  have e1 : W2 k s g n m u = ∫⁻ _, W2 k s g n m u ∂chordal k (tw k s u.bottom 1) := by
    rw [lintegral_const, measure_univ, mul_one]
  have e2 : ∀ j, W2 k s g (n + 1) (1 + m) (u.changeBottom (a j)) =
      ∫⁻ c, outS (Ψ2 k s g (1 + m) (u.changeBottom (a j)))
        (val k s (Ψ2 k s g (1 + m) (u.changeBottom (a j))) n) (ini k s (u.changeBottom (a j)))
        (rdr k (passWord k s (u.changeBottom (a j))) c) ∂chordal k (passWord k s (u.changeBottom (a j))) :=
    fun j => by
      show val k s _ (n + 1) _ = _
      rw [val, ite_eq_left (show (ini k s (u.changeBottom (a j))).2.1.ready from hr j)]
      rfl
  obtain ⟨J, hJ, hJl⟩ := one_cp hk s hu hβ ha ha0
  have hgv := fun j => (up_value2 hk (hDv j) hg (n + 1) (1 + m)).2
  have hgj := fun j => (hgv j).2.1 (hr j)
  have hfj := fun j => ae_fit (hF s) hk (inv_ini (k := k) (s := s) (hv j)) (hr j)
  rw [e1]
  simp only [e2]
  refine coupled_low hJ (B := fun _ j => {p | p.1.map (dilation (a j)) ≠ p.2}) (fun _ => hJl)
    (fun j => (hgj j).1) (fun j => (hfj j).and (hgj j).2) ?_
  filter_upwards [die_fit hk s hβ] with c hc ms hms c' hgs hBs
  obtain ⟨hcp, hcF, hcf, hl⟩ := hc
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hBs 0)
  have hMt : Tendsto (fun i => ms (i + M)) atTop atTop := hms.comp (tendsto_add_atTop_nat M)
  rw [← liminf_nat_add _ M]
  set b : ℕ → Stage := fun i => rdr k (passWord k s (u.changeBottom (a (ms (i + M))))) (c' (i + M)) with hb
  set d : ℕ → ℝ≥0 := fun i => ⟨a (ms (i + M)), (ha _).1.le⟩ with hd
  have hd0 : ∀ i, 0 < d i := fun i => (ha (ms (i + M))).1
  have hbp : ∀ i, (b i).path = (rdr k (tw k s u.bottom 1) c).path.map (dilation (d i)) := fun i => by
    rw [show (b i).path = c' (i + M) from (hgs (i + M)).1.1, hcp]
    exact (not_not.1 (hM (i + M) (Nat.le_add_left _ _))).symm
  have hbf : ∀ i, N7_3Fin.Fit s (passWord k s (u.changeBottom (d i))) (b i) := fun i => (hgs (i + M)).1.2.2
  have hbs : ∀ i, Scaled (d i) (rdr k (tw k s u.bottom 1) c) (b i) := fun i =>
    scaled_of_path hcF (hgs (i + M)).1.2.1 (hd0 i) (hbp i)
  have hbl : ∀ i, (b i).life ≠ ⊤ := fun i => scaled_life hl (hbs i)
  have h1 := fst_ur hk hu hβ hcf hl hd0 (ha0.comp hMt) (fun i => (ha _).2) hbf hbs hbp
  have h2 := up_lowB hk hF hg m (us := fun i => u.changeBottom (d i)) hβ n h1
    (fun i => inv_act (inv_ini (hv _)) (hbf i) (hbl i)) (inv_ini hu)
    (fun i => (hgs (i + M)).2.2 (hbl i)) (up_value2 hk hD hg n m).2
  refine h2.trans (le_of_eq (congrArg (fun f => liminf f atTop) (funext fun i => ?_)))
  show _ = outS _ _ _ (b i)
  unfold outS
  rw [ite_eq_right (hbl i)]
  rfl

/-- **The means are lower semicontinuous under the change of the bottom displacement.** -/
theorem bottom_lower2 (hk : ordinary k) (hF : ∀ s, AeFit k s) (hg : Continuous g) (hβ : u.bottom < 0)
    (ha : ∀ j, 0 < a j ∧ ∀ m ∈ u.steps, a j < m.1) (ha0 : Tendsto a atTop (𝓝 0)) (hD : Dbl k s u)
    (hDv : ∀ j, Dbl k s (u.changeBottom (a j))) {c : ℝ≥0∞} (hc : c < E2 k s g u) :
    ∀ᶠ j in atTop, c < E2 k s g (u.changeBottom (a j)) := by
  obtain ⟨n, m, h1⟩ := reach2 hk hD hg hc
  filter_upwards [eventually_lt_of_lt_liminf (h1.trans_le (fst_low2 hk hF hg hβ ha ha0 hD hDv n m))]
    with j hj
  exact hj.trans_le (low2 hk (hDv j) hg _ _)

end IGBlueprint.Lib.N12_2Fin.BalP
