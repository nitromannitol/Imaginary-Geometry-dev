import IGBlueprint.Lib.N68_4FinPla
import IGBlueprint.Lib.N48_5FinPai
import IGBlueprint.Lib.N49_2Fin

/-!
# Node 68.4: the step `PlainStep`

`pln_pair`: a point which the order rule of 36.2 puts before the target has no winding with it, outside a countable set of times.
`plainStep`: the plain filling has no two intervals which wind around each other. Open inputs: 34.2, 34.3, 34.4, 35.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (RT Ur)
open IGBlueprint.Lib.N36_2Fin (Open35_3 HA Prior Rule swl Once)
open IGBlueprint.Lib.N48_5Fin (Rst mem_Rst)

variable {A : Curve} {u : ℂ} {r : Radial}

/-- **A pair in the order of the rule.** -/
theorem pln_pair (P : Pln A u r) : ∃ N : Set ℝ, N.Countable ∧ ∀ b ∈ one A, b ∉ N → ∀ c ∈ one A, b < c → A.run c = pt u →
    (∃ ζ ∈ D, diskToHalf u (pt ζ) = A.run b ∧ (∃ t, ζ ∉ r.dom t) ∧ r.V 1 (swl r ζ) - r.W (swl r ζ) ∈ Ioo 0 (2 * π)) →
    box (qx (crv A)) (-1) b (qx (crv A)) c 2 = 0 := by
  have hu := P.brn.hu
  choose s hs using off_clo P.whole hu P.shape P.prj
  refine ⟨s '' Jr, Jr_countable.image s, fun b hb hbN c hc hbc ec => ?_⟩
  rintro ⟨ζ, hζ, eb, hne, hg⟩
  have mem : ∀ t, A.run b ∈ (⟨u, r, 1, t⟩ : OneCut).U ↔ ζ ∈ r.dom t := fun t => by
    show A.run b ∈ diskToHalf u '' (pt '' r.dom t) ↔ _
    rw [image_image, ← eb]
    exact (N49_1Fin.isEmb hu).injective.mem_set_image (s := r.dom t) (a := ζ)
  have hσ : 0 < swl r ζ := by
    have h0 : ζ ∈ r.dom 0 := by rw [show r.dom 0 = D from N24_2Fin.dom_zero _]; exact hζ
    obtain ⟨δ, hδ, h1⟩ := N49_1Fin.right_open P.whole h0
    have h2 : δ.toNNReal ≤ swl r ζ := le_csInf hne fun t ht => by
      by_contra h'
      refine ht (h1 t ?_)
      have := NNReal.coe_lt_coe.2 (not_le.1 h')
      rwa [Real.coe_toNNReal _ hδ.le, ← zero_add δ] at this
    exact (Real.toNNReal_pos.2 hδ).trans_le h2
  have s0 := fine_zero hu P.fine
  refine P.brn.pair zero_Jr s0 (zat_zero hu P.shape P.sparse (P.brn.blk 0 zero_Jr s0).1) hσ hg hb hc hbc (fun t ht => ?_) (fun t ht hσt _ => ?_) fun t => ?_
  · rw [mem]
    by_contra h'
    exact absurd (csInf_le (OrderBot.bddBelow _) h') (not_le.2 ht)
  · refine hs t b hb (fun e => hbN ⟨t, ht, e.symm⟩) ?_
    have h1 : A.run b ∉ (⟨u, r, 1, t⟩ : OneCut).U := by
      rw [mem]
      obtain ⟨t', h1, h2⟩ := exists_lt_of_csInf_lt hne hσt
      exact fun h' => h1 (N20_2.radialDomain_anti h2.le h')
    exact h1
  · rw [ec]
    exact ⟨pt 0, ⟨0, N49_1Fin.zero_dom P.whole t, rfl⟩, N49_1Fin.toHalf_zero⟩

/-- A property of almost every point holds somewhere in each open set. -/
theorem pick_ae {O : Set ℂ} (hO : IsOpen O) {v : ℂ} (hv : v ∈ O) (hOH : O ⊆ H) {p : ℂ → Prop} (h : ∀ᵐ w ∂HA, p w) : ∃ w ∈ O, p w := by
  by_contra hn
  push Not at hn
  have h1 := (ae_restrict_iff' N36_2Fin.Fub.isOpenH.measurableSet).1 h
  have h2 : volume O = 0 := measure_mono_null (fun w hw => fun h' : w ∈ H → p w => hn w hw (h' (hOH hw))) h1
  exact (hO.measure_pos volume ⟨v, hv⟩).ne' h2

/-- **A dense set of targets is enough.** -/
theorem nox_dense (hA : N36_2Fin.Shape A) (sA : N36_2Fin.Sparse A) {U : Set ℂ} (hU : U ⊆ H) (hd : ∀ O : Set ℂ, IsOpen O → O ⊆ H → O.Nonempty → (O ∩ U).Nonempty)
    (h1 : ∀ u ∈ U, Once A u) {R : ℂ → ℂ → Prop} (h2 : ∀ u ∈ U, ∀ᵐ w ∂HA, Prior A w u → R u w)
    (h3 : ∀ u ∈ U, ∃ N : Set ℝ, N.Countable ∧ ∀ b ∈ one A, b ∉ N → ∀ c ∈ one A, b < c → A.run c = pt u → (∀ w ∈ H, A.run b = pt w → R u w) →
      box (qx (crv A)) (-1) b (qx (crv A)) c 2 = 0) : Nox (crv A) := by
  have hq := shape_pth hA
  have hcl := hA.2.2.2.1.le
  set S : Set ℝ := {t | ∃ u ∈ U, A.times (pt u) = {t}} with hS
  have hSo : S ⊆ one A := fun t ⟨u, hu, e⟩ => ⟨u, hU hu, e⟩
  refine nox_of_reg hq (S := S) (fun t ht => one_reg hcl (hSo ht)) (fun t ht => Metric.mem_closure_iff.2 fun ε hε => ?_) ?_
  · obtain ⟨t', ⟨v, hv, e⟩, htt⟩ := Metric.mem_closure_iff.1 (sA.2 ht) (ε / 2) (by positivity)
    obtain ⟨O, hO, hvO, hOH, hn⟩ := N36_2Fin.near hv e (half_pos hε)
    obtain ⟨u, huO, hu⟩ := hd O hO hOH ⟨v, hvO⟩
    have e' := N36_2Fin.times_of_once (h1 u hu)
    refine ⟨_, ⟨u, hu, e'⟩, ?_⟩
    have h4 := hn u huO _ (N36_2Fin.first_mem (h1 u hu))
    calc dist t (A.firstTime {pt u}) ≤ dist t t' + dist t' (A.firstTime {pt u}) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add htt (by rw [dist_comm]; exact h4)
      _ = ε := by ring
  · rintro b hb c hc hbc
    obtain ⟨v, hv, ev⟩ := hb
    obtain ⟨u, hu, eu⟩ := hc
    have bo : b ∈ one A := ⟨v, hU hv, ev⟩
    have co : c ∈ one A := ⟨u, hU hu, eu⟩
    have g := hq.gd (one_reg hcl bo) (one_reg hcl co) hbc
    have b0 : (-1 : ℝ) < b := by linarith [(one_mem bo).1.1]
    obtain ⟨δ, hδ, hm⟩ := move_right (I := univ) ordConnected_univ hq.qx_cont.continuousOn (mem_univ b) g b0
    obtain ⟨N, hN, h4⟩ := h3 u hu
    obtain ⟨O, hO, hvO, hOH, hn⟩ := N36_2Fin.near (hU hv) ev (lt_min hδ (sub_pos.2 hbc))
    have hNc : {w : ℂ | pt w ∈ A.run '' N}.Countable := (hN.image A.run).preimage OnePoint.coe_injective
    obtain ⟨w, hwO, w1, w2, w3⟩ := pick_ae hO hvO hOH ((h2 u hu).and (sA.1.and (hNc.ae_notMem HA)))
    obtain ⟨f1, f2⟩ := N36_2Fin.first_mem w2
    set b' := A.firstTime {pt w} with hb'
    have h5 := hn w hwO b' ⟨f1, f2⟩
    have h6 : b' < c := by
      have := (abs_lt.1 (h5.trans_le (min_le_right _ _))).2
      linarith
    have hc' : A.run c = pt u := by
      have h7 : c ∈ A.times (pt u) := by rw [eu]; rfl
      exact h7.2
    rw [← (hm b' (mem_univ _) (h5.trans_le (min_le_left _ _))).2.2]
    refine h4 b' ⟨w, hOH hwO, N36_2Fin.times_of_once w2⟩ (fun h' => w3 ⟨b', h', f2⟩) c co h6 hc' fun w' _ e => ?_
    have : w' = w := OnePoint.coe_injective (e.symm.trans f2)
    subst this
    exact w1 (by show b' < A.firstTime {pt u}; rw [N36_2Fin.first_eq eu]; exact h6)

/-- **For almost every target the rule gives the order of almost every point.** -/
theorem rule_target (S : N49_2Fin.Steps) {K : ℝ} (hK : narrow K) :
    ∀ᵐ u ∂HA, ∀ᵐ g ∂Word.bare.field K, ∀ᵐ w ∂HA, Prior (N36_2Fin.plainFill K g) w u → Rule K u w g := by
  have h1 := Measure.ae_ae_of_ae_prod (N48_5Fin.pairStep S K hK)
  have hm : MeasurableSet (Rst K) := (S.measP K hK).2
  obtain ⟨hF, -⟩ := S.sort K hK
  filter_upwards [h1, N36_2Fin.Fub.HA_mem] with u h2 hu
  have h3 : MeasurableSet {q : ℂ × HField | Prior (N36_2Fin.plainFill K q.2) q.1 u ↔ ((u, q.1), q.2) ∈ Rst K} := by
    have a1 : Measurable fun q : ℂ × HField => (N36_2Fin.plainFill K q.2, ((u, q.1) : ℂ × ℂ)) :=
      (hF.1.comp measurable_snd).prodMk (measurable_const.prodMk measurable_fst)
    have a2 : Measurable fun q : ℂ × HField => (((u, q.1) : ℂ × ℂ), q.2) := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact (a1 N49_2Fin.meas_prior).iff (a2 hm)
  have hc := N48_5Fin.cts_ae S hK hu
  have h4 : ∀ᵐ w ∂HA, ∀ᵐ g ∂Word.bare.field K, (Prior (N36_2Fin.plainFill K g) w u ↔ ((u, w), g) ∈ Rst K) := by
    filter_upwards [h2, N36_2Fin.Fub.HA_mem] with w a1 hw
    filter_upwards [a1, hc] with g a2 a3
    exact a2.trans (mem_Rst hu hw a3).symm
  filter_upwards [(Measure.ae_ae_comm (p := fun w g => Prior (N36_2Fin.plainFill K g) w u ↔ ((u, w), g) ∈ Rst K) h3).1 h4] with g a1
  filter_upwards [a1] with w a2 a3 using (a2.1 a3).2.2.2

/-- **The step `PlainStep`.** -/
theorem plainStep (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h35 : Open35_3) : PlainStep := by
  intro K hK
  have S := N49_1Fin.steps36 h2 h3 h4 h35
  set V : Set ℂ := {u | u ∈ H ∧ ∀ᵐ g ∂Word.bare.field K, ∀ᵐ w ∂HA, Prior (N36_2Fin.plainFill K g) w u → Rule K u w g} with hV
  have hVa : ∀ᵐ u ∂HA, u ∈ V := N36_2Fin.Fub.HA_mem.and (rule_target (N49_2Fin.steps_of S) hK)
  obtain ⟨U₀, c0, d0⟩ := TopologicalSpace.exists_countable_dense V
  set U : Set ℂ := Subtype.val '' U₀ with hU
  have cU : U.Countable := c0.image _
  have hUV : U ⊆ V := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hd : ∀ O : Set ℂ, IsOpen O → O ⊆ H → O.Nonempty → (O ∩ U).Nonempty := fun O hO hOH ⟨v, hv⟩ => by
    obtain ⟨w, hw, hwV⟩ := pick_ae hO hv hOH hVa
    obtain ⟨x, x1, x2⟩ := d0.exists_mem_open (hO.preimage continuous_subtype_val) ⟨⟨w, hwV⟩, hw⟩
    exact ⟨x, x2, x, x1, rfl⟩
  have hall : ∀ᵐ g ∂Word.bare.field K, ∀ u ∈ U, Pln (N36_2Fin.plainFill K g) u (RT K u g) ∧ ∀ᵐ w ∂HA, Prior (N36_2Fin.plainFill K g) w u → Rule K u w g :=
    (ae_ball_iff cU).2 fun u hu => (pln_ae h2 h3 h4 h35 hK (hUV hu).1).and (hUV hu).2
  obtain ⟨u₀, -, hu₀⟩ := hd H N36_2Fin.Fub.isOpenH Subset.rfl ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
  filter_upwards [hall] with g hg
  have P₀ := (hg u₀ hu₀).1
  refine nox_dense P₀.shape P₀.sparse (fun u hu => (hUV hu).1) hd (fun u hu => (hg u hu).1.one) (R := fun u w => Rule K u w g) (fun u hu => (hg u hu).2) fun u hu => ?_
  obtain ⟨N, hN, h5⟩ := pln_pair (hg u hu).1
  refine ⟨N, hN, fun b hb hbN c hc hbc ec hR => h5 b hb hbN c hc hbc ec ?_⟩
  obtain ⟨w, hw, e⟩ := (one_mem hb).2.1
  obtain ⟨ζ, k1, k2, k3, k4⟩ := hR w hw e.symm
  exact ⟨ζ, k1, k2.trans e, k3, k4⟩

end IGBlueprint.Lib.N68_4Fin
