import IGBlueprint.Lib.N8_4FinRem
import IGBlueprint.Lib.N8_4FinGen
import IGBlueprint.Lib.N8_1FinPay

/-!
# Node 8.4: the second pass

`dn_low`: the values of a pass along `σ` are lower semicontinuous along states whose words are neutral
beyond remote points, with one additional piece: a piece that reaches infinity in the limit may land
beyond the remote point, and then the pass continues along the boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Stop Trav Walk Emb realPt_mem sign_ne spots mem_spots heights_cum not_spot
  lam_pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- Charts that converge are near infinity far away, uniformly. -/
theorem cc_far {f : ℕ → SphereMap} {g : SphereMap} (h : CC f g) (hg : g pole = pole) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ j in atTop, dist (f j pole) pole < ε ∧
      ∀ t : ℝ, R ≤ |t| → dist (f j (realPt t)) pole < ε := by
  have h1 := h pole N17_2Chart.pole_mem
  rw [hg] at h1
  have h2 := h1.eventually (Metric.ball_mem_nhds pole hε)
  obtain ⟨P, hP, Q, hQ, h3⟩ := eventually_prod_iff.1 h2
  obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 hQ
  obtain ⟨R, hR⟩ := far_near hδ
  refine ⟨R, hP.mono fun j hj => ⟨h3 hj (h4 ⟨Metric.mem_ball_self hδ, N17_2Chart.pole_mem⟩),
    fun t ht => h3 hj (h4 ⟨hR (t : ℂ) ?_, realPt_mem t⟩)⟩⟩
  rwa [Complex.norm_real, Real.norm_eq_abs]

theorem finish_join' {a b : Curve} (h : a.finish = b.start) : (a.join b).finish = b.finish := by
  rw [WindSwap.join_eq h, N4_3Rep.finish_ofRaw, N7_3Fin.pj_apply]
  norm_num [Curve.finish]

variable {k : ℝ} {σ : Side}

theorem arc_ends {u : Wall} {x : St} (hx : Inv k σ u x) {c : Curve} (hc : Walk σ c) :
    x.1.finish = (c.map (ch x)).start ∧ (arcOf x c).finish = ch x c.finish := by
  have h1 := N7_3Fin.map_facts hc.sub (ch_cont x)
  have h2 : x.1.finish = (c.map (ch x)).start := by rw [h1.1, hc.start, hx.trav.tip]
  exact ⟨h2, (finish_join' h2).trans h1.2.1⟩

/-- The payoffs converge along converging curves. -/
def PayC (Φs : ℕ → Curve → ℝ≥0∞) (Φ : Curve → ℝ≥0∞) : Prop :=
  ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∀ (D : ℕ → Curve) (D₀ : Curve), Tendsto D atTop (𝓝 D₀) →
    (∀ j, (D j).trace ⊆ closure half) → D₀.trace ⊆ closure half →
    Tendsto (fun j => Φs (ns j) (D j)) atTop (𝓝 (Φ D₀))

/-- The relation of the states of the second pass. -/
def Dr (k : ℝ) (σ : Side) (c : ℝ) (X : ℕ → St) (x : St) : Prop :=
  ∃ T I L, Rl k σ T I X x ∧ Fw k σ c I X x L

/-- The remote point is beyond the marks. -/
theorem beyond_ev {T : ℕ → ℝ ≃o ℝ} (hT : ∀ y, Tendsto (T · y) atTop (𝓝 y)) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (w : Word) : ∀ᶠ j in atTop, T j 0 = 0 → Beyond (mvW (T j) w) (L j) := by
  have h1 : ∀ z ∈ w.breaks, ∀ᶠ j in atTop, |T j z| < L j := fun z _ =>
    ((hT z).abs.eventually (gt_mem_nhds (lt_add_one _))).mp
      ((hL.eventually_ge_atTop (|z| + 1)).mono fun j h2 h3 => h3.trans_le h2)
  filter_upwards [(Finset.eventually_all w.breaks).2 h1] with j hj h0 x hx
  have h2 : ∀ (s : Side) (m : ℝ × ℝ), m ∈ (mvW (T j) w).atSide s → |m.1| < L j := fun s m hm => by
    rw [mvW_atSide] at hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    exact hj _ (spots_breaks hm')
  rcases hx with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have := hj 0 (Finset.mem_insert_self _ _)
    rwa [h0] at this
  · exact h2 .left _ (List.get_mem _ _)
  · exact h2 .right _ (List.get_mem _ _)

/-- **The last piece.** -/
theorem dn_pole {T : ℕ → ℝ ≃o ℝ} {I : ℕ → Set ℝ} {X : ℕ → St} {x : St} {L : ℕ → ℝ} {c : ℝ}
    (h : Rl k σ T I X x) (hf : Fw k σ c I X x L) {us : ℕ → Wall} {u : Wall}
    (hX : ∀ j, Inv k σ (us j) (X j)) (hx : Inv k σ u x) {Φs : ℕ → Curve → ℝ≥0∞} {Φ : Curve → ℝ≥0∞}
    (hpay : PayC Φs Φ) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) {a : Stage} (ha : Fit σ x.2.1 a)
    (hl : a.life = ⊤) {b : ℕ → Stage} (hb : ∀ i, Fit σ (X i).2.1 (b i))
    (hp : Tendsto (fun i => (b i).path) atTop (𝓝 a.path))
    (hE : ∀ᶠ i in atTop, (b i).path.finish = pole ∨
      ∃ z : ℝ, L i ≤ σ.sign * z ∧ (b i).path.finish = realPt z) (m : ℕ) :
    Φ (arcOf x a.path) ≤ liminf (fun i => outS (Φs (ns i)) (val k σ (Φs (ns i)) (1 + m)) (X i) (b i))
      atTop := by
  set e : ℕ → Curve := fun i => if (b i).life = ⊤ then .const pole else
    (alongRay σ).map (ch (actS (X i) (b i))) with he
  have hP := h.arc (fun j => (hX j).trav) hx.trav hp (fun i => (hb i).walk) ha.walk
  have hlast := N7_3Fin.last_alongRay σ
  have hend := fun i => arc_ends (hX i) (hb i).walk
  have hY := fun i (hi : (b i).life ≠ ⊤) => inv_act (hX i) (hb i) hi
  have hend' := fun i (hi : (b i).life ≠ ⊤) => arc_ends (hY i hi) hlast.walk
  have hj : ∀ i, (arcOf (X i) (b i).path).finish = (e i).start := fun i => by
    by_cases hi : (b i).life = ⊤
    · simp only [he, ite_eq_left hi]
      rw [(const_ends pole).1, (hend i).2, StrongMarkov.path_finish' (hb i).gen hi, (hX i).trav.emb.inf]
    · simp only [he, ite_eq_right hi]
      exact (hend' i hi).1
  have hPf : (arcOf x a.path).finish = pole := by
    rw [(arc_ends hx ha.walk).2, StrongMarkov.path_finish' ha.gen hl, hx.trav.emb.inf]
  have hD := tendsto_far hP hPf hj fun ε hε => by
    obtain ⟨R, hR⟩ := cc_far h.chart hx.trav.emb.inf hε
    filter_upwards [hR, hE, hf.Lt.eventually_ge_atTop R] with i h1 h2 h3 p hpt
    by_cases hi : (b i).life = ⊤
    · simp only [he, ite_eq_left hi] at hpt
      rw [DefectA06.trace_const] at hpt
      rw [show p = pole from hpt, dist_self]
      exact hε
    · simp only [he, ite_eq_right hi] at hpt
      obtain ⟨z, hz, hz2⟩ := h2.resolve_left (fit_finish (hb i) hi)
      obtain ⟨xb, Sb, -, -⟩ := (hb i).stop_at (lt_top_iff_ne_top.2 hi)
      obtain ⟨B, hB⟩ := ax_of_stop Sb
      have hzb : z = xb := N7_3Fin.realPt_inj (hz2.symm.trans Sb.fin)
      subst hzb
      have hea := ch_bk (comp_cont (ch_cont (X i)) Sb.emb) (arcOf (X i) (b i).path)
        ((b i).reword (X i).2.1 (b i).life.toNNReal)
      rw [(N7_3Fin.map_facts hlast.walk.sub (ch_cont _)).2.2, N7_3Fin.alongRay_trace] at hpt
      obtain ⟨q, hq, rfl⟩ := hpt
      rcases hq with rfl | ⟨r, hr, rfl⟩
      · rw [(hY i hi).trav.emb.inf, dist_self]
        exact hε
      · rw [show ch (actS (X i) (b i)) (realPt r) = _ from hea (realPt_mem r)]
        show dist (ch (X i) ((b i).zipChart _ (realPt r))) pole < ε
        rw [hB.real r (.inl hr)]
        refine h1.2 _ ?_
        have h4 : σ.sign * z ≤ σ.sign * B r := by
          rw [← hB.zero]
          exact (sign_mv σ 0 r).2 (by rw [mul_zero]; exact hr)
        have h5 : σ.sign * B r ≤ |B r| := by
          cases σ
          · simp only [Side.sign, neg_mul, one_mul]; exact neg_le_abs _
          · simp only [Side.sign, one_mul]; exact le_abs_self _
        linarith
  have hsub : ∀ i, ((arcOf (X i) (b i).path).join (e i)).trace ⊆ closure half := fun i => by
    by_cases hi : (b i).life = ⊤
    · rw [N7_3Fin.trace_join (hj i)]
      refine union_subset (arc_sub (hX i) (hb i).walk) ?_
      simp only [he, ite_eq_left hi]
      rw [DefectA06.trace_const]
      exact singleton_subset_iff.2 N17_2Chart.pole_mem
    · simp only [he, ite_eq_right hi]
      exact arc_sub (hY i hi) hlast.walk
  have hlim := hpay ns hns _ _ hD hsub (arc_sub hx ha.walk)
  refine le_of_eq (Tendsto.liminf_eq (hlim.congr' ?_)).symm
  filter_upwards [hf.mx, hE] with i h1 h2
  by_cases hi : (b i).life = ⊤
  · unfold outS
    rw [ite_eq_left hi]
    simp only [he, ite_eq_left hi]
    have h3 : (arcOf (X i) (b i).path).finish = pole := by
      rw [hj i]
      simp only [he, ite_eq_left hi]
      exact (const_ends pole).1
    congr 1
    conv_lhs => rw [← h3]
    exact join_const _
  · unfold outS
    rw [ite_eq_right hi, add_comm 1 m, val]
    obtain ⟨z, hz, hz2⟩ := h2.resolve_left (fit_finish (hb i) hi)
    obtain ⟨xb, Sb, wb, -⟩ := (hb i).stop_at (lt_top_iff_ne_top.2 hi)
    obtain ⟨B, hB⟩ := ax_of_stop Sb
    have hzb : z = xb := N7_3Fin.realPt_inj (hz2.symm.trans Sb.fin)
    subst hzb
    have hnr : ¬ (actS (X i) (b i)).2.1.ready := ((hb i).dies (lt_top_iff_ne_top.2 hi)).thr
    have hE' : sit σ (actS (X i) (b i)).2.1 = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq => ?_
      have hq' : q ∈ sit σ (N7_3Fin.pushed (X i).2.1 (b i).toDrive.realDriver (b i).life.toNNReal) := by
        rw [← wb]; exact hq
      obtain ⟨h4, h5⟩ := (sit_ax Sb hB).1 hq'
      have h6 := h1 _ h5
      have h7 : ¬ σ.sign * B q ≤ σ.sign * B 0 := by
        rw [sign_mv, mul_zero, not_le]; exact h4
      rw [hB.zero] at h7
      exact h7 (h6.trans hz)
    rw [ite_eq_right hnr, ite_eq_left hE']
    simp only [he, ite_eq_right hi]
    rfl

/-- **The second pass is lower semicontinuous.** -/
theorem dn_low (hk : ordinary k) (hF : AeFit k σ) {c : ℝ} (hc : -2 < c) {us : ℕ → Wall} {u : Wall}
    {Φs : ℕ → Curve → ℝ≥0∞} {Φ : Curve → ℝ≥0∞} (hpay : PayC Φs Φ) (n : ℕ) {X : ℕ → St} {x : St}
    (hR : Dr k σ c X x) (hX : ∀ j, Inv k σ (us j) (X j)) (hx : Inv k σ u x)
    (hgX : ∀ j, gd k σ (Φs j) (fun _ => True) (fun _ => True) (1 + n) (X j))
    (hgx : gd k σ Φ (fun _ => True) (fun _ => True) n x) :
    val k σ Φ n x ≤ liminf (fun j => val k σ (Φs j) (1 + n) (X j)) atTop := by
  refine val_low hk hF (Gs := fun _ _ => True) (G := fun _ => True) (R := Dr k σ c) ?_ ?_ ?_ ?_ ?_ n id X x
    tendsto_id hR hX hx hgX hgx
  · rintro X x ⟨T, I, L, h, -⟩
    exact h.rd
  · rintro X x ms hms ⟨T, I, L, h, hf⟩
    exact ⟨_, _, _, h.sub hms, hf.sub hms⟩
  · rintro ns X x ⟨T, I, L, h, hf⟩ hX hx hr hE
    obtain ⟨-, h1, h2⟩ := rl_con hk h (fun j => (hX j).trav) hx.trav hE
    exact ⟨h1.mono fun j hj => hj.1, _, _, _, h2, fw_con hk h hf hX hx hE⟩
  · rintro ns X x hns ⟨T, I, L, h, hf⟩ hX hx hr
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.ze hr).and (h.hts.and (hf.In.and (beyond_ev h.lim hf.Lt x.2.1))))
    have hNt : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
    have hN' := fun j => hN (j + N) (Nat.le_add_left _ _)
    refine ⟨N, fun j => T (j + N), _, far_cp hk σ hr (fun y => (h.lim y).comp hNt) (fun j => (hN' j).1.1)
      (fun s => ?_) (hf.Lt.comp hNt) (fun j => (hN' j).2.2.2 (hN' j).1.1) (fun j => (hX _).ord)
      fun j => ?_, ?_, ?_⟩
    · rcases side_cases σ s with rfl | rfl
      · rw [total_of_big hk.1 hx.ord hf.big]
        exact hc
      · obtain ⟨r, h1, h2⟩ := ((cum_total x.2.1 σ.opp).and (eventually_ge_atTop 0)).exists
        rw [← h1]
        refine lt_of_lt_of_le ?_ (hx.hgt.cum_opp hk hx.ord h2)
        have := hk.1
        unfold avoid
        linarith
    · obtain ⟨-, ⟨S, hS, h1⟩, h2, -⟩ := hN' j
      refine ⟨S, hS, fun z hz => ?_⟩
      have h3 := h1 z hz
      rw [h2] at h3
      exact ⟨h3.1, fun h4 => h3.2 (not_le.2 h4)⟩
    · intro a ha hl ms hms d b hd0 hd hb hs hp hz
      have hms' : Tendsto (fun i => ms i + N) atTop atTop := hNt.comp hms
      obtain ⟨φ, xa, A, -, -, hA, -, h2⟩ := act_step (h.sub hms') (fun j => hX _) hx hr ha hl hb hd0 hd hs hp ∅
        (fun z hz => absurd hz (Finset.notMem_empty z)) hz
      exact ⟨_, _, _, h2, fw_act (hf.sub hms') hx.ord ha hl hb hd0 hd hs hp hA⟩
    · intro a ha hl ms hms b hb hp hE _ _ m
      have hms' : Tendsto (fun i => ms i + N) atTop atTop := hNt.comp hms
      exact dn_pole (h.sub hms') (hf.sub hms') (fun j => hX _) hx hpay (hns.comp hms') ha hl hb hp hE m
  · rintro ns X x hns ⟨T, I, L, h, hf⟩ hX hx hr - hE - - m
    exfalso
    have h1 := hx.hgt.thr hk hx.ord hr
    have h2 := total_of_big hk.1 hx.ord hf.big
    have h3 : x.2.1.cum σ 0 = x.2.1.total σ := by
      rw [N14_1.cum_list', N8_3Fin.total_eq_sum]
      congr 1
      refine List.map_congr_left fun p hp => ite_eq_left ?_
      by_contra h0
      have h4 : p.1 ≠ 0 := fun e => h0 (by rw [e, abs_zero])
      have h5 : p.1 ∈ sit σ x.2.1 := ⟨⟨p.2, hp⟩, lt_of_le_of_ne (N7_3Fin.signs hx.ord σ _ hp)
        (mul_ne_zero (sign_ne σ) h4).symm⟩
      rw [hE] at h5
      exact h5
    linarith

end IGBlueprint.Lib.N8_4Fin
