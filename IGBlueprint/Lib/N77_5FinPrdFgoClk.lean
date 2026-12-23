import IGBlueprint.Lib.N77_5FinPrdFgoAgr
import IGBlueprint.Lib.N77_5FinPrdCnt
import IGBlueprint.Lib.N8_2ArcTwist

/-!
# 77.5, geometry given the first path: the times of the exterior part on the lift of the second path

`chase`: two clocks of one curve. `join_times`: if the second path is `(E.join M).join F` with `M` simple, its lift runs over `E` up to a time
`σ₁`, over the open path `M` between `σ₁` and `σ₂`, in the direction of `M`, and over `F` from `σ₂` on.
-/

set_option autoImplicit false
noncomputable section

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd.Fgo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N77_5FinFst.Len

local notation "𝕀" => unitInterval

/-- **Two clocks of one curve.** -/
theorem chase {g g' : RawCurve} (h : Curve.ofRaw g = Curve.ofRaw g') : ∃ r ρ : 𝕀 → 𝕀, Monotone r ∧ (∀ w, g w = g' (r w)) ∧
    (∀ s, g (ρ s) = g' s) ∧ (∀ w s, w < ρ s → r w ≤ s) ∧ (∀ w s, ρ s < w → s ≤ r w) ∧ Monotone ρ := by
  have hcost : matchCost g g' = 0 := by rw [← CurveBorel.fd_ofRaw, h]; exact _root_.dist_self (Curve.ofRaw g')
  have hm : ∀ n : ℕ, ∃ e : 𝕀 ≃o 𝕀, mc g g' e < 1 / ((n:ℝ) + 1) := fun n => CurveBorel.exists_mc_lt (by rw [hcost]; positivity)
  choose e he using hm
  have hd : ∀ n u, dist (g u) (g' (e n u)) ≤ 1 / ((n:ℝ) + 1) := fun n u =>
    (dist_le_sdist _ _).trans ((le_mc g g' (e n) u).trans (he n).le)
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have t0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) 𝒰 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left h𝒰
  have hl : ∀ f : ℕ → 𝕀, ∃ x, Tendsto f 𝒰 (𝓝 x) := fun f => by
    obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map f) (by simp)
    exact ⟨x, hx⟩
  choose r hr using fun w => hl fun n => e n w
  choose ρ hρ using fun s => hl fun n => (e n).symm s
  refine ⟨r, ρ, fun a b hab => le_of_tendsto_of_tendsto' (hr a) (hr b) fun n => (e n).monotone hab, fun w => ?_, fun s => ?_,
    fun w s hw => ?_, fun w s hw => ?_, fun a b hab => le_of_tendsto_of_tendsto' (hρ a) (hρ b) fun n => (e n).symm.monotone hab⟩
  · refine tendsto_nhds_unique (tendsto_const_nhds (f := (𝒰 : Filter ℕ))) ?_
    have h1 : Tendsto (fun n => g' (e n w)) 𝒰 (𝓝 (g' (r w))) := (g'.continuous.tendsto _).comp (hr w)
    exact h1.congr_dist (squeeze_zero (fun n => dist_nonneg) (fun n => by rw [dist_comm]; exact hd n w) t0)
  · have h1 : Tendsto (fun n => g ((e n).symm s)) 𝒰 (𝓝 (g (ρ s))) := (g.continuous.tendsto _).comp (hρ s)
    refine tendsto_nhds_unique h1 ((tendsto_const_nhds (x := g' s)).congr_dist ?_)
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) t0
    have := hd n ((e n).symm s)
    rwa [OrderIso.apply_symm_apply, dist_comm] at this
  · refine le_of_tendsto (hr w) ?_
    filter_upwards [(hρ s).eventually_const_lt hw] with n hn
    exact ((e n).lt_symm_apply.1 hn).le
  · refine ge_of_tendsto (hr w) ?_
    filter_upwards [(hρ s).eventually_lt_const hw] with n hn
    exact ((e n).symm_apply_lt.1 hn).le

/-- The lift stays at no point. -/
theorem no_rest {b : Passage} (hb : b.line) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (z : Sph) : ∃ t ∈ Ioo p q, ex b t ≠ z := by
  by_contra! hn
  have pb := N77_5Tips.properLine_of_line hb
  have h1 : (fun t => pt (lineArc b.pos t)) '' Ioo p q ⊆ {u ∈ ({pt (-1)} ∪ {pt 1}) ∪ range packed | expPacked u = z} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨.inr ⟨b.pos (N29_5Fin.lt t), ?_⟩, hn t ht⟩
    exact (N77_5Second.arc_mid ⟨hp.trans_lt ht.1, ht.2.trans_le hq⟩).symm
  have h2 : (Ioo p q).Countable := by
    refine MapsTo.countable_of_injOn (f := fun t => pt (lineArc b.pos t)) (fun t ht => h1 ⟨t, ht, rfl⟩) (fun s hs t ht e => ?_)
      (packed_countable z)
    exact N77_5Second.arc_inj hb ⟨hp.trans hs.1.le, hs.2.le.trans hq⟩ ⟨hp.trans ht.1.le, ht.2.le.trans hq⟩ e
  exact (Cardinal.mk_Ioo_real hpq ▸ Cardinal.aleph0_lt_continuum).not_ge (Cardinal.le_aleph0_iff_set_countable.2 h2)

/-- The times of `M` on the lift `b` of `(E.join M).join F`. -/
structure Tms (E M F : Curve) (b : Passage) (σ₁ σ₂ : ℝ) (t : ℝ → ℝ) : Prop where
  h1 : σ₁ ∈ 𝕀
  h2 : σ₂ ∈ 𝕀
  h12 : σ₁ < σ₂
  e₁ : ex b σ₁ = M.start
  e₂ : ex b σ₂ = M.finish
  pre : ∀ σ ∈ Icc 0 σ₁, ex b σ ∈ E.trace
  post : ∀ σ ∈ Icc σ₂ 1, ex b σ ∈ F.trace
  tm : ∀ σ ∈ Ioo σ₁ σ₂, t σ ∈ Ioo (0 : ℝ) 1 ∧ ex b σ = M.run (t σ)
  t0 : Tendsto t (𝓝[>] σ₁) (𝓝 0)
  t1 : Tendsto t (𝓝[<] σ₂) (𝓝 1)

/-- The clock of `(E.join M).join F`. -/
theorem join_clock {E M F : Curve} (h1 : E.finish = M.start) (h2 : M.finish = F.start) : ∃ T : RawCurve, (E.join M).join F = Curve.ofRaw T ∧
    (∀ u : 𝕀, (u : ℝ) ≤ 1 / 4 → T u ∈ E.trace) ∧ (∀ u : 𝕀, 1 / 4 ≤ (u : ℝ) → (u : ℝ) ≤ 1 / 2 → T u = M.run (4 * u - 1)) ∧
      ∀ u : 𝕀, 1 / 2 ≤ (u : ℝ) → T u ∈ F.trace := by
  have r1 : E.rep 1 = M.rep 0 := by rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]; exact h1
  have r2 : M.rep 1 = F.rep 0 := by rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]; exact h2
  have app : ∀ {p q : RawCurve}, p 1 = q 0 → ∀ u, N1_1J.conc (p, q) u = N1_1J.concF p q u := fun {p q} h u => by
    unfold N1_1J.conc; rw [dite_eq_left (show (p, q).1 1 = (p, q).2 0 from h)]; rfl
  have low : ∀ {p q : RawCurve}, p 1 = q 0 → ∀ u : 𝕀, (hu : (u : ℝ) ≤ 1 / 2) → N1_1J.conc (p, q) u = p ⟨2 * u, by linarith [u.2.1], by linarith⟩ :=
    fun {p q} h u hu => by
      rw [app h]; unfold N1_1J.concF; rw [ite_eq_left hu, projIcc_of_mem _ (show 2 * (u : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by linarith [u.2.1], by linarith⟩)]
  have high : ∀ {p q : RawCurve}, p 1 = q 0 → ∀ u : 𝕀, (hu : 1 / 2 ≤ (u : ℝ)) → N1_1J.conc (p, q) u = q ⟨2 * u - 1, by linarith, by linarith [u.2.2]⟩ :=
    fun {p q} h u hu => by
      rcases hu.eq_or_lt with h0 | h0
      · rw [low h u h0.symm.le]
        have a1 : (⟨2 * u, by linarith [u.2.1], by linarith⟩ : 𝕀) = 1 := Subtype.ext (by show 2 * (u : ℝ) = 1; linarith)
        have a2 : (⟨2 * u - 1, by linarith, by linarith [u.2.2]⟩ : 𝕀) = 0 := Subtype.ext (by show 2 * (u : ℝ) - 1 = 0; linarith)
        rw [a1, a2, h]
      · rw [app h]; unfold N1_1J.concF; rw [ite_eq_right (not_le.2 h0), projIcc_of_mem _ (show 2 * (u : ℝ) - 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith [u.2.2]⟩)]
  have hEM : E.join M = Curve.ofRaw (N1_1J.conc (E.rep, M.rep)) := by
    conv_lhs => rw [← N17_2Chart.ofRaw_rep E, ← N17_2Chart.ofRaw_rep M]
    exact N8_2Arc.join_ofRaw _ _ r1
  have r3 : N1_1J.conc (E.rep, M.rep) 1 = F.rep 0 := by
    rw [high r1 1 (by norm_num), ← r2]; congr 1; exact Subtype.ext (by norm_num)
  refine ⟨N1_1J.conc (N1_1J.conc (E.rep, M.rep), F.rep), ?_, fun u hu => ?_, fun u h3 h4 => ?_, fun u hu => ?_⟩
  · conv_lhs => rw [hEM, ← N17_2Chart.ofRaw_rep F]
    exact N8_2Arc.join_ofRaw _ _ r3
  · rw [low r3 u (by linarith), low r1 _ (show 2 * (u : ℝ) ≤ 1 / 2 by linarith)]
    exact N17_2Chart.rep_mem_trace _ _
  · rw [low r3 u h4, high r1 _ (show 1 / 2 ≤ 2 * (u : ℝ) by linarith), ← N17_2Chart.run_coe]
    congr 1
    show 2 * (2 * (u : ℝ)) - 1 = 4 * u - 1
    ring
  · rw [high r3 u hu]
    exact N17_2Chart.rep_mem_trace _ _

/-- **The times of the exterior part.** -/
theorem join_times {E M F : Curve} (h1 : E.finish = M.start) (h2 : M.finish = F.start) (hM : M.Simple) {b : Passage}
    (hb : b.lifts ((E.join M).join F)) : ∃ σ₁ σ₂ t, Tms E M F b σ₁ σ₂ t := by
  obtain ⟨T, hT, T1, T2, T3⟩ := join_clock h1 h2
  have pb := (N77_2Fin.proper_of_line hb.1).1
  have hec : ContinuousOn (ex b) 𝕀 := N77_2Fin.exp_arc_cont pb
  let g : RawCurve := ⟨fun u => ex b u, hec.domRestrict⟩
  have hg : Curve.ofRaw g = Curve.ofRaw T := by
    rw [← hT, ← hb.2, N77_2Fin.exp_fun pb, N1_2.ofFun_eq_ofRaw (q := g) fun _ => rfl]
  obtain ⟨r, ρ, mr, gr, gρ, lo, hi, mρ⟩ := chase hg
  have g' : ∀ w : 𝕀, g w = ex b w := fun _ => rfl
  let a : 𝕀 := ⟨1 / 4, by norm_num, by norm_num⟩
  let c : 𝕀 := ⟨1 / 2, by norm_num, by norm_num⟩
  have ha : (a : ℝ) = 1 / 4 := rfl
  have hc : (c : ℝ) = 1 / 2 := rfl
  have e₁ : ex b (ρ a) = M.start := by
    rw [← g', gρ, T2 a ha.ge (by rw [ha]; norm_num), ha]; norm_num; rfl
  have e₂ : ex b (ρ c) = M.finish := by
    rw [← g', gρ, T2 c (by rw [hc]; norm_num) hc.le, hc]; norm_num; rfl
  have hse : M.start ≠ M.finish := fun h => zero_ne_one (hM ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)
  have h12 : ((ρ a : 𝕀) : ℝ) < ρ c := lt_of_le_of_ne (mρ (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)) fun h => hse (by rw [← e₁, ← e₂, h])
  let t : ℝ → ℝ := fun w => 4 * (r (projIcc 0 1 zero_le_one w) : ℝ) - 1
  have tI : ∀ w ∈ Ioo ((ρ a : 𝕀) : ℝ) (ρ c), w ∈ 𝕀 := fun w hw => ⟨(ρ a).2.1.trans hw.1.le, hw.2.le.trans (ρ c).2.2⟩
  have tm : ∀ w ∈ Ioo ((ρ a : 𝕀) : ℝ) (ρ c), t w ∈ Icc (0 : ℝ) 1 ∧ ex b w = M.run (t w) := by
    intro w hw
    have hwI := tI w hw
    have a1 : (1 / 4 : ℝ) ≤ r ⟨w, hwI⟩ := hi ⟨w, hwI⟩ a hw.1
    have a2 : (r ⟨w, hwI⟩ : ℝ) ≤ 1 / 2 := lo ⟨w, hwI⟩ c hw.2
    have e : t w = 4 * (r ⟨w, hwI⟩ : ℝ) - 1 := by simp only [t]; rw [projIcc_of_mem _ hwI]
    rw [e]
    exact ⟨⟨by linarith, by linarith⟩, by rw [← T2 _ a1 a2, ← gr]; rfl⟩
  have tmono : Monotone t := fun x y hxy => by
    have : (r (projIcc 0 1 zero_le_one x) : ℝ) ≤ r (projIcc 0 1 zero_le_one y) := mr (monotone_projIcc _ hxy)
    simp only [t]; linarith
  have t0 : ∀ w ∈ Ioo ((ρ a : 𝕀) : ℝ) (ρ c), t w ≠ 0 := fun w hw h0 => by
    obtain ⟨x, hx, hne⟩ := no_rest hb.1 (ρ a).2.1 hw.1 (tI w hw).2 M.start
    have hx' : x ∈ Ioo ((ρ a : 𝕀) : ℝ) (ρ c) := ⟨hx.1, hx.2.trans hw.2⟩
    have := tm x hx'
    rw [show t x = 0 from le_antisymm (h0 ▸ tmono hx.2.le) this.1.1] at this
    exact hne this.2
  have t1 : ∀ w ∈ Ioo ((ρ a : 𝕀) : ℝ) (ρ c), t w ≠ 1 := fun w hw h0 => by
    obtain ⟨x, hx, hne⟩ := no_rest hb.1 (tI w hw).1 hw.2 (ρ c).2.2 M.finish
    have hx' : x ∈ Ioo ((ρ a : 𝕀) : ℝ) (ρ c) := ⟨hw.1.trans hx.1, hx.2⟩
    have := tm x hx'
    rw [show t x = 1 from le_antisymm this.1.2 (h0 ▸ tmono hx.1.le)] at this
    exact hne this.2
  have hMr := N17_2Window.continuous_run M
  -- the times of `M` do not stay away from its ends
  have lim : ∀ (K : Set ℝ), IsCompact K → K ⊆ 𝕀 → ∀ s ∈ 𝕀, s ∉ K → ∀ σ ∈ 𝕀, σ ∈ closure (Ioo ((ρ a : 𝕀) : ℝ) (ρ c)) → ex b σ = M.run s →
      ∃ w ∈ Ioo ((ρ a : 𝕀) : ℝ) (ρ c), t w ∉ K := by
    intro K hK hKI s hs hsK σ hσ hcl e
    by_contra! hn
    have h3 : ex b σ ∈ closure (M.run '' K) :=
      ((hec σ hσ).mono fun w hw => tI w hw).mem_closure hcl fun w hw => ⟨t w, hn w hw, (tm w hw).2.symm⟩
    rw [(hK.image hMr).isClosed.closure_eq, e] at h3
    obtain ⟨y, hy, he⟩ := h3
    exact hsK (hM (hKI hy) hs he ▸ hy)
  have cl : closure (Ioo ((ρ a : 𝕀) : ℝ) (ρ c)) = Icc ((ρ a : 𝕀) : ℝ) (ρ c) := closure_Ioo h12.ne
  refine ⟨ρ a, ρ c, t, (ρ a).2, (ρ c).2, h12, e₁, e₂, fun σ hσ => ?_, fun σ hσ => ?_, fun σ hσ => ?_, ?_, ?_⟩
  · have hσI : σ ∈ 𝕀 := ⟨hσ.1, hσ.2.trans (ρ a).2.2⟩
    rw [← g' ⟨σ, hσI⟩]
    rcases hσ.2.eq_or_lt with h | h
    · rw [show (⟨σ, hσI⟩ : 𝕀) = ρ a from Subtype.ext h, gρ]; exact T1 a ha.le
    · rw [gr]; exact T1 _ (lo ⟨σ, hσI⟩ a h)
  · have hσI : σ ∈ 𝕀 := ⟨(ρ c).2.1.trans hσ.1, hσ.2⟩
    rw [← g' ⟨σ, hσI⟩]
    rcases hσ.1.eq_or_lt with h | h
    · rw [show (⟨σ, hσI⟩ : 𝕀) = ρ c from Subtype.ext h.symm, gρ]; exact T3 c hc.ge
    · rw [gr]; exact T3 _ (hi ⟨σ, hσI⟩ c h)
  · obtain ⟨h3, h4⟩ := tm σ hσ
    exact ⟨⟨lt_of_le_of_ne h3.1 (t0 σ hσ).symm, lt_of_le_of_ne h3.2 (t1 σ hσ)⟩, h4⟩
  · refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT h12] with w hw using hy.trans_le (tm w hw).1.1
    · obtain ⟨w, hw, h3⟩ := lim (Icc y 1) isCompact_Icc (Icc_subset_Icc_left hy.le) 0 ⟨le_rfl, zero_le_one⟩ (fun h => absurd h.1 (not_le.2 hy))
        (ρ a) (ρ a).2 (by rw [cl]; exact left_mem_Icc.2 h12.le) e₁
      have h4 : t w < y := not_le.1 fun h => h3 ⟨h, (tm w hw).1.2⟩
      filter_upwards [Ioo_mem_nhdsGT hw.1] with x hx using (tmono hx.2.le).trans_lt h4
  · refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨w, hw, h3⟩ := lim (Icc 0 y) isCompact_Icc (Icc_subset_Icc_right hy.le) 1 ⟨zero_le_one, le_rfl⟩ (fun h => absurd h.2 (not_le.2 hy))
        (ρ c) (ρ c).2 (by rw [cl]; exact right_mem_Icc.2 h12.le) e₂
      have h4 : y < t w := not_le.1 fun h => h3 ⟨(tm w hw).1.1, h⟩
      filter_upwards [Ioo_mem_nhdsLT hw.2] with x hx using h4.trans_le (tmono hx.1.le)
    · filter_upwards [Ioo_mem_nhdsLT h12] with w hw using (tm w hw).1.2.trans_lt hy

end IGBlueprint.Lib.N77_5FinPrd.Fgo
