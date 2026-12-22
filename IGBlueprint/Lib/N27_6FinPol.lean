import IGBlueprint.Lib.N27_6FinFib
import IGBlueprint.Lib.N27_6FinReg
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N6_3Keep

/-!
# Node 27.6: the first landing of the chord

`ae_end_any`: the chord with one mark at `b`, of any weight, ends at the pole or at a real point beyond the mark. `follow_hit`:
as `follow`, for a chord which may end on the real line; the limit point of the ray is the first landing of the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N25_6Land
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg nst mem_H
open IGBlueprint.Lib.N24_3Fin hiding back

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} {G₂ k₂ : ℂ → ℂ} {δ₂ d : ℝ}
variable {r : ℕ → Radial} {b : ℕ → ℝ≥0} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

theorem follow_hit (R : Rig K o G k₀ δ G₂ k₂ δ₂ d) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {w : Word}
    (hw : w.ready) (P : Tail o (nst G k₀ G₂ k₂ d) r b) {c : Curve} (hs : c.Simple)
    (h0 : c.start = pt 0) (hcl : ∀ t ∈ Icc (0 : ℝ) 1, c.run t ∈ closure half)
    {bc : ℝ} (hbc : bc ∈ Ioc (0 : ℝ) 1) (hnp : ∀ t ∈ Icc 0 bc, c.run t ≠ pole)
    (hend : ∀ n : ℕ, value (c.run bc) ∉ closure (G₂ '' kcap ((n : ℝ) + 1) (d / 4)))
    (hedge : ∀ n, o.toEdge (nst G k₀ G₂ k₂ d n) (r n) = (lch w G k₀ δ ℓ₃).segment (nst G k₀ G₂ k₂ d n) c)
    {J : Set ℝ} (hJ : ∀ t ∈ J, Icc 0 t ⊆ J) (hJ0 : ∀ t ∈ J, 0 ≤ t) (hbJ : ∀ n, (b n : ℝ) ∈ J) {u : ℝ → ℂ}
    (huc : ContinuousOn u J) (hu0 : u 0 = 0) (huH : ∀ t ∈ J, 0 < t → u t ∈ G₂ '' H)
    (hut : ∀ n, ∀ t : ℝ≥0, t ≤ b n → (r n).tip t = o.f (hat G k₀ (u t)))
    {l : Filter ℝ} [l.NeBot] (hl : ∀ a ∈ J, ∀ᶠ t in l, t ∈ J ∧ a < t) {y : ℂ} (hy : Tendsto u l (𝓝 y)) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, c.run τ = pt y ∧ ∀ t ∈ Ioo 0 τ, c.run t ∈ half := by
  have hall : ∀ t ∈ Icc 0 bc, ∃ z : ℂ, 0 ≤ z.im ∧ c.run t = pt z := fun t ht => by
    have h2 := hcl t ⟨ht.1, ht.2.trans hbc.2⟩
    refine ⟨value (c.run t), ?_, (N4_5.pt_value' (hnp t ht)).symm⟩
    rw [← N4_5.pt_value' (hnp t ht)] at h2
    exact im_of_closure h2
  set T : ℕ → ℝ := fun n => (o.exitClock (nst G k₀ G₂ k₂ d n) (r n) : ℝ) with hT
  choose F hF hFE φ hφc hφm hφ0 hφT hφv using fun n => R.phi L hw P hs h0 hbc hall n (hend n) (hedge n)
  have hclk := fun n => R.clock P n
  have hTe : ∀ n, 0 < T n ∧ T n ∈ J := fun n => ⟨NNReal.coe_pos.2 (hclk n).1,
    hJ _ (hbJ n) ⟨NNReal.coe_nonneg _, (NNReal.coe_lt_coe.2 (hclk n).2.1).le⟩⟩
  have hφmem : ∀ n, ∀ t ∈ Icc 0 (T n), φ n t ∈ Icc 0 bc := fun n t ht => by
    constructor
    · rw [← hφ0 n]; exact (hφm n).monotoneOn ⟨le_rfl, (hTe n).1.le⟩ ht ht.1
    · refine le_trans ?_ (hF n).2.le
      rw [← hφT n]; exact (hφm n).monotoneOn ht ⟨(hTe n).1.le, le_rfl⟩ ht.2
  have hcim : ∀ t ∈ Icc 0 bc, 0 ≤ (value (c.run t)).im ∧ c.run t = pt (value (c.run t)) := fun t ht => by
    obtain ⟨z, h2, h3⟩ := hall t ht
    rw [h3]; exact ⟨h2, rfl⟩
  have huS : ∀ t ∈ J, u t ∈ S0 δ ∧ 0 ≤ (u t).im := fun t ht => by
    rcases eq_or_lt_of_le (hJ0 t ht) with h2 | h2
    · rw [← h2, hu0]; exact ⟨zero_mem_S0 R.C.chart.pos, le_rfl⟩
    · obtain ⟨z, hz, h3⟩ := huH t ht h2
      have h4 : 0 < (u t).im := by rw [← h3]; exact R.h₂.maps hz
      exact ⟨Or.inl h4, h4.le⟩
  have key : ∀ n, ∀ t ∈ Icc 0 (T n), u t = value (c.run (φ n t)) := fun n t ht => by
    obtain ⟨h2, h3⟩ := hφv n t ht
    have h4 := hut n t.toNNReal ((Real.toNNReal_le_iff_le_coe.2 ht.2).trans (hclk n).2.1.le)
    rw [Real.coe_toNNReal _ ht.1] at h4
    have h5 := huS t (hJ _ (hTe n).2 ht)
    exact hat_f_inj R.C h5.1 h2 h5.2 (hcim _ (hφmem n t ht)).1 (h4.symm.trans h3)
  have hpass : ∀ a ∈ J, ∀ᶠ n in atTop, a < T n := fun a ha =>
    exit_pass R hJ huc hu0 huH hTe (fun n => by
      rw [key n (T n) ⟨(hTe n).1.le, le_rfl⟩, show φ n (T n) = F n from hφT n]; exact hFE n) ha
  -- the common change of clock
  choose! N hN using fun a ha => (hpass a ha).exists
  set ψ : ℝ → ℝ := fun a => φ (N a) a with hψ
  have hrun : ∀ n, ∀ t ∈ Icc 0 (T n), c.run (φ n t) = pt (u t) := fun n t ht => by
    rw [key n t ht]; exact (hcim _ (hφmem n t ht)).2
  have hcom : ∀ n, ∀ t ∈ Icc 0 (T n), ψ t = φ n t := fun n t ht => by
    have hJt : t ∈ J := hJ _ (hTe n).2 ht
    have h1 : t ∈ Icc 0 (T (N t)) := ⟨ht.1, (hN t hJt).le⟩
    have h2 := hφmem n t ht
    have h3 := hφmem (N t) t h1
    exact hs ⟨h3.1, h3.2.trans hbc.2⟩ ⟨h2.1, h2.2.trans hbc.2⟩ ((hrun _ t h1).trans (hrun n t ht).symm)
  have hψm : ∀ a ∈ J, ∀ t ∈ J, a ≤ t → ψ a ≤ ψ t := fun a ha t ht hat => by
    have h1 : t ∈ Icc 0 (T (N t)) := ⟨hJ0 t ht, (hN t ht).le⟩
    have h2 : a ∈ Icc 0 (T (N t)) := ⟨hJ0 a ha, hat.trans h1.2⟩
    rw [hcom _ a h2, hcom _ t h1]
    exact (hφm _).monotoneOn h2 h1 hat
  have hψb : ∀ a ∈ J, ψ a ∈ Icc 0 bc := fun a ha => hφmem _ a ⟨hJ0 a ha, (hN a ha).le⟩
  have hbd : BddAbove (ψ '' J) := ⟨bc, by rintro _ ⟨a, ha, rfl⟩; exact (hψb a ha).2⟩
  set τ : ℝ := sSup (ψ '' J) with hτ
  have hle : ∀ a ∈ J, ψ a ≤ τ := fun a ha => le_csSup hbd ⟨a, ha, rfl⟩
  have hF0 : ψ (T 0) = F 0 := by rw [hcom 0 _ ⟨(hTe 0).1.le, le_rfl⟩]; exact hφT 0
  have hτ0 : 0 < τ := (hF 0).1.trans_le (hF0 ▸ hle _ (hTe 0).2)
  have hne : (ψ '' J).Nonempty := Set.Nonempty.image ψ ⟨T 0, (hTe 0).2⟩
  have hτ1 : τ ≤ 1 := (csSup_le hne (by rintro _ ⟨a, ha, rfl⟩; exact (hψb a ha).2)).trans hbc.2
  have hlt : ∀ v < τ, ∃ a ∈ J, v < ψ a := fun v hv => by
    obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne hv
    exact ⟨a, ha, h⟩
  have hlimψ : Tendsto ψ l (𝓝 τ) := by
    refine tendsto_order.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨a, ha, h⟩ := hlt v hv
      filter_upwards [hl a ha] with t ht using h.trans_le (hψm a ha t ht.1 ht.2.le)
    · filter_upwards [hl _ (hTe 0).2] with t ht using (hle t ht.1).trans_lt hv
  refine ⟨τ, ⟨hτ0, hτ1⟩, ?_, fun t ht => ?_⟩
  · refine tendsto_nhds_unique (((N17_2Window.continuous_run c).tendsto τ).comp hlimψ)
      ((((OnePoint.continuous_coe (X := ℂ)).tendsto y).comp hy).congr' ?_)
    filter_upwards [hl _ (hTe 0).2] with t ht
    exact (hrun _ t ⟨hJ0 t ht.1, (hN t ht.1).le⟩).symm
  · obtain ⟨a, ha, h⟩ := hlt t ht.2
    have ha' : a ∈ Icc 0 (T (N a)) := ⟨hJ0 a ha, (hN a ha).le⟩
    obtain ⟨t', ht', h5⟩ := intermediate_value_Icc ha'.1 ((hφc (N a)).mono (Icc_subset_Icc_right ha'.2))
      (show t ∈ Icc (φ (N a) 0) (φ (N a) a) from ⟨by rw [hφ0]; exact ht.1.le, h.le⟩)
    have h6 : 0 < t' := lt_of_le_of_ne ht'.1 fun h7 => by
      rw [← h7, hφ0] at h5; exact ht.1.ne h5
    have h7 : t' ∈ Icc 0 (T (N a)) := ⟨ht'.1, ht'.2.trans ha'.2⟩
    obtain ⟨z, hz, h8⟩ := huH t' (hJ _ ha ht') h6
    refine ⟨u t', ?_, ?_⟩
    · rw [← h8]; exact R.h₂.maps hz
    · rw [← h5]; exact (hrun _ t' h7).symm

/-- The first landing of the chord is a skip over the interval up to it. -/
theorem skips_of_hit {c : Curve} (h0 : c.start = pt 0) {τ x : ℝ} (hx : 0 < x) (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (h1 : c.run τ = pt x) (h2 : ∀ t ∈ Ioo 0 τ, c.run t ∈ half) : N61_1.skips c .right τ x := by
  refine ⟨hτ, h1, ?_, 0, ?_, ?_⟩
  · show 0 < Side.sign .right * x
    simpa [Side.sign] using hx
  · simpa [Side.sign] using hx
  · rintro z ⟨t, ht, hz⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h] at hz
      have h3 : pt (z : ℂ) = pt 0 := hz.symm.trans h0
      have h4 : (z : ℂ) = 0 := OnePoint.coe_injective h3
      rw [Complex.ofReal_eq_zero.1 h4, mul_zero]
    · obtain ⟨w, hw, h3⟩ := h2 t ⟨h, ht.2⟩
      have h4 : w = (z : ℂ) := OnePoint.coe_injective (h3.trans hz)
      rw [h4] at hw
      exact absurd (show 0 < ((z : ℂ)).im from hw) (by simp)

/-- The real points of a closed cap in a region with a small bottom. -/
theorem cap_real {Ω : Set ℂ} {ρ : ℝ} (hΩ : Obs Ω ρ) (hρ : 2 * ρ < 1) (h₂ : CapChart G₂ δ₂ k₂) (hb : BijOn G₂ H Ω)
    {a d' : ℝ} (ha : 0 < a) (hd' : 0 < d') (hdδ : d' < δ₂) {x : ℝ} (hx : (x : ℂ) ∈ closure (G₂ '' kcap a d')) : |x| ≤ ρ := by
  have hr := kcap_region ha hd'
  rw [h₂.closure_image hr (by linarith) hdδ] at hx
  obtain ⟨v, hv, hvx⟩ := hx
  have hvS : v ∈ S0 δ₂ := h₂.dom' hr (by linarith) hdδ hv
  have hv0 : 0 ≤ v.im := by rw [closure_kcap ha hd'] at hv; exact hv.1
  have hvi : ¬ 0 < v.im := fun h => by
    have h1 := (h₂.im_pos hvS).2 h
    rw [hvx] at h1; simp at h1
  have h0 : v = ((v.re : ℝ) : ℂ) := Complex.ext rfl (by simp; linarith)
  have hre : v.re ∈ Ioo (-δ₂) δ₂ := by
    have hvb : v ∈ ball (0 : ℂ) δ₂ := hvS.resolve_left hvi
    exact abs_lt.1 ((Complex.abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 hvb))
  let g : ℝ → ℝ := fun t => (hat G₂ k₂ t).re
  have hS : ∀ t ∈ Ioo (-δ₂) δ₂, (t : ℂ) ∈ S0 δ₂ := fun t ht => Or.inr (h₂.real_mem ht)
  have hgc : ContinuousOn g (Ioo (-δ₂) δ₂) := fun t ht =>
    (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ))
      (h₂.analyticAt (hS t ht)).continuousAt Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hcl : ∀ t ∈ Ioo (-δ₂) δ₂, |g t| ≤ ρ ∨ |g t - 1| ≤ ρ := fun t ht => by
    refine hΩ.real _ ?_
    rw [← h₂.hat_real ht]
    have h1 : Tendsto (hat G₂ k₂) (𝓝[H] (t : ℂ)) (𝓝 (hat G₂ k₂ t)) :=
      (h₂.analyticAt (hS t ht)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hne : (𝓝[H] (t : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have h1 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [h1]; simp
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hat_up hz]; exact hb.mapsTo hz
  have hg0 : g 0 = 0 := by show (hat G₂ k₂ ((0 : ℝ) : ℂ)).re = 0; rw [Complex.ofReal_zero, h₂.hat_zero]; rfl
  have hgx : g v.re = x := by show (hat G₂ k₂ ((v.re : ℝ) : ℂ)).re = x; rw [← h0, hvx]; rfl
  by_contra hcon
  have h3 : 1 - ρ ≤ x := by
    have := (hcl _ hre).resolve_left (by rw [hgx]; exact hcon)
    rw [hgx] at this; linarith [(abs_le.1 this).1]
  have h4 : (1 / 2 : ℝ) ∈ g '' Ioo (-δ₂) δ₂ := by
    refine (isPreconnected_Ioo.image g hgc).ordConnected.out ⟨0, ⟨by linarith [h₂.pos], h₂.pos⟩, hg0⟩ ⟨_, hre, hgx⟩ ⟨by norm_num, by linarith⟩
  obtain ⟨t, ht, h5⟩ := h4
  rcases hcl t ht with h6 | h6
  · rw [h5] at h6; linarith [(abs_le.1 h6).2]
  · rw [h5] at h6; linarith [(abs_le.1 h6).1]

/-- **The end of the chord, for any weight.** -/
theorem ae_end_any {k b ρ : ℝ} (hk : flowing k) (hb : 0 < b) :
    ∀ᵐ c ∂chordal k (.one .right b ρ), c.run 1 = pole ∨ ∃ x : ℝ, b ≤ x ∧ c.run 1 = realPt x := by
  have hr := one_ready (ρ := ρ) hb
  rcases lt_or_ge (-2) ρ with hρ | hρ2
  · have hl : (Word.one .right b ρ).legal := by
      refine ⟨hr.1, fun s r _ => ?_⟩
      cases s
      · rw [one_cum_left]; norm_num
      · rw [one_cum_right]; split_ifs
        exacts [hρ, by norm_num]
    exact (N6_3.ae_finish_legal hk.1 hl).mono fun c hc => Or.inl hc
  have hρ' : ρ < avoid k := by unfold avoid; linarith [hk.1]
  have ho : (N2_4.w1 b ρ).ordered := N2_4.ordered_one hb.le
  have hS : IsStageLaw k (N2_4.w1 b ρ) (stageLaw k (N2_4.w1 b ρ)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 ho)
  rw [N2_4.one_right]
  obtain ⟨e, X, hR, hXa, hlaw⟩ := hS
  rw [N6_3.chordal_eq_raw hk.1 ho hR]
  have hP : AEMeasurable (fun ω => Curve.ofRaw (PathMeasurable.raw (X ω))) e.law :=
    (PathMeasurable.measurable_path'.comp hR.1).aemeasurable
  have hms : MeasurableSet {c : Curve | c.run 1 = pole ∨ ∃ x : ℝ, b ≤ x ∧ c.run 1 = realPt x} := by
    have h1 : MeasurableSet (realPt '' Ici b) := MeasurableSet.image_of_continuousOn_injOn measurableSet_Ici
      N61_1.continuous_realPt.continuousOn N61_1.realPt_injective.injOn
    convert N1_1.measurable_run 1 ((measurableSet_singleton pole).union h1) using 1
    ext c
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, h.symm⟩
    · rintro (h | ⟨x, hx, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, h.symm⟩
  refine (ae_map_iff hP hms).2 ?_
  have htip := N2_4Swallow.ae_tip_of_runs hk.1 hb hρ' hR
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hE.2.2.2.2, hae, htip] with ω hp hfg ht
  obtain ⟨hgs, τ, hsig, hcon, hre, -, -⟩ := ht
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hthr, -⟩ := hp
  have hlife : (X ω).life = τ := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) hcon.1
    refine hthr τ hlt (Or.inr ?_)
    let i0 : Fin (N2_4.w1 b ρ).right.length := ⟨0, by simp [N2_4.w1]⟩
    have : (Finset.univ.filter fun i : Fin (N2_4.w1 b ρ).right.length =>
        (X ω).toDrive.right (N2_4.w1 b ρ) i τ = (X ω).W τ) = {i0} := by
      ext i
      have hi : i = i0 := Fin.ext (by have := i.2; simp [N2_4.w1] at this; simpa [i0] using this)
      subst hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
      exact hcon.2.1
    refine le_of_eq_of_le ?_ hρ2
    refine Eq.trans (b := ∑ i ∈ ({i0} : Finset (Fin (N2_4.w1 b ρ).right.length)), (N2_4.w1 b ρ).ρR i) ?_ ?_
    · exact Finset.sum_congr this fun _ _ => rfl
    · exact Finset.sum_singleton _ _
  have him := (N2_4Swallow.facts_of_mem hb hgs).2.2
  rw [hsig, ENNReal.toNNReal_coe] at him
  refine Or.inr ⟨((X ω).η τ).re, hre, ?_⟩
  show (Curve.ofRaw (PathMeasurable.raw (X ω))).run 1 = _
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hfg.2), run_one hfg.2,
    Stage.endPoint, ite_eq_right (by rw [hlife]; exact ENNReal.coe_ne_top), hlife, ENNReal.toNNReal_coe]
  exact congrArg pt (Complex.ext rfl (by rw [him]; simp))

/-- The chord is simple, from `0`, in the closed half-plane. -/
theorem ae_shape {k b ρ : ℝ} (hk : flowing k) (hb : 0 < b) : ∀ᵐ c ∂chordal k (.one .right b ρ),
    c.Simple ∧ c.start = pt 0 ∧ c.trace ⊆ closure half := by
  have hr := one_ready (ρ := ρ) hb
  have h3 := N8_1Fin.ae_simple (s := .right) ⟨hk.1, hk.2.le⟩ hr fun r _ => by
    show -2 < (Word.one .right b ρ).cum .left r
    rw [one_cum_left]; norm_num
  have h4 := N4_1.ae_paired_geom hk.1 hr.1
  have h5 : ∀ᵐ c ∂chordal k (.one .right b ρ), c.start = pt 0 ∧ c.trace ⊆ closure half := by
    rw [← N15_6.paired_fst hk.1 hr.1]
    have hcl := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
    exact (ae_map_iff measurable_fst.aemeasurable
      ((N4_3Start.measurableSet_start (pt 0)).inter hcl)).2 h4
  filter_upwards [h3, h5] with c a2 a3
  exact ⟨a2, a3⟩

/-- **For almost every mark the chord does not land in a given null set.** -/
theorem ae_mark {k ρ : ℝ} (hk : flowing k) {E : Set ℝ} (hE : volume E = 0) :
    ∀ᵐ b : ℝ, 0 < b → ∀ᵐ c ∂chordal k (.one .right b ρ), ∀ s t x, N61_1.skips c s t x → x ∉ E := by
  filter_upwards [N61_1.ae_avoid_wdil hk.1 (one_ready (ρ := ρ) one_pos).1 hE] with b hb h0
  have e1 : N61_1.wdil b (Word.one .right 1 ρ) = Word.one .right b ρ := by
    simp [N61_1.wdil, Word.one, Side.select]
  rw [← e1]; exact hb h0

end IGBlueprint.Lib.N27_6Fin
