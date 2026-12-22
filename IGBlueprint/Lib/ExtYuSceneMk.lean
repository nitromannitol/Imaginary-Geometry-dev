import IGBlueprint.Lib.ExtYuChart
import IGBlueprint.Lib.ExtYuTip
import IGBlueprint.Lib.ExtYuScene

/-!
# The right chord in a pocket at a fixed time gives a scene
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open QuantumZipper (fwdHull fwdMap)
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region
open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.Lemma71C

namespace Thread

variable {g : ℝ≥0 → ℂ} {e : ℝ≥0} {l : ℝ≥0∞} (T : Thread g e l)
include T

theorem driven : IsDrivenCurve (threadPath g e l) := isDrivenCurve_of_isSegCurve T.isSegCurve

/-- The capacity of the path at time `t`. -/
def capAt (g : ℝ≥0 → ℂ) (e : ℝ≥0) (l : ℝ≥0∞) (t : ℝ≥0) : ℝ := capClock (threadPath g e l) (clk g e l t).toReal

omit T in
theorem clockE_clk (T : Thread g e l) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < l) :
    clockE (threadPath g e l) (clk g e l t) = ENNReal.ofReal (capAt g e l t) := by
  rw [clockE_of_ne (T.clk_ne_top ht)]; rfl

theorem capAt_nonneg (t : ℝ≥0) : 0 ≤ capAt g e l t := T.driven.capClock_nonneg ENNReal.toReal_nonneg

theorem capAt_lt {s t : ℝ≥0} (hs : e ≤ s) (hst : s < t) (ht : (t : ℝ≥0∞) < l) : capAt g e l s < capAt g e l t :=
  T.driven.strictMonoOn_capClock ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (ENNReal.toReal_strict_mono (T.clk_ne_top ht) (T.clk_lt hs hst ht))

theorem capAt_continuousAt {t : ℝ≥0} (ht : (t : ℝ≥0∞) < l) : ContinuousAt (capAt g e l) t := by
  have h1 : ContinuousAt (fun t => (clk g e l t).toReal) t :=
    (ENNReal.tendsto_toReal (T.clk_ne_top ht)).comp T.clk_continuous.continuousAt
  exact (T.driven.continuousOn_capClock _ ENNReal.toReal_nonneg).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun _ => ENNReal.toReal_nonneg⟩)

/-- The path at its capacity time. -/
theorem capInv_capAt {t : ℝ≥0} (het : e ≤ t) (ht : (t : ℝ≥0∞) < l) :
    threadPath g e l (capInv (threadPath g e l) (capAt g e l t)) = g t := by
  rw [capAt, T.driven.capInv_eq ENNReal.toReal_nonneg, T.path_eq het ht]

end Thread

namespace Pair

variable {c : Curve} {L R : ℝ≥0 → ℂ} {p : Pocket} (S : Pair c L R)
include S

/-- **The scene at time `s`.** -/
theorem exists_scene (hp : p.ofChord c) (hs : p.side = .right) {e : ℝ≥0} {l : ℝ≥0∞} (hT : Times R p e l)
    {W : ℝ≥0 → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hη : IsLoewnerTrace (fun t => W t.toNNReal) (fun t => R t.toNNReal)) {s : ℝ≥0} (hsl : (s : ℝ≥0∞) < l) :
    ∃ V : ℝ≥0 → ℝ,
      (∀ r ≤ (clockE (threadPath (pull p R) e l) (clk (pull p R) e l s)).toNNReal,
        V r = segDriver (threadPath (pull p R) e l) r) ∧
      Scene (fun t => W t.toNNReal) s ((fun t : ℝ => R t.toNNReal) '' Icc 0 s) (fun t => V t.toNNReal)
        (clockE (threadPath (pull p R) e l) (clk (pull p R) e l s)).toNNReal
        (threadPath (pull p R) e l '' Icc 0 (clk (pull p R) e l s).toReal) (range L ∩ QuantumZipper.H)
        (localCoord p.chart) (pocketLog p) := by
  have Th := S.thread hp hs hT
  set g := pull p R with hg
  set γ := threadPath g e l with hγ
  have hdr : IsDrivenCurve γ := Th.driven
  set T : ℝ≥0 := (clockE γ (clk g e l s)).toNNReal with hTdef
  have hTne : clk g e l s ≠ ⊤ := Th.clk_ne_top hsl
  have hTcap : (T : ℝ) = Thread.capAt g e l s := by
    rw [hTdef, Thread.clockE_clk Th hsl]
    exact Real.coe_toNNReal _ (Th.capAt_nonneg s)
  have hTlt : (T : ℝ≥0∞) < capLife γ := by
    rw [hTdef, ENNReal.coe_toNNReal ((clockE_lt hdr hTne).ne_top)]; exact clockE_lt hdr hTne
  obtain ⟨V, η, T₁, hV, hV0, hTT₁, hT₁, hVe, hVη, hηe⟩ := exists_stopped_trace hdr hTlt
  have hWc : Continuous fun t : ℝ => W t.toNNReal := hW.comp continuous_real_toNNReal
  have hW0' : (fun t : ℝ => W t.toNNReal) 0 = 0 := by simp [hW0]
  have hRc : Continuous fun t : ℝ => R t.toNNReal := S.hR.1.comp continuous_real_toNNReal
  have hRi : ∀ T' : ℝ, InjOn (fun t : ℝ => R t.toNNReal) (Icc 0 T') := fun T' a ha b hb h => by
    have := congrArg ((↑) : ℝ≥0 → ℝ) (S.hR.2.1 h)
    rwa [Real.coe_toNNReal _ ha.1, Real.coe_toNNReal _ hb.1] at this
  have hηi : InjOn η (Icc 0 T₁) := fun a ha b hb h => by
    rw [hηe a ha, hηe b hb] at h
    have ha' := (ENNReal.ofReal_le_ofReal ha.2).trans_lt hT₁
    have hb' := (ENNReal.ofReal_le_ofReal hb.2).trans_lt hT₁
    have h1 := Th.isSegCurve.2.1 (hdr.capInv_spec ha.1 ha').1 (hdr.capInv_spec hb.1 hb').1 h
    rw [← (hdr.capInv_spec ha.1 ha').2, h1, (hdr.capInv_spec hb.1 hb').2]
  -- the points shortly after `s`
  set s₀ : ℝ≥0 := max s e with hs₀
  have hs₀l : (s₀ : ℝ≥0∞) < l := by rcases max_choice s e with h | h <;> rw [hs₀, h]; exacts [hsl, hT.lt]
  have hclk : clk g e l s₀ = clk g e l s := by
    rcases le_total s e with h | h
    · rw [hs₀, max_eq_right h, clk_zero le_rfl, clk_zero h]
    · rw [hs₀, max_eq_left h]
  have hcap₀ : Thread.capAt g e l s₀ = T := by rw [hTcap, Thread.capAt, Thread.capAt, hclk]
  obtain ⟨b, hb₀, hbl, hbT⟩ : ∃ b : ℝ≥0, s₀ < b ∧ (b : ℝ≥0∞) < l ∧
      ∀ t : ℝ≥0, s₀ < t → t < b → Thread.capAt g e l t ∈ Ioc (T : ℝ) T₁ := by
    have h1 : ∀ᶠ t in 𝓝 s₀, Thread.capAt g e l t < T₁ :=
      (Th.capAt_continuousAt hs₀l).eventually (Iio_mem_nhds (by rw [hcap₀]; exact hTT₁))
    obtain ⟨v, hv, hvl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs₀l
    obtain ⟨b, hb, hsub⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨v, ENNReal.coe_lt_coe.1 hv⟩
    refine ⟨min b v, lt_min hb (ENNReal.coe_lt_coe.1 hv),
      (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt hvl, fun t h2 h3 => ⟨?_, ?_⟩⟩
    · rw [← hcap₀]
      exact Th.capAt_lt (le_max_right _ _) h2
        ((ENNReal.coe_lt_coe.2 (h3.trans_le (min_le_right _ _))).trans hvl)
    · exact le_of_lt (hsub ⟨h2.le, h3.trans_le (min_le_left _ _)⟩)
  have hηt : ∀ t : ℝ≥0, s₀ < t → t < b → η (Thread.capAt g e l t) = g t := fun t h1 h2 => by
    rw [hηe _ ⟨Th.capAt_nonneg t, (hbT t h1 h2).2⟩]
    exact Th.capInv_capAt ((le_max_right _ _).trans h1.le) ((ENNReal.coe_lt_coe.2 h2).trans hbl)
  have hin : ∀ t : ℝ≥0, s₀ < t → t < b → R t ∈ QuantumZipper.H \ range L →
      g t ∈ QuantumZipper.H \ fwdHull V T ∧ localCoord p.chart (g t) = R t ∧
        R t ∈ QuantumZipper.H \ fwdHull (fun t => W t.toNNReal) s := fun t h1 h2 h3 => by
    have het : e < t := (le_max_right _ _).trans_lt h1
    have htl : (t : ℝ≥0∞) < l := (ENNReal.coe_lt_coe.2 h2).trans hbl
    refine ⟨?_, (S.pull_spec hp hs hT het.le htl).2.2, ?_⟩
    · have h4 : g t ∈ QuantumZipper.H := undo_mem_H hp (S.generic_mem hp hs hT het htl h3)
      rw [← hηt t h1 h2] at h4 ⊢
      exact later_notMem hV hV0 hVη hηi T.coe_nonneg (hbT t h1 h2).1 (hbT t h1 h2).2 h4
    · have h5 : (s : ℝ) < t := NNReal.coe_lt_coe.2 ((le_max_left _ _).trans_lt h1)
      have h6 := later_notMem hWc hW0' hη (hRi t) s.coe_nonneg h5 le_rfl (by
        show R (t : ℝ).toNNReal ∈ _
        rw [Real.toNNReal_coe]; exact h3.1)
      simpa only [Real.toNNReal_coe] using h6
  have hVV : ∀ r : ℝ, 0 ≤ r → (fun r : ℝ≥0 => V r) r.toNNReal = V r := fun r hr => by
    simp only [Real.coe_toNNReal _ hr]
  have hV'c : Continuous fun t : ℝ => (fun r : ℝ≥0 => V r) t.toNNReal :=
    hV.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)
  have hhull : fwdHull (fun t : ℝ => (fun r : ℝ≥0 => V r) t.toNNReal) T = fwdHull V T :=
    YuanCorollary13.fwdHull_eq_of_eqOn_Icc hV'c hV T.coe_nonneg fun r hr => hVV r hr.1
  have hmap : ∀ z, fwdMap (fun t : ℝ => (fun r : ℝ≥0 => V r) t.toNNReal) T z = fwdMap V T z := fun z =>
    Ito.fwdMap_congr_of_eqOn fun r hr => hVV r hr.1
  have hgc : ContinuousOn γ (Ici 0) := Th.isSegCurve.1
  have hE' : IsCompact (γ '' Icc 0 (clk g e l s).toReal) :=
    isCompact_Icc.image_of_continuousOn (hgc.mono Icc_subset_Ici_self)
  -- the image of the trace in the chart
  have hEE : γ '' Icc 0 (clk g e l s).toReal = if e ≤ s then g '' Icc e s else {0} := by
    split_ifs with h
    · exact Th.image_eq h hsl
    · rw [clk_zero (not_le.1 h).le, ENNReal.toReal_zero, Icc_self, image_singleton, hγ, Th.isSegCurve.2.2.2.1]
  have hTpos : 0 < (T : ℝ) → e < s := fun h => by
    by_contra h'
    have h1 : Thread.capAt g e l s = 0 := by
      rw [Thread.capAt, clk_zero (not_lt.1 h'), ENNReal.toReal_zero, hdr.capClock_zero]
    rw [hTcap, h1] at h; exact lt_irrefl _ h
  have hmemE : ∀ t : ℝ≥0, t ≤ s → R t ∈ (fun t : ℝ => R t.toNNReal) '' Icc 0 (s : ℝ) := fun t ht =>
    ⟨t, ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩, by simp only [Real.toNNReal_coe]⟩
  have hFE : e ≤ s → localCoord p.chart '' (g '' Icc e s) ⊆ (fun t : ℝ => R t.toNNReal) '' Icc 0 (s : ℝ) := by
    rintro - _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [(S.pull_spec hp hs hT ht.1 ((ENNReal.coe_le_coe.2 ht.2).trans_lt hsl)).2.2]
    exact hmemE t ht.2
  refine ⟨fun r => V r, fun r hr => ?_, hWc, hW0', s.coe_nonneg, isCompact_Icc.image hRc, hη.2.2 s s.coe_nonneg,
    hV'c, by simp [hV0], T.coe_nonneg, hE', ?_, ?_, ⟨0, ⟨le_rfl, ENNReal.toReal_nonneg⟩, Th.isSegCurve.2.2.2.1⟩,
    fun z hz => ?_, S.coord_continuousOn hp, S.coord_injOn hp, S.coord_comp hp,
    fun x hx => coord_base_pos hp hs hx, fun x hx => S.coord_bdry hp hs hx, isDerivLog_pocket hp,
    fun x hx => coord_arg hp hs hx, ?_, ?_, ?_, fun x v hv => ?_, fun hT0 => ?_⟩
  · show V r = _
    rw [hVe r ⟨r.coe_nonneg, (NNReal.coe_le_coe.2 hr).trans hTT₁.le⟩, Real.toNNReal_coe]
  · rintro _ ⟨u, hu, rfl⟩; exact Th.isSegCurve.2.2.1 hu.1
  · rw [hhull, ← fwdHull_clockE hdr hTne]
    exact fwdHull_eq_of_eqOn T.coe_nonneg hTT₁ hVe
  · exact (hp.2.2.2.2.1.1.1.1.2.2.2.2 z (mem_image_of_mem pt hz)
      (upper_finite hp hz)).differentiableWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    rw [hEE] at hz
    split_ifs at hz with h
    · exact Or.inl (hFE h (mem_image_of_mem _ hz))
    · rw [mem_singleton_iff.1 hz, coord_zero hp hT]
      rcases shore_cases (hT.entry ▸ entry_shore hp hs) with h1 | ⟨x, -, h1⟩
      · exact absurd h1 (pt_ne _)
      · exact Or.inr (by rw [ptInj h1]; exact Complex.ofReal_im x)
  · rintro z ⟨⟨t, ht, rfl⟩, hz⟩
    simp only at hz ⊢
    rw [coord_image hp] at hz
    have h1 := S.time_of_shed hp hs hT (Or.inl (Or.inl (mem_image_of_mem pt hz)))
    have h2 : t.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 ht.2
    rw [hEE, ite_eq_left (h1.1.le.trans h2)]
    exact ⟨_, mem_image_of_mem g ⟨h1.1.le, h2⟩, (S.pull_spec hp hs hT h1.1.le h1.2).2.2⟩
  · obtain ⟨t, ht, hgen⟩ := S.gen s₀ b hb₀
    obtain ⟨h1, h2, h3⟩ := hin t ht.1 ht.2 hgen
    exact ⟨g t, by rw [hhull]; exact h1, by rw [h2]; exact h3⟩
  · refine trace_not_alive hWc hW0' hη s.coe_nonneg (fun a b' ha hab hb' => ?_) hv
    have h1 : a.toNNReal < b'.toNNReal := (Real.toNNReal_lt_toNNReal_iff (ha.trans_lt hab)).2 hab
    obtain ⟨t, ht, hgen⟩ := S.gen _ _ h1
    refine ⟨t, ⟨(Real.toNNReal_lt_iff_lt_coe ha).1 ht.1, (Real.lt_toNNReal_iff_coe_lt).1 ht.2⟩, ?_⟩
    simp only [Real.toNNReal_coe]; exact hgen.1
  · have hes := hTpos hT0
    have hs₀s : s₀ = s := max_eq_left hes.le
    refine ⟨by rw [hEE, ite_eq_left hes.le]; exact hFE hes.le, ?_⟩
    set F₀ : Filter ℝ≥0 := 𝓝[>] s ⊓ 𝓟 {t | R t ∈ QuantumZipper.H \ range L} with hF₀
    have hne : F₀.NeBot := by
      rw [hF₀, inf_principal_neBot_iff]
      intro U hU
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (hs₀s ▸ hb₀)).1 hU
      obtain ⟨t, ht, hgen⟩ := S.gen s u hu
      exact ⟨t, hsub ht, hgen⟩
    have hall : ∀ᶠ t in F₀, s₀ < t ∧ t < b ∧ R t ∈ QuantumZipper.H \ range L := by
      have h1 : ∀ᶠ t in 𝓝[>] s, t ∈ Ioo s b := Ioo_mem_nhdsGT (hs₀s ▸ hb₀)
      filter_upwards [h1.filter_mono inf_le_left,
        (eventually_principal.2 fun _ h => h : ∀ᶠ t in 𝓟 {t | R t ∈ QuantumZipper.H \ range L},
          R t ∈ QuantumZipper.H \ range L).filter_mono inf_le_right] with t h2 h3
      exact ⟨hs₀s ▸ h2.1, h2.2, h3⟩
    refine ⟨F₀.map g, hne.map g, ?_, ?_, ?_⟩
    · rw [eventually_map]
      exact hall.mono fun t h => by rw [hhull]; exact (hin t h.1 h.2.1 h.2.2).1
    · rw [tendsto_map'_iff]
      have h1 : Tendsto (Thread.capAt g e l) F₀
          (𝓝[>] (T : ℝ) ⊓ 𝓟 {r | η r ∈ QuantumZipper.H \ fwdHull V T}) := by
        refine tendsto_inf.2 ⟨tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, tendsto_principal.2 ?_⟩
        · have h2 := (Th.capAt_continuousAt hsl).tendsto
          rw [← hTcap] at h2
          exact h2.mono_left (inf_le_left.trans nhdsWithin_le_nhds)
        · exact hall.mono fun t h => (hbT t h.1 h.2.1).1
        · exact hall.mono fun t h => by
            rw [mem_ofPred_eq, hηt t h.1 h.2.1]; exact (hin t h.1 h.2.1 h.2.2).1
      refine ((later_tendsto hV hV0 hVη T.coe_nonneg).comp h1).congr' ?_
      filter_upwards [hall] with t h
      show fwdMap V T (η (Thread.capAt g e l t)) = fwdMap _ T (g t)
      rw [hηt t h.1 h.2.1, hmap]
    · rw [tendsto_map'_iff]
      have h1 : Tendsto (fun t : ℝ≥0 => (t : ℝ)) F₀
          (𝓝[>] (s : ℝ) ⊓ 𝓟 {r | R r.toNNReal ∈ QuantumZipper.H \ fwdHull (fun t => W t.toNNReal) s}) := by
        refine tendsto_inf.2 ⟨tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, tendsto_principal.2 ?_⟩
        · exact (NNReal.continuous_coe.tendsto s).mono_left (inf_le_left.trans nhdsWithin_le_nhds)
        · exact hall.mono fun t h => NNReal.coe_lt_coe.2 (hs₀s ▸ h.1)
        · exact hall.mono fun t h => by
            rw [mem_ofPred_eq, Real.toNNReal_coe]; exact (hin t h.1 h.2.1 h.2.2).2.2
      refine ((later_tendsto hWc hW0' hη s.coe_nonneg).comp h1).congr' ?_
      filter_upwards [hall] with t h
      show fwdMap _ s (R (t : ℝ).toNNReal) = fwdMap _ s (localCoord p.chart (g t))
      rw [Real.toNNReal_coe, (hin t h.1 h.2.1 h.2.2).2.1]

end Pair

end IGBlueprint.Lib.ExtYu
