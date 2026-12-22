import IGBlueprint.Lib.N27_3SlitDefs
import IGBlueprint.Lib.N27_3_SlitCaps
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N17_2Moves

/-!
# Node 27.3: countably many nests read a continuation up to the exit of the slit disk
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_3

open IGBlueprint

local notation "I01" => unitInterval

variable {k : ℝ}

/-! ### Pieces of a passage -/

theorem range_seg {s u : ℝ} (h : s ≤ u) : range (seg s u) = Icc s u := by
  refine Subset.antisymm (range_subset_iff.2 (seg_mem h)) fun t ht => ?_
  rcases h.lt_or_eq with h' | h'
  · have hd : 0 < u - s := sub_pos.2 h'
    refine ⟨⟨(t - s) / (u - s), div_nonneg (by linarith [ht.1]) hd.le,
      (div_le_one hd).2 (by linarith [ht.2])⟩, ?_⟩
    show s + (u - s) * ((t - s) / (u - s)) = t
    rw [mul_div_cancel₀ _ hd.ne']; ring
  · refine ⟨0, ?_⟩
    have : t = s := le_antisymm (h' ▸ ht.2) ht.1
    simp [seg, this]

theorem range_pieceRaw {a : Passage} {s u : ℝ} (hsu : s ≤ u) {p : RawCurve}
    (hp : ∀ x, p x = pt (a.pos (seg s u x))) : range p = pt '' (a.pos '' Icc s u) := by
  have e : ⇑p = (fun t => pt (a.pos t)) ∘ seg s u := funext hp
  rw [image_image, ← range_seg hsu, e, range_comp]

theorem datum_data {a b : Passage} {u τ u' τ' : ℝ} (huτ : u ≤ τ) (huτ' : u' ≤ τ')
    (ha : ContinuousOn a.pos (Icc u τ)) (hb : ContinuousOn b.pos (Icc u' τ'))
    (h : a.piece u τ = b.piece u' τ') :
    a.pos u = b.pos u' ∧ a.pos τ = b.pos τ' ∧ a.pos '' Icc u τ = b.pos '' Icc u' τ' := by
  obtain ⟨p, hp, hpa⟩ := piece_eq_ofRaw huτ ha
  obtain ⟨q, hq, hqb⟩ := piece_eq_ofRaw huτ' hb
  rw [hpa, hqb] at h
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg Curve.start h
    rw [N4_3Rep.start_ofRaw, N4_3Rep.start_ofRaw, hp, hq] at this
    have e := OnePoint.coe_injective this
    simpa [seg] using e
  · have := congrArg Curve.finish h
    rw [N4_3Rep.finish_ofRaw, N4_3Rep.finish_ofRaw, hp, hq] at this
    have e := OnePoint.coe_injective this
    simpa [seg] using e
  · have := congrArg Curve.trace h
    rw [N15_3G1Cut.trace_ofRaw, N15_3G1Cut.trace_ofRaw, range_pieceRaw huτ hp,
      range_pieceRaw huτ' hq] at this
    exact OnePoint.coe_injective.image_injective this

/-! ### The slit disk and its chart -/

theorem mem_dom_of_closure {c : SlitCode} {K : Set ℂ} (hK : IsClosed K) {y : ℂ}
    (hy : y ∈ c.out.disk \ K) (h : y ∈ closure (c.dom K)) : y ∈ c.dom K := by
  have hF : IsOpen (c.out.disk \ K) := isOpen_ball.sdiff hK
  have hW : IsOpen (connectedComponentIn (c.out.disk \ K) y) := hF.connectedComponentIn
  obtain ⟨z, hzW, hzD⟩ := mem_closure_iff.1 h _ hW (mem_connectedComponentIn hy)
  unfold SlitCode.dom at hzD ⊢
  rw [connectedComponentIn_eq hzD, ← connectedComponentIn_eq hzW]
  exact mem_connectedComponentIn hy

theorem isOpen_dom {c : SlitCode} {K : Set ℂ} (hK : IsClosed K) : IsOpen (c.dom K) :=
  (isOpen_ball.sdiff hK).connectedComponentIn

theorem dom_sub {c : SlitCode} {K : Set ℂ} : c.dom K ⊆ c.out.disk \ K :=
  connectedComponentIn_subset _ _

theorem pt_mem_half {w : ℂ} (hw : w ∈ H) : pt w ∈ closure half := subset_closure ⟨w, hw, rfl⟩

theorem pt_mem_closure_half {w : ℂ} (hw : 0 ≤ w.im) : pt w ∈ closure half := by
  have h1 : w ∈ closure H := by
    show w ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOf_lt_im]
    exact hw
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, h1, rfl⟩

theorem isOpen_H' : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem embed_cluster {A : SphereMap} (hA : ContinuousOn A (closure half)) {l : Filter ℝ}
    {P : ℝ → Sph} {x y : Sph} (hP : ∀ᶠ t in l, P t ∈ closure half) (hx : x ∈ closure half)
    (hc : MapClusterPt x l P) (hy : Tendsto (fun t => A (P t)) l (𝓝 y)) : A x = y := by
  set F := 𝓝 x ⊓ map P l with hF
  haveI : F.NeBot := hc
  have h1 : F ≤ 𝓝[closure half] x :=
    inf_le_inf_left _ (le_principal_iff.2 (mem_map.2 hP))
  have h2 : map A F ≤ 𝓝 (A x) := (hA x hx).mono_left h1
  have h3 : map A F ≤ 𝓝 y := by
    refine (map_mono inf_le_right).trans ?_
    rw [map_map]
    exact hy
  exact eq_of_nhds_neBot (NeBot.mono (inferInstance : (map A F).NeBot) (le_inf h2 h3))

section Chart

variable {c : SlitCode} {A : Launch} {a : Passage} {r : ℚ} {u τ σ : ℝ}

/-- The inverse of the chart on the slit disk. -/
def chartInv (A : Launch) : ℂ → ℂ := Function.invFunOn (localCoord A.embed) H

theorem chartInv_mem (hA : SlitChartOf c A a u τ) {y : ℂ} (hy : y ∈ c.dom (a.pos '' Icc u τ)) :
    chartInv A y ∈ H ∧ localCoord A.embed (chartInv A y) = y := by
  rw [← hA.bij.image_eq] at hy
  exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩

theorem chartInv_left (hA : SlitChartOf c A a u τ) {w : ℂ} (hw : w ∈ H) :
    chartInv A (localCoord A.embed w) = w :=
  hA.bij.injOn.leftInvOn_invFunOn hw

theorem isOpen_chart_image (hA : SlitChartOf c A a u τ) {s : Set ℂ} (hs : s ⊆ H)
    (hso : IsOpen s) : IsOpen (localCoord A.embed '' s) := by
  have hfa : AnalyticOnNhd ℂ (localCoord A.embed) H := hA.holo.analyticOnNhd isOpen_H'
  have hconn : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  rcases hfa.is_constant_or_isOpen hconn with ⟨w, hw⟩ | h
  · have h1 : (I : ℂ) ∈ H := by show 0 < (I : ℂ).im; simp
    have h2 : (2 * I : ℂ) ∈ H := by show 0 < (2 * I : ℂ).im; simp
    have h3 := hA.bij.injOn h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    have h4 := congrArg Complex.im h3
    simp at h4
  · exact h s hs hso

theorem continuousOn_chartInv (hA : SlitChartOf c A a u τ)
    (hD : IsOpen (c.dom (a.pos '' Icc u τ))) :
    ContinuousOn (chartInv A) (c.dom (a.pos '' Icc u τ)) := by
  rw [continuousOn_open_iff hD]
  intro V hV
  have e : c.dom (a.pos '' Icc u τ) ∩ chartInv A ⁻¹' V = localCoord A.embed '' (H ∩ V) := by
    ext y
    constructor
    · rintro ⟨hy, hyV⟩
      obtain ⟨h1, h2⟩ := chartInv_mem hA hy
      exact ⟨_, ⟨h1, hyV⟩, h2⟩
    · rintro ⟨w, ⟨hw, hwV⟩, rfl⟩
      refine ⟨hA.bij.mapsTo hw, ?_⟩
      show chartInv A (localCoord A.embed w) ∈ V
      rw [chartInv_left hA hw]; exact hwV
  rw [e]
  exact isOpen_chart_image hA inter_subset_left (isOpen_H'.inter hV)

/-! ### Facts of the cut -/

theorem Cut.contK (h : Cut a c r u τ σ) : ContinuousOn a.pos (Icc u τ) :=
  h.cont.mono (Icc_subset_Icc_right h.τσ.le)

theorem Cut.uτ (h : Cut a c r u τ σ) : u < τ := h.ur.trans h.rτ

theorem Cut.compactK (h : Cut a c r u τ σ) : IsCompact (a.pos '' Icc u τ) :=
  isCompact_Icc.image_of_continuousOn h.contK

theorem Cut.tip_mem (h : Cut a c r u τ σ) : a.pos τ ∈ c.out.disk := by
  refine h.sub ?_
  have h1 : τ ∈ closure (Ico (r : ℝ) τ) := by
    rw [closure_Ico h.rτ.ne]; exact right_mem_Icc.2 h.rτ.le
  have h2 : ContinuousWithinAt a.pos (Ico (r : ℝ) τ) τ :=
    (h.cont τ ⟨h.uτ.le, h.τσ.le⟩).mono fun x hx =>
      ⟨h.ur.le.trans hx.1, hx.2.le.trans h.τσ.le⟩
  exact h2.mem_closure h1 h.inner

theorem Cut.inj_eq (h : Cut a c r u τ σ) {s t : ℝ} (hs : s ∈ Icc u σ) (ht : t ∈ Icc u σ)
    (e : a.pos s = a.pos t) : s = t := h.simple hs ht e

/-- A small flat goes into the slit near the tip. -/
theorem adapted_small (hc : Cut a c r u τ σ) (hA : SlitChartOf c A a u τ) :
    ∃ ρ > 0, ∀ x : ℝ, |x| ≤ ρ → A.embed (realPt x) ∈ pt '' (a.pos '' Ioc u τ) := by
  have hcont : Continuous fun x : ℝ => A.embed (pt (x : ℂ)) := by
    refine hA.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
      fun x => pt_mem_closure_half (by simp)
  have hopen : IsOpen (pt '' c.out.disk) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have h0 : A.embed (pt ((0 : ℝ) : ℂ)) ∈ pt '' c.out.disk := by
    rw [Complex.ofReal_zero, hA.zero]; exact ⟨_, hc.tip_mem, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hcont) 0 h0
  refine ⟨ε / 2, half_pos hε, fun x hx => ?_⟩
  have hxm : x ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero]; linarith
  obtain ⟨y, hy, hye⟩ := hball hxm
  change pt y = A.embed (pt (x : ℂ)) at hye
  set l := 𝓝[H] (x : ℂ) with hl
  haveI : l.NeBot := by
    rw [hl, ← mem_closure_iff_nhdsWithin_neBot]
    show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOf_lt_im]
    show (0 : ℝ) ≤ (x : ℂ).im
    simp
  have hf : Tendsto (localCoord A.embed) l (𝓝 y) := by
    have h1 : Tendsto pt l (𝓝[closure half] (pt (x : ℂ))) :=
      tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousAt.mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun w hw => pt_mem_half hw⟩
    have h2 : Tendsto (fun w => A.embed (pt w)) l (𝓝 (A.embed (pt (x : ℂ)))) :=
      (hA.cont _ (pt_mem_closure_half (by simp))).tendsto.comp h1
    rw [← hye] at h2
    rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
    refine h2.congr' (eventually_mem_nhdsWithin.mono fun w hw => ?_)
    exact hA.fin w hw
  have hD : IsOpen (c.dom (a.pos '' Icc u τ)) := isOpen_dom hc.compactK.isClosed
  have hycl : y ∈ closure (c.dom (a.pos '' Icc u τ)) :=
    mem_closure_of_tendsto hf (eventually_mem_nhdsWithin.mono fun w hw => hA.bij.mapsTo hw)
  have hyD : y ∉ c.dom (a.pos '' Icc u τ) := by
    intro hyD
    have h1 : Tendsto (fun w => chartInv A (localCoord A.embed w)) l (𝓝 (chartInv A y)) :=
      ((continuousOn_chartInv hA hD).continuousAt (hD.mem_nhds hyD)).tendsto.comp hf
    have h2 : Tendsto (fun w : ℂ => w) l (𝓝 (chartInv A y)) :=
      h1.congr' (eventually_mem_nhdsWithin.mono fun w hw => chartInv_left hA hw)
    have h3 : chartInv A y = x := tendsto_nhds_unique h2 (tendsto_id'.2 nhdsWithin_le_nhds)
    have h4 : 0 < (chartInv A y).im := (chartInv_mem hA hyD).1
    rw [h3] at h4
    simp at h4
  have hyK : y ∈ a.pos '' Icc u τ := by
    by_contra hn
    exact hyD (mem_dom_of_closure hc.compactK.isClosed ⟨hy, hn⟩ hycl)
  obtain ⟨s, hs, hsy⟩ := hyK
  have hsu : s ≠ u := fun h => hc.entry (by rw [← h, hsy]; exact hy)
  exact ⟨y, ⟨s, ⟨lt_of_le_of_ne hs.1 hsu.symm, hs.2⟩, hsy⟩, hye⟩

/-! ### The continuation read in the chart -/

/-- The continuation after the tip in the coordinate of the chart. -/
def chartPath (A : Launch) (a : Passage) (τ : ℝ) (t : ℝ) : ℂ :=
  if t = τ then 0 else chartInv A (a.pos t)

theorem chartPath_tip : chartPath A a τ τ = 0 := if_pos rfl

theorem chartPath_of_mem (hc : Cut a c r u τ σ) (hA : SlitChartOf c A a u τ) {t : ℝ}
    (ht : t ∈ Ioo τ σ) :
    chartPath A a τ t ∈ H ∧ localCoord A.embed (chartPath A a τ t) = a.pos t := by
  rw [chartPath, if_neg ht.1.ne']
  exact chartInv_mem hA (hc.after ⟨t, ht, rfl⟩)

theorem embed_chartPath (hc : Cut a c r u τ σ) (hA : SlitChartOf c A a u τ) {t : ℝ}
    (ht : t ∈ Ico τ σ) :
    pt (chartPath A a τ t) ∈ closure half ∧ A.embed (pt (chartPath A a τ t)) = pt (a.pos t) := by
  rcases ht.1.lt_or_eq with h | h
  · obtain ⟨h1, h2⟩ := chartPath_of_mem hc hA ⟨h, ht.2⟩
    exact ⟨pt_mem_half h1, by rw [hA.fin _ h1, h2]⟩
  · rw [← h, chartPath_tip]
    exact ⟨pt_mem_closure_half (by simp), hA.zero⟩

theorem continuousOn_chartPath (hc : Cut a c r u τ σ) (hA : SlitChartOf c A a u τ) :
    ContinuousOn (chartPath A a τ) (Ico τ σ) := by
  have hD : IsOpen (c.dom (a.pos '' Icc u τ)) := isOpen_dom hc.compactK.isClosed
  have huτ := hc.uτ
  have hsub : Ioo τ σ ⊆ Icc u σ := fun x hx => ⟨(huτ.trans hx.1).le, hx.2.le⟩
  have hopen : ContinuousOn (chartPath A a τ) (Ioo τ σ) := by
    have h1 : ContinuousOn (fun t => chartInv A (a.pos t)) (Ioo τ σ) :=
      (continuousOn_chartInv hA hD).comp (hc.cont.mono hsub) fun t ht => hc.after ⟨t, ht, rfl⟩
    exact h1.congr fun t ht => if_neg ht.1.ne'
  intro t ht
  rcases ht.1.lt_or_eq with h | h
  · exact (hopen.continuousAt (Ioo_mem_nhds h ht.2)).continuousWithinAt
  subst h
  have e : Ico τ σ = insert τ (Ioo τ σ) := (Ioo_insert_left hc.τσ).symm
  rw [e, continuousWithinAt_insert_self]
  set l := 𝓝[Ioo τ σ] τ with hl
  show Tendsto (chartPath A a τ) l (𝓝 (chartPath A a τ τ))
  rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff, chartPath_tip]
  show Tendsto (fun t => pt (chartPath A a τ t)) l (𝓝 (pt 0))
  have hP : ∀ᶠ t in l, pt (chartPath A a τ t) ∈ closure half :=
    eventually_mem_nhdsWithin.mono fun t ht => (embed_chartPath hc hA (Ioo_subset_Ico_self ht)).1
  refine isClosed_closure.isCompact.tendsto_nhds_of_unique_mapClusterPt hP fun x hx hcl => ?_
  refine hA.tipOnly x hx (embed_cluster hA.cont hP hx hcl ?_)
  have h1 : Tendsto (fun t => pt (a.pos t)) l (𝓝 (pt (a.pos τ))) := by
    refine OnePoint.continuous_coe.continuousAt.tendsto.comp ?_
    exact (hc.cont τ ⟨huτ.le, hc.τσ.le⟩).mono hsub
  exact h1.congr' (eventually_mem_nhdsWithin.mono fun t ht =>
    (embed_chartPath hc hA (Ioo_subset_Ico_self ht)).2.symm)

/-- The continuation leaves every cap whose flat goes into the slit. -/
theorem exists_outside (hc : Cut a c r u τ σ) (hA : SlitChartOf c A a u τ) {ρ : ℝ} (hρ : 0 < ρ)
    (had : ∀ x : ℝ, |x| ≤ ρ → A.embed (realPt x) ∈ pt '' (a.pos '' Ioc u τ)) (m : ℕ) :
    ∃ t ∈ Ioo τ σ, chartPath A a τ t ∉ closedBall ((m : ℂ) * I) (capR ρ m) := by
  by_contra hn
  push_neg at hn
  have huτ := hc.uτ
  set l := 𝓝[Ioo τ σ] σ with hl
  haveI : l.NeBot := by
    rw [hl, ← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hc.τσ.ne]
    exact right_mem_Icc.2 hc.τσ.le
  have hP : ∀ᶠ t in l, pt (chartPath A a τ t) ∈ pt '' capClosed ρ m :=
    eventually_mem_nhdsWithin.mono fun t ht => by
      refine ⟨_, ⟨(chartPath_of_mem hc hA ht).1.le, ?_⟩, rfl⟩
      have := hn t ht
      rwa [mem_closedBall, dist_eq_norm] at this
  have hK : IsCompact (pt '' capClosed ρ m) := isCompact_capClosed.image OnePoint.continuous_coe
  obtain ⟨x, hx, hcl⟩ := hK.exists_mapClusterPt (le_principal_iff.2 (mem_map.2 hP))
  obtain ⟨z, hz, rfl⟩ := hx
  have hzc : pt z ∈ closure half := pt_mem_closure_half hz.1
  have hP' : ∀ᶠ t in l, pt (chartPath A a τ t) ∈ closure half :=
    eventually_mem_nhdsWithin.mono fun t ht => (embed_chartPath hc hA (Ioo_subset_Ico_self ht)).1
  have hlim : Tendsto (fun t => A.embed (pt (chartPath A a τ t))) l (𝓝 (pt (a.pos σ))) := by
    have h1 : Tendsto (fun t => pt (a.pos t)) l (𝓝 (pt (a.pos σ))) := by
      refine OnePoint.continuous_coe.continuousAt.tendsto.comp ?_
      exact (hc.cont σ ⟨(huτ.trans hc.τσ).le, le_rfl⟩).mono fun x hx =>
        ⟨(huτ.trans hx.1).le, hx.2.le⟩
    exact h1.congr' (eventually_mem_nhdsWithin.mono fun t ht =>
      (embed_chartPath hc hA (Ioo_subset_Ico_self ht)).2.symm)
  have hAz := embed_cluster hA.cont hP' hzc hcl hlim
  rcases hz.1.lt_or_eq with him | him
  · rw [hA.fin z him] at hAz
    have h1 := (dom_sub (hA.bij.mapsTo (show z ∈ H from him))).1
    rw [OnePoint.coe_injective hAz] at h1
    exact hc.exit h1
  · have he : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [← him])
    have hre : z.re ∈ Icc (-ρ) ρ :=
      (real_mem_capClosed_iff (c := (m : ℝ)) hρ _).1 (he.symm ▸ hz)
    obtain ⟨y, ⟨s, hs, hsy⟩, hye⟩ := had z.re (abs_le.2 hre)
    have e1 : A.embed (realPt z.re) = A.embed (pt z) := by
      show A.embed (pt ((z.re : ℝ) : ℂ)) = _
      rw [he]
    rw [e1, hAz] at hye
    have h2 : a.pos s = a.pos σ := by rw [hsy]; exact OnePoint.coe_injective hye
    have h3 := hc.inj_eq ⟨hs.1.le, hs.2.trans hc.τσ.le⟩ ⟨(huτ.trans hc.τσ).le, le_rfl⟩ h2
    exact absurd h3 (lt_of_le_of_lt hs.2 hc.τσ).ne

/-- The first time the continuation reaches the edge of the cap. -/
structure Exit (A : Launch) (a : Passage) (τ σ ρ : ℝ) (m : ℕ) (T : ℝ) : Prop where
  lt : τ < T
  ltσ : T < σ
  before : ∀ t ∈ Ico τ T, ‖chartPath A a τ t - (m : ℂ) * I‖ < capR ρ m
  on : ‖chartPath A a τ T - (m : ℂ) * I‖ = capR ρ m

theorem exists_exit (hc : Cut a c r u τ σ) (hA : SlitChartOf c A a u τ) {ρ : ℝ} (hρ : 0 < ρ)
    (had : ∀ x : ℝ, |x| ≤ ρ → A.embed (realPt x) ∈ pt '' (a.pos '' Ioc u τ)) (m : ℕ) :
    ∃ T, Exit A a τ σ ρ m T := by
  obtain ⟨t0, ht0, hout⟩ := exists_outside hc hA hρ had m
  have h0 : chartPath A a τ τ ∈ ball ((m : ℂ) * I) (capR ρ m) := by
    rw [chartPath_tip, mem_ball, dist_eq_norm, zero_sub, norm_neg, norm_mul, Complex.norm_natCast,
      Complex.norm_I, mul_one]
    calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg m)).symm
      _ < capR ρ m := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  obtain ⟨T, hT, hTo, hbef, hcl⟩ := first_exit isOpen_ball ht0.1.le
    ((continuousOn_chartPath hc hA).mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ht0.2⟩) h0
    (fun h => hout (ball_subset_closedBall h))
  refine ⟨T, hT.1, lt_of_le_of_lt hT.2 ht0.2, fun t ht => ?_, ?_⟩
  · have := hbef t ht
    rwa [mem_ball, dist_eq_norm] at this
  · have h1 := closure_ball_subset_closedBall hcl
    rw [mem_closedBall, dist_eq_norm] at h1
    rw [mem_ball, dist_eq_norm] at hTo
    exact le_antisymm h1 (not_lt.1 hTo)

/-- The raw curve which the slit segment reads. -/
def readRaw (hc : Cut a c r u τ σ) (hA : SlitChartOf c A a u τ) (T : ℝ) (h : τ ≤ T)
    (h' : T < σ) : RawCurve :=
  ⟨fun x => pt (chartPath A a τ (seg τ T x)), OnePoint.continuous_coe.comp
    ((continuousOn_chartPath hc hA).comp_continuous (continuous_seg τ T) fun x =>
      ⟨(seg_mem h x).1, lt_of_le_of_lt (seg_mem h x).2 h'⟩)⟩

theorem slitSegment_eq (hc : Cut a c r u τ σ) (hA : SlitChartOf c A a u τ) {i m : ℕ}
    (had : ∀ x : ℝ, |x| ≤ 1 / ((i : ℝ) + 1) →
      A.embed (realPt x) ∈ pt '' (a.pos '' Ioc u τ))
    {T : ℝ} (hT : Exit A a τ σ (1 / ((i : ℝ) + 1) / 3) m T) :
    slitSegment A (arcNest i m) (a.piece τ σ)
      = Curve.ofRaw (readRaw hc hA T hT.lt.le hT.ltσ) := by
  set ρ3 : ℝ := 1 / ((i : ℝ) + 1) with hρ3
  set ρ1 : ℝ := ρ3 / 3 with hρ1
  have hρ30 : 0 < ρ3 := by positivity
  have hρ10 : 0 < ρ1 := by positivity
  have hρ13 : ρ1 < ρ3 := by rw [hρ1]; linarith
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have huτ := hc.uτ
  set w := chartPath A a τ with hw
  have hwH : ∀ t ∈ Ioc τ T, w t ∈ H := fun t ht =>
    (chartPath_of_mem hc hA ⟨ht.1, lt_of_le_of_lt ht.2 hT.ltσ⟩).1
  have hwf : ∀ t ∈ Ioc τ T, localCoord A.embed (w t) = a.pos t := fun t ht =>
    (chartPath_of_mem hc hA ⟨ht.1, lt_of_le_of_lt ht.2 hT.ltσ⟩).2
  have hle : ∀ t ∈ Icc τ T, ‖w t - (m : ℂ) * I‖ ≤ capR ρ1 m := by
    intro t ht
    rcases ht.2.lt_or_eq with h | h
    · exact (hT.before t ⟨ht.1, h⟩).le
    · rw [h]; exact hT.on.le
  -- the continuation
  obtain ⟨p, hp, hpa⟩ := piece_eq_ofRaw (a := a) hc.τσ.le
    (hc.cont.mono (Icc_subset_Icc_left huτ.le))
  have hsegmem : ∀ x : I01, seg τ σ x ∈ Icc u σ := fun x =>
    ⟨huτ.le.trans (seg_mem hc.τσ.le x).1, (seg_mem hc.τσ.le x).2⟩
  have hpi : Function.Injective p := by
    intro x y h
    rw [hp, hp] at h
    have h1 := hc.inj_eq (hsegmem x) (hsegmem y) (OnePoint.coe_injective h)
    unfold seg at h1
    exact Subtype.ext (mul_left_cancel₀ (sub_pos.2 hc.τσ).ne' (add_left_cancel h1))
  obtain ⟨φ, hφc, hφm, hφ0, hφ1, hφs, hrun⟩ := run_ofRaw_inj hpi
  set th : I01 → ℝ := fun s => seg τ σ (φ s) with hth
  have hthc : Continuous th := (continuous_seg τ σ).comp hφc
  have hthm : StrictMono th := fun x y h => by
    have := hφm h
    exact add_lt_add_right (mul_lt_mul_of_pos_left (show (φ x : ℝ) < φ y from this)
      (sub_pos.2 hc.τσ)) τ
  have hth0 : th 0 = τ := by simp [hth, hφ0, seg]
  have hthmem : ∀ s, th s ∈ Icc τ σ := fun s => seg_mem hc.τσ.le _
  have hq : ∀ s : I01, (a.piece τ σ).run s = pt (a.pos (th s)) := fun s => by
    rw [hpa, hrun, hp]
  obtain ⟨sT, hsT⟩ : ∃ s : I01, th s = T := by
    have hTm : T ∈ Icc τ σ := ⟨hT.lt.le, hT.ltσ.le⟩
    rw [← range_seg hc.τσ.le] at hTm
    obtain ⟨y, hy⟩ := hTm
    obtain ⟨s, hs⟩ := hφs y
    exact ⟨s, by rw [hth]; show seg τ σ (φ s) = T; rw [hs, hy]⟩
  -- the first time on the edge
  set E : Set Sph := A.embed '' (arcNest i m).inner.edge.trace with hE
  have hTio : T ∈ Ioc τ T := ⟨hT.lt, le_rfl⟩
  have hmemE : (a.piece τ σ).run sT ∈ E := by
    rw [hq, hsT]
    refine ⟨pt (w T), ?_, ?_⟩
    · exact pt_mem_capEdge_trace hρ10 hm hT.on (hwH T hTio).le
    · rw [hA.fin _ (hwH T hTio), hwf T hTio]
  have hfirstlb : ∀ s : I01, (a.piece τ σ).run s ∈ E → (sT : ℝ) ≤ s := by
    intro s hs
    by_contra hlt
    push_neg at hlt
    have hths : th s < T := hsT ▸ hthm (show s < sT from hlt)
    obtain ⟨e, he, heq⟩ := hs
    obtain ⟨s', hs', rfl⟩ := mem_capEdge_trace he
    rw [hq] at heq
    rcases (capF_im_nonneg hρ10 hm hs').lt_or_eq with him | him
    · rw [hA.fin _ him] at heq
      have heq' := OnePoint.coe_injective heq
      have hD := hA.bij.mapsTo (show capF ρ1 m s' ∈ H from him)
      have hne : th s ≠ τ := fun h => (dom_sub hD).2 ⟨th s, by
        rw [h]; exact ⟨huτ.le, le_rfl⟩, heq'.symm⟩
      have hio : th s ∈ Ioc τ T := ⟨lt_of_le_of_ne (hthmem s).1 hne.symm, hths.le⟩
      have h1 : capF ρ1 m s' = w (th s) :=
        hA.bij.injOn him (hwH _ hio) (heq'.trans (hwf _ hio).symm)
      have h2 := hT.before (th s) ⟨hio.1.le, hths⟩
      rw [← hw, ← h1] at h2
      have h3 := norm_capF (ρ := ρ1) (c := (m : ℝ)) s'
      rw [Complex.ofReal_natCast] at h3
      exact h2.ne h3
    · have he' : (((capF ρ1 m s').re : ℝ) : ℂ) = capF ρ1 m s' :=
        Complex.ext rfl (by simp [← him])
      have hcl : (((capF ρ1 m s').re : ℝ) : ℂ) ∈ capClosed ρ1 m := by
        rw [he']; exact ⟨capF_im_nonneg hρ10 hm hs', (norm_capF s').le⟩
      have hre := (real_mem_capClosed_iff (c := (m : ℝ)) hρ10 _).1 hcl
      obtain ⟨y, ⟨t0, ht0, ht0y⟩, hye⟩ :=
        had (capF ρ1 m s').re ((abs_le.2 hre).trans hρ13.le)
      have e1 : A.embed (realPt (capF ρ1 m s').re) = pt (a.pos (th s)) := by
        show A.embed (pt ((((capF ρ1 m s').re : ℝ)) : ℂ)) = _
        rw [he']; exact heq
      rw [e1] at hye
      have h2 : a.pos t0 = a.pos (th s) := by rw [ht0y]; exact OnePoint.coe_injective hye
      have h3 := hc.inj_eq ⟨ht0.1.le, ht0.2.trans hc.τσ.le⟩
        ⟨huτ.le.trans (hthmem s).1, (hthmem s).2⟩ h2
      have hsτ : th s = τ := le_antisymm (h3 ▸ ht0.2) (hthmem s).1
      rw [hsτ, ← hA.zero] at heq
      have h4 : pt (capF ρ1 m s') = pt 0 := by
        refine hA.tipOnly _ (pt_mem_closure_half (capF_im_nonneg hρ10 hm hs')) ?_
        rw [heq, hA.zero]
      have h5 := OnePoint.coe_injective h4
      have h6 : ‖capF ρ1 m s' - (m : ℂ) * I‖ = capR ρ1 m := by
        have h3 := norm_capF (ρ := ρ1) (c := (m : ℝ)) s'
        rwa [Complex.ofReal_natCast] at h3
      rw [h5, zero_sub, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one] at h6
      have h7 : (m : ℝ) < capR ρ1 m :=
        calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq hm).symm
          _ < capR ρ1 m := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
      exact h7.ne h6
  have hfirst : (a.piece τ σ).firstTime E = sT := by
    unfold Curve.firstTime
    refine IsLeast.csInf_eq ⟨Or.inr ⟨sT.2, hmemE⟩, ?_⟩
    rintro t (rfl | ⟨ht, htE⟩)
    · exact sT.2.2
    · exact hfirstlb ⟨t, ht⟩ htE
  have hsT0 : 0 < (sT : ℝ) := by
    refine lt_of_le_of_ne sT.2.1 fun h => ?_
    have : sT = 0 := Subtype.ext h.symm
    rw [this, hth0] at hsT
    exact hT.lt.ne hsT
  -- the part up to the edge
  set m1 : I01 → I01 := fun x => ⟨(sT : ℝ) * x, mul_nonneg sT.2.1 x.2.1,
    mul_le_one₀ sT.2.2 x.2.1 x.2.2⟩ with hm1
  have hm1c : Continuous m1 :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hm1m : StrictMono m1 := fun x y h =>
    Subtype.mk_lt_mk.2 (mul_lt_mul_of_pos_left h hsT0)
  have hm10 : m1 0 = 0 := Subtype.ext (mul_zero _)
  have hm11 : m1 1 = sT := Subtype.ext (mul_one _)
  have hmemσ : ∀ x, th (m1 x) ∈ Icc u σ := fun x =>
    ⟨huτ.le.trans (hthmem _).1, (hthmem _).2⟩
  set p1 : RawCurve := ⟨fun x => pt (a.pos (th (m1 x))), OnePoint.continuous_coe.comp
    (hc.cont.comp_continuous (hthc.comp hm1c) hmemσ)⟩ with hp1
  have hp1i : Function.Injective p1 := fun x y h => by
    have h1 := hc.inj_eq (hmemσ x) (hmemσ y) (OnePoint.coe_injective h)
    exact hm1m.injective (hthm.injective h1)
  have hthrough : (a.piece τ σ).through E = Curve.ofRaw p1 := by
    unfold Curve.through Curve.part
    rw [hfirst]
    refine N17_2Chart.ofFun_eq fun x => ?_
    have e : (0 : ℝ) + ((sT : ℝ) - 0) * x = (m1 x : ℝ) := by
      show _ = (sT : ℝ) * x
      ring
    rw [e, hq]
    rfl
  obtain ⟨φ1, hφ1c, hφ1m, hφ10, hφ11, -, hrun1⟩ := run_ofRaw_inj hp1i
  set η : I01 → ℝ := fun x => th (m1 (φ1 x)) with hη
  have hηc : Continuous η := hthc.comp (hm1c.comp hφ1c)
  have hηm : StrictMono η := hthm.comp (hm1m.comp hφ1m)
  have hη0 : η 0 = τ := by simp only [hη, hφ10, hm10, hth0]
  have hη1 : η 1 = T := by simp only [hη, hφ11, hm11, hsT]
  have hηmem : ∀ x, η x ∈ Icc τ T := fun x =>
    ⟨hη0 ▸ hηm.monotone (show (0 : I01) ≤ x from x.2.1),
      hη1 ▸ hηm.monotone (show x ≤ (1 : I01) from x.2.2)⟩
  have hTτ : 0 < T - τ := sub_pos.2 hT.lt
  set ψ : I01 → I01 := fun x => ⟨(η x - τ) / (T - τ),
    div_nonneg (by linarith [(hηmem x).1]) hTτ.le,
    (div_le_one hTτ).2 (by linarith [(hηmem x).2])⟩ with hψ
  have hψc : Continuous ψ := ((hηc.sub continuous_const).div_const _).subtype_mk _
  have hψm : Monotone ψ := fun x y h => Subtype.mk_le_mk.2
    (div_le_div_of_nonneg_right (sub_le_sub_right (hηm.monotone h) _) hTτ.le)
  have hψ0 : ψ 0 = 0 := Subtype.ext (by
    show (η 0 - τ) / (T - τ) = 0
    rw [hη0, sub_self, zero_div])
  have hψ1 : ψ 1 = 1 := Subtype.ext (by
    show (η 1 - τ) / (T - τ) = 1
    rw [hη1, div_self hTτ.ne'])
  have hsegψ : ∀ x, seg τ T (ψ x) = η x := fun x => by
    show τ + (T - τ) * ((η x - τ) / (T - τ)) = η x
    rw [mul_div_cancel₀ _ hTτ.ne']; ring
  -- the inverse of the chart
  set S : Region := insert (pt 0) (onSphere (arcNest i m).outer.inside) with hS
  have hSeq : onSphere (arcNest i m).outer.inside = pt '' capDisk ρ3 m := onSphere_arcCap
  have hSinj : InjOn A.embed S := by
    have key : ∀ z ∈ capDisk ρ3 m, A.embed (pt z) ≠ A.embed (pt 0) := by
      intro z hz h
      have hz' : z ∈ H := hz.1
      rw [hA.fin z hz', hA.zero] at h
      exact (dom_sub (hA.bij.mapsTo hz')).2 ⟨τ, ⟨huτ.le, le_rfl⟩,
        (OnePoint.coe_injective h).symm⟩
    intro x hx y hy h
    rw [hS, hSeq] at hx hy
    rcases hx with rfl | ⟨z, hz, rfl⟩ <;> rcases hy with rfl | ⟨z', hz', rfl⟩
    · rfl
    · exact absurd h.symm (key z' hz')
    · exact absurd h (key z hz)
    · rw [hA.fin z hz.1, hA.fin z' hz'.1] at h
      rw [hA.bij.injOn (show z ∈ H from hz.1) hz'.1 (OnePoint.coe_injective h)]
  have hInv : ∀ x ∈ S, InverseOn A.embed S (A.embed x) = x := by
    intro x hx
    have h := Classical.epsilon_spec (p := fun x' => x' ∈ S ∧ A.embed x' = A.embed x)
      ⟨x, hx, rfl⟩
    exact hSinj h.1 hx h.2
  have hwS : ∀ t ∈ Icc τ T, pt (w t) ∈ S := by
    intro t ht
    rcases ht.1.lt_or_eq with h | h
    · rw [hS, hSeq]
      refine Or.inr ⟨w t, ⟨hwH t ⟨h, ht.2⟩, ?_⟩, rfl⟩
      rw [mem_ball, dist_eq_norm, Complex.ofReal_natCast]
      exact lt_of_le_of_lt (hle t ht) (capR_lt hρ10 hρ13)
    · rw [hS, ← h, hw, chartPath_tip]; exact mem_insert _ _
  have hback : ∀ t ∈ Icc τ T, InverseOn A.embed S (pt (a.pos t)) = pt (w t) := by
    intro t ht
    have h := (embed_chartPath hc hA ⟨ht.1, lt_of_le_of_lt ht.2 hT.ltσ⟩).2
    rw [← hw] at h
    rw [← h]
    exact hInv _ (hwS t ht)
  have hmap : slitSegment A (arcNest i m) (a.piece τ σ)
      = Curve.ofRaw ((readRaw hc hA T hT.lt.le hT.ltσ).comp ⟨ψ, hψc⟩) := by
    show (((a.piece τ σ).through E).map (InverseOn A.embed S)) = _
    rw [hthrough]
    unfold Curve.map
    refine N17_2Chart.ofFun_eq fun x => ?_
    show pt (w (seg τ T (ψ x))) = InverseOn A.embed S ((Curve.ofRaw p1).run x)
    rw [hsegψ, hrun1]
    exact (hback _ (hηmem x)).symm
  rw [hmap]
  exact Quot.sound (N5_2.matchCost_comp_zero _ hψc hψm hψ0 hψ1)

/-- With large `m` the exit comes close to the end. -/
theorem exit_late (hc : Cut a c r u τ σ) (hA : SlitChartOf c A a u τ) {ρ : ℝ} (hρ : 0 < ρ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ T, Exit A a τ σ ρ m T → σ - δ < T := by
  rcases le_or_gt (σ - δ) τ with h | h
  · exact Eventually.of_forall fun m T hT => lt_of_le_of_lt h hT.lt
  set C := chartPath A a τ '' Icc τ (σ - δ) with hC
  have hsub : Icc τ (σ - δ) ⊆ Ico τ σ := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hCc : IsCompact C :=
    isCompact_Icc.image_of_continuousOn ((continuousOn_chartPath hc hA).mono hsub)
  have hCH : ∀ z ∈ C, z = 0 ∨ 0 < z.im := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.lt_or_eq with h1 | h1
    · exact Or.inr (chartPath_of_mem hc hA ⟨h1, (hsub ht).2⟩).1
    · exact Or.inl (h1 ▸ chartPath_tip)
  have key : ∀ᶠ m : ℕ in atTop, ∀ z ∈ C, ‖z - (m : ℂ) * I‖ < capR ρ m := by
    have hsq : ∀ (z : ℂ) (m : ℕ), ‖z‖ ^ 2 - 2 * m * z.im < ρ ^ 2 →
        ‖z - (m : ℂ) * I‖ < capR ρ m := by
      intro z m h
      rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (capR_pos (c := (m : ℝ)) hρ).le two_ne_zero,
        capR_sq]
      have e : ‖z - (m : ℂ) * I‖ ^ 2 = ‖z‖ ^ 2 - 2 * m * z.im + (m : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp
        ring
      rw [e]; linarith
    have hsmall : ∀ (z : ℂ) (m : ℕ), 0 ≤ z.im → ‖z‖ < ρ → ‖z‖ ^ 2 - 2 * m * z.im < ρ ^ 2 := by
      intro z m h1 h2
      have h3 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
      have h4 : 0 ≤ 2 * (m : ℝ) * z.im := by positivity
      linarith
    have him : ∀ z ∈ C, 0 ≤ z.im := fun z hz => by
      rcases hCH z hz with h | h
      · rw [h]; simp
      · exact h.le
    set C' := C ∩ {z : ℂ | ρ ≤ ‖z‖} with hC'
    have hC'c : IsCompact C' := hCc.inter_right (isClosed_le continuous_const continuous_norm)
    obtain ⟨M, hM⟩ := hCc.exists_bound_of_continuousOn continuousOn_id
    rcases C'.eq_empty_or_nonempty with he | hne
    · refine Eventually.of_forall fun m z hz => hsq z m (hsmall z m (him z hz) ?_)
      by_contra hn
      have : z ∈ C' := ⟨hz, not_lt.1 hn⟩
      rw [he] at this
      exact this
    obtain ⟨z0, hz0, hmin⟩ := hC'c.exists_isMinOn hne Complex.continuous_im.continuousOn
    have hη : 0 < z0.im := by
      rcases hCH z0 hz0.1 with h | h
      · have h2 : ρ ≤ ‖z0‖ := hz0.2
        rw [h, norm_zero] at h2
        exact absurd h2 (not_le.2 hρ)
      · exact h
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (M ^ 2 / (2 * z0.im))] with m hm
    intro z hz
    refine hsq z m ?_
    by_cases h : ‖z‖ < ρ
    · exact hsmall z m (him z hz) h
    have h1 : z0.im ≤ z.im := hmin ⟨hz, not_lt.1 h⟩
    have h2 : ‖z‖ ≤ M := hM z hz
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : M ^ 2 < (m : ℝ) * (2 * z0.im) := (div_lt_iff₀ (by positivity)).1 hm
    have h5 : (m : ℝ) * z0.im ≤ m * z.im := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
    nlinarith [sq_pos_of_pos hρ]
  filter_upwards [key] with m hm
  intro T hT
  by_contra hn
  push_neg at hn
  have h1 := hm _ ⟨T, ⟨hT.lt.le, hn⟩, rfl⟩
  exact h1.ne hT.on

end Chart

/-! ### The limit -/

attribute [local irreducible] sdist in
theorem small_sdist {f : ℝ → ℂ} {τ σ : ℝ} (hf : ContinuousOn f (Icc τ σ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc τ σ, ∀ t ∈ Icc τ σ, |s - t| < δ → sdist (pt (f s)) (pt (f t)) < ε := by
  have h0 : Continuous fun x : Icc τ σ => pt (f x) :=
    OnePoint.continuous_coe.comp hf.domRestrict
  have h2 : Continuous fun p : Icc τ σ × Icc τ σ => sdist (pt (f p.1)) (pt (f p.2)) := by
    have hg : Continuous fun p : Icc τ σ × Icc τ σ => ((pt (f p.1), pt (f p.2)) : Sph × Sph) :=
      (h0.comp continuous_fst).prodMk (h0.comp continuous_snd)
    exact Continuous.comp (g := fun q : Sph × Sph => sdist q.1 q.2)
      N17_2Moves.continuous_sdist hg
  have h3 := CompactSpace.uniformContinuous_of_continuous h2
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 h3 ε hε
  refine ⟨δ, hδ, fun s hs t ht hst => ?_⟩
  have h4 := @h (⟨s, hs⟩, ⟨s, hs⟩) (⟨s, hs⟩, ⟨t, ht⟩) (by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
    exact hst)
  have h5 : |sdist (pt (f s)) (pt (f s)) - sdist (pt (f s)) (pt (f t))| < ε := h4
  rw [sdist_self, zero_sub, abs_neg] at h5
  exact lt_of_le_of_lt (le_abs_self _) h5

def arcRaw (a : Passage) (τ T : ℝ) (h : τ ≤ T) (hc : ContinuousOn a.pos (Icc τ T)) : RawCurve :=
  ⟨fun x => pt (a.pos (seg τ T x)), OnePoint.continuous_coe.comp
    (hc.comp_continuous (continuous_seg τ T) fun x => seg_mem h x)⟩

theorem short_cost {a : Passage} {τ σ : ℝ} (h : τ < σ) (hc : ContinuousOn a.pos (Icc τ σ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ (T : ℝ) (hT : τ ≤ T) (hT' : T ≤ σ), σ - δ < T →
      matchCost (arcRaw a τ σ h.le hc)
        (arcRaw a τ T hT (hc.mono (Icc_subset_Icc_right hT'))) ≤ ε := by
  obtain ⟨δ, hδ, hs⟩ := small_sdist hc hε
  refine ⟨δ, hδ, fun T hT hT' hTσ => ?_⟩
  refine (matchCost_le_costOf _ _ (OrderIso.refl _)).trans ?_
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have h1 := seg_mem h.le x
  have h2 := seg_mem hT x
  refine (hs _ h1 _ ⟨h2.1, h2.2.trans hT'⟩ ?_).le
  have e : seg τ σ x - seg τ T x = (σ - T) * x := by unfold seg; ring
  show |seg τ σ x - seg τ T x| < δ
  rw [e, abs_of_nonneg (mul_nonneg (by linarith) x.2.1)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) x.2.2) (by linarith)

/-- Deterministic: countably many nests read a continuation up to the exit of the slit disk. -/
theorem segRead (k : ℝ) :
    ∃ N : ℕ → Nest, (∀ n, (N n).valid) ∧
      ∀ (U : Set ℂ) (a b : Passage) (c : SlitCode) (r r' : ℚ) (u τ σ u' τ' σ' : ℝ)
        (A : Launch), Arc U a → Arc U b → Cut a c r u τ σ → Cut b c r' u' τ' σ' →
        datum k a u τ = datum k b u' τ' →
        SlitChartOf c A a u τ → SlitChartOf c A b u' τ' →
        (∀ n, Adapted (N n) A a u τ → Adapted (N n) A b u' τ' →
          slitSegment A (N n) (a.piece τ σ) = slitSegment A (N n) (b.piece τ' σ')) →
        a.piece τ σ = b.piece τ' σ' := by
  refine ⟨fun n => arcNest n.unpair.1 n.unpair.2, fun n => arcNest_valid _ _, ?_⟩
  intro U a b c r r' u τ σ u' τ' σ' A _ _ ha hb _ hAa hAb hseg
  obtain ⟨ρa, hρa, hada⟩ := adapted_small ha hAa
  obtain ⟨ρb, hρb, hadb⟩ := adapted_small hb hAb
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (lt_min hρa hρb)
  set ρ3 : ℝ := 1 / ((i : ℝ) + 1) with hρ3
  have had : ∀ x : ℝ, |x| ≤ ρ3 → A.embed (realPt x) ∈ pt '' (a.pos '' Ioc u τ) :=
    fun x hx => hada x (hx.trans (hi.le.trans (min_le_left _ _)))
  have hbd : ∀ x : ℝ, |x| ≤ ρ3 → A.embed (realPt x) ∈ pt '' (b.pos '' Ioc u' τ') :=
    fun x hx => hadb x (hx.trans (hi.le.trans (min_le_right _ _)))
  have hρ10 : 0 < ρ3 / 3 := by positivity
  have hρ13 : ρ3 / 3 ≤ ρ3 := by
    have : (0 : ℝ) ≤ ρ3 := by positivity
    linarith
  have hexa : ∀ m : ℕ, ∃ T, Exit A a τ σ (ρ3 / 3) m T := fun m =>
    exists_exit ha hAa hρ10 (fun x hx => had x (hx.trans hρ13)) m
  have hexb : ∀ m : ℕ, ∃ T, Exit A b τ' σ' (ρ3 / 3) m T := fun m =>
    exists_exit hb hAb hρ10 (fun x hx => hbd x (hx.trans hρ13)) m
  choose Ta hTa using hexa
  choose Tb hTb using hexb
  have hac : ContinuousOn a.pos (Icc τ σ) := ha.cont.mono (Icc_subset_Icc_left ha.uτ.le)
  have hbc : ContinuousOn b.pos (Icc τ' σ') := hb.cont.mono (Icc_subset_Icc_left hb.uτ.le)
  have hsub : ∀ {x y : ℝ}, x < y → Icc τ x ⊆ Icc τ y := fun h => Icc_subset_Icc_right h.le
  set pa := arcRaw a τ σ ha.τσ.le hac with hpa
  set pb := arcRaw b τ' σ' hb.τσ.le hbc with hpb
  set qa : ℕ → RawCurve := fun m => arcRaw a τ (Ta m) (hTa m).lt.le
    (hac.mono (Icc_subset_Icc_right (hTa m).ltσ.le)) with hqa
  set qb : ℕ → RawCurve := fun m => arcRaw b τ' (Tb m) (hTb m).lt.le
    (hbc.mono (Icc_subset_Icc_right (hTb m).ltσ.le)) with hqb
  have hmid : ∀ m, matchCost (qa m) (qb m) = 0 := by
    intro m
    have h := hseg (Nat.pair i m)
    simp only [Nat.unpair_pair] at h
    have h' := h (fun x hx => had x (abs_le.2 hx)) (fun x hx => hbd x (abs_le.2 hx))
    rw [slitSegment_eq ha hAa had (hTa m), slitSegment_eq hb hAb hbd (hTb m)] at h'
    have h0 := matchCost_eq_zero_of_ofRaw_eq h'
    have h1 := N17_2Chart.matchCost_comp_eq_zero isClosed_closure.isCompact hAa.cont
      (p := readRaw ha hAa (Ta m) (hTa m).lt.le (hTa m).ltσ)
      (q := readRaw hb hAb (Tb m) (hTb m).lt.le (hTb m).ltσ)
      (fun x => (embed_chartPath ha hAa ⟨(seg_mem (hTa m).lt.le x).1,
        lt_of_le_of_lt (seg_mem (hTa m).lt.le x).2 (hTa m).ltσ⟩).1)
      (fun x => (embed_chartPath hb hAb ⟨(seg_mem (hTb m).lt.le x).1,
        lt_of_le_of_lt (seg_mem (hTb m).lt.le x).2 (hTb m).ltσ⟩).1) h0
    have ea : N17_2Chart.comp A.embed (readRaw ha hAa (Ta m) (hTa m).lt.le (hTa m).ltσ) hAa.cont
        (fun x => (embed_chartPath ha hAa ⟨(seg_mem (hTa m).lt.le x).1,
          lt_of_le_of_lt (seg_mem (hTa m).lt.le x).2 (hTa m).ltσ⟩).1) = qa m :=
      ContinuousMap.ext fun x => (embed_chartPath ha hAa ⟨(seg_mem (hTa m).lt.le x).1,
        lt_of_le_of_lt (seg_mem (hTa m).lt.le x).2 (hTa m).ltσ⟩).2
    have eb : N17_2Chart.comp A.embed (readRaw hb hAb (Tb m) (hTb m).lt.le (hTb m).ltσ) hAa.cont
        (fun x => (embed_chartPath hb hAb ⟨(seg_mem (hTb m).lt.le x).1,
          lt_of_le_of_lt (seg_mem (hTb m).lt.le x).2 (hTb m).ltσ⟩).1) = qb m :=
      ContinuousMap.ext fun x => (embed_chartPath hb hAb ⟨(seg_mem (hTb m).lt.le x).1,
        lt_of_le_of_lt (seg_mem (hTb m).lt.le x).2 (hTb m).ltσ⟩).2
    rw [ea, eb] at h1
    exact h1
  have hzero : matchCost pa pb = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (matchCost_nonneg' _ _)
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨δa, hδa, hsa⟩ := short_cost ha.τσ hac hε3
    obtain ⟨δb, hδb, hsb⟩ := short_cost hb.τσ hbc hε3
    obtain ⟨m, hma, hmb⟩ := ((exit_late ha hAa hρ10 hδa).and (exit_late hb hAb hρ10 hδb)).exists
    have h1 : matchCost pa (qa m) ≤ ε / 3 :=
      hsa (Ta m) (hTa m).lt.le (hTa m).ltσ.le (hma _ (hTa m))
    have h2 : matchCost pb (qb m) ≤ ε / 3 :=
      hsb (Tb m) (hTb m).lt.le (hTb m).ltσ.le (hmb _ (hTb m))
    have h3 := matchCost_triangle pa (qa m) pb
    have h4 := matchCost_triangle (qa m) (qb m) pb
    rw [hmid] at h4
    rw [matchCost_comm pb] at h2
    linarith
  have ea : a.piece τ σ = Curve.ofRaw pa := N17_2Chart.ofFun_eq fun _ => rfl
  have eb : b.piece τ' σ' = Curve.ofRaw pb := N17_2Chart.ofFun_eq fun _ => rfl
  rw [ea, eb]
  exact Quot.sound hzero

end IGBlueprint.Lib.N27_3
