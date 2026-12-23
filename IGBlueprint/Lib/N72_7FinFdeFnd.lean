import IGBlueprint.Lib.N72_7FinFdeEnd
import IGBlueprint.Lib.N47_3FinHat
import IGBlueprint.Lib.N72_7FinFtuStp

/-!
# Node 72.7, `FindStep`: the stage which reaches `q`

`ord_of`: along a simple curve the first visit to the line beyond `m`. `real_src`, `near_src`: the points of the chart over the line. `cross`: the stage which reaches `q`
is active, because a stage on the line would visit the points between `m` and `q` before.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_3Fin (realPt_inj realPt_zero)

local notation "I" => unitInterval

variable {k θ m q c : ℝ}

/-! ### Prefixes -/

theorem seg_mono {a : Stage} (ha : Continuous a.η) {s T : ℝ≥0} (h : s ≤ T) : (a.segment s).Prefix (a.segment T) := by
  rcases (bot_le : (0 : ℝ≥0) ≤ T).eq_or_lt with h0 | h0
  · rw [le_antisymm h (h0 ▸ bot_le)]; exact N43_1Fin.prefix_refl _
  have hT : (0 : ℝ) < T := h0
  have hF : Continuous fun u : ℝ => pt (a.η ((T : ℝ) * u).toNNReal) :=
    OnePoint.continuous_coe.comp (ha.comp (continuous_real_toNNReal.comp (by fun_prop)))
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := fun u : ℝ => pt (a.η ((T : ℝ) * u).toNNReal)) hF.continuousOn
  have hb : (s : ℝ) / T ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hT).2 (by exact_mod_cast h)⟩
  have hs : Icc 0 ((s : ℝ) / T) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hb.2
  refine ⟨κ (s / T), hκ.maps hb, ?_⟩
  have h1 := N47_2Fin.part_of (d := a.segment T) (G := fun u : ℝ => pt (a.η ((T : ℝ) * u).toNNReal)) hb.1 (hκ.cont.mono hs) (hκ.mono.mono hs) fun t ht => hκ.run t (hs ht)
  rw [hκ.zero] at h1
  refine h1.trans (N1_2.ofFun_congr fun u _ => ?_)
  show pt (a.η ((T : ℝ) * (0 + (s / T - 0) * u)).toNNReal) = pt (a.η ((s : ℝ) * u).toNNReal)
  congr 3; field_simp; ring

theorem two_pre {X Y L : Curve} (h : X.Prefix Y) (h' : Y.Prefix L) : ∃ σ τ : ℝ, 0 ≤ σ ∧ σ ≤ τ ∧ τ ≤ 1 ∧ L.part 0 σ = X ∧ L.part 0 τ = Y := by
  obtain ⟨τ, hτ, rfl⟩ := h'
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨τ * r, τ, mul_nonneg hτ.1 hr.1, mul_le_of_le_one_right hτ.1 hr.2, hτ.2, (N1_1.part_part L hτ hr).symm, rfl⟩

/-- **The first visit.** A beginning which ends at `q` is the part up to `c`; no shorter one ends beyond `m`. -/
theorem ord_of {L X Y : Curve} (hL : L.Simple) (hc : c ∈ I) (hq : L.run c = realPt q) (hf : ∀ t ∈ Ico (0 : ℝ) c, ∀ y : ℝ, L.run t = realPt y → y < m)
    (h : X.Prefix Y) (h' : Y.Prefix L) (hY : Y.finish = realPt q) : L.part 0 c = Y ∧ ∀ z : ℝ, m ≤ z → X.finish = realPt z → z = q := by
  obtain ⟨σ, τ, h0, h1, h2, rfl, rfl⟩ := two_pre h h'
  rw [N1_1J.part_finish] at hY
  have h3 : τ = c := hL ⟨h0.trans h1, h2⟩ hc (hY.trans hq.symm)
  refine ⟨by rw [h3], fun z hz hX => ?_⟩
  rw [N1_1J.part_finish] at hX
  rcases (h1.trans h3.le).eq_or_lt with h4 | h4
  · rw [h4, hq] at hX; exact (realPt_inj hX).symm
  · exact absurd (hf σ ⟨h0, h4⟩ z hX) (not_lt.2 hz)

/-! ### Points of the chart over the line -/

variable {f : SphereMap} {q₀ : Curve}

theorem real_src (hf : Geo f q₀) (hq : 0 < q) (hn : realPt q ∉ q₀.trace) {p : Sph} (hp : p ∈ closure half) (h : f p = realPt q) : ∃ y : ℝ, 0 < y ∧ p = realPt y := by
  rcases N7_3Fin.closed_cases hp with h1 | rfl | ⟨x, rfl⟩
  · have h2 := (hf.up h1).1; rw [h] at h2; exact absurd h2 (N7_3Fin.realPt_not_half _)
  · rw [hf.inf] at h; exact absurd h.symm (realPt_ne_pole _)
  refine ⟨x, ?_, rfl⟩
  rcases lt_trichotomy x 0 with h1 | rfl | h1
  · rcases hf.bd .left x (show 0 < (-1 : ℝ) * x by linarith) with h2 | ⟨y, hy, h2⟩
    · rw [h] at h2; exact absurd h2 hn
    · have h3 : q = y := realPt_inj (h.symm.trans h2)
      have h4 : 0 < (-1 : ℝ) * y := hy
      linarith
  · rw [realPt_zero, hf.tip] at h
    exact absurd ⟨1, N60_4Fin.i1, h⟩ hn
  · exact h1

theorem near_src (hf : Geo f q₀) (hm : m < q) (hn : realPt q ∉ q₀.trace) {y : ℝ} (hy : 0 < y) (h : f (realPt y) = realPt q) :
    ∃ x z : ℝ, 0 < x ∧ x < y ∧ m < z ∧ z < q ∧ f (realPt x) = realPt z := by
  have hg : Continuous fun x : ℝ => f (realPt x) :=
    hf.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun x => N7_3Fin.realPt_mem x
  have hO : IsOpen (q₀.traceᶜ ∩ pt '' {z : ℂ | m < z.re}) :=
    (isCompact_Icc.image (N60_4Fin.run_cont q₀)).isClosed.isOpen_compl.inter
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re))
  have h1 : ∀ᶠ x in 𝓝 y, f (realPt x) ∈ q₀.traceᶜ ∩ pt '' {z : ℂ | m < z.re} :=
    hg.continuousAt.eventually (hO.mem_nhds (by show f (realPt y) ∈ _; rw [h]; exact ⟨hn, (q : ℂ), by simpa using hm, rfl⟩))
  have h2 : ∀ᶠ x in 𝓝[<] y, 0 < x := (lt_mem_nhds hy).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, ⟨⟨h3, w, h4, h5⟩, h6⟩, h7⟩ := (((h1.filter_mono nhdsWithin_le_nhds).and h2).and self_mem_nhdsWithin).exists
  have hx : x ∈ Side.right.ray := show 0 < (1 : ℝ) * x by linarith
  rcases hf.bd .right x hx with h8 | ⟨z, -, h8⟩
  · exact absurd h8 h3
  have h9 : w = z := OnePoint.coe_injective (h5.trans h8)
  rw [h9] at h4
  obtain ⟨y', a1, -, a2⟩ := hf.mono .right x hx y (by simp only [Side.sign]; linarith [show x < y from h7]) z h8 (h8 ▸ h3)
  have a3 : y' = q := realPt_inj (a1.symm.trans h)
  simp only [Side.sign] at a2
  exact ⟨x, z, h6, h7, by simpa using h4, by linarith, h8⟩

/-! ### The stage which reaches `q` -/

theorem cross {b : Steps} {U : BoundaryPlan} {C : Outward} {i : BoundaryTurn} {L : Curve} (hS : St k b U C)
    (hg : N42_1Fin.Launch k U C) (he : ¬ C.ended U) (hi : U[C.index]? = some i) (hm : 0 < m) (hmq : m < q) (hL : L.Simple) (hc : c ∈ I) (hq : L.run c = realPt q)
    (hf : ∀ t ∈ Ico (0 : ℝ) c, ∀ y : ℝ, L.run t = realPt y → y < m) (hP : (C.step k U).state.past.Prefix L) (hqP : realPt q ∈ (C.step k U).state.past.trace)
    (hn : realPt q ∉ C.state.past.trace) :
    C.state.runs k i.θ ∧ ∃ (T : ℝ≥0) (y : ℝ), (T : ℝ≥0∞) ≤ (C.state.strand k i.θ).life ∧ (C.state.strand k i.θ).η T = (y : ℂ) ∧ 0 < y ∧
      C.state.chart (realPt y) = realPt q ∧ (C.state.past.join (((C.state.strand k i.θ).segment T).map C.state.chart)).Prefix L := by
  obtain ⟨hd, -⟩ := exists_turn he
  obtain ⟨hfit, -⟩ := hS.live hd
  have hiU : i ∈ U := List.mem_of_getElem? hi
  have hq0 : 0 < q := hm.trans hmq
  have hjn : ∀ {X : Curve}, X.trace ⊆ closure half → X.start = pt 0 → C.state.past.finish = (X.map C.state.chart).start := fun h1 h2 => by
    rw [(N7_3Fin.map_facts h1 hfit.geo.cont).1, h2, hfit.geo.tip]
  by_cases hr : C.state.runs k i.θ
  · refine ⟨hr, ?_⟩
    rw [step_flow he hi hr] at hP hqP
    have hs := (hg _ hi hr).ok
    rcases lt_or_eq_of_le (le_top : ftime C k i ≤ ⊤) with ht | ht
    · rw [flow_fin ht] at hP hqP
      have hl : ((ftime C k i).toNNReal : ℝ≥0∞) ≤ (C.state.strand k i.θ).life := (ENNReal.coe_toNNReal ht.ne).trans_le (min_le_right _ _)
      have hsub := N47_3Fin.seg_sub hs.reg hl
      have hj := hjn hsub (N47_3Fin.seg_start hs.reg)
      have h1 : realPt q ∈ C.state.past.trace ∪ C.state.chart '' ((C.state.strand k i.θ).segment (ftime C k i).toNNReal).trace := by
        rw [← (N7_3Fin.map_facts hsub hfit.geo.cont).2.2, ← N7_3Fin.trace_join hj]; exact hqP
      rcases h1 with h1 | ⟨p, h1, h2⟩
      · exact absurd h1 hn
      obtain ⟨r, hr1, rfl⟩ := segment_pt hs.reg _ h1
      obtain ⟨y, hy, h3⟩ := real_src hfit.geo hq0 hn (hsub h1) h2
      refine ⟨r, y, (ENNReal.coe_le_coe.2 hr1).trans hl, OnePoint.coe_injective h3, hy, h3 ▸ h2, StrongMarkov.prefix_trans ?_ hP⟩
      exact N37_4Fin.join_prefix hj (N11_1Rep.prefix_map (seg_mono hs.reg.cont hr1) (hfit.geo.cont.mono hsub))
    · rw [flow_top ht] at hP hqP
      have hl : (C.state.strand k i.θ).life = ⊤ := top_le_iff.1 (ht.symm.trans_le (min_le_right _ _))
      have hsub := N4_1.trace_path_subset hs.reg.gen
      have hj := hjn hsub (hs.reg.path_facts hs.pos hl).1
      have h1 : realPt q ∈ C.state.past.trace ∪ C.state.chart '' (C.state.strand k i.θ).path.trace := by
        rw [← (N7_3Fin.map_facts hsub hfit.geo.cont).2.2, ← N7_3Fin.trace_join hj]; exact hqP
      rcases h1 with h1 | ⟨p, h1, h2⟩
      · exact absurd h1 hn
      obtain ⟨y, hy, h3⟩ := real_src hfit.geo hq0 hn (hsub h1) h2
      rcases path_pt hs.reg.gen hl h1 with h4 | ⟨r, h4⟩
      · exact absurd (h3.symm.trans h4) (realPt_ne_pole _)
      refine ⟨r, y, by rw [hl]; exact le_top, OnePoint.coe_injective (h4.symm.trans h3), hy, h3 ▸ h2, StrongMarkov.prefix_trans ?_ hP⟩
      refine N37_4Fin.join_prefix hj (N11_1Rep.prefix_map ?_ (hfit.geo.cont.mono hsub))
      rw [StrongMarkov.segment_eq_part hs.reg.gen hl]
      exact StrongMarkov.prefix_self_part (StrongMarkov.cl_mem _ r)
  · exfalso
    rw [step_walk he hi hr] at hP hqP
    set s := wside C k i
    -- a line from the tip
    have key : ∀ Z : Curve, Z.trace ⊆ closure half → Z.start = pt 0 → (∀ y : ℝ, realPt y ∈ Z.trace → 0 ≤ s.sign * y) →
        (∀ y : ℝ, realPt y ∈ Z.trace → 0 < s.sign * y → (linePiece 0 y).Prefix Z) → (C.state.past.join (Z.map C.state.chart)).Prefix L →
        realPt q ∈ (C.state.past.join (Z.map C.state.chart)).trace → False := by
      intro Z hsub hst h0 hpre hP hqP
      have hj := hjn hsub hst
      have h1 : realPt q ∈ C.state.past.trace ∪ C.state.chart '' Z.trace := by
        rw [← (N7_3Fin.map_facts hsub hfit.geo.cont).2.2, ← N7_3Fin.trace_join hj]; exact hqP
      rcases h1 with h1 | ⟨p, h1, h2⟩
      · exact hn h1
      obtain ⟨y, hy, rfl⟩ := real_src hfit.geo hq0 hn (hsub h1) h2
      have hs1 : s.sign = 1 := by
        have h3 := h0 y h1
        cases hs2 : s with
        | left => rw [hs2] at h3; simp only [Side.sign] at h3; linarith
        | right => rfl
      obtain ⟨x, z, hx, hxy, hz, hzq, h3⟩ := near_src hfit.geo hmq hn hy h2
      have h4 : (linePiece 0 x).Prefix (linePiece 0 y) := N47_3Fin.line_mono (s := s) (by rw [hs1]; linarith) (by rw [hs1]; linarith)
      have h5 := hpre y h1 (by rw [hs1]; linarith)
      have hl : ∀ w : ℝ, 0 < w → (linePiece 0 w).trace ⊆ closure half := fun w hw => by
        rw [linePiece_trace (s := .right) (by simp only [Side.sign]; linarith)]; rintro _ ⟨x, -, rfl⟩; exact N7_3Fin.realPt_mem x
      have hjl : ∀ w : ℝ, 0 < w → C.state.past.finish = ((linePiece 0 w).map C.state.chart).start := fun w hw => hjn (hl w hw) (N47_3Fin.line_beg w)
      have hfn : ∀ w : ℝ, 0 < w → (C.state.past.join ((linePiece 0 w).map C.state.chart)).finish = C.state.chart (realPt w) := fun w hw => by
        rw [N42_1Fin.finish_join (hjl w hw), (N7_3Fin.map_facts (hl w hw) hfit.geo.cont).2.1, N47_3Fin.line_fin]
      have h6 := N37_4Fin.join_prefix (hjl y hy) (N11_1Rep.prefix_map h4 (hfit.geo.cont.mono (hl y hy)))
      have h7 := N37_4Fin.join_prefix hj (N11_1Rep.prefix_map h5 (hfit.geo.cont.mono hsub))
      have h8 := (ord_of hL hc hq hf h6 (StrongMarkov.prefix_trans h7 hP) ((hfn y hy).trans h2)).2 z hz.le ((hfn x hx).trans h3)
      exact absurd h8 hzq.ne
    rcases lt_or_eq_of_le (le_top : wtime C k i ≤ ⊤) with ht | ht
    · rw [walk_fin ht] at hP hqP
      have hy : 0 ≤ s.sign * wend C k i := wend_nonneg
      have htr := linePiece_trace hy
      refine key _ ?_ (N47_3Fin.line_beg _) ?_ ?_ hP hqP
      · rw [htr]; rintro _ ⟨x, -, rfl⟩; exact N7_3Fin.realPt_mem x
      · intro y h; rw [htr] at h; obtain ⟨x, h1, h2⟩ := h; rw [← realPt_inj h2]; exact h1.1
      · intro y h h0; rw [htr] at h; obtain ⟨x, h1, h2⟩ := h; rw [← realPt_inj h2]; exact N47_3Fin.line_mono h1.1 h1.2
    · rw [walk_top ht] at hP hqP
      have htr := N7_3Fin.alongRay_trace s
      refine key _ (ray_facts s).1 (ray_facts s).2.1 ?_ (fun y _ h0 => N47_3Fin.line_pre h0) hP hqP
      intro y h; rw [htr] at h
      rcases h with h | ⟨x, h1, h2⟩
      · exact absurd h (realPt_ne_pole _)
      · rw [← realPt_inj h2]; exact h1

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde
