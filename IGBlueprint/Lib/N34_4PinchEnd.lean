import IGBlueprint.Lib.N34_4SideLocal
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N29_2B

/-! Node 34.4: two ordered walls of a lens can meet on the closed room only at its two ends.

Piece `pinch_is_end` of `tasks/34.4/RoomMergeRoot.lean`, with the order of the two walls added:
without it the statement is false (the upper wall may cross the lower one and then touch a bank of
the lower wall from below). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Above)

/-- The range of a proper line contains near `q = f s` what another proper line through `q`
does, if the other one stays in it near `q`. -/
theorem range_germ_swap {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {q : ℂ}
    (hqf : q ∈ range f) (hqg : q ∈ range g) {M : Set ℂ} (hM : M ∈ 𝓝 q)
    (h : ∀ w ∈ M, w ∈ range g → w ∈ range f) :
    ∃ V ∈ 𝓝 q, ∀ w ∈ V, w ∈ range f → w ∈ range g := by
  obtain ⟨s0, rfl⟩ := hqf
  obtain ⟨t0, ht0⟩ := hqg
  have hcl : IsClosedEmbedding f := by
    refine .of_continuous_injective_isClosedMap hf.cont hf.inj ?_
    refine (isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, ?_⟩).isClosedMap
    rw [cocompact_eq_atBot_atTop, tendsto_sup, ← Metric.cobounded_eq_cocompact]
    constructor
    · refine tendsto_norm_atTop_iff_cobounded.1 ?_
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_abs_atBot_atTop.comp hf.lo)
      exact Complex.abs_re_le_norm _
    · refine tendsto_norm_atTop_iff_cobounded.1 ?_
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_abs_atTop_atTop.comp hf.hi)
      exact Complex.abs_re_le_norm _
  have hpre : g ⁻¹' M ∈ 𝓝 t0 := hg.cont.continuousAt.preimage_mem_nhds (ht0 ▸ hM)
  obtain ⟨d, hd, hsub⟩ := nhds_basis_Icc_pos t0 |>.mem_iff.1 hpre
  have hmem : ∀ t ∈ Icc (t0-d) (t0+d), g t ∈ range f := fun t ht =>
    h _ (hsub ht) (mem_range_self t)
  set φ : ℝ → ℝ := fun t => Function.invFun f (g t) with hφ
  have hfφ : ∀ t ∈ Icc (t0-d) (t0+d), f (φ t) = g t := fun t ht =>
    Function.invFun_eq (hmem t ht)
  have hφc : ContinuousOn φ (Icc (t0-d) (t0+d)) :=
    hcl.isInducing.continuousOn_iff.2 (hg.cont.continuousOn.congr hfφ)
  have hφi : InjOn φ (Icc (t0-d) (t0+d)) := fun u hu v hv e =>
    hg.inj (by rw [← hfφ u hu, ← hfφ v hv, e])
  have h0 : t0 ∈ Icc (t0-d) (t0+d) := ⟨by linarith, by linarith⟩
  have h1 : t0-d ∈ Icc (t0-d) (t0+d) := ⟨le_rfl, by linarith⟩
  have h2 : t0+d ∈ Icc (t0-d) (t0+d) := ⟨by linarith, le_rfl⟩
  have hs0 : φ t0 = s0 := hf.inj ((hfφ t0 h0).trans ht0)
  have hin : ∃ a b, a < s0 ∧ s0 < b ∧ Ioo a b ⊆ φ '' Icc (t0-d) (t0+d) := by
    rcases hφc.strictMonoOn_of_injOn_Icc' (by linarith) hφi with hm | hm
    · refine ⟨φ (t0-d), φ (t0+d), hs0 ▸ hm h1 h0 (by linarith),
        hs0 ▸ hm h0 h2 (by linarith), ?_⟩
      exact Ioo_subset_Icc_self.trans (intermediate_value_Icc (by linarith) hφc)
    · refine ⟨φ (t0+d), φ (t0-d), hs0 ▸ hm h0 h2 (by linarith),
        hs0 ▸ hm h1 h0 (by linarith), ?_⟩
      exact Ioo_subset_Icc_self.trans (intermediate_value_Icc' (by linarith) hφc)
  obtain ⟨a, b, ha, hb, hab⟩ := hin
  obtain ⟨V, hV, hVe⟩ := hcl.isInducing.isOpen_iff.1 (isOpen_Ioo (a := a) (b := b))
  have hs0V : f s0 ∈ V := by
    change s0 ∈ f ⁻¹' V
    rw [hVe]
    exact ⟨ha, hb⟩
  refine ⟨V, hV.mem_nhds hs0V, ?_⟩
  rintro w hw ⟨s, rfl⟩
  have hs : s ∈ Ioo a b := by
    rw [← hVe]
    exact hw
  obtain ⟨t, ht, e⟩ := hab hs
  exact ⟨t, by rw [← hfφ t ht, e]⟩

/-- Let `U` lie between a side `S` of `f` and a side `T` of `g`, with `g` in the closure of `S`.
Then `q` cannot be on both lines and in the closure of `U` if near `q` the frontier of `U` is in
`f`. -/
theorem no_touch {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {S S' T T' U : Set ℂ}
    (hS : SidePair f S S') (hT : SidePair g T T') (hST : S' ⊆ T) (hgS : range g ⊆ closure S)
    (hU : IsOpen U) (hUS : U ⊆ S) (hUT : U ⊆ T) {q : ℂ} (hqU : q ∈ closure U)
    (hqf : q ∈ range f) (hqg : q ∈ range g) {N : Set ℂ} (hN : N ∈ 𝓝 q)
    (hfr : ∀ w ∈ N, w ∈ closure U → w ∉ U → w ∈ range f) : False := by
  obtain ⟨hSo, -, -, hScov⟩ := hS.props hf
  obtain ⟨-, hT'o, hTd, hTcov⟩ := hT.props hg
  have hSf : ∀ w ∈ S, w ∉ range f := fun w hw h => by
    have : w ∈ S ∪ S' := Or.inl hw
    rw [hScov] at this
    exact this h
  obtain ⟨t, ht⟩ := hqf
  obtain ⟨M, hM, C, hC, hSM, hCS⟩ := side_locally hf hS t (B := N) (ht ▸ hN)
  rw [ht] at hM
  obtain ⟨u, huM, huU⟩ := mem_closure_iff_nhds.1 hqU M hM
  have huC : u ∈ C := hSM ⟨hUS huU, huM⟩
  have hCU : C ⊆ U := by
    refine hC.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun w hw => ?_) ⟨u, huC, huU⟩
    by_cases hwU : w ∈ U
    · exact Or.inl hwU
    refine Or.inr fun hwc => ?_
    exact hSf w (hCS hw).1 (hfr w (hCS hw).2 hwc hwU)
  have hSU : S ∩ M ⊆ U := hSM.trans hCU
  have hgf : ∀ w ∈ interior M ∩ interior N, w ∈ range g → w ∈ range f := by
    intro w hw hwg
    have hwc : w ∈ closure U := by
      have h1 : w ∈ closure (interior M ∩ S) :=
        isOpen_interior.inter_closure ⟨hw.1, hgS hwg⟩
      exact closure_mono (fun v hv => hSU ⟨hv.2, interior_subset hv.1⟩) h1
    refine hfr w (interior_subset hw.2) hwc fun hwU => ?_
    have : w ∈ T ∪ T' := Or.inl (hUT hwU)
    rw [hTcov] at this
    exact this hwg
  have hint : interior M ∩ interior N ∈ 𝓝 q :=
    inter_mem (interior_mem_nhds.2 hM) (interior_mem_nhds.2 hN)
  obtain ⟨V, hV, hfg⟩ := range_germ_swap hf hg ⟨t, ht⟩ hqg hint hgf
  have hqT' : q ∈ closure T' := by
    have h1 := hg.subset_closure_sides hqg
    rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact h1.2
    · exact h1.1
  obtain ⟨w, ⟨hwV, hwM⟩, hwT'⟩ := mem_closure_iff_nhds.1 hqT' (V ∩ M) (inter_mem hV hM)
  have hwT : w ∈ T → False := fun h => hTd.le_bot ⟨h, hwT'⟩
  have hwg : w ∉ range g := fun h => by
    have : w ∈ T ∪ T' := Or.inr hwT'
    rw [hTcov] at this
    exact this h
  by_cases hwf : w ∈ range f
  · exact hwg (hfg w hwV hwf)
  have : w ∈ S ∪ S' := by
    rw [hScov]
    exact hwf
  rcases this with h | h
  · exact hwT (hUT (hSU ⟨h, hwM⟩))
  · exact hwT (hST h)

/-- A wall segment of a lens stays on the compactified line. -/
theorem between_openTrace_subset {a : Passage} (ha : N34_3.ProperLine a) {x y : Sph}
    (hp : a.packedLine.precedes x y) {w : ℂ}
    (hw : packed w ∈ (a.packedLine.between x y).openTrace) : w ∈ range a.pos := by
  have h0 : ∀ A : Set Sph, 0 ≤ a.packedLine.firstTime A := fun A =>
    le_csInf (insert_nonempty _ _) fun t ht => by
      rcases ht with rfl | ht
      · exact zero_le_one
      · exact ht.1.1
  have h1 : ∀ A : Set Sph, a.packedLine.firstTime A ≤ 1 := fun A =>
    csInf_le ⟨0, fun t ht => by
      rcases ht with rfl | ht
      · exact zero_le_one
      · exact ht.1.1⟩ (mem_insert _ _)
  have h2 : packed w ∈ a.packedLine.trace :=
    N30_1Subparts.trace_part_subset (h0 _) hp.2.2 (h1 _) (image_mono Ioo_subset_Icc_self hw)
  rw [N34_3.packedLine_eq ha, N15_3G1Cut.trace_ofRaw] at h2
  obtain ⟨t, ht⟩ := h2
  rw [N34_3.lineRaw_apply] at ht
  have hm : ∀ s : ℝ, |s| = 1 → packed w ≠ pt s := fun s hs => N34_3.packed_ne_pt w hs
  have htI : (t : ℝ) ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne t.2.1 fun e => ?_, lt_of_le_of_ne t.2.2 fun e => ?_⟩
    · rw [← e, N34_3.lineFun_zero] at ht
      exact hm (-1) (by norm_num) (by rw [← ht, Complex.ofReal_neg, Complex.ofReal_one])
    · rw [e, N34_3.lineFun_one] at ht
      exact hm 1 (by norm_num) (by rw [← ht, Complex.ofReal_one])
  rw [N34_3.lineFun_mid a htI] at ht
  exact ⟨_, N34_3.packed_injective ht⟩

/-- A common point of the two ordered walls in the closed room is its entry or its exit. -/
theorem pinch_is_end (m : Lens) (a b : Passage) (ha : a.line) (hb : b.line) (hinc : m.incident a b)
    (hab : Above a.pos b.pos)
    (q : ℂ) (hq : q ∈ closure (points m.dom)) (hqa : q ∈ range a.pos) (hqb : q ∈ range b.pos) :
    packed q = m.entry ∨ packed q = m.exit := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hv, ⟨z0, -, hU⟩, hwalls⟩ := hinc
  have hA : ProperLine a.pos := ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩
  have hB : ProperLine b.pos := ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
  have hA' : N34_3.ProperLine a := ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩
  have hB' : N34_3.ProperLine b := ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
  have hUsub : points m.dom ⊆ upSet a.pos ∩ downSet b.pos := by
    rw [hU]
    exact connectedComponentIn_subset _ _
  have hUo : IsOpen (points m.dom) := m.dom.2
  have hbij := hv.2.2.2.1
  have hcont := hv.2.2.1
  have hroom : ∀ w ∈ closure (points m.dom), ∃ y ∈ closure half, m.chart y = packed w := by
    intro w hw
    exact hbij.surjOn (image_closure_subset_closure_image N34_3.continuous_packed
      (mem_image_of_mem packed hw))
  have hcases : ∀ y ∈ closure half, y ∉ half → y = pole ∨ ∃ s : ℝ, y = pt s := by
    intro y hy hyH
    have hlow : IsOpen (pt '' {v : ℂ | v.im < 0}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
    have hsub : closure half ⊆ (pt '' {v : ℂ | v.im < 0})ᶜ := by
      refine closure_minimal ?_ hlow.isClosed_compl
      rintro _ ⟨v, hv', rfl⟩ ⟨v', hv'', e⟩
      have h1 : 0 < v.im := hv'
      have h2 : v'.im < 0 := hv''
      rw [OnePoint.coe_injective e] at h2
      linarith
    induction y using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe v =>
      have h1 : 0 ≤ v.im := not_lt.1 fun h => hsub hy ⟨v, h, rfl⟩
      have h2 : v.im ≤ 0 := not_lt.1 fun h => hyH ⟨v, h, rfl⟩
      refine Or.inr ⟨v.re, ?_⟩
      change pt v = pt (v.re : ℂ)
      rw [show (v.re : ℂ) = v from Complex.ext rfl (by simp [le_antisymm h2 h1])]
  have hqU : q ∉ points m.dom := fun h => by
    obtain ⟨-, -, -, hcov, -⟩ := hA.sides
    have : q ∈ upSet a.pos ∪ downSet a.pos := Or.inl (hUsub h).1
    rw [hcov] at this
    exact this hqa
  have hnotH : ∀ y, ∀ w ∉ points m.dom, m.chart y = packed w → y ∉ half := by
    intro y w hw e hy
    obtain ⟨v, hvU, hve⟩ := hv.2.1 hy
    exact hw (N34_3.packed_injective (hve.trans e) ▸ hvU)
  obtain ⟨y0, hy0, hy0q⟩ := hroom q hq
  obtain rfl | ⟨r, rfl⟩ := hcases y0 hy0 (hnotH y0 q hqU hy0q)
  · exact hne.2 hy0q.symm
  have hr : r ≠ 0 := by
    rintro rfl
    exact hne.1 (by rw [← hy0q]; rfl)
  have hray : ∃ s s' : Side, r ∈ s.ray ∧ (∀ v : ℝ, v ≠ 0 → v ∈ s.ray ∨ v ∈ s'.ray) ∧
      s'.sign * r < 0 ∧ (∀ v ∈ s'.ray, 0 < s'.sign * v) ∧
      ((s = .right ∧ s' = .left) ∨ (s = .left ∧ s' = .right)) := by
    rcases lt_or_gt_of_ne hr with h | h
    · refine ⟨.left, .right, ?_, fun v hv0 => ?_, ?_, fun v hv' => hv', Or.inr ⟨rfl, rfl⟩⟩
      · change 0 < (-1 : ℝ) * r
        linarith
      · rcases lt_or_gt_of_ne hv0 with h' | h'
        · exact Or.inl (show 0 < (-1 : ℝ) * v by linarith)
        · exact Or.inr (show 0 < (1 : ℝ) * v by linarith)
      · change (1 : ℝ) * r < 0
        linarith
    · refine ⟨.right, .left, ?_, fun v hv0 => ?_, ?_, fun v hv' => hv', Or.inl ⟨rfl, rfl⟩⟩
      · change 0 < (1 : ℝ) * r
        linarith
      · rcases lt_or_gt_of_ne hv0 with h' | h'
        · exact Or.inr (show 0 < (-1 : ℝ) * v by linarith)
        · exact Or.inl (show 0 < (1 : ℝ) * v by linarith)
      · change (-1 : ℝ) * r < 0
        linarith
  obtain ⟨s, s', hrs, hsplit, hsr, hs', hside⟩ := hray
  set E : Set Sph := closure (s'.physicalRay) with hE
  have hrayH : ∀ t : Side, closure t.physicalRay ⊆ closure half := by
    intro t
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨v, -, rfl⟩
    have h1 : (v : ℂ) ∈ closure QuantumZipper.H := by
      rw [show QuantumZipper.H = {u : ℂ | 0 < u.im} from rfl, Complex.closure_setOfPred_lt_im]
      simp
    exact image_closure_subset_closure_image N34_3.continuous_pt (mem_image_of_mem pt h1)
  have hrE : pt r ∉ E := by
    have hO : IsOpen (pt '' {v : ℂ | 0 < s'.sign * -v.re}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const
        (continuous_const.mul Complex.continuous_re.neg))
    intro h
    obtain ⟨y, ⟨v, hv1, rfl⟩, ⟨u, hu, e⟩⟩ := mem_closure_iff.1 h _ hO
      ⟨(r : ℂ), by simpa using hsr, rfl⟩
    have h2 := hs' u hu
    replace hv1 : 0 < s'.sign * -v.re := hv1
    rw [← show (u : ℂ) = v from OnePoint.coe_injective e, Complex.ofReal_re] at hv1
    linarith
  set K : Set Sph := m.chart '' E ∪ {m.entry, m.exit} with hK
  have hKc : IsClosed K := by
    refine IsClosed.union ?_ (toFinite _).isClosed
    exact (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono (hrayH s'))).isClosed
  set N : Set ℂ := packed ⁻¹' Kᶜ with hN
  have hqN : q ∈ N := by
    rintro (⟨y, hy, e⟩ | h)
    · exact hrE (hbij.injOn (hrayH s' hy) hy0 (e.trans hy0q.symm) ▸ hy)
    · exact h.elim hne.1 hne.2
  have hNn : N ∈ 𝓝 q := (hKc.isOpen_compl.preimage N34_3.continuous_packed).mem_nhds hqN
  have hfr : ∀ w ∈ N, w ∈ closure (points m.dom) → w ∉ points m.dom →
      packed w ∈ bank m.chart s := by
    intro w hwN hw hwU
    obtain ⟨y, hy, hyw⟩ := hroom w hw
    obtain rfl | ⟨v, rfl⟩ := hcases y hy (hnotH y w hwU hyw)
    · exact absurd (Or.inr (Or.inr (by rw [← hyw]; rfl))) hwN
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hwN (Or.inr (Or.inl (by rw [← hyw]; rfl)))
    rcases hsplit v hv0 with h | h
    · exact ⟨pt v, ⟨v, h, rfl⟩, hyw⟩
    · exact absurd (Or.inl ⟨pt v, subset_closure ⟨v, h, rfl⟩, hyw⟩) hwN
  rcases hside with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · have hfr' : ∀ w ∈ N, w ∈ closure (points m.dom) → w ∉ points m.dom → w ∈ range a.pos := by
      intro w h1 h2 h3
      have h4 := hfr w h1 h2 h3
      rw [← hwalls.2.2.1] at h4
      exact between_openTrace_subset hA' hwalls.1 h4
    exact no_touch hA hB (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (N29_1.Above.down_subset hA hB hab) hab hUo (fun w hw => (hUsub hw).1)
      (fun w hw => (hUsub hw).2) hq hqa hqb hNn hfr'
  · have hfr' : ∀ w ∈ N, w ∈ closure (points m.dom) → w ∉ points m.dom → w ∈ range b.pos := by
      intro w h1 h2 h3
      have h4 := hfr w h1 h2 h3
      rw [← hwalls.2.2.2] at h4
      exact between_openTrace_subset hB' hwalls.2.1 h4
    exact no_touch hB hA (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (N29_1.Above.up_subset hA hB hab) (N29_1.Above.dual hA hB hab) hUo
      (fun w hw => (hUsub hw).2) (fun w hw => (hUsub hw).1) hq hqb hqa hNn hfr'

end IGBlueprint.Lib.N34_4

end
