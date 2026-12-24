import IGBlueprint.Lib.N14_4FinExPsh
import IGBlueprint.Lib.N14_1FinTrcKer
import IGBlueprint.Lib.N7_4FinY2
import IGBlueprint.Lib.N9_4FinStep
import IGBlueprint.Lib.N15_3Ins

/-!
# Node 14.4: measurability of the kernels and of the order

`exists_right_kernel`: the law of the last path is a Markov kernel in its left neighbour. `measurableSet_ordered`: the ordered
pairs are a Borel set. `inner_aem`: the law of an inner path is measurable in its two neighbours, along ordered triples.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinEx
open IGBlueprint IGBlueprint.Lib.N14_4 IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem)
open IGBlueprint.Lib.N14_4FinPr hiding rd

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {w : Word} {a b c x : Curve} {f g : SphereMap}

/-! ### The right kernel -/

theorem shoreR_prob (hk : ordinary k) (hw : w.legal) (hc : Lft c) :
    IsProbabilityMeasure (shoreLaw k w c (alongRay .right) false true) := by
  have B := btw_right hc
  have hv := (legal_right_rechart hw (B.emb.strip B.zero) (B.right.trans (ray_open_trace .right))).1
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  exact (Measure.isProbabilityMeasure_map_iff (N14_1.aemeasurable_map_chordal hk.1 hv.1 B.emb.cont)).2 this

/-- **Part (a).** -/
theorem exists_right_kernel (hk : ordinary k) (hw : w.legal) : ∃ κ : Kernel Curve Curve, IsMarkovKernel κ ∧
    ∀ c, Lft c → κ c = shoreLaw k w c (alongRay .right) false true := by
  classical
  obtain ⟨⟨κ, -, h⟩, -⟩ := N14_1FinTrc.kern hk hw
  refine ⟨Kernel.piecewise measurableSet_lft κ (Kernel.const _ (Measure.dirac default)), ⟨fun x => ?_⟩, fun c hc => ?_⟩
  · by_cases hx : Lft x
    · rw [Kernel.piecewise_apply, ite_eq_left (show x ∈ {x | Lft x} from hx), h x hx]
      exact shoreR_prob hk hw hx
    · rw [Kernel.piecewise_apply, ite_eq_right (show ¬ x ∈ {x | Lft x} from hx), Kernel.const_apply]
      infer_instance
  · rw [Kernel.piecewise_apply, ite_eq_left (show c ∈ {x | Lft x} from hc)]
    exact h c hc

/-! ### The order is Borel -/

theorem bank_dil (f : SphereMap) (s : Side) {r : ℝ} (hr : 0 < r) : bank (f ∘ dilation r) s = bank f s := by
  have h : dilation r '' s.physicalRay = s.physicalRay := by
    ext p
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨r * y, ?_, (N61_1.dilation_realPt r y).symm⟩
      show 0 < s.sign * (r * y)
      rw [show s.sign * (r * y) = r * (s.sign * y) by ring]; exact mul_pos hr hy
    · rintro ⟨y, hy, rfl⟩
      refine ⟨realPt (r⁻¹ * y), ⟨r⁻¹ * y, ?_, rfl⟩, ?_⟩
      · show 0 < s.sign * (r⁻¹ * y)
        rw [show s.sign * (r⁻¹ * y) = r⁻¹ * (s.sign * y) by ring]; exact mul_pos (inv_pos.2 hr) hy
      · rw [N61_1.dilation_realPt, mul_inv_cancel_left₀ hr.ne']
  unfold bank; rw [image_comp, h]

theorem btw_dil {L R : Curve} (B : Btw L R f) {r : ℝ} (hr : 0 < r) (he : EqOn g (f ∘ dilation r) (closure half)) : Btw L R g := by
  have h0 : pt 0 ∈ closure half := N7_3Fin.realPt_zero ▸ realPt_mem 0
  have hb : ∀ s, bank g s = bank f s := fun s => by
    rw [← bank_dil f s hr]
    refine image_congr fun p hp => he ?_
    obtain ⟨y, -, rfl⟩ := hp
    exact realPt_mem y
  refine ⟨N8_1Fin.emb_congr (B.emb.comp (N7_4Fin.emb_dil hr)) he, ?_, (hb _).trans B.left, (hb _).trans B.right⟩
  rw [he h0, Function.comp_apply, ← N7_3Fin.realPt_zero, N61_1.dilation_realPt, mul_zero, N7_3Fin.realPt_zero, B.zero]

/-- The Borel chart right of a left curve. -/
def wc (c : Curve) : SphereMap := N3_2.fillChart (N3_2.wallChart .right c)

theorem btw_wc (hc : Lft c) : Btw c (alongRay .right) (wc c) := by
  obtain ⟨r, hr, he⟩ := N14_1FinTrc.chart_eq (cfg_right hc)
  refine btw_dil (btw_right hc) (inv_pos.2 hr) fun p hp => ?_
  have h5 := congrFun (N61_1.dil_inv_comp (inv_ne_zero hr.ne')) p
  rw [inv_inv] at h5
  rw [Function.comp_apply, he (N15_6P.dil_closure (inv_pos.2 hr) hp), Function.comp_apply,
    show dilation r (dilation r⁻¹ p) = p from h5]
  rfl

/-- Reading back in any chart right of `c`. -/
theorem pull_btw (B : Btw c (alongRay .right) f) (h : OrderedPair c b) : Pull f b (N14_4FinPr.rd f b) ∧ Rgt (N14_4FinPr.rd f b) := by
  have hsub : rgt c '' closure half ⊆ f '' closure half := by
    obtain ⟨r, hr, he⟩ := N13_1Fin.btw_unique (btw_right (lft_of h)) B
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, (N7_3Fin.Emb.aff hr 0).maps hp, (he hp).symm⟩
  have P := pull_of B.emb B.zero h.1.2.1 h.1.2.2.2.1 ((right_sub h).trans hsub)
  refine ⟨P, P.chord, P.simple, disjoint_left.2 fun p hp hr => ?_⟩
  have h1 : f p ∈ b.openTrace := by rw [← P.opn]; exact ⟨p, hp, rfl⟩
  have h2 : f p ∈ c.openTrace := by rw [← B.left]; exact ⟨p, hr, rfl⟩
  exact disjoint_left.1 h.2.1 h2 h1

theorem measurableSet_ordered : MeasurableSet {z : Curve × Curve | OrderedPair z.1 z.2} := by
  let T : Curve × Curve → Curve × Curve := fun z => (z.1, N8_1Fin.imgB (N3_2.wallChart .right z.1, z.2))
  have hT : Measurable T := measurable_fst.prodMk (N8_1Fin.measurable_imgB.comp
    (((N3_2.measurable_wallChart .right).comp measurable_fst).prodMk measurable_snd))
  have hS : MeasurableSet {z : Curve × Curve | Lft z.1 ∧ Rgt z.2} :=
    (measurableSet_lft.preimage measurable_fst).inter (measurableSet_rgt.preimage measurable_snd)
  have hTe : ∀ z : Curve × Curve, Rgt z.2 → T z = (z.1, z.2.map (wc z.1)) := fun z hz => by
    show (_, N8_1Fin.imgB _) = _
    unfold N8_1Fin.imgB
    rw [ite_eq_left (show z.2.trace ⊆ closure half from hz.chord.2.2)]; rfl
  have hi : InjOn T {z : Curve × Curve | Lft z.1 ∧ Rgt z.2} := by
    rintro ⟨c, x⟩ ⟨hc, hx⟩ ⟨c', y⟩ ⟨-, hy⟩ h
    rw [hTe _ hx, hTe _ hy] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change c = c' at h1
    subst h1
    have B := btw_wc hc
    refine Prod.ext rfl ?_
    show x = y
    exact (push_pull B.emb B.zero hx.chord hx.simple).2.2.2.2.symm.trans
      ((congrArg (N14_4FinPr.rd (wc c)) h2).trans (push_pull B.emb B.zero hy.chord hy.simple).2.2.2.2)
  have e : {z : Curve × Curve | OrderedPair z.1 z.2} = T '' {z : Curve × Curve | Lft z.1 ∧ Rgt z.2} := by
    ext ⟨c, b⟩
    constructor
    · intro h
      obtain ⟨P, hR⟩ := pull_btw (btw_wc (lft_of h)) h
      refine ⟨(c, N14_4FinPr.rd (wc c) b), ⟨lft_of h, hR⟩, ?_⟩
      rw [hTe _ hR]
      exact Prod.ext rfl P.back
    · rintro ⟨⟨c', x⟩, ⟨hc, hx⟩, h⟩
      rw [hTe _ hx] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      change c' = c at h1
      subst h1
      change x.map (wc c') = b at h2
      rw [← h2]
      exact push_one hc (btw_wc hc) hx
  rw [e]
  exact hS.image_of_measurable_injOn hT hi

/-! ### The inner kernel -/

theorem right_closure (h2 : OrderedPair a b) (ha : Middle a) :
    b.trace ⊆ closure (onSphere (incident a Side.right.sign).dom) := by
  obtain ⟨y, hy, s1, s2, -⟩ := mid_of h2.1
  exact s2.sub.trans (s1.far hy (middle_side1 ha .left))

/-- An ordered triple is a middle path between two shields. -/
theorem gp_of (h1 : OrderedPair c a) (h2 : OrderedPair a b) : (a, (c, b)) ∈ GP := by
  have ha := middle_of h1 h2
  have ho : pt 0 ∉ a.openTrace ∧ pole ∉ a.openTrace :=
    ⟨fun h => (open_ends ha.1 ha.2.1 h).1 rfl, fun h => (open_ends ha.1 ha.2.1 h).2 rfl⟩
  have hd : ∀ {u : Curve}, halfChord u → Disjoint u.openTrace a.openTrace → Disjoint u.trace a.openTrace := fun hu hd =>
    disjoint_left.2 fun p hp hq => by
      rcases trace_split _ hp with h | h | h
      · exact disjoint_left.1 hd h hq
      · rw [h, hu.1] at hq; exact ho.1 hq
      · rw [h, hu.2.1] at hq; exact ho.2 hq
  exact ⟨⟨ha, h1.1.1, h1.1.2.2.1, hd h1.1.1 h1.2.1, left_closure h1 ha⟩,
    ⟨ha, h2.1.2.1, h2.1.2.2.2.1, hd h2.1.2.1 h2.2.1.symm, right_closure h2 ha⟩⟩

theorem inner_eq (hk : 0 < k) (L R : Curve) : shoreLaw k w L R false false = betweenLaw L R (adjLaw k 0 0) := by
  have h : adjLaw k 0 0 = chordal k ⟨[], []⟩ := by
    have h1 := N15_3.chordal_insR hk (w := ⟨[], []⟩) nil_ordered (n := 0) le_rfl (z := 0) le_rfl
      (fun i => i.elim0) (fun i => i.elim0)
    have h2 := N15_3.chordal_insL hk (w := ⟨[], [(0, 0)]⟩) (N15_3.ordered_insR (w := ⟨[], []⟩) nil_ordered (n := 0) le_rfl
      (z := 0) le_rfl (fun i => i.elim0) (fun i => i.elim0)) (n := 0) le_rfl (z := 0) le_rfl
      (fun i => i.elim0) (fun i => i.elim0)
    exact h2.trans h1
  rw [h]; rfl

theorem inner_aem (hk : ordinary k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p c q : Ω → Curve}
    (hp : Measurable p) (hc : Measurable c) (hq : Measurable q)
    (h : ∀ᵐ ω ∂P, OrderedPair (c ω) (p ω) ∧ OrderedPair (p ω) (q ω)) :
    AEMeasurable (fun ω => shoreLaw k w (c ω) (q ω) false false) P := by
  have h0 : (-2 : ℝ) < 0 := by norm_num
  have hprob : IsProbabilityMeasure (adjLaw k 0 0) := StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj _ _)
  have hsub : ∀ᵐ c ∂adjLaw k 0 0, c.trace ⊆ closure half := (N3_2.good_adjacent hk h0 h0).mono fun _ hc => hc.2.2.2
  have hm : Measurable fun ω => (p ω, (c ω, q ω)) := hp.prodMk (hc.prodMk hq)
  have key : AEMeasurable (fun z : Curve × Shields => betweenLaw z.2.1 z.2.2 (adjLaw k 0 0)) (P.map fun ω => (p ω, (c ω, q ω))) := by
    refine aem_of_weak (G := GP) (fun z hz => ?_) (fun _ _ hx ha hl _ hg => ?_)
      ((ae_map_iff hm.aemeasurable measurableSet_gp).2 (h.mono fun ω hω => gp_of hω.1 hω.2))
    · obtain ⟨f, hf, -, -, -, h⟩ := betweenLaw_shields hk hz.1.1 hz.1.2 hz.2.2 0 0 hsub
      rw [h]
      exact (Measure.isProbabilityMeasure_map_iff (N17_2Chart.aemeasurable_map isClosed_closure.isCompact hf.cont hsub)).2 hprob
    · obtain ⟨⟨K, hK⟩, C, hC⟩ := hg
      exact redraw_lim hk h0 h0 ((continuous_fst.tendsto _).comp hl)
        (((continuous_fst.comp continuous_snd).tendsto _).comp hl)
        (((continuous_snd.comp continuous_snd).tendsto _).comp hl) (fun n => (hx n).1.1) ha.1.1
        (fun n => (hx n).1.2) ha.1.2 (fun n => (hx n).2.2) ha.2.2 hK.continuous hC
  exact (key.comp_measurable hm).congr (Eventually.of_forall fun ω => (inner_eq hk.1 _ _).symm)

end IGBlueprint.Lib.N14_4FinEx
