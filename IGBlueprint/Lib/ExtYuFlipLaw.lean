import IGBlueprint.Lib.ExtYuFlip
import IGBlueprint.Lib.N5_3FinHold
import IGBlueprint.Lib.N3_2FullBranch

/-!
# The mirror image of a resampling law
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N5_4 IGBlueprint.Lib.N15_3

variable {k b : ℝ} {w v : Word} {s : Side} {c y : Curve} {p : Pocket}

theorem flip_entry (p : Pocket) : (flip p).entry = mirror p.entry := by
  show mirror (p.chart (mirror (pt 0))) = _; rw [mirror_pt_zero]; rfl

theorem flip_exit (p : Pocket) : (flip p).exit = mirror p.exit := by
  show mirror (p.chart (mirror pole)) = _; rw [mirror_pole]; rfl

theorem flip_inverse (hp : p.ofChord c) {x : Sph} (hx : x ∈ closure (onSphere p.dom)) :
    InverseOn (flip p).chart (closure half) (mirror x) = mirror (InverseOn p.chart (closure half) x) := by
  obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec ((N6_6Branch.closed_image hp).symm ▸ hx : x ∈ p.chart '' closure half)
  have h3 : (flip p).chart (mirror (InverseOn p.chart (closure half) x)) = mirror x := by
    show mirror (p.chart (mirror (mirror _))) = _; rw [mirror_mirror, h2]
  rw [← h3]
  have h4 := N14_1.inverseOn_spec (mem_image_of_mem (flip p).chart (mem_mirror_Hbar.2 h1))
  exact (flip_ofChord hp).2.2.2.2.1.2 h4.1 (mem_mirror_Hbar.2 h1) h4.2

theorem flip_branch (hp : p.ofChord c) (hf : p.follows y) : (flip p).branch (mc y) = mc (p.branch y) := by
  unfold Pocket.branch
  rw [flip_entry, flip_exit, mc_between]
  set Z := y.between p.entry p.exit
  have hZ : ∀ t ∈ unitInterval, Z.run t ∈ closure (onSphere p.dom) := fun t ht => hf.2 (mem_image_of_mem _ ht)
  have hc : ContinuousOn (InverseOn p.chart (closure half) ∘ Z.run) unitInterval :=
    (N6_6Branch.inverse_continuous hp).comp (N17_2Window.continuous_run Z).continuousOn hZ
  show Curve.ofFun _ = cmap iso_mirror (Curve.ofFun _)
  rw [← ofFun_comp iso_mirror hc]
  refine N17_2Chart.ofFun_congr fun u => ?_
  show InverseOn (flip p).chart (closure half) ((mc Z).run u) = mirror (InverseOn p.chart (closure half) (Z.run u))
  rw [mc_run, flip_inverse hp (hZ u u.2)]

theorem flip_reads (h : p.readsWord w v b) : (flip p).readsWord w.swap v.swap b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨ordered_swap h1, fun r hr => ?_, fun x hx => ?_⟩
  · show v.swap.cum p.side.opp.opp r = b
    rw [cum_swap, opp_opp]; exact h2 r hr
  · have hx' : -x ∈ p.side.ray := mem_opp_ray.1 hx
    have h4 := h3 _ hx'
    show v.swap.cum p.side.opp |x| = w.swap.cum p.side.opp |(flip p).atReal x|
    rw [cum_swap, cum_swap, opp_opp, ← abs_neg x, h4]
    show w.cum p.side |p.atReal (-x)| = w.cum p.side |(value (mirror (p.chart (mirror (realPt x))))).re|
    rw [value_mirror, nu_re, abs_neg, mirror_realPt]
    rfl

theorem flip_follows (h : p.follows y) : (flip p).follows (mc y) := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [flip_entry, flip_exit]; exact mc_precedes h.1
  · rw [flip_entry, flip_exit, mc_between, mem_mc_trace] at hx
    have h1 := h.2 hx
    rw [mem_mirror_closure] at h1
    have e : onSphere (flip p).dom = mirror ⁻¹' onSphere p.dom := by ext x; exact mem_flip_dom
    rw [e]; exact h1

theorem flip_pasted (h : Pasted c y s) : Pasted (mc c) (mc y) s.opp := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have back : ∀ {q : Pocket}, q.ofChord (mc c) → q.side = s.opp → (flip q).ofChord c ∧ (flip q).side = s := by
    intro q hq hs
    have := flip_ofChord hq
    rw [mc_mc] at this
    exact ⟨this, by show q.side.opp = s; rw [hs, opp_opp]⟩
  refine ⟨mc_halfChord h1, mc_simple h2, fun x hx => ?_, fun q hq hs => ?_, fun q r hq hs hr hs' hqr => ?_, fun x hx => ?_⟩
  · exact (mem_mc_trace y).2 (h3 _ ⟨(mem_mc_trace c).1 hx.1, mem_opp_physical.1 hx.2⟩)
  · have := flip_follows (h4 _ (back hq hs).1 (back hq hs).2)
    rwa [flip_flip] at this
  · have := mc_precedes (h5 _ _ (back hq hs).1 (back hq hs).2 (back hr hs').1 (back hr hs').2 hqr)
    rwa [← flip_entry, ← flip_exit, flip_flip, flip_flip] at this
  · have h7 := h6 ((mem_mc_trace y).1 hx)
    rw [mem_mirror_closure] at h7
    refine closure_mono (fun z hz => ?_) h7
    obtain ⟨q, hq, hz⟩ := mem_iUnion₂.1 (show mirror z ∈ _ from hz)
    refine mem_iUnion₂.2 ⟨flip q, ⟨flip_ofChord hq.1, by show q.side.opp = _; rw [hq.2]⟩, ?_⟩
    rw [flip_entry, flip_exit, mc_between, mem_mc_trace]; exact hz

/-- The mirror as a Borel isomorphism of the curve space. -/
def mcEquiv : Curve ≃ᵐ Curve where
  toFun := mc
  invFun := mc
  left_inv := mc_mc
  right_inv := mc_mc
  measurable_toFun := measurable_cmap iso_mirror
  measurable_invFun := measurable_cmap iso_mirror

/-- **The mirror image of a resampling law is the resampling law of the mirror images.** -/
theorem flip_holder (hk : 0 < k) {P : Measure Curve} (h : HolderLaw k w s b c P) :
    HolderLaw k w.swap s.opp b (mc c) (P.map mc) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hE : MeasurableEmbedding mc := mcEquiv.measurableEmbedding
  have hbranch : ∀ q : Pocket, q.ofChord (mc c) → q.side = s.opp →
      q.branch ∘ mc =ᵐ[P] mc ∘ (flip q).branch := fun q hq hs => by
    have h5 := flip_ofChord hq
    rw [mc_mc] at h5
    have h6 : (flip q).side = s := by show q.side.opp = s; rw [hs, opp_opp]
    filter_upwards [h2] with y hy
    have := flip_branch h5 (hy.2.2.2.1 _ h5 h6)
    rw [flip_flip] at this
    exact this
  refine ⟨(Measure.isProbabilityMeasure_map_iff hE.measurable.aemeasurable).2 h1, ?_, fun q hq hs => ?_, ?_⟩
  · exact hE.ae_map_iff.2 (h2.mono fun y hy => flip_pasted hy)
  · have h5 := flip_ofChord hq
    rw [mc_mc] at h5
    have h6 : (flip q).side = s := by show q.side.opp = s; rw [hs, opp_opp]
    obtain ⟨v, hv, hm, hl⟩ := h3 _ h5 h6
    have h7 := flip_reads hv
    rw [flip_flip] at h7
    refine ⟨v.swap, h7, hE.aemeasurable_map_iff.2 ((hE.measurable.comp_aemeasurable hm).congr (hbranch q hq hs).symm), ?_⟩
    have h8 : AEMeasurable q.branch (P.map mc) :=
      hE.aemeasurable_map_iff.2 ((hE.measurable.comp_aemeasurable hm).congr (hbranch q hq hs).symm)
    rw [AEMeasurable.map_map_of_aemeasurable h8 hE.measurable.aemeasurable, Measure.map_congr (hbranch q hq hs),
      ← AEMeasurable.map_map_of_aemeasurable hE.measurable.aemeasurable hm, hl, chordal_swap hk hv.1]
  · intro n q hq hinj
    have h5 : ∀ i, (flip (q i)).ofChord c ∧ (flip (q i)).side = s := fun i => by
      have h5 := flip_ofChord (hq i).1
      rw [mc_mc] at h5
      exact ⟨h5, by show (q i).side.opp = s; rw [(hq i).2, opp_opp]⟩
    have h6 : Function.Injective (Pocket.dom ∘ fun i => flip (q i)) := fun i j hij => hinj (by
      have e : (flip (q i)).dom = (flip (q j)).dom := hij
      show (q i).dom = (q j).dom
      rw [← flip_flip (q i), ← flip_flip (q j)]
      show TopologicalSpace.Opens.mk _ _ = TopologicalSpace.Opens.mk _ _
      congr 1
      rw [e])
    have h7 := (h4 n (fun i => flip (q i)) h5 h6).comp (fun _ => mc) fun _ => hE.measurable
    have h8 : iIndepFun (fun i => (q i).branch ∘ mc) P :=
      h7.congr fun i => (hbranch (q i) (hq i).1 (hq i).2).symm
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h8 ⊢
    intro S sets hS
    have h9 : ∀ A : Set Curve, P.map mc A = P (mc ⁻¹' A) := fun A => mcEquiv.map_apply A
    have h10 := h8 S hS
    rw [h9, Finset.prod_congr rfl fun i _ => h9 _, preimage_iInter₂]
    exact h10

theorem holderDraw_spec (hk : ordinary k) (hc : N5_3Fin.Good c) (hw : w.legal) (hb : -2 < b)
    {P : Measure Curve} (hP : HolderLaw k w s b c P) : HolderLaw k w s b c (holderDraw k w s b c) ∧ holderDraw k w s b c = P := by
  have h : HolderLaw k w s b c (holderDraw k w s b c) := Classical.epsilon_spec (p := HolderLaw k w s b c) ⟨P, hP⟩
  exact ⟨h, (N5_3Fin.holder_unique hk hc hw hb h).trans (N5_3Fin.holder_unique hk hc hw hb hP).symm⟩

end IGBlueprint.Lib.ExtYu
