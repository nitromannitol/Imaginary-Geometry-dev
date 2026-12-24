import IGBlueprint.Lib.N74_3FinUnq
import IGBlueprint.Lib.N74_3FinTrn
import IGBlueprint.Lib.N53_5FinTrc
import IGBlueprint.Lib.N77_1FinPairMea

/-!
# Node 74.3: the law of one chord in the one lens, and the facts of the critical chord

`one_cont`, `one_eq`: the projection of a chord in a lens. `highUniq`, `highSym`: the two steps from eight on.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N74_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_7Fin (dil exists_walls)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin (nS ng ng_lifts lift_unique incident_nl)
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {a c a' c' : Passage} {l l' : Lens} {K : ℝ}

theorem crl_prob (hK : 4 < K) : IsProbabilityMeasure (crl K) :=
  StageLaw.isProbabilityMeasure_chordal (by linarith) (N3_2.ordered_adj _ _)

theorem crl_half (hK : 4 < K) : ∀ᵐ b ∂crl K, b.trace ⊆ closure half := N3_2.ae_trace (by linarith) (N3_2.ordered_adj _ _)

theorem crl_chd (hK : narrow K) : ∀ᵐ b ∂crl K, Chd b := (N19_1Cor.fill_facts hK.1 (N38_4Fin.critical_filling hK)).mono fun _ h => chd_of_facts h

theorem fr_half {b : Curve} (hb : b.trace ⊆ closure half) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : exchange (b.run t) ∈ closure half :=
  exch_closure (hb ⟨t,ht,rfl⟩)

/-- The projection of a closed lens is continuous. -/
theorem one_maps (H : Str a c) (hl : l.incident a c) : MapsTo l.chart (closure half) (pt '' N29_5Fin.Adm a.pos c.pos) := by
  have h1 : IsClosed (pt '' N29_5Fin.Adm a.pos c.pos) := ((N42_4Fin.isCompact_adm H.la H.lc).image OnePoint.continuous_coe).isClosed
  have h2 : l.room ⊆ pt '' N29_5Fin.Adm a.pos c.pos := by
    rw [←N46_3Fin.packed_adm H.la H.lc]
    obtain ⟨z,-,e⟩ := hl.2.1
    refine fun x hx => .inr (.inr ?_)
    obtain ⟨w,hw,rfl⟩ := hx
    rw [e] at hw
    have := connectedComponentIn_subset _ _ hw
    exact ⟨w,⟨subset_closure this.1,subset_closure this.2⟩,rfl⟩
  exact fun x hx => closure_minimal h2 h1 (hl.1.2.2.2.1.mapsTo hx)

theorem exp_cont (a c : Passage) : ContinuousOn expPacked (pt '' N29_5Fin.Adm a.pos c.pos) := by
  rintro _ ⟨w,hw,rfl⟩
  have h1 : ContinuousWithinAt (fun w : ℂ => expPacked (pt w)) (N29_5Fin.Adm a.pos c.pos) w := (N42_4Fin.expPacked_cont.mono fun w hw => hw.1) w hw
  show Tendsto expPacked (𝓝[pt '' N29_5Fin.Adm a.pos c.pos] (pt w)) _
  rw [show 𝓝[pt '' N29_5Fin.Adm a.pos c.pos] (pt w) = map pt (𝓝[N29_5Fin.Adm a.pos c.pos] w) from
    (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _).symm]
  exact h1

theorem one_eq (H : Str a c) (hl : l.incident a c) {b : Curve} (hb : b.trace ⊆ closure half) :
    one l b = Curve.ofFun fun t => expPacked (l.chart (exchange (b.run t))) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have h1 : ContinuousOn (l.chart ∘ exchange) (closure half) := hl.1.2.2.1.comp N17_2Rev.continuous_exchange.continuousOn fun x hx => exch_closure hx
  exact N17_2Chart.map_map hK ((N42_4Fin.isCompact_adm H.la H.lc).image OnePoint.continuous_coe) hb h1
    (fun x hx => one_maps H hl (exch_closure hx)) (exp_cont a c)

theorem one_contOn (H : Str a c) (hl : l.incident a c) {b : Curve} (hb : b.trace ⊆ closure half) :
    ContinuousOn (fun t => expPacked (l.chart (exchange (b.run t)))) (Icc 0 1) :=
  (exp_cont a c).comp (hl.1.2.2.1.comp (N17_2Rev.continuous_exchange.comp (N17_2Window.continuous_run b)).continuousOn fun t ht => fr_half hb t ht)
    fun t ht => one_maps H hl (fr_half hb t ht)

/-- **Two pairs of lifts** differ by one sheet and changes of time. -/
theorem lifts_move {A C : Curve} (H : Str a c) (H' : Str a' c') (ha : a.lifts A) (hc : c.lifts C) (ha' : a'.lifts A) (hc' : c'.lifts C) :
    ∃ (n : ℤ) (o o' : ℝ ≃o ℝ), a'.pos = deck n ∘ a.pos ∘ o ∧ c'.pos = deck n ∘ c.pos ∘ o' := by
  obtain ⟨n,o,ea⟩ := lift_unique ha ha'
  obtain ⟨m,o',ec⟩ := lift_unique hc hc'
  obtain rfl := one_sheet H H' ea ec
  exact ⟨n,o,o',ea,ec⟩

/-- The gap of another pair of lifts. -/
theorem gap_move {n : ℤ} {o o' : ℝ ≃o ℝ} (H : Str a c) (ea : a'.pos = deck n ∘ a.pos ∘ o) (ec : c'.pos = deck n ∘ c.pos ∘ o') :
    a'.gapRegion c' = deck n '' a.gapRegion c := by
  have h1 : Shf n ⟨a'.I,a.pos ∘ o,a'.arg,0⟩ a' := ⟨ea,rfl,rfl⟩
  have h2 : Shf n ⟨c'.I,c.pos ∘ o',c'.arg,0⟩ c' := ⟨ec,rfl,rfl⟩
  have h3 : Str ⟨a'.I,a.pos ∘ o,a'.arg,0⟩ ⟨c'.I,c.pos ∘ o',c'.arg,0⟩ := str_time H o o' rfl rfl
  rw [h1.gap h2 h3.la h3.lc]
  exact congrArg _ (gap_time o o' rfl rfl)

/-- **Uniqueness from eight on.** -/
theorem highUniq (hK : 4 < K) {x : DirectedPair} {ν ν' : Measure Curve} (h : High K x ν) (h' : High K x ν') : ν = ν' := by
  obtain ⟨a,c,l,ha,hc,H,hl,hs,hG,-,rfl⟩ := h
  obtain ⟨a',c',l',ha',hc',H',hl',hs',hG',-,rfl⟩ := h'
  obtain ⟨n,o,o',ea,ec⟩ := lifts_move H H' ha hc ha' hc'
  have h1 := lens_move ea ec H hl
  have hd : points (dl l n).dom = points l'.dom := by
    rw [N46_3Fin.dom_full hG' hl',gap_move H ea ec,←N46_3Fin.dom_full hG hl]; rfl
  have h2 := chart_same H' h1 (scaled_dl.2 hs) hl' hs' hd
  refine Measure.map_congr ((crl_half hK).mono fun b hb => ?_)
  show one l b = one l' b
  rw [one_eq H hl hb,one_eq H' hl' hb]
  refine N1_2.ofFun_congr fun t ht => ?_
  rw [←h2 (fr_half hb t ht)]
  exact (N36_2Fin.expPacked_dk n _).symm

/-- The projection of the reversed chord in the turned lens. -/
theorem one_turn {r : ℝ} (hr : 0 < r) (H : Str a c) (hl : l.incident a c) {b : Curve} (hb : b.trace ⊆ closure half)
    (hb' : (fr r b).trace ⊆ closure half) : one (tl r l) (fr r b) = invertedReverse (one l b) := by
  have hc := one_contOn H hl hb
  have h1 : ContinuousOn (fun u => expPacked (l.chart (exchange (b.run (1-u))))) (Icc 0 1) :=
    hc.comp (continuous_const.sub continuous_id).continuousOn fun u hu => flip01 hu
  have hd := inc_tl H hl hr
  have hS := str_turn H
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hF : ContinuousOn (fun t => dilation r (exchange (b.run (1-t)))) (Icc 0 1) :=
    ((N61_1.continuous_dilation hr.ne').comp (N17_2Rev.continuous_exchange.comp
      ((N17_2Window.continuous_run b).comp (continuous_const.sub continuous_id)))).continuousOn
  obtain ⟨χ,h⟩ := N62_7Fin.exists_clocked hF
  have he : ∀ x ∈ closure half, expPacked (nS (l.chart x)) = invert (expPacked (l.chart x)) := fun x hx => by
    obtain ⟨w,hw,e⟩ := one_maps H hl hx
    rw [←e]; exact N77_2Fin.exp_neg hw.1
  rw [one_eq hS hd hb',one_eq H hl hb]
  unfold invertedReverse
  rw [N77_2Fin.rev_fun hc,N62_7Fin.map_ofFun h1 (SphereTopology.continuous_invert.comp_continuousOn h1)]
  refine (N62_7Fin.ofFun_reparam (φ := χ) (one_contOn hS hd hb') h.toClk fun u hu => ?_).symm
  have h2 := h.run u hu
  rw [←fr_fun hr] at h2
  show expPacked ((tl r l).chart (exchange ((fr r b).run (χ u)))) = _
  rw [h2,chart_tl hr,he _ (fr_half hb _ (flip01 hu))]

theorem gap_turn (a c : Passage) : (ng c).gapRegion (ng a) = (Homeomorph.neg ℂ) '' a.gapRegion c := by
  ext z; constructor
  · intro hz
    exact ⟨-z,⟨(N77_2Fin.down_ngl a.pos z).1 hz.2,(N77_2Fin.up_ngl c.pos z).1 hz.1⟩,neg_neg z⟩
  · rintro ⟨w,hw,rfl⟩
    refine ⟨(N77_2Fin.up_ngl c.pos (-w)).2 ?_,(N77_2Fin.down_ngl a.pos (-w)).2 ?_⟩
    · rw [neg_neg]; exact hw.2
    · rw [neg_neg]; exact hw.1

/-- A scale for a turned lens. -/
theorem exists_tl (H : Str a c) (hl : l.incident a c) : ∃ r : ℝ, 0 < r ∧ (tl r l).scaled := by
  have h1 := incident_nl H.la H.lc hl
  have hS := str_turn H
  exact N29_8Prop.exists_scale (exists_walls hS.la hS.lc h1.1 h1.2.2).1

theorem std_of {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) : StdAe P :=
  ⟨Ω,_,inferInstance,id,id,measurable_id,measurable_id,ae_of_all _ fun _ => rfl⟩

/-- **The half turn from eight on.** -/
theorem highSym (hK : 4 < K) (h8 : K ≤ 8) {x : DirectedPair} {ν : Measure Curve} (h : High K x ν) :
    High K (swapReversed x) (ν.map invertedReverse) := by
  have := crl_prob hK
  obtain ⟨a,c,l,ha,hc,H,hl,hs,hG,hm,rfl⟩ := h
  obtain ⟨r,hr,hrs⟩ := exists_tl H hl
  have hf := law_fr hK h8 hr
  have mf := meas_fr hr
  have h1 : ∀ᵐ b ∂crl K, one (tl r l) (fr r b) = invertedReverse (one l b) := by
    have h2 := crl_half hK
    rw [←hf] at h2
    filter_upwards [crl_half hK,ae_of_ae_map mf.aemeasurable h2] with b g1 g2 using one_turn hr H hl g1 g2
  have mi := N77_2Fin.meas_inv
  have h3 : AEMeasurable (fun b => one (tl r l) (fr r b)) (crl K) := (mi.comp_aemeasurable hm).congr (h1.mono fun _ h => h.symm)
  have h4 : AEMeasurable (one (tl r l)) (crl K) := by
    have := N77_1Fin.aem_of_comp (std_of (crl K)) mf.aemeasurable h3
    rwa [hf] at this
  refine ⟨ng c,ng a,tl r l,ng_lifts hc,ng_lifts ha,str_turn H,inc_tl H hl hr,hrs,?_,h4,?_⟩
  · rw [gap_turn]; exact hG.image _ (Homeomorph.neg ℂ).continuous.continuousOn
  · rw [AEMeasurable.map_map_of_aemeasurable mi.aemeasurable hm]
    conv_rhs => rw [←hf]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [hf]; exact h4) mf.aemeasurable]
    exact (Measure.map_congr h1).symm

end IGBlueprint.Lib.N74_3Fin
