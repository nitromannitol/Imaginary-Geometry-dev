import IGBlueprint.Lib.N77_5FinPrdSlwKey

/-!
# 77.5, `SecondLaw`: the null events for one second path and one lens

`one_lens`: on the event that both tips lie in the lens, the piece of the chord between the tips has, jointly with the retained data, the null events
of the chord without weights in the domain between the head and the tail. This is `key` for almost every value of the other chords (`slice`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd.Slw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch outS Nice Chord measurable_outS)
open Rdg (Ev)

variable {Y : Curve} {ι : Type} {L : ι → Lens} {s t : ℝ}

section Meas

variable {Λ : Maps} {y : Curve → Curve} {W : Curve → Data} {T' : Set Curve} {S : Curve → ℝ × ℝ} {Gc : Curve × Curve → Maps}
  (hy : Measurable y) (hW : Measurable W) (hT' : MeasurableSet T') (hS : Measurable S) (hGc : Measurable Gc)
  {N : Set (Data × Curve)} (hN : MeasurableSet N)
include hy hW hT' hS

theorem ev_meas : MeasurableSet (Ev Λ y W T' S) := hT'.inter ((measurable_id.prodMk hS) (rel_meas Λ hy hW))

include hN in
theorem aa_meas : MeasurableSet {X | AA Λ y W T' S N X} := by
  have m1 : Measurable fun X => (y X).part (S X).1 (S X).2 := part_comp hy (measurable_fst.comp hS) (measurable_snd.comp hS)
  have m2 : Measurable fun X => ((y X).part (S X).1 (S X).2).map (ext Λ) := image_meas.comp (measurable_const.prodMk m1)
  exact (ev_meas hy hW hT' hS).imp ((m1 (Sup.meas_open N17_2Far.isOpen_half)).imp ((hW.prodMk m2) hN))

include hGc

theorem dd_meas : MeasurableSet {X | DD Λ y W T' S Gc X} := by
  have mz : Measurable fun X => hts (y X) (S X).1 (S X).2 := hts_meas hy (measurable_fst.comp hS) (measurable_snd.comp hS)
  exact (ev_meas hy hW hT' hS).imp ((mz.prodMk (hGc.comp mz)) charts_meas)

include hN in
theorem bb_meas {q : ℝ} [IsProbabilityMeasure (chordal q .bare)] : MeasurableSet {X | BB q Λ y W T' S Gc N X} := by
  have mz : Measurable fun X => hts (y X) (S X).1 (S X).2 := hts_meas hy (measurable_fst.comp hS) (measurable_snd.comp hS)
  have m1 : Measurable fun v : Curve × Curve => v.2.map (ext (Gc (hts (y v.1) (S v.1).1 (S v.1).2))) :=
    image_meas.comp (((hGc.comp mz).comp measurable_fst).prodMk measurable_snd)
  have m2 : Measurable fun v : Curve × Curve => (v.2.map (ext (Gc (hts (y v.1) (S v.1).1 (S v.1).2)))).map (ext Λ) :=
    image_meas.comp (measurable_const.prodMk m1)
  have m3 : MeasurableSet {v : Curve × Curve | (W v.1, (v.2.map (ext (Gc (hts (y v.1) (S v.1).1 (S v.1).2)))).map (ext Λ)) ∈ N} :=
    ((hW.comp measurable_fst).prodMk m2) hN
  have m4 : MeasurableSet {X | ∀ᵐ m ∂chordal q .bare, (W X, (m.map (ext (Gc (hts (y X) (S X).1 (S X).2)))).map (ext Λ)) ∈ N} :=
    (measurable_measure_prodMk_left (ν := chordal q .bare) m3.compl) (measurableSet_singleton 0)
  exact (ev_meas hy hW hT' hS).imp (((mz.prodMk (hGc.comp mz)) charts_meas).imp m4)

end Meas

/-- **One lens.** -/
theorem one_lens [Countable ι] {p : PairParameters} (hp : p.good) {μ : Measure Curve} [IsProbabilityMeasure μ] (hc : pairComponents p Y μ)
    (hF : Fam Y L) (hn : ∀ᵐ X ∂μ, Nice X Y) (hR : AEMeasurable (fun X => retainedPair X s t) μ) (hT : NullMeasurableSet {X | singleEnds X s t} μ)
    {N : Set (Data × Curve)} (hN : MeasurableSet N) (i : ι) :
    (∀ᵐ X ∂μ, singleEnds X s t → ∀ a b, Two Y (L i) X s t a b → ∃ g, Dom (hts (ch Y (L i) X) a b) g) ∧
      ((∀ᵐ X ∂μ, singleEnds X s t → ∀ a b, Two Y (L i) X s t a b → ((ch Y (L i) X).part a b).openTrace ⊆ half →
          (retainedPair X s t, ((ch Y (L i) X).part a b).map (lensMap (L i))) ∈ N) ↔
        ∀ᵐ X ∂μ, singleEnds X s t → ∀ a b, Two Y (L i) X s t a b → ∀ g, Dom (hts (ch Y (L i) X) a b) g →
          ∀ᵐ m ∂chordal p.q .bare, (retainedPair X s t, (m.map g).map (lensMap (L i))) ∈ N) := by
  obtain ⟨X₀, hX₀⟩ := hn.exists
  have hll := weights hp
  have hq : p.q ∈ Ioo 0 4 := hp.1
  have hbare : IsProbabilityMeasure (chordal p.q .bare) := StageLaw.isProbabilityMeasure_chordal hq.1 Sup.bare_ok.1
  have hα : IsProbabilityMeasure (chordal p.q p.word) := StageLaw.isProbabilityMeasure_chordal hq.1 (N7_1.legal_adj hll.1 hll.2).1
  have : Nonempty Curve := ⟨Curve.const pole⟩
  have hz : ∀ j, HasLawOn μ (ch Y (L j)) (chordal p.q p.word) := fun j => hc.2.1 _ (hF.inc j)
  let Λ : Maps := res (lensMap (L i)) (lens_cont' hF hX₀ i)
  have hΛ : ∀ x ∈ closure half, ext Λ x = lensMap (L i) x := fun x hx => ext_eq Λ hx
  have mΛ : ∀ m : Curve, m.trace ⊆ closure half → m.map (ext Λ) = m.map (lensMap (L i)) := fun m hm =>
    N17_2Chart.map_congr hm fun x hx => hΛ x hx
  obtain ⟨y, W, T', S, Gc, hy, hW, hT', hS, hGc, hae⟩ := exists_rdg hn hR hT (fun j => (hz j).1) i Λ
  -- a Borel set of full measure
  set G : Set Curve := (toMeasurable μ {X | ¬ Rdg Y L s t i Λ y W T' S Gc X})ᶜ with hG
  have mG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have aG : ∀ᵐ X ∂μ, X ∈ G := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [measure_toMeasurable]; exact ae_iff.1 hae
  have gG : ∀ X ∈ G, Rdg Y L s t i Λ y W T' S Gc X := fun X hX => by
    by_contra h
    exact hX (subset_toMeasurable _ _ h)
  -- independence
  have hind : iIndepFun y μ := by
    refine (N77_5FinFst.iIndep_of_fin fun n k hk => ?_ : iIndepFun (fun j => ch Y (L j)) μ).congr fun j => ?_
    · exact hc.2.2.1 n (fun j => L (k j)) (fun j => hF.inc _) fun a b e => hk (hF.inj e)
    · filter_upwards [hae] with X hX using hX.chd j
  have mr : Measurable fun (X : Curve) (j : {j // j ≠ i}) => y j X := Measurable.of_eval fun j => hy j
  have hlaw : μ.map (y i) = chordal p.q p.word := by
    rw [← (hz i).2]
    exact Measure.map_congr (hae.mono fun X hX => (hX.chd i).symm)
  have hprod : μ.map (fun X => (y i X, fun j : {j // j ≠ i} => y j X)) =
      (chordal p.q p.word).prod (μ.map fun (X : Curve) (j : {j // j ≠ i}) => y j X) := by
    rw [← hlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map (hy i).aemeasurable mr.aemeasurable).1 (N77_5FinFst.indep_rest hy hind i)
  have : IsProbabilityMeasure (μ.map fun (X : Curve) (j : {j // j ≠ i}) => y j X) :=
    (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).2 inferInstance
  have hinj : InjOn (fun X => (y i X, fun j : {j // j ≠ i} => y j X)) G := by
    intro X hX X' hX' e
    refine chords_eq hF (gG X hX).nice (gG X' hX').nice fun j => ?_
    rw [(gG X hX).chd, (gG X' hX').chd]
    by_cases hj : j = i
    · subst hj; exact (congrArg Prod.fst e).symm
    · exact (congrFun (congrArg Prod.snd e) ⟨j, hj⟩).symm
  obtain ⟨Γ, H, hΓ, hH, hHp, hHa, hA⟩ := slice (hy i) mr hprod mG aG hinj
  have hk := fun R (hR : ∀ᵐ T ∂chordal p.q p.word, (T, R) ∈ H) => key hq hll.1 hll.2 hF hΛ (hy i) hW hT' hS (Gc := Gc) hN
    (Γ := fun T => Γ (T, R)) (hΓ.comp (measurable_id.prodMk measurable_const)) (H := {T | (T, R) ∈ H})
    ((measurable_id.prodMk measurable_const) hH) (fun T hT => gG _ (hHp _ hT).1) (fun T hT => (hHp _ hT).2.1)
    (fun T hT T₁ hT₁ j hj => (congrFun (hHp _ hT).2.2 ⟨j, hj⟩).trans (congrFun (hHp _ hT₁).2.2 ⟨j, hj⟩).symm) hR
  have hD : ∀ᵐ X ∂μ, DD Λ (y i) W T' S Gc X :=
    (hA _ (dd_meas (hy i) hW hT' hS hGc)).2 (hHa.mono fun R hR => (hk R hR).1)
  have hAB : (∀ᵐ X ∂μ, AA Λ (y i) W T' S N X) ↔ ∀ᵐ X ∂μ, BB p.q Λ (y i) W T' S Gc N X := by
    rw [hA _ (aa_meas (hy i) hW hT' hS hN), hA _ (bb_meas (hy i) hW hT' hS hGc hN)]
    exact eventually_congr (hHa.mono fun R hR => (hk R hR).2)
  refine ⟨?_, ?_⟩
  · filter_upwards [hD, hae] with X h1 h2 hs a b T
    obtain ⟨h3, rfl, rfl⟩ := h2.two_ev hF hΛ hs T
    rw [h2.chd]
    exact ⟨_, charts_dom (h1 h3)⟩
  have e1 : ∀ᵐ X ∂μ, AA Λ (y i) W T' S N X ↔ (singleEnds X s t → ∀ a b, Two Y (L i) X s t a b → ((ch Y (L i) X).part a b).openTrace ⊆ half →
      (retainedPair X s t, ((ch Y (L i) X).part a b).map (lensMap (L i))) ∈ N) := by
    filter_upwards [hae] with X h2
    have hch := chord_of hF h2.nice i
    have hcl : ∀ {a b : ℝ}, Two Y (L i) X s t a b → ((ch Y (L i) X).part a b).trace ⊆ closure half := fun T => by
      rw [N15_1.trace_part _ T.one.1.1.le T.lt.le T.two.1.2.le]
      rintro _ ⟨u, hu, rfl⟩
      exact hch.2.2.2 ⟨u, ⟨T.one.1.1.le.trans hu.1, hu.2.trans T.two.1.2.le⟩, rfl⟩
    constructor
    · intro h hs a b T ho
      obtain ⟨h3, rfl, rfl⟩ := h2.two_ev hF hΛ hs T
      rw [← mΛ _ (hcl T), h2.ret]
      rw [h2.chd] at ho ⊢
      exact h h3 ho
    · intro h hE ho
      obtain ⟨hs, T⟩ := h2.ev_two hΛ hE
      have := h hs _ _ T (by rw [h2.chd]; exact ho)
      rw [← mΛ _ (hcl T), h2.ret, h2.chd] at this
      exact this
  have e2 : ∀ᵐ X ∂μ, BB p.q Λ (y i) W T' S Gc N X ↔ (singleEnds X s t → ∀ a b, Two Y (L i) X s t a b → ∀ g, Dom (hts (ch Y (L i) X) a b) g →
      ∀ᵐ m ∂chordal p.q .bare, (retainedPair X s t, (m.map g).map (lensMap (L i))) ∈ N) := by
    have hmid := N13_1Fin.bare_mid (k := p.q) ⟨hq.1, hq.2.le⟩
    have hN2 : ∀ w, MeasurableSet {c : Curve | (w, c.map (ext Λ)) ∈ N} := fun w =>
      (measurable_const.prodMk (image_meas.comp (measurable_const.prodMk measurable_id))) hN
    have hgm : ∀ {z : Curve × Curve} {g : SphereMap}, Dom z g → ∀ w, (∀ᵐ m ∂chordal p.q .bare, (w, (m.map g).map (ext Λ)) ∈ N) ↔
        ∀ᵐ m ∂chordal p.q .bare, (w, (m.map g).map (lensMap (L i))) ∈ N := fun {z g} hg w => by
      refine eventually_congr (hmid.mono fun m hm => ?_)
      rw [mΛ _ (by rw [(N7_3Fin.map_facts hm.1.2.2 hg.fine.cont).2.2]; exact image_subset_iff.2 fun x hx => hg.fine.maps (hm.1.2.2 hx))]
    filter_upwards [hae, hD] with X h2 h1
    constructor
    · intro h hs a b T g hg
      obtain ⟨h3, rfl, rfl⟩ := h2.two_ev hF hΛ hs T
      have hz := hts_tips hF h2.nice T
      rw [h2.chd] at hg hz
      rw [← hgm hg, h2.ret]
      exact (Dom.ae hq.1 hz (charts_dom (h1 h3)) hg (hN2 _)).1 (h h3 (h1 h3))
    · intro h hE hch'
      obtain ⟨hs, T⟩ := h2.ev_two hΛ hE
      have := h hs _ _ T _ (by rw [h2.chd]; exact charts_dom hch')
      rw [← hgm (charts_dom hch'), h2.ret] at this
      exact this
  exact (eventually_congr (e1.mono fun X h => h.symm)).trans (hAB.trans (eventually_congr e2))

end IGBlueprint.Lib.N77_5FinPrd.Slw
