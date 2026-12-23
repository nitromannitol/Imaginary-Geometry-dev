import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.N79_1DkfNstA
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr18
import IGBlueprint.Lib.N79_1Dkr22

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 21416 to 21833. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_P31_rayAnalytic

section Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N20_0
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped NNReal Real
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

namespace IGBlueprint.PieceRay

/-! ### Borel sets of codes -/
section Codes
variable {Q K : Type} [TopologicalSpace K]

noncomputable def gq (π0 : Q × ℂ → K) (q : Q) (G : C(K, Sph)) (x : ℂ) : Sph := G (π0 (q, x))

def Code (π0 : Q × ℂ → K) (V Cl : Set (Q × ℂ)) (O : Set (Q × Sph)) : Set (Q × C(K, Sph)) :=
  {p | (∀ x, (p.1, x) ∈ V → (p.1, gq π0 p.1 p.2 x) ∈ O) ∧
    (∀ x, (p.1, x) ∈ Cl → (p.1, x) ∉ V → (p.1, gq π0 p.1 p.2 x) ∉ O) ∧
    InjOn (gq π0 p.1 p.2) {x | (p.1, x) ∈ V} ∧
    CauchyCond (gq π0 p.1 p.2) {x | (p.1, x) ∈ V}}

theorem meas_circ {α : Type*} [MeasurableSpace α] (c : ℂ) (r : ℝ) (f : α → ℂ → ℂ)
    (hf : Measurable (fun p : α × ℝ => f p.1 (circleMap c r p.2))) :
    Measurable (fun a => ∮ z in C(c, r), f a z) := by
  simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * π)))
    (f := fun p : α × ℝ => deriv (circleMap c r) p.2 • f p.1 (circleMap c r p.2)) ?_).measurable
  exact ((((measurable_deriv (circleMap c r)).comp measurable_snd).smul hf)).stronglyMeasurable
variable [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
  [MetrizableSpace Q] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem meas_code {π0 : Q × ℂ → K} {V Cl : Set (Q × ℂ)} {O : Set (Q × Sph)} {W : Set (Q × ℂ)}
    (hW : IsOpen W) (hπ : ContinuousOn π0 W) (hπm : Measurable π0) (hV : IsOpen V)
    (hCl : IsClosed Cl) (hVW : V ⊆ W) (hClW : Cl ⊆ W) (hO : IsOpen O) :
    MeasurableSet (Code π0 V Cl O) := by
  have hg : ContinuousOn (fun r : (Q × C(K, Sph)) × ℂ => gq π0 r.1.1 r.1.2 r.2)
      {r | (r.1.1, r.2) ∈ W} := by
    have h1 : ContinuousOn (fun r : (Q × C(K, Sph)) × ℂ => π0 (r.1.1, r.2))
        {r | (r.1.1, r.2) ∈ W} :=
      hπ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun r hr => hr
    exact continuous_eval.comp_continuousOn
      ((continuous_snd.comp continuous_fst).continuousOn.prodMk h1)
  have hWo : IsOpen {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ W} :=
    hW.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hAo : IsOpen {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ W ∧
      (r.1.1, gq π0 r.1.1 r.1.2 r.2) ∈ O} :=
    ((continuous_fst.comp continuous_fst).continuousOn.prodMk hg).isOpen_inter_preimage hWo hO
  have hVo : IsOpen {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ V} :=
    hV.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hClc : IsClosed {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ Cl} :=
    hCl.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h1 : MeasurableSet {p : Q × C(K, Sph) |
      ∀ x, (p.1, x) ∈ V → (p.1, gq π0 p.1 p.2 x) ∈ O} := by
    have := (meas_fst_diff' hVo hAo).compl
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, not_exists, not_and]
    constructor
    · rintro h ⟨p', x⟩ ⟨hx, hn⟩ rfl
      exact hn (hVW hx) (h x hx)
    · intro h x hx
      by_contra hn
      exact h (p, x) ⟨hx, fun _ ho => hn ho⟩ rfl
  have h2 : MeasurableSet {p : Q × C(K, Sph) |
      ∀ x, (p.1, x) ∈ Cl → (p.1, x) ∉ V → (p.1, gq π0 p.1 p.2 x) ∉ O} := by
    have := (meas_fst_diff' hAo (hVo.union hClc.isOpen_compl)).compl
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, mem_union, not_exists,
      not_and]
    constructor
    · rintro h ⟨p', x⟩ ⟨⟨-, hx⟩, hn⟩ rfl
      rw [not_or, not_not] at hn
      exact h x hn.2 hn.1 hx
    · intro h x hx hxV hxO
      refine h (p, x) ⟨⟨hClW hx, hxO⟩, ?_⟩ rfl
      rw [not_or, not_not]
      exact ⟨hxV, hx⟩
  have h3 : MeasurableSet {p : Q × C(K, Sph) |
      InjOn (gq π0 p.1 p.2) {x | (p.1, x) ∈ V}} := by
    set A : Set ((Q × C(K, Sph)) × (ℂ × ℂ)) :=
      {r | (r.1.1, r.2.1) ∈ V ∧ (r.1.1, r.2.2) ∈ V ∧ r.2.1 ≠ r.2.2} with hA
    have hc1 : Continuous fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => (r.1, r.2.1) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hc2 : Continuous fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => (r.1, r.2.2) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hAo' : IsOpen A :=
      (hVo.preimage hc1).and ((hVo.preimage hc2).and
        (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))
    set B : Set ((Q × C(K, Sph)) × (ℂ × ℂ)) :=
      A ∩ {r | gq π0 r.1.1 r.1.2 r.2.1 ≠ gq π0 r.1.1 r.1.2 r.2.2} with hB
    have hBo : IsOpen B := by
      have hf1 : ContinuousOn (fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => gq π0 r.1.1 r.1.2 r.2.1) A :=
        hg.comp hc1.continuousOn fun r hr => hVW hr.1
      have hf2 : ContinuousOn (fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => gq π0 r.1.1 r.1.2 r.2.2) A :=
        hg.comp hc2.continuousOn fun r hr => hVW hr.2.1
      exact (hf1.prodMk hf2).isOpen_inter_preimage hAo'
        (t := {w : Sph × Sph | w.1 ≠ w.2}) (isOpen_ne_fun continuous_fst continuous_snd)
    have := (meas_fst_diff' hAo' hBo).compl
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, not_exists, not_and]
    constructor
    · rintro h ⟨p', x, y⟩ ⟨hr, hn⟩ rfl
      exact hn ⟨hr, fun e => hr.2.2 (h hr.1 hr.2.1 e)⟩
    · intro h x hx y hy e
      by_contra hxy
      exact h (p, x, y) ⟨⟨hx, hy, hxy⟩, fun hh => hh.2 e⟩ rfl
  have hev : ∀ x : ℂ, Measurable fun p : Q × C(K, Sph) => gq π0 p.1 p.2 x := fun x =>
    continuous_eval.measurable.comp (measurable_snd.prodMk
      (hπm.comp (measurable_fst.prodMk measurable_const)))
  have h4 : MeasurableSet {p : Q × C(K, Sph) |
      CauchyCond (gq π0 p.1 p.2) {x | (p.1, x) ∈ V}} := by
    unfold CauchyCond
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun r =>
      MeasurableSet.iInter fun _ => ?_
    have hsub : MeasurableSet {p : Q × C(K, Sph) |
        closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} := by
      have hb : IsOpen {r' : (Q × C(K, Sph)) × ℂ | r'.2 ∉ closedBall (qc c) (r : ℝ)} :=
        isClosed_closedBall.isOpen_compl.preimage continuous_snd
      have := (meas_fst_diff' isOpen_univ (hVo.union hb)).compl
      convert this using 1
      ext p
      simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, mem_union, not_exists,
        not_and, mem_univ, true_and]
      constructor
      · rintro h ⟨p', x⟩ hn rfl
        rw [not_or, not_not] at hn
        exact hn.1 (h hn.2)
      · intro h x hx
        by_contra hxV
        refine h (p, x) ?_ rfl
        rw [not_or, not_not]
        exact ⟨hxV, hx⟩
    have hpole : MeasurableSet {p : Q × C(K, Sph) |
        closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
          ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} := by
      have hb : IsOpen {r' : (Q × C(K, Sph)) × ℂ | r'.2 ∉ closedBall (qc c) (r : ℝ)} :=
        isClosed_closedBall.isOpen_compl.preimage continuous_snd
      have hP : IsOpen ({r' : (Q × C(K, Sph)) × ℂ | (r'.1.1, r'.2) ∈ W} ∩
          (fun r' => gq π0 r'.1.1 r'.1.2 r'.2) ⁻¹' {pole}ᶜ) :=
        hg.isOpen_inter_preimage hWo isClosed_singleton.isOpen_compl
      have h5 := (meas_fst_diff' hVo (hP.union hb)).compl
      have e : {p : Q × C(K, Sph) | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
          ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} =
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} ∩
            {p | ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} ∪
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}}ᶜ := by
        ext p
        simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      have e2 : {p : Q × C(K, Sph) | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} ∩
            {p | ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} =
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} ∩
            (Prod.fst '' ({r' : (Q × C(K, Sph)) × ℂ | (r'.1.1, r'.2) ∈ V} ∩
              ({r' : (Q × C(K, Sph)) × ℂ | (r'.1.1, r'.2) ∈ W} ∩
                (fun r' => gq π0 r'.1.1 r'.1.2 r'.2) ⁻¹' {pole}ᶜ ∪
                {r' | r'.2 ∉ closedBall (qc c) (r : ℝ)})ᶜ))ᶜ := by
        ext p
        simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, and_congr_right_iff]
        intro hs
        constructor
        · rintro h ⟨⟨p', x⟩, ⟨hxV, hn⟩, rfl⟩
          refine hn ?_
          by_cases hx : x ∈ closedBall (qc c) (r : ℝ)
          · exact Or.inl ⟨hVW hxV, h x hx⟩
          · exact Or.inr hx
        · intro h z hz hzp
          refine h ⟨(p, z), ⟨hs hz, ?_⟩, rfl⟩
          rintro (hh | hh)
          · exact hh.2 hzp
          · exact hh hz
      rw [e, e2]
      exact (hsub.inter h5).union hsub.compl
    have hC : MeasurableSet {p : Q × C(K, Sph) | ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) →
        CauchyAt (gq π0 p.1 p.2) (qc c) r (denseSeq ℂ n)} := by
      simp only [setOf_forall]
      refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
      refine measurableSet_eq_fun ?_ (measurable_value.comp (hev _))
      refine (continuous_const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).measurable.comp
        (meas_circ _ _ (fun (p : Q × C(K, Sph)) z =>
          (z - denseSeq ℂ n)⁻¹ • value (gq π0 p.1 p.2 z)) ?_)
      have m1 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          (circleMap (qc c) (r : ℝ) p.2 - denseSeq ℂ n)⁻¹ :=
        (((continuous_circleMap _ _).measurable.comp measurable_snd).sub_const _).inv
      have m2 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          π0 (p.1.1, circleMap (qc c) (r : ℝ) p.2) :=
        hπm.comp ((measurable_fst.comp measurable_fst).prodMk
          ((continuous_circleMap _ _).measurable.comp measurable_snd))
      have m3 : Measurable fun p : C(K, Sph) × K => p.1 p.2 := continuous_eval.measurable
      have m4 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          gq π0 p.1.1 p.1.2 (circleMap (qc c) (r : ℝ) p.2) :=
        m3.comp ((measurable_snd.comp measurable_fst).prodMk m2)
      have m5 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          value (gq π0 p.1.1 p.1.2 (circleMap (qc c) (r : ℝ) p.2)) := measurable_value.comp m4
      exact m1.smul m5
    have : {p : Q × C(K, Sph) | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
          (∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole) →
          ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) →
            CauchyAt (gq π0 p.1 p.2) (qc c) r (denseSeq ℂ n)} =
        {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
            ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole}ᶜ ∪
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}}ᶜ ∪
          {p | ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) →
            CauchyAt (gq π0 p.1 p.2) (qc c) r (denseSeq ℂ n)} := by
      ext p
      simp only [mem_setOf_eq, mem_union, mem_compl_iff]
      tauto
    exact this ▸ (hpole.compl.union hsub.compl).union hC
  exact h1.inter (h2.inter (h3.inter h4))

end Codes

section Sound
variable {Q K : Type} [TopologicalSpace K]

theorem code_sound {π0 : Q × ℂ → K} {V Cl : Set (Q × ℂ)} {O : Set (Q × Sph)} {q : Q}
    {G : C(K, Sph)} {Vq : Set ℂ} {U : Set Sph} (hVq : ∀ x, (q, x) ∈ V ↔ x ∈ Vq)
    (hClq : ∀ x, (q, x) ∈ Cl ↔ x ∈ closure Vq) (hOq : ∀ y, (q, y) ∈ O ↔ y ∈ U)
    (hV : IsOpen Vq) (hVc : IsConnected Vq) (hb : closure Vq ⊆ closedBall 0 1) (hU : IsRegion U)
    (hπ : ContinuousOn (fun x => π0 (q, x)) (closure Vq)) (h : (q, G) ∈ Code π0 V Cl O) :
    Extended (extS (gq π0 q G) (closure Vq)) (pt '' Vq) U := by
  have hs : {x | (q, x) ∈ V} = Vq := Set.ext hVq
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [hs] at h3 h4
  have hc : ContinuousOn (gq π0 q G) (closure Vq) := G.continuous.comp_continuousOn hπ
  refine extS_extended hV hVc hb hU hc (fun x hx => (hOq _).1 (h1 x ((hVq x).2 hx)))
    (fun x hx hxV hU' => h2 x ((hClq x).2 hx) (fun hh => hxV ((hVq x).1 hh)) ((hOq _).2 hU'))
    h3 ((hol_iff hV (hc.mono subset_closure)).2 h4)

theorem code_complete {π0 : Q × ℂ → K} {V Cl : Set (Q × ℂ)} {O : Set (Q × Sph)} {q : Q}
    {G : C(K, Sph)} {Vq : Set ℂ} {U : Set Sph} {f : SphereMap} (hVq : ∀ x, (q, x) ∈ V ↔ x ∈ Vq)
    (hClq : ∀ x, (q, x) ∈ Cl ↔ x ∈ closure Vq) (hOq : ∀ y, (q, y) ∈ O ↔ y ∈ U)
    (hV : IsOpen Vq) (hb : closure Vq ⊆ closedBall 0 1) (hf : Extended f (pt '' Vq) U)
    (hG : ∀ x ∈ closure Vq, gq π0 q G x = f (pt x)) : (q, G) ∈ Code π0 V Cl O := by
  have hs : {x | (q, x) ∈ V} = Vq := Set.ext hVq
  obtain ⟨hc, hbij, hh, hbd⟩ := ext_facts hV hb hf
  have hGV : EqOn (gq π0 q G) (fun x => f (pt x)) Vq := fun x hx => hG x (subset_closure hx)
  have hcont : ContinuousOn (gq π0 q G) Vq := (hc.mono subset_closure).congr hGV
  refine ⟨fun x hx => ?_, fun x hx hxV hU => ?_, ?_, ?_⟩
  · have hx' := (hVq x).1 hx
    rw [hOq, hGV hx']
    exact hbij.mapsTo hx'
  · have hx' := (hClq x).1 hx
    rw [hOq, hG x hx'] at hU
    exact hbd x hx' (fun h => hxV ((hVq x).2 h)) hU
  · rw [hs]
    exact hbij.injOn.congr hGV.symm
  · rw [hs]
    refine (hol_iff hV hcont).1 fun z hz hp => ?_
    rw [hGV hz] at hp
    refine (hh z hz hp).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hz] with x hx
    rw [hGV hx]

end Sound

/-! ### Uniqueness of the disc map and of the ring map -/
theorem disk_unique {g1 g2 : ℂ → Sph} {U : Set Sph} (hU : pole ∉ U)
    (h1 : BijOn g1 (ball 0 1) U) (h2 : BijOn g2 (ball 0 1) U) (d1 : Hol g1 (ball 0 1))
    (d2 : Hol g2 (ball 0 1)) (z1 : g1 0 = pt 0) (z2 : g2 0 = pt 0)
    (p1 : 0 < (deriv (fun x => value (g1 x)) 0).re ∧ (deriv (fun x => value (g1 x)) 0).im = 0)
    (p2 : 0 < (deriv (fun x => value (g2 x)) 0).re ∧ (deriv (fun x => value (g2 x)) 0).im = 0) :
    EqOn g1 g2 (ball 0 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ {a b : ℂ → Sph}, BijOn a (ball 0 1) U → BijOn b (ball 0 1) U →
      Hol a (ball 0 1) → Hol b (ball 0 1) → a 0 = pt 0 → b 0 = pt 0 →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) (ball 0 1) ∧ h 0 = 0 ∧
        ∀ x ∈ ball (0 : ℂ) 1, b (h x) = a x := by
    intro a b ha hb da db a0 b0
    have hne : ∀ {c : ℂ → Sph}, BijOn c (ball 0 1) U → ∀ x ∈ ball (0 : ℂ) 1, c x ≠ pole :=
      fun hc x hx h => hU (h ▸ hc.mapsTo hx)
    have hdv : ∀ {c : ℂ → Sph}, BijOn c (ball 0 1) U → Hol c (ball 0 1) →
        DifferentiableOn ℂ (fun x => value (c x)) (ball 0 1) := fun hc dc x hx =>
      (dc x hx (hne hc x hx)).differentiableWithinAt
    have hbv : InjOn (fun x => value (b x)) (ball 0 1) := fun x hx y hy e => by
      refine hb.injOn hx hy ?_
      have e' : value (b x) = value (b y) := e
      rw [← pt_value (hne hb x hx), ← pt_value (hne hb y hy), e']
    set E := QuantumZipper.CA.univalentOPH isOpen_ball (hdv hb db) hbv with hE
    have himg : ∀ x ∈ ball (0 : ℂ) 1, value (a x) ∈ (fun x => value (b x)) '' ball 0 1 := by
      intro x hx
      obtain ⟨y, hy, e⟩ := hb.surjOn (ha.mapsTo hx)
      exact ⟨y, hy, by simp only [e]⟩
    refine ⟨fun x => E.symm (value (a x)), ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
    · exact (QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball (hdv hb db)
        hbv).comp (hdv ha da) himg
    · exact E.map_target (himg x hx)
    · have := QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball (hdv hb db) hbv h0
      simpa only [a0, b0, value_pt] using this
    · have h := QuantumZipper.CA.univalentOPH_apply_symm_apply isOpen_ball (hdv hb db) hbv
        (himg x hx)
      have hm : E.symm (value (a x)) ∈ ball (0 : ℂ) 1 := E.map_target (himg x hx)
      have e' : value (b (E.symm (value (a x)))) = value (a x) := h
      exact (pt_value (hne hb _ hm)).symm.trans
        ((congrArg pt e').trans (pt_value (hne ha x hx)))
  obtain ⟨h, hd, hm, h00, he⟩ := key h1 h2 d1 d2 z1 z2
  obtain ⟨k, kd, km, k0, ke⟩ := key h2 h1 d2 d1 z2 z1
  have hkh : ∀ x ∈ ball (0 : ℂ) 1, k (h x) = x := fun x hx =>
    h1.injOn (km (hm hx)) hx ((ke _ (hm hx)).trans (he x hx))
  have hnorm : ∀ x ∈ ball (0 : ℂ) 1, ‖h x‖ = ‖x‖ := by
    intro x hx
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    refine le_antisymm (Complex.norm_le_norm_of_mapsTo_ball hd
      (hm.mono_right ball_subset_closedBall) h00 hx') ?_
    have := Complex.norm_le_norm_of_mapsTo_ball kd (km.mono_right ball_subset_closedBall) k0
      (mem_ball_zero_iff.1 (hm hx))
    rwa [hkh x hx] at this
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hsl : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hd
  have hsn : ∀ x ∈ ball (0 : ℂ) 1, x ≠ 0 → ‖dslope h 0 x‖ = 1 := by
    intro x hx hx0
    rw [dslope_of_ne _ hx0, slope_def_field, h00, sub_zero, sub_zero, norm_div, hnorm x hx,
      div_self (norm_ne_zero_iff.2 hx0)]
  have hle : ∀ x ∈ ball (0 : ℂ) 1, ‖dslope h 0 x‖ ≤ 1 := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, dslope_same]
      exact Complex.norm_deriv_le_one_of_mapsTo_ball hd
        (by rw [h00]; exact hm.mono_right ball_subset_closedBall) one_pos
    · exact (hsn x hx hx0).le
  have hmax : IsMaxOn (norm ∘ dslope h 0) (ball 0 1) (1 / 2) := by
    intro x hx
    change ‖dslope h 0 x‖ ≤ ‖dslope h 0 (1 / 2)‖
    rw [hsn (1 / 2) hhalf (by norm_num)]
    exact hle x hx
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hsl hhalf hmax
  set lam : ℂ := dslope h 0 (1 / 2) with hlam
  have hlin : ∀ x ∈ ball (0 : ℂ) 1, h x = lam * x := by
    intro x hx
    have h5 := sub_smul_dslope h 0 x
    rw [hconst hx, sub_zero, h00, sub_zero] at h5
    rw [← h5, smul_eq_mul, mul_comm]
    rfl
  have hlam1 : ‖lam‖ = 1 := hsn _ hhalf (by norm_num)
  have hder : deriv (fun x => value (g1 x)) 0 = deriv (fun x => value (g2 x)) 0 * lam := by
    have hev : (fun x => value (g1 x)) =ᶠ[𝓝 0] (fun x => value (g2 x)) ∘ (fun x => lam * x) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with x hx
      simp only [Function.comp_apply, ← hlin x hx, he x hx]
    have hd2 : DifferentiableAt ℂ (fun x => value (g2 x)) (lam * 0) := by
      rw [mul_zero]
      exact d2 0 h0 (by rw [z2]; exact pt_ne_pole 0)
    have hl : HasDerivAt (fun x : ℂ => lam * x) lam 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul lam
    rw [hev.deriv_eq, deriv_comp 0 hd2 hl.differentiableAt, hl.deriv, mul_zero]
  have hlam2 : lam = 1 := by
    set a := deriv (fun x => value (g1 x)) 0 with ha
    set b := deriv (fun x => value (g2 x)) 0 with hb
    have hab : ‖a‖ = ‖b‖ := by rw [hder, norm_mul, hlam1, mul_one]
    have hpos : ∀ c : ℂ, 0 < c.re → c.im = 0 → (‖c‖ : ℂ) = c := by
      intro c hc hc'
      have hcc : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [hc'])
      rw [hcc, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have e : a = b := by rw [← hpos a p1.1 p1.2, ← hpos b p2.1 p2.2, hab]
    have hb0 : b ≠ 0 := by
      intro h
      have := p2.1
      rw [h] at this
      exact lt_irrefl _ this
    rw [e] at hder
    exact mul_left_cancel₀ hb0 (hder.symm.trans (mul_one b).symm)
  intro x hx
  rw [← he x hx, hlin x hx, hlam2, one_mul]

def closedRing (M : ℝ) : Set ℂ := {x | Real.exp (-M) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

theorem isOpen_ring (M : ℝ) : IsOpen (AnnularCut.ring M) :=
  (isOpen_lt continuous_const continuous_norm).and (isOpen_lt continuous_norm continuous_const)

theorem closure_ring {M : ℝ} (hM : 0 < M) : closure (AnnularCut.ring M) = closedRing M := by
  have hρ : Real.exp (-M) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hM)
  refine Subset.antisymm (closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).and
      (isClosed_le continuous_norm continuous_const))) fun x hx => ?_
  have hx0 : 0 < ‖x‖ := (Real.exp_pos _).trans_le hx.1
  set u : ℂ := (‖x‖⁻¹ : ℝ) • x with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  have hxu : x = (‖x‖ : ℝ) • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  have hc : Continuous fun r : ℝ => r • u := continuous_id.smul continuous_const
  have h := map_mem_closure (f := fun r : ℝ => r • u) (s := Ioo (Real.exp (-M)) 1)
    (t := AnnularCut.ring M) (x := ‖x‖) hc (by rw [closure_Ioo hρ.ne]; exact hx) fun r hr => by
      have hr0 : 0 ≤ r := (Real.exp_pos _).le.trans hr.1.le
      change Real.exp (-M) < ‖r • u‖ ∧ ‖r • u‖ < 1
      rw [norm_smul, hun, mul_one, Real.norm_of_nonneg hr0]
      exact hr
  exact (congrArg (· ∈ closure (AnnularCut.ring M)) hxu).mpr h

theorem exp_image_strip (M : ℝ) :
    Complex.exp '' {w : ℂ | w.re ∈ Ioo (-M) 0} = AnnularCut.ring M := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change Real.exp (-M) < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < 1
    rw [Complex.norm_exp]
    exact ⟨Real.exp_lt_exp.2 hw.1, Real.exp_lt_one_iff.2 hw.2⟩
  · intro hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
    change (Complex.log z).re ∈ Ioo (-M) 0
    rw [Complex.log_re]
    refine ⟨?_, Real.log_neg (norm_pos_iff.2 hz0) hz.2⟩
    have := Real.log_lt_log (Real.exp_pos _) hz.1
    rwa [Real.log_exp] at this

theorem isConnected_ring {M : ℝ} (hM : 0 < M) : IsConnected (AnnularCut.ring M) := by
  rw [← exp_image_strip]
  refine IsConnected.image ?_ _ Complex.continuous_exp.continuousOn
  have hc : Convex ℝ {w : ℂ | w.re ∈ Ioo (-M) 0} :=
    (convex_Ioo (-M) 0).linear_preimage Complex.reLm
  refine hc.isConnected ⟨((-M / 2 : ℝ) : ℂ), ?_⟩
  change ((-M / 2 : ℝ) : ℂ).re ∈ Ioo (-M) 0
  rw [Complex.ofReal_re]
  constructor <;> linarith

/-- The data of a conformal map of the ring onto `Ω`, up to the closed ring. -/
structure RingMap (M : ℝ) (Ω : Set Sph) (g : ℂ → Sph) : Prop where
  cont : ContinuousOn g (closedRing M)
  bij : BijOn g (AnnularCut.ring M) Ω
  hol : Hol g (AnnularCut.ring M)
  bd : ∀ x ∈ closedRing M, x ∉ AnnularCut.ring M → g x ∉ Ω

end IGBlueprint.PieceRay

end Piece

end Part_P31_rayAnalytic

end
