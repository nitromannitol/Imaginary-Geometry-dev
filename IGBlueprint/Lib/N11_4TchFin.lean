import IGBlueprint.Lib.N11_4TchLft

/-! # Node 11.4, the measurable choice (5): `TrimChoice κ`, for every shape `κ`

`out` is the image under the common chart, `g` the stopped chord of the alternative partition, `T` its test; `into` is the measurable inverse of
`(z, a) ↦ (z, out (z, a))` on the lifts (`lifted_inj`; a measurable injective map of standard Borel spaces is a measurable embedding). -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Tch

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped unitInterval
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

/-- A map which is measurable on a measurable set has a measurable extension. -/
theorem ext_meas {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (y : β) {A : Set α} (hA : MeasurableSet A) {f : α → β}
    (h : Measurable fun a : A => f a) : ∃ g, Measurable g ∧ EqOn g f A := by
  classical
  refine ⟨A.piecewise f fun _ => y, measurable_of_restrict_of_restrict_compl hA ?_ ?_, piecewise_eqOn _ _ _⟩
  · convert h using 1
    funext a
    exact piecewise_eq_of_mem _ _ _ a.2
  · convert (measurable_const : Measurable fun _ : ↥Aᶜ => y) using 1
    funext a
    exact piecewise_eq_of_notMem _ _ _ a.2

theorem turn_off (e : End) : e.turn (pt 0) ∉ half := by
  rintro ⟨z, hz, h⟩
  rcases _root_.IGBlueprint.Lib.N11_4F.turn_zero e with h1 | h1
  · have h2 : z = 0 := OnePoint.coe_injective (h.trans h1)
    rw [h2] at hz
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
  · exact OnePoint.coe_ne_infty z (h.trans h1)

/-- **The measurable inverse of the common chart on the lifts.** -/
theorem exists_into {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {R : Set Z} (hR : MeasurableSet R) {φ : Z → Sph → Sph}
    (hc : ∀ z ∈ R, ContinuousOn (φ z) (closure half)) (hi : ∀ z ∈ R, InjOn (φ z) half) {out : Z × Curve → Curve} (ho : Measurable out)
    (he : ∀ z ∈ R, ∀ a : Curve, a.trace ⊆ closure half → out (z, a) = a.map (φ z)) :
    ∃ into : Z × Curve → Curve, Measurable into ∧ ∀ z ∈ R, ∀ a, Lifted a → (a.map (φ z)).Simple → into (z, a.map (φ z)) = a := by
  set S : Set (Z × Curve) := {p | p.1 ∈ R ∧ (p.2.trace ⊆ closure half ∧ p.2.Simple ∧ p.2.openTrace ⊆ half) ∧ (out p).Simple} with hS
  have hSm : MeasurableSet S := (hR.preimage measurable_fst).inter
    (((meas_inHalf measurable_snd).inter ((N4_5I.measurableSet_simple.preimage measurable_snd).inter
      ((measurableSet_openSubset N17_2Far.isOpen_half).preimage measurable_snd))).inter (N4_5I.measurableSet_simple.preimage ho))
  have : StandardBorelSpace S := hSm.standardBorel
  set H : S → Z × Curve := fun p => (p.1.1, out p.1) with hH
  have hHm : Measurable H := (measurable_fst.comp measurable_subtype_coe).prodMk (ho.comp measurable_subtype_coe)
  have hHi : Function.Injective H := by
    rintro ⟨⟨z, a⟩, h1, ⟨h2, h3, h4⟩, h5⟩ ⟨⟨z', b⟩, h1', ⟨h2', h3', h4'⟩, h5'⟩ e
    have e1 : z = z' := congrArg Prod.fst e
    subst e1
    have e2 : out (z, a) = out (z, b) := congrArg Prod.snd e
    have e3 : (out (z, a)).Simple := h5
    rw [he z h1 a h2] at e2 e3
    rw [he z h1 b h2'] at e2
    have e4 : a = b := lifted_inj (hc z h1) (hi z h1) ⟨h2, h3, h4⟩ ⟨h2', h3', h4'⟩ e3 e2
    subst e4
    rfl
  obtain ⟨G, hG, hGe⟩ := (hHm.measurableEmbedding hHi).exists_measurable_extend (g := fun p : S => p.1.2)
    (measurable_snd.comp measurable_subtype_coe) fun _ => ⟨bad⟩
  refine ⟨G, hG, fun z hz a ha hs => ?_⟩
  have e := he z hz a ha.sub
  have h1 : (z, a) ∈ S := ⟨hz, ⟨ha.sub, ha.simple, ha.inside⟩, by rw [e]; exact hs⟩
  have h2 := congrFun hGe ⟨(z, a), h1⟩
  have h3 : H ⟨(z, a), h1⟩ = (z, a.map (φ z)) := Prod.ext rfl e
  rw [Function.comp_apply, h3] at h2
  exact h2

/-- **(D) The measurable choice**, for every shape. -/
theorem trimChoice (κ : Shape) : TrimChoice κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ _ _ ρ _ N₀ B₀ N B F hcoh hfr
  obtain ⟨R, hRm, hRx, hR⟩ := hcoh.records
  have hbox := (box_valid hE.ok₁ hκ₁).1
  set v := (J₁.box κ).F.box.v with hvdef
  have hv : IsClosed v := N11_3Fin.v_closed hbox
  set L : (ℝ × ℝ) × Key → ℝ := fun z => -(J₁.e.sign * (z.1.2 + (J₁.box κ).off)) with hL
  have hLm : Measurable L := (measurable_const.mul ((measurable_snd.comp measurable_fst).add_const _)).neg
  -- the common chart and the alternative partition over the good records
  have hA : MeasurableSet {p : ((ℝ × ℝ) × Key) × Curve | p.1 ∈ R} := hRm.preimage measurable_fst
  have hF : Fam (α := {p : ((ℝ × ℝ) × Key) × Curve | p.1 ∈ R}) (fun p => F.core p.1.1) (fun p => F.phi p.1.1) (fun p => F.gate p.1.1)
      fun p => L p.1.1 := by
    have hj : Measurable fun p : {p : ((ℝ × ℝ) × Key) × Curve | p.1 ∈ R} => p.1.1 := measurable_fst.comp measurable_subtype_coe
    exact
      { mχ := hcoh.meas_core.comp ((hj.comp measurable_fst).prodMk measurable_snd)
        cχ := fun p => (hR _ p.2).2.2.1
        iχ := fun p => (hR _ p.2).2.2.2.1
        mψ := hcoh.meas_phi.comp ((hj.comp measurable_fst).prodMk measurable_snd)
        cψ := fun p => (hR _ p.2).1
        mγ := fun i => (hcoh.meas_gate i).comp ((hj.comp measurable_fst).prodMk measurable_snd)
        cγ := fun p => (hR _ p.2).2.2.2.2
        mE := hLm.comp hj }
  have hsnd : Measurable fun p : {p : ((ℝ × ℝ) × Key) × Curve | p.1 ∈ R} => p.1.2 := measurable_snd.comp measurable_subtype_coe
  obtain ⟨out, hom, hoe⟩ := ext_meas bad (hA.inter (meas_inHalf measurable_snd))
    (f := fun p : ((ℝ × ℝ) × Key) × Curve => p.2.map (F.phi p.1))
    (meas_map (φ := fun p : ↥({p : ((ℝ × ℝ) × Key) × Curve | p.1 ∈ R} ∩ {p | p.2.trace ⊆ closure half}) => F.phi p.1.1)
      (hcoh.meas_phi.comp (((measurable_fst.comp measurable_subtype_coe).comp measurable_fst).prodMk measurable_snd))
      (fun p => (hR _ p.2.1).1) (measurable_snd.comp measurable_subtype_coe) fun p => p.2.2)
  have hout : ∀ z ∈ R, ∀ a : Curve, a.trace ⊆ closure half → out (z, a) = a.map (F.phi z) := fun z hz a ha => hoe (x := (z, a)) ⟨hz, ha⟩
  obtain ⟨g, hgm, hge⟩ := ext_meas bad hA (f := fun p => rd (F.core p.1) (F.phi p.1) (F.gate p.1) (L p.1) v p.2) (hF.meas_rd hv hsnd)
  obtain ⟨into, him, hie⟩ := exists_into hRm (fun z hz => (hR z hz).1) (fun z hz => (hR z hz).2.1) hom hout
  set T₁ : Set (((ℝ × ℝ) × Key) × Curve) := Subtype.val '' {p : {p : ((ℝ × ℝ) × Key) × Curve | p.1 ∈ R} |
    (rd (F.core p.1.1) (F.phi p.1.1) (F.gate p.1.1) (L p.1.1) v p.1.2).trace ⊆ closure half ∧
      cf (F.core p.1.1) (F.phi p.1.1) (F.gate p.1.1) (L p.1.1) v p.1.2} with hT₁
  have hT₁m : MeasurableSet T₁ := hA.subtype_image (hF.meas_cf hv hsnd)
  have hog : Measurable fun p : ((ℝ × ℝ) × Key) × Curve => out (p.1, g p) := hom.comp (measurable_fst.prodMk hgm)
  have hkeep : MeasurableSet {p : ((ℝ × ℝ) × Key) × Curve | g p ∈ midKeep J₀ J₁ κ out p.1} :=
    (meas_inHalf hgm).inter ((measurableSet_midGood hE.ok₀ hE.ok₁ hκ₀ hκ₁ measurable_fst hog).inter
      (measurableSet_midCurveEq ((measurable_midRead J₁ κ hbox).comp (measurable_fst.prodMk hog)) hog))
  -- the words of the comparison
  have hrd : ∀ (P : Partition 3) (z : (ℝ × ℝ) × Key), P.read (midStop J₁ κ F z) = rd P.core (F.phi z) P.gate (L z) v :=
    fun P z => funext fun c => read_midStop J₁ κ F z P c
  have hcf : ∀ (P : Partition 3) (z : (ℝ × ℝ) × Key) (c : Curve), P.confined (midStop J₁ κ F z) c ↔ cf P.core (F.phi z) P.gate (L z) v c := by
    intro P z c
    show ((P.read (midStop J₁ κ F z) c).map P.core).Prefix c ∧ Disjoint ((P.read (midStop J₁ κ F z) c).map P.core).trace P.excluded ↔ _
    rw [hrd]
    exact Iff.rfl
  refine ⟨into, out, g, T₁ ∩ {p | g p ∈ midKeep J₀ J₁ κ out p.1}, him, hom, hgm, hT₁m.inter hkeep, fun x ok hs y hy => hout _ (hRx x ok hs) y hy,
    fun x ok hs m hm a ha ham => ?_, fun x ok hs c => ?_, fun x ok hs c => ?_, fun x ok hs => ?_, fun x ok hs => ?_⟩
  · -- the lift of an arc
    have hx := hfr x ok hs
    have hz := hRx x ok hs
    obtain ⟨hχc, -, hχm, hf, -, -⟩ := chart_facts hx.part₀
    change ContinuousOn (F.core₀ x) (closure half) at hχc
    change MapsTo (F.core₀ x) (closure half) (closure half) at hχm
    change ContinuousOn x.d.f (closure half) at hf
    have hw : (a.map (F.core₀ x)).trace ⊆ closure half := by
      rw [N6_4Fin.trace_map_on N6_4Fin.cpt_half ha hχc]
      exact (image_mono ha).trans hχm.image_subset
    have e : (a.map (F.core₀ x)).map x.d.f = m := by
      rw [N17_2Chart.map_map N6_4Fin.cpt_half N6_4Fin.cpt_half ha hχc hχm hf]
      exact (N17_2Chart.map_congr ha hx.common).trans ham
    obtain ⟨a', -, -, -, -, hd, -, huniq⟩ := hx.arcs m hm
    have hgoal : x.d.goal ∉ x.d.region := fun h => turn_off J₁.e (ok.goal ▸ ok.good.2.2 h)
    have h1 : Lifted (a.map (F.core₀ x)) := lifted_of_arc ok.good hgoal hw (e.symm ▸ hm.simple) (e.symm ▸ hm.inside)
    have h2 : Lifted a := lifted_core hx.part₀ ha h1 (by
      show Disjoint (a.map (F.core₀ x)).trace _
      rw [huniq _ hw e]
      exact hd)
    rw [← ham]
    exact hie _ hz a h2 (ham.symm ▸ hm.simple)
  · rw [hrd]
    exact hge (x := (trim J₀ J₁ κ x, c)) (hRx x ok hs)
  · have hz := hRx x ok hs
    have hg : g (trim J₀ J₁ κ x, c) = rd (F.core (trim J₀ J₁ κ x)) (F.phi (trim J₀ J₁ κ x)) (F.gate (trim J₀ J₁ κ x)) (L (trim J₀ J₁ κ x)) v c :=
      hge (x := (trim J₀ J₁ κ x, c)) hz
    rw [hcf, hrd]
    constructor
    · rintro ⟨⟨⟨p, hp⟩, ⟨-, h1⟩, e⟩, h2⟩
      have e' : p = (trim J₀ J₁ κ x, c) := e
      subst e'
      have h3 : g (trim J₀ J₁ κ x, c) ∈ midKeep J₀ J₁ κ out (trim J₀ J₁ κ x) := h2
      rw [hg] at h3
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨⟨(trim J₀ J₁ κ x, c), hz⟩, ⟨h2.1, h1⟩, rfl⟩, ?_⟩
      show g (trim J₀ J₁ κ x, c) ∈ midKeep J₀ J₁ κ out (trim J₀ J₁ κ x)
      rw [hg]
      exact h2
  · obtain ⟨hχc, hχi, -, -, -, -⟩ := chart_facts (hfr x ok hs).part₀
    rw [hrd]
    exact meas_rd_one hχc hχi (hR _ (hRx x ok hs)).1 (fun i => ((hfr x ok hs).part₀.gates i).cont) hv
  · obtain ⟨hχc, hχi, -, -, -, -⟩ := chart_facts (hfr x ok hs).part₀
    simp only [hcf]
    exact meas_cf_one hχc hχi (hR _ (hRx x ok hs)).1 (fun i => ((hfr x ok hs).part₀.gates i).cont) hv

/-- The middle comparison from the gates alone. -/
theorem middleTrimAtS_of_gates {κ : Shape} (hA : TrimFirstGates κ) (hB : TrimFarGate κ) : MiddleTrimAtS κ :=
  middleTrimAtS_of_parts hA hB (trimChoice κ)

end IGBlueprint.Lib.N11_4Tch
