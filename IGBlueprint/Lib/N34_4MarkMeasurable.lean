import IGBlueprint.S29Cones
import IGBlueprint.Lib.N34_4_MarkLaw
import IGBlueprint.Lib.N34_4TransitRead
import IGBlueprint.Lib.N34_4ConicStandard
import IGBlueprint.Lib.N34_4ConicContinuous
import IGBlueprint.Lib.N34_4GapInjective
import IGBlueprint.Lib.N34_4PocketNoise
import IGBlueprint.Lib.N29_8NameEvent
import IGBlueprint.Lib.N29_8NameField
import IGBlueprint.Lib.N29_8NameRay

/-! The reading in the lens at the mark has a measurable version (node 34.4, for `2 < k < 4`).

The data are a fixed Borel function of the field and the two marked rays, so the problem
moves to a standard Borel sample (`conic_standard`), where an almost sure statement about a
value of the data holds for its law (`ae_map_standard`). Per name `i` the chart is read from
the first ray (`N29_8.names_ray`); only one name can contain the mark (`gap_injective`), so
the lens chosen at the mark is the one of the only such name. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3 (fp rayA rayB fieldS)
open IGBlueprint.Lib.N29_8 (Tag)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The three data as a function of the field and the two marked rays. -/
def mkTriple (k : ℝ) (c : PlaneField × (Fin 2 → Ray)) : Ray × Ray × PlaneField :=
  ((c.2 0).ground, (c.2 0).companion (c.2 1), (c.2 0).groundField (fp k) c.1)

/-- The scaled lens of the first ray which contains the point `m`. -/
def markLens (k : ℝ) (m : ℂ) (a : Ray) : Lens :=
  Classical.epsilon fun f : Lens => f.based (fp k) (π/2) a ∧ f.scaled ∧ m ∈ f.physical

/-- The reading in the lens at the mark, together with its closed chart, has a measurable
version. -/
theorem mark_reading (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧
      w-z ∈ f.physical) :
    ∃ (Φ : Ray × Ray × PlaneField → Curve × HField) (Gm : Ray → SphereMap),
      Read P k (markLens k (w-z)) γ H Φ ∧ (∀ u, Measurable fun a => Gm a u) ∧
      ∀ᵐ a ∂P.map (rayA γ), EqOn (Gm a) (markLens k (w-z) a).chart (closure half) := by
  obtain ⟨hp, hk4, hdk⟩ := seed_facts k S.hk
  obtain ⟨Ω', mΩ', sb, P', h', γ', hg', hlaw⟩ :=
    conic_standard (fp k) P _ H γ hp hk4 S.hc
  have : IsProbabilityMeasure P' := hg'.2.1
  set θ : Fin 2 → ℝ := ![π/2, 3*π/2] with hθ
  have hθ0 : θ 0 = π/2 := by simp [hθ]
  have hθ1 : θ 1 = 3*π/2 := by simp [hθ]
  have hd : θ 1 - θ 0 ∈ Ioo 0 ((fp k).r/(fp k).σ) := by rw [hθ0, hθ1]; exact hdk
  have h298 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      ∀ h, conicPair (Seed.flow k α β) P θ h γ →
        Conditional P (fun x => (γ x 0).ground)
          (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField (Seed.flow k α β) (h x)))
          (LensGraphs (Seed.flow k α β) (θ 0) (θ 1)) :=
    fun k α β P θ γ a b c d e h hc => ((h29_8 k α β P θ γ a b c d e).1 h hc).2
  have htri : AEMeasurable (triple k γ H) P := triple_aemeasurable k P H γ S.hk S.hc @h298
  have htri' : AEMeasurable (triple k γ' h') P' :=
    triple_aemeasurable k P' h' γ' S.hk hg' @h298
  set g : Ω' → Ray × Ray × PlaneField := htri'.mk _ with hgdef
  have hgm : Measurable g := htri'.measurable_mk
  have hge : ∀ᵐ y ∂P', g y = mkTriple k (h' y, γ' y) :=
    htri'.ae_eq_mk.mono fun y hy => hy.symm
  have htr : P'.map g = P.map (triple k γ H) := by
    rw [hgdef, ← Measure.map_congr htri'.ae_eq_mk]
    exact hlaw
  have hA : P'.map (fun y => (g y).1) = P.map (rayA γ) := by
    have e1 : P'.map (fun y => (g y).1) = (P'.map g).map Prod.fst :=
      (Measure.map_map measurable_fst hgm).symm
    rw [e1, htr]
    exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable htri
  have hm' : ∀ᵐ y ∂P', ∃ f : Lens, f.based (fp k) (π/2) (g y).1 ∧ f.scaled ∧
      w-z ∈ f.physical := by
    rw [← hA] at hm
    exact ae_of_ae_map (measurable_fst.comp hgm).aemeasurable hm
  have hb : ∀ᵐ y ∂P', absoluteBanks (fp k) (θ 0) (θ 1) (γ' y 0).ground
      ((γ' y 0).companion (γ' y 1)) :=
    (h29_7 (fp k) P' θ h' γ' hp hk4 hg' hd).2.1
  choose G0 tt hG0 htt _hGc hGa using
    fun i => N29_8.names_ray (p := fp k) (P := P') (θ := θ) (h := h') (γ := γ') hp hk4 hg' hd i
  let G : ℕ → Ray → SphereMap := fun i a z => if z ∈ closure half then G0 i a z else pole
  have hGm : ∀ i, Measurable (G i) := fun i => measurable_pi_iff.2 fun z => by
    by_cases hz : z ∈ closure half
    · have e : (fun a => G i a z) = fun a => G0 i a z := funext fun a => by simp [G, hz]
      rw [e]; exact hG0 i z hz
    · have e : (fun a => G i a z) = fun _ => pole := funext fun a => by simp [G, hz]
      rw [e]; exact measurable_const
  obtain ⟨W, hWm, hW⟩ := window_read (w-z) (sub_ne_zero.2 hw)
  have hcont : ∀ᵐ y ∂P', (g y).1 ∈ goodRays ∧ (g y).2.1 ∈ goodRays := by
    filter_upwards [conic_continuous (fp k) P' θ h' γ' hp hk4 hg', hge] with y h1 h2
    rw [h2]; exact h1
  have : StandardBorelSpace goodRays := goodRays_standard
  have : (ae P').NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P')
  have : Nonempty goodRays := by
    obtain ⟨y, hy⟩ := hcont.exists
    exact ⟨⟨_, hy.1⟩⟩
  have hι : MeasurableEmbedding (Subtype.val : goodRays → Ray) :=
    MeasurableEmbedding.subtype_coe goodRays_measurable
  have hS : ∀ i, ∃ S' : Set Ray, MeasurableSet S' ∧ ∀ᵐ y ∂P',
      (g y).1 ∈ S' ↔ ∃ l, Tag (fp k) (π/2) (g y).1 i l := fun i => by
    have hE := N29_8.names_event (p := fp k) (P := P') (θ := θ) (h := h') (γ := γ')
      hp hk4 hg' hd hb i
    rw [hθ0] at hE
    refine null_set_standard P' (fun y => (g y).1) (measurable_fst.comp hgm)
      (Subtype.val : goodRays → Ray) hι (hcont.mono fun y hy => ⟨⟨_, hy.1⟩, rfl⟩)
      {a | ∃ l, Tag (fp k) (π/2) a i l} _ hE ?_
    refine hge.mono fun y hy => ?_
    show _ ↔ ∃ l, Tag (fp k) (π/2) (g y).1 i l
    rw [hy]
    exact Iff.rfl
  choose S' hS'm hS' using hS
  choose T hTm hT using fun i => transit_read (fp k) P' θ h' γ' hp hk4 hg' hd hb i
  obtain ⟨Ψ, hΨm, hΨ⟩ := N29_8.exists_fieldMap (fp k) (3*π/2)
  let c : ℕ → Ray → Prop := fun i a => a ∈ S' i ∧ G i a ∈ W
  have hcm : ∀ i, MeasurableSet {a | c i a} := fun i => (hS'm i).inter (hGm i hWm)
  let q : Ray → ℕ → Prop := fun a n =>
    (n = 0 ∧ ¬ ∃ i, c i a) ∨ ∃ i, n = i+1 ∧ c i a
  have hq : ∀ a, ∃ n, q a n := fun a => by
    by_cases h : ∃ i, c i a
    · obtain ⟨i, hi⟩ := h
      exact ⟨i+1, Or.inr ⟨i, rfl, hi⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, h⟩⟩
  have hqm : ∀ n, MeasurableSet {a | q a n} := fun n => by
    have e : {a | q a n} = ({_a | n = 0} ∩ (⋃ i, {a | c i a})ᶜ) ∪
        ⋃ i, ({_a | n = i+1} ∩ {a | c i a}) := by
      ext a; simp [q]
    rw [e]
    exact ((MeasurableSet.const _).inter (MeasurableSet.iUnion hcm).compl).union
      (MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter (hcm i))
  have hN : Measurable fun a => Nat.find (hq a) := measurable_find hq hqm
  let V : ℕ → Ray × Ray × PlaneField → Curve × HField := fun n t =>
    match n with
    | 0 => (Curve.const pole, 0)
    | i+1 => (T i (t.1, t.2.1), Ψ (G i t.1, tt i t.1, t.2.2))
  have hVm : ∀ n, Measurable (V n) := fun n => by
    cases n with
    | zero => exact measurable_const
    | succ i =>
      exact ((hTm i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (hΨm.comp (((hGm i).comp measurable_fst).prodMk
          (((htt i).comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))
  let Φ : Ray × Ray × PlaneField → Curve × HField := fun t => V (Nat.find (hq t.1)) t
  have hΦm : Measurable Φ := by
    have hV : Measurable fun u : ℕ × (Ray × Ray × PlaneField) => V u.1 u.2 :=
      measurable_from_prod_countable_right hVm
    exact hV.comp ((hN.comp measurable_fst).prodMk measurable_id)
  let U : ℕ → Ray → SphereMap := fun n a =>
    match n with
    | 0 => fun _ => pole
    | i+1 => G i a
  let Gm : Ray → SphereMap := fun a => U (Nat.find (hq a)) a
  have hGmm : ∀ u, Measurable fun a => Gm a u := fun u => by
    have hU : Measurable fun v : ℕ × Ray => U v.1 v.2 u := by
      refine measurable_from_prod_countable_right fun n => ?_
      cases n with
      | zero => exact measurable_const
      | succ i => exact measurable_pi_iff.1 (hGm i) u
    exact hU.comp (hN.prodMk measurable_id)
  have hGa' := ae_all_iff.2 hGa
  have hS'' := ae_all_iff.2 hS'
  have hT' := ae_all_iff.2 hT
  have hgap := gap_injective (fp k) P' θ h' γ' hp hk4 hg' hd (w-z)
  have key : ∀ᵐ y ∂P', Φ (g y) = lensRead k (markLens k (w-z)) (g y) ∧
      EqOn (Gm (g y).1) (markLens k (w-z) (g y).1).chart (closure half) := by
    filter_upwards [hm', hgap, hGa', hS'', hT', hge] with y hmy hgy hGy hSy hTy hy
    have e1 : (g y).1 = (γ' y 0).ground := by rw [hy]; rfl
    have e2 : (g y).2.1 = (γ' y 0).companion (γ' y 1) := by rw [hy]; rfl
    set a := (g y).1 with ha
    set l0 := markLens k (w-z) a with hl0
    have spec : l0.based (fp k) (π/2) a ∧ l0.scaled ∧ w-z ∈ l0.physical :=
      Classical.epsilon_spec hmy
    set i0 := sInf {j | planeList j ∈ l0.physical} with hi0
    have tag0 : Tag (fp k) (π/2) a i0 l0 := ⟨spec.1, spec.2.1, hi0.symm⟩
    have heq : ∀ i l, Tag (fp k) (π/2) a i l → EqOn (G i a) l.chart (closure half) ∧
        l.turn 1 2 = tt i a := fun i l hl => by
      rw [e1] at hl ⊢
      have hr := hGy i l (by rw [hθ0]; exact hl)
      refine ⟨fun u hu => ?_, hr.2⟩
      simp only [G, if_pos hu]
      exact hr.1 hu
    have hval : ∀ l : Lens, l.based (fp k) (π/2) a → l.valid := fun l hl => hl.1.1
    have c0 : c i0 a :=
      ⟨(hSy i0).2 ⟨l0, tag0⟩,
        (hW l0 (hval l0 spec.1) _ (heq i0 l0 tag0).1).2 spec.2.2⟩
    have only : ∀ n, c n a → n = i0 := fun n hn => by
      obtain ⟨l, hl⟩ := (hSy n).1 hn.1
      have hml : w-z ∈ l.physical := (hW l (hval l hl.1) _ (heq n l hl).1).1 hn.2
      have e : l.physical = l0.physical :=
        (hgy l (by rw [hθ0, ← e1]; exact hl.1)).2 l0 (by rw [hθ0, ← e1]; exact spec.1)
          hml spec.2.2
      rw [← hl.2.2, hi0, e]
    have hfind : Nat.find (hq a) = i0+1 := by
      rcases Nat.find_spec (hq a) with ⟨_, hno⟩ | ⟨i, hi, hci⟩
      · exact absurd ⟨i0, c0⟩ hno
      · rw [hi, only i hci]
    show (V (Nat.find (hq a)) (g y) = _) ∧ EqOn (U (Nat.find (hq a)) a) l0.chart (closure half)
    rw [hfind]
    refine ⟨Prod.ext ?_ ?_, (heq i0 l0 tag0).1⟩
    · have := hTy i0 l0 (by rw [hθ0, ← e1]; exact tag0)
      rw [hθ1, ← e1, ← e2] at this
      exact this
    · have hinj : InjOn l0.project IGBlueprint.H :=
        (hgy l0 (by rw [hθ0, ← e1]; exact spec.1)).1
      show Ψ (G i0 a, tt i0 a, (g y).2.2) = _
      rw [← (heq i0 l0 tag0).2]
      exact hΨ l0 (hval l0 spec.1) hinj _ _ (heq i0 l0 tag0).1
  refine ⟨Φ, Gm, ⟨hΦm, ?_⟩, hGmm, ?_⟩
  · rw [← htr]
    exact ae_map_standard P' g hgm
      (Prod.map (Subtype.val : goodRays → Ray)
        (Prod.map (Subtype.val : goodRays → Ray) (id : PlaneField → PlaneField)))
      (hι.prodMap (hι.prodMap MeasurableEmbedding.id))
      (hcont.mono fun y hy => ⟨(⟨_, hy.1⟩, ⟨_, hy.2⟩, (g y).2.2), rfl⟩)
      (fun t => Φ t = lensRead k (markLens k (w-z)) t) (key.mono fun y hy => hy.1)
  · rw [← hA]
    exact ae_map_standard P' (fun y => (g y).1) (measurable_fst.comp hgm)
      (Subtype.val : goodRays → Ray) hι (hcont.mono fun y hy => ⟨⟨_, hy.1⟩, rfl⟩)
      (fun a => EqOn (Gm a) (markLens k (w-z) a).chart (closure half))
      (key.mono fun y hy => hy.2)

/-- The closed chart of the lens at the mark is a measurable function of the first ray. -/
theorem markLens_chart (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧
      w-z ∈ f.physical) :
    ∃ G : Ray → SphereMap, (∀ u, Measurable fun a => G a u) ∧
      ∀ᵐ a ∂P.map (rayA γ), EqOn (G a) (markLens k (w-z) a).chart (closure half) := by
  obtain ⟨_, G, _, hG, hGe⟩ := mark_reading k P z h L R H γ S h29_7 h29_8 w hw hm
  exact ⟨G, hG, hGe⟩

/-- The reading in the lens at the mark has a measurable version. -/
theorem mark_measurable (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧
      w-z ∈ f.physical) :
    ∃ Φ, Read P k (markLens k (w-z)) γ H Φ := by
  obtain ⟨Φ, _, hΦ, _⟩ := mark_reading k P z h L R H γ S h29_7 h29_8 w hw hm
  exact ⟨Φ, hΦ⟩

end IGBlueprint.Lib.N34_4
