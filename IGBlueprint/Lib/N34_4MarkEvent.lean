import IGBlueprint.Lib.N29_2D
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N29_8NameRay
import IGBlueprint.Lib.N29_8NameEvent
import IGBlueprint.Lib.N34_4MarkChoice
import IGBlueprint.Lib.N34_4MarkSide
import IGBlueprint.Lib.N34_4PocketNoise
import IGBlueprint.Lib.N34_4RayWalls
import IGBlueprint.Lib.N34_4ReachMeas
import IGBlueprint.Lib.N34_4MarkPreimage
import IGBlueprint.Lib.N34_4_MarkLaw
import IGBlueprint.Lib.N34_4GapInjective
import IGBlueprint.Lib.N34_4ConicContinuous
import IGBlueprint.Lib.N34_4ConicStandard

/-! Node 34.4, `mark_event` (piece of `tasks/34.4/NoiseMarkRoot.lean`).

The mark is on the right exactly when its lift in the lens at the mark is above the log
path of the second ray (`mark_right_iff`). In the chart of the lens this says: the preimage
of the mark reaches the negative half line off the chord (`chart_side`), and that is Borel
in the first ray and the chord (`above_measurable`). The nodes 29.7 and 29.8 enter as
hypotheses written out. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint
open IGBlueprint.Lib.N34_3 (fp rayA rayB fieldS)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The banks clause of node 29.7. -/
def Banks29 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω) (θ : Fin 2 → ℝ)
    (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray), p.good → p.q < 4 → conicPair p P θ h γ →
    θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
    ∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground ((γ x 0).companion (γ x 1))

/-- The lens graph clause of node 29.8. -/
def Graphs29 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
    flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
    θ 1 < (Seed.flow k α β).r/chi k →
    ∀ h, conicPair (Seed.flow k α β) P θ h γ →
      Conditional P (fun x => (γ x 0).ground)
        (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField (Seed.flow k α β) (h x)))
        (LensGraphs (Seed.flow k α β) (θ 0) (θ 1))

/-- The side of the chord in the lens at the mark is Borel in first ray and chord. -/
theorem above_measurable (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H' : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H' γ)
    (h29_7 : Banks29) (h29_8 : Graphs29) (m : ℂ)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧ m ∈ f.physical)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (hΦ : Read P k (markLens k m) γ H' Φ) :
    ∃ E : Set (Ray × Curve), MeasurableSet E ∧
      ∀ᵐ y ∂rayChordLaw P k γ H' Φ, (y ∈ E ↔ Above (markLens k m y.1) y.2 m) := by
  obtain ⟨hp, hk4, hdk⟩ := seed_facts k S.hk
  have : IsProbabilityMeasure P := S.hc.2.1
  have htri : AEMeasurable (triple k γ H') P := triple_aemeasurable k P H' γ S.hk S.hc @h29_8
  have hAm : AEMeasurable (rayA γ) P := measurable_fst.comp_aemeasurable htri
  have hrc : AEMeasurable (fun x => (rayA γ x, chordP k γ H' Φ x)) P :=
    hAm.prodMk (measurable_fst.comp_aemeasurable (hΦ.1.comp_aemeasurable htri))
  have hm0 : m ≠ 0 := by
    have : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
    obtain ⟨x, f, -, -, u, -, hu⟩ := (ae_of_ae_map hAm hm).exists
    exact hu ▸ Complex.exp_ne_zero u
  obtain ⟨Ω', mΩ', sb, P', h', γ', hg', hlaw⟩ :=
    conic_standard (fp k) P _ H' γ hp hk4 S.hc
  have : IsProbabilityMeasure P' := hg'.2.1
  set θ : Fin 2 → ℝ := ![π/2, 3*π/2] with hθ
  have hθ0 : θ 0 = π/2 := by simp [hθ]
  have hθ1 : θ 1 = 3*π/2 := by simp [hθ]
  have hd : θ 1 - θ 0 ∈ Ioo 0 ((fp k).r/(fp k).σ) := by rw [hθ0, hθ1]; exact hdk
  have htri' : AEMeasurable (triple k γ' h') P' :=
    triple_aemeasurable k P' h' γ' S.hk hg' @h29_8
  set g : Ω' → Ray × Ray × PlaneField := htri'.mk _ with hgdef
  have hgm : Measurable g := htri'.measurable_mk
  have hge : ∀ᵐ y ∂P', g y = (rayA γ' y, rayB γ' y, fieldS k γ' h' y) :=
    htri'.ae_eq_mk.mono fun y hy => hy.symm
  have htr : P'.map g = P.map (triple k γ H') := by
    rw [hgdef, ← Measure.map_congr htri'.ae_eq_mk]
    exact hlaw
  have hA : P'.map (fun y => (g y).1) = P.map (rayA γ) := by
    have e1 : P'.map (fun y => (g y).1) = (P'.map g).map Prod.fst :=
      (Measure.map_map measurable_fst hgm).symm
    rw [e1, htr]
    exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable htri
  have hm' : ∀ᵐ y ∂P', ∃ f : Lens, f.based (fp k) (π/2) (g y).1 ∧ f.scaled ∧
      m ∈ f.physical := by
    rw [← hA] at hm
    exact ae_of_ae_map (measurable_fst.comp hgm).aemeasurable hm
  have hb : ∀ᵐ y ∂P', absoluteBanks (fp k) (θ 0) (θ 1) (γ' y 0).ground
      ((γ' y 0).companion (γ' y 1)) :=
    h29_7 (fp k) P' θ h' γ' hp hk4 hg' hd
  choose G0 tt hG0 _htt _hGc hGa using
    fun i => N29_8.names_ray (p := fp k) (P := P') (θ := θ) (h := h') (γ := γ') hp hk4 hg' hd i
  let G : ℕ → Ray → SphereMap := fun i a z => if z ∈ closure half then G0 i a z else pole
  have hGm : ∀ i, Measurable (G i) := fun i => measurable_pi_iff.2 fun z => by
    by_cases hz : z ∈ closure half
    · have e : (fun a => G i a z) = fun a => G0 i a z := funext fun a => by simp [G, hz]
      rw [e]; exact hG0 i z hz
    · have e : (fun a => G i a z) = fun _ => pole := funext fun a => by simp [G, hz]
      rw [e]; exact measurable_const
  obtain ⟨W, hWm, hW⟩ := window_read m hm0
  obtain ⟨ζ, hζm, hζ⟩ := exists_mark_preimage m hm0
  have hcont : ∀ᵐ y ∂P', (g y).1 ∈ goodRays := by
    filter_upwards [conic_continuous (fp k) P' θ h' γ' hp hk4 hg', hge] with y h1 h2
    rw [h2]; exact h1.1
  have : StandardBorelSpace goodRays := goodRays_standard
  have : (ae P').NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P')
  have : Nonempty goodRays := by
    obtain ⟨y, hy⟩ := hcont.exists
    exact ⟨⟨_, hy⟩⟩
  have hι : MeasurableEmbedding (Subtype.val : goodRays → Ray) :=
    MeasurableEmbedding.subtype_coe goodRays_measurable
  have hS : ∀ i, ∃ S' : Set Ray, MeasurableSet S' ∧ ∀ᵐ y ∂P',
      (g y).1 ∈ S' ↔ ∃ l, N29_8.Tag (fp k) (π/2) (g y).1 i l := fun i => by
    have hE := N29_8.names_event (p := fp k) (P := P') (θ := θ) (h := h') (γ := γ')
      hp hk4 hg' hd hb i
    rw [hθ0] at hE
    refine null_set_standard P' (fun y => (g y).1) (measurable_fst.comp hgm)
      (Subtype.val : goodRays → Ray) hι (hcont.mono fun y hy => ⟨⟨_, hy⟩, rfl⟩)
      {a | ∃ l, N29_8.Tag (fp k) (π/2) a i l} _ hE ?_
    refine hge.mono fun y hy => ?_
    show _ ↔ ∃ l, N29_8.Tag (fp k) (π/2) (g y).1 i l
    rw [hy]
    exact Iff.rfl
  choose S' hS'm hS' using hS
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
  let V : ℕ → Ray → ℂ := fun n a =>
    match n with
    | 0 => 0
    | i+1 => ζ (G i a)
  have hVm : ∀ n, Measurable (V n) := fun n => by
    cases n with
    | zero => exact measurable_const
    | succ i => exact hζm.comp (hGm i)
  let Z : Ray → ℂ := fun a => V (Nat.find (hq a)) a
  have hZm : Measurable Z := by
    have hV : Measurable fun u : ℕ × Ray => V u.1 u.2 :=
      measurable_from_prod_countable_right hVm
    exact hV.comp ((measurable_find hq hqm).prodMk measurable_id)
  have key : ∀ᵐ a ∂P.map (rayA γ), InjOn (markLens k m a).project IGBlueprint.H ∧
      Z a ∈ IGBlueprint.H ∧ (markLens k m a).project (Z a) = m := by
    rw [← hA]
    refine ae_map_standard P' (fun y => (g y).1) (measurable_fst.comp hgm)
      (Subtype.val : goodRays → Ray) hι (hcont.mono fun y hy => ⟨⟨_, hy⟩, rfl⟩)
      (fun a => InjOn (markLens k m a).project IGBlueprint.H ∧
        Z a ∈ IGBlueprint.H ∧ (markLens k m a).project (Z a) = m) ?_
    have hGa' := ae_all_iff.2 hGa
    have hS'' := ae_all_iff.2 hS'
    have hgap := gap_injective (fp k) P' θ h' γ' hp hk4 hg' hd m
    filter_upwards [hm', hgap, hGa', hS'', hge] with y hmy hgy hGy hSy hy
    have e1 : (g y).1 = (γ' y 0).ground := by rw [hy]; rfl
    set a := (g y).1 with ha
    set l0 := markLens k m a with hl0
    have spec : l0.based (fp k) (π/2) a ∧ l0.scaled ∧ m ∈ l0.physical :=
      Classical.epsilon_spec hmy
    set i0 := sInf {j | planeList j ∈ l0.physical} with hi0
    have tag0 : N29_8.Tag (fp k) (π/2) a i0 l0 := ⟨spec.1, spec.2.1, hi0.symm⟩
    have heq : ∀ i l, N29_8.Tag (fp k) (π/2) a i l → EqOn (G i a) l.chart (closure half) :=
        fun i l hl => by
      rw [e1] at hl ⊢
      have hr := hGy i l (by rw [hθ0]; exact hl)
      intro u hu
      simp only [G, if_pos hu]
      exact hr.1 hu
    have hval : ∀ l : Lens, l.based (fp k) (π/2) a → l.valid := fun l hl => hl.1.1
    have c0 : c i0 a :=
      ⟨(hSy i0).2 ⟨l0, tag0⟩,
        (hW l0 (hval l0 spec.1) _ (heq i0 l0 tag0)).2 spec.2.2⟩
    have only : ∀ n, c n a → n = i0 := fun n hn => by
      obtain ⟨l, hl⟩ := (hSy n).1 hn.1
      have hml : m ∈ l.physical := (hW l (hval l hl.1) _ (heq n l hl)).1 hn.2
      have e : l.physical = l0.physical :=
        (hgy l (by rw [hθ0, ← e1]; exact hl.1)).2 l0 (by rw [hθ0, ← e1]; exact spec.1)
          hml spec.2.2
      rw [← hl.2.2, hi0, e]
    have hfind : Nat.find (hq a) = i0+1 := by
      rcases Nat.find_spec (hq a) with ⟨_, hno⟩ | ⟨i, hi, hci⟩
      · exact absurd ⟨i0, c0⟩ hno
      · rw [hi, only i hci]
    have hZ : Z a = ζ (G i0 a) := by
      show V (Nat.find (hq a)) a = _
      rw [hfind]
    have hinj : InjOn l0.project IGBlueprint.H :=
      (hgy l0 (by rw [hθ0, ← e1]; exact spec.1)).1
    rw [hZ]
    exact ⟨hinj, hζ l0 (hval l0 spec.1) hinj spec.2.2 _ (heq i0 l0 tag0)⟩
  refine ⟨(fun y : Ray × Curve => (y.2, Z y.1)) ⁻¹' {p : Curve × ℂ | Reaches p.1 p.2},
    measurableSet_reaches.preimage (measurable_snd.prodMk (hZm.comp measurable_fst)), ?_⟩
  have hmar : (rayChordLaw P k γ H' Φ).map Prod.fst = P.map (rayA γ) :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hrc
  rw [← hmar] at key
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable key] with y hy
  obtain ⟨hinj, hZH, hZp⟩ := hy
  show Reaches y.2 (Z y.1) ↔ ∃ u ∈ IGBlueprint.H, (markLens k m y.1).project u = m ∧ Reaches y.2 u
  constructor
  · exact fun hr => ⟨_, hZH, hZp, hr⟩
  · rintro ⟨u, hu, hum, hr⟩
    rwa [hinj hZH hu (hZp.trans hum.symm)]

/-! ## The assembly -/

theorem mark_event (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H' : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H' γ)
    (h29_7 : Banks29) (h29_8 : Graphs29)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧
      w-z ∈ f.physical)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (hΦ : Read P k (markLens k (w-z)) γ H' Φ) :
    ∃ E : Set (Ray × Curve), MeasurableSet E ∧
      {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)} =ᵐ[P]
        (fun x => (rayA γ x, chordP k γ H' Φ x)) ⁻¹' E := by
  obtain ⟨E, hE, hEae⟩ := above_measurable k P z h L R H' γ S h29_7 h29_8 (w-z) hm Φ hΦ
  refine ⟨E, hE, ?_⟩
  have ht : AEMeasurable (triple k γ H') P := triple_aemeasurable k P H' γ S.hk S.hc @h29_8
  have hrc : AEMeasurable (fun x => (rayA γ x, chordP k γ H' Φ x)) P :=
    (measurable_fst.comp_aemeasurable ht).prodMk
      (measurable_fst.comp_aemeasurable (hΦ.1.comp_aemeasurable ht))
  have h1 := ae_of_ae_map hrc hEae
  have h2 := ae_of_ae_map ht hΦ.2
  have h3 := ae_of_ae_map (measurable_fst.comp_aemeasurable ht) hm
  have h4 := mark_right_iff k P z w h L R γ
    (S.hae.mono fun x hx => ⟨hx.1, hx.2.1⟩) S.hg
  refine Filter.eventuallyEq_set.2 ?_
  obtain ⟨hchi, hper⟩ := flow_params k S.hk.1 S.hk.2
  have hd : (![π/2,3*π/2] : Fin 2 → ℝ) 1 - (![π/2,3*π/2] : Fin 2 → ℝ) 0 ∈
      Ioo 0 ((fp k).r/(fp k).σ) := by
    have e : (fp k).r/(fp k).σ = 2*π := by
      change (Seed.flow k 0 0).r / chi k = 2*π
      rw [hper, mul_div_assoc, div_self hchi.ne', mul_one]
    rw [e]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hstrip := ae_strip_companion (Lib.PlaneTurn.flow_good S.hk) S.hk.2 S.hc hd
  filter_upwards [h1, h2, h3, h4, ray_walls k P z h L R H' γ S, hstrip] with x hx1 hx2 hx3 hx4 hx5 hs
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hs
  obtain ⟨hA, hB, hA1, hU1, hUA, hD0, hinj, hlens⟩ := hx5
  set f := markLens k (w-z) (rayA γ x) with hf
  have hspec : f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled ∧ w-z ∈ f.physical :=
    Classical.epsilon_spec (p := fun g : Lens => g.based (fp k) (π/2) (rayA γ x) ∧ g.scaled ∧
      w-z ∈ g.physical) hx3
  have hchord : chordP k γ H' Φ x = f.transit (fp k) (3*π/2) (rayB γ x) := by
    show (Φ (triple k γ H' x)).1 = _
    rw [hx2]
    rfl
  obtain ⟨hgap, hq⟩ := hlens f hspec.1
  obtain ⟨hmaps, hside⟩ := chart_side k f (rayA γ x) (rayB γ x) hspec.1 hs hU1 hD0
  show w ∈ _ ↔ (rayA γ x, chordP k γ H' Φ x) ∈ E
  rw [hx1, hx4]
  show _ ↔ Above f (chordP k γ H' Φ x) (w-z)
  rw [hchord]
  have hshift : ∀ (g : ℝ → ℂ), (fun t => deck (-1) (g t)) =
      fun t => g t + (((-(2*π)) : ℝ) : ℂ) * Complex.I := by
    intro g
    funext t
    simp only [deck, fullTurn]
    push_cast
    ring
  have hshift1 : (fun t => deck 1 (Ray.logPath ⊤ (rayA γ x) t)) =
      fun t => Ray.logPath ⊤ (rayA γ x) t + (((2*π) : ℝ) : ℂ) * Complex.I := by
    funext t
    simp only [deck, fullTurn]
    push_cast
    ring
  have hup : ∀ v : ℂ, v ∈ upSet (fun t => deck (-1) (Ray.logPath ⊤ (rayB γ x) t)) ↔
      v + (((2*π) : ℝ) : ℂ) * Complex.I ∈ upSet (Ray.logPath ⊤ (rayB γ x)) := by
    intro v
    rw [hshift, N29_1.upSet_translate]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [N29_1.vshift_apply]
      convert hy using 1
      push_cast
      ring
    · intro hv
      refine ⟨_, hv, ?_⟩
      rw [N29_1.vshift_apply]
      push_cast
      ring
  have hdown : ∀ v : ℂ, v ∈ downSet (Ray.logPath ⊤ (rayA γ x)) ↔
      v + (((2*π) : ℝ) : ℂ) * Complex.I ∈
        downSet (fun t => deck 1 (Ray.logPath ⊤ (rayA γ x) t)) := by
    intro v
    rw [hshift1, IGBlueprint.Lib.N29_5.downSet_translate]
    constructor
    · intro hv
      exact ⟨v, hv, N29_1.vshift_apply _ _⟩
    · rintro ⟨y, hy, he⟩
      rw [N29_1.vshift_apply] at he
      rwa [← add_right_cancel he]
  have hexp : ∀ v : ℂ, Complex.exp (v + (((2*π) : ℝ) : ℂ) * Complex.I) = Complex.exp v := by
    intro v
    rw [show (((2*π) : ℝ) : ℂ) * Complex.I = 2 * (π : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_periodic v
  obtain ⟨u, hu, hue⟩ := hspec.2.2
  constructor
  · rintro ⟨v, ⟨hv1, hv2⟩, hve⟩
    have hv1' := (hup v).1 hv1
    have hv2' := (hdown v).1 hv2
    have huv : v + (((2*π) : ℝ) : ℂ) * Complex.I = u :=
      hinj ⟨hUA hv1', hv2'⟩ (hgap hu) (by rw [hexp, hve, hue])
    rw [huv] at hv1'
    obtain ⟨ζ, hζ, hlift, hreach⟩ := (hside u hu).1 hv1'
    refine ⟨ζ, hζ, ?_, hreach⟩
    show Complex.exp (f.liftMap ζ) = w - z
    rw [hlift, hue]
  · rintro ⟨ζ, hζ, hproj, hreach⟩
    set v := f.liftMap ζ with hv
    have hvd : v ∈ points f.dom := hmaps hζ
    have hvB : v ∈ upSet (Ray.logPath ⊤ (rayB γ x)) := (hside v hvd).2 ⟨ζ, hζ, hv.symm, hreach⟩
    have e : v - (((2*π) : ℝ) : ℂ) * Complex.I + (((2*π) : ℝ) : ℂ) * Complex.I = v := by ring
    refine ⟨v - (((2*π) : ℝ) : ℂ) * Complex.I, ⟨(hup _).2 ?_, (hdown _).2 ?_⟩, ?_⟩
    · rw [e]; exact hvB
    · rw [e]; exact (hgap hvd).2
    · rw [← hexp, e]
      exact hproj

end IGBlueprint.Lib.N34_4
