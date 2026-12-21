import IGBlueprint.Lib.N15_4CapTransfer
import IGBlueprint.InteriorTests
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N1_1Cond

/-! Node 27.1 (board draft, igc-c2), Part A route R2: positivity through the actual conditional joint
graph. InteriorTests (the first conjunct of the premise n25_6) gives, conditionally on the actual
absolute prefix at a stopping time, `o.tested N k J'` for the continuation cut at the inner cap edge,
jointly with the middle-cap field. `tested` includes `Equivalent J' (o.model.experiment N k)`, and
`o.model` is the identity launch. Lib `N15_4.experiment_hit_measure` computes the model mass of a
confined hit event as a chordal probability. So a positive chordal confined landing (n5_4) gives
positive conditional mass for the actual continuation. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem pos_of_equivalent {X : Type} [MeasurableSpace X] {μ ν : Measure X} (h : Equivalent μ ν)
    {S : Set X} (hS : 0 < ν S) : 0 < μ S :=
  pos_iff_ne_zero.2 fun h0 => hS.ne' (h.2 h0)

theorem model_eq_idLaunch (o : Opening) : o.model = N4_6.idLaunch o.word := rfl

/-- The confined hit event of `N15_4.experiment_hit_measure`. -/
def hitSet (K T : Set Sph) : Set Curve := {c | ∃ t ∈ unitInterval, c.run t ∈ K ∧ c.run '' Icc 0 t ⊆ T}

/-- **R2 transfer.** If the chordal model gives a confined hit positive probability, so does every
law `tested` against the identity launch. -/
theorem pos_of_tested {k : ℝ} (hk : 0 < k) {o : Opening} {N : Nest} (hN : N.valid)
    (hw : o.word.ready) {J' : Measure (Curve × Fld N.middle.inside)} (h : o.tested N k J')
    {K T : Set Sph} (hK : IsClosed K) (hT : IsClosed T) (hd : Disjoint T N.inner.edge.trace)
    (hpos : 0 < chordal k o.word (hitSet K T)) : 0 < J' (Prod.fst ⁻¹' hitSet K T) := by
  refine pos_of_equivalent h.1 ?_
  have e : (N4_6.idLaunch o.word).experiment N k (Prod.fst ⁻¹' hitSet K T) =
      chordal k o.word (hitSet K T) := N15_4.experiment_hit_measure hk hN hw hK hT hd
  rw [model_eq_idLaunch, e]
  exact hpos

/-- A confined landing is a confined hit of the closed landing set inside the closed confinement. -/
theorem confinedLanding_mem_hitSet {c : Curve} {J : Set ℝ} {T U : Region} {d : Prop}
    (h : ConfinedLanding c J T U d) : c ∈ hitSet (closure (realPt '' J)) (closure T) := by
  obtain ⟨t, ht, hJ, hT, -, -⟩ := h
  exact ⟨t, ⟨ht.1.le, ht.2⟩, subset_closure hJ, hT.trans subset_closure⟩

/-- n5_4's positivity, as the input `hpos` of `pos_of_tested`. -/
theorem pos_hitSet_of_positive {μ : Measure Curve} {J : Set ℝ} {T U : Region} {d : Prop}
    (h : Positive μ {c | ConfinedLanding c J T U d}) :
    0 < μ (hitSet (closure (realPt '' J)) (closure T)) := by
  obtain ⟨B, -, hB, hpos⟩ := h
  exact hpos.trans_le (measure_mono fun c hc => confinedLanding_mem_hitSet (hB hc))

/-- **The conditional joint graph of one cap.** `tested` supplies one measurable decoder `G` of the
middle-cap field that recovers (i) the actual continuation cut at the inner edge, almost surely under
the tested law, (ii) the identity-launch chordal segment, and (iii) the segment of every valid launch
matching the model on the outer cap. (iii) is how a corridor launch and the actual ray share a step
decoder on each cap of the cover. -/
theorem tested_decoder {o : Opening} {N : Nest} {k : ℝ} {J' : Measure (Curve × Fld N.middle.inside)}
    (h : o.tested N k J') :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧ (∀ᵐ x ∂J', G x.2 = x.1) ∧
      (∀ᵐ x ∂paired k o.word, G (o.model.localField N k x.2) = o.model.segment N x.1) ∧
      ∀ B : Launch, B.valid N → o.model.matchesOn N k B →
        ∀ᵐ x ∂paired k B.word, G (B.localField N k x.2) = B.segment N x.1 := by
  obtain ⟨-, G, hG, hJ, hmod, hB⟩ := h
  exact ⟨G, hG, hJ, hmod.1, fun B hBv hBm => (hB B hBv hBm).1⟩

/-- **A fixed decoder recovers the actual continuation.** If a fixed measurable `D` recovers the
identity-launch segment from its local field almost surely under the paired law (the paired graph),
then `D` recovers the actual continuation almost surely under every law tested against that
launch. The existential decoder `G` of `tested` agrees with `D` on the model experiment, hence on
the tested law by absolute continuity. This replaces the per-point `G` by one measurable `D`, as in
the lead's kernel route. -/
theorem decoder_eq_of_tested {k : ℝ} (hk : 0 < k) {o : Opening} {N : Nest} (hN : N.valid)
    (hw : o.word.ready) {J' : Measure (Curve × Fld N.middle.inside)} (h : o.tested N k J')
    {D : Fld N.middle.inside → Curve} (hD : Measurable D)
    (hDmod : ∀ᵐ x ∂paired k o.word,
      D ((N4_6.idLaunch o.word).localField N k x.2) = (N4_6.idLaunch o.word).segment N x.1) :
    ∀ᵐ x ∂J', D x.2 = x.1 := by
  obtain ⟨hEq, G, hG, hJ, hmod, -⟩ := h
  have hf := N4_1.experiment_aemeasurable hN (N4_6.idLaunch_valid hN hw) hk
  have hS : MeasurableSet {p : Curve × Fld N.middle.inside | G p.2 = D p.2} :=
    measurableSet_eq_fun (hG.comp measurable_snd) (hD.comp measurable_snd)
  have hE : ∀ᵐ p ∂(o.model.experiment N k), G p.2 = D p.2 := by
    rw [model_eq_idLaunch, Launch.experiment, ae_map_iff hf hS]
    filter_upwards [hmod.1, hDmod] with x h1 h2
    exact h1.trans h2.symm
  have hJ2 : ∀ᵐ p ∂J', G p.2 = D p.2 := hEq.1.ae_le hE
  filter_upwards [hJ, hJ2] with p h1 h2
  exact h2.symm.trans h1

/-- **Integrating fiberwise decoder identities.** If, for every conditioning value `x` in a
measurable admissible set `A` and every conditional law `ν` passing the test `R`, the decoder
`D x` recovers the curve component of the reading `φ x` almost surely under `ν.map (φ x)`, then
along the disintegration the decoder recovers it almost surely. The reading map and the decoder
are jointly measurable in the conditioning value. -/
theorem ae_decoder_of_conditional {Ω X Y W : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace W] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {R : X → Measure Y → Prop} (hC : Conditional P F G R)
    {A : Set X} (hA : MeasurableSet A) {φ : X → Y → Curve × W}
    (hφ : Measurable fun z : X × Y => φ z.1 z.2) {D : X → W → Curve}
    (hD : Measurable fun z : X × W => D z.1 z.2)
    (h : ∀ x ν, R x ν → x ∈ A → ∀ᵐ c ∂ν.map (φ x), D x c.2 = c.1) :
    ∀ᵐ ω ∂P, F ω ∈ A → D (F ω) (φ (F ω) (G ω)).2 = (φ (F ω) (G ω)).1 := by
  have hD' : Measurable fun z : X × Y => D z.1 (φ z.1 z.2).2 :=
    hD.comp (measurable_fst.prodMk (measurable_snd.comp hφ))
  have hE : MeasurableSet {z : X × Y | z.1 ∈ A → D z.1 (φ z.1 z.2).2 = (φ z.1 z.2).1} :=
    MeasurableSet.imp (measurable_fst hA) (measurableSet_eq_fun hD' (measurable_fst.comp hφ))
  refine N1_1.ae_of_conditional hC hE fun x ν hR => ?_
  by_cases hx : x ∈ A
  · have hφx : Measurable (φ x) := hφ.comp (measurable_const.prodMk measurable_id)
    have hDx : Measurable (D x) := hD.comp (measurable_const.prodMk measurable_id)
    have hS : MeasurableSet {c : Curve × W | D x c.2 = c.1} :=
      measurableSet_eq_fun (hDx.comp measurable_snd) measurable_fst
    have := h x ν hR hx
    rw [ae_map_iff hφx.aemeasurable hS] at this
    filter_upwards [this] with y hy _
    exact hy
  · exact Filter.Eventually.of_forall fun y hA' => absurd hA' hx

/-- **Integrating fiberwise decoder identities, a.e.-measurable reading.** As
`ae_decoder_of_conditional`, but the reading map need only be a.e.-measurable for the joint law of
(conditioning value, conditioned variable). The joint law is `(P.map F) ⊗ₘ κ` with `κ = K` a.e.
(`N1_1.map_pair_eq_compProd`), so the reading agrees with a measurable version on almost every
fiber. This is the form available for the ray reading `fromExit`, whose measurability is known
only almost surely (code representatives). -/
theorem ae_decoder_of_conditional_ae {Ω X Y W : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace W] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {R : X → Measure Y → Prop} (hC : Conditional P F G R)
    {A : Set X} (hA : MeasurableSet A) {φ : X → Y → Curve × W}
    (hφ : AEMeasurable (fun z : X × Y => φ z.1 z.2) (P.map fun ω => (F ω, G ω)))
    {D : X → W → Curve} (hD : Measurable fun z : X × W => D z.1 z.2)
    (h : ∀ x ν, R x ν → x ∈ A → ∀ᵐ c ∂ν.map (φ x), D x c.2 = c.1) :
    ∀ᵐ ω ∂P, F ω ∈ A → D (F ω) (φ (F ω) (G ω)).2 = (φ (F ω) (G ω)).1 := by
  obtain ⟨K, hG, hR⟩ := hC
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  obtain ⟨φ', hφ', heq⟩ := hφ
  have hfib : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂κ x, φ x y = φ' (x, y) := by
    rw [hlaw] at heq
    exact Measure.ae_ae_of_ae_compProd heq
  have hD' : Measurable fun z : X × Y => D z.1 (φ' z).2 :=
    hD.comp (measurable_fst.prodMk (measurable_snd.comp hφ'))
  have hE : MeasurableSet {z : X × Y | z.1 ∈ A → D z.1 (φ' z).2 = (φ' z).1} :=
    MeasurableSet.imp (measurable_fst hA) (measurableSet_eq_fun hD' (measurable_fst.comp hφ'))
  have hmain : ∀ᵐ ω ∂P, (F ω, G ω) ∈ {z : X × Y | z.1 ∈ A → D z.1 (φ' z).2 = (φ' z).1} := by
    refine N1_1.ae_of_given hG hE ?_
    filter_upwards [hR, hfib, hκK] with x hRx hfx hκx
    by_cases hx : x ∈ A
    · have hφx : Measurable fun y => φ' (x, y) := hφ'.comp (measurable_const.prodMk measurable_id)
      have hDx : Measurable (D x) := hD.comp (measurable_const.prodMk measurable_id)
      have hS : MeasurableSet {c : Curve × W | D x c.2 = c.1} :=
        measurableSet_eq_fun (hDx.comp measurable_snd) measurable_fst
      have hmap : (K x).map (φ x) = (K x).map fun y => φ' (x, y) := by
        rw [← hκx]
        exact Measure.map_congr hfx
      have := h x (K x) hRx hx
      rw [hmap, ae_map_iff hφx.aemeasurable hS] at this
      filter_upwards [this] with y hy _
      exact hy
    · exact Filter.Eventually.of_forall fun y hA' => absurd hA' hx
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hG.1.prodMk hG.2.1
  have heqP : ∀ᵐ ω ∂P, φ (F ω) (G ω) = φ' (F ω, G ω) := ae_of_ae_map hFG heq
  filter_upwards [hmain, heqP] with ω hω he hA'
  rw [he]
  exact hω hA'

end IGBlueprint.Lib.N27_1
