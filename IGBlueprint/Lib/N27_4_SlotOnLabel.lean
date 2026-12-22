import IGBlueprint.Lib.N27_4_AuxOnLabel
import IGBlueprint.Lib.N27_4_ReadOnLabel
import IGBlueprint.Lib.N27_4_SlotActive
import IGBlueprint.Lib.N27_4_SlotDominated
import IGBlueprint.Lib.N27_4_WallLaunch
import IGBlueprint.Lib.N27_4_WallLift
import IGBlueprint.Lib.N27_4_WallOrigin

/-! The slot reading on almost every label (Node 27.4, card 198). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slot_on_label {k x θ c d δ : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k)
    {W : Window} (hw : W ≤ hWin) {N : Nest} (hN : N.valid) (hδ : 0 < δ)
    (hn : N.outer.flat ⊆ Ioo (-δ) δ)
    (hsub : (fun z => z + (x : ℂ)) '' points N.middle.inside ⊆ points W)
    {w : Word} (hr : w.ready) {J : Fld N.middle.inside → Curve} (hm : Measurable J)
    (hj : (N4_6.idLaunch w).agreement N k J) {μ : Measure (Fld W)}
    (hlaw : μ.map (slotField W N x θ k) = openingLaw k N (N4_6.idLaunch w))
    {Q : Measure HField} {T : HField → Fld W} (ht : AEMeasurable T Q) (hac : Q.map T ≪ μ)
    {G E : Set HField} {F : HField → ℂ → ℂ} {C : HField → Curve}
    (hE : SlotTest G E N δ F (J ∘ slotField W N x θ k ∘ T) C)
    {a : Stage} (ha : InnerStage a) {s : ℝ≥0} (hs : 0 < s) (hK : IsHPHull (fillH (a.track s)))
    {f : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H)
    (hl : Lift H f α) (hf : MapsTo f H (H \ fillH (a.track s))) (hc : c + θ * chi k = d)
    (hx : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (a.η s))) (hb : WallTest δ (cutTransition a s f x))
    (hmatch : (N4_6.idLaunch w).matchesOn N k (bareCut a s f α x))
    {A : HField → Stage}
    (haux : HasAuxRead k N (bareCut a s f α x) Q
      (fun h => cutFuture k s (A h, shift h d)))
    (hgood : ∀ᵐ h ∂Q, h ∈ G ∧ C h = (A h).liftedFuture s ∧
      F h = cutTransition a s f x ∧ T h = coordField W f α (chi k) (shift h c) ∧
      InnerStage (A h) ∧ (A h).track s = a.track s ∧ (A h).W s = a.W s) :
    ∀ᵐ h ∂Q, h ∈ E := by
  obtain ⟨hTd, hTi, hTH, hTl⟩ := cutTransition_analytic hK hd hi hl hf x
  have hT0 := cutTransition_zero ha hs hf hx
  obtain ⟨hXv, -, hXlim⟩ := wall_launch hN hδ hn hTd hTi hTH hTl hT0 hb N4_6.ready_bare
  have hXv' : (bareCut a s f α x).valid N := hXv
  obtain ⟨hag, hmV, hacV⟩ := slot_dominated hN hk h41 hr hXv' hmatch hm hj hsub hlaw ht hac
  have hloc : ∀ᵐ h ∂Q, (bareCut a s f α x).localField N k (cutFuture k s (A h, shift h d)).2 =
      (slotField W N x θ k ∘ T) h := by
    filter_upwards [hgood] with h hh
    obtain ⟨-, -, -, hTh, hAi, hAt, hAW⟩ := hh
    have hbare : bareCut (A h) s f α x = bareCut a s f α x := by
      have e1 : cutTransition (A h) s f x = cutTransition a s f x := by
        funext z
        simp only [cutTransition, hAt, hAW]
      have e2 : postCutArg (A h) s f α x = postCutArg a s f α x := by
        funext z
        simp only [postCutArg, hAt]
      simp only [bareCut, e1, e2]
    have hfA : MapsTo f H (H \ fillH ((A h).track s)) := by
      rw [hAt]
      exact hf
    have key := slot_active (k := k) (θ := θ) hN hw hsub hAi hs hd hi hl hfA hc h
    rw [hbare] at key
    change (bareCut a s f α x).localField N k ((A h).active k (shift h d) s) =
      slotField W N x θ k (T h)
    rw [hTh]
    exact key
  have hread := read_on_label hk hN hXv' hag haux hmV hloc hacV
  obtain ⟨M, Y, J', -, -, -, -, -, -, haux'⟩ := haux
  obtain ⟨-, -, -, hE2⟩ := hE
  filter_upwards [hgood, hread, haux'] with h h1 h2 h3
  obtain ⟨hG, hC, hF, -, -, -, -⟩ := h1
  obtain ⟨hst, htr, -⟩ := h3
  have hC' : C h = (cutFuture k s (A h, shift h d)).1 := hC
  have hwF : WallTest δ (F h) := by
    rw [hF]
    exact hb
  have hstC : (C h).start = pt 0 := by
    rw [hC']
    exact hst
  have htrC : (C h).trace ⊆ closure half := by
    rw [hC']
    exact htr
  refine (hE2 h hG hwF hstC htrC _ hXv' fun z hz => ?_).2 ?_
  · obtain ⟨q1, q2⟩ := hXlim z hz
    refine ⟨q1, ?_⟩
    rw [hF]
    exact q2
  · rw [hC']
    exact h2

end IGBlueprint.Lib.N27_4
