import IGBlueprint.Lib.N78_MziExp
import IGBlueprint.Lib.N78_MziHld
import IGBlueprint.Lib.N78_MyvLaw

/-!
# Node 78.1, `WorldStepC joinedH`: the experiment for one held path

`FCond`: a condition on the field, by the colour `j`, the near side `n` and the two seeds. `Reads F`: the landing with gap zero of both rays of the pockets gives `F`.
`both_eval`: `expBoth` is a function of the two traversals. **`mean_leB`**: for one held path its mean over the moving path is at most the law of the lines of ONE field on `F`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mzi
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N5_2Fin (pst pst_valid)
open IGBlueprint.Lib.N64_3Fin (Good ae_good)
open IGBlueprint.Lib.N78_Mlp (twoLaw pair_law)
open IGBlueprint.Lib.N78_Mof hiding Gd ae_gd
open IGBlueprint.Lib.N78_Msm (AeGiven pocketRay imR lands_null seed_one)
open IGBlueprint.Lib.N78_Mxv hiding trav_dom

attribute [-instance] IGBlueprint.curveTopology
attribute [local irreducible] seedCurve graphPath Ray.limitPath Curve.through

/-- A condition on the field `h`, by the held colour `j`, the near side `n`, the moving seed and the held seed. -/
abbrev FCond := PairParameters → Bool → Bool → ℂ → ℂ → HField → Prop

/-- **What the general lemma asks of a condition**: it is null measurable, and it holds when the rays of the two pockets (the moving one of angle zero, the held one of angle
`turn`) both land with gap zero. -/
structure Reads (F : FCond) : Prop where
  meas : ∀ p : PairParameters, p.good → ∀ (j n : Bool) (z₁ z₂ : ℂ), z₁ ∈ H → z₂ ∈ H → NullMeasurableSet {h | F p j n z₁ z₂ h} ((movingWord p j).field p.q)
  holds : ∀ p : PairParameters, p.good → ∀ (j n : Bool) (z₁ z₂ : ℂ), z₁ ∈ H → z₂ ∈ H → AeGiven p j fun X h =>
    ∀ (c₁ : (pocketOf X z₁).ofChord X) (c₂ : (pocketOf X z₂).ofChord X), Cnd n X z₁ → Cnd (!n) X z₂ →
      LandsGapZero (pocketSeed X z₁) (!n) (pocketRay p.q (movingWord p j) X z₁ c₁ h) →
      LandsGapZero (pocketSeed X z₂) (!n) (wallRay p.q (turn p j (flag j (!n))) (movingWord p j) X z₂ c₂ h) → F p j n z₁ z₂ h

theorem side_of {n : Bool} {X : Curve} {z : ℂ} (h : Cnd n X z) : (pocketOf X z).side = if n then Side.right else Side.left := by
  have h1 : pocketAt X z (pocketOf X z) := Classical.epsilon_spec h.1
  have h2 := (Msc.onRight_iff h1).symm.trans h.2
  cases n
  · cases h : (pocketOf X z).side <;> simp_all
  · exact h2.2 rfl

/-- The event of the two rays. -/
def Ldb (u₁ u₂ : ℂ) (pos : Bool) (f₁ f₂ : Ray → Curve) (l₁ l₂ : Lens) (B : Set Four) (X X' : Curve) : Set (Ray × Ray) :=
  {γ | LandsGapZero u₁ pos γ.1 ∧ LandsGapZero u₂ pos γ.2 ∧ (X, (f₁ γ.1).map (atInfinity l₁.project), (f₂ γ.2).map (atInfinity l₂.project), X') ∈ B}

/-- The integrand of the experiment over the traversals. -/
def PsiB (p : PairParameters) (j n : Bool) (sm sh : ℂ) (B : Set Four) (q : Curve) (x : Curve × Curve) : ℝ≥0∞ :=
  if Cnd n x.1 (gapSeed (heldLift q) sm) ∧ Cnd (!n) x.2 (gapSeed (heldLift q) sh) then
    ((sideRayLaw p (flag j n) (!j) (pocketSeed x.1 (gapSeed (heldLift q) sm))).prod (sideRayLaw p (flag j (!n)) j (pocketSeed x.2 (gapSeed (heldLift q) sh))))
      (Ldb (pocketSeed x.1 (gapSeed (heldLift q) sm)) (pocketSeed x.2 (gapSeed (heldLift q) sh)) (!n) (imR x.1 (gapSeed (heldLift q) sm))
        (imR x.2 (gapSeed (heldLift q) sh)) (gapLens (heldLift q) sm) (gapLens (heldLift q) sh) B x.1 x.2)
  else 0

/-- **The experiment for one pair**, from the traversals. -/
theorem both_eval {p : PairParameters} (hp : p.good) {j n : Bool} {sm sh : ℂ} {B : Set Four}
    {x : DirectedPair} (h₁ : Sde n sm (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))))
    (h₂ : Sde (!n) sh (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))))
    (t₁ : Trv p j n (lensPair j sm sh x).1) (t₂ : Trv p j (!n) (lensPair j sm sh x).2) :
    expBoth p j n sm sh B x = PsiB p j n sm sh B (pr x j) (lensPair j sm sh x) := by
  unfold expBoth PsiB
  dsimp only
  set a := heldLift (pr x j) with ha
  set b := relativeLift a (pr x (!j)) with hb
  have ex : lensPair j sm sh x = ((gapLens a sm).traversal b.packedLine, (gapLens a sh).traversal b.packedLine) := rfl
  rw [ex] at t₁ t₂ ⊢
  obtain ⟨i₁, r₁⟩ := h₁
  obtain ⟨i₂, r₂⟩ := h₂
  by_cases hC : (∃ l, sideLensProp (sidePair a b n).1 (sidePair a b n).2 sm l) ∧ (∃ l, sideLensProp (sidePair a b (!n)).1 (sidePair a b (!n)).2 sh l)
  · rw [ite_eq_left hC, ite_eq_left ⟨i₁.1 hC.1, i₂.1 hC.2⟩]
    obtain ⟨u₁, s₁, m₁⟩ := r₁ hC.1
    obtain ⟨u₂, s₂, m₂⟩ := r₂ hC.2
    obtain ⟨a1, -, -, a4⟩ := side_ray hp (j := j) (near := n) (c := !j) (θ := 0) (by rw [add_zero]) t₁.1 t₁.2 (i₁.1 hC.1).1 s₁ m₁
    obtain ⟨b1, -, -, b4⟩ := side_ray hp (j := j) (near := !n) (c := j) (θ := turn p j (flag j (!n))) (by unfold turn; ring) t₂.1 t₂.2 (i₂.1 hC.2).1 s₂ m₂
    rw [u₁, u₂]
    refine measure_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a4, Measure.quasiMeasurePreserving_snd.ae b4] with γ c1 c2
    refine propext (and_congr_right fun _ => and_congr_right fun _ => ?_)
    rw [← c1.2, ← c2.2]
    rfl
  · rw [ite_eq_right hC, ite_eq_right fun h => hC ⟨i₁.2 h.1, i₂.2 h.2⟩]

/-- `lensPair` of a pair is `obs`, and the traversals are good. -/
theorem fibre_both {p : PairParameters} (hp : p.good) (j n : Bool) {sm sh : ℂ}
    {q : Curve} (h₁ : ∃ l, gapLensProp (heldLift q) sm l) (h₂ : ∃ l, gapLensProp (heldLift q) sh l) {M : Measure Curve} [IsProbabilityMeasure M]
    (h : pairComponents (par p j) q M) :
    ∀ᵐ Y ∂M, ∀ B, expBoth p j n sm sh B (mk j (q, Y)) = PsiB p j n sm sh B q (N78_Mlp.obs sm sh q Y) := by
  obtain ⟨g₁, z₁, y₁⟩ := gap_spec h₁
  obtain ⟨g₂, z₂, y₂⟩ := gap_spec h₂
  obtain ⟨m, e⟩ := pair_law h h₁ h₂
  rw [(par_word p j).1, (par_word p j).2] at e
  have htr : ∀ᵐ x ∂twoLaw (chordal p.q (movingWord p j)) q sm sh, Trv p j n x.1 ∧ Trv p j (!n) x.2 := by
    have a1 := ae_trv hp j n
    have a2 := ae_trv hp j (!n)
    obtain ⟨-, -, -, hχ, -⟩ := exists_ker hp j
    unfold twoLaw
    split_ifs
    · have hdm : Measurable fun X : Curve => (X, X) := measurable_id.prodMk measurable_id
      have he : MeasurableEmbedding fun X : Curve => (X, X) := hdm.measurableEmbedding fun a b h => congrArg Prod.fst h
      exact he.ae_map_iff.2 (a1.and a2)
    · exact (Measure.quasiMeasurePreserving_fst.ae a1).and (Measure.quasiMeasurePreserving_snd.ae a2)
  rw [← e] at htr
  filter_upwards [h.2.2.2, ae_of_ae_map m htr] with Y hY t B
  obtain ⟨e1, e2⟩ := pr_mk j (q, Y)
  dsimp only at e1 e2
  have hc : N77_2Fin.Core (heldLift q).pos (relativeLift (heldLift q) Y).pos := N77_2Fin.core_of_ordered hY.1
  obtain ⟨χ₁, T₁⟩ := Msc.exists_tra hc g₁.1
  obtain ⟨χ₂, T₂⟩ := Msc.exists_tra hc g₂.1
  have el : lensPair j sm sh (mk j (q, Y)) = N78_Mlp.obs sm sh q Y := by
    unfold lensPair N78_Mlp.obs
    dsimp only
    rw [e1, e2]
  have := both_eval (x := mk j (q, Y)) (j := j) (n := n) (sm := sm) (sh := sh) (B := B) hp
    (by rw [e1, e2]; exact Msc.side_chart hc g₁.1 T₁ z₁ y₁ n) (by rw [e1, e2]; exact Msc.side_chart hc g₂.1 T₂ z₂ y₂ (!n))
    (by rw [el]; exact t.1) (by rw [el]; exact t.2)
  rw [this, el, e1]

/-! ### One field -/

/-- The law of the ray of angle `θ` of the pocket, and its image. -/
theorem wall_law {p : PairParameters} (hp : p.good) {j n c' : Bool} {θ : ℝ} (hθ : rayAngle p (flag j n) c' = rayAngle p (flag j n) (!j) + θ) {c : Curve} {z : ℂ}
    (hz : z ∈ H) {μ : Measure HField} [IsProbabilityMeasure μ] (hP : PocketFields p.q (movingWord p j) c μ)
    (hG : ∀ᵐ h ∂μ, Good p.q θ (N7_1H.stepsOf p.q (movingWord p j)) z h) (hc : Cnd n c z) (hc1 : (pocketOf c z).ofChord c) :
    Measurable ((pocketOf c z).inPocket p.q) ∧ Measurable (halfRay p.q θ (pst hc1 (movingWord p j) p.q) (pocketSeed c z)) ∧
      μ.map (wallRay p.q θ (movingWord p j) c z hc1) = sideRayLaw p (flag j n) c' (pocketSeed c z) ∧
      ∀ᵐ h ∂μ, imR c z (wallRay p.q θ (movingWord p j) c z hc1 h) = (seedCurve p.q (movingWord p j) z θ h).through c.trace := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hw := N78_Mpk.moving_legal hp j
  obtain ⟨-, hu, huz⟩ := N78_Mpk.at_spec hc.1
  obtain ⟨hm, hl⟩ := N79_1Cov.law_pocket hc1 (movingWord p j) (hP.1 _ ⟨hc1, Or.inr (Or.inl hw)⟩)
  have hv := N43_2Fin.version (θ := θ) hk (pst_valid hc1 (movingWord p j) p.q) hu
  refine ⟨hm, hv.1, ?_, ?_⟩
  · have hl2 := N78_Mpk.half_law hv
    have hm2 := pocketMeanStep p hp j n c (pocketOf c z) hc1 (side_of hc)
    have e : (pst hc1 (movingWord p j) p.q).law.map (halfRay p.q θ (pst hc1 (movingWord p j) p.q) (pocketSeed c z)) =
        sideRayLaw p (flag j n) c' (pocketSeed c z) := by
      unfold sideRayLaw
      rw [N43_3Fin.maximal_congr (m' := fun v => (pst hc1 (movingWord p j) p.q).mean (v + pocketSeed c z) + θ * (Seed.flow p.q 0 0).σ) fun v hv => ?_]
      · rw [← hl2.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hl2.1]
        rfl
      · show _ + _ * chi p.q = _ + θ * chi p.q
        rw [← N78_Mpk.pocketMean_eq hc1, hm2 _ (N25_1Fin.mem_around.1 hv), hθ]
        ring
    rw [← e, ← hl, Measure.map_map hv.1 hm]
    rfl
  · have h1 := N78_Mpk.pocket_curve (w := movingWord p j) (θ := θ) hk hz hc1 hu huz
    rw [← hl] at h1
    filter_upwards [ae_of_ae_map hm.aemeasurable h1, hG] with h a1 a3
    rw [N78_Mpk.seedCurve_eq hz, a1 h rfl a3]
    rfl

/-- The event of the lines of one field on `F`. -/
def Fst (F : FCond) (p : PairParameters) (j n : Bool) (l₁ l₂ : Lens) (z₁ z₂ : ℂ) (B : Set Four) : Set HField :=
  {h | F p j n z₁ z₂ h} ∩ {h | (graphPath p.q (movingWord p j) h, (stp p.q (movingWord p j) 0 z₁ h).map (atInfinity l₁.project),
    (stp p.q (movingWord p j) (turn p j (flag j (!n))) z₂ h).map (atInfinity l₂.project), graphPath p.q (movingWord p j) h) ∈ B}

variable {F : FCond} {p : PairParameters} {j n : Bool} {z₁ z₂ : ℂ} {l₁ l₂ : Lens} {B : Set Four}

theorem fst_null (hF : Reads F) (hp : p.good) (hz₁ : z₁ ∈ H) (hz₂ : z₂ ∈ H) (hl₁ : ContinuousOn l₁.chart (closure half))
    (hl₂ : ContinuousOn l₂.chart (closure half)) (hB : MeasurableSet B) : NullMeasurableSet (Fst F p j n l₁ l₂ z₁ z₂ B) ((movingWord p j).field p.q) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hGm : Measurable (graphPath p.q (movingWord p j)) := (N78_Mpk.given_chord ⟨hp.1.1, hp.1.2.le⟩ (N5_2.ready_of_legal (N78_Mpk.moving_legal hp j))).1
  exact (hF.meas p hp j n z₁ z₂ hz₁ hz₂).inter
    ((hGm.aemeasurable.prodMk ((aem_stp hk hGm hz₁ hl₁).prodMk ((aem_stp hk hGm hz₂ hl₂).prodMk hGm.aemeasurable))).nullMeasurable hB)

/-- **One field**: for almost every chord the experiment is at most the law of the field given the chord, on `F`. -/
theorem one_field (hF : Reads F) (hp : p.good) (hz₁ : z₁ ∈ H) (hz₂ : z₂ ∈ H) (hl₁ : ContinuousOn l₁.chart (closure half))
    (hl₂ : ContinuousOn l₂.chart (closure half)) (hB : MeasurableSet B) :
    ∃ G : Curve → ℝ≥0∞, AEMeasurable G (chordal p.q (movingWord p j)) ∧
      ∫⁻ c, G c ∂chordal p.q (movingWord p j) = ((movingWord p j).field p.q) (Fst F p j n l₁ l₂ z₁ z₂ B) ∧
      ∀ᵐ c ∂chordal p.q (movingWord p j), Cnd n c z₁ → Cnd (!n) c z₂ →
        ((sideRayLaw p (flag j n) (!j) (pocketSeed c z₁)).prod (sideRayLaw p (flag j (!n)) j (pocketSeed c z₂)))
          (Ldb (pocketSeed c z₁) (pocketSeed c z₂) (!n) (imR c z₁) (imR c z₂) l₁ l₂ B c c) ≤ G c := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hw := N78_Mpk.moving_legal hp j
  obtain ⟨κ, hκ, hν, hχ, hc⟩ := exists_ker hp j
  have hD := fst_null (j := j) (n := n) hF hp hz₁ hz₂ hl₁ hl₂ hB
  have hG₁ := (N78_Mpk.seed_good hk (movingWord p j) hz₁ 0).1
  have hG₂ := (N78_Mpk.seed_good hk (movingWord p j) hz₂ (turn p j (flag j (!n)))).1
  have hM' := hF.holds p hp j n z₁ z₂ hz₁ hz₂ κ hκ hν hc
  rw [hν] at hG₁ hG₂ hD ⊢
  obtain ⟨m1, m2, -⟩ := mix _ hD
  refine ⟨_, m1, m2.symm, ?_⟩
  filter_upwards [hc, Measure.ae_ae_of_ae_comp hG₁, Measure.ae_ae_of_ae_comp hG₂, hM', ae_trv hp j n, ae_trv hp j (!n)] with c ⟨a1, a2⟩ a3 a4 a5 t₁ t₂
  intro c1 c2
  obtain ⟨hof₁, hu₁, -⟩ := N78_Mpk.at_spec c1.1
  obtain ⟨hof₂, hu₂, -⟩ := N78_Mpk.at_spec c2.1
  obtain ⟨b1, b2, b3, b4⟩ := wall_law hp (c' := !j) (θ := 0) (by rw [add_zero]) hz₁ a2 a3 c1 hof₁
  obtain ⟨d1, d2, d3, d4⟩ := wall_law hp (c' := j) (θ := turn p j (flag j (!n))) (by unfold turn; ring) hz₂ a2 a4 c2 hof₂
  have h1 := a2.2 2 ![pocketOf c z₁, pocketOf c z₂] (fun i => by
      fin_cases i
      · exact ⟨hof₁, Or.inr (Or.inl hw)⟩
      · exact ⟨hof₂, Or.inr (Or.inl hw)⟩) (fun i j h => by
      have hne := dom_ne c1.1 c2.1 c1.2 c2.2
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd h hne
      · exact absurd h.symm hne
      · rfl)
  have h2 : IndepFun ((pocketOf c z₁).inPocket p.q) ((pocketOf c z₂).inPocket p.q) (κ c) := h1.indepFun (i := 0) (j := 1) (by decide)
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map (b2.comp b1).aemeasurable (d2.comp d1).aemeasurable).1 (h2.comp b2 d2)
  set L₁ := sideRayLaw p (flag j n) (!j) (pocketSeed c z₁) with hL₁
  set L₂ := sideRayLaw p (flag j (!n)) j (pocketSeed c z₂) with hL₂
  set Z : HField → Ray × Ray := fun h => (wallRay p.q 0 (movingWord p j) c z₁ hof₁ h, wallRay p.q (turn p j (flag j (!n))) (movingWord p j) c z₂ hof₂ h) with hZ
  have hZm : Measurable Z := (b2.comp b1).prodMk (d2.comp d1)
  have hZl : (κ c).map Z = L₁.prod L₂ := h3.trans (by rw [← b3, ← d3]; rfl)
  obtain ⟨p1, q1, -, r1⟩ := side_ray hp (j := j) (near := n) (c := !j) (θ := 0) (S := fun v => l₁.project (localCoord (pocketOf c z₁).chart v)) (G := l₁.project)
    (by rw [add_zero]) t₁.1 t₁.2 c1.1 (side_of c1) fun _ _ => rfl
  obtain ⟨p2, q2, -, r2⟩ := side_ray hp (j := j) (near := !n) (c := j) (θ := turn p j (flag j (!n))) (S := fun v => l₂.project (localCoord (pocketOf c z₂).chart v))
    (G := l₂.project) (by unfold turn; ring) t₂.1 t₂.2 c2.1 (side_of c2) fun _ _ => rfl
  have q1' : AEMeasurable (imR c z₁) L₁ := q1
  have q2' : AEMeasurable (imR c z₂) L₂ := q2
  have q3 : AEMeasurable (fun y : Ray × Ray => imR c z₁ y.1) (L₁.prod L₂) := q1'.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have q4 : AEMeasurable (fun y : Ray × Ray => imR c z₂ y.2) (L₁.prod L₂) := q2'.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hE : NullMeasurableSet (Ldb (pocketSeed c z₁) (pocketSeed c z₂) (!n) (imR c z₁) (imR c z₂) l₁ l₂ B c c) (L₁.prod L₂) := by
    have k1 := (lands_null hp (flag j n) (!j) (!n) (seed_one c1.1)).preimage (Measure.quasiMeasurePreserving_fst (μ := L₁) (ν := L₂))
    have k2 := (lands_null hp (flag j (!n)) j (!n) (seed_one c2.1)).preimage (Measure.quasiMeasurePreserving_snd (μ := L₁) (ν := L₂))
    have k3 := aem_map (μ := L₁.prod L₂) (c := fun y => imR c z₁ y.1) hl₁ q3
      (Measure.quasiMeasurePreserving_fst.ae (r1.mono fun γ h => h.1))
    have k4 := aem_map (μ := L₁.prod L₂) (c := fun y => imR c z₂ y.2) hl₂ q4
      (Measure.quasiMeasurePreserving_snd.ae (r2.mono fun γ h => h.1))
    exact k1.inter (k2.inter (((aemeasurable_const (b := c)).prodMk (k3.prodMk (k4.prodMk (aemeasurable_const (b := c))))).nullMeasurable hB))
  rw [← hZl] at hE ⊢
  rw [Measure.map_apply₀ hZm.aemeasurable hE]
  refine measure_mono_ae ?_
  filter_upwards [a1, b4, d4, a5] with h e1 e2 e3 e4 hh
  obtain ⟨x1, x2, x3⟩ := hh
  refine ⟨e4 hof₁ hof₂ c1 c2 x1 x2, ?_⟩
  show (graphPath p.q (movingWord p j) h, (stp p.q (movingWord p j) 0 z₁ h).map (atInfinity l₁.project),
    (stp p.q (movingWord p j) (turn p j (flag j (!n))) z₂ h).map (atInfinity l₂.project), graphPath p.q (movingWord p j) h) ∈ B
  unfold stp
  rw [e1, ← e2, ← e3]
  exact x3

/-- The fields on which `F` holds for the two seeds of the held path. -/
def FSet (F : FCond) (p : PairParameters) (j n : Bool) (sm sh : ℂ) (q : Curve) : Set HField := {h | F p j n (gapSeed (heldLift q) sm) (gapSeed (heldLift q) sh) h}

theorem fset_null (hF : Reads F) (hp : p.good) (j n : Bool) {sm sh : ℂ} {q : Curve} (h₁ : ∃ l, gapLensProp (heldLift q) sm l) (h₂ : ∃ l, gapLensProp (heldLift q) sh l) :
    NullMeasurableSet (FSet F p j n sm sh q) ((movingWord p j).field p.q) :=
  hF.meas p hp j n _ _ (gap_spec h₁).2.1 (gap_spec h₂).2.1

/-- **The mean over the moving path is at most the law of the lines of one field on `F`.** -/
theorem mean_leB (hF : Reads F) (hp : p.good) (j n : Bool) {sm sh : ℂ} {q : Curve} (hS : Same q sm sh) {M : Measure Curve} [IsProbabilityMeasure M]
    (h : pairComponents (par p j) q M) (hB : MeasurableSet B) :
    ∫⁻ Y, expBoth p j n sm sh B (mk j (q, Y)) ∂M ≤ (((movingWord p j).field p.q).restrict (FSet F p j n sm sh q)).map (two p j n sm sh q) B := by
  obtain ⟨Y₀, hY₀, -⟩ := h.2.2.2.exists
  obtain ⟨h₁, h₂, hd⟩ := (same_iff hY₀).1 hS
  obtain ⟨g₁, z₁, -⟩ := gap_spec h₁
  obtain ⟨g₂, z₂, -⟩ := gap_spec h₂
  have hT := (field_law hp j n h₁ h₂ hd).1
  obtain ⟨G, k1, k2, k3⟩ := one_field (j := j) (n := n) hF hp z₁ z₂ g₁.1.1.2.2.1 g₂.1.1.2.2.1 hB
  obtain ⟨m, el⟩ := pair_law h h₁ h₂
  rw [(par_word p j).1, (par_word p j).2] at el
  unfold twoLaw at el
  rw [ite_eq_left hd] at el
  have hdm : Measurable fun X : Curve => (X, X) := measurable_id.prodMk measurable_id
  have he : MeasurableEmbedding fun X : Curve => (X, X) := hdm.measurableEmbedding fun a b h => congrArg Prod.fst h
  have r1 : AEMeasurable (fun x : Curve × Curve => G x.1) (M.map (N78_Mlp.obs sm sh q)) := by rw [el]; exact he.aemeasurable_map_iff.2 k1
  have r2 : ∀ᵐ x ∂M.map (N78_Mlp.obs sm sh q), PsiB p j n sm sh B q x ≤ G x.1 := by
    rw [el]
    refine he.ae_map_iff.2 (k3.mono fun c hc => ?_)
    unfold PsiB
    by_cases hC : Cnd n c (gapSeed (heldLift q) sm) ∧ Cnd (!n) c (gapSeed (heldLift q) sh)
    · rw [ite_eq_left hC]; exact hc hC.1 hC.2
    · rw [ite_eq_right hC]; exact zero_le
  calc ∫⁻ Y, expBoth p j n sm sh B (mk j (q, Y)) ∂M ≤ ∫⁻ Y, G (N78_Mlp.obs sm sh q Y).1 ∂M := by
        refine lintegral_mono_ae ?_
        filter_upwards [fibre_both hp j n h₁ h₂ h, ae_of_ae_map m r2] with Y b1 b2
        rw [b1 B]; exact b2
    _ = ∫⁻ x, G x.1 ∂M.map (N78_Mlp.obs sm sh q) := (lintegral_map' (f := fun x : Curve × Curve => G x.1) r1 m).symm
    _ = ((movingWord p j).field p.q) (Fst F p j n (gapLens (heldLift q) sm) (gapLens (heldLift q) sh) (gapSeed (heldLift q) sm) (gapSeed (heldLift q) sh) B) := by
        rw [el, he.lintegral_map, ← k2]
    _ ≤ _ := by
        rw [Measure.map_apply_of_aemeasurable (hT.mono_measure Measure.restrict_le_self) hB, Measure.restrict_apply₀' (fset_null hF hp j n h₁ h₂)]
        exact measure_mono fun h hh => ⟨hh.2, hh.1⟩

end IGBlueprint.Lib.N78_Mzi
