import IGBlueprint.Lib.N78_MyvArc
import IGBlueprint.Lib.N78_MsmTop

/-!
# Node 78.1, `WorldStepJ`: the fields with `Joined`, integrated over the chord

`pair_leJ`, `joined_same`, `joined_two`, **`fibre_leJ`**: the lemmas of `N78_MsmFib`, `N78_MsmInt`, `N78_MsmTop` with `Joined` for `Merged`; the proofs are the same, from `MergeStepJ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Myv
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mof IGBlueprint.Lib.N78_Msm
open IGBlueprint.Lib.N5_2Fin (pst pst_valid)
open IGBlueprint.Lib.N64_3Fin (Good ae_good)
open IGBlueprint.Lib.N78_Mlp (twoLaw pair_law)

attribute [-instance] curveTopology
attribute [local irreducible] seedCurve graphPath Ray.limitPath Curve.through

/-- The event of the fields with `Joined`. -/
def Mrg2J (k : ℝ) (w : Word) (θ₂ : ℝ) (z₁ z₂ : ℂ) (n : Bool) (l₁ l₂ : Lens) (B : Set (Curve × Curve × Curve × Curve)) : Set (HField × HField) :=
  {h | Jd (graphPath k w h.1) (seedCurve k w z₁ 0 h.1)} ∩ Fld2 k w 0 θ₂ z₁ z₂ n l₁ l₂ B

/-- **The landings with gap zero are among the fields with `Joined`.** -/
theorem pair_leJ {k θ₂ : ℝ} {w : Word} {z₁ z₂ : ℂ} {n : Bool} {l₁ l₂ : Lens} {B : Set (Curve × Curve × Curve × Curve)}
    {M : Measure (HField × HField)} {c c' : Curve} {u : ℂ} {pos : Bool} {f : Ray → Curve} {Q : Measure (Ray × Curve)}
    (g1 : ∀ᵐ h ∂M, graphPath k w h.1 = c) (g2 : ∀ᵐ h ∂M, graphPath k w h.2 = c') (o1 : onRight c z₁ ↔ n = true) (o2 : onRight c' z₂ ↔ (!n) = true)
    {Z : HField × HField → Ray × Curve} (hZ : Measurable Z) (hQ : M.map Z = Q) (hE : NullMeasurableSet (Lde u pos f l₁ l₂ B c c') Q)
    (hZe : ∀ᵐ h ∂M, f (Z h).1 = stp k w 0 z₁ h.1 ∧ (Z h).2 = stp k w θ₂ z₂ h.2)
    (hm : ∀ᵐ h ∂M, LandsGapZero u pos (Z h).1 → Jd c (seedCurve k w z₁ 0 h.1)) :
    Q (Lde u pos f l₁ l₂ B c c') ≤ M (Mrg2J k w θ₂ z₁ z₂ n l₁ l₂ B) := by
  rw [← hQ] at hE ⊢
  rw [Measure.map_apply₀ hZ.aemeasurable hE]
  refine measure_mono_ae ?_
  filter_upwards [g1, g2, hZe, hm] with h a1 a2 a3 a4 hh
  obtain ⟨b1, b2⟩ := hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Jd (graphPath k w h.1) _
    rw [a1]; exact a4 b1
  · rw [a1]; exact o1
  · rw [a2]; exact o2
  · have b3 : (c, (f (Z h).1).map (atInfinity l₁.project), (Z h).2.map (atInfinity l₂.project), c') ∈ B := b2
    rw [a3.1, a3.2] at b3
    rw [a1, a2]
    exact b3

/-- The event of the fields with `Joined` is null measurable. -/
theorem null_mrgJ {k θ₂ : ℝ} {w : Word} {z₁ z₂ : ℂ} {n : Bool} {l₁ l₂ : Lens} {B : Set (Curve × Curve × Curve × Curve)} (hk : flowing k)
    (hG : Measurable (graphPath k w)) (hz₁ : z₁ ∈ H) (hz₂ : z₂ ∈ H) (hl₁ : ContinuousOn l₁.chart (closure half))
    (hl₂ : ContinuousOn l₂.chart (closure half)) (hB : MeasurableSet B) {μ : Measure (HField × HField)}
    (m1 : μ.map Prod.fst = w.field k) (m2 : μ.map Prod.snd = w.field k) : NullMeasurableSet (Mrg2J k w θ₂ z₁ z₂ n l₁ l₂ B) μ := by
  have h1 : AEMeasurable (fun h : HField × HField => seedCurve k w z₁ 0 h.1) μ := by
    have := (N78_Mpk.seed_good hk w hz₁ 0).2
    rw [← m1] at this
    exact this.comp_measurable measurable_fst
  have h2 : AEMeasurable (fun h : HField × HField => (graphPath k w h.1, seedCurve k w z₁ 0 h.1)) μ := (hG.comp measurable_fst).aemeasurable.prodMk h1
  exact (h2.nullMeasurable joined_meas).inter (null_fld hk hG hz₁ hz₂ hl₁ hl₂ hB m1 m2)

variable {p : PairParameters} {j n : Bool} {θ₂ : ℝ} {z₁ z₂ : ℂ} {l₁ l₂ : Lens} {B : Set (Curve × Curve × Curve × Curve)}

/-- **One field.** -/
theorem joined_same (hM : MergeStepJ) (hp : p.good) (hz₁ : z₁ ∈ H) (hz₂ : z₂ ∈ H) (hl₁ : ContinuousOn l₁.chart (closure half))
    (hl₂ : ContinuousOn l₂.chart (closure half)) (hB : MeasurableSet B) :
    ∃ G : Curve → ℝ≥0∞, AEMeasurable G (chordal p.q (movingWord p j)) ∧
      ∫⁻ c, G c ∂chordal p.q (movingWord p j) = (((movingWord p j).field p.q).map fun h => (h, h)) (Mrg2J p.q (movingWord p j) θ₂ z₁ z₂ n l₁ l₂ B) ∧
      ∀ᵐ c ∂chordal p.q (movingWord p j), Bnd p j n θ₂ z₁ z₂ l₁ l₂ B (c, c) (G c) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hw := N78_Mpk.moving_legal hp j
  obtain ⟨κ, hκ, hν, hχ, hc⟩ := exists_ker hp j
  have hGm : Measurable (graphPath p.q (movingWord p j)) := (N78_Mpk.given_chord ⟨hp.1.1, hp.1.2.le⟩ (N5_2.ready_of_legal hw)).1
  have hd : Measurable fun h : HField => (h, h) := measurable_id.prodMk measurable_id
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have he : MeasurableEmbedding fun h : HField => (h, h) := hd.measurableEmbedding fun a b h => congrArg Prod.fst h
  have hD : NullMeasurableSet (Mrg2J p.q (movingWord p j) θ₂ z₁ z₂ n l₁ l₂ B) (((movingWord p j).field p.q).map fun h => (h, h)) :=
    null_mrgJ hk hGm hz₁ hz₂ hl₁ hl₂ hB (by rw [Measure.map_map measurable_fst hd]; exact Measure.map_id)
      (by rw [Measure.map_map measurable_snd hd]; exact Measure.map_id)
  have hG₁ := (N78_Mpk.seed_good hk (movingWord p j) hz₁ 0).1
  have hG₂ := (N78_Mpk.seed_good hk (movingWord p j) hz₂ θ₂).1
  have hM' := hM p hp j n z₁ hz₁ κ hκ hν hc
  rw [hν] at hG₁ hG₂
  rw [hν, diag_mix hd] at hD ⊢
  obtain ⟨m1, m2, -⟩ := mix _ hD
  refine ⟨_, m1, m2.symm, ?_⟩
  filter_upwards [hc, Measure.ae_ae_of_ae_comp hG₁, Measure.ae_ae_of_ae_comp hG₂, hM'] with c ⟨a1, a2⟩ a3 a4 a5
  intro c1 c2 hs Q E hE
  obtain ⟨hof, -, -⟩ := N78_Mpk.at_spec c1.1
  obtain ⟨b1, b2, b3, b4⟩ := fibre_ray hp hz₁ a2 a3 c1.1 hs hof
  obtain ⟨d1, Y, d2, d3, d4⟩ := N78_Mpk.fibre hk hw hz₂ a2 a4 c2.1
  have h1 := a2.2 2 ![pocketOf c z₁, pocketOf c z₂] (fun i => by
      fin_cases i
      · exact ⟨hof, Or.inr (Or.inl hw)⟩
      · exact ⟨(N78_Mpk.at_spec c2.1).1, Or.inr (Or.inl hw)⟩) (fun i j h => by
      have hne := dom_ne c1.1 c2.1 c1.2 c2.2
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd h hne
      · exact absurd h.symm hne
      · rfl)
  have h2 : IndepFun ((pocketOf c z₁).inPocket p.q) ((pocketOf c z₂).inPocket p.q) (κ c) := h1.indepFun (i := 0) (j := 1) (by decide)
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map (b2.comp b1).aemeasurable (d2.comp d1).aemeasurable).1 (h2.comp b2 d2)
  set Z : HField → Ray × Curve := fun h => (pocketRay p.q (movingWord p j) c z₁ hof h, Y ((pocketOf c z₂).inPocket p.q h)) with hZ
  have hZm : Measurable Z := (b2.comp b1).prodMk (d2.comp d1)
  have hZl : (κ c).map Z = Q := h3.trans (by rw [show Q = (sideRayLaw p (flag j n) (!j) (pocketSeed c z₁)).prod (pocketRayLaw p.q (movingWord p j) θ₂ c z₂) from rfl, ← b3, ← d4]; rfl)
  rw [Kernel.map_apply _ hd]
  have hZ' : Measurable fun h : HField × HField => Z h.1 := hZm.comp measurable_fst
  refine pair_leJ (Q := Q) (c := c) (c' := c) (he.ae_map_iff.2 a1) (he.ae_map_iff.2 a1) c1.2 c2.2 (Z := fun h => Z h.1) hZ' ?_ hE (he.ae_map_iff.2 ?_) (he.ae_map_iff.2 (a5.mono fun h hh => hh hof c1.1 c1.2))
  · rw [Measure.map_map hZ' hd]; exact hZl
  · filter_upwards [a1, b4, d3] with h e1 e2 e3
    unfold stp
    rw [e1]
    exact ⟨e2, e3.symm⟩

/-- **Two independent fields.** -/
theorem joined_two (hM : MergeStepJ) (hp : p.good) (hz₁ : z₁ ∈ H) (hz₂ : z₂ ∈ H) (hl₁ : ContinuousOn l₁.chart (closure half))
    (hl₂ : ContinuousOn l₂.chart (closure half)) (hB : MeasurableSet B) :
    ∃ G : Curve × Curve → ℝ≥0∞, AEMeasurable G ((chordal p.q (movingWord p j)).prod (chordal p.q (movingWord p j))) ∧
      ∫⁻ x, G x ∂(chordal p.q (movingWord p j)).prod (chordal p.q (movingWord p j)) =
        (((movingWord p j).field p.q).prod ((movingWord p j).field p.q)) (Mrg2J p.q (movingWord p j) θ₂ z₁ z₂ n l₁ l₂ B) ∧
      ∀ᵐ x ∂(chordal p.q (movingWord p j)).prod (chordal p.q (movingWord p j)), Bnd p j n θ₂ z₁ z₂ l₁ l₂ B x (G x) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hw := N78_Mpk.moving_legal hp j
  obtain ⟨κ, hκ, hν, hχ, hc⟩ := exists_ker hp j
  have hGm : Measurable (graphPath p.q (movingWord p j)) := (N78_Mpk.given_chord ⟨hp.1.1, hp.1.2.le⟩ (N5_2.ready_of_legal hw)).1
  have := N7_1F.isProb_word p.q (movingWord p j)
  have hD : NullMeasurableSet (Mrg2J p.q (movingWord p j) θ₂ z₁ z₂ n l₁ l₂ B) (((movingWord p j).field p.q).prod ((movingWord p j).field p.q)) :=
    null_mrgJ hk hGm hz₁ hz₂ hl₁ hl₂ hB (by rw [Measure.map_fst_prod, measure_univ, one_smul]) (by rw [Measure.map_snd_prod, measure_univ, one_smul])
  have hG₁ := (N78_Mpk.seed_good hk (movingWord p j) hz₁ 0).1
  have hG₂ := (N78_Mpk.seed_good hk (movingWord p j) hz₂ θ₂).1
  have hM' := hM p hp j n z₁ hz₁ κ hκ hν hc
  rw [hν] at hG₁ hG₂
  rw [hν, prod_mix] at hD ⊢
  obtain ⟨m1, m2, -⟩ := mix _ hD
  refine ⟨_, m1, m2.symm, ?_⟩
  have q1 : ∀ {q : Curve → Prop}, (∀ᵐ c ∂chordal p.q (movingWord p j), q c) → ∀ᵐ x ∂(chordal p.q (movingWord p j)).prod (chordal p.q (movingWord p j)), q x.1 :=
    fun h => Measure.quasiMeasurePreserving_fst.ae h
  have q2 : ∀ {q : Curve → Prop}, (∀ᵐ c ∂chordal p.q (movingWord p j), q c) → ∀ᵐ x ∂(chordal p.q (movingWord p j)).prod (chordal p.q (movingWord p j)), q x.2 :=
    fun h => Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [q1 hc, q2 hc, q1 (Measure.ae_ae_of_ae_comp hG₁), q2 (Measure.ae_ae_of_ae_comp hG₂), q1 (hM')]
    with ⟨c, c'⟩ ⟨a1, a2⟩ ⟨a1', a2'⟩ a3 a4 a5
  intro c1 c2 hs Q E hE
  dsimp only at c1 c2 hs a1 a2 a1' a2' a3 a4 a5
  obtain ⟨hof, -, -⟩ := N78_Mpk.at_spec c1.1
  obtain ⟨b1, b2, b3, b4⟩ := fibre_ray hp hz₁ a2 a3 c1.1 hs hof
  obtain ⟨d1, Y, d2, d3, d4⟩ := N78_Mpk.fibre hk hw hz₂ a2' a4 c2.1
  have r1 : ∀ {q : HField → Prop}, (∀ᵐ h ∂κ c, q h) → ∀ᵐ x ∂(κ c).prod (κ c'), q x.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
  have r2 : ∀ {q : HField → Prop}, (∀ᵐ h ∂κ c', q h) → ∀ᵐ x ∂(κ c).prod (κ c'), q x.2 := fun h => Measure.quasiMeasurePreserving_snd.ae h
  rw [Kernel.parallelComp_apply]
  refine pair_leJ (Q := Q) (c := c) (c' := c') (r1 a1) (r2 a1') c1.2 c2.2
    (Z := Prod.map (pocketRay p.q (movingWord p j) c z₁ hof) (fun h => Y ((pocketOf c' z₂).inPocket p.q h))) ((b2.comp b1).prodMap (d2.comp d1)) ?_ hE ?_ (r1 (a5.mono fun h hh => hh hof c1.1 c1.2))
  · rw [show Q = (sideRayLaw p (flag j n) (!j) (pocketSeed c z₁)).prod (pocketRayLaw p.q (movingWord p j) θ₂ c' z₂) from rfl, ← b3, ← d4]
    exact (Measure.map_prod_map _ _ (b2.comp b1) (d2.comp d1)).symm
  · filter_upwards [r1 a1, r2 a1', r1 b4, r2 d3] with h e0 e1 e2 e3
    unfold stp
    rw [e0, e1]
    exact ⟨e2, e3.symm⟩

end IGBlueprint.Lib.N78_Myv
