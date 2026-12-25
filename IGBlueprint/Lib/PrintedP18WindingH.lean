import IGBlueprint.Lib.PrintedP18TurnSamples
import IGBlueprint.Lib.PrintedP18Winding
import IGBlueprint.Lib.PrintedP4Full3Mean
import IGBlueprint.Lib.PrintedP4Full3Values

/-!
# IG IV, Theorem 1.8 in the upper half plane: the integers of the mixture

Given the positions alone, the law of the field is a mixture over integers, and every mean in the mixture has
the flow line heights of the pieces up to `2πχ n i` on the line `i` from inside, with one integer for each line
(`lawIntegersH_of_lawH`).

The proof: positions and integers of positive weight come from a sample with these positions and these
integers, for almost all positions. This needs a standard sample space, so the lines, the stops, the mean and
the integers are copied to the space of the field, the mean, the stops and the integers. Two samples with the
same positions are compared in `turned_of_geo`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18Turn

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV.P18
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N30_2FinA1

/-! ### A conditional law on the space of the coordinates -/

section Push

variable {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure Ω} {Φ : Ω → Ω'}

/-- The conditional law of `G` given `F` is the one of `G'` given `F'` on the image space. -/
theorem given_push (hΦ : AEMeasurable Φ P) {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K)
    {F' : Ω' → X} {G' : Ω' → Y} (hF' : AEMeasurable F' (P.map Φ)) (hG' : AEMeasurable G' (P.map Φ))
    (hF : ∀ᵐ x ∂P, F' (Φ x) = F x) (hG : ∀ᵐ x ∂P, G' (Φ x) = G x) : Given (P.map Φ) F' G' K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : (P.map Φ).map F' = P.map F := by
    rw [AEMeasurable.map_map_of_aemeasurable hF' hΦ]
    exact Measure.map_congr hF
  refine ⟨hF', hG', by rw [e]; exact h3, by rw [e]; exact h4, fun A B hA hB => ?_⟩
  have i1 : (P.map Φ) {y | F' y ∈ A ∧ G' y ∈ B} = P {ω | F ω ∈ A ∧ G ω ∈ B} := by
    have hn : NullMeasurableSet {y | F' y ∈ A ∧ G' y ∈ B} (P.map Φ) :=
      (hF'.nullMeasurableSet_preimage hA).inter (hG'.nullMeasurableSet_preimage hB)
    rw [Measure.map_apply₀ hΦ hn]
    refine measure_congr ?_
    filter_upwards [hF, hG] with x a b
    refine propext ?_
    show F' (Φ x) ∈ A ∧ G' (Φ x) ∈ B ↔ F x ∈ A ∧ G x ∈ B
    rw [a, b]
  have j1 : (P.restrict (F ⁻¹' A)).map Φ = (P.map Φ).restrict (F' ⁻¹' A) :=
    N30_2FinA2.restrict_pull hΦ rfl (hF'.nullMeasurableSet_preimage hA) (hF.mono fun x a => by
      show F' (Φ x) ∈ A ↔ F x ∈ A
      rw [a])
  have hKm : AEMeasurable (fun y => K (F' y) B) (P.map Φ) :=
    (Measure.measurable_coe hB).comp_aemeasurable (AEMeasurable.comp_aemeasurable (by rw [e]; exact h3) hF')
  rw [i1, h5 A B hA hB, ← j1, lintegral_map' (by rw [j1]; exact hKm.restrict) hΦ.restrict]
  refine lintegral_congr_ae (ae_restrict_of_ae (hF.mono fun x a => ?_))
  show K (F x) B = K (F' (Φ x)) B
  rw [a]

end Push

/-! ### Codes of the pieces -/

/-- The coordinates of a piece. -/
abbrev PieceCode := Bool × (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) × ((Bool × Bool × ℝ) × (ℚ → ℂ))

theorem std_piece : StdOn (univ : Set Piece) := by
  refine StdOn.of_code (B := PieceCode) StdOn.univ
    (f := Sum.elim (fun a => (true, a, ((false, false, 0), 0)))
      fun b => (false, (0, 0, 0), (stopCode b.1, b.2)))
    (g := fun t => if t.1 = true then .inl t.2.1 else .inr (stopDecode t.2.2.1, t.2.2.2)) ?_ ?_
    (fun _ _ => trivial) ?_
  · refine Measurable.sumElim ?_ ?_
    · exact measurable_const.prodMk (measurable_id.prodMk measurable_const)
    · exact measurable_const.prodMk (measurable_const.prodMk
        ((measurable_stopCode.comp measurable_fst).prodMk measurable_snd))
  · refine Measurable.ite (measurable_fst (measurableSet_singleton true)) ?_ ?_
    · exact measurable_inl.comp (measurable_fst.comp measurable_snd)
    · exact measurable_inr.comp ((measurable_stopDecode.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · rintro (a | ⟨b, f⟩) -
    · simp
    · simp [stopDecode_stopCode]

theorem std_pieces (N : ℕ) : StdOn (univ : Set (Fin N → Piece)) := by
  have h := std_piece.pi (ι := Fin N)
  have e : {f : Fin N → Piece | ∀ i, f i ∈ (univ : Set Piece)} = univ :=
    eq_univ_of_forall fun f i => mem_univ _
  rwa [e] at h

/-- The positions of the pieces of a record. -/
def geoOf {N : ℕ} (r : Fin N → Piece) (j : Fin N) : Piece :=
  Sum.map id (Prod.map id (fun f q => Complex.exp (f q))) (r j)

theorem measurable_geoOf {N : ℕ} : Measurable (geoOf (N := N)) := by
  have h1 : Measurable fun (f : ℚ → ℂ) q => Complex.exp (f q) :=
    measurable_pi_iff.2 fun q => Complex.measurable_exp.comp (measurable_pi_apply q)
  have h2 : Measurable (Sum.map id (Prod.map id (fun f q => Complex.exp (f q))) : Piece → Piece) :=
    measurable_id.sumMap (measurable_id.prodMap h1)
  exact measurable_pi_iff.2 fun j => h2.comp (measurable_pi_apply j)

/-! ### The copy -/

/-- The field, the mean, the values of the stops and the integers. -/
abbrev Coords (N : ℕ) :=
  HField × HField × (Fin N → ℝ≥0∞) × (Fin N → Bool × Bool × ℝ) × (Fin N → ℤ)

variable {p q N : ℕ}

/-- **The integers of the mixture in the half plane.** -/
theorem turnsH_of_parts {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Lines p q N Ω) (hk : flowing S.k) (hb : S.b.valid)
    (hh : InteractingSLE.IsGFFWithBoundaryData P S.h S.b.value S.b.changes) (hlaw : HasLawOn P S.h S.b.law)
    (hη : ∀ i, InteractingSLE.IsFlowLine S.k S.b.value S.b.changes (S.x i) (S.φ i) P S.h (S.η i) (S.ζ i))
    (hγ : ∀ i, RaySample (.proper hWin S.b.mean) (.flow S.k 0 0) P (S.z i) (S.θ i) S.h (S.γ i))
    (hm : ∀ j, AEMeasurable (S.σ j) P ∧ AEMeasurable (S.ρ j) P)
    (hζ : ∀ j i, S.ξ j = .inl i → ∀ᵐ ω ∂P, S.σ j ω ≤ S.ζ i ω)
    (M : Ω → HField) (J₀ : Ω → (Fin N → ℤ)) (K : (Fin N → Piece) → Measure (Fin N → ℤ))
    (Mv : (Fin N → Piece) × (Fin N → ℤ) → HField)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (S.rest ω)) (hgreen : GreenGiven P (readSigma P S.record) S.h M S.rest)
    (hG : Given P S.geo J₀ K) (hMv : Measurable Mv) (hMe₀ : ∀ᵐ ω ∂P, M ω = Mv (S.geo ω, J₀ ω)) :
    TurnsH P S K Mv := by
  have hu := N42_1WordField.steps_mean_spec hb
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hhm : Measurable S.h := hh.1
  have hM : AEMeasurable M P := hgreen.1
  have hJ : AEMeasurable J₀ P := hG.2.1
  set M₁ : Ω → HField := hM.mk M with hM₁
  set J₁ : Ω → (Fin N → ℤ) := hJ.mk J₀ with hJ₁
  set σ₁ : Fin N → Ω → ℝ≥0∞ := fun j => (hm j).1.mk (S.σ j) with hσ₁
  set ρ₁ : Fin N → Ω → EReal := fun j => (hm j).2.mk (S.ρ j) with hρ₁
  have hMe : ∀ᵐ ω ∂P, M ω = M₁ ω := hM.ae_eq_mk
  have hJe : ∀ᵐ ω ∂P, J₀ ω = J₁ ω := hJ.ae_eq_mk
  have hσe : ∀ᵐ ω ∂P, ∀ j, S.σ j ω = σ₁ j ω := ae_all_iff.2 fun j => (hm j).1.ae_eq_mk
  have hρe : ∀ᵐ ω ∂P, ∀ j, S.ρ j ω = ρ₁ j ω := ae_all_iff.2 fun j => (hm j).2.ae_eq_mk
  -- the new space
  let T : Ω → Coords N := fun ω =>
    (S.h ω, M₁ ω, fun j => σ₁ j ω, fun j => stopCode (ρ₁ j ω), J₁ ω)
  have hT : Measurable T :=
    hhm.prodMk (hM.measurable_mk.prodMk
      ((measurable_pi_iff.2 fun j => (hm j).1.measurable_mk).prodMk
        ((measurable_pi_iff.2 fun j => measurable_stopCode.comp (hm j).2.measurable_mk).prodMk
          hJ.measurable_mk)))
  set ν : Measure (Coords N) := P.map T with hν
  have : IsProbabilityMeasure ν :=
    ⟨by rw [hν, Measure.map_apply hT MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have pullν : ∀ {Q : Coords N → Prop}, (∀ᵐ s ∂ν, Q s) → ∀ᵐ ω ∂P, Q (T ω) := fun hQ =>
    ae_of_ae_map hT.aemeasurable hQ
  have pushν : ∀ {Q : Coords N → Prop}, MeasurableSet {s | Q s} → (∀ᵐ ω ∂P, Q (T ω)) →
      ∀ᵐ s ∂ν, Q s := fun hQ hω => (ae_map_iff hT.aemeasurable hQ).2 hω
  set M₂ : Coords N → HField := fun s => s.2.1 with hM₂
  set σ₂ : Fin N → Coords N → ℝ≥0∞ := fun j s => s.2.2.1 j with hσ₂
  set ρ₂ : Fin N → Coords N → EReal := fun j s => stopDecode (s.2.2.2.1 j) with hρ₂
  set J₂ : Coords N → (Fin N → ℤ) := fun s => s.2.2.2.2 with hJ₂
  have hM₂m : Measurable M₂ := measurable_fst.comp measurable_snd
  have hσ₂m : ∀ j, Measurable (σ₂ j) := fun j =>
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hρ₂m : ∀ j, Measurable (ρ₂ j) := fun j => measurable_stopDecode.comp
    ((measurable_pi_apply j).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hJ₂m : Measurable J₂ :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hσT : ∀ᵐ ω ∂P, ∀ j, σ₂ j (T ω) = S.σ j ω := hσe.mono fun ω e j => (e j).symm
  have hρT : ∀ᵐ ω ∂P, ∀ j, ρ₂ j (T ω) = S.ρ j ω := hρe.mono fun ω e j =>
    (stopDecode_stopCode _).trans (e j).symm
  -- the field on the new space
  have hfst : ν.map Prod.fst = P.map S.h := by
    rw [hν, Measure.map_map measurable_fst hT]
    rfl
  have hlaw₂ : HasLawOn ν (Prod.fst : Coords N → HField) S.b.law :=
    ⟨measurable_fst.aemeasurable, hfst.trans hlaw.2⟩
  have hh₂ : InteractingSLE.IsGFFWithBoundaryData ν (Prod.fst : Coords N → HField) S.b.value S.b.changes :=
    InteractingSLE.Sec5.CfRegQ.isGFFWithBoundaryData_of_map_eq hh measurable_fst hfst.symm
  -- the lines
  choose η₂ ζ₂ hη₂ using fun i => InteractingSLE.exists_isFlowLine hk.1 hk.2 S.b.value S.b.changes hb
    (S.x i) (S.φ i) hh₂
  choose Φl hΦlm hΦl using fun i => InteractingSLE.AuditFix.ContactInputs.lemma75.{0} S.k hk.1 hk.2
    S.b.value S.b.changes hb (S.x i) (S.φ i)
  have hlines : ∀ᵐ ω ∂P, ∀ i, ζ₂ i (T ω) = S.ζ i ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ S.ζ i ω → η₂ i (T ω) t = S.η i ω t := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [pullν (hΦl i ν Prod.fst hh₂ _ _ (hη₂ i)), hΦl i P S.h hh _ _ (hη i)] with ω h1 h2
    have e : ζ₂ i (T ω) = S.ζ i ω := h1.1.symm.trans h2.1
    refine ⟨e, fun t ht => ?_⟩
    exact (h1.2 t (e ▸ ht)).symm.trans (h2.2 t ht)
  have hpast : ∀ᵐ ω ∂P, ∀ i s, linePast (η₂ i) (ζ₂ i) s (T ω) = linePast (S.η i) (S.ζ i) s ω := by
    filter_upwards [hlines] with ω hω i s
    obtain ⟨e, he⟩ := hω i
    unfold linePast
    rw [e]
    congr 1
    funext r
    exact he _ ((ENNReal.coe_toNNReal_le_self).trans (min_le_right _ _))
  -- the rays
  have rays : ∀ i, ∃ γ' : Coords N → Ray,
      RaySample (.proper hWin S.b.mean) (.flow S.k 0 0) ν (S.z i) (S.θ i) Prod.fst γ' ∧
      ∀ᵐ ω ∂P, γ' (T ω) = S.γ i ω := by
    intro i
    obtain ⟨-, htop, hconn, -⟩ := N43_1Fin.half_greenian
    have hfits : (Background.proper hWin S.b.mean).fits (.flow S.k 0 0) := N43_1Fin.half_fits hb
    have hzH : S.z i ∈ points hWin := (hγ i).1
    set V : Window := around hWin (S.z i) with hV
    set c : ℝ := S.θ i * (Seed.flow S.k 0 0).σ with hc
    have hprop : properData V (fun w => S.b.mean (w + S.z i) + c) :=
      N25_1.properData_around (b := .proper hWin S.b.mean) hfits.1 hconn htop hzH c
    obtain ⟨-, -, hs⟩ := id (hγ i)
    have hs' : HasLawOn P (fun ω => (S.γ i ω, moveField V (S.z i) c (S.h ω)))
        (maximal (.flow S.k 0 0) V fun w => S.b.mean (w + S.z i) + c) := by
      exact (ite_eq_right htop ▸ hs : HasLawOn P _ _)
    obtain ⟨Fr, hFr, -, hFx⟩ := N78_Mri.exists_ray hk hprop
    have hFγ : ∀ᵐ ω ∂P, Fr (moveField V (S.z i) c (S.h ω)) = S.γ i ω := by
      rw [← hs'.2] at hFx
      exact ae_of_ae_map hs'.1 hFx
    have hmove : Measurable (moveField (U := hWin) V (S.z i) c) :=
      N25_1.measurable_moveField (S.z i) c fun w hw => by
        rw [hV, N25_6Fin.points_around htop] at hw
        exact hw
    set pr : HField → Ray × Fld V := fun f =>
      (Fr (moveField V (S.z i) c f), moveField V (S.z i) c f) with hpr
    have hprm : Measurable pr := (hFr.comp hmove).prodMk hmove
    refine ⟨fun s => Fr (moveField V (S.z i) c s.1),
      ⟨hzH, ((hFr.comp hmove).comp measurable_fst).aemeasurable, ?_⟩, hFγ⟩
    have key : HasLawOn ν (fun s : Coords N => pr s.1)
        (maximal (.flow S.k 0 0) V fun w => S.b.mean (w + S.z i) + c) := by
      refine ⟨(hprm.comp measurable_fst).aemeasurable, ?_⟩
      have e1 : ν.map (fun s : Coords N => pr s.1) = (ν.map Prod.fst).map pr :=
        (Measure.map_map hprm measurable_fst).symm
      rw [e1, hfst, AEMeasurable.map_map_of_aemeasurable hprm.aemeasurable hlaw.1, ← hs'.2]
      refine Measure.map_congr (hFγ.mono fun ω e => ?_)
      exact Prod.ext e rfl
    dsimp only
    rw [ite_eq_right (show (Background.proper hWin S.b.mean).U ≠ ⊤ from htop)]
    exact key
  choose γ₂ hγ₂ hrays using rays
  let S₂ : Lines p q N (Coords N) := S.copy Prod.fst η₂ ζ₂ γ₂ σ₂ ρ₂
  have hrec : ∀ᵐ ω ∂P, rec2 η₂ ζ₂ S.z γ₂ S.k S.θ S.ξ σ₂ ρ₂ (T ω) =
      rec2 S.η S.ζ S.z S.γ S.k S.θ S.ξ S.σ S.ρ ω := by
    filter_upwards [hσT, hρT, hpast, ae_all_iff.2 hrays] with ω hs hr hp hg
    funext j
    unfold rec2
    rcases S.ξ j with i | i
    · simp only [Sum.elim_inl]
      rw [hs j, hp i]
    · simp only [Sum.elim_inr]
      unfold rayWhole rayPast
      rw [hr j, hg i]
  have hσζ₂ : ∀ j i, S.ξ j = .inl i → ∀ᵐ s ∂ν, σ₂ j s ≤ ζ₂ i s := by
    intro j i hj
    have h1 : ∀ᵐ s ∂ν, σ₂ j s ≤ (Φl i s.1).1 := by
      refine pushν (measurableSet_le (hσ₂m j)
        (measurable_fst.comp ((hΦlm i).comp measurable_fst))) ?_
      filter_upwards [hσT, hΦl i P S.h hh _ _ (hη i), hζ j i hj] with ω hs hΦ hle
      show σ₂ j (T ω) ≤ (Φl i (S.h ω)).1
      rw [hs j, hΦ.1]
      exact hle
    filter_upwards [h1, hΦl i ν Prod.fst hh₂ _ _ (hη₂ i)] with s h1 h2
    exact h1.trans_eq h2.1
  -- the record on the new space is a function of the field and the stops
  obtain ⟨A, hA, hAe⟩ := full2_read ν hk hb hh₂ hlaw₂ hη₂ hγ₂ S.ξ
  set V : Coords N → Rec2 N := fun s => A (s.1, fun j => σ₂ j s, fun j => ρ₂ j s) with hV
  have hVm : Measurable V :=
    hA.comp (measurable_fst.prodMk ((measurable_pi_iff.2 hσ₂m).prodMk (measurable_pi_iff.2 hρ₂m)))
  have hVae : rec2 η₂ ζ₂ S.z γ₂ S.k S.θ S.ξ σ₂ ρ₂ =ᵐ[ν] V := by
    filter_upwards [hAe] with s hs
    exact hs σ₂ ρ₂
  have hVP : ∀ᵐ ω ∂P, V (T ω) = rec2 S.η S.ζ S.z S.γ S.k S.θ S.ξ S.σ S.ρ ω := by
    filter_upwards [pullν hVae, hrec] with ω h1 h2
    rw [← h1]
    exact h2
  have hrs := ae_rec2Set P hk hb hη hγ hζ (z := S.z) (θ := S.θ) (ρ := S.ρ)
  have hrs₂ := ae_rec2Set ν hk hb hη₂ hγ₂ hσζ₂ (z := S.z) (θ := S.θ) (ρ := ρ₂)
  have hharm₂ : ∀ᵐ s ∂ν, HarmonicDist (M₂ s) (rest2 η₂ S.z γ₂ S.k S.θ S.ξ σ₂ ρ₂ s) := by
    have h1 : ∀ᵐ s ∂ν, HarmonicDist (M₂ s) (rest2Of S.z S.ξ (V s)) := by
      refine pushν ((hM₂m.prodMk hVm) (measurableSet_harmonic_rest2Of S.z S.ξ)) ?_
      filter_upwards [hharm, hVP, hMe, hrs] with ω h1 h2 h3 h4
      show HarmonicDist (M₁ ω) (rest2Of S.z S.ξ (V (T ω)))
      rw [h2, ← h3, h4.2.2.2]
      exact h1
    filter_upwards [h1, hVae, hrs₂] with s h1 h2 h3
    rw [← h3.2.2.2, h2]
    exact h1
  -- the Green law given the record
  have hgreen₂ : GreenGiven ν (readSigma ν (rec2 η₂ ζ₂ S.z γ₂ S.k S.θ S.ξ σ₂ ρ₂)) Prod.fst
      M₂ (rest2 η₂ S.z γ₂ S.k S.θ S.ξ σ₂ ρ₂) := by
    refine ⟨hM₂m.aemeasurable, fun B hB => ?_, fun ψ => ?_⟩
    · obtain ⟨C, hC, hCB⟩ := hgreen.2.1 B hB
      obtain ⟨-, D, hD, hDC⟩ := readSigma_known P
        (rec2 S.η S.ζ S.z S.γ S.k S.θ S.ξ S.σ S.ρ) (fun ω => V (T ω)) (hVP.mono fun ω e => e.symm) hC
      refine ⟨V ⁻¹' D, comap_le_readSigma ν _ V hVae hVm _ ⟨D, hD, rfl⟩, ?_⟩
      refine pushν ((hM₂m hB).iff (hVm hD)) ?_
      filter_upwards [hCB, hDC, hMe] with ω h1 h2 h3
      show M₁ ω ∈ B ↔ V (T ω) ∈ D
      rw [← h2, ← h1, ← h3]
      rfl
    have hcis : Continuous cis := by unfold cis; fun_prop
    have ncis : ∀ y, ‖cis y‖ = 1 := fun y => Complex.norm_exp_ofReal_mul_I y
    have hf : Integrable (fun s : Coords N => cis (s.1 ψ)) ν :=
      (integrable_const (1 : ℝ)).mono'
        (hcis.measurable.comp ((LQGMetric.measurable_distOn_apply ψ).comp
          measurable_fst)).aestronglyMeasurable
        (ae_of_all _ fun _ => (ncis _).le)
    have hg : Integrable (fun ω => cis (S.h ω ψ)) P :=
      (integrable_const (1 : ℝ)).mono'
        (hcis.measurable.comp ((LQGMetric.measurable_distOn_apply ψ).comp
          hhm)).aestronglyMeasurable
        (ae_of_all _ fun _ => (ncis _).le)
    obtain ⟨κ, hκ, eκ⟩ := (stronglyMeasurable_condExp (μ := ν)
      (f := fun s : Coords N => cis (s.1 ψ))
      (m := MeasurableSpace.comap V inferInstance)).measurable.exists_eq_measurable_comp
    set κ₀ : Coords N → ℂ := fun s =>
      charGaussian (M₂ s ψ) (greenCov (rest2Of S.z S.ξ (V s)) ψ ψ) with hκ₀
    have hκ₀m : Measurable κ₀ := by
      have h1 : Measurable fun s : Coords N => M₂ s ψ :=
        (LQGMetric.measurable_distOn_apply ψ).comp hM₂m
      have h2 : Measurable fun s : Coords N => greenCov (rest2Of S.z S.ξ (V s)) ψ ψ :=
        (show Measurable fun r : Rec2 N => greenCov (rest2Of S.z S.ξ r) ψ ψ from
          measurable_gc_rest2Of S.z S.ξ ψ).comp hVm
      simp only [hκ₀, charGaussian]
      fun_prop
    have H1 := condExp_pull P ν T hT.aemeasurable rfl V hVm (fun ω => V (T ω)) (hVm.comp hT)
      (ae_of_all _ fun _ => rfl) _ hf (fun ω => cis (S.h ω ψ)) (ae_of_all _ fun _ => rfl) κ hκ
      (EventuallyEq.of_eq eκ)
    have H2 := condExp_readSigma P (rec2 S.η S.ζ S.z S.γ S.k S.θ S.ξ S.σ S.ρ)
      (fun ω => V (T ω)) (hVP.mono fun ω e => e.symm) (hVm.comp hT) _ hg
    have hκκ : ∀ᵐ s ∂ν, κ (V s) = κ₀ s := by
      refine pushν (measurableSet_eq_fun (hκ.comp hVm) hκ₀m) ?_
      filter_upwards [H1, H2, hgreen.2.2 ψ, hVP, hrs, hMe] with ω h1 h2 h3 h4 h5 h6
      rw [← h1, ← h2]
      refine h3.trans ?_
      show charGaussian (M ω ψ) (greenCov (S.rest ω) ψ ψ) =
        charGaussian (M₁ ω ψ) (greenCov (rest2Of S.z S.ξ (V (T ω))) ψ ψ)
      rw [h4, h5.2.2.2, h6]
      rfl
    have e1 := condExp_readSigma ν (rec2 η₂ ζ₂ S.z γ₂ S.k S.θ S.ξ σ₂ ρ₂) V hVae hVm _ hf
    filter_upwards [e1, hκκ, hVae, hrs₂] with s h1 h2 h3 h4
    rw [h1, congrFun eκ s, Function.comp_apply, h2]
    simp only [hκ₀]
    rw [← h3, h4.2.2.2]
  -- the good samples on the new space
  have hval : ∀ᵐ s ∂ν, Values S₂ s (M₂ s) :=
    full2_values_core (readSigma ν (rec2 η₂ ζ₂ S.z γ₂ S.k S.θ S.ξ σ₂ ρ₂)) ν
      (MeasurableSpace.generateFrom_le fun A hA => hA.1) S.k hk S.b hb Prod.fst hh₂ hlaw₂ S.x S.φ S.z S.θ
      η₂ ζ₂ γ₂ hη₂ hγ₂ S.ξ σ₂ ρ₂ (fun j => (hσ₂m j).aemeasurable) (fun j => (hρ₂m j).aemeasurable) hσζ₂
      le_rfl M₂ hharm₂ hgreen₂
  have hfit₂ : ∀ᵐ s ∂ν, Fit S₂ s := ae_fit (S := S₂) hk hb hη₂ hγ₂ hσζ₂
  have hgeo₂ : S₂.geo =ᵐ[ν] fun s => geoOf (V s) := by
    filter_upwards [hVae] with s hs
    rw [← hs]
    rfl
  have hgeoT : ∀ᵐ ω ∂P, S₂.geo (T ω) = S.geo ω := by
    filter_upwards [hrec] with ω hω
    show geoOf (rec2 η₂ ζ₂ S.z γ₂ S.k S.θ S.ξ σ₂ ρ₂ (T ω)) = _
    rw [hω]
    rfl
  have hgeom : AEMeasurable S₂.geo ν := ⟨_, measurable_geoOf.comp hVm, hgeo₂⟩
  have hmean : ∀ᵐ s ∂ν, M₂ s = Mv (S₂.geo s, J₂ s) := by
    have h1 : ∀ᵐ s ∂ν, M₂ s = Mv (geoOf (V s), J₂ s) := by
      have hr : Measurable fun s : Coords N => Mv (geoOf (V s), J₂ s) :=
        hMv.comp ((measurable_geoOf.comp hVm).prodMk hJ₂m)
      have hms : MeasurableSet {s : Coords N | M₂ s = Mv (geoOf (V s), J₂ s)} := by
        have h := measurableSet_eq_fun ((measurable_embeddingReal HField).comp hM₂m)
          ((measurable_embeddingReal HField).comp hr)
        have e : {s : Coords N | M₂ s = Mv (geoOf (V s), J₂ s)} = {s |
            (embeddingReal HField ∘ M₂) s = (embeddingReal HField ∘ fun s => Mv (geoOf (V s), J₂ s)) s} :=
          ext fun s => ((measurableEmbedding_embeddingReal HField).injective.eq_iff).symm
        rw [e]
        exact h
      refine pushν hms ?_
      filter_upwards [hMe₀, hMe, hJe, hVP] with ω h1 h2 h3 h4
      show M₁ ω = Mv (geoOf (V (T ω)), J₁ ω)
      rw [← h2, h1, ← h3, h4]
      rfl
    filter_upwards [h1, hgeo₂] with s h1 h2
    rw [h1, h2]
  have hG₂ : Given ν S₂.geo J₂ K := given_push hT.aemeasurable hG hgeom hJ₂m.aemeasurable hgeoT
    (hJe.mono fun ω e => e.symm)
  -- every pair of positive weight comes from a good sample
  have hP : N22_1Fin.StdAe ν := (StdOn.univ (A := Coords N)).stdAe (ae_of_all _ fun _ => mem_univ _)
  have hX : N22_1Fin.StdAe (ν.map S₂.geo) := (std_pieces N).stdAe (ae_of_all _ fun _ => mem_univ _)
  have hgood : ∀ᵐ s ∂ν, Fit S₂ s ∧ HarmonicDist (M₂ s) (S₂.rest s) ∧ Values S₂ s (M₂ s) ∧
      M₂ s = Mv (S₂.geo s, J₂ s) := by
    filter_upwards [hfit₂, hharm₂, hval, hmean] with s a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  have hch := pullν (ae_all_iff.2 fun a : Fin N → ℤ => P18Winding.charged hG₂ hP hX hgood a)
  filter_upwards [hch, hgeoT, ae_fit (S := S) hk hb hη hγ hζ] with ω h1 h2 hf a ha
  obtain ⟨s, ⟨hf', b1, b2, b3⟩, e1, e2⟩ := h1 a (by rw [h2]; exact ha)
  have hg : S₂.geo s = S.geo ω := e1.trans h2
  rw [hg, e2] at b3
  rw [b3] at b1 b2
  obtain ⟨n, t1, t2, t3⟩ := turned_of_geo hf hf' hg b2
  refine ⟨n, ?_, t1, t2, t3⟩
  rw [← rest_of_geo hf hf' hg]
  exact b1

/-- **The law with the integers follows from the law**, for each family of lines and stops. -/
theorem lawIntegersH_of_lawH {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Lines p q N Ω} (hS : S.legal Gap P)
    (h : LawH P S) : LawIntegersH P S := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9, h10, -⟩ := hS
  obtain ⟨a1, M, a2, a3, a4, a5, J₀, K, Mv, a6, a7, a8, a9⟩ := h
  exact ⟨a1, M, J₀, K, Mv, ⟨a2, a3, a4, a5, a6, a7, a8, a9⟩,
    turnsH_of_parts P S h1 h2 h3 h4 h5 h6 h9 h10 M J₀ K Mv a2 a3 a6 a7 a8⟩

/-- **The law with the integers in the half plane**, stops in any order. -/
theorem lawIntegersH_of_anyStops {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (H₀ : CommutationHalfPlaneAnyStopsFor Gap) : InHalfPlane Gap LawIntegersH :=
  fun p q N Ω _ P _ S hS => lawIntegersH_of_lawH hS (lawH_of_anyStops H₀ p q N Ω P S hS)

/-- **The law with the integers in every simply connected domain**, stops in any order. -/
theorem domainAnyOrder_of_anyStops {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (H₀ : CommutationHalfPlaneAnyStopsFor Gap) : CommutationDomainAnyOrderFor Gap :=
  domainAnyOrder_of_halfPlane (lawIntegersH_of_anyStops H₀)

end IGBlueprint.PrintedIV.P18Turn
