import IGBlueprint.Lib.N72_4FinDefs
import IGBlueprint.Lib.N72_3FinInj

/-!
# Node 72.4: the assembly

`statement_of_steps`: 72.4 from 72.3 and the five steps of `N72_4FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec)

variable {p q : ConeProfile} {x : DiskPair} {d : ConeCollision}

theorem cut_eq (h : d.record q x) : d.cut = collisionTime q x := by
  have h1 := h.1.1
  show d.cut = (fusionTime q x.1).toNNReal
  rw [← h1]; rfl

/-- **The pair after the collision seen in a record.** -/
theorem fut_of_record (h : d.record q x) (hR : N72_3Fin.Rec4.Rt q d) {u : DiskPair} (hW : u.1.W = (fut q x).1.W) (hl : u.1.life = (fut q x).1.life) (hf : u.2 = (fut q x).2) :
    Fut q u d := by
  have hc := cut_eq h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a1, a2, a3, -, -, -, -, -, -, a4, a5, a6⟩ := h.1
  have e1 : (x.1.rest d.cut).W = u.1.W := by rw [hW, hc]; rfl
  have e2 : (x.1.rest d.cut).life = u.1.life := by rw [hl, hc]; rfl
  refine ⟨h.2.1, by rw [a4, e1], by rw [a5, hf, hc]; rfl, a1, a2, a3, ?_, hR⟩
  have e3 : d.restart.path = u.1.path := by
    rw [a4]; unfold Radial.path Radial.tip; rw [e1]
  rw [← e3, ← a6]
  have e4 : u.1.W 0 = x.1.W d.cut := by
    rw [← e1]; show x.1.W (d.cut + 0) = _; rw [add_zero]
  rw [e4]

/-- The chart of the domain at the collision, read from the record. -/
def chtOf (W : ℝ≥0 → ℝ) (ρ : Rec) (w : ℝ) : SphereMap := fun z => pt (radialInv W ρ.1 (cis w * value z))

theorem raw_cpt (y : ℝ) : raw (realPt y) = cpt (fullTurn * y) := by
  show (if realPt y = pole then _ else _) = _
  rw [ite_eq_right (show ¬ realPt y = pole from OnePoint.coe_ne_infty _)]
  show pt (Complex.exp (fullTurn * Complex.I * (y : ℂ))) = pt (Complex.exp (((fullTurn * y : ℝ) : ℂ) * Complex.I))
  congr 2; push_cast; ring

/-- A harmonic-null set is a null set of turns. -/
theorem null_turns {f : SphereMap} {E : Region} (h : harmonicNullIn f E) : volume {y : ℝ | f (raw (realPt y)) ∈ E} = 0 := by
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  set S : Set ℝ := {a : ℝ | a ∈ Ico (0 : ℝ) fullTurn ∧ f (cpt a) ∈ E}
  have h1 : {y : ℝ | f (raw (realPt y)) ∈ E} ⊆ ⋃ n : ℤ, (fun y : ℝ => fullTurn * (y + (-n : ℤ))) ⁻¹' S := by
    intro y hy
    refine mem_iUnion.2 ⟨⌊y⌋, ⟨mul_nonneg hT.le ?_, ?_⟩, ?_⟩
    · push_cast; linarith [Int.floor_le y]
    · have : y + ((-⌊y⌋ : ℤ) : ℝ) < 1 := by push_cast; linarith [Int.lt_floor_add_one y]
      nlinarith
    · have h2 := N72_3Fin.raw_int y (-⌊y⌋)
      rw [← raw_cpt]
      show f (raw (realPt (y + ((-⌊y⌋ : ℤ) : ℝ)))) ∈ E
      rw [show raw (realPt (y + ((-⌊y⌋ : ℤ) : ℝ))) = raw (realPt y) from h2]; exact hy
  refine measure_mono_null h1 (measure_iUnion_null fun n => ?_)
  have e : (fun y : ℝ => fullTurn * (y + (-n : ℤ))) = (fun y => fullTurn * y) ∘ fun y => y + ((-n : ℤ) : ℝ) := rfl
  rw [e, preimage_comp, measure_preimage_add_right, Real.volume_preimage_mul_left hT.ne', h, mul_zero]

/-- The four conclusions give the clauses of the statement. `N` contains the turns which go to `E`, if they are a null set. -/
theorem clauses {T : TestFamily} {z : ℕ → ℝ} {E : Region} {N : Set ℝ} (h1 : GeoC q d) (h2 : LandC N d) (h3 : OrdC q T d) (h4 : denseProbes d q T z)
    (hp : d.projection = d.chart ∘ raw)
    (hN : harmonicNullIn d.chart E → {y : ℝ | d.chart (raw (realPt y)) ∈ E} ⊆ N) :
    (∀ s j, 1 ≤ j → (q.r = q.a₀ → s = .left → j ≠ 1) →
      (d.trueVisits s j).Nonempty → gap q s j ∈ Ioo 0 (2*lam q.K) ∧
        StrictAntiOn (d.reading s) (d.trueVisits s j)) ∧
    (q.a₀ < q.r →
      (1 : ℝ) ∈ closure {t ∈ Ioo (0 : ℝ) 1 |
        (d.walls .left).run t ∈ realPt '' Ioo 0 (1+d.foot)}) ∧
    (harmonicNullIn d.chart E →
      d.projection (realPt d.foot) ∉ E ∧
      ∀ s j t, 1 ≤ j → excursionRecord d s j t →
        d.projection ((d.walls s).run t) ∉ E) ∧
    (∀ s j t, 1 ≤ j → 0 < gap q s j → excursionRecord d s j t →
      ordinaryRecord d q T s j t) ∧
    denseProbes d q T z := by
  refine ⟨h1.1, h1.2, fun hE => ⟨fun h => h2.1 (hN hE ?_), fun s j t hj ht h => h2.2 s j t hj ht (hN hE ?_)⟩, h3, h4⟩
  · rw [hp] at h; exact h
  · obtain ⟨y, -, hy⟩ := ht.1.2
    rw [hp] at h
    have e : d.reading s t = y := by
      show (value ((d.walls s).run t)).re = y
      rw [← hy]; rfl
    show d.chart (raw (realPt (d.reading s t))) ∈ E
    rw [e, hy]; exact h

/-- The chart of a record is read from the driver up to the collision. -/
theorem chart_eq (h : d.record q x) {W : ℝ≥0 → ℝ} {ρ : Rec} {w : ℝ} (ht : collisionTime q x = ρ.1) (hW : ∀ u ≤ ρ.1, x.1.W u = W u) (hw : W ρ.1 = w) :
    d.chart = chtOf W ρ w := by
  have hc := cut_eq h
  obtain ⟨-, -, -, -, a, -⟩ := h.1
  rw [a, hc, ht]
  funext z
  show pt (radialInv x.1.W ρ.1 (cis (x.1.W ρ.1) * value z)) = pt _
  rw [hW _ le_rfl, hw, N77_2Fin.inv_congr' (W' := W) fun u hu => by rw [hW u hu]]

/-- What the record says about the driver. -/
theorem rcd_W {ρ : Rec} (h : rcd p x = ρ) : collisionTime p x = ρ.1 ∧ (∀ u ≤ ρ.1, x.1.W u = ρ.2.1.1 u) ∧ ρ.2.1.1 ρ.1 = ρ.2.2.w := by
  subst h
  refine ⟨rfl, fun u hu => ?_, ?_⟩
  · show x.1.W u = x.1.W (min (collisionTime p x) u); exact congrArg _ (min_eq_right hu).symm
  · show x.1.W (min (collisionTime p x) (collisionTime p x)) = x.1.W (collisionTime p x); rw [min_self]

/-- A sure property is sure in almost every fibre, for the law of the record. -/
theorem fibre_map {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {F : Ω → X} {K : X → Measure Ω} (hK : Given P F id K)
    {A : Ω → Prop} (hA : ∀ᵐ x ∂P, A x) : ∀ᵐ ρ ∂P.map F, ∀ᵐ x ∂K ρ, A x := by
  set N := toMeasurable P {x | ¬ A x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hA
  have h1 := hK.2.2.2.2 univ N MeasurableSet.univ hN
  have h2 : {ω | F ω ∈ univ ∧ id ω ∈ N} = N := by ext; simp
  rw [h2, h0, preimage_univ, Measure.restrict_univ] at h1
  have h3 : AEMeasurable (fun ρ => K ρ N) (P.map F) := (Measure.measurable_coe hN).comp_aemeasurable hK.2.2.1
  have h4 : ∫⁻ ρ, K ρ N ∂P.map F = 0 := by rw [lintegral_map' h3 hK.1]; exact h1.symm
  filter_upwards [(lintegral_eq_zero_iff' h3).1 h4] with ρ h5
  exact ae_iff.2 (measure_mono_null (subset_toMeasurable _ _) h5)

/-- The turns which go to `E`, if they are a null set. -/
def bad (f : SphereMap) (E : Region) : Set ℝ := if harmonicNullIn f E then {y : ℝ | f (raw (realPt y)) ∈ E} else ∅

theorem bad_null (f : SphereMap) (E : Region) : volume (bad f E) = 0 := by
  unfold bad; split_ifs with h
  · exact null_turns h
  · exact measure_empty

theorem bad_sub {f : SphereMap} {E : Region} (h : harmonicNullIn f E) : {y : ℝ | f (raw (realPt y)) ∈ E} ⊆ bad f E := by
  unfold bad; rw [ite_eq_left h]

/-- **72.4 from the steps.** -/
theorem statement_of_steps (h3 : ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, oriented p x fun q y => ∃ d : ConeCollision, d.record q y ∧ N72_3Fin.Rec4.Rt q d) (s1 : FibStep) (s2 : GeoStep) (s3 : LandStep) (s4 : OrdStep) (s5 : ProbeStep) : Statement := by
  intro p hg hr hc
  have hF : Fit p := ⟨hg, hr, hc⟩
  obtain ⟨J, hJ, hρ⟩ := s1 p hF
  refine ⟨J, hJ, ?_⟩
  -- the record exists in almost every fibre
  have h4 : ∀ᵐ ρ ∂(markedLaw p).map (rcd p), ∀ᵐ x' ∂J ρ, oriented p x' fun q y => ∃ d : ConeCollision, d.record q y ∧ N72_3Fin.Rec4.Rt q d :=
    fibre_map hJ (h3 p hF)
  -- all conclusions for a full event of the law after the collision
  have key : ∀ q, Fit q → ∀ (w : ℝ) (z : ℕ → ℝ), DenseRange z → ∀ T, Full (dual q.K) T → ∀ N : Set ℝ, volume N = 0 →
      ∀ᵐ u ∂one q w, ∀ d, Fut q u d → GeoC q d ∧ LandC N d ∧ OrdC q T d ∧ denseProbes d q T z := by
    intro q hq w z hz T hT N hN
    filter_upwards [s2 q hq w, s3 q hq w N hN, s4 q hq w T hT, s5 q hq w T hT z hz] with u a b c e d hd
    exact ⟨a d hd, b d hd, c d hd, e d hd⟩
  filter_upwards [h4, hρ] with ρ₀ h5 ⟨ρ, h6, h7, h8⟩
  intro z hz E T hT hTf
  have k1 := h7 _ (key p hF ρ.2.2.w z hz T ⟨hT, hTf⟩ _ (bad_null (chtOf ρ.2.1.1 ρ ρ.2.2.w) E))
  have k2 : ∀ᵐ x' ∂J ρ₀, (reflected p).good → (∀ i : (markedWord p).Idx, x'.1.gap (markedWord p) i (collisionTime p x') = fullTurn) →
      ∀ g, Reflects p x' g → collisionTime (reflected p) (reverseDriver p x'.1, g) = collisionTime p x' →
      Sees (fun u => ∀ d, Fut (reflected p) u d → GeoC (reflected p) d ∧
        LandC (bad (chtOf (fun t => -ρ.2.1.1 t) ρ (-ρ.2.2.w)) ((atInfinity (fun z => star z)) '' E)) d ∧
        OrdC (reflected p) T d ∧ denseProbes d (reflected p) T z) (fut (reflected p) (reverseDriver p x'.1, g)) := by
    by_cases hq : (reflected p).good
    · have hq' : Fit (reflected p) := ⟨hq, hr, hc⟩
      filter_upwards [h8 _ hq' (key (reflected p) hq' (-ρ.2.2.w) z hz T ⟨hT, hTf⟩ _ (bad_null _ _))] with x' h _ using h
    · exact ae_of_all _ fun x' h => (hq h).elim
  filter_upwards [h5, h6, k1, k2] with x' a1 a2 a3 a4
  obtain ⟨b1, b2, b3⟩ := rcd_W a2
  rcases a1 with ⟨c1, d, c2, cR⟩ | ⟨c1, g, c2, c3, c4, c5, c6, c7, d, c8, cR⟩
  · obtain ⟨v, e1, e2, e3, e4⟩ := a3 c1
    obtain ⟨f1, f2, f3, f4⟩ := e4 d (fut_of_record c2 cR e1 e2 e3)
    refine Or.inl ⟨c1, d, c2, clauses f1 f2 f3 f4 ?_ ?_⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, a, -⟩ := c2.1; exact a
    · have e : toFrame p x' E = E := ite_eq_left c1
      rw [e, chart_eq c2 b1 b2 b3]
      exact bad_sub
  · obtain ⟨v, e1, e2, e3, e4⟩ := a4 c3 c1 g c2 c4
    obtain ⟨f1, f2, f3, f4⟩ := e4 d (fut_of_record c8 cR e1 e2 e3)
    refine Or.inr ⟨c1, g, c2, c3, c4, c5, c6, c7, d, c8, clauses f1 f2 f3 f4 ?_ ?_⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, a, -⟩ := c8.1; exact a
    · have hn : ¬ x'.1.fullFusion (markedWord p) (collisionTime p x') := fun hf => by
        have h1 := hf ⟨0, by simp [markedWord, N72_3Fin.markedWord]⟩
        rw [c1] at h1
        have : 0 < fullTurn := by unfold fullTurn; positivity
        exact this.ne' h1
      have e : toFrame p x' E = (atInfinity (fun z => star z)) '' E := ite_eq_right hn
      rw [e, chart_eq c8 (W := fun t => -ρ.2.1.1 t) (ρ := ρ) (w := -ρ.2.2.w) (c4.trans b1)
        (fun u hu => by show -x'.1.W u = _; rw [b2 u hu]) (by rw [b3])]
      exact bad_sub

end IGBlueprint.Lib.N72_4Fin
