import IGBlueprint.Lib.N29_8PropPlane

/-!
# Node 29.8, proper domains: the coupling

A sample `(h, x)` in the proper domain `U` is coupled with a field `g` of the plane which has the same local field
in `O` up to the period. `coupled`: almost surely the stopped traces agree (`Same`) and the numbers of turns
agree with the number of periods.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_2Fin
  IGBlueprint.Lib.N25_6Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {U V O : Window} {m : ℂ → ℝ}
  {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray} {S : Fin 2 → PlaneField → Ray} {e : Fin 2 → PlaneField → PlaneRay}

theorem maximal_of (hUt : U ≠ ⊤) {φ : ℝ} {h : Ω → Fld U} {γ : Ω → Ray} (hs : RaySample (.proper U m) p P 0 φ h γ) :
    HasLawOn P (fun x => (γ x, moveField (around U 0) 0 (φ * p.σ) (h x)))
      (maximal p (around U 0) fun w => m (w + 0) + φ * p.σ) := by
  have h1 := hs.2.2
  dsimp only at h1
  rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hUt)] at h1
  exact h1

/-- The properties of the rays of a proper sample. -/
theorem proper_facts (hp : p.good) (hk : p.q < 4) (hU : properData U m)
    (hs : ∀ i, RaySample (.proper U m) p P 0 (θ i) h (fun x => γ x i)) (hab : Pr V O) (hO : insideCompactly O U)
    {G : ModField O p.r → Curve} (hG : Reads p V O G) :
    ∀ᵐ x ∂P, ∀ i, Rg p (around U 0) (γ x i) ∧ N28_2Fin.Fine (around U 0) (γ x i) ∧
      G (reduceField p.r (restrictField O (moveField (around U 0) 0 (θ i * p.σ) (h x)))) =
        (Ray.stop (around U 0) V (γ x i)).exitPath V := by
  rw [ae_all_iff]; intro i
  have hl := maximal_of hU.2.2.2.1 (hs i)
  have hV := N30_2Around.properData_around (z := 0) (θ i * p.σ) hU.1 hU.2.2.2.1 hU.2.1 hU.2.2.2.2 hU.2.2.1
  have hO' : insideCompactly O (around U 0) := by rwa [N25_6Fin.around_zero]
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hV
  filter_upwards [N25_1Fin.rg_proper E hl, N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hk (properFits hU)
    (hs i), hG.proper hp hk hV hab hO' hl] with x h1 h2 h3 using ⟨h1, h2, h3⟩

/-- The rule of 27.5 under a coupling, on one disc. -/
theorem rule_coupled (h27 : N28_4Fin.Frozen27_5) (hp : p.good) (hk : p.q < 4) (hU : properData U m) [IsProbabilityMeasure P]
    (hh : HasLawOn P h (gffLaw U m)) {φ φ' : ℝ} {x : Ω → Ray} {T : PlaneField → Ray}
    (hs : RaySample (.proper U m) p P 0 φ h x) (hT : RaySample (.plane p.r) p (plaw p) 0 φ id T) {N : ℤ}
    (hφ : φ' * p.σ = φ * p.σ + N * p.r) {J : Measure (Ω × PlaneField)} [IsProbabilityMeasure J]
    (h1 : J.map Prod.fst = P) (h2 : J.map Prod.snd ≪ plaw p) (q : (ℚ × ℚ) × ℚ) (M : ℤ) (hq : 0 < (q.2 : ℝ))
    (h0 : (0 : ℂ) ∉ Metric.ball (ratC q.1) (q.2 : ℝ)) (hqU : rb q ≤ U) :
    ∀ᵐ z ∂J, (discSheet 0 (ratC q.1) M).field (rb q) p (shift (h z.1) (-(N * p.r))) =
        (discSheet 0 (ratC q.1) M).field (rb q) p z.2 → ∀ (m n : ℤ) (s t : ℝ),
        (Passage.fromRay U 0 (x z.1) p φ' m).freshAt (Passage.fromRay ⊤ 0 (T z.2) p φ n) s t →
        (Passage.fromRay U 0 (x z.1) p φ' m).pos s ∈ points (rb q) →
        (discSheet 0 (ratC q.1) M).marked U (x z.1) s m → (discSheet 0 (ratC q.1) M).marked ⊤ (T z.2) t n →
          LocalRule p.q (fun _ => univ) ((discSheet 0 (ratC q.1) M).field (rb q) p (shift (h z.1) (-(N * p.r))))
            (Passage.fromRay U 0 (x z.1) p φ' m) (Passage.fromRay ⊤ 0 (T z.2) p φ n) s t := by
  have := isProb_plaw hp
  have hov : (discSheet 0 (ratC q.1) M).over (rb q) := discSheet_over hq h0 M
  have ha := onSheet_shift (θ' := φ') (d := -(N * p.r)) (l := discSheet 0 (ratC q.1) M) hp hU
    (by rw [hφ]; ring) hh hs rfl hqU hov
  have hb := onSheet_plane (O := rb q) (l := discSheet 0 (ratC q.1) M) hp hT rfl hov
  refine ae_of_couplings P (plaw p) J (h1 ▸ Measure.AbsolutelyContinuous.rfl) h2 fun Q hQ hQ1 hQ2 => ?_
  exact h27 Q p.q (rb q) (.proper U fun w => m w + -(N * p.r)) (.plane p.r) p p (discSheet 0 (ratC q.1) M)
    (discSheet 0 (ratC q.1) M) φ' φ (fun z => shift (h z.1) (-(N * p.r))) (fun z => z.2) (fun z => x z.1)
    (fun z => T z.2) ⟨hp.1, hk⟩ hQ (onSheet_comp measurable_fst hQ1 ha) (onSheet_comp (X := Prod.snd) measurable_snd hQ2 hb)
    (fun _ => univ) (N29_1.typical_univ p.q)

/-- The local field on a sheet is a function of the local field. -/
theorem field_congr {l : Sheet} {B U' : Window} {h : Fld U} {g : Fld U'} (hB : B ≤ O) (hO : O ≤ U) (hO' : O ≤ U')
    {d : ℝ} (e : restrictField O h = shift (restrictField O g) d) :
    l.field B p (shift h (-d)) = l.field B p g := by
  have h1 : restrictField B (shift h (-d)) = restrictField B g := by
    rw [N29_12Fin.restrict_shift (hB.trans hO), ← restrict_restrict hB hO, e, N29_12Fin.restrict_shift hB,
      N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero, restrict_restrict hB hO']
  unfold Sheet.field
  rw [h1]

end IGBlueprint.Lib.N29_8Prop
