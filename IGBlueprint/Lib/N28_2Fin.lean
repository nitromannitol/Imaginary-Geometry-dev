import IGBlueprint.Lib.Stm28_2
import IGBlueprint.Lib.N28_2FinTwoB
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N23_1Final

/-!
# Node 28.2 from the frozen 27.5 and two facts about conical receivers

`n28_2_from`: the exact conclusion of the frozen node 28.2. The hypotheses `Persistence p.q` and
`ConicalHelpers p.q` are NOT frozen statements: they are the strength which the frozen 27.3 and 27.5
lack (visits which are not fresh for the conical ray; helpers of a conical receiver).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint N25_6Fin

/-- **The second clause of node 28.2.** -/
theorem pair_rule (h22 : Frozen22_1) (h23 : Frozen23_1) (h275 : Frozen27_5) {p : Seed}
    (hp : p.good) (hk : p.q < 4) (hρ : p.ρ < avoid p.q) (hPe : Persistence p.q)
    (hCo : ConicalHelpers p.q) {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray}
    (hf : RayFamily b p P (fun _ => 0) θ h γ) {O : Window} {l : Sheet} (hO : O ≤ b.U)
    (hlz : l.z = 0) (hl : l.over O) {T : GatePair → Set HField} (hT : Typical p.q T) :
    ∀ᵐ x ∂P, ∀ (m n : ℤ) (s t : ℝ),
      (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m).pairedAt (Passage.fromRay b.U 0 (γ x 1) p (θ 1) n) s t →
      (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m).pos s ∈ points O →
      l.marked b.U (γ x 0) s m → l.marked b.U (γ x 1) t n →
        LocalRule p.q T (l.field O p (h x)) (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m)
          (Passage.fromRay b.U 0 (γ x 1) p (θ 1) n) s t := by
  have h1 : ∀ᵐ x ∂P, ∀ (q : ℚ × ℚ) (ρ : ℚ) (m n : ℤ), 0 < (ρ : ℝ) →
      Metric.closedBall (ratC q) ρ ⊆ points O → ∀ s t : ℝ,
      (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m).pairedAt (Passage.fromRay b.U 0 (γ x 1) p (θ 1) n) s t →
      (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m).pos s ∈ Metric.ball (ratC q) (ρ / 4) →
      l.marked b.U (γ x 0) s m → l.marked b.U (γ x 1) t n →
        LocalRule p.q T (l.field O p (h x)) (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m)
          (Passage.fromRay b.U 0 (γ x 1) p (θ 1) n) s t := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ae_all_iff.2 fun m => ae_all_iff.2 fun n => ?_
    by_cases hc : 0 < (ρ : ℝ) ∧ Metric.closedBall (ratC q) ρ ⊆ points O
    · filter_upwards [local_pair h22 h23 h275 hp hk hρ hPe hCo hf hO hlz hl hT hc.1 hc.2 m n]
        with x hx _ _ using hx
    · exact ae_of_all _ fun x a1 a2 => absurd ⟨a1, a2⟩ hc
  filter_upwards [h1] with x hx m n s t hst hs hm hn
  have hs0 : (Passage.fromRay b.U 0 (γ x 0) p (θ 0) m).pos s ≠ 0 := by
    show Complex.exp _ + 0 ≠ 0
    rw [add_zero]; exact Complex.exp_ne_zero _
  obtain ⟨q, ρ, h2, h3, -, h4⟩ := exists_ratball4 O.isOpen hs hs0
  exact hx q ρ m n h2 h3 s t hst h4 hm hn

/-- **Node 28.2** from the frozen 27.5, and from `Persistence` and `ConicalHelpers`. Nodes 22.1
and 23.1 are used as proved. -/
theorem n28_2_from (h275 : Frozen27_5)
    (hPe : ∀ k, flowing k → Persistence k) (hCo : ∀ k, flowing k → ConicalHelpers k) :
    IGBlueprint.Lib.Stm.n28_2 := by
  have h22 : Frozen22_1 := @N22_1Fin.n22_1_of
  have h23 : Frozen23_1 := @N23_1Fin.n23_1
  intro p hp hk hρ
  have hf : flowing p.q := ⟨hp.1, hk⟩
  refine ⟨represents h22 h23 h275 hp hk hρ (hPe _ hf) (hCo _ hf), ?_⟩
  intro Ω _ b P θ h γ hR O l hO hlz hl T hT
  exact pair_rule h22 h23 h275 hp hk hρ (hPe _ hf) (hCo _ hf) hR hO hlz hl hT

end IGBlueprint.Lib.N28_2Fin

#print axioms IGBlueprint.Lib.N28_2Fin.n28_2_from
