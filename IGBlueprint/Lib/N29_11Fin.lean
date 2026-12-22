import IGBlueprint.Lib.N29_11FinTrans

/-!
# Node 29.11: ordinary crossing bound

`n29_11_of`: the exact type of the frozen `IGBlueprint.n29_11`, from the exact frozen statements of
27.5, 28.2 and 29.2. Node 28.4 is not used, only its inputs 27.5 and 28.2; node 29.1 is contained in
29.2. The other inputs (22.1, 23.1, 25.2) are used as proved.

Whole plane (`ae_few`): the lifts of the ray `B'` of the second angle from the first seed separate
the log plane; the second ray stays between two consecutive ones by the rule of equal angles
(28.2, 27.5), and the lifts of the first ray alternate with them (29.2), so all crossings are with
one lift, where the rule for incongruent angles allows one direction only. Proper domains
(`proper_few`): stopped traces are read by the plane maps from the field in an interior window,
whose law is equivalent to the plane law up to constants (25.2).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_11Fin
open IGBlueprint IGBlueprint.Lib.N28_4Fin

/-- **Node 29.11** from the frozen 27.5, 28.2 and 29.2. -/
theorem n29_11_of
    (h27_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ)
      (O : Window) (b c : Background) (p q : Seed) (l j : Sheet)
      (θ φ : ℝ) (h : Ω → Fld b.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray)
      (_ : flowing k) (_ : IsProbabilityMeasure P)
      (_ : OnSheet P k b p θ h γ O l) (_ : OnSheet P k c q φ g δ O j)
      (T : GatePair → Set HField) (_ : Typical k T),
      ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) →
        ∀ (m n : ℤ) (s t : ℝ),
          let A := Passage.fromRay b.U l.z (γ x) p θ m
          let B := Passage.fromRay c.U j.z (δ x) q φ n
          A.freshAt B s t → A.pos s ∈ points O →
          l.marked b.U (γ x) s m → j.marked c.U (δ x) t n →
            LocalRule k T (l.field O p (h x)) A B s t)
    (h28_2 : ∀ (p : Seed), p.good → p.q < 4 → p.ρ < avoid p.q →
      representsReturns p ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
        (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
        RayFamily b p P (fun _ => 0) θ h γ →
        ∀ (O : Window) (l : Sheet), O ≤ b.U → l.z = 0 → l.over O →
        ∀ T, Typical p.q T →
        ∀ᵐ x ∂P, ∀ (m n : ℤ) (s t : ℝ),
          let a := Passage.fromRay b.U 0 (γ x 0) p (θ 0) m
          let c := Passage.fromRay b.U 0 (γ x 1) p (θ 1) n
          a.pairedAt c s t → a.pos s ∈ points O →
          l.marked b.U (γ x 0) s m → l.marked b.U (γ x 1) t n →
            LocalRule p.q T (l.field O p (h x)) a c s t)
    (h29_2 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        (a 0).between (b 0) (a 1))
    {Ω : Type} [MeasurableSpace Ω] (b : Background) (k : ℝ) (P : Measure Ω) (z : Fin 2 → ℂ)
    (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray) (hg : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P,
      let A := Passage.ray b.U (z 0) (γ x 0) k (θ 0)
      let B := Passage.ray b.U (z 1) (γ x 1) k (θ 1)
      (A.crossPairs B).encard ≤ 1 := by
  obtain ⟨hk, hb, hP, hh, hs⟩ := hg
  rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, hG, hm, hc⟩ | ⟨-, rfl⟩
  · have hh' : HasLawOn P h (gffLaw U m) := by
      have h1 : (Background.proper U m).law = gffLaw U m := ite_eq_right hU
      rwa [h1] at hh
    exact proper_few @h27_5 h28_2 @h29_2 hk z θ hG hU hc hm hh' hs
  · obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 @h27_5 h28_2 hk
    have hh' : P.map h = plaw (sd k) := hh.2
    have h1 := ae_few @h27_5 h28_2 @h29_2 hk hF (θ 0) (θ 1) (z 0) (z 1)
    have h2 := ae_ray hk hF (θ 0) (z 0)
    have h3 := ae_ray hk hF (θ 1) (z 1)
    rw [← hh'] at h1 h2 h3
    filter_upwards [ae_of_ae_map hh.1 h1, ae_of_ae_map hh.1 h2, ae_of_ae_map hh.1 h3,
      sample_ray hk hF hh (hs 0), sample_ray hk hF hh (hs 1)] with x h1 h2 h3 ⟨i, hi⟩ ⟨j, hj⟩
    have e1 : (Passage.ray ⊤ (z 0) (γ x 0) k (θ 0)).pos = ln F (θ 0) (z 0) (h x) := by
      rw [hi]; exact funext fun t => h2.pos_eq t
    have e2 : (Passage.ray ⊤ (z 1) (γ x 1) k (θ 1)).pos = ln F (θ 1) (z 1) (h x) := by
      rw [hj]; exact funext fun t => h3.pos_eq t
    refine encard_le_one_iff.2 fun q q' hq hq' => ?_
    have h4 := XP.of_cross hq
    have h5 := XP.of_cross hq'
    change XP (Passage.ray ⊤ (z 0) (γ x 0) k (θ 0)).pos (Passage.ray ⊤ (z 1) (γ x 1) k (θ 1)).pos _ _
      at h4 h5
    rw [e1, e2] at h4 h5
    exact h1 h4 h5

end IGBlueprint.Lib.N29_11Fin
