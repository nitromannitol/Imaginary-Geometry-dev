import IGBlueprint.Lib.N27_5FamGeo

/-!
# Node 27.5: short helpers for a family

`famHelped`: in an ordinary family over a dense list, the curves of the conditional law `cl` of one ray given
the field are helped by the other rays of the family. The first clause of node 27.3 (`ShortHelpers k`) is a
hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N28_2Fin (Fine RayStd decR encR decR_encR measurable_encR measurable_decR Std raysOf)
open IGBlueprint.Lib.N43_1Fin (Reads Pair)

section

variable {k : ℝ}

/-- **Every ray of a family over a dense list has confined helpers among the other rays.** -/
theorem ae_confined (hS : ShortHelpers k) {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω}
    {z : ℕ → ℂ} {φ : ℝ} {g : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hO : OrdinaryFamily b k P z (fun _ => φ) g γ) (hd : denseList b.U z) (j : ℕ) :
    ∀ᵐ x ∂P, ∀ r u v, r < u → u < v → (Passage.ray b.U (z j) (γ x j) k φ).freshInterval r v →
      ∀ O ∈ 𝓝 ((Passage.ray b.U (z j) (γ x j) k φ).pos r), ∃ i : {i // i ≠ j},
        (Passage.ray b.U (z j) (γ x j) k φ).confinedHelper (Passage.ray b.U (z i) (γ x i) k φ) k r u v O := by
  let σ : ℕ → ℕ := fun n => Nat.casesOn n j fun i => if i < j then i else i + 1
  have hσ : Function.Injective σ := by
    intro m n h
    rcases m with - | m <;> rcases n with - | n
    · rfl
    · have h' : j = if n < j then n else n + 1 := h
      split_ifs at h' <;> omega
    · have h' : (if m < j then m else m + 1) = j := h
      split_ifs at h' <;> omega
    · have h' : (if m < j then m else m + 1) = if n < j then n else n + 1 := h
      split_ifs at h' <;> omega
  have h1 : OrdinaryFamily b k P (z ∘ σ) (fun _ => φ) g (fun x i => γ x (σ i)) := ordinary_precomp hO σ hσ
  filter_upwards [hS b P (z ∘ σ) φ g (fun x i => γ x (σ i)) h1 (dense_skip hd j)] with x hx r u v hru huv hf O hN
  obtain ⟨i, hi, h2⟩ := hx r u v hru huv hf O hN
  exact ⟨⟨σ i, fun h => hi (hσ h)⟩, h2⟩

/-- **The curves of the conditional law of one ray are helped by the other rays.** The first clause of node 27.3
is the hypothesis `hS`. -/
theorem famHelped (hk : flowing k) (hS : ShortHelpers k) : FamHelped k := by
  intro V m Λ z φ hO hd w hw j hz
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have hb : (Background.proper V m).fits (.flow k 0 0) := hO.2.1
  have hVt : V ≠ ⊤ := by
    rcases hb.1 with h | h
    · exact h.2.1
    · exact h.2.2.elim
  have hprob : IsProbabilityMeasure Λ := hO.2.2.1
  have hstd : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  have hγ : ∀ i, Measurable fun x : Std V => raysOf x i := fun i =>
    measurable_decR.comp ((measurable_pi_apply i).comp measurable_snd)
  -- the other rays, as codes
  let Y : ({i // i ≠ j} → Ray) → {i // i ≠ j} → RayStd := fun g i => encR (g i)
  have hY : Measurable Y := measurable_pi_iff.2 fun i => measurable_encR.comp (measurable_pi_apply i)
  obtain ⟨R, hR, h2, h3⟩ := fam_law hp hVt measurable_fst hγ hO.2 j hw hz hY
  have hC : Measurable fun x : Std V => R (raysOf x j) := hR.comp (hγ j)
  have hX : Measurable fun x : Std V => (x.1, Y fun i => raysOf x i) :=
    measurable_fst.prodMk (hY.comp (measurable_pi_iff.2 fun i => hγ i))
  have h1 : ∀ᵐ x ∂Λ, ∀ i, Rg (.flow k 0 0) (around V (z i)) (raysOf x i) := ae_all_iff.2 fun i =>
    N43_1Fin.ae_rg_one hp hb (hO.2.2.2.2.1 i)
  have hF : ∀ᵐ x ∂Λ, Fine (around V (z j)) (raysOf x j) :=
    N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp (show (Seed.flow k 0 0).q < 4 from hk.2) hb
      (hO.2.2.2.2.1 j)
  have hdec : ∀ᵐ x ∂Λ, ∀ i, decR (encR (raysOf x i)) = raysOf x i := by
    filter_upwards [h1] with x hx i
    exact decR_encR fun n => ((hx i).adm n).good
  let f : (Fld V × ({i // i ≠ j} → RayStd)) → {i // i ≠ j} → Passage := fun y i =>
    Passage.ray V (z i) (decR (y.2 i)) k φ
  have h4 : ∀ᵐ y ∂Λ.map fun x => ((x.1, Y fun i => raysOf x i), R (raysOf x j)), HelpedI (f y.1) y.2 := by
    refine N27_3Fin.ae_map_of_ae (hX.prodMk hC) ?_
    filter_upwards [ae_confined hS hO hd j, h2, hF, hdec] with x x1 x2 x3 x4
    have e : f (x.1, Y fun i => raysOf x i) = fun i : {i // i ≠ j} =>
        Passage.ray V (z i) (raysOf x i) k φ := funext fun i => by
      show Passage.ray V (z i) (decR (encR (raysOf x i))) k φ = _
      rw [x4]
    show HelpedI (f (x.1, Y fun i => raysOf x i)) (R (raysOf x j))
    rw [e]
    exact helpedI_of x3 x2 x1
  have := cl_markov hp hw hz (φ * (Seed.flow k 0 0).σ)
  have h5 := Measure.ae_ae_of_ae_compProd (h3.2.ae_le h4)
  have h6 := ae_of_ae_map hX.aemeasurable h5
  filter_upwards [h6, hdec] with x x1 x2
  have e : f (x.1, Y fun i => raysOf x i) = fun i : {i // i ≠ j} =>
      Passage.ray V (z i) (raysOf x i) k φ := funext fun i => by
    show Passage.ray V (z i) (decR (encR (raysOf x i))) k φ = _
    rw [x2]
  have x3 : ∀ᵐ y ∂cl (.flow k 0 0) (z j) (φ * (Seed.flow k 0 0).σ) w.1 w.2 (restrictField w.2 x.1),
      HelpedI (f (x.1, Y fun i => raysOf x i)) y := x1
  rw [e] at x3
  filter_upwards [x3] with y hy
  exact HelpedI.toC (f := fun i => Passage.ray V (z i) (raysOf x i) k φ) (σ := Subtype.val) hy

end

end IGBlueprint.Lib.N27_5Fin
