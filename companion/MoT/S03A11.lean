import MoT.S03A11A

/-!
# Two facts of pure measure theory (text §3, `05-field.tex`, pieces A11 and M1)

* `all_charts`: a rule which recovers the field from the area almost surely in each fixed chart can be
  replaced by one rule which does it almost surely in all charts of a group simultaneously
  (last step of 3.3, and `35-tagfield.tex`, lines 204 to 227).
* `determination`: a variable whose two conditionally independent copies agree is a function of the
  conditioning.

Differences from the plan (all in the direction of more strength):
* the new rule `R'` depends only on the old rule `R`, not on the random field nor on `ρ`: the text
  says "a single Borel rule";
* `ρ` need only be equivariant on the orbit of almost every field (this is what A4 gives), so no
  invariant Borel set of good fields has to be split off;
* the measure `P` may be infinite (disks, spheres); no topology on `Γ`; `M` need not be standard Borel.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace MoT.S03A11

universe u

/-- **All charts of a group at once** (abstract last step of 3.3). `Γ` is a measurable group with a
nonzero σ-finite measure `μ` which left translations preserve up to null sets (for example Haar
measure). `Γ` acts measurably on the fields `F` and on the measures `M`; `R` is a rule which gives
back a field from its measure. Then there is one measurable rule `R'` such that for every random
field `h` and every `ρ` (field ↦ measure): if `ρ` respects the action on the orbit of almost every
field, and if for each fixed `g`, almost surely, `R` recovers the field `g • h`, then almost surely
`R'` recovers `g • h` for all `g ∈ Γ` simultaneously. -/
theorem all_charts {Γ F M : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableMul₂ Γ] [MeasurableInv Γ]
    (μ : Measure Γ) [SigmaFinite μ] [NeZero μ]
    (hμ : ∀ g : Γ, Measure.QuasiMeasurePreserving (fun x => g * x) μ μ)
    [MeasurableSpace F] [StandardBorelSpace F] [MulAction Γ F] [MeasurableSMul₂ Γ F]
    [MeasurableSpace M] [MulAction Γ M] [MeasurableSMul₂ Γ M]
    (R : M → F) (hR : Measurable R) :
    ∃ R' : M → F, Measurable R' ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (ρ : F → M) (h : Ω → F),
        Measurable ρ → AEMeasurable h P →
        (∀ᵐ ω ∂P, ∀ g : Γ, ρ (g • h ω) = g • ρ (h ω)) →
        (∀ g : Γ, ∀ᵐ ω ∂P, R (ρ (g • h ω)) = g • h ω) →
        ∀ᵐ ω ∂P, ∀ g : Γ, R' (ρ (g • h ω)) = g • h ω := by
  rcases isEmpty_or_nonempty F with hF | hF
  · exact ⟨R, hR, fun P _ ρ h _ _ _ _ => ae_of_all _ fun ω => (hF.false (h ω)).elim⟩
  obtain ⟨pick, hpick, hpick'⟩ := exists_pick F
  set ν := μ.toFinite with hν
  have hae : ae ν = ae μ := ae_toFinite
  -- the value read in the chart moved by `g⁻¹`, moved back
  have hK : Measurable fun p : M × Γ => p.2 • R (p.2⁻¹ • p.1) :=
    measurable_snd.smul (hR.comp (measurable_snd.inv.smul measurable_fst))
  refine ⟨fun m => pick (ν.map fun g => g • R (g⁻¹ • m)), ?_, ?_⟩
  · refine hpick.comp ?_
    have h1 : (fun m => ν.map fun g : Γ => g • R (g⁻¹ • m))
        = fun m => (ν.map (Prod.mk m)).map fun p : M × Γ => p.2 • R (p.2⁻¹ • p.1) := by
      funext m
      rw [Measure.map_map hK measurable_prodMk_left]
      rfl
    rw [h1]
    exact (Measure.measurable_map _ hK).comp Measurable.map_prodMk_left
  intro Ω _ P _ ρ h hρ hh heq hrec
  -- Fubini: almost surely the rule works in almost every chart
  have hmeas : MeasurableSet
      {p : Ω × Γ | p.2 • R (p.2⁻¹ • ρ (hh.mk h p.1)) = hh.mk h p.1} := by
    have h1 : Measurable fun p : Ω × Γ => hh.mk h p.1 := hh.measurable_mk.comp measurable_fst
    exact measurableSet_eq_fun (hK.comp ((hρ.comp h1).prodMk measurable_snd)) h1
  have hfub : ∀ᵐ ω ∂P, ∀ᵐ g ∂μ, g • R (g⁻¹ • ρ (hh.mk h ω)) = hh.mk h ω := by
    refine (Measure.ae_ae_comm hmeas).2 (ae_of_all _ fun g => ?_)
    filter_upwards [heq, hrec g⁻¹, hh.ae_eq_mk] with ω h1 h2 h3
    rw [← h3, ← h1, h2, smul_inv_smul]
  filter_upwards [heq, hfub, hh.ae_eq_mk] with ω h1 h2 h3 g₀
  rw [← h3] at h2
  have hm : Measurable fun g : Γ => g • R (g⁻¹ • ρ (g₀ • h ω)) :=
    hK.comp measurable_prodMk_left
  have : IsProbabilityMeasure (ν.map fun g : Γ => g • R (g⁻¹ • ρ (g₀ • h ω))) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  refine hpick' _ _ ?_
  refine (ae_map_iff hm.aemeasurable (measurableSet_singleton (g₀ • h ω))).2 ?_
  rw [hae]
  filter_upwards [(hμ g₀⁻¹).ae h2] with g hg
  show g • R (g⁻¹ • ρ (g₀ • h ω)) = g₀ • h ω
  have h4 : g₀ • ((g₀⁻¹ * g) • R ((g₀⁻¹ * g)⁻¹ • ρ (h ω))) = g₀ • h ω := congrArg (g₀ • ·) hg
  rw [h1 g₀, ← h4]
  simp [mul_smul]

/-- **Determination.** `κ` is the conditional law of `Y` given `X`. If two copies of `Y`, drawn
independently from `κ` given `X`, agree almost surely, then `Y = f(X)` almost surely for a Borel
function `f`; and `f` is almost surely the inverse of every Borel `g` with `X = g(Y)`. -/
theorem determination {Ω E F : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]
    {X : Ω → E} {Y : Ω → F} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hdiag : ∀ᵐ p ∂((P.map X) ⊗ₘ (condDistrib Y X P ×ₖ condDistrib Y X P)), p.2.1 = p.2.2) :
    ∃ f : E → F, Measurable f ∧ (∀ᵐ ω ∂P, Y ω = f (X ω)) ∧
      ∀ g : F → E, Measurable g → (∀ᵐ ω ∂P, X ω = g (Y ω)) →
        (∀ᵐ y ∂(P.map Y), f (g y) = y) ∧ (∀ᵐ x ∂(P.map X), g (f x) = x) := by
  obtain ⟨pick, hpick, hpick'⟩ := exists_pick F
  set κ := condDistrib Y X P with hκ
  have hf : Measurable fun x => pick (κ x) := hpick.comp κ.measurable
  have hpt : ∀ᵐ x ∂(P.map X), ∀ᵐ y ∂(κ x), y = pick (κ x) := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hdiag] with x hx
    rw [Kernel.prod_apply] at hx
    obtain ⟨y, hy⟩ := exists_point (κ x) hx
    rwa [hpick' (κ x) y hy]
  have hY' : ∀ᵐ ω ∂P, Y ω = pick (κ (X ω)) := by
    have hS : MeasurableSet {p : E × F | p.2 = pick (κ p.1)} :=
      measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
    have h1 : ∀ᵐ p ∂((P.map X) ⊗ₘ κ), p.2 = pick (κ p.1) :=
      (Measure.ae_compProd_iff hS).2 hpt
    rw [hκ, compProd_map_condDistrib hX hY] at h1
    exact ae_of_ae_map (hX.prodMk hY) h1
  refine ⟨_, hf, hY', fun g hg hXg => ⟨?_, ?_⟩⟩
  · refine (ae_map_iff hY (measurableSet_eq_fun (hf.comp hg) measurable_id)).2 ?_
    filter_upwards [hY', hXg] with ω h1 h2
    show pick (κ (g (Y ω))) = Y ω
    rw [← h2, ← h1]
  · refine (ae_map_iff hX (measurableSet_eq_fun (hg.comp hf) measurable_id)).2 ?_
    filter_upwards [hY', hXg] with ω h1 h2
    show g (pick (κ (X ω))) = X ω
    rw [← h1, ← h2]

end MoT.S03A11
