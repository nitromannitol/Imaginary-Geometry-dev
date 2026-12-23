import IGBlueprint.Lib.N11_3FinTig
import IGBlueprint.Lib.N11_3WidClsB
import IGBlueprint.Lib.N11_3WidCtgC

/-! # Node 11.3 for wider gates: two experiments which agree near the gates have close laws of the records

`bounded`: the two laws of a valid comparison are comparable, from node 11.1. `tight`: they are close if the two charts agree
in a long band around the gates. The density `D` of the initial laws is almost one off a small set, which is
small also given the record by `contig`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.Wid.N11_3Fin

open IGBlueprint.Lib.N11_3Fin

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinAff
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row obs initial measurable_obs)
open IGBlueprint.Lib.Wid.N11_1Rep (Law whole all finite_records joint_eq)

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- **The two laws of a comparison are comparable.** -/
theorem bounded (k δ B : ℝ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ) : ∃ M : ℝ, 0 < M ∧
    ∀ C : Comparison n, C.valid N B δ → Near M (C.law k true) (C.law k false) := by
  obtain ⟨M, g, ok, m, hM, h, -⟩ := N11_1Rep.n11_1_rep k δ B hk hδ hB n N
  refine ⟨M, hM, fun C hC => ?_⟩
  obtain ⟨h1, -, -, h2, h3⟩ := h C hC
  exact Near.of_log h1 (h2.mono fun x hx => h3 x hx)

/-- **Two experiments which agree near the gates have close laws.** -/
theorem tight (k δ B : ℝ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧
    ∀ C : Comparison n, C.valid N B δ → C.before.d.agrees C.alt.d (C.before.nearby R) →
      Near ε (C.law k true) (C.law k false) := by
  obtain ⟨c, hc, hctg⟩ := contig k δ B n N hk hδ hB
  -- the numbers
  obtain ⟨θ, hθ, hθ1, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Real.exp (-ε) ≤ (1 - θ) ^ 2 := by
    refine ⟨1 - Real.exp (-ε / 2), by rw [sub_pos, Real.exp_lt_one_iff]; linarith, by linarith [Real.exp_pos (-ε / 2)], ?_⟩
    rw [sub_sub_cancel, ← Real.exp_nat_mul]
    exact le_of_eq (by congr 1; push_cast; ring)
  set L := 3 * (c + 1) / θ with hL
  have hL0 : 0 < L := by positivity
  set K₀ := 3 * Real.exp L / θ with hK
  have hK0 : 0 < K₀ := by positivity
  set η := θ ^ 3 / (24 * K₀) with hη
  have hη0 : 0 < η := by positivity
  have hsm : c / L + Real.exp L / K₀ + K₀ * (8 * η / θ ^ 2) ≤ θ := by
    have a1 : c / L ≤ θ / 3 := by
      rw [hL, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have a2 : Real.exp L / K₀ = θ / 3 := by
      rw [hK, div_div_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]; ring
    have a3 : K₀ * (8 * η / θ ^ 2) = θ / 3 := by
      rw [hη]; field_simp; norm_num
    rw [a2, a3]; linarith
  obtain ⟨R, hR, hcls⟩ := cls k δ B n N hk hδ hB hη0
  refine ⟨R, hR, fun C hC ha => ?_⟩
  have haf := hcls _ _ (Pr.of hC) ha
  have hv := hC.2.2.2.1
  have hrd := fun t => all.read all.conv k δ B n N hk hδ (C.A t) C.S (hv t) hC.1
  choose h1 h2 h3 K hK d f using hrd
  obtain ⟨D, hD, z1, z2⟩ := N11_1Rep.exchange all.start all.one all.step all.fin all.cap hk hδ hC h1 h2
  have fin := fun t => finite_records hk.1 (hv t) C.S
  have hKm := fun t => Kernel.IsMarkovKernel.map (K t) (measurable_obs (k := k) (hv t))
  have hz : ∀ t, IsProbabilityMeasure (initial k (C.A t)) := fun t => (h3 t).prob' (hv t)
  have hz0 := hz false; have hz1 := hz true; have f0 := fin false; have f1 := fin true
  have m0 := hKm false; have m1 := hKm true
  have hj := fun t => joint_eq hk.1 (hv t) (h1 t) (h2 t) (d t)
  have hr : ∀ t, (C.A t).records k C.S = (N11_1FinDefs.joint k (C.A t) C.S).map Prod.fst := fun t => by
    have := hKm t; have := fin t
    rw [hj t]; exact (Measure.fst_compProd _ _).symm
  have hg : ∀ t, ∀ᵐ e ∂(C.A t).records k C.S, Ctg c (initial k (C.A t)) ((K t).map (obs k (C.A t)) e) := fun t => by
    filter_upwards [f t] with e ⟨m, hm⟩
    rw [Kernel.map_apply _ (measurable_obs (hv t))]
    exact hctg _ (hv t) e _ m hm
  have z2' := withDensity_back (hD.comp measurable_snd) z2
  have z1' := withDensity_back hD z1
  have key : ∀ {ν μ : Measure Curve}, (∀ S, MeasurableSet S → ENNReal.ofReal ((1 - θ) ^ 2) * μ S ≤ ν S) →
      μ ≤ ENNReal.ofReal (Real.exp ε) • ν := fun {ν μ} h => Measure.le_iff.2 fun S hS => by
    rw [Measure.smul_apply, smul_eq_mul]
    calc μ S = ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (Real.exp (-ε)) * μ S) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_right ((mul_le_mul_left (ENNReal.ofReal_le_ofReal hθε) _).trans (h S hS)) _
  have s1 : (C.A false).records k C.S ≤ ENNReal.ofReal (Real.exp ε) • (C.A true).records k C.S := key fun S hS =>
    one_side hD z1 hθ hθ1 haf hL0 hK0 hη0.le hc hsm (hj false) z2 (hr true) (hg false) hS
  have s2 : (C.A true).records k C.S ≤ ENNReal.ofReal (Real.exp ε) • (C.A false).records k C.S := key fun S hS =>
    one_side hD.inv z1' hθ hθ1 (by rw [af_comm]; exact haf) hL0 hK0 hη0.le hc hsm (hj true) z2' (hr false) (hg true) hS
  exact Near.restrict ⟨s2, s1⟩ _

end IGBlueprint.Lib.Wid.N11_3Fin
