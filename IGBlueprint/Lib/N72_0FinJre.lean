import IGBlueprint.Lib.N72_0FinJrd
import IGBlueprint.Lib.N24_2FinIter

/-!
# Node 72.0, JoinStep: the readings at all rational times

`readings`: one countable family of functions reads, at every rational time `s`, the next piece of the driver from the field recharted at `s`, for all legal words
with a given total weight and a given `kap`. Each function sees the recharted field only near the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N40_2Rep (tw)

variable {q b C τ κ : ℝ} {a : CircleWord} {r : Radial}

theorem total_cut (r : Radial) (a : CircleWord) (s : ℝ≥0) : (r.atCut a s).total = a.total :=
  (N35_2Fin.sib_atCut (N35_2Fin.sib_refl a) r s).total_eq

theorem kap_cut (r : Radial) (a : CircleWord) (s : ℝ≥0) : kap q C (r.atCut a s) = kap q C a := by
  have h := N35_2Fin.sib_atCut (N35_2Fin.sib_refl a) r s
  unfold kap
  rw [h.sum_eq]
  simp only [N35_2Fin.Sib.lab_ρ, N35_2Fin.Sib.lab_offset]

/-- What one function reads at the time `s`. -/
def Rds (q b τ : ℝ) (g : ℕ → ℚ → ℚ → DiskField → (ℚ≥0 → ℝ)) (a : CircleWord) (r : Radial) (k : DiskField) : Prop :=
  ∀ (s : ℚ≥0) (n : ℕ) (R x : ℚ), (x : ℝ) ∈ Icc (0 : ℝ) 1 → ((st n : ℝ≥0) : ℝ) < (R : ℝ) ^ 2 / 256 → Fit (tw (-(r.W s)) (r.atCut a s)) x R →
    g n R x (nrm q τ (r.rechart (a.strength q) (chi q) b s k, r.W s)) = Pc (st n) (R / 8) (r.rest s)

/-- The functions see the field only near the tip. -/
def Lcl (q τ : ℝ) (g : ℕ → ℚ → ℚ → DiskField → (ℚ≥0 → ℝ)) : Prop := ∀ n (R x : ℚ) φ φ' w,
  restrictField (nr w (6 * R)) φ = restrictField (nr w (6 * R)) φ' → g n R x (nrm q τ (φ, w)) = g n R x (nrm q τ (φ', w))

/-- **The readings at all rational times.** -/
theorem readings (hq : 0 < q) (b τ κ : ℝ) : ∃ g : ℕ → ℚ → ℚ → DiskField → (ℚ≥0 → ℝ), Lcl q τ g ∧
    ∀ (a : CircleWord) (C : ℝ), a.legal → a.total = τ → kap q C a = κ → ∀ᵐ y ∂diskK q b C a, Rds q b τ g a y.1 y.2 := by
  have h0 : ∀ (n : ℕ) (R x : ℚ), ∃ g : DiskField → (ℚ≥0 → ℝ), Measurable g ∧
      (∀ φ φ' w, restrictField (nr w (6 * R)) φ = restrictField (nr w (6 * R)) φ' → g (nrm q τ (φ, w)) = g (nrm q τ (φ', w))) ∧
      ((x : ℝ) ∈ Icc (0 : ℝ) 1 → ((st n : ℝ≥0) : ℝ) < (R : ℝ) ^ 2 / 256 → ∀ (U : CircleWord) (C : ℝ), Fit (tw (-U.w) U) x R → U.total = τ → kap q C U = κ →
        ∀ᵐ y ∂diskK q b C U, g (nrm q τ (y.2, U.w)) = Pc (st n) (R / 8) y.1) := by
    intro n R x
    by_cases h : (x : ℝ) ∈ Icc (0 : ℝ) 1 ∧ ((st n : ℝ≥0) : ℝ) < (R : ℝ) ^ 2 / 256
    · obtain ⟨g, h1, h2, h3⟩ := read_at (q := q) (R := R) hq h.1 h.2 b τ κ
      exact ⟨g, h1, h2, fun _ _ => h3⟩
    · exact ⟨fun _ _ => 0, measurable_const, fun _ _ _ _ => rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose g hgm hgl hgr using h0
  refine ⟨g, fun n R x => hgl n R x, fun a C ha hτ hκ => ?_⟩
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ha
  have hL := N35_2Fin.diskK_spec q b C hq
  obtain ⟨K₀, hK₀, hK⟩ := exists_fibre hL.1
  have hpr : IsProbabilityMeasure (diskK q b C a) := hL.1.2 a ha.1
  have hR : ∀ᵐ x ∂diskK q b C a, Rg q (b / √q) a ε a x.1 := ae_pair (hL.2 a ha.1).1.1 (ae_rg (μ := b / √q) hq hε hcl)
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ae_all_iff.2 fun R => ae_all_iff.2 fun x => ?_
  by_cases hx : (x : ℝ) ∈ Icc (0 : ℝ) 1
  swap
  · exact ae_of_all _ fun _ h => absurd h hx
  by_cases hδ : ((st n : ℝ≥0) : ℝ) < (R : ℝ) ^ 2 / 256
  swap
  · exact ae_of_all _ fun _ _ h => absurd h hδ
  have hG := givenL_disk hL ha.1 hK (hR.mono fun _ h => h.gp) (s : ℝ≥0)
  have hmw : Measurable fun z : RadialCode => (wd a s z).w := by
    exact (RMk.measurable_cw.comp (measurable_wd a s))
  let S : Set (RadialCode × DiskPair) := {p | g n R x (nrm q τ (p.2.2, (wd a s p.1).w)) = Pc (st n) (R / 8) p.2.1}
  have hS : MeasurableSet S := measurableSet_eq_fun
    ((hgm n R x).comp ((meas_nrm q τ).comp (measurable_snd.snd.prodMk (hmw.comp measurable_fst)))) ((meas_Pc _ _).comp measurable_snd.fst)
  let κ' : Kernel RadialCode DiskPair := K₀.comap (wd a s) (measurable_wd a s)
  have hE : MeasurableSet {z | κ' z (Prod.mk z ⁻¹' Sᶜ) = 0} := (Kernel.measurable_kernel_prodMk_left hS.compl) (measurableSet_singleton 0)
  set E : Set RadialCode := {z | κ' z (Prod.mk z ⁻¹' Sᶜ) = 0} with hEd
  have hS' : MeasurableSet {p : RadialCode × DiskPair | p.1 ∈ E → p ∈ S} := by
    have : {p : RadialCode × DiskPair | p.1 ∈ E → p ∈ S} = (Prod.fst ⁻¹' E)ᶜ ∪ S := by ext p; simp [imp_iff_not_or]
    rw [this]; exact (measurable_fst hE).compl.union hS
  have h2 : ∀ᵐ p ∂((diskK q b C a).map fun x => cod s x.1) ⊗ₘ κ', p.1 ∈ E → p ∈ S := by
    refine (Measure.ae_compProd_iff hS').2 (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ E
    · have : ∀ᵐ y ∂κ' z, (z, y) ∈ S := hz
      filter_upwards [this] with y hy _ using hy
    · exact ae_of_all _ fun _ h => absurd h hz
  rw [← hG.map_eq] at h2
  filter_upwards [ae_of_ae_map (hG.mF.prodMk hG.mG) h2, hR] with y h3 h4 _ _ hF
  have e1 : wd a s (cod s y.1) = y.1.atCut a s := wd_cod h4.gp.cset h4.gp.life _ _
  have h5 : cod s y.1 ∈ E := by
    have h6 : ∀ᵐ v ∂κ' (cod s y.1), (cod s y.1, v) ∈ S := by
      show ∀ᵐ v ∂K₀ (wd a s (cod s y.1)), _
      rw [e1, hK _ (h4.gp.atCut_ordered s)]
      have h7 := hgr n R x hx hδ (y.1.atCut a s) C hF ((total_cut _ _ _).trans hτ) ((kap_cut _ _ _).trans hκ)
      filter_upwards [h7] with v hv
      show g n R x (nrm q τ (v.2, (wd a s (cod s y.1)).w)) = _
      rw [e1]; exact hv
    exact h6
  have h6 : g n R x (nrm q τ ((Rm (a.strength q) (chi q) b s y).2, (wd a s (cod s y.1)).w)) = Pc (st n) (R / 8) (Rm (a.strength q) (chi q) b s y).1 := h3 h5
  rw [e1, Rm_eq _ _ _ _ h4.gp.cset] at h6
  exact h6

end IGBlueprint.Lib.N72_0Fin.Loj
