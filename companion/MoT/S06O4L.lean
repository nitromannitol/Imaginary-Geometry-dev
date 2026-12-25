import MoT.S06O4K
import MoT.S05M6

/-!
# 6.O4, part L: the characters of `H(tst φ j) +` a reading of the exterior, for a fixed chart
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open Anc6 (Frame.ker Frame.win Frame.model Frame.mean FreeEnd rightStrip mixKer)
open S03F1 (potT Ker pair)
open S05M6 (cis_add cis_mul_charGaussian pair_comp)
open Lib.N21_2Fin (IsPush exists_push)

variable {D : Anc6.Frame} {F : ℂ → ℂ} {U V : ℂ}

/-- Iterated limits agree with the joint limit. -/
theorem iter_lim {a : ℕ × ℕ × ℕ → ℂ} {b : ℕ → ℕ → ℂ} {c : ℕ → ℂ} {L L' : ℂ} (h : Tendsto a D3 (𝓝 L))
    (h1 : ∀ N k, Tendsto (fun l => a (N, k, l)) atTop (𝓝 (b N k))) (h2 : ∀ N, Tendsto (b N) atTop (𝓝 (c N)))
    (h3 : Tendsto c atTop (𝓝 L')) : L' = L := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have h4 : ∀ᶠ j in D3, dist (a j) L ≤ ε := (h.eventually (Metric.closedBall_mem_nhds L hε)).mono fun _ h => h
  have h5 : ∀ᶠ N in atTop, ∀ᶠ k in atTop, ∀ᶠ l in atTop, dist (a (N, k, l)) L ≤ ε :=
    h4.curry.mono fun N h => h.curry
  refine le_of_tendsto (h3.dist tendsto_const_nhds) (h5.mono fun N hN => ?_)
  exact le_of_tendsto ((h2 N).dist tendsto_const_nhds) (hN.mono fun k hk =>
    le_of_tendsto ((h1 N k).dist tendsto_const_nhds) hk)

theorem mass_add {W : Window} (φ ψ : Test W) : ∫ z, (φ + ψ : Test W) z = (∫ z, φ z) + ∫ z, ψ z :=
  integral_add (test_int φ) (test_int ψ)

/-- For a law whose characters on tests of mass zero are those of the free field plus the mean. -/
theorem char_tst (h : FreeEnd D F U V) {γ r : ℝ} {κ : Measure (Fld D.win)}
    (hκ : ∀ T : Test D.win, ∫ z, T z = 0 → ∫ y, cis (y T) ∂κ = charGaussian (∫ z, D.mean γ r U V z * T z) (pair D.ker T T))
    (ρ : Test D.win) (h0 : ∫ w, ρ w = 0) (φ : Test rightStrip) (j : ℕ × ℕ × ℕ) :
    ∫ y, cis (chg γ quantumStrip F y (tst φ j) + y ρ) ∂κ =
      charGaussian ((∫ z, (D.mean γ r U V (F z) + corr γ F z) * tst φ j z) + ∫ z, D.mean γ r U V z * ρ z)
        (pair (S06O2.pk F D.ker) (tst φ j) (tst φ j) + 2 * (∫ z, potT D.ker ρ (F z) * tst φ j z) + pair D.ker ρ ρ) := by
  have hf := h.conf
  obtain ⟨ψ, hψ, -⟩ := exists_push hf.diff hf.inj hf.maps (tst φ j)
  have hint := hψ.integral hf.diff hf.inj hf.maps
  have hψ0 : ∫ z, ψ z = 0 := by
    have := hint fun _ => 1
    simp only [one_mul] at this
    rw [this, tst_int]
  have hT0 : ∫ z, (ψ + ρ : Test D.win) z = 0 := by rw [mass_add, hψ0, h0, add_zero]
  have e1 : ∀ y : Fld D.win, cis (chg γ quantumStrip F y (tst φ j) + y ρ) =
      cis (∫ z, corr γ F z * tst φ j z) * cis (y (ψ + ρ)) := fun y => by
    rw [← cis_add, chg, hψ.apply hf.diff hf.inj hf.maps (hf.corr_cont γ), map_add]
    congr 1; ring
  simp only [e1]
  rw [integral_const_mul, hκ _ hT0, cis_mul_charGaussian]
  have hM := S05M6.locInt_mean D γ r U V
  have hm := (mean_ok h γ r).1
  have hc := (S06O2.logB_corr hf (comp_ne hf) γ).1
  have hm' : ContinuousOn (fun z => D.mean γ r U V (F z)) (points quantumStrip) :=
    (hm.sub hc).congr fun z _ => by simp only [Pi.sub_apply]; ring
  have i1 := S06O2.int_cont_mul hm' (tst φ j)
  have i2 := S06O2.int_cont_mul hc (tst φ j)
  have e2 : ∫ z, D.mean γ r U V z * (ψ + ρ : Test D.win) z =
      (∫ z, D.mean γ r U V (F z) * tst φ j z) + ∫ z, D.mean γ r U V z * ρ z := by
    rw [← hint, ← integral_add (S03F4.integrable_mul_test hM ψ) (S03F4.integrable_mul_test hM ρ)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show _ * (ψ z + ρ z) = _
    ring
  have e3 : ∫ z, (D.mean γ r U V (F z) + corr γ F z) * tst φ j z =
      (∫ z, D.mean γ r U V (F z) * tst φ j z) + ∫ z, corr γ F z * tst φ j z := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have e4 : pair D.ker ψ ψ = pair (S06O2.pk F D.ker) (tst φ j) (tst φ j) := by
    rw [pair_comp D.ker hf hψ]
    unfold S03F1.pair
    refine integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae (Eventually.of_forall fun w => ?_))
    simp only
    by_cases hz : z ∈ stripArea
    · by_cases hw : w ∈ stripArea
      · rw [S06O2.pk_eq hz hw]
      · rw [S03F1.test_off (tst φ j) (z := w) fun h => hw (st.1 h), mul_zero, mul_zero]
    · rw [S03F1.test_off (tst φ j) (z := z) fun h => hz (st.1 h)]; ring
  have e5 : pair D.ker ψ ρ = ∫ z, potT D.ker ρ (F z) * tst φ j z := by
    rw [← S03F1.integral_potT, ← hint]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [S03F1.pair_add_add D.model.ker, e2, e3, e4, e5]
  congr 1; ring

theorem cont_cg : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop

/-- **The limit of the characters**: the fresh part is normal and independent of the reading. -/
theorem char_lim (h : FreeEnd D F U V) {γ w : ℝ} (hγ : γ ≠ 0) {κ : Measure (Fld D.win)}
    (hκ : ∀ T : Test D.win, ∫ z, T z = 0 →
      ∫ y, cis (y T) ∂κ = charGaussian (∫ z, D.mean γ (w + 2) U V z * T z) (pair D.ker T T))
    (ρ : Test D.win) (h0 : ∫ w, ρ w = 0) (hs : Disjoint (tsupport (ρ : ℂ → ℝ)) (closure (F '' points rightStrip)))
    (φ : Test rightStrip) :
    Tendsto (fun j => ∫ y, cis (chg γ quantumStrip F y (tst φ j) + y ρ) ∂κ) D3
      (𝓝 (charGaussian (wedgeDrift γ w * ∫ z : ℂ, z.re * φ z) (pair mixKer φ φ) * ∫ y, cis (y ρ) ∂κ)) := by
  have h1 := mean_lim φ (mean_ok h γ (w + 2)) _ (frame_mean h hγ w)
  have h2 := (cutKer h).var_lim φ
  have h3 := cross_lim h φ ρ h0 hs
  have h4 := (cont_cg.tendsto _).comp ((h1.add_const (∫ z, D.mean γ (w + 2) U V z * ρ z)).prodMk_nhds
    ((h2.add (h3.const_mul 2)).add_const (pair D.ker ρ ρ)))
  have e : charGaussian (wedgeDrift γ w * (∫ z : ℂ, z.re * φ z) + ∫ z, D.mean γ (w + 2) U V z * ρ z)
      (pair mixKer φ φ + 2 * 0 + pair D.ker ρ ρ) =
      charGaussian (wedgeDrift γ w * ∫ z : ℂ, z.re * φ z) (pair mixKer φ φ) * ∫ y, cis (y ρ) ∂κ := by
    rw [hκ ρ h0]
    unfold charGaussian
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← e]
  refine h4.congr fun j => ?_
  exact (char_tst h hκ ρ h0 φ j).symm

end MoT.S06O4
