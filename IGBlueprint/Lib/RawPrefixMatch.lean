import IGBlueprint.Lib.CurveBorel
import Mathlib.Topology.Sequences

/-! Prefix matching for raw curves, independent of the later numbered sections. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

local notation "I" => unitInterval

theorem dist_lt_of_mc {f g : RawCurve} {e : I ≃o I} {r : ℝ} (h : mc f g e < r) (u : I) :
    dist (f u) (g (e u)) < r :=
  ((dist_le_sdist _ _).trans (le_mc f g e u)).trans_lt h

/-! ### Limits of matchings -/

theorem lim_pair {P P' : RawCurve} {x y : ℕ → I}
    (h : Tendsto (fun n => dist (P (x n)) (P' (y n))) atTop (𝓝 0)) :
    ∃ a b : I, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) ∧
      Tendsto (y ∘ φ) atTop (𝓝 b) ∧ P a = P' b := by
  obtain ⟨⟨a, b⟩, -, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n => (x n, y n)) (fun _ => mem_univ _)
  have ha : Tendsto (x ∘ φ) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have hb : Tendsto (y ∘ φ) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
  refine ⟨a, b, φ, hφ, ha, hb, ?_⟩
  have h1 : Tendsto (fun n => dist (P (x (φ n))) (P' (y (φ n)))) atTop
      (𝓝 (dist (P a) (P' b))) :=
    ((P.continuous.tendsto a).comp ha).dist ((P'.continuous.tendsto b).comp hb)
  have h2 := h.comp hφ.tendsto_atTop
  exact dist_eq_zero.1 (tendsto_nhds_unique h1 h2)

/-- **Prefixes of curves with matching cost zero.** -/
theorem exists_match {P P' : RawCurve} (hm : matchCost P P' = 0) (u : I) :
    ∃ v : I, P' v = P u ∧ P '' Iic u = P' '' Iic v := by
  choose E hE using fun n : ℕ =>
    exists_mc_lt (show matchCost P P' < 1 / ((n : ℝ) + 1) by rw [hm]; positivity)
  have hd : ∀ n x, dist (P x) (P' (E n x)) < 1 / ((n : ℝ) + 1) := fun n x =>
    dist_lt_of_mc (hE n) x
  have hd0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsq : ∀ {ψ : ℕ → ℕ}, StrictMono ψ → ∀ x : ℕ → I,
      Tendsto (fun n => dist (P (x n)) (P' (E (ψ n) (x n)))) atTop (𝓝 0) := fun hψ x =>
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hd (_) (x n)).le) (hd0.comp hψ.tendsto_atTop)
  obtain ⟨a, v, φ, hφ, ha, hv, hav⟩ := lim_pair (x := fun _ => u) (y := fun n => E n u)
    (hsq strictMono_id fun _ => u)
  have hau : a = u := tendsto_nhds_unique ha tendsto_const_nhds
  subst hau
  refine ⟨v, hav.symm, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, w, ψ, hψ, hb, hw, hbw⟩ := lim_pair (x := fun _ => x) (y := fun n => E (φ n) x)
      (hsq hφ fun _ => x)
    have hbx : b = x := tendsto_nhds_unique hb tendsto_const_nhds
    subst hbx
    have hvψ : Tendsto (fun n => E (φ (ψ n)) a) atTop (𝓝 v) := hv.comp hψ.tendsto_atTop
    have hwv : w ≤ v := le_of_tendsto_of_tendsto' hw hvψ fun n => (E (φ (ψ n))).monotone hx
    exact ⟨w, hwv, hbw.symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases eq_or_lt_of_le (show y ≤ v from hy) with rfl | hyv
    · exact ⟨a, Set.mem_Iic.2 (le_refl a), hav⟩
    have hev : ∀ᶠ n in atTop, y < E (φ n) a := hv.eventually (lt_mem_nhds hyv)
    obtain ⟨b, c, ψ, hψ, hb, hc, hbc⟩ := lim_pair (x := fun n => (E (φ n)).symm y)
      (y := fun _ => y) (by
        have := hsq hφ fun n => (E (φ n)).symm y
        simpa only [OrderIso.apply_symm_apply] using this)
    have hcy : c = y := tendsto_nhds_unique hc tendsto_const_nhds
    subst hcy
    refine ⟨b, le_of_tendsto hb ?_, hbc⟩
    filter_upwards [hψ.tendsto_atTop.eventually hev] with n hn
    have : E (φ (ψ n)) ((E (φ (ψ n))).symm c) < E (φ (ψ n)) a := by
      rw [OrderIso.apply_symm_apply]; exact hn
    exact ((E (φ (ψ n))).lt_iff_lt.1 this).le

end IGBlueprint.Lib.N24_5
