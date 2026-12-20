import IGBlueprint.Seeds
import IGBlueprint.Lib.N24_4AnnulusDual

/-! A transient ray starting at zero provides all the required grounded circles. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open N4_5P

theorem crosses_annulus {e : PlaneRay} (he : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ r ∈ Icc a b, ∃ z, ‖z‖ = r ∧ z ∉ e.outside m := by
  have h0 : Tendsto (fun t => ‖e.η t‖) atBot (𝓝 0) := by
    simpa using (he 0).1.norm
  have hfar : Tendsto (fun m : ℕ => ‖e.η m‖) atTop atTop :=
    (tendsto_norm_cobounded_atTop.comp ht).comp tendsto_natCast_atTop_atTop
  obtain ⟨s,hs⟩ := (h0.eventually (gt_mem_nhds ha)).exists
  filter_upwards [hfar.eventually_ge_atTop b,tendsto_natCast_atTop_atTop.eventually_ge_atTop s]
    with m hm hsm
  intro r hr
  have hc : ContinuousOn (fun t => ‖e.η t‖) (Icc s m) :=
    (he m).2.2.1.norm.mono Icc_subset_Iic_self
  obtain ⟨t,ht',htr⟩ := intermediate_value_Icc hsm hc ⟨hs.le.trans hr.1,hr.2.trans hm⟩
  exact ⟨e.η t,htr,fun h => h (Or.inr ⟨t,ht'.2,rfl⟩)⟩

theorem outside_anti (e : PlaneRay) :
    Antitone (fun m : ℕ => e.outside m) := by
  intro m n h
  exact Set.compl_subset_compl.mpr
    (insert_subset_insert (image_mono (Iic_subset_Iic.mpr (by exact_mod_cast h))))

theorem annular_late {e : PlaneRay} (he : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℂ → ℝ}
    (hf : Continuous f) (hk : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hs : Function.support f ⊆ ann 0 a b)
    {A B : ℕ → ℝ} (hA : ∀ n, 0 < A n) (hB : ∀ n, 0 < B n) (hl : Tendsto A atTop atTop)
    {w : ℕ → ℂ → ℝ} (hw : ∀ n, Continuous (w n)) (hc : ∀ n, HasCompactSupport (w n))
    (hn : ∀ n z, 0 ≤ w n z) (hu : ∀ n, Function.support (w n) ⊆ ann 0 (A n) (B n))
    {M : ℝ} (hM : 0 < M) (hbw : ∀ n, B n * Real.sqrt (∫ z, w n z ^ 2) ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m : ℕ in atTop, |dualCov (e.outside m) (zeroSpace (e.outside m))
      (volume.withDensity fun z => ENNReal.ofReal (f z))
      (volume.withDensity fun z => ENNReal.ofReal (w n z))| < ε := by
  obtain ⟨k,hk'⟩ := (crosses_annulus he ht ha b).exists
  let U := fun m : ℕ => e.outside (↑(k+m) : ℝ)
  have hU : Antitone U := fun i j h => outside_anti e (Nat.add_le_add_left h k)
  have hμ : IsAdmissibleDual univ (zeroSpace (U 0))
      (volume.withDensity fun z => ENNReal.ofReal (f z)) :=
    annulus_admissible ha hb hk' hf hk hp hs
  have hz (n) : ∀ᶠ m : ℕ in atTop, ∀ r ∈ Icc (A n) (B n), ∃ z, ‖z‖ = r ∧ z ∉ U m :=
    (show Tendsto (fun m : ℕ => k+m) atTop atTop from tendsto_atTop_mono (fun m => Nat.le_add_left _ _) tendsto_id).eventually
      (crosses_annulus he ht (hA n) (B n))
  filter_upwards [annulus_uniform hU hμ hA hB hl hz hw hc hn hu hM hbw hε] with n h
  filter_upwards [(tendsto_sub_atTop_nat k).eventually h,eventually_ge_atTop k] with m hm hkm
  simpa only [U,Nat.add_sub_of_le hkm] using hm

end IGBlueprint.Lib.N24_4
