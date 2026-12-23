import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N25_1FinRes
import IGBlueprint.Lib.N25_3FinAdm

/-!
# Node 25.1: after a positive request the unseen set is admissible

`reg_outside`: if almost surely some request is positive, then the unseen set carries a field with
zero boundary values. In a proper window this is inherited from the window; in the plane the
observed part of a ray is a connected set with more than one point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal ContDiff

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin LQGMetric LQGMetric.MarkovZB QuantumZipper

/-- The complement of a nontrivial connected closed set is anchored. -/
theorem anch_compl_at {K : Set ℂ} (hKc : IsClosed K) (hK : IsConnected K) {w : ℂ} (hw : w ∈ K)
    (hne : ∃ z ∈ K, z ≠ w) : Anch ⟨Kᶜ, hKc.isOpen_compl⟩ := by
  let K' : Set ℂ := (fun z => z - w) '' K
  have hK'c : IsClosed K' := (Homeomorph.subRight w).isClosedMap _ hKc
  have hK' : IsConnected K' := hK.image _ (continuous_id.sub continuous_const).continuousOn
  obtain ⟨z, hz, hzw⟩ := hne
  obtain ⟨ζ, c, hc, h1, h2⟩ := anch_compl hK'c hK' ⟨w, hw, sub_self w⟩
    ⟨z - w, ⟨z, hz, rfl⟩, sub_ne_zero.2 hzw⟩
  have hsm : ContDiff ℝ ∞ fun z : ℂ => z - w := contDiff_id.sub contDiff_const
  have hsm' : ContDiff ℝ ∞ fun z : ℂ => z + w := contDiff_id.add contDiff_const
  let ζ' : TestC := ⟨fun z => ζ (z - w), ζ.contDiff.comp hsm,
    ζ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight w), subset_univ _⟩
  refine ⟨ζ', c, hc, ?_, fun f hf => ?_⟩
  · rw [← h1]; exact integral_sub_right_eq_self (fun z => ζ z) w
  · let f' : ℂ → ℝ := fun z => f (z + w)
    have hf' : f' ∈ zeroSpace ((⟨K'ᶜ, hK'c.isOpen_compl⟩ : Opens ℂ) : Set ℂ) := by
      refine ⟨hf.1.comp hsm', hf.2.1.comp_homeomorph (Homeomorph.addRight w), fun y hy => ?_⟩
      have h3 : y + w ∈ tsupport f := by
        have h4 : tsupport (f ∘ fun z => z + w) ⊆ (fun z => z + w) ⁻¹' tsupport f :=
          tsupport_comp_subset_preimage f (continuous_id.add continuous_const)
        exact h4 hy
      rintro ⟨u, hu, huy⟩
      have h5 : u = y + w := by
        have : u - w = y := huy
        rw [← this, sub_add_cancel]
      exact hf.2.2 h3 (h5 ▸ hu)
    have h3 := h2 f' hf'
    rw [en_eq_grad hf'] at h3
    rw [en_eq_grad hf]
    have e1 : ∫ z, f' z * ζ z = ∫ z, f z * ζ' z := by
      rw [← integral_add_right_eq_self (fun z => f z * ζ' z) w]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show f (z + w) * ζ z = f (z + w) * ζ (z + w - w)
      rw [add_sub_cancel_right]
    have e2 : gradEnergy f' = gradEnergy f := by
      unfold gradEnergy
      congr 1
      rw [← integral_add_right_eq_self (fun z => ‖fderiv ℝ f z‖ ^ 2) w]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show ‖fderiv ℝ (fun z => f (z + w)) z‖ ^ 2 = _
      rw [fderiv_comp_add_right]
    rwa [e1, e2] at h3

variable {p : Seed}

/-- The pieces of a plane ray are nontrivial. -/
theorem trace_nontrivial {e : PlaneRay} (he : e.admissible) (j : ℤ) (m : ℕ) (t : ℝ) :
    ∃ z ∈ ((e.addIndex j).sequence m).trace t, z ≠ 0 := by
  let T := (e.addIndex j).exitTime (exhauster ⊤ m)
  obtain ⟨z, hz, h0⟩ := exists_ne_zero he (min T t)
  refine ⟨z, ?_, h0⟩
  rcases hz with rfl | ⟨u, hu, rfl⟩
  · exact absurd rfl h0
  · have hu' := le_min_iff.1 (mem_Iic.1 hu)
    refine mem_insert_of_mem _ ⟨u, mem_Iic.2 hu'.2, ?_⟩
    show e.η (min T u) = e.η u
    rw [min_eq_right hu'.1]

/-- The observed part of a positive request contains a nontrivial continuum. -/
theorem seen_continuum {U : Window} {w : ℂ} {g : Ray} (h : Rg p (around U w) g)
    (hg : ∀ m t, ∃ z ∈ (g m).trace t, z ≠ 0) {c : RayCut} (hc : c ≠ .seed) :
    ∃ K, IsClosed K ∧ IsConnected K ∧ w ∈ K ∧ (∃ z ∈ K, z ≠ w) ∧ K ⊆ c.pointsSeen U w g := by
  have key : ∀ m t, IsClosed ((· + w) '' (g m).trace t) ∧ IsConnected ((· + w) '' (g m).trace t) ∧
      w ∈ (· + w) '' (g m).trace t ∧ ∃ z ∈ (· + w) '' (g m).trace t, z ≠ w := fun m t => by
    have h1 := isCompact_trace' (h.adm m).continuous_η (h.adm m).tendsto t
    refine ⟨(h1.image (continuous_id.add continuous_const)).isClosed,
      (trace_isConnected (h.adm m).tendsto (h.adm m).continuous_η.continuousOn).image _
        (continuous_id.add continuous_const).continuousOn, ⟨0, mem_insert _ _, zero_add w⟩, ?_⟩
    obtain ⟨z, hz, h0⟩ := hg m t
    exact ⟨z + w, ⟨z, hz, rfl⟩, fun h2 => h0 (by simpa using h2)⟩
  rcases c with _ | t | _
  · exact absurd rfl hc
  · obtain ⟨h1, h2, h3, h4⟩ := key (N30_2Cpl.clockLevel (around U w) g t) t
    refine ⟨_, h1, h2, h3, h4, ?_⟩
    show _ ⊆ (Ray.front U w g t).finiteTrace
    rw [N30_2Cpl.front_finiteTrace (h.adm _).continuous_η (h.adm _).tendsto]
    exact Subset.rfl
  · obtain ⟨h1, h2, h3, h4⟩ := key 0 (Ray.endTime (around U w) g 0)
    refine ⟨_, h1, h2, h3, h4, ?_⟩
    rw [← h.geometry_trace]
    exact subset_iUnion (fun i => (Ray.geometry U w g i).finiteTrace) 0

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- In the plane all pieces of the rays are nontrivial. -/
theorem ae_nontrivial (H1 : H21) {b : Background} (hp : p.good) {n : ℕ}
    {z : Fin n → ℂ} {θ : Fin n → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin n → Ray}
    (hf : RayFamily b p P z θ h γ) (hU : b.U = ⊤) :
    ∀ᵐ x ∂P, ∀ i m t, ∃ w ∈ ((γ x i) m).trace t, w ≠ 0 := by
  refine ae_all_iff.2 fun i => ?_
  obtain ⟨hz, -, hs⟩ := hf.2.2.2.1 i
  obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
  have hE := (entLaws_of H1 hp).pres.2.2.1
  rw [← he.2] at hE
  filter_upwards [hal, ae_of_ae_map he.1 hE] with x ⟨j, _, hj⟩ hx
  intro m t
  rw [hj]
  exact trace_nontrivial hx j m t

theorem outside_le {n l : ℕ} (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n l) :
    Schedule.outside U z γ s ≤ U := fun w hw => by
  have h1 : w ∈ points (Schedule.outside U z γ s) := hw
  rw [points_outside] at h1
  exact h1.1

/-- **The unseen set after a positive request.** -/
theorem reg_outside (H1 : H21) (H2 : H22) {b : Background} (hp : p.good) {n l : ℕ}
    {z : Fin n → ℂ} {θ : Fin n → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin n → Ray}
    {s : Ω → Schedule n l} (hf : RayFamily b p P z θ h γ)
    (hpos : ∀ᵐ x ∂P, Schedule.positive (s x)) :
    Reg b P fun x => Schedule.outside b.U z (γ x) (s x) := by
  refine ⟨ae_of_all _ fun x => outside_le _ _ _ _, ?_⟩
  rcases bg_cases hf.1 with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, -⟩
  · exact ae_of_all _ fun x => InteractingSLE.GFF.zbAdmissible_mono (outside_le _ _ _ _) h1.2
  · filter_upwards [hpos, ae_nontrivial H1 hp hf hU, ae_rg H1 H2 hp hf] with x ⟨i, hi⟩ h4 h5
    obtain ⟨K, a1, a2, a3, a4, a5⟩ := seen_continuum (h5 (s x i).label) (h4 _) hi
    refine N25_3Fin.adm_of_anch ((anch_compl_at a1 a2 a3 a4).mono fun w hw hwK => ?_)
    have h6 : w ∈ points (Schedule.outside b.U z (γ x) (s x)) := hw
    rw [points_outside] at h6
    exact h6.2 (subset_closure (mem_iUnion.2 ⟨i, a5 hwK⟩))

end IGBlueprint.Lib.N25_1Fin
