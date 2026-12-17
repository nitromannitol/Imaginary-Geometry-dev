import IGBlueprint.Lib.N74_1Access
import IGBlueprint.Lib.N74_1Scale
import IGBlueprint.Lib.N5_2G
import IGBlueprint.Lib.N1_1DilStage
import IGBlueprint.Lib.N74_1Kernel

/-!
# Node 74.1: properness of the unscaled path

`Curve.map` reparametrizes through `Curve.ofFun`; for an injective continuous map and a simple
curve its ends are the images of the ends (`run_Phi` at the clock ends). So a simple path whose
dilation is proper is itself proper.
-/

noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N74_1Prop

open IGBlueprint IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

theorem injective_dilation {k : ℝ} (hk : k ≠ 0) : Function.Injective (dilation k) := by
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have : dilation k (pt w) = pole := h.symm
      exact absurd this (OnePoint.coe_ne_infty _)
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      have : dilation k (pt z) = pole := h
      exact absurd this (OnePoint.coe_ne_infty _)
    | coe w =>
      have h' : pt ((k : ℂ) * z) = pt ((k : ℂ) * w) := h
      have := OnePoint.coe_injective h'
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      rw [mul_right_inj' hk'] at this
      rw [this]

/-- The ends of a mapped simple curve are the images of its ends. -/
theorem start_finish_map {c : Curve} (hs : c.Simple) {f : Sph → Sph} (hf : Continuous f)
    (hinj : Function.Injective f) :
    (c.map f).start = f c.start ∧ (c.map f).finish = f c.finish := by
  set F : ℝ → Sph := f ∘ c.run with hFdef
  have hF : ContinuousOn F I := hf.comp_continuousOn (N1_2.continuousOn_run c)
  have hspec : ∀ u : I, N5_2.rawOf F u = F u := N1_2.ofFun_spec hF
  have hL : 0 < Curve.clock (N5_2.rawOf F) 1 := by
    rcases (clock_nonneg (N5_2.rawOf F) 1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h01 := eq_of_clock_eq (N5_2.rawOf F) (zero_le_one : (0 : I) ≤ 1)
        (by rw [clock_zero, ← h])
      rw [hspec, hspec] at h01
      have h2 : c.run 0 = c.run 1 := hinj h01
      have := hs (unitInterval.zero_mem) (unitInterval.one_mem) h2
      exact zero_ne_one this
  have h0 := N5_2.run_Phi hF hL 0
  have h1 := N5_2.run_Phi hF hL 1
  rw [Phi_zero _ hL] at h0
  rw [Phi_one _ hL] at h1
  exact ⟨h0, h1⟩

/-- **A simple path whose dilation is proper is proper.** -/
theorem mem_properCurves_of_map {c : Curve} (hs : c.Simple) {k : ℝ} (hk : k ≠ 0)
    (h : c.map (dilation k) ∈ properCurves) : c ∈ properCurves := by
  obtain ⟨hst, hfin, -⟩ := h
  obtain ⟨e0, e1⟩ := start_finish_map hs (N1_1.continuous_dilation' hk) (injective_dilation hk)
  have hc0 : c.start = pt 0 := injective_dilation hk (by
    rw [← e0, hst, N74_1Scale.dilation_pt, mul_zero])
  have hc1 : c.finish = pole := injective_dilation hk (by rw [← e1, hfin]; rfl)
  refine ⟨hc0, hc1, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨u, hu, rfl⟩ hmem
  have huI : u ∈ I := Ioo_subset_Icc_self hu
  rcases hmem with h | h
  · have := hs huI unitInterval.zero_mem (h.trans hc0.symm)
    exact hu.1.ne' this
  · have := hs huI unitInterval.one_mem (h.trans hc1.symm)
    exact hu.2.ne this

/-- **Clearance at the seed**: near `0`, the domains at two cuts `s ≤ t` agree. -/
theorem domain_eq_near_zero {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (hs : e.path.Simple) {s t : ℝ}
    (hst : s ≤ t) : ∃ r > 0, ∀ z : ℂ, ‖z‖ < r → (pt z ∈ e.domain s ↔ pt z ∈ e.domain t) := by
  set K := e.η '' Icc s t with hK
  have hKc : IsCompact K := isCompact_Icc.image (N74_1Ray.continuous_eta hg)
  have h0 : (0 : ℂ) ∉ K := by
    rintro ⟨u, -, hu⟩
    exact N74_1Ray.eta_ne_zero hg ht hs u hu
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl 0 h0
  refine ⟨r, hr, fun z hz => ?_⟩
  have hzK : z ∉ K := hball (mem_ball_zero_iff.2 hz)
  have hdom : ∀ u, pt z ∈ e.domain u ↔ z ∉ e.trace u := by
    intro u
    show pt z ∈ unboundedComp (e.trace u) ↔ _
    rw [N74_1Kernel.unboundedComp_trace hg ht hs u, mem_compl_iff]
    exact not_congr ((OnePoint.coe_injective (X := ℂ)).mem_set_image)
  rw [hdom, hdom, not_iff_not]
  constructor
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, (mem_Iic.1 hu).trans hst, rfl⟩
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact Or.inl h
    · rcases le_or_gt u s with hus | hus
      · exact Or.inr ⟨u, hus, rfl⟩
      · exact absurd ⟨u, ⟨hus.le, hu⟩, rfl⟩ hzK

end IGBlueprint.Lib.N74_1Prop
