import IGBlueprint.Lib.N30_1ArcSphereChart
import IGBlueprint.Lib.N30_1JordanChart

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A half-disk transported by an ambient homeomorphism is a bounded
Jordan domain with an extended conformal disk chart. -/
theorem bank_cap_chart (E : ℂ ≃ₜ ℂ) :
    IsOpen (E '' (H ∩ D)) ∧ IsConnected (E '' (H ∩ D)) ∧
      IsCompact (closure (E '' (H ∩ D))) ∧
      ∃ G, Extended G disc (pt '' (E '' (H ∩ D))) := by
  have hJ : IsJordanCurve N30_1Arc.Γ₀ :=
    InteractingSLE.Foundations.ThetaCurve.isJordanCurve_arc_union
      N30_1Arc.isArc_u₀ N30_1Arc.isArc_v₀ N30_1Arc.disjoint_u₀_v₀
  obtain ⟨ho,hpre,hb,hne,_,_,_,hfr,_⟩ := InteractingSLE.WangWu.JordanSides hJ
  rw [N30_1Arc.jordanIn_model] at ho hpre hb hne hfr
  have hO : IsOpen (E '' (H ∩ D)) := E.isOpenMap _ ho
  have hc : IsConnected (E '' (H ∩ D)) :=
    (show IsConnected (H ∩ D) from ⟨hne,hpre⟩).image E E.continuous.continuousOn
  have hcp : IsCompact (closure (E '' (H ∩ D))) := by
    rw [← E.image_closure]
    exact hb.isCompact_closure.image E.continuous
  have hfront : frontier (E '' (H ∩ D)) = E '' N30_1Arc.Γ₀ := by
    rw [← E.image_frontier,hfr]
  have hJE : IsJordanCurve (E '' N30_1Arc.Γ₀) :=
    InteractingSLE.Foundations.Schoenflies.isJordanCurve_image hJ
      E.continuous.continuousOn E.injective.injOn
  exact ⟨hO,hc,hcp,N30_1JordanChart.exists_extended_of_jordan_frontier hJE hO hc
    (hcp.isBounded.subset subset_closure) hfront⟩

/-- At a singly visited interior bank both incident Jordan caps can
be chosen within an arbitrary clear open neighborhood. Their interiors
avoid the entire tested compact history, their common diameters lie on
the actual arc, and their closures remain within the clear neighborhood. -/
theorem exists_two_bank_caps {w : ℝ → ℂ} {p : ℂ} {N K : Set ℂ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hp : p ∈ arcInt w) (hN : IsOpen N) (hpN : p ∈ N)
    (hK : ∀ z ∈ N, z ∈ K ↔ z ∈ arc w) :
    ∃ E₁ E₂ : ℂ ≃ₜ ℂ, E₁ 0 = p ∧ E₂ 0 = p ∧
      (∀ i : ℝ, E₂ (i : ℂ) = E₁ (-i : ℝ)) ∧
      Disjoint (E₁ '' (H ∩ D)) (E₂ '' (H ∩ D)) ∧
      ∀ E ∈ ({E₁,E₂} : Set (ℂ ≃ₜ ℂ)),
        E '' closure (H ∩ D) ⊆ N ∧ E '' (H ∩ D) ⊆ N \ K ∧
        MapsTo (E ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) ∧
        ∃ G, Extended G disc (pt '' (E '' (H ∩ D))) := by
  obtain ⟨F,hF0,hFarc⟩ := N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi hp
  have hFclosed : F '' (Complex.ofReal '' Icc (-1) 1) = arc w := by
    have hArc : closure (arcInt w) = arc w := by
      refine (closure_minimal arcInt_subset_arc (isCompact_Icc.image_of_continuousOn hwc).isClosed).antisymm ?_
      rintro _ ⟨u,hu,rfl⟩
      have hu' : u ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
      exact ((hwc u hu).mono Ioo_subset_Icc_self).mem_closure_image hu'
    have hdiam : closure (Complex.ofReal '' Ioo (-1) 1) = Complex.ofReal '' Icc (-1) 1 := by
      refine (closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image Complex.continuous_ofReal).isClosed).antisymm ?_
      rintro _ ⟨u,hu,rfl⟩
      have hu' : u ∈ closure (Ioo (-1 : ℝ) 1) := by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact hu
      exact Complex.continuous_ofReal.continuousAt.continuousWithinAt.mem_closure_image hu'
    rw [← hdiam,F.image_closure,hFarc,hArc]
  have h0 : (0 : ℂ) ∈ F ⁻¹' N := by change F 0 ∈ N; rwa [hF0]
  obtain ⟨ε,hε,hεN⟩ := Metric.isOpen_iff.1 (hN.preimage F.continuous) 0 h0
  let r : ℝ := min ε 1 / 2
  have hr : 0 < r := half_pos (lt_min hε one_pos)
  have hrε : r < ε := by dsimp [r]; linarith [min_le_left ε (1 : ℝ)]
  have hr1 : r < 1 := by dsimp [r]; linarith [min_le_right ε (1 : ℝ)]
  let scale (c : ℝ) (hc : c ≠ 0) :=
    (Homeomorph.mulLeft₀ (c : ℂ) (Complex.ofReal_ne_zero.2 hc)).trans F
  let E₁ := scale r hr.ne'
  let E₂ := scale (-r) (neg_ne_zero.2 hr.ne')
  have hcap (c : ℝ) (hc : c ≠ 0) (ha : |c| = r) :
      scale c hc '' closure (H ∩ D) ⊆ N ∧
      scale c hc '' (H ∩ D) ⊆ N \ K ∧
      MapsTo (scale c hc ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) := by
    have hsmall (z : ℂ) (hz : ‖z‖ ≤ 1) : F ((c : ℂ)*z) ∈ N := by
      apply hεN
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,ha]
      exact (mul_le_of_le_one_right hr.le hz).trans_lt hrε
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hz' := closure_mono (inter_subset_right : H ∩ D ⊆ D) hz
      rw [show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero,
        mem_closedBall_zero_iff] at hz'
      exact hsmall z hz'
    · rintro _ ⟨z,hz,rfl⟩
      have hNz := hsmall z (mem_ball_zero_iff.1 hz.2).le
      refine ⟨hNz,fun h => ?_⟩
      have hw := (hK _ hNz).1 h
      rw [← hFclosed] at hw
      obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := hw
      have him := congrArg Complex.im (F.injective he)
      simp [Complex.mul_im] at him
      exact (mul_ne_zero hc (ne_of_gt hz.1)) him.symm
    · intro i hi
      rw [← hFarc]
      have habs : |c*i| < 1 := by
        rw [abs_mul,ha]
        exact (mul_le_of_le_one_right hr.le (abs_le.2 hi)).trans_lt hr1
      refine ⟨(c*i : ℝ),⟨c*i,abs_lt.1 habs,rfl⟩,?_⟩
      change F ((c*i : ℝ) : ℂ) = F ((c : ℂ)*(i : ℂ))
      rw [Complex.ofReal_mul]
  have hdis : Disjoint (E₁ '' (H ∩ D)) (E₂ '' (H ∩ D)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    have he' : (-(r : ℂ))*w = (r : ℂ)*z := F.injective he
    have him := congrArg Complex.im he'
    simp [Complex.mul_im] at him
    linarith [mul_pos hr hz.1,mul_pos hr hw.1]
  refine ⟨E₁,E₂,by simp [E₁,scale,hF0],by simp [E₂,scale,hF0],?_,hdis,?_⟩
  · intro i
    change F (((-r : ℝ) : ℂ)*(i : ℂ)) = F ((r : ℂ)*((-i : ℝ) : ℂ))
    congr 1
    push_cast
    ring
  · intro E hE
    rcases mem_insert_iff.1 hE with rfl | hE
    · exact ⟨(hcap r hr.ne' (abs_of_pos hr)).1,
        (hcap r hr.ne' (abs_of_pos hr)).2.1,
        (hcap r hr.ne' (abs_of_pos hr)).2.2,(bank_cap_chart E₁).2.2.2⟩
    · rw [mem_singleton_iff] at hE
      subst E
      have h := hcap (-r) (neg_ne_zero.2 hr.ne') (by rw [abs_neg,abs_of_pos hr])
      exact ⟨h.1,h.2.1,h.2.2,(bank_cap_chart E₂).2.2.2⟩

end IGBlueprint.Lib.N28_2
