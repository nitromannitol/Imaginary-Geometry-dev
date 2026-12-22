import IGBlueprint.Lib.N27_1_PlaneTurn
import IGBlueprint.Lib.N27_1_ReceiverStrip
import IGBlueprint.Lib.N30_1ArcSphereChart

/-! Node 27.1, piece 11c: a straight flattening exists at every local arc. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- A plane homeomorphism that sends the arc increasingly into the real line gives a straight
flattening. -/
theorem straight_of_real {a : Passage} {s : ℝ} (F : ℂ ≃ₜ ℂ) (h0 : F (a.pos s) = 0) {N : Set ℝ}
    (hN : N ∈ 𝓝 s) (hm : StrictMonoOn (fun t => (F (a.pos t)).re) N)
    (hi : ∀ t ∈ N, (F (a.pos t)).im = 0) : ∃ f : Flattening, f.straight a s := by
  obtain ⟨G, L, hL, hre, him⟩ := pairLift_or_conj F
  refine ⟨⟨G, L⟩, hL, ?_, N, hN, ?_, fun t ht => him _ (hi t ht)⟩
  · apply Complex.ext
    · show (G (a.pos s)).re = 0
      rw [hre, h0, Complex.zero_re]
    · show (G (a.pos s)).im = 0
      exact him _ (by rw [h0, Complex.zero_im])
  · intro x hx y hy hxy
    show (G (a.pos x)).re < (G (a.pos y)).re
    rw [hre, hre]
    exact hm hx hy hxy

theorem exists_flattening {a : Passage} {s : ℝ} (h : a.localArc s) :
    ∃ f : Flattening, f.straight a s := by
  obtain ⟨d, hd, hdI, hcont, hinj, hlift⟩ := h
  set q : ℝ → ℝ := fun u => s - d + 2 * d * u with hqd
  have hqc : Continuous q := by rw [hqd]; fun_prop
  have hq : MapsTo q (Icc 0 1) (Icc (s - d) (s + d)) := by
    intro u hu
    constructor
    · show s - d ≤ s - d + 2 * d * u
      nlinarith [hu.1]
    · show s - d + 2 * d * u ≤ s + d
      nlinarith [hu.2]
  have hqi : InjOn q (Icc 0 1) := by
    intro x _ y _ hxy
    have h1 : s - d + 2 * d * x = s - d + 2 * d * y := hxy
    have h2 : 2 * d * (x - y) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
  have hwc : ContinuousOn (fun u => a.pos (q u)) (Icc 0 1) := hcont.comp hqc.continuousOn hq
  have hwi : InjOn (fun u => a.pos (q u)) (Icc 0 1) := hinj.comp hqi hq
  have hback : ∀ t ∈ Ioo (s - d) (s + d), ∃ u ∈ Ioo (0:ℝ) 1, q u = t := by
    intro t ht
    refine ⟨(t - (s - d)) / (2 * d), ⟨by apply div_pos <;> linarith [ht.1], ?_⟩, ?_⟩
    · rw [div_lt_one (by linarith)]
      linarith [ht.2]
    · show s - d + 2 * d * ((t - (s - d)) / (2 * d)) = t
      field_simp
      ring
  have hs : s ∈ Ioo (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have hmem : ∀ t ∈ Ioo (s - d) (s + d), a.pos t ∈ arcInt (fun u => a.pos (q u)) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := hback t ht
    exact ⟨u, hu, rfl⟩
  obtain ⟨F, hF0, hFa⟩ :=
    N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi (hmem s hs)
  have hz : F.symm (a.pos s) = 0 := by rw [← hF0, F.symm_apply_apply]
  have him : ∀ t ∈ Ioo (s - d) (s + d), (F.symm (a.pos t)).im = 0 := by
    intro t ht
    have h1 := hmem t ht
    rw [← hFa] at h1
    obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := h1
    rw [← hx, F.symm_apply_apply, Complex.ofReal_im]
  have hsub : Icc (s - d / 2) (s + d / 2) ⊆ Ioo (s - d) (s + d) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hN : Icc (s - d / 2) (s + d / 2) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hrc : ContinuousOn (fun t => (F.symm (a.pos t)).re) (Icc (s - d / 2) (s + d / 2)) :=
    Complex.continuous_re.comp_continuousOn (F.symm.continuous.comp_continuousOn
      (hcont.mono (hsub.trans Ioo_subset_Icc_self)))
  have hri : InjOn (fun t => (F.symm (a.pos t)).re) (Icc (s - d / 2) (s + d / 2)) := by
    intro x hx y hy hxy
    refine hinj (Ioo_subset_Icc_self (hsub hx)) (Ioo_subset_Icc_self (hsub hy))
      (F.symm.injective (Complex.ext hxy ?_))
    rw [him x (hsub hx), him y (hsub hy)]
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith : s - d / 2 ≤ s + d / 2) hrc hri
    with hm | hm
  · exact straight_of_real F.symm hz hN hm fun t ht => him t (hsub ht)
  · refine straight_of_real (F.symm.trans (Homeomorph.neg ℂ)) ?_ hN ?_ ?_
    · show -(F.symm (a.pos s)) = 0
      rw [hz, neg_zero]
    · intro x hx y hy hxy
      show (-(F.symm (a.pos x))).re < (-(F.symm (a.pos y))).re
      rw [Complex.neg_re, Complex.neg_re]
      exact neg_lt_neg (hm hx hy hxy)
    · intro t ht
      show (-(F.symm (a.pos t))).im = 0
      rw [Complex.neg_im, him t (hsub ht), neg_zero]

end IGBlueprint.Lib.N27_1
