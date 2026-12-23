import IGBlueprint.Lib.N60_2FinDefs
import IGBlueprint.Lib.N49_3FinTop
import IGBlueprint.Lib.N62_7FinCov
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N7_4FinC

/-!
# Node 60.2: lifts to the cover in the logarithmic coordinate

`up T` is the point of the cover with the logarithmic coordinate `T` (62.7). `lift_congr`: two logarithms which vanish at `0` and
project to one curve give one curve in the cover. `lift_is`, `lift_eq`: the curve of a logarithm is a lift, and it is the only lift.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N60_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (lift_const exists_lift)
open IGBlueprint.Lib.N59_2Fin
open IGBlueprint.Lib.N62_7Fin (up up_cont up_ne up_inj up_shift up_half ex_up ofFun_reparam ofFun_congr ofFun_run exists_clocked map_ofFun
  contOn_image)

theorem mem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
theorem mem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

theorem cis_ne (a : ℝ) : cis a ≠ 0 := Complex.exp_ne_zero _

theorem cover_up (u T : ℂ) : coverDisk u (up T) = pt (cis (2 * u.arg) * Complex.exp T) := by
  rw [coverDisk_ex u (up_ne T), ex_up]

theorem up_zero : up 0 = pole := by unfold up; rw [mul_zero, exchange_zero]

/-- Each point off `0` has a logarithmic coordinate. -/
theorem up_wc {x : Sph} (hx : x ≠ pt 0) : up (Complex.I * wc x) = x := by
  unfold up
  rw [show -Complex.I * (Complex.I * wc x) = wc x by linear_combination (-wc x) * Complex.I_sq]
  exact (eq_exchange hx).symm

theorem up_closure {T : ℂ} (h : T.re ≤ 0) : up T ∈ closure half := by
  have h1 : Tendsto (fun e : ℝ => up (T - e)) (𝓝[>] 0) (𝓝 (up T)) := by
    have h2 : Continuous fun e : ℝ => up (T - e) := up_cont.comp (continuous_const.sub Complex.continuous_ofReal)
    have h3 := h2.tendsto 0
    simp only [Complex.ofReal_zero, sub_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall fun e he => up_half ?_)
  have : (0 : ℝ) < e := he
  simp only [Complex.sub_re, Complex.ofReal_re]; linarith

theorem lift_congr {c : ℂ} (hc : c ≠ 0) {E E' : ℝ → ℂ} (hE : ContinuousOn E (Icc 0 1)) (hE' : ContinuousOn E' (Icc 0 1))
    (h0 : E 0 = 0) (h0' : E' 0 = 0)
    (h : Curve.ofFun (fun s => pt (c * Complex.exp (E s))) = Curve.ofFun fun s => pt (c * Complex.exp (E' s))) :
    Curve.ofFun (fun s => up (E s)) = Curve.ofFun fun s => up (E' s) := by
  have hc1 : ∀ {G : ℝ → ℂ}, ContinuousOn G (Icc 0 1) → ContinuousOn (fun s => pt (c * Complex.exp (G s))) (Icc 0 1) := fun hG =>
    OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn hG))
  set A := Curve.ofFun fun s => pt (c * Complex.exp (E' s)) with hA
  obtain ⟨φ, hφ⟩ := exists_clocked (hc1 hE)
  obtain ⟨φ', hφ'⟩ := exists_clocked (hc1 hE')
  -- the curve in its own clock
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, A.run t = pt (c * Complex.exp (E' s)) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := hφ'.surj ht
    exact ⟨s, hs, hφ'.run s hs⟩
  have hAc : ContinuousOn (fun t => value (A.run t) / c) (Icc 0 1) := by
    refine ContinuousOn.div_const (fun t ht => ?_) c
    obtain ⟨s, hs, e⟩ := hv t ht
    refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ (continuous_run A).continuousWithinAt
    rw [e]; exact continuousAt_value
  obtain ⟨G, hG, hG'⟩ := exists_lift hAc fun t ht => by
    obtain ⟨s, hs, e⟩ := hv t ht
    show value (A.run t) / c ≠ 0
    rw [e, value_pt]
    exact div_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) hc
  -- each of the two logarithms is read from `G`
  have key : ∀ {F : ℝ → ℂ} {ψ : ℝ → ℝ}, ContinuousOn F (Icc 0 1) → F 0 = 0 → N62_7Fin.Clk ψ →
      (∀ s ∈ Icc (0 : ℝ) 1, A.run (ψ s) = pt (c * Complex.exp (F s))) →
        Curve.ofFun (fun s => up (F s)) = Curve.ofFun fun s => up (G s - G 0) := by
    intro F ψ hF hF0 hψ hr
    refine ofFun_reparam (φ := ψ) (up_cont.comp (hG.sub continuous_const)).continuousOn hψ fun s hs => ?_
    have h1 := lift_const (θ := F) (θ' := fun s => G (ψ s)) (t := s) zero_le_one hF (hG.comp_continuousOn hψ.cont) (fun t ht => by
      show _ = Complex.exp (G (ψ t))
      rw [hG' _ (hψ.maps ht)]
      show _ = value (A.run (ψ t)) / c
      rw [hr t ht, value_pt, mul_div_cancel_left₀ _ hc]) hs
    rw [hF0, hψ.zero] at h1
    show up (G (ψ s) - G 0) = up (F s)
    congr 1
    linear_combination h1
  rw [key hE h0 hφ.toClk fun s hs => by rw [← h]; exact hφ.run s hs, key hE' h0' hφ'.toClk hφ'.run]

section Lift

variable {u : ℂ} {E : ℝ → ℂ} (hE : ContinuousOn E (Icc 0 1)) (h0 : E 0 = 0)
include hE

theorem contOn_up : ContinuousOn (fun s => up (E s)) (Icc 0 1) := up_cont.comp_continuousOn hE

theorem contOn_base : ContinuousOn (fun s => pt (cis (2 * u.arg) * Complex.exp (E s))) (Icc 0 1) :=
  OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn hE))

include h0

/-- **The curve of a logarithm is a lift.** -/
theorem lift_is (hre : ∀ s ∈ Icc (0 : ℝ) 1, (E s).re ≤ 0) :
    (Curve.ofFun fun s => up (E s)).liftsFrom u (Curve.ofFun fun s => pt (cis (2 * u.arg) * Complex.exp (E s))) := by
  have hX := contOn_up hE
  have hF := contOn_base (u := u) hE
  obtain ⟨φ, hφ⟩ := exists_clocked hX
  obtain ⟨ψ, hψ⟩ := exists_clocked hF
  have he : ∀ s, coverDisk u (up (E s)) = pt (cis (2 * u.arg) * Complex.exp (E s)) := fun s => cover_up u _
  have hP : ContinuousOn (fun s => coverDisk u (up (E s))) (Icc 0 1) := by simp only [he]; exact hF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hψ.start, h0, Complex.exp_zero, mul_one]; rfl
  · rw [hφ.start, h0, up_zero]
  · rw [hφ.trace]; rintro _ ⟨s, hs, rfl⟩; exact up_closure (hre s hs)
  · intro h
    obtain ⟨s, -, e⟩ := hφ.openTrace h
    exact up_ne _ e
  · rw [hφ.trace]; exact contOn_image hX hP
  · rw [map_ofFun hX hP]; simp only [he]

/-- **It is the only lift.** -/
theorem lift_eq {X : Curve}
    (hX : X.liftsFrom u (Curve.ofFun fun s => pt (cis (2 * u.arg) * Complex.exp (E s)))) : X = Curve.ofFun fun s => up (E s) := by
  obtain ⟨-, hst, -, -, hc, hm⟩ := hX
  have hF := contOn_base (u := u) hE
  obtain ⟨ψ, hψ⟩ := exists_clocked hF
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, X.run s ≠ pt 0 := fun s hs e => by
    have h1 : pt 0 ∈ (X.map (coverDisk u)).trace := by
      rw [(N7_4Fin.map_facts' hc).2.2]
      exact ⟨X.run s, ⟨s, hs, rfl⟩, by rw [e]; exact ite_eq_left rfl⟩
    rw [hm, hψ.trace] at h1
    obtain ⟨t, -, h2⟩ := h1
    exact mul_ne_zero (cis_ne _) (Complex.exp_ne_zero _) (pt_inj h2)
  have hw : ContinuousOn (fun s => Complex.I * wc (X.run s)) (Icc 0 1) := by
    refine continuousOn_const.mul fun s hs => ?_
    exact ContinuousAt.comp_continuousWithinAt (g := wc) (continuousAt_wc (hne s hs)) (continuous_run X).continuousWithinAt
  have h1 : Curve.ofFun (fun s => up (Complex.I * wc (X.run s))) = X := by
    rw [ofFun_congr (g := X.run) (f := fun s => up (Complex.I * wc (X.run s))) (continuous_run X).continuousOn
      (fun s hs => (up_wc (hne s hs)).symm)]
    exact ofFun_run X
  rw [← h1]
  refine lift_congr (cis_ne (2 * u.arg)) hw hE ?_ h0 ?_
  · show Complex.I * wc X.start = 0
    rw [hst, wc_pole, mul_zero]
  · rw [← hm]
    symm
    refine ofFun_congr (contOn_base (u := u) hw) fun s hs => ?_
    show _ = coverDisk u (X.run s)
    rw [coverDisk_ex u (hne s hs)]; rfl

end Lift

end IGBlueprint.Lib.N60_2Fin
