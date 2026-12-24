import IGBlueprint.Lib.N72_7FinKmeFlw
import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.N4_6LandingDensity

/-!
# Node 72.7, `MeetP`

The path is at the last new point `Q` for the first time at the capacity time `s₀`. There `T = 0`; after `s₀` it is not zero, because at a zero the path would be at `Q` again. So `Meets`
gives at once a real visit of the restarted path on its left side, close to its start, and `past` puts this point on the past of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (shiftDrive)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.ExtMillerWu (Pth gap_zero)
open IGBlueprint.Lib.N38_3Fin (dead_visit visit_dead alive_before gen_cont exists_first)
open IGBlueprint.Lib.StrongMarkov (cl cl_mono)

namespace Kme

theorem alive_congr {w w' : ℝ → ℝ} {y t : ℝ} (e : ∀ s ∈ Icc 0 t, w s = w' s) (h : Alive w y t) : Alive w' y t := by
  obtain ⟨X, h1, h2⟩ := h
  exact ⟨X, h1, fun s hs => ⟨(h2 s hs).1, by rw [← e s hs]; exact (h2 s hs).2⟩⟩

/-- **The restarted path meets its left line at once.** -/
theorem left_visit {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤) {s : ℝ≥0} {t y c : ℝ} (hy : 0 < y)
    (ht : ∀ u : ℝ≥0, (u : ℝ) ≤ t → ‖loewnerTip (shiftDrive a.toDrive.realDriver s) u‖ < c) (ht0 : 0 ≤ t)
    (hd : ¬ Alive (fun r => -(a.W ((s : ℝ) + r).toNNReal - a.W (s : ℝ).toNNReal)) y t) :
    ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ) ≤ t ∧ ∃ b : ℝ, 0 < b ∧ b < c ∧ loewnerTip (shiftDrive a.toDrive.realDriver s) u = ((-b : ℝ) : ℂ) := by
  have h1 := (N15_3.gen_shift hW h0 hg hl s).1
  have h2 := LP.isGeneratingTrace_reflect h1
  have hWn : Continuous (-fun r : ℝ≥0 => a.W (s + r) - a.W s) := ((hW.comp (continuous_const.add continuous_id)).sub continuous_const).neg
  have hW0 : (-fun r : ℝ≥0 => a.W (s + r) - a.W s) 0 = 0 := by simp
  have hd' : ¬ Alive (fun r : ℝ => (-fun r : ℝ≥0 => a.W (s + r) - a.W s) r.toNNReal) y (⟨t, ht0⟩ : ℝ≥0) := fun h => hd (alive_congr (fun r hr => by
    show -(a.W (s + r.toNNReal) - a.W s) = _
    rw [Real.toNNReal_add s.coe_nonneg hr.1, Real.toNNReal_coe]) h)
  obtain ⟨u, hu, b, hb, he⟩ := dead_visit hWn hW0 h2 hy hd'
  have hb0 : 0 < b := hy.trans_le hb
  have e1 : loewnerTip (shiftDrive a.toDrive.realDriver s) u = ((-b : ℝ) : ℂ) := by
    refine LP.reflectC_injective ?_
    rw [LP.reflectC_ofReal, neg_neg]; exact he
  have hut : (u : ℝ) ≤ t := NNReal.coe_le_coe.2 hu
  refine ⟨u, pos_iff_ne_zero.2 fun hu0 => ?_, hut, b, hb0, ?_, e1⟩
  · have h3 : loewnerTip (shiftDrive a.toDrive.realDriver s) ((0 : ℝ≥0) : ℝ) = 0 := h1.1
    rw [hu0, h3] at e1
    have h4 : (0 : ℝ) = -b := by exact_mod_cast e1
    linarith
  · have h3 := ht u hut
    rwa [e1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hb0] at h3

end Kme

open Kme

namespace Ksi

/-- **From `Meets` to the path.** -/
theorem meetP : MeetP := by
  intro a T V ha hP hM Q v₀ v₁ hE hfirst
  obtain ⟨hg, hl, hc, h0⟩ := ha
  have hW : Continuous a.W := hc.1
  have h : IsGeneratingTrace a.W ⊤ a.η := by have := hg.1; rwa [hl] at this
  have hlife : 0 < a.life := by rw [hl]; exact ENNReal.zero_lt_top
  have hL := N4_6PrefixGeom.clock_raw_pos_alive hg hW h0 hlife
  have hrun : ∀ r, a.path.run (cl a r) = pt (a.η r) := N4_6ClockAlive.run_cl_eq hg hL
  have hQ := hE.pos
  obtain ⟨m0, m1, m2⟩ := hE.mem
  have hcl0 : ∀ r, 0 ≤ cl a r := fun r => (StrongMarkov.phr_mem _ _).1
  -- the first capacity time at `Q`
  obtain ⟨τ, -, hτ, hτr⟩ := N4_6LandingDensity.exists_alive_time_of_run hg hW h0 hlife (t := v₀) ⟨m0.le, m1.trans m2⟩
  obtain ⟨t₁, -, ht₁, -⟩ := N4_6LandingDensity.exists_alive_time_of_run hg hW h0 hlife (t := v₁) ⟨(m0.trans m1).le, m2⟩
  have hτQ : a.η τ = Q := OnePoint.coe_injective (hτr.symm.trans hE.hit)
  obtain ⟨s₀, hs₀, hsQ, hsf⟩ := exists_first h hτQ
  have hcs : cl a s₀ = v₀ := by
    refine le_antisymm (hτ ▸ cl_mono a hs₀) (not_lt.1 fun hlt => hfirst _ ⟨hcl0 _, hlt⟩ ?_)
    rw [hrun, hsQ]; rfl
  have hst : s₀ < t₁ := by
    by_contra! hle
    have := cl_mono a hle
    rw [ht₁, hcs] at this; linarith
  -- after `s₀` the clock is beyond `v₀`
  have hbey : ∀ r, s₀ < r → v₀ < cl a r := fun r hr => by
    refine lt_of_le_of_ne (hcs ▸ cl_mono a hr.le) fun he => ?_
    obtain ⟨u, hu, him⟩ := N38_3Fin.off_real hW h0 h hr
    have h1 : cl a u = v₀ := le_antisymm (he ▸ cl_mono a hu.2.le) (hcs ▸ cl_mono a hu.1.le)
    have h2 : a.η u = Q := OnePoint.coe_injective ((hrun u).symm.trans (h1 ▸ hE.hit))
    rw [h2, Complex.ofReal_im] at him
    exact lt_irrefl _ him
  have hoff : ∀ r, s₀ < r → r ≤ t₁ → a.η r ≠ Q := fun r hr hrt he => hE.once (cl a r) ⟨hbey r hr, ht₁ ▸ cl_mono a hrt⟩ (by rw [hrun, he]; rfl)
  obtain ⟨hs0, hdead⟩ := visit_dead hW h0 h hQ hsQ
  have hs0' : (0 : ℝ) < s₀ := NNReal.coe_pos.2 hs0
  have hT0 : T s₀ = 0 := gap_zero hP hQ hs0' hdead fun r hr hrs => alive_before hW h0 h hQ hsQ hsf (s := ⟨r, hr⟩) (NNReal.coe_lt_coe.1 hrs)
  have hTn : ∀ r : ℝ, (s₀ : ℝ) < r → r ≤ t₁ → T r ≠ 0 := fun r hr hrt hT => by
    obtain ⟨r, rfl⟩ : ∃ r' : ℝ≥0, (r' : ℝ) = r := ⟨⟨r, hs0'.le.trans hr.le⟩, rfl⟩
    have hr' : s₀ < r := NNReal.coe_lt_coe.1 hr
    have hrt' : r ≤ t₁ := NNReal.coe_le_coe.1 hrt
    refine hoff r hr' hrt' (gap_real hW h hP hQ (fun hal => hdead (hal.mono hr.le)) (fun y hy => ?_) hT)
    by_contra hd
    obtain ⟨s, hs, b, hb, he⟩ := dead_visit hW h0 h (hQ.trans hy) hd
    have := hE.last (cl a s) ⟨hcl0 s, ht₁ ▸ cl_mono a (hs.trans hrt')⟩ b (by rw [hrun, he]; rfl)
    linarith
  -- the restarted path near its start
  have hWs : 0 < a.W s₀ := by
    have := Kme.Pth.pos hP hs0' hT0
    rwa [Real.toNNReal_coe] at this
  have h1 := (N15_3.gen_shift hW h0 hg hl s₀).1
  have h2 : ∀ᶠ u : ℝ≥0 in 𝓝 0, ‖loewnerTip (shiftDrive a.toDrive.realDriver s₀) u‖ < a.W s₀ := by
    have h3 := ((gen_cont h1).norm.tendsto 0)
    have h4 : loewnerTip (shiftDrive a.toDrive.realDriver s₀) ((0 : ℝ≥0) : ℝ) = 0 := h1.1
    rw [h4, norm_zero] at h3
    exact h3.eventually_lt_const hWs
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  set e : ℝ := min ((t₁ : ℝ) - s₀) (δ / 2) with he
  have he0 : 0 < e := lt_min (sub_pos.2 (NNReal.coe_lt_coe.2 hst)) (half_pos hδ)
  obtain ⟨y, hy, hd⟩ := hM s₀ (s₀ + e) hs0'.le (by linarith) hT0 fun r hr => hTn r hr.1 (by linarith [hr.2, min_le_left ((t₁ : ℝ) - s₀) (δ / 2)])
  rw [add_sub_cancel_left] at hd
  obtain ⟨u, hu0, hue, b, hb, hbw, hub⟩ := left_visit hW h0 hg hl hy (fun u hu => h3 (by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg u.coe_nonneg]
    linarith [min_le_right ((t₁ : ℝ) - s₀) (δ / 2)])) he0.le hd
  obtain ⟨s, hs, hse⟩ := past hW h0 h hb hbw hub
  have hr1 : s₀ < s₀ + u := lt_add_of_pos_right _ hu0
  have hr2 : s₀ + u ≤ t₁ := NNReal.coe_le_coe.1 (by push_cast; linarith [min_le_left ((t₁ : ℝ) - s₀) (δ / 2)])
  refine ⟨cl a s, ⟨hcl0 s, lt_of_le_of_ne (hcs ▸ cl_mono a hs) fun h4 => hoff _ hr1 hr2 ?_⟩, cl a (s₀ + u), ⟨hbey _ hr1, ht₁ ▸ cl_mono a hr2⟩, by rw [hrun, hrun, hse]⟩
  rw [← hse]
  exact OnePoint.coe_injective ((hrun s).symm.trans (h4 ▸ hE.hit))

end Ksi

end IGBlueprint.Lib.N72_7Fin
