import IGBlueprint.Lib.N69_2FinResF
import IGBlueprint.Lib.N69_2FinStem

/-!
# Node 69.2: the marked continuation of the lower bank (`ResumeStep`)

**`resumeStep_of : Inps → ResumeStep`**. At the first landing the bank is a walk of the forest (`LapRule'`, with a carrier which contains with each sample its mirror
image). The walk after the landing and the first step of the marked continuation agree at the start (`resume_det`), and the walk is the image of the bank under the map
from the cover (`Ahead`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_4Fin (joined parentArm turnAngle joined_bank out_joined)
open IGBlueprint.Lib.N59_1Fin (LandsAt Meet Ahead arc_image arc_open)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The last part of the ray is the last part of the walk, and the walk lands. -/
theorem meet_ray {a : Arrival} (S : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) {P A : Curve} {τ t : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hP : a.stem = P.part 0 τ) (hM : Meet P A τ t) (hA : A.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hy : A.run t = realPt a.x) :
    LandsAt A t ∧ ∃ b ∈ Ico (0 : ℝ) t, ∃ c ∈ Ico (0 : ℝ) 1, A.part b t = a.stem.part c 1 := by
  obtain ⟨α, hα, b, hb, e⟩ := hM
  have hτ0 := hτ.1
  set c := α / τ with hc
  have hcI : c ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hα.1 hτ0.le, (div_lt_one hτ0).2 hα.2⟩
  have h : A.part b t = a.stem.part c 1 := by
    rw [hP, N64_6Fin.part_prefix P ⟨hτ0.le, hτ.2.le⟩ ⟨hcI.1, hcI.2.le⟩ ⟨zero_le_one, le_rfl⟩, hc, mul_div_cancel₀ _ hτ0.ne', mul_one, e]
  have himg := arc_image hb.1 hb.2.le ht.2.le hcI.1 hcI.2.le le_rfl h
  refine ⟨⟨b, hb, ?_⟩, b, hb, c, hcI, h⟩
  rw [arc_open hA hb.1 hb.2 ht.2.le]
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨q, hq, e1⟩ : A.run s ∈ a.stem.run '' Icc c 1 := himg ▸ mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩
  rcases hq.2.eq_or_lt with h1 | h1
  · rw [h1, S.run_one, ← hy] at e1
    exact absurd (hA ⟨ht.1.le, ht.2.le⟩ ⟨hb.1.trans hs.1.le, hs.2.le.trans ht.2.le⟩ e1) hs.2.ne'
  · rw [← e1]; exact S.run_half ⟨hcI.1.trans hq.1, h1⟩

/-- The side of a walk is the chosen corner. -/
theorem side_chosen {a : Arrival} {m : ℕ} {σ : Side} (h : a.index = σ.select ((m : ℤ) + 1) (-m)) : a.chosen = σ := by
  unfold Arrival.chosen
  cases σ
  · have h : a.index = (m : ℤ) + 1 := h
    exact ite_eq_right (by omega)
  · have h : a.index = -(m : ℤ) := h
    exact ite_eq_left (by omega)

/-- **The marked continuation is the lower bank after its first landing.** -/
theorem resumeStep_of (I : N68_1Fin.Inps) : ResumeStep := by
  intro K w u hK hw hu
  have hkd := N47_2Fin.dual_flowing hK.1
  have hkf : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  obtain ⟨S₀, hS₀, hR, hRd⟩ := N62_8Fin.rigidStep hkf
  have hC := both_carrier hkf.1 hS₀
  filter_upwards [I.inp.banks_ae hK hw hu, I.inp.fact_ae hK hw hu, N65_4Fin.rooted_ae I.inp K w u hK hw hu, I.stem K w u hK hw hu,
    I.lapRule K hK _ hC w hw u hu, low_hit I.h25 hK hw hu, sng_strand (w := w) hK hu hC] with g g1 g2 g3 g4 g5 g6 g7 hgen
  have hgl : N65_3Fin.glue (fusedAt K w g u) := g2.1.glue
  obtain ⟨b1, b2, b3, b4, b5⟩ := joined_bank (d := fusedAt K w g u) hu hgl g3 .right
  have hcO : ContinuousOn (coverOut u) (joined (fusedAt K w g u) .right).trace := out_joined (d := fusedAt K w g u) hu hgl g3 .right
  have hZ : geometricBanks K w u g .right = joined (fusedAt K w g u) .right := congrFun g1.2 .right
  have hPa : parentArm (fusedAt K w g u) .right = (joined (fusedAt K w g u) .right).map (coverOut u) := rfl
  have g4' := g4 .right
  have g5' := g5 .right
  rw [hPa] at g4' g5'
  unfold lowerFirstGenuine at hgen
  change ((geometricBanks K w u g .right).through (frontier half \ {pt 0})).finish ≠ pole at hgen
  have hstm : stm K w u g = (joined (fusedAt K w g u) .right).through (frontier half \ {pt 0}) := by rw [← hZ]
  rw [hZ] at hgen
  rw [hZ, hstm]
  set J := joined (fusedAt K w g u) .right with hJ
  obtain ⟨φ, p, sp⟩ := N67_1Fin.cover_pic hu b1 (N67_1Fin.ne_of_start b1 b2) hcO
  obtain ⟨t₀, ht₀, l, hl, hin, hS, hthr, hthr'⟩ := first_lift hu b1 b2 b3 b4 p sp hgen
  have hstem : (J.part 0 t₀).map (coverOut u) = (low K w u g).stem := hthr.symm.trans g4'
  have hsub : (J.part 0 t₀).trace ⊆ J.trace := N67_1Fin.part_sub le_rfl ht₀.1.le ht₀.2.le
  obtain ⟨k1, k2⟩ := g5' t₀ ht₀
  have hfin : (low K w u g).stem.finish = coverOut u (J.run t₀) := by
    rw [← hstem]
    show ((J.part 0 t₀).map (coverOut u)).run 1 = _
    rw [(N67_1Fin.map_ends (hcO.mono hsub)).2, N67_1Fin.run_p1]
  obtain ⟨-, -, h6⟩ := g6
  obtain ⟨hreg, hkn⟩ := h6 (by rw [hfin]; exact k1)
  have hx : coverOut u (J.run t₀) = realPt (low K w u g).x := hfin.symm.trans hreg.1.2.2
  obtain ⟨m, σ, ⟨r, W, A, t1, hM, hAh, hSp, -, hL⟩, hlap⟩ := k2 (φ t₀) (p.inner sp ht₀) (by
    have := p.part 0 t₀ le_rfl ht₀.1.le ht₀.2.le
    rwa [p.zero] at this) _ hx
  have hstP := g4'.symm.trans hthr'
  obtain ⟨hlan, b, hb, c, hc, h⟩ := meet_ray hkn.slit (p.inner sp ht₀) hstP hM hSp.simple hSp.time hSp.real
  have htie := tie_side hkn.slit hkn.law.1 hSp.simple hSp.time hb hc h hSp.real hSp.off hSp.side (hL hlan)
  have hθ : (low K w u g).θ = Side.right.θ := by show Side.right.θ + π - π = _; ring
  have hch : (low K w u g).chosen = σ := side_chosen (tie_index hkd (θ := Side.right.θ) (σ := σ) (m := m) (n := (low K w u g).index) (by
    rw [hθ] at htie; exact htie))
  subst hch
  obtain ⟨q', hq', hag⟩ := resume_det hkn.slit hkf (N47_2Fin.outerSteps_valid K w) hreg.2 hR hRd (g7 hreg) htie hSp hlan hb hc h
  -- the rest of the bank
  have hτ := p.inner sp ht₀
  obtain ⟨p', hp', q, hq, e⟩ := hAh
  have hn : (A.part t1 q).Nontrivial := N59_1Fin.arc_nontrivial hSp.simple hSp.time.1.le hq.1 hq.2
  have h1 := N69_4Fin.agree_up hag (part_pre A hq'.1.le hq'.2 hSp.time.2)
  have h2 := N69_4Fin.agree_down h1 (part_pre A hq.1.le hq.2 hSp.time.2) hn
  rw [← e] at h2
  have h3 := N69_4Fin.agree_up h2 (part_pre (J.map (coverOut u)) hp'.1.le hp'.2 hτ.2)
  have hrest : (J.part t₀ 1).map (coverOut u) = (J.map (coverOut u)).part (φ t₀) 1 := by
    have := p.part t₀ 1 ht₀.1.le ht₀.2.le le_rfl
    rw [p.one] at this; exact this.symm
  have hft : J.firstTime (frontier half \ {pt 0}) = t₀ := by
    have h4 : J.part 0 (J.firstTime (frontier half \ {pt 0})) = J.part 0 t₀ := hS
    have h5 := congrArg (fun d : Curve => d.run 1) h4
    simp only [N67_1Fin.run_p1] at h5
    exact b1 (N4_1.firstTime_mem _ _) ⟨ht₀.1.le, ht₀.2.le⟩ h5
  refine ⟨?_, ?_⟩
  · refine ⟨⟨_, N4_1.firstTime_mem _ _, rfl⟩, fun h4 => ?_⟩
    have h5 : (J.part 0 t₀).run 1 = J.run 1 := by rw [← hS, h4]
    rw [N67_1Fin.run_p1] at h5
    exact ht₀.2.ne (b1 ⟨ht₀.1.le, ht₀.2.le⟩ ⟨zero_le_one, le_rfl⟩ h5)
  · rw [N14_1.after_through_simple b1, hft, hrest]
    exact h3

end IGBlueprint.Lib.N69_2Fin
