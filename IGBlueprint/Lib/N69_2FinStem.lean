import IGBlueprint.Lib.N69_2FinOrdD
import IGBlueprint.Lib.N69_2FinFst
import IGBlueprint.Lib.N69_2FinTieB
import IGBlueprint.Lib.N68_1FinMai

/-!
# Node 69.2: the first landing of the lower bank (`StemStep`)

**`stemStep_of : Inps → StemStep`**. The lifted bank `J` first meets the frontier at a lap `l` (`first_lift`), and its image up to this time is the lower ray (65.4,
`StemStep`). The ray lands at a regular point (`low_hit`), and it does not cross its past (`free_ae`), so the common points of the stem and of its translate are in
order (`stem_order`). The lap `l` determines the number of turns of the bank at the landing (`LapRule'`), and the number of turns determines the landing integer
(`tie_side`, `tie_index`); so `l - index + 1 ∈ (0,1)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Fusion (joined parentArm)
open IGBlueprint.Lib.N65_4Fin (turnAngle joined_bank out_joined)
open IGBlueprint.Lib.N59_1Fin (LandsAt Meet arc_image arc_open)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- **The lap of the landing and the landing integer**, for a walk which arrives with the last part of the ray. -/
theorem lap_tie {a : Arrival} (S : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hm : a.marked a.index) (hk : a.k ∈ Ioo (0 : ℝ) 4) (hθ : a.θ = Side.right.θ)
    {P W A : Curve} {τ r t l : ℝ} {m : ℕ} {σ : Side} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hP : a.stem = P.part 0 τ) (hM : Meet P A τ t)
    (hA : A.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hy : A.run t = realPt a.x) (hoff : realPt a.x ∉ W.trace) (hσ : 0 < σ.sign * (a.x - r))
    (hL : LandsAt A t → N67_1Fin.LandBoth a.k (shift a.h (turnAngle .right σ m * chi a.k)) r σ W A t a.x)
    (hl : σ.sign * l ∈ Ioo (-(m + 1 : ℝ)) (-m)) : l - a.index + 1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨α, hα, b, hb, e⟩ := hM
  have hτ0 := hτ.1
  set c := α / τ with hc
  have hcI : c ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hα.1 hτ0.le, (div_lt_one hτ0).2 hα.2⟩
  have h : A.part b t = a.stem.part c 1 := by
    rw [hP, N64_6Fin.part_prefix P ⟨hτ0.le, hτ.2.le⟩ ⟨hcI.1, hcI.2.le⟩ ⟨zero_le_one, le_rfl⟩, hc, mul_div_cancel₀ _ hτ0.ne', mul_one, e]
  have himg := arc_image hb.1 hb.2.le ht.2.le hcI.1 hcI.2.le le_rfl h
  have hlan : LandsAt A t := by
    refine ⟨b, hb, ?_⟩
    rw [arc_open hA hb.1 hb.2 ht.2.le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨q, hq, e1⟩ : A.run s ∈ a.stem.run '' Icc c 1 := himg ▸ mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩
    rcases hq.2.eq_or_lt with h1 | h1
    · rw [h1, S.run_one, ← hy] at e1
      exact absurd (hA ⟨ht.1.le, ht.2.le⟩ ⟨hb.1.trans hs.1.le, hs.2.le.trans ht.2.le⟩ e1) hs.2.ne'
    · rw [← e1]; exact S.run_half ⟨hcI.1.trans hq.1, h1⟩
  have h1 := tie_side S hm hA ht hb hcI h hy hoff hσ (hL hlan)
  have h2 := tie_index hk (θ := Side.right.θ) (σ := σ) (m := m) (n := a.index) (by rw [← hθ]; rw [hθ] at h1 ⊢; exact h1)
  rw [h2]
  cases σ
  · simp only [Side.sign, Side.select, ite_true] at hl ⊢
    push_cast; constructor <;> linarith [hl.1, hl.2]
  · simp only [Side.sign, Side.select, reduceCtorEq, ite_false] at hl ⊢
    push_cast; constructor <;> linarith [hl.1, hl.2]

/-- **The first landing of the lower bank.** -/
theorem stemStep_of (I : N68_1Fin.Inps) : StemStep := by
  intro K w u hK hw hu
  obtain ⟨C, hC, -⟩ := N59_1Fin.exists_loaded (N47_2Fin.dual_flowing hK.1).1
  have hfr := free_ae (θ := Side.right.θ+π-π) (N47_2Fin.dual_flowing hK.1) (N47_2Fin.outerSteps_valid K w) (N62_7Fin.seed_mem hu)
  rw [← N56_9Fin.out_law K w] at hfr
  filter_upwards [I.inp.banks_ae hK hw hu, I.inp.fact_ae hK hw hu, N65_4Fin.rooted_ae I.inp K w u hK hw hu, I.stem K w u hK hw hu,
    I.lapRule K hK C hC w hw u hu, low_hit I.h25 hK hw hu, ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable hfr] with g g1 g2 g3 g4 g5 g6 g7 hgen
  have hgl : N65_3Fin.glue (fusedAt K w g u) := g2.1.glue
  obtain ⟨b1, b2, b3, b4, b5⟩ := joined_bank (d := fusedAt K w g u) hu hgl g3 .right
  have hcD : ContinuousOn (coverDisk u) (joined (fusedAt K w g u) .right).trace :=
    ContinuousOn.mono (show ContinuousOn (coverDisk u) _ from hgl.2.2.2.2.2.1.2.2.2.2.1) b5
  have hcO : ContinuousOn (coverOut u) (joined (fusedAt K w g u) .right).trace := out_joined (d := fusedAt K w g u) hu hgl g3 .right
  have hZ : geometricBanks K w u g .right = joined (fusedAt K w g u) .right := congrFun g1.2 .right
  have hPa : parentArm (fusedAt K w g u) .right = (joined (fusedAt K w g u) .right).map (coverOut u) := rfl
  have g4' := g4 .right
  have g5' := g5 .right
  rw [hPa] at g4' g5'
  set J := joined (fusedAt K w g u) .right with hJ
  change ((geometricBanks K w u g .right).through (frontier half \ {pt 0})).finish ≠ pole at hgen
  have hstm : stm K w u g = J.through (frontier half \ {pt 0}) := by rw [← hZ]
  rw [show (geometricBanks K w u g .right).through (frontier half \ {pt 0}) = J.through (frontier half \ {pt 0}) by rw [← hZ]] at hgen
  obtain ⟨φ, p, sp⟩ := N67_1Fin.cover_pic hu b1 (N67_1Fin.ne_of_start b1 b2) hcO
  obtain ⟨t₀, ht₀, l, hl, hin, hS, hthr, hthr'⟩ := first_lift hu b1 b2 b3 b4 p sp hgen
  have hstem : (J.part 0 t₀).map (coverOut u) = (low K w u g).stem := hthr.symm.trans g4'
  have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le, ht₀.2.le⟩
  have hsub : (J.part 0 t₀).trace ⊆ J.trace := N67_1Fin.part_sub le_rfl ht₀.1.le ht₀.2.le
  obtain ⟨k1, k2⟩ := g5' t₀ ht₀
  have hfin : (low K w u g).stem.finish = coverOut u (J.run t₀) := by
    rw [← hstem]
    show ((J.part 0 t₀).map (coverOut u)).run 1 = _
    rw [(N67_1Fin.map_ends (hcO.mono hsub)).2, N67_1Fin.run_p1]
  obtain ⟨-, -, h6⟩ := g6
  obtain ⟨hreg, hkn⟩ := h6 (by rw [hfin]; exact k1)
  have hx : coverOut u (J.run t₀) = realPt (low K w u g).x := hfin.symm.trans hreg.1.2.2
  obtain ⟨m, σ, ⟨r, W, A, t1, hM, -, hSp, -, hL⟩, hlap⟩ := k2 (φ t₀) (p.inner sp ht₀) (by
    have := p.part 0 t₀ le_rfl ht₀.1.le ht₀.2.le
    rwa [p.zero] at this) _ hx
  have hs : (J.part 0 t₀).Simple := N59_1Fin.arc_simple b1 le_rfl ht₀.1 ht₀.2.le
  have h0 : (J.part 0 t₀).start = pt 0 := by show (J.part 0 t₀).run 0 = _; rw [N67_1Fin.run_p0]; exact b2
  rw [hl, lapOf_lap] at hlap
  refine ⟨l, ?_⟩
  rw [hstm, hS]
  exact {
    simple := hs
    start := h0
    inner := by rw [arc_open b1 le_rfl ht₀.1 ht₀.2.le]; rintro _ ⟨s, hs, rfl⟩; exact hin s hs
    finish := by show (J.part 0 t₀).run 1 = _; rw [N67_1Fin.run_p1, hl]
    cont := hcD.mono hsub
    image := hstem
    seed := rfl
    hit := hreg
    jump := hkn.law
    seam := hkn.seam
    slit := hkn.slit
    lap := lap_tie hkn.slit hkn.law.1 (N47_2Fin.dual_flowing hK.1) (by show Side.right.θ + π - π = _; ring) (p.inner sp ht₀) (g4'.symm.trans hthr') hM
      hSp.simple hSp.time hSp.real hSp.off hSp.side hL hlap
    order := stem_order hu hs h0 (hcD.mono hsub) hstem rfl hkn.slit g7 }

end IGBlueprint.Lib.N69_2Fin
