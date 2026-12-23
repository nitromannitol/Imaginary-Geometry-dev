import IGBlueprint.Lib.N38_3FinTop
import IGBlueprint.Lib.N15_1Gt4
import IGBlueprint.Lib.N15_2Fill
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N72_3FinRooDefs

/-!
# Node 72.3, `RootStep`: the chord with one force near its start

`Gm`: the trace does not come back to its start; in every time interval at the start it meets both half-lines, and on the side of the force
it meets an uncountable set. `gm_pair`: this holds for `crit K ≤ ρ < avoid K`. For `crit K < ρ` the set has positive dimension; for `ρ = crit K` all points
of the side are visited (15.2 for `K < 8`, 19.2 for `8 ≤ K`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin
open IGBlueprint.Lib.ExtMillerWu (Pth Hs cD cT cDr swallow_of_hit)

/-- **The chord near its start**; the force is on the right. -/
def Gm (w : ℝ≥0 → ℝ) : Prop := ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace w ⊤ η ∧ Continuous w ∧ w 0 = 0 ∧ (∀ t, 0 < t → η t ≠ 0) ∧
  (∀ T > 0, ∃ t ≤ T, ∃ x : ℝ, x < 0 ∧ η t = x) ∧ ∀ T > 0, ¬ (seen η T ∩ Ioi 0).Countable

/-- A path without return has a trace without return. -/
theorem eta_ne {a : Stage} (ha : a ∈ StrongMarkov.GoodSt) (h : ∀ u ∈ Ioc (0 : ℝ) 1, a.path.run u ≠ pt 0) {t : ℝ≥0} (ht : 0 < t) :
    a.η t ≠ 0 := by
  obtain ⟨hg, hl, hW, hW0⟩ := ha
  have hgood := PathMeasurable.good_of_generated hg
  have hval : ∀ x : ℝ≥0, PathMeasurable.raw a (N15_1.tauI x) = pt (a.η x) := fun x => by
    have hq : (N15_1.tauI x : ℝ) / (1 - N15_1.tauI x) = x := by
      have h1 : 0 < 1 + (x : ℝ) := by linarith [x.2]
      show (x : ℝ) / (1 + x) / (1 - x / (1 + x)) = x
      field_simp; ring
    rw [PathMeasurable.raw_apply, if_pos hgood, N6_2.fromTime_of_lt (N15_1.tau_lt_one x), hq, Real.toNNReal_coe]
  intro h0
  have hgt := hg.1
  rw [hl] at hgt
  obtain ⟨u, hu, hu'⟩ := off_real hW.1 hW0 hgt ht
  have hL : 0 < Curve.clock (PathMeasurable.raw a) 1 := by
    refine N6_3.clock_pos_of_ne (u := N15_1.tauI u) ?_
    rw [hval, PathMeasurable.raw_apply, if_pos hgood]
    show _ ≠ a.fromTime 0
    rw [N6_2.fromTime_zero, hgt.1]
    intro h1
    rw [OnePoint.coe_injective h1] at hu'
    exact lt_irrefl _ hu'
  have hrun : ∀ x, a.path.run (N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI x)) = pt (a.η x) := fun x => by
    rw [PathMeasurable.path_eq_raw hgood, N15_1.run_ofRaw_Phi hL, hval]
  have hz : ((N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI t) : unitInterval) : ℝ) = 0 := by
    by_contra hne
    refine h _ ⟨lt_of_le_of_ne (N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI t)).2.1 (Ne.symm hne), (N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI t)).2.2⟩ ?_
    rw [hrun, h0]
  have hle : N15_1.tauI u ≤ N15_1.tauI t := by
    show (u : ℝ) / (1 + u) ≤ t / (1 + t)
    have h1 : (u : ℝ) ≤ t := hu.2.le
    have h2 : (0 : ℝ) ≤ u := u.2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h1 : N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI u) = N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI t) :=
    le_antisymm (N4_3Rep.Phi_mono _ hle) (by
      show ((N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI t) : unitInterval) : ℝ) ≤ _
      rw [hz]; exact (N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI u)).2.1)
  have h2 := hrun u
  rw [h1, hrun t, h0] at h2
  rw [← OnePoint.coe_injective h2] at hu'
  exact lt_irrefl _ hu'

variable {K ρ : ℝ}

theorem cum_one (ρ : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) : (⟨[], [(0, ρ)]⟩ : Word).cum s r = s.select 0 ρ := by
  rw [N14_1.cum_list']
  cases s <;> simp [Word.atSide, Side.select, hr]

/-- **At the critical weight all points of the side are visited.** -/
theorem fill_crit (hK : 4 < K) : ∀ᵐ c ∂chordal K ⟨[], [(0, crit K)]⟩, Side.right.physicalRay ⊆ c.trace := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < crit K := by unfold crit; linarith
  have hleg := ExtMillerWu.legal_right hc
  rcases lt_or_ge K 8 with h | h
  · have h1 := (N15_2Fill.n15_2 K 0 (crit K) ⟨hK, h⟩ (by norm_num) hc .right).1 le_rfl
    rwa [adjLaw, ← N14_1.chordal_eq_of_cum hK0 hleg.1 (N6_3.ordered_adjacent _ _) fun s r hr => by
      rw [cum_one _ _ hr, N5_3Fin.cum_adjacent _ _ _ hr]] at h1
  · have hf : (⟨[], [(0, crit K)]⟩ : Word).filling K := ⟨hleg, fun s r hr => by
      rw [cum_one _ _ hr]
      cases s
      · show (0 : ℝ) ≤ _; unfold crit; linarith
      · exact le_rfl⟩
    filter_upwards [N38_1Fin.ae_fill h hf] with c h1
    rw [h1]
    rintro _ ⟨x, -, rfl⟩
    exact (N4_5B.realPt_mem_frontier x).1

/-- **The points hit on the side of the force near the start.** -/
theorem hits_big (hK : 4 < K) (h1 : crit K ≤ ρ) (h2 : ρ < avoid K) {ν : Measure CPath} (hν : IsBrownianReal canonBM ν) :
    ∀ᵐ f ∂ν, ∀ e > 0, ¬ (Hs (cDr K ρ f) ∩ Iio e).Countable := by
  have hK0 : 0 < K := by linarith
  have hρ : -2 < ρ := by unfold crit at h1; linarith
  rcases h1.eq_or_lt with rfl | h1
  · obtain ⟨Y, hY, hlaw, hae⟩ := exists_stage hK0 hρ hν
    filter_upwards [hae, ae_path_of_chordal hY hlaw (hae.mono fun _ h => h.1) (fill_crit hK)] with f a1 a2 e he hcnt
    have h3 : Ioo (0 : ℝ) e ⊆ Hs (cDr K (crit K) f) ∩ Iio e := fun x hx => by
      refine ⟨⟨hx.1, fun y hy => ?_⟩, hx.2⟩
      obtain ⟨c, hxc, hcy⟩ := exists_between hy
      have hc : c ∈ (Y f).path.realTrace := a2 ⟨c, by show 0 < 1 * c; linarith [hx.1], rfl⟩
      have h := swallow_of_hit a1.1.1 a1.1.2.1 a1.1.2.2.1.1 a1.1.2.2.2 hc hx.1 hxc hcy
      rwa [a1.2] at h
    have h4 := (hcnt.mono h3).measure_zero volume
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h4
    linarith
  · filter_upwards [ownStep K ρ hK0 hρ h1 h2 ν hν] with f hf e he hcnt
    have h3 := hf.2 e he
    rw [dimH_countable hcnt, nonpos_iff_eq_zero, dd, ENNReal.ofReal_eq_zero] at h3
    unfold forcedDim at h3
    unfold crit at h1; unfold avoid at h2
    have h4 : 0 < 1 - (ρ + 2) / K * (ρ + 4 - K / 2) := by
      rw [sub_pos, div_mul_eq_mul_div, div_lt_one hK0]
      nlinarith
    first
      | linarith
      | (have h5 : 1 - (ρ + 2) / K * (ρ + 4 - K / 2) ≤ 0 := by convert h3 using 1; ring
         linarith)

/-- **The chord near its start.** -/
theorem gm_pair (hK : 4 < K) (h1 : crit K ≤ ρ) (h2 : ρ < avoid K) : Pair K ρ fun w _ => Gm w := by
  intro ν hν
  have hK0 : 0 < K := by linarith
  have hρ : -2 < ρ := by unfold crit at h1; linarith
  have hleg := ExtMillerWu.legal_right hρ
  obtain ⟨Y, hY, hlaw, hae⟩ := exists_stage hK0 hρ hν
  have hnr := N15_1.noReturn_gt4 K hK _ (N5_2.ready_of_legal hleg) fun s => by
    rw [cum_one _ _ le_rfl]
    cases s
    · exact ⟨by show (-2 : ℝ) < 0; norm_num, by show (0 : ℝ) < _; unfold avoid; linarith⟩
    · exact ⟨hρ, h2⟩
  filter_upwards [hae, ae_path_of_chordal hY hlaw (hae.mono fun _ h => h.1) hnr, germStep K ρ hK hρ ν hν, hits_big hK h1 h2 hν] with f a1 a2 a3 a4
  obtain ⟨-, hc, hw0, -, hgL, hgR⟩ := a3
  have hη : IsGeneratingTrace (cD K ρ f) ⊤ (Y f).η := by
    have h5 := a1.1.1.1
    rwa [a1.1.2.1, a1.2] at h5
  refine ⟨(Y f).η, hη, hc, hw0, fun t ht => eta_ne a1.1 a2 ht, fun T hT => ?_, fun T hT hcnt => ?_⟩
  · obtain ⟨x, hx, hd⟩ := hgL T hT
    obtain ⟨s, hs, b, hb, he⟩ := dead_visit (w := -cD K ρ f) hc.neg (by simp [hw0]) (LP.isGeneratingTrace_reflect hη) hx hd
    refine ⟨s, hs, -b, by linarith, LP.reflectC_injective ?_⟩
    rw [he, LP.reflectC_ofReal, neg_neg]
  · obtain ⟨e, he, hd⟩ := hgR h2 T hT
    refine a4 e he (hcnt.mono ?_)
    rintro x ⟨hx, hxe⟩
    exact ⟨(hitStep _ _ hc hw0 hη).2 x e T hx hxe hd, hx.1⟩

end IGBlueprint.Lib.N72_3Fin.Roo
