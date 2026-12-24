import IGBlueprint.Lib.N78_MvoTal
import IGBlueprint.Lib.N78_MvoVal
import IGBlueprint.Lib.N78_MvoEnd
import IGBlueprint.Lib.N78_MvpFin
import IGBlueprint.Lib.N78_MvmTxt

/-!
# Node 78.1: `TipStep`

The boundary line stopped at a closed set is `η [0, T]` for a stage. The chart is the inverse map at the time `T`; it shows the last piece of the line on two
intervals which meet at `0` (`tail_banks`), and the values there are `-λ` and `λ` (`tip_val`). A line which misses the set does not end in the half plane (`ae_end`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvo

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_eq zip_plate)
open IGBlueprint.Lib.N78_Kmv
open IGBlueprint.Lib.N78_Mvp
open IGBlueprint.Lib.N78_Mvm (Tip TipStep)
open QuantumZipper (fwdHull fwdMap fwdMapInv)

variable {k : ℝ} {w : Word} {a : Stage} {T : ℝ≥0} {G g : ℂ → ℝ} {σ : ℝ}

/-- The last point of the stopped line. -/
theorem stop_end (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) : (RootData.stopped a T).path.run 1 = pt (a.η T) := by
  rw [N59_1Fin.path_one (stop_facts hF hT).gen]
  show (if (T : ℝ≥0∞) = ⊤ then pole else pt (a.η (min T (T : ℝ≥0∞).toNNReal))) = _
  rw [ite_eq_right ENNReal.coe_ne_top, ENNReal.toNNReal_coe, min_self]

theorem pt_value {p : Sph} (h : p ∈ half) : pt (value p) = p := by
  obtain ⟨z, -, rfl⟩ := h; rfl

/-- **The piece of the stopped line after the parameter `σ`.** -/
theorem tail_of (hF : Facts w a) (hR : Reg w a) (h0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life) (hσ : σ ∈ Ico (0 : ℝ) 1)
    (hup : ∀ v ∈ Icc σ 1, (RootData.stopped a T).path.run v ∈ half) :
    ∃ S, Tail w a S T fun u => value ((RootData.stopped a T).path.run (σ + u * (1 - σ))) := by
  have hbR := stop_reg' hF hT
  have hl : 0 < (RootData.stopped a T).life := ENNReal.coe_pos.2 h0
  obtain ⟨κ, R, hrun⟩ := N62_8Fin.stage_clock hbR hl 0
  have hσ1 : 0 < 1 - σ := sub_pos.2 hσ.2
  have hκ : ∀ r ∈ Ico (0 : ℝ) 1, κ r < T := fun r hr => ENNReal.coe_lt_coe.1 (R.lt r hr)
  have hrun' : ∀ r ∈ Ico (0 : ℝ) 1, (RootData.stopped a T).path.run r = pt (a.η (κ r)) := fun r hr => by
    rw [hrun r hr]
    show pt (a.η (min T (κ r))) = _
    rw [min_eq_right (hκ r hr).le]
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, σ + u * (1 - σ) ∈ Icc σ 1 := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hmem' : ∀ u ∈ Icc (0 : ℝ) 1, σ + u * (1 - σ) ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨hσ.1.trans (hmem u hu).1, (hmem u hu).2⟩
  have hs := N59_1Fin.reg_simple hbR hl
  have hz : value ((RootData.stopped a T).path.run (σ + 0 * (1 - σ))) = a.η (κ σ) := by rw [zero_mul, add_zero, hrun' σ hσ]; rfl
  refine ⟨κ σ, hF, hR, ?_, hκ σ hσ, hT, ?_, ?_, hz, ?_, fun u hu => N4_5.mem_H_of_pt (by rw [pt_value (hup _ (hmem u hu))]; exact hup _ (hmem u hu))⟩
  · refine pos_iff_ne_zero.2 fun h => N78_Mse.zero_not_half ?_
    have h1 := hup σ ⟨le_rfl, hσ.2.le⟩
    rwa [hrun' σ hσ, h, hF.gen.1.1] at h1
  · intro u hu
    refine ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value fun h => ?_)
      (((N1_2.continuousOn_run (RootData.stopped a T).path) _ (hmem' u hu)).comp (f := fun u : ℝ => σ + u * (1 - σ)) (by fun_prop) hmem')
    obtain ⟨z, -, hz⟩ := hup _ (hmem u hu)
    exact OnePoint.coe_ne_infty z (hz.trans h)
  · intro u hu v hv h
    have h1 := hs (hmem' u hu) (hmem' v hv) (by rw [← pt_value (hup _ (hmem u hu)), ← pt_value (hup _ (hmem v hv))]; exact congrArg pt h)
    exact mul_right_cancel₀ hσ1.ne' (add_left_cancel h1)
  · ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases hu.2.eq_or_lt with h | h
      · refine ⟨T, ⟨(hκ σ hσ).le, le_rfl⟩, ?_⟩
        show _ = value ((RootData.stopped a T).path.run (σ + u * (1 - σ)))
        rw [h, one_mul, add_sub_cancel, stop_end hF hT]; rfl
      · have h1 : σ + u * (1 - σ) ∈ Ico (0 : ℝ) 1 := ⟨(hmem' u hu).1, by nlinarith⟩
        refine ⟨κ (σ + u * (1 - σ)), ⟨R.mono.monotoneOn hσ h1 (hmem u hu).1, (hκ _ h1).le⟩, ?_⟩
        show _ = value ((RootData.stopped a T).path.run (σ + u * (1 - σ)))
        rw [hrun' _ h1]; rfl
    · rintro ⟨v, hv, rfl⟩
      rcases hv.2.eq_or_lt with h | h
      · refine ⟨1, by simp, ?_⟩
        show value ((RootData.stopped a T).path.run (σ + 1 * (1 - σ))) = _
        rw [one_mul, add_sub_cancel, stop_end hF hT, h]; rfl
      · obtain ⟨r, hr, rfl⟩ := R.surj v (ENNReal.coe_lt_coe.2 h)
        have h1 : σ ≤ r := (R.mono.le_iff_le hσ hr).1 hv.1
        refine ⟨(r - σ) / (1 - σ), ⟨div_nonneg (sub_nonneg.2 h1) hσ1.le, (div_le_one hσ1).2 (by linarith [hr.2])⟩, ?_⟩
        show value ((RootData.stopped a T).path.run (σ + (r - σ) / (1 - σ) * (1 - σ))) = _
        rw [div_mul_cancel₀ _ hσ1.ne', add_sub_cancel, hrun' r hr]; rfl

/-- **The chart of the complement of the stopped line.** -/
theorem stop_chart (hF : Facts w a) (hR : Reg w a) (h0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life) :
    IsChart (RootData.stopped a T).path.finiteTrace (zipMap a T) (zipArg a T) ∧
      ∀ u ∈ H, zipMap a T u ∈ H \ fwdHull (drv a) T ∧ zipMap a T u ∈ H \ (RootData.stopped a T).path.finiteTrace := by
  have hW := drv_c hR
  have hW0 := drv_z hR
  have hP := zip_plate hR h0 hT.le
  have hset : H \ (RootData.stopped a T).path.finiteTrace = H \ a.η '' Icc 0 T := by
    have h1 := trace_stop hF hT
    rw [N4_5ZP.offAt_eq, ENNReal.toNNReal_coe] at h1
    exact h1
  have himg : zipMap a T '' H = H \ fwdHull (drv a) T := by
    refine Eq.trans ?_ (QuantumZipper.RS.image_fwdMapInv_H hW hW0 T.coe_nonneg)
    exact image_congr fun z hz => zip_eq hR hT.le hz
  have hsub : H \ fwdHull (drv a) T ⊆ H \ a.η '' Icc 0 T := fun z hz => ⟨hz.1, by
    rintro ⟨r, hr, rfl⟩; exact hz.2 (Tail.in_hull hF hT hr.2 hz.1)⟩
  obtain ⟨⟨x, hx, hc⟩, -⟩ := hF.gen.1.2.2 T hT
  have hxin : x ∈ H \ (RootData.stopped a T).path.finiteTrace := by rw [hset]; exact hsub hx
  refine ⟨⟨x, hxin, hP.hol, hP.inj, ?_, hP.lift⟩, fun u hu => ?_⟩
  · rw [himg, hset]; exact hc.symm
  · have h1 : zipMap a T u ∈ H \ fwdHull (drv a) T := himg ▸ mem_image_of_mem _ hu
    exact ⟨h1, by rw [hset]; exact hsub h1⟩

/-- **`Tip` for one stopped line.** -/
theorem tip_det (E : Env k w (RootData.stopped a T) G) (hF : Facts w a) (hR : Reg w a) (h0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life)
    (hg : EqOn g G (H \ (RootData.stopped a T).path.finiteTrace)) (hσ : σ ∈ Ico (0 : ℝ) 1) (hup : ∀ v ∈ Icc σ 1, (RootData.stopped a T).path.run v ∈ half) :
    ∃ ψ b yl yr, Tip k g (RootData.stopped a T).path σ ψ b yl yr := by
  obtain ⟨S, P⟩ := tail_of hF hR h0 hT hσ hup
  obtain ⟨l, m, l1, m1, l2, m2, l3, m3, h⟩ := P.tail_banks
  obtain ⟨hc, hin⟩ := stop_chart hF hR h0 hT
  have hP := zip_plate hR h0 hT.le
  have hσ1 : 0 < 1 - σ := sub_pos.2 hσ.2
  let c : ℝ → ℝ := fun τ => (τ - σ) / (1 - σ)
  have hcI : ∀ τ ∈ Icc σ 1, c τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => ⟨div_nonneg (sub_nonneg.2 hτ.1) hσ1.le, (div_le_one hσ1).2 (by linarith [hτ.2])⟩
  have hcc : ContinuousOn c (Icc σ 1) := by fun_prop
  have hcm : StrictMonoOn c (Icc σ 1) := fun x _ y _ hxy => div_lt_div_of_pos_right (by linarith) hσ1
  have hc1 : c 1 = 1 := div_self hσ1.ne'
  have hc0 : c σ = 0 := by show (σ - σ) / (1 - σ) = 0; rw [sub_self, zero_div]
  have hcb : ∀ τ, σ + c τ * (1 - σ) = τ := fun τ => by show σ + (τ - σ) / (1 - σ) * (1 - σ) = τ; rw [div_mul_cancel₀ _ hσ1.ne', add_sub_cancel]
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hl0 : l 0 < 0 := l3 ▸ l2 i0 i1 one_pos
  have hm0 : 0 < m 0 := m3 ▸ m2 i0 i1 one_pos
  have hi : 0 < (value ((RootData.stopped a T).path.run (σ + 0 * (1 - σ)))).im := P.up 0 i0
  have hbL : bL (drv a) T ≤ l 0 := not_lt.1 fun h1 => hi.ne' (by rw [← (h 0 i0).1]; exact far_left hR h0 hT.le h1)
  have hbR : m 0 ≤ bR (drv a) T := not_lt.1 fun h1 => hi.ne' (by rw [← (h 0 i0).2]; exact far_right hR h0 hT.le h1)
  have hval : ∀ {x s v : ℝ}, OnSide (drv a) T x s → lam k * (1 - 2 * s / π) = v →
      Tendsto (fun u => g (zipMap a T u) - chi k * zipArg a T u) (𝓝[H] (x : ℂ)) (𝓝 v) := fun {x s v} hs hv => by
    rw [← hv]
    refine (tip_val E hF hR hT h0 hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hg (hin u hu).2]
  refine ⟨zipMap a T, zipArg a T, fun τ => l (c τ), fun τ => m (c τ), hc, hP.cont.mono ?_, l1.comp hcc hcI, m1.comp hcc hcI,
    fun x hx y hy hxy => l2 (hcI x hx) (hcI y hy) (hcm hx hy hxy), fun x hx y hy hxy => m2 (hcI x hx) (hcI y hy) (hcm hx hy hxy), ?_,
    fun τ hτ => ?_, fun τ hτ => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rintro z (hz | ⟨x, -, rfl⟩)
    · exact QuantumZipper.H_subset_Hbar hz
    · show 0 ≤ (x : ℂ).im; simp
  · show l (c 1) = m (c 1); rw [hc1, l3, m3]
  · rw [(h _ (hcI τ hτ)).1, hcb]; exact pt_value (hup τ hτ)
  · rw [(h _ (hcI τ hτ)).2, hcb]; exact pt_value (hup τ hτ)
  · have h1 : l (c σ) < x := hx.1
    have h2 : x < l (c 1) := hx.2
    rw [hc0] at h1; rw [hc1, l3] at h2
    exact hval (s := π) (.inr ⟨rfl, h2, hbL.trans_lt h1⟩) (by field_simp [Real.pi_ne_zero]; ring)
  · have h1 : m (c 1) < x := hx.1
    have h2 : x < m (c σ) := hx.2
    rw [hc0] at h2; rw [hc1, m3] at h1
    exact hval (s := 0) (.inl ⟨rfl, h1, h2.trans_le hbR⟩) (by ring)

/-- **`TipStep`**: the boundary line stopped at a fixed closed set, seen from its tip. -/
theorem tipStep : TipStep := by
  intro q w hq hw C hC g R
  filter_upwards [same_mean hq hw hC R, cvg_ae hq hw hC, ae_stage hq hw, ae_end hq hw] with h e c ⟨a, he, hF, hR, hl⟩ en σ hσ hup
  rw [← he] at e c en hup ⊢
  rcases visit_cases' hF hC with ⟨T, hT, -, -, hY⟩ | ⟨-, hY⟩
  · rw [hY] at e c hup ⊢
    rcases (show (0 : ℝ≥0) ≤ T from bot_le).eq_or_lt with h0 | h0
    · refine absurd (hup 1 ⟨hσ.2.le, le_rfl⟩) ?_
      rw [stop_end hF hT, ← h0, hF.gen.1.1]
      exact N78_Mse.zero_not_half
    · exact tip_det (env_of (stop_facts hF hT) (stop_reg' hF hT) hw.1 (ENNReal.coe_pos.2 h0) (stageOf_stop hF hT) c) hF hR h0 hT e hσ hup
  · rw [hY] at hup
    exact absurd (hup 1 ⟨hσ.2.le, le_rfl⟩) en

end IGBlueprint.Lib.N78_Mvo
