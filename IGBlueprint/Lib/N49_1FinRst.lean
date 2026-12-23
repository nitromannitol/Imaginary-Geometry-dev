import IGBlueprint.Lib.N49_1FinTur
import IGBlueprint.Lib.N49_1FinFdi

/-!
# Node 49.1: the path and the field after a cut, at a fixed word

`rest_law`: under the kernel at the word of a cut, the turned field, moved to the half-plane, has the law of the half-plane.
`rest_path`: the path read from this field at the word of the new target is the turned path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open _root_.IGBlueprint.Lib.N21_3 (Cset)
open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N36_2Fin.Rad (cw rcw tc cc mk mk' mk'_eq measurable_mk' live_three legal_cw live_cw ordered_rcw live_rcw kernel_image rot meas_rot turns_mk Rd ae_rd Tp)

variable {K w v₀ v₁ v₂ : ℝ}

theorem rot_zero (h : DiskField) {c d : ℝ} (hc : c = 0) (hd : d = 0) : rot c d h = h := by
  subst hc; subst hd
  refine (N14_1.pullAdd_congrOn (fun z _ => ?_) (fun _ _ => rfl) _).trans (N27_1Q9.pull_id h)
  show cis 0 * z = z
  rw [N36_2Fin.Rad.cis_zero, one_mul]

theorem al_mem (h : v₁ - w ∈ Ioo 0 (2*π)) : (w + (2*π - v₁)) / 2 ∈ Ioo 0 π := by constructor <;> linarith [h.1, h.2]

theorem ker_tw (hK : 4 < K) (ho : (tw w v₀ v₁ v₂ K).ordered) (h : v₁ - w ∈ Ioo 0 (2*π)) :
    diskK K 0 (cc K) (rcw 0 ((w + (2*π - v₁)) / 2) K) =
      (diskK K 0 (cq K) (tw w v₀ v₁ v₂ K)).map fun x => (mk' (2*π - v₁) x.1, nf K (2*π - v₁) x.2) := by
  have hK0 : 0 < K := by linarith
  rw [← ow_eq]
  exact kernel_image hK0 ho (live_three hK _ _ _ _) (ordered_ow (tw_gap ho)) (by rw [ow_eq]; exact live_rcw hK) (turns_tw hK0 hK ho)
    fun z _ => harm_turn hK z

theorem cont_tw (hK : 4 < K) (ho : (tw w v₀ v₁ v₂ K).ordered) (C : ℝ) : ∀ᵐ x ∂diskK K 0 C (tw w v₀ v₁ v₂ K), x.1 ∈ Cset := by
  have hK0 : 0 < K := by linarith
  have h3 := ((N35_2Fin.diskK_spec K 0 C hK0).2 _ ho).1.1
  have h4 := RepDisk.ae_cont (q := K) (μ := 0 / Real.sqrt K) hK0 ho
  rw [← h3] at h4
  exact ae_of_ae_map measurable_fst.aemeasurable h4

/-- **The path after the cut.** -/
theorem rest_path (hK : 4 < K) (ho : (tw w v₀ v₁ v₂ K).ordered) (h : v₁ - w ∈ Ioo 0 (2*π)) :
    ∀ᵐ x ∂diskK K 0 (cq K) (tw w v₀ v₁ v₂ K), let c := 2*π - v₁
      let r' := IGBlueprint.jointDisk K 0 ((tc K ((w + c) / 2), cw ((w + c) / 2) K), nf K c x.2)
      r' ∈ Cset ∧ x.1 ∈ Cset ∧ ∀ t, r'.W t = x.1.W t + c ∧ r'.V 1 t = x.1.V 1 t + c := by
  have h1 := ae_rd (θ := 0) hK (al_mem h)
  rw [ker_tw hK ho h] at h1
  have hm : Measurable fun x : DiskPair => (mk' (2*π - v₁) x.1, nf K (2*π - v₁) x.2) :=
    ((measurable_mk' _).comp measurable_fst).prodMk ((meas_rot _ _).comp measurable_snd)
  filter_upwards [ae_of_ae_map hm.aemeasurable h1, cont_tw hK ho (cq K)] with x h2 h3
  have e : Tp K ((0, (w + (2*π - v₁)) / 2), nf K (2*π - v₁) x.2) =
      IGBlueprint.jointDisk K 0 ((tc K ((w + (2*π - v₁)) / 2), cw ((w + (2*π - v₁)) / 2) K), nf K (2*π - v₁) x.2) := by
    show IGBlueprint.jointDisk K 0 (_, rot 0 (-(chi K * 0)) _) = _
    rw [rot_zero _ rfl (by ring)]
  refine ⟨e ▸ h2.1, h3, fun t => ?_⟩
  obtain ⟨h4, h5⟩ := h2.all t
  rw [mk'_eq h3] at h4 h5
  rw [← e]
  have h4 : x.1.W t + (2*π - v₁) = (Tp K ((0, (w + (2*π - v₁)) / 2), nf K (2*π - v₁) x.2)).W t + 0 := h4
  have h5 : x.1.V 1 t + ((2*π - v₁) - 2*π) = (Tp K ((0, (w + (2*π - v₁)) / 2), nf K (2*π - v₁) x.2)).V 1 t + (0 - 2*π) := h5
  constructor <;> linarith

/-- **The field after the cut.** -/
theorem rest_law (h35 : Open35_3) (hK : 4 < K) (ho : (tw w v₀ v₁ v₂ K).ordered) (h : v₁ - w ∈ Ioo 0 (2*π)) {y : ℂ} (hy : y ∈ H)
    (ha : y.arg = (w + (2*π - v₁)) / 2) :
    (diskK K 0 (cq K) (tw w v₀ v₁ v₂ K)).map (fun x => hF K y (nf K (2*π - v₁) x.2)) = J K := by
  have hK0 : 0 < K := by linarith
  have hα := al_mem h
  have hn : Measurable fun x : DiskPair => (mk' (2*π - v₁) x.1, nf K (2*π - v₁) x.2) :=
    ((measurable_mk' _).comp measurable_fst).prodMk ((meas_rot _ _).comp measurable_snd)
  have hh : Measurable (hF K y) := by
    have h1 := (meas_hFm K).comp (measurable_prodMk_right (y := y))
    have : hF K y = hFm K ∘ fun x => (x, y) := by funext x; show _ = hF K (sn y) x; rw [sn_eq hy]
    rw [this]; exact h1
  have a1 : (diskK K 0 (cq K) (tw w v₀ v₁ v₂ K)).map (fun x => nf K (2*π - v₁) x.2) = (J K).map (diskTargetField K y) := by
    have b1 := congrArg (fun μ => μ.map Prod.snd) (ker_tw hK ho h)
    simp only [Measure.map_map measurable_snd hn] at b1
    refine Eq.trans b1.symm ?_
    obtain ⟨hz, hz'⟩ := N36_2Fin.Rad.cis_half hα
    have hΦ : Measurable fun x : DiskPair => (mk' 0 x.1, rot (-0) (chi K * 0) x.2) :=
      ((measurable_mk' _).comp measurable_fst).prodMk ((meas_rot _ _).comp measurable_snd)
    rw [kernel_image (C := tc K ((w + (2*π - v₁)) / 2)) (d := chi K * 0) hK0 (legal_cw hK hα).1 (live_cw hK) (ordered_rcw hα) (live_rcw hK)
      (turns_mk hK0 hK hα) fun w _ => by have := N36_2Fin.Rad.harm_eq (θ := 0) hK hz w; rwa [N36_2Fin.Rad.tc_eq hz, hz'] at this]
    rw [Measure.map_map measurable_snd hΦ]
    have e : (Prod.snd ∘ fun x : DiskPair => (mk' 0 x.1, rot (-0) (chi K * 0) x.2)) = Prod.snd := by
      funext x; exact rot_zero _ neg_zero (by ring)
    rw [e]
    have hl := pair_law h35 hK hy
    rw [ha] at hl
    rw [← hl.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hl.1]
    rfl
  have a2 : (diskK K 0 (cq K) (tw w v₀ v₁ v₂ K)).map (fun x => hF K y (nf K (2*π - v₁) x.2)) =
      ((diskK K 0 (cq K) (tw w v₀ v₁ v₂ K)).map fun x => nf K (2*π - v₁) x.2).map (hF K y) :=
    (Measure.map_map hh ((meas_rot _ _).comp measurable_snd)).symm
  rw [a2, a1, Measure.map_map hh (N33_1Fin.measurable_diskTargetField K hy)]
  have e : hF K y ∘ diskTargetField K y = id := funext fun g => hF_dtf K hy g
  rw [e, Measure.map_id]

end IGBlueprint.Lib.N49_1Fin
