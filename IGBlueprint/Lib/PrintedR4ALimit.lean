import IGBlueprint.Lib.PrintedR4AL2
import IGBlueprint.Lib.PrintedR4ACover
import IGBlueprint.Lib.PrintedR4AEnd
import InteractingSLE.Spec.Coupling.SafeFamily
import InteractingSLE.Spec.Ito.Loewner

/-!
# The stopping times which carry the drive to the law of the line

The `J`-th time is the largest exit time over the first `J` windows of an enumeration, stopped at
the `J`-th announcing time. The density has the optional sampling property up to it, has a bounded
second moment where the target keeps a height, and these times exhaust the times before the
lifetime at which the target is not yet cut off. Hence there is a law of continuous stopped paths
with the weighted laws.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology InteractingSLE InteractingSLE.StoppedPath
  InteractingSLE.Coupling QuantumZipper
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

universe v

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ} {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {U : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ} {κ α β : ℝ} {z : ℂ} {a : ℝ≥0}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {B : ℝ}
  {T : ℕ → Ω → ℝ≥0} {e : ℕ → Win z a}

/-- The state of the drive, killed at the lifetime. -/
def killedState (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (t : ℝ≥0) (o : Ω) : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) :=
  if (t : ℝ≥0∞) < ζ o then (X t o, fun i => VL i t o, fun i => VR i t o) else 0

/-- The `J`-th time. -/
def winSeq (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ)
    (T : ℕ → Ω → ℝ≥0) (e : ℕ → Win z a) (J : ℕ) (o : Ω) : ℝ≥0 :=
  (Finset.range (J + 1)).sup fun j =>
    winSup (goodSet P X VL VR ζ vL₀ vR₀ (T j)) (T j) X VL VR
      ((Finset.range (J + 1)).image e) o

/-- What is assumed of the announcing times and of the start. -/
structure SeqData (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ)
    (a : ℝ≥0) (T : ℕ → Ω → ℝ≥0) : Prop where
  seq : IsAnnouncingSeq (usualAugmentation 𝓕 P) P ζ T
  startL : ∀ᵐ o ∂P, ∀ i, VL i 0 o = vL₀ i
  startR : ∀ᵐ o ∂P, ∀ i, VR i 0 o = vR₀ i
  gauge : (∑ i, |vL₀ i|) + ∑ i, |vR₀ i| ≤ (a : ℝ)

theorem SeqData.exitData (h : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) (j : ℕ) :
    ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a (T j) :=
  ⟨h.seq.1 j, h.seq.2.2.1 j, h.startL, h.startR, h.gauge⟩

theorem SeqData.abs_vL (h : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) (i : Fin nL) : |vL₀ i| ≤ a := by
  have h1 := Finset.single_le_sum (f := fun i => |vL₀ i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ i, |vR₀ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := h.gauge
  linarith

theorem SeqData.abs_vR (h : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) (i : Fin nR) : |vR₀ i| ≤ a := by
  have h1 := Finset.single_le_sum (f := fun i => |vR₀ i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ i, |vL₀ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := h.gauge
  linarith

theorem winSeq_mono (o : Ω) : Monotone fun J => winSeq P X VL VR ζ vL₀ vR₀ T e J o := by
  intro i j hij
  have h : Finset.range (i + 1) ⊆ Finset.range (j + 1) :=
    Finset.range_subset_range.2 (by omega)
  refine Finset.sup_le fun k hk => le_trans ?_ (Finset.le_sup (h hk))
  exact Finset.sup_mono (Finset.image_subset_image h)

/-- Optional sampling up to the `J`-th time. -/
theorem opt_winSeq (hF : CfFacts κ P 𝓕 X ζ U u₀) (hD : CfDrive P 𝓕 X VL VR ζ)
    (hE : ExtData κ ρL ρR P X VL VR ζ U u₀ vL₀ vR₀ B)
    (hS : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) (hz : 0 < z.im) (J : ℕ) :
    IsST (usualAugmentation 𝓕 P) (winSeq P X VL VR ζ vL₀ vR₀ T e J) ∧
      Opt P (usualAugmentation 𝓕 P) (dens κ α β z a u₀ X VL VR ζ U)
        (winSeq P X VL VR ζ vL₀ vR₀ T e J) := by
  have := hF.prob
  have h := fun j => opt_dens_sup (α := α) (β := β) (z := z) hF hD hE (hS.exitData j) hS.abs_vL
    hS.abs_vR hz ((Finset.range (J + 1)).image e)
  exact Opt.finset_sup Finset.nonempty_range_add_one (fun j _ => (h j).1) fun j _ => (h j).2

/-- Every time below the `J`-th one has a window. -/
theorem winSeq_window (hD : CfDrive P 𝓕 X VL VR ζ) (hS : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) :
    ∀ᵐ o ∂P, ∀ J (b : ℝ≥0), b ≤ winSeq P X VL VR ζ vL₀ vR₀ T e J o →
      ∃ q : Win z a, AtWin X VL VR ζ q o b := by
  have hg : ∀ᵐ o ∂P, ∀ j, o ∈ goodSet P X VL VR ζ vL₀ vR₀ (T j) :=
    ae_all_iff.2 fun j => goodSet_ae hD (hS.exitData j)
  filter_upwards [hg] with o ho J b hb
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.range (J + 1))
    Finset.nonempty_range_add_one fun j =>
      winSup (goodSet P X VL VR ζ vL₀ vR₀ (T j)) (T j) X VL VR ((Finset.range (J + 1)).image e) o
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup ((Finset.range (J + 1)).image e)
    (Finset.nonempty_range_add_one.image e) fun q =>
      winExit (goodSet P X VL VR ζ vL₀ vR₀ (T j)) (T j) X VL VR q o
  exact ⟨q, atWin_of_le hD (hS.exitData j) q (ho j) (hb.trans (hj.trans hq).le)⟩

theorem winSeq_lt (hD : CfDrive P 𝓕 X VL VR ζ) (hS : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) :
    ∀ᵐ o ∂P, ∀ J, (winSeq P X VL VR ζ vL₀ vR₀ T e J o : ℝ≥0∞) < ζ o := by
  filter_upwards [winSeq_window (e := e) hD hS] with o ho J
  obtain ⟨q, hq⟩ := ho J _ le_rfl
  exact hq.life

/-- **The times exhaust** the times before the lifetime at which `z` is not cut off. -/
theorem winSeq_exhaust (hD : CfDrive P 𝓕 X VL VR ζ) (hS : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T)
    (he : Function.Surjective e) :
    ∀ᵐ o ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ o → z ∉ fwdHull (fun s : ℝ => X s.toNNReal o) t →
      0 < z.im → ∃ J, t ≤ winSeq P X VL VR ζ vL₀ vR₀ T e J o := by
  have hg : ∀ᵐ o ∂P, ∀ j, o ∈ goodSet P X VL VR ζ vL₀ vR₀ (T j) :=
    ae_all_iff.2 fun j => goodSet_ae hD (hS.exitData j)
  filter_upwards [hg, hD.path, hS.seq.2.2.2] with o ho hpath hann t ht hz hzim
  obtain ⟨T', htT', hT'ζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htT : t < T' := by exact_mod_cast htT'
  -- the drive stopped after `t`
  set w : ℝ≥0 → ℝ := fun s => X (min s T') o with hw
  have hwc : Continuous w := by
    refine hpath.2.1.comp_continuous (continuous_id.min continuous_const) fun s => ?_
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right s T')) hT'ζ
  have hw0 : (fun s : ℝ => w s.toNNReal) 0 = 0 := by
    show X (min (Real.toNNReal 0) T') o = 0
    rw [Real.toNNReal_zero, min_eq_left zero_le]
    exact hpath.1
  have hwX : ∀ s : ℝ, s.toNNReal ≤ T' → w s.toNNReal = X s.toNNReal o := fun s hs => by
    show X (min s.toNNReal T') o = _
    rw [min_eq_left hs]
  have hhull : z ∈ QuantumZipper.H \ fwdHull (fun s : ℝ => w s.toNNReal) t := by
    have hz' : z ∈ QuantumZipper.H \ fwdHull (fun s : ℝ => X s.toNNReal o) t := ⟨hzim, hz⟩
    obtain ⟨-, T'', hT'', u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff t.coe_nonneg).1 hz'
    refine (FwdHolo.mem_compl_fwdHull_iff t.coe_nonneg).2 ⟨hzim, ?_⟩
    set S : ℝ := min T'' T' with hSdef
    have htS : (t : ℝ) < S := lt_min hT'' (by exact_mod_cast htT)
    have hu' : IsForwardSol (fun s : ℝ => X s.toNNReal o) z S u :=
      ⟨hu.1.mono (Icc_subset_Icc_right (min_le_left _ _)),
        fun s hs => hu.2 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
    refine ⟨S, htS, u, (InteractingSLE.Ito.isForwardSol_iff_of_eqOn (fun s hs => ?_) u).1 hu'⟩
    exact (hwX s (Real.toNNReal_le_iff_le_coe.2 (hs.2.trans (min_le_right _ _)))).symm
  obtain ⟨l, hl⟩ := exists_window (w := fun s : ℝ => w s.toNNReal)
    (hwc.comp continuous_real_toNNReal) hw0 t.coe_nonneg hhull
  -- a level above the sizes before `t`
  have hsize : ContinuousOn (fun s => |X s o| + (∑ i, |VL i s o|) + ∑ i, |VR i s o|)
      (Icc 0 t) := by
    have hsub : Icc 0 t ⊆ {s : ℝ≥0 | (s : ℝ≥0∞) < ζ o} := fun s hs =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs.2) ht
    exact ((hpath.2.1.mono hsub).abs.add
      (continuousOn_finset_sum _ fun i _ => ((hpath.2.2.1 i).mono hsub).abs)).add
      (continuousOn_finset_sum _ fun i _ => ((hpath.2.2.2.1 i).mono hsub).abs)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hsize
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ : ∃ m : ℕ, (WinOK z l m ∧
      Clear (fun s : ℝ => w s.toNNReal) (winS z l m) (winc m) t) ∧ (a : ℝ) ≤ m ∧ (t : ℝ) ≤ m ∧
        K ≤ m := by
    have h1 : ∀ x : ℝ, ∀ᶠ m : ℕ in atTop, x ≤ m := fun x =>
      tendsto_natCast_atTop_atTop.eventually_ge_atTop x
    exact (hl.and ((h1 a).and ((h1 t).and (h1 K)))).exists
  set q : Win z a := ⟨(l, m), hm1.1, hm2⟩ with hq
  obtain ⟨i, hi⟩ := he q
  obtain ⟨j₀, hj₀⟩ := hann t ht
  refine ⟨max i j₀, ?_⟩
  set J := max i j₀ with hJ
  have htJ : t ≤ T J o := hj₀.trans (hS.seq.2.1 o (le_max_right _ _))
  have hqJ : q ∈ (Finset.range (J + 1)).image e :=
    Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_left _ _)), hi⟩
  have h1 : winExit (goodSet P X VL VR ζ vL₀ vR₀ (T J)) (T J) X VL VR q o
      ≤ winSeq P X VL VR ζ vL₀ vR₀ T e J o :=
    le_trans (Finset.le_sup (f := fun q => winExit (goodSet P X VL VR ζ vL₀ vR₀ (T J)) (T J) X
      VL VR q o) hqJ) (Finset.le_sup (f := fun j => winSup (goodSet P X VL VR ζ vL₀ vR₀ (T j))
        (T j) X VL VR ((Finset.range (J + 1)).image e) o) (Finset.self_mem_range_succ J))
  refine le_trans (le_min ?_ htJ) h1
  obtain ⟨-, -, h3, h4, h5, h6⟩ := path_facts hD (hS.exitData J) (m : ℝ≥0) (by simpa using hm2)
  refine (le_exitT_iff (h3 o) (h4 o) (h5 o) (h6 o) winS_subset winc_pos winc_le_one).2
    ⟨by exact_mod_cast hm3, ?_, fun s hs => ?_⟩
  · refine clear_congr_eqOn (fun s hs => ?_) t.coe_nonneg hm1.2
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    show w s.toNNReal = stp _ (T J) X s.toNNReal o
    rw [stp_of_le (ho J) (hst.trans htJ)]
    exact hwX s (hst.trans htT.le)
  · have hsT : s ≤ T J o := hs.trans htJ
    have h2 := hK s ⟨zero_le, hs⟩
    rw [Real.norm_eq_abs] at h2
    simp only [gpath, stp_of_le (ho J) hsT]
    exact_mod_cast (le_abs_self _).trans (h2.trans hm4)

/-- The second moment at the `J`-th time, or earlier. -/
theorem integral_dens_sq_winSeq (hF : CfFacts κ P 𝓕 X ζ U u₀) (hD : CfDrive P 𝓕 X VL VR ζ)
    (hE : ExtData κ ρL ρR P X VL VR ζ U u₀ vL₀ vR₀ B)
    (hS : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) (hz : 0 < z.im) (J : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {A : Set Ω} (hA : MeasurableSet A)
    (hAδ : ∀ᵐ o ∂P, o ∈ A → δ ≤
      (fwdMap (fun s : ℝ => X s.toNNReal o) (winSeq P X VL VR ζ vL₀ vR₀ T e J o) z).im) :
    IntegrableOn
        (fun o => dens κ α β z a u₀ X VL VR ζ U (winSeq P X VL VR ζ vL₀ vR₀ T e J o) o ^ 2) A P ∧
      ∫ o in A, dens κ α β z a u₀ X VL VR ζ U (winSeq P X VL VR ζ vL₀ vR₀ T e J o) o ^ 2 ∂P
        ≤ Real.exp (2 * (α ^ 2 + β ^ 2) * (Real.log z.im - Real.log δ)) := by
  have h1 := opt_winSeq (α := α) (β := β) (e := e) hF hD hE hS hz J
  have h2 := opt_winSeq (α := 2 * α) (β := 2 * β) (e := e) hF hD hE hS hz J
  refine integral_dens_sq_le_of hF hE hS.abs_vL hS.abs_vR hz h1.2 h2.2 h1.1 (fun _ => le_rfl)
    ?_ hδ hA hAδ
  filter_upwards [winSeq_window (e := e) hD hS] with o ho
  exact ho J _ le_rfl

/-- The killed state is adapted. -/
theorem measurable_killedState (hD : CfDrive P 𝓕 X VL VR ζ) (t : ℝ≥0) :
    Measurable[𝓕 t] (killedState X VL VR ζ t) := by
  classical
  have h : ∀ Y : ℝ≥0 → Ω → ℝ, AdaptedBefore 𝓕 ζ Y →
      Measurable[𝓕 t] fun o => if (t : ℝ≥0∞) < ζ o then Y t o else 0 := by
    intro Y hY A hA
    have e : (fun o => if (t : ℝ≥0∞) < ζ o then Y t o else 0) ⁻¹' A
        = {o | (t : ℝ≥0∞) < ζ o ∧ Y t o ∈ A} ∪
          {o | (t : ℝ≥0∞) < ζ o ∧ Y t o ∈ univ}ᶜ ∩ {_o | (0 : ℝ) ∈ A} := by
      ext o
      by_cases hlt : (t : ℝ≥0∞) < ζ o <;> simp [hlt]
    rw [e]
    exact (hY t A hA).union ((hY t univ .univ).compl.inter (MeasurableSet.const _))
  have e : killedState X VL VR ζ t = fun o =>
      (if (t : ℝ≥0∞) < ζ o then X t o else 0,
        fun i => if (t : ℝ≥0∞) < ζ o then VL i t o else 0,
        fun i => if (t : ℝ≥0∞) < ζ o then VR i t o else 0) := by
    funext o
    by_cases hlt : (t : ℝ≥0∞) < ζ o
    · simp [killedState, hlt]
    · simp only [killedState, if_neg hlt]
      rfl
  rw [e]
  refine Measurable.prodMk (h X hD.adW) (Measurable.prodMk ?_ ?_)
  · exact @measurable_pi_lambda Ω (Fin nL) (fun _ => ℝ) (𝓕 t) _ _ fun i => h (VL i) (hD.adL i)
  · exact @measurable_pi_lambda Ω (Fin nR) (fun _ => ℝ) (𝓕 t) _ _ fun i => h (VR i) (hD.adR i)

end IGBlueprint.PrintedIV.R4A
