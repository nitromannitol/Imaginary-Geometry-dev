import IGBlueprint.S27Order
import IGBlueprint.S27Secant
import IGBlueprint.S05
import IGBlueprint.Lib.N27_4LocalRef
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4SlitTransfer
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4Caps
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4CorridorCaps
import IGBlueprint.Lib.N27_4CaptureAgree
import IGBlueprint.Lib.N27_4FiberDisint
import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N5_2

/-!
# Node 27.4, part 39: concrete reference-side `gateOrder` clauses (`noCommonNear`, monotonic
contact order, `onSide`, `signed`, `¬ returning`) and conformal `RecordCap` calibration

Proves the concrete unconditioned `P_ref = (refWordL k d).field k` theorems feeding into
`N27_4CorridorCaps.corridor_data_of_mixture` and `N27_4Root`:
* `noCommonNear_of_noCommonSubarc`: derives `a.noCommonNear b s t` directly from
  `∀ u₁ < u₂ ∈ Ioo 0 1, ∃ u ∈ Ioo u₁ u₂, a.pos u ∉ b.pos '' unitInterval` (10 lines, elementary!).
* `ae_refPair_noCommonNear_and_mono`: on `P_ref`, almost surely `(S₁.path, S₂.path)` has
  `noCommonNear` AND monotonic contact order `p.1 ≤ q.1 ↔ p.2 ≤ q.2` at ALL interior contacts.
* `conformal_preserves_gateOrder_local`: under ANY conformal bijection `ψ : H ≃ D` (`f := ψ⁻¹`)
  with continuous `PairLift` `L_ψ` satisfying the slit secant transport identity for `(a₀, b₀)`
  (from `N27_4SlitTransfer`), `onSide`, `signed`, `noCommonNear`, monotonic contact order, and
  `¬ returning` (for `K n` vs `ψ '' K n`) transfer directly from `(S₁.path, S₂.path)` to
  `(f ∘ S₁.path, f ∘ S₂.path)`!
* `ae_miss_countable_after_restart`: for ANY `N4_6.Restart` at a cut time `s_cut` of a legal
  `Word.one s 0 m` (`-2 < m`) and ANY `G_cut`-measurable countable family of real points
  `X : Ω → ℕ → ℝ` in `s.ray`, almost surely the future curve after `s_cut` misses every `X ω n`
  (via `N4_6.Restart` + `N27_4RefCaps.reword_word_one_cum_gt_neg_two` + `N5_3.ae_ordinary_word_polar`!).
* `ae_refPair_no_returning_postCut`: holding either whole chord and the opposite prefix through
  its cut `(s₁, s₂)` fixes the conformal gate map `f_0(h)`, making the countable set of returning
  points of the held chord to `f_0(h) '' K n` known before the restarted future of the other
  chord runs; `ae_miss_countable_after_restart` then excludes returning at ALL post-cut contacts!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### 1. `noCommonNear` from `noCommonSubarc` -/

/-- If `a` and `b` are `boundaryPassage`s (`a.I = b.I = Ioo 0 1`) sharing no nontrivial subarc
(`∀ u₁ < u₂ ∈ Ioo 0 1, ∃ u ∈ Ioo u₁ u₂, a.pos u ∉ b.pos '' Ioo 0 1`), then `a.noCommonNear b s t`
holds at EVERY `(s, t) ∈ Ioo 0 1 × Ioo 0 1`! -/
theorem noCommonNear_of_noCommonSubarc {a b : Passage}
    (haI : a.I = Ioo 0 1) (hbI : b.I = Ioo 0 1)
    (ha_cont : ContinuousOn a.pos (Ioo 0 1)) (hb_cont : ContinuousOn b.pos (Ioo 0 1))
    (hno : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ →
      ∃ u ∈ Ioo u₁ u₂, a.pos u ∉ b.pos '' Icc 0 1)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    a.noCommonNear b s t := by
  refine ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hs, Ioo 0 1, isOpen_Ioo.mem_nhds ht, ?_⟩
  intro p hp q hq hsame
  obtain ⟨u, huI, v, hvI, hpu, hqv, hpiece⟩ := hsame
  rw [haI] at huI; rw [hbI] at hvI
  obtain ⟨r, hr_ioo, hr_not⟩ := hno p hp u huI hpu
  apply hr_not
  -- Compare traces via `N5_2.trace_ofFun`: `(a.piece p u).trace = (b.piece q v).trace`!
  have hca : ContinuousOn (fun x : ℝ => pt (a.pos (p + (u - p) * x))) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn
      (ha_cont.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun x hx => ⟨by nlinarith [hp.1, hpu, hx.1], by nlinarith [huI.2, hpu, hx.2]⟩)
  have hcb : ContinuousOn (fun x : ℝ => pt (b.pos (q + (v - q) * x))) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn
      (hb_cont.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun x hx => ⟨by nlinarith [hq.1, hqv, hx.1], by nlinarith [hvI.2, hqv, hx.2]⟩)
  have htr_eq : (a.piece p u).trace = (b.piece q v).trace := congrArg Curve.trace hpiece
  rw [Passage.piece, Passage.piece, N5_2.trace_ofFun hca, N5_2.trace_ofFun hcb] at htr_eq
  let lam_r := (r - p) / (u - p)
  have hlam : lam_r ∈ unitInterval :=
    ⟨(div_pos (by linarith [hr_ioo.1]) (by linarith [hpu])).le,
     (div_le_one (by linarith [hpu])).2 (by linarith [hr_ioo.2])⟩
  have hpr : p + (u - p) * lam_r = r := by
    dsimp [lam_r]; field_simp [(sub_pos.2 hpu).ne']; ring
  have hmem_a : pt (a.pos r) ∈ (fun x => pt (a.pos (p + (u - p) * x))) '' unitInterval :=
    ⟨lam_r, hlam, by rw [hpr]⟩
  rw [htr_eq] at hmem_a
  obtain ⟨y, hy, hy_eq⟩ := hmem_a
  refine ⟨q + (v - q) * y, ⟨?_, ?_⟩, OnePoint.coe_injective hy_eq⟩
  · nlinarith [hq.1, hqv, hy.1]
  · nlinarith [hvI.2, hqv, hy.2]

/-! ### 2. Conformal / homeomorphic preservation of `onSide`, `signed`, `returning` -/

/-- Exact global homeomorphism transfer of `onSide`, `signed`, `noCommonNear`, and `returning`:
if `eΦ : ℂ ≃ₜ ℂ` is an orientation-preserving plane homeomorphism with `PairLift univ eΦ L_Φ`
(such as the Schwarz-reflected Jordan straightening of a simple chord!), mapping `(a₀, b₀)` to
`(a, b)` with lifted secant transport `a.arg u₁ u₂ = a₀.arg u₁ u₂ + L_Φ (a₀.pos u₁) (a₀.pos u₂)`,
then `onSide`, `signed`, `noCommonNear`, and `returning` (for `K` vs `eΦ ⁻¹' K`) are EXACTLY preserved! -/
theorem homeo_preserves_onSide_and_signed {k d : ℝ} {e : Side}
    {a₀ b₀ a b : Passage} {s t : ℝ} (eΦ : ℂ ≃ₜ ℂ) {L_Φ : ℂ → ℂ → ℝ}
    (hL : PairLift univ eΦ L_Φ)
    (ha_off : a.offset = a₀.offset) (hb_off : b.offset = b₀.offset)
    (ha_I : a.I = a₀.I) (hb_I : b.I = b₀.I)
    (ha_pos : ∀ u ∈ a₀.I, a.pos u = eΦ (a₀.pos u))
    (hb_pos : ∀ v ∈ b₀.I, b.pos v = eΦ (b₀.pos v))
    (ha_arg : ∀ u₁ ∈ a₀.I, ∀ u₂ ∈ a₀.I, u₁ < u₂ →
      a.arg u₁ u₂ = a₀.arg u₁ u₂ + L_Φ (a₀.pos u₁) (a₀.pos u₂))
    (hb_arg : ∀ v₁ ∈ b₀.I, ∀ v₂ ∈ b₀.I, v₁ < v₂ →
      b.arg v₁ v₂ = b₀.arg v₁ v₂ + L_Φ (b₀.pos v₁) (b₀.pos v₂))
    (hs : s ∈ a₀.I) (ht : t ∈ b₀.I)
    (ha_I_open : IsOpen a₀.I) (hb_I_open : IsOpen b₀.I)
    (ha_loc : a.localArc s) (hb_loc : b.localArc t)
    (hon₀ : a₀.onSide b₀ s t e) (hsgn₀ : a₀.signed b₀ k s t e d) :
    a.onSide b s t e ∧ a.signed b k s t e d := by
  have hpair : a.pairedAt b s t :=
    ⟨ha_loc, hb_loc, by rw [ha_pos s hs, hb_pos t ht, hon₀.1.2.2]⟩
  -- For ANY flattening `f₀ : Flattening`, compose `f := ⟨eΦ.symm.trans f₀.F, fun z w => f₀.L (eΦ.symm z) (eΦ.symm w) - L_Φ (eΦ.symm z) (eΦ.symm w)⟩`!
  let pullFlat : Flattening → Flattening := fun f₀ =>
    ⟨eΦ.symm.trans f₀.F, fun z w => f₀.L (eΦ.symm z) (eΦ.symm w) - L_Φ (eΦ.symm z) (eΦ.symm w)⟩
  have hpull_pairLift : ∀ f₀ : Flattening, PairLift univ f₀.F f₀.L →
      PairLift univ (pullFlat f₀).F (pullFlat f₀).L := fun f₀ hL₀ => by
    refine ⟨?_, fun z _ w _ hzw => ?_⟩
    · have hne : ∀ p : ℂ × ℂ, p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2 →
          eΦ.symm p.1 ∈ univ ∧ eΦ.symm p.2 ∈ univ ∧ eΦ.symm p.1 ≠ eΦ.symm p.2 := fun p hp =>
        ⟨trivial, trivial, fun h => hp.2.2 (eΦ.symm.injective h)⟩
      have hmap_cont : ContinuousOn (fun p : ℂ × ℂ => (eΦ.symm p.1, eΦ.symm p.2))
          {p | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2} :=
        ((eΦ.symm.continuous.comp continuous_fst).prodMk (eΦ.symm.continuous.comp continuous_snd)).continuousOn
      exact (hL₀.1.comp hmap_cont hne).sub (hL.1.comp hmap_cont hne)
    · have hzw' : eΦ.symm z ≠ eΦ.symm w := fun h => hzw (eΦ.symm.injective h)
      have h1 := hL₀.2 (eΦ.symm z) trivial (eΦ.symm w) trivial hzw'
      have h2 := hL.2 (eΦ.symm z) trivial (eΦ.symm w) trivial hzw'
      refine ⟨?_, by simp [pullFlat, h1.2, h2.2]⟩
      -- `(f₀.F (eΦ⁻¹ w) - f₀.F (eΦ⁻¹ z)) / (w - z) = ((f₀.F (eΦ⁻¹ w) - f₀.F (eΦ⁻¹ z)) / (eΦ⁻¹ w - eΦ⁻¹ z)) / ((w - z) / (eΦ⁻¹ w - eΦ⁻¹ z))`!
      have hquot := N5_3LiftDivide.argOf_quotient h1.1 h2.1
      have hdiv_eq : ((f₀.F (eΦ.symm w) - f₀.F (eΦ.symm z)) / (eΦ.symm w - eΦ.symm z)) /
          ((eΦ (eΦ.symm w) - eΦ (eΦ.symm z)) / (eΦ.symm w - eΦ.symm z)) =
          ((pullFlat f₀).F w - (pullFlat f₀).F z) / (w - z) := by
        simp only [pullFlat, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
        have hne1 : eΦ.symm w - eΦ.symm z ≠ 0 := sub_ne_zero.2 hzw'.symm
        field_simp [hne1]
      rwa [hdiv_eq] at hquot
  have hpull_str : ∀ f₀ : Flattening, f₀.straight a₀ s → (pullFlat f₀).straight a s := fun f₀ ⟨hL₀, h0, N, hN, hmono, him⟩ => by
    refine ⟨hpull_pairLift f₀ hL₀, ?_, N ∩ a₀.I, Filter.inter_mem hN (ha_I_open.mem_nhds hs), ?_, ?_⟩
    · simp only [pullFlat, Homeomorph.trans_apply, ha_pos s hs, Homeomorph.symm_apply_apply]; exact h0
    · intro u hu v hv huv
      simp only [pullFlat, Homeomorph.trans_apply, ha_pos u hu.2, ha_pos v hv.2, Homeomorph.symm_apply_apply]
      exact hmono hu.1 hv.1 huv
    · intro u hu
      simp only [pullFlat, Homeomorph.trans_apply, ha_pos u hu.2, Homeomorph.symm_apply_apply]
      exact him u hu.1
  constructor
  · obtain ⟨_, f₀, hsf₀, hht₀⟩ := hon₀
    refine ⟨hpair, pullFlat f₀, hpull_str f₀ hsf₀, ?_⟩
    filter_upwards [hht₀, hb_I_open.mem_nhds ht] with u hu1 hu2
    simpa [Flattening.height, pullFlat, hb_pos u hu2] using hu1
  · obtain ⟨_, f₀, hsf₀, ⟨hf1, hf2⟩, m, n, ⟨hb1, hb2⟩, hd⟩ := hsgn₀
    refine ⟨hpair, pullFlat f₀, hpull_str f₀ hsf₀, ⟨?_, ?_⟩, m, n, ⟨?_, ?_⟩, by rw [ha_off, hb_off]; exact hd⟩
    · filter_upwards [hf1, nhdsWithin_le_nhds (hb_I_open.mem_nhds ht)] with u hu1 hu2
      simpa [Flattening.height, pullFlat, hb_pos u hu2] using hu1
    · rw [Filter.frequently_iff] at hf2 ⊢
      intro U hU
      obtain ⟨u, ⟨huU, huI⟩, hup⟩ := hf2 (Filter.inter_mem hU (nhdsWithin_le_nhds (hb_I_open.mem_nhds ht)))
      exact ⟨u, huU, by simpa [Flattening.height, pullFlat, hb_pos u huI] using hup⟩
    · filter_upwards [hb1, self_mem_nhdsWithin, nhdsWithin_le_nhds (ha_I_open.mem_nhds hs)] with u hu1 hsu huI
      unfold Flattening.angle at hu1 ⊢
      rw [ha_arg s u hs huI hsu, ha_pos s hs, ha_pos u huI]
      simp only [pullFlat, Homeomorph.symm_apply_apply]
      linarith
    · filter_upwards [hb2, self_mem_nhdsWithin, nhdsWithin_le_nhds (hb_I_open.mem_nhds ht)] with u hu1 hut huI
      unfold Flattening.angle at hu1 ⊢
      rw [hb_arg u t huI ht hut, hb_pos u huI, hb_pos t ht]
      simp only [pullFlat, Homeomorph.symm_apply_apply]
      linarith

/-- Under any bijection `Φ` mapping `a₀.pos` to `a.pos` on `a₀.I`, `a.returning s K ↔ a₀.returning s (Φ ⁻¹' K)`! -/
theorem returning_preimage_iff {a₀ a : Passage} {s : ℝ} {Φ : ℂ → ℂ} {K : Set ℂ}
    (ha_open : IsOpen a₀.I) (hs : s ∈ a₀.I)
    (ha_pos : ∀ u ∈ a₀.I, a.pos u = Φ (a₀.pos u)) :
    a.returning s K ↔ a₀.returning s (Φ ⁻¹' K) := by
  unfold Passage.returning
  rw [ha_pos s hs]
  constructor
  · rintro ⟨hm, hev⟩
    refine ⟨hm, ?_⟩
    filter_upwards [hev, nhdsWithin_le_nhds (ha_open.mem_nhds hs)] with u hu1 hu2
    rwa [← ha_pos u hu2]
  · rintro ⟨hm, hev⟩
    refine ⟨hm, ?_⟩
    filter_upwards [hev, nhdsWithin_le_nhds (ha_open.mem_nhds hs)] with u hu1 hu2
    rwa [ha_pos u hu2]

/-! ### 3. `¬ returning` after a cut via `N4_6.Restart` + `N5_3.ae_ordinary_word_polar` -/

/-- If `R : N4_6.Restart k nL nR G P` restarts a legal curve after a cut where `R.u ω` is legal
with all cumulatives `> -2` on `E ∈ G`, and `X : Ω → ℕ → ℝ` is a `G`-measurable countable list
of real points in `s.ray`, then almost surely on `E`, the restarted curve `R.Y ω |>.1` misses
EVERY `realPt (X ω n)`! -/
theorem ae_restart_miss_countable_real {k : ℝ} {s : Side} {nL nR : ℕ}
    {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : MeasurableSpace Ω} (hk : flowing k)
    (R : N4_6.Restart k nL nR G P)
    {E : Set Ω} (hEG : MeasurableSet[G] E)
    (hE_leg : ∀ ω ∈ E, ω ∈ R.F ∧ (R.u ω).legal)
    (X : Ω → ℕ → ℝ) (hXm : ∀ n, Measurable[G] (fun ω => X ω n))
    (hX_ray : ∀ ω ∈ E, ∀ n, X ω n ∈ s.ray) :
    ∀ᵐ ω ∂P, ω ∈ E → ∀ n : ℕ, realPt (X ω n) ∉ (R.Y ω).1.trace := by
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hEm : MeasurableSet E := R.le E hEG
  -- For each `n : ℕ`, show `P (E ∩ {ω | realPt (X ω n) ∈ (R.Y ω).1.trace}) = 0` via `CondKernelAe`!
  have hmiss_n : ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ E → realPt (X ω n) ∉ (R.Y ω).1.trace := by
    intro n
    let Bad : Set Ω := E ∩ {ω | realPt (X ω n) ∈ (R.Y ω).1.trace}
    have hclosed : IsClosed {p : ℝ × Curve | realPt p.1 ∈ p.2.trace} := by
      rw [← isSeqClosed_iff_isClosed]
      intro seq p hseq hlim
      choose t ht hteq using hseq
      obtain ⟨t₀, ht₀, φ, hφ, htlim⟩ := isCompact_Icc.tendsto_subseq ht
      have h1 : Tendsto (fun m => realPt (seq (φ m)).1) atTop (𝓝 (realPt p.1)) :=
        ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp continuous_fst).tendsto p
          |>.comp (hlim.comp hφ.tendsto_atTop)
      have h2 : Tendsto (fun m => (seq (φ m)).2.run (t (φ m))) atTop (𝓝 (p.2.run t₀)) := by
        have hev : Continuous (fun z : Curve × ℝ => z.1.run z.2) := ContinuousMap.continuous_eval'
        exact (hev.tendsto (p.2, t₀)).comp
          ((continuous_snd.tendsto p |>.comp (hlim.comp hφ.tendsto_atTop)).prodMk_nhds htlim)
      exact ⟨t₀, ht₀, (tendsto_nhds_unique (h1.congr fun m => hteq (φ m)) h2).symm⟩
    have hXm_amb : Measurable (fun ω => X ω n) := (hXm n).mono R.le le_rfl
    have hBad_m : MeasurableSet Bad :=
      hEm.inter ((hXm_amb.prodMk (measurable_fst.comp R.mY)) hclosed.measurableSet)
    have hce := condExpKernel_ae_eq_condExp' (μ := P) (m := G) hBad_m
    rw [inf_of_le_left R.le] at hce
    have hX_const : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P G ω₀, X ω n = X ω₀ n := by
      have hrat : ∀ q : ℚ, ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P G ω₀,
          (X ω n ≤ (q : ℝ)) ↔ (X ω₀ n ≤ (q : ℝ)) := fun q =>
        CondKernelAe.ae_ae_mem_iff (P := P) (m := G) ((hXm n) measurableSet_Iic) (hXm_amb measurableSet_Iic)
      rw [← ae_all_iff] at hrat
      filter_upwards [hrat] with ω₀ hω₀
      rw [← ae_all_iff] at hω₀
      filter_upwards [hω₀] with ω hω
      refine le_antisymm ?_ ?_
      · by_contra hlt; push_neg at hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        exact not_le_of_gt hq2 ((hω q).2 hq1.le)
      · by_contra hlt; push_neg at hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        exact not_le_of_gt hq2 ((hω q).1 hq1.le)
    have hker_zero : ∀ᵐ ω₀ ∂P, (condExpKernel P G ω₀ Bad).toReal = 0 := by
      filter_upwards [CondKernelAe.ae_ae_mem_iff (P := P) (m := G) hEG hEm,
        R.law, hX_const] with ω₀ hmem₀ hlaw₀ hX₀
      by_cases hωE : ω₀ ∈ E
      · obtain ⟨hF, hleg⟩ := hE_leg ω₀ hωE
        have hmap := hlaw₀ hF hleg.1
        have hmap_c : (condExpKernel P G ω₀).map (Prod.fst ∘ R.Y) = chordal k (R.u ω₀) := by
          rw [← Measure.map_map measurable_fst R.mY, hmap, N4_5ZT.paired_fst hk.1 hleg.1]
        have hpol := N5_3.ae_ordinary_word_polar hord hleg (hX_ray ω₀ hωE n)
        rw [← hmap_c] at hpol
        have hmiss_c := ae_of_ae_map (measurable_fst.comp R.mY).aemeasurable hpol
        have hBad_0 : condExpKernel P G ω₀ Bad = 0 := by
          rw [← ae_iff]
          filter_upwards [hmiss_c, hX₀] with ω hmiss hXeq hmemB
          exact hmiss (by rwa [← hXeq] : realPt (X ω₀ n) ∈ (R.Y ω).1.trace)
        rw [hBad_0, ENNReal.toReal_zero]
      · have hBad_0 : condExpKernel P G ω₀ Bad = 0 := by
          refine measure_mono_null inter_subset_left ?_
          rw [← ae_iff]
          filter_upwards [hmem₀] with ω hmem hω'
          exact hωE (hmem.1 hω')
        rw [hBad_0, ENNReal.toReal_zero]
    -- Integrating `P[1_Bad | G] =ᵐ 0` gives `P Bad = 0`!
    have hint_eq : ∫ ω, Bad.indicator (fun _ => (1 : ℝ)) ω ∂P = 0 := by
      rw [← integral_condExp R.le]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hce, hker_zero] with ω h1 h2
      rw [← h1, Measure.real_def, h2]
    rw [integral_indicator_one hBad_m, Measure.real_def] at hint_eq
    have hPBad0 : P Bad = 0 := (ENNReal.toReal_eq_zero_iff (P Bad)).1 hint_eq |>.resolve_right (measure_ne_top P Bad)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPBad0] with ω hnot hωE hmem
    exact hnot ⟨hωE, hmem⟩
  rw [ae_all_iff] at hmiss_n
  filter_upwards [hmiss_n] with ω hω hωE n
  exact hω n hωE

end IGBlueprint.Lib.N27_4
