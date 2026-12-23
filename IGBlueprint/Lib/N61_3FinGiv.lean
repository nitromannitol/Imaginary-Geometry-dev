import IGBlueprint.Lib.N61_3FinShp
import IGBlueprint.Lib.N61_2FinMar

/-!
# Node 61.3, `KernStep`: the rest of the path given the past

`given_past`: given the radial path up to `t`, the rest of the path and its field have the law of the disk kernel at the word `bw a t p` of the
cut. `wd_past`: if the gaps of this word are in `(0, 2π)`, it is a word `Wd` with the first and the last mark as its ends.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N35_2Fin (Cls Good ae_good exists_cls)
open IGBlueprint.Lib.N61_2Fin (Pst recd measurable_recd recd_past)
open IGBlueprint.Lib.N49_2Fin (rK)

variable {K : ℝ} {w : Word} {u : ℂ} {a : CircleWord} {t : ℝ≥0} {p : Pst}

/-- The past as a radial path. -/
def rd (p : Pst) : Radial := ⟨p.1, p.2.1, p.2.2⟩
/-- The word of the cut. -/
def bw (a : CircleWord) (t : ℝ≥0) (p : Pst) : CircleWord := (recd a t p).2.2
/-- The gap of the mark `i`. -/
def gp (t : ℝ≥0) (p : Pst) (i : ℕ) : ℝ := p.2.1 i t - p.1 t
/-- The pasts at which all gaps are in `(0, 2π)`. -/
def Clr (a : CircleWord) (t : ℝ≥0) : Set Pst := {p | ∀ i < a.data.length, gp t p i ∈ Ioo 0 (2 * π)}

/-- What is used of almost every past. -/
structure Gp (a : CircleWord) (t : ℝ≥0) (p : Pst) : Prop where
  eq : bw a t p = (rd p).atCut a t
  cls : ∃ ε > 0, Cls a ε ((rd p).atCut a t)

theorem meas_bw (a : CircleWord) (t : ℝ≥0) : Measurable (bw a t) := measurable_snd.comp (measurable_snd.comp (measurable_recd a t))

theorem meas_gp (t : ℝ≥0) (i : ℕ) : Measurable fun p : Pst => gp t p i :=
  ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_snd.fst)).sub ((measurable_pi_apply t).comp measurable_fst)

theorem meas_drv (t : ℝ≥0) : Measurable fun p : Pst => p.1 t := (measurable_pi_apply t).comp measurable_fst

theorem meas_clr (a : CircleWord) (t : ℝ≥0) : MeasurableSet (Clr a t) := by
  have e : Clr a t = ⋂ i : ℕ, ⋂ _ : i < a.data.length, {p : Pst | gp t p i ∈ Ioo 0 (2 * π)} := by ext p; simp [Clr]
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (meas_gp t i) measurableSet_Ioo

theorem gp_past (r : Radial) (t : ℝ≥0) (i : ℕ) : gp t (r.past t) i = r.V i t - r.W t := by
  show r.V i (min t t) - r.W (min t t) = _
  rw [min_self]

theorem drv_past (r : Radial) (t : ℝ≥0) : (r.past t).1 t = r.W t := by show r.W (min t t) = _; rw [min_self]

theorem cut_past (r : Radial) (a : CircleWord) (t : ℝ≥0) : (rd (r.past t)).atCut a t = r.atCut a t := by
  show (⟨r.W (min t t), List.ofFn fun i : a.Idx => (r.V i.val (min t t), a.ρ i, a.turns i)⟩ : CircleWord) = _
  rw [min_self]; rfl

/-- **The word of the cut.** -/
theorem wd_past (hoff : ∀ i, a.offset i = 0) (htot : a.total = K - 6) (hn : a.data ≠ []) (hG : Gp a t p) (hC : p ∈ Clr a t) :
    Wd K (bw a t p) ∧ (bw a t p).w = p.1 t ∧ Ends (bw a t p) (gp t p 0) (gp t p (a.data.length - 1)) ∧
      (∀ i, ∃ j < a.data.length, (bw a t p).gap i = gp t p j) := by
  obtain ⟨ε, hε, hc⟩ := hG.cls
  have hpos := List.length_pos_of_ne_nil hn
  rw [hG.eq]
  have hgap : ∀ i : a.Idx, (rd p).gap a i t = gp t p i.val := fun i => by
    show p.2.1 i.val t + a.offset i - p.1 t = _
    rw [hoff, add_zero]; rfl
  have hg : ∀ i, ∃ j : a.Idx, ((rd p).atCut a t).gap i = gp t p j.val ∧ i = N21_1Pair.cutLabel (rd p) a t j := fun i => by
    obtain ⟨j, rfl⟩ := (N21_1Pair.cutLabel (rd p) a t).surjective i
    exact ⟨j, by rw [N21_1Pair.cutLabel_gap, hgap], rfl⟩
  have hg' : ∀ j : a.Idx, ∃ i, ((rd p).atCut a t).gap i = gp t p j.val ∧ i.val = j.val := fun j =>
    ⟨N21_1Pair.cutLabel (rd p) a t j, by rw [N21_1Pair.cutLabel_gap, hgap], N21_1Pair.cutLabel_val _ _ _ _⟩
  have hmono := hc.ord.1
  have hleg := N24_2Fin.legal_of_cls hε hc
  refine ⟨⟨N51_1Fin.cut_offs hc hoff, fun i => ?_, by rw [hc.sib.total_eq, htot], exists_cls hleg⟩, rfl, ⟨?_, ?_, fun i => ?_⟩, fun i => ?_⟩
  · obtain ⟨j, h1, -⟩ := hg i; rw [h1]; exact hC _ j.2
  · obtain ⟨i, h1, -⟩ := hg' ⟨0, hpos⟩; exact ⟨i, h1⟩
  · obtain ⟨i, h1, -⟩ := hg' ⟨a.data.length - 1, by omega⟩; exact ⟨i, h1⟩
  · obtain ⟨i₀, h1, h2⟩ := hg' ⟨0, hpos⟩
    obtain ⟨j₀, h3, h4⟩ := hg' ⟨a.data.length - 1, by omega⟩
    have hi : i.val < a.data.length := i.2.trans_eq (N33_1Fin.cut_len (rd p) a t)
    constructor
    · rw [← h1]; exact hmono (Fin.le_def.2 (by rw [h2]; exact Nat.zero_le _))
    · rw [← h3]; exact hmono (Fin.le_def.2 (by rw [h4]; show i.val ≤ a.data.length - 1; omega))
  · obtain ⟨j, h1, -⟩ := hg i; exact ⟨j.val, j.2, h1⟩

/-- The rest of the path and its field. -/
def rst (K : ℝ) (w : Word) (u : ℂ) (t : ℝ≥0) (g : HField) : DiskPair :=
  ((radialTarget K w u g).rest t, (radialTarget K w u g).rechart 0 (chi K) 0 t (diskTargetField K u g))

/-- **The law of the rest given the past.** -/
theorem given_past (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : ℝ≥0) :
    Given (w.field K) (fun g => (radialTarget K w u g).past t) (rst K w u t) (fun p => diskK K 0 (rK K) (bw (w.circular K u) t p)) ∧
      ∀ᵐ g ∂w.field K, Gp (w.circular K u) t ((radialTarget K w u g).past t) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hleg, htot, hstr⟩ := N35_3.circular35 K w hK.1 hw u hu
  obtain ⟨hm, hL⟩ := N51_1Fin.Tre.law_rad h35 hK hw hu
  obtain ⟨ε, hε, hc⟩ := exists_cls hleg
  set a := w.circular K u with ha
  have hgd := ae_good (μ := 0) hK0 hε hc
  have hgd' := ae_of_ae_map hm (hL ▸ hgd)
  refine ⟨?_, hgd'.mono fun g hg => ⟨?_, ε, hε, ?_⟩⟩
  · obtain ⟨M, hM⟩ := N35_2Fin.exists_data (N35_2Fin.diskK_spec K 0 (rK K) hK0) hleg.1 (by
      rw [zero_div]; exact hgd.mono fun r hr => hr.1.life)
    have hG := hM.given (fun _ => t) (N21_2Fin.recordStop_const t)
    rw [hstr] at hG
    obtain ⟨a1, a2⟩ := N51_1Fin.pr_law h35 hK hw hu
    have hC : w.diskConstant K u = rK K := by rw [N51_1Fin.const_val hK0 hw.1.1 hu]; unfold rK; ring
    rw [hC] at a2
    rw [← a2] at hG
    have h1 := N73_1Fin.given_pull a1 hG
    have hrec : ((fun x : DiskPair => x.1.record a t) ∘ N51_1Fin.pr K w u) =ᵐ[w.field K] fun g => recd a t ((radialTarget K w u g).past t) := by
      filter_upwards [hgd'] with g hg
      exact (recd_past ⟨hg.1.contW, hg.1.contV⟩ a t).symm
    obtain ⟨k1, k2, k3, k4, k5⟩ := N27_1Fin.given_congr h1 hrec
    have hψ := measurable_recd a t
    have hpm : AEMeasurable (fun g => (radialTarget K w u g).past t) (w.field K) := measurable_snd.fst.comp_aemeasurable k1
    have hmap : (w.field K).map (fun g => recd a t ((radialTarget K w u g).past t)) =
        ((w.field K).map fun g => (radialTarget K w u g).past t).map (recd a t) :=
      (AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable hpm).symm
    rw [hmap] at k3 k4
    exact ⟨hpm, k2, k3.comp_measurable hψ, ae_of_ae_map hψ.aemeasurable k4, fun A B hA hB => k5 {z | z.2.1 ∈ A} B (measurable_snd.fst hA) hB⟩
  · show (recd a t ((radialTarget K w u g).past t)).2.2 = _
    rw [recd_past ⟨hg.1.contW, hg.1.contV⟩, cut_past]; rfl
  · rw [cut_past]; exact hg.1.cut t

end IGBlueprint.Lib.N61_3Fin
