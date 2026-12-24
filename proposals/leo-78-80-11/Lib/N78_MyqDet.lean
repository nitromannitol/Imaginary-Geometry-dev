import IGBlueprint.Lib.N78_MxwStp
import IGBlueprint.Lib.N11_4GateFin
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N7_4FinYCI
import IGBlueprint.Lib.N62_6FinQCPol
import IGBlueprint.Lib.N79_1PrefixLine
import IGBlueprint.Lib.N78_MuaAsm
import IGBlueprint.Lib.N78_MuaSidC
import IGBlueprint.Lib.N64_5FinHal
import IGBlueprint.Lib.N42_1FinSkel
import InteractingSLE.Spec.Sec2.MartingaleLaurent
import InteractingSLE.Spec.Sec7.Aux29CorSide

/-!
# Node 78.1, `HeadStep`, 2: the chart, the argument and the word after a stop, for one stage

`log_lim`: the argument of the derivative of the Loewner map tends to `0` at infinity. So `headArg` is the argument of the inverse map (`arg_spec`, `arg_eq`), the field in the
frame of the head is the active field of the stage (`frame_eq`), and `head_ok` gives all clauses of `HeadOK` at a cut before the lifetime with the tip in the open half plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myq
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mxw IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N7_4.ZipConj (LiveStage)
open QuantumZipper (fwdMapInv fwdHull logDerivFwd)

attribute [-instance] IGBlueprint.curveTopology

/-! ### The argument at infinity -/

theorem log_lim {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (t : ℝ≥0) :
    Tendsto (fun z => -N37_3.logTerm W t z) (cocompact ℂ ⊓ 𝓟 H) (𝓝 0) := by
  have ht : (0 : ℝ) ≤ t := t.coe_nonneg
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hW.continuousOn (s := Icc 0 (t : ℝ)))
  have hK' : ∀ r ∈ Icc (0 : ℝ) t, |W r| ≤ K := fun r hr => by simpa [Real.norm_eq_abs] using hK r hr
  set D := 24 * K + 8 * Real.sqrt t with hD
  have hF := InteractingSLE.Sec7.Aux29Cor.tendsto_fwdMapInv_cobounded hW hW0 t
  rw [← Metric.cobounded_eq_cocompact]
  have hn : Tendsto (fun z => ‖fwdMapInv W t z‖) (Bornology.cobounded ℂ ⊓ 𝓟 H) atTop :=
    tendsto_norm_cobounded_atTop.comp (hF.mono_right inf_le_left)
  have h2 : Tendsto (fun r : ℝ => 2 * t / r ^ 2 + 24 * D * t / r ^ 3) atTop (𝓝 0) := by
    have a1 : Tendsto (fun r : ℝ => 2 * (t : ℝ) / r ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have a2 : Tendsto (fun r : ℝ => 24 * D * (t : ℝ) / r ^ 3) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop three_ne_zero)
    simpa using a1.add a2
  refine squeeze_zero_norm' ?_ (h2.comp hn)
  have h3 : ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 H, z ∈ H := mem_inf_of_right (mem_principal_self _)
  filter_upwards [hn.eventually_ge_atTop (2 * D), h3] with z hz hzH
  have hm := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hzH
  have h4 := InteractingSLE.MartChar.norm_logDerivFwd_add_le hW hW0 ht hK' hm hz
  set u := fwdMapInv W t z with hu
  have h5 : ‖(2 * (t : ℂ) / u ^ 2 : ℂ)‖ = 2 * t / ‖u‖ ^ 2 := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg ht]
  have h6 : ‖logDerivFwd W t u‖ ≤ 2 * t / ‖u‖ ^ 2 + 24 * D * t / ‖u‖ ^ 3 := by
    have := norm_sub_le (logDerivFwd W t u + 2 * t / u ^ 2) (2 * t / u ^ 2)
    rw [add_sub_cancel_right] at this
    linarith [h5.le]
  show ‖-(logDerivFwd W t u).im‖ ≤ _
  rw [norm_neg, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans h6

instance far_neBot : (cocompact ℂ ⊓ 𝓟 H).NeBot := IGBlueprint.E3.Piece.neBot_inf

/-- Two arguments of one derivative which tend to `0` at infinity are equal. -/
theorem lift_uniq {f : ℂ → ℂ} {a b : ℂ → ℝ} (ha : Lift H f a) (hb : Lift H f b) (la : Tendsto a (cocompact ℂ ⊓ 𝓟 H) (𝓝 0))
    (lb : Tendsto b (cocompact ℂ ⊓ 𝓟 H) (𝓝 0)) : EqOn a b H := by
  obtain ⟨k, hk⟩ := N78_Mua.lift_sub_const ha hb
  have h3 : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 H, z ∈ H := mem_inf_of_right (mem_principal_self _)
  have h1 : Tendsto (fun z => b z - a z) (cocompact ℂ ⊓ 𝓟 H) (𝓝 ((k : ℝ) * (2 * π))) :=
    tendsto_const_nhds.congr' (h3.mono fun z hz => by simp only [hk z hz]; ring)
  have h2 := tendsto_nhds_unique h1 (by simpa using lb.sub la)
  intro z hz
  rw [hk z hz, h2, add_zero]

/-- `headArg` is the argument which tends to `0` at infinity, if there is one. -/
theorem arg_spec {S : Stop} {y : Curve} {a : ℂ → ℝ} (ha : Lift H (localCoord (headChart S y)) a) (la : Tendsto a (cocompact ℂ ⊓ 𝓟 H) (𝓝 0)) :
    Lift H (localCoord (headChart S y)) (headArg S y) ∧ EqOn (headArg S y) a H := by
  have h := Classical.epsilon_spec (p := fun a => Lift H (localCoord (headChart S y)) a ∧ Tendsto a (cocompact ℂ ⊓ 𝓟 H) (𝓝 0)) ⟨a, ha, la⟩
  exact ⟨h.1, lift_uniq h.1 ha h.2 la⟩

/-! ### The component -/

theorem comp_flat {y : Curve} {U : Set Sph} (hU : IsComp (half \ y.trace) U) :
    ∃ z₀ ∈ H \ y.finiteTrace, U = pt '' connectedComponentIn (H \ y.finiteTrace) z₀ := by
  obtain ⟨z, ⟨⟨z₀, h0, rfl⟩, h1⟩, rfl⟩ := hU
  have hz : z₀ ∈ H \ y.finiteTrace := ⟨h0, h1⟩
  have e : pt '' (H \ y.finiteTrace) = half \ y.trace := by
    ext x
    constructor
    · rintro ⟨u, ⟨hu, hv⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, hv⟩
    · rintro ⟨⟨u, hu, rfl⟩, hv⟩
      exact ⟨u, ⟨hu, hv⟩, rfl⟩
  exact ⟨z₀, hz, by rw [N62_6Fin.QC.comp_pt hz, e]⟩

/-! ### The head of a stage -/

/-- A cut of a good stage at a time before the lifetime. -/
structure Cut (w : Word) (a : Stage) (t : ℝ≥0) : Prop where
  fac : Facts w a
  reg : N42_1Fin.Reg w a
  rat : N11_4Gate.Rat w a
  gst : a ∈ N10_6Fin.GSt
  pos : 0 < t
  lt : (t : ℝ≥0∞) < a.life
  tip : a.η t ∈ H

namespace Cut
variable {w : Word} {a : Stage} {t : ℝ≥0}

theorem live (h : Cut w a t) : LiveStage a t := ⟨h.fac.gen, h.fac.frozen.1, h.fac.zero, h.pos, h.lt.le⟩

theorem word (h : Cut w a t) : a.reword w t = segWord w (a.segment t) := (N11_4Gate.cut_reads h.fac h.rat h.pos h.lt).1

theorem chart (h : Cut w a t) : EqOn (segChart (a.segment t)) (a.zipChart t) (closure half) := (N11_4Gate.cut_reads h.fac h.rat h.pos h.lt).2

theorem loc (h : Cut w a t) : EqOn (localCoord (segChart (a.segment t))) (a.unzip t) H := fun z hz => by
  rw [← h.live.zip_loc hz]
  exact congrArg value (h.chart (subset_closure ⟨z, hz, rfl⟩))

theorem lift (h : Cut w a t) : Lift H (localCoord (segChart (a.segment t))) fun z => -N37_3.logTerm a.toDrive.realDriver t z :=
  N6_4Fin.lift_congr h.live.unzip_lift h.loc

theorem arg (h : Cut w a t) (S : PrefixStop) : Lift H (localCoord (segChart (a.segment t))) (headArg (some S) (a.segment t)) ∧
    EqOn (headArg (some S) (a.segment t)) (fun z => -N37_3.logTerm a.toDrive.realDriver t z) H :=
  arg_spec (S := some S) h.lift (log_lim h.live.driver_cont h.live.driver_zero t)

/-- **The field in the frame of the head is the active field.** -/
theorem frame (h : Cut w a t) (S : PrefixStop) (q : ℝ) (g : HField) :
    inFrame q (headChart (some S) (a.segment t)) (headArg (some S) (a.segment t)) g = a.active q g t := by
  refine N42_1Fin.pullAdd_congr h.loc (fun z hz => ?_) g
  show -chi q * headArg (some S) (a.segment t) z = _
  rw [(h.arg S).2 hz]
  show -chi q * -(logDerivFwd _ _ _).im = chi q * (logDerivFwd _ _ _).im
  rw [neg_mul_neg]
  rfl

theorem finish (h : Cut w a t) : (a.segment t).finish = pt (a.η t) := by
  obtain ⟨d, hd⟩ := (N8_2Fin.Pre.of_facts h.fac).exists_cuts h.pos h.lt
  rw [hd.tip, h.live.closed.2.2.2.1]

/-- **All clauses of `HeadOK`.** -/
theorem ok (h : Cut w a t) (S : PrefixStop) (hpre : (a.segment t).Prefix a.path) (hr : (a.reword w t).ready) (hc : ∀ s, (a.reword w t).cum s 0 = 0) :
    HeadOK w (a.segment t) (headChart (some S) (a.segment t)) (headArg (some S) (a.segment t)) (headWord (some S) w (a.segment t)) := by
  obtain ⟨c, hcG, -, hseg, -, -⟩ := N11_4Gate.exists_word_stage h.fac h.rat h.lt
  obtain ⟨U, hU, hch⟩ := segChart_chord hcG h.pos
  rw [hseg] at hU hch
  obtain ⟨d, hd⟩ := (N8_2Fin.Pre.of_facts h.fac).exists_cuts h.pos h.lt
  have hf := h.finish
  have hl : 0 < a.life := bot_le.trans_lt h.lt
  have hhalf : (a.segment t).finish ∈ half := by rw [hf]; exact ⟨_, h.tip, rfl⟩
  have hw : headWord (some S) w (a.segment t) = a.reword w t := h.word.symm
  obtain ⟨z₀, hz₀, eU⟩ := comp_flat hU
  refine ⟨Or.inl ⟨?_, hhalf⟩, hd.seg.2, hd.seg.1, hw ▸ hr, fun s => ?_, hch.2.1, hch.2.2, ⟨z₀, hz₀, eU ▸ hch.1⟩, (h.arg S).1⟩
  · obtain ⟨θ, hθ, e⟩ := hpre
    rw [← e]
    refine N79_1PrefixLine.simple_part (N7_4Fin.facts_simple h.fac h.reg hl) ⟨le_rfl, zero_le_one⟩ hθ (hθ.1.lt_of_ne fun h0 => ?_)
    rw [← h0] at e
    have h1 : (a.segment t).finish = a.path.start := by rw [← e, N7_3Fin.part_same]; exact N7_3Base.curve_const_run _ _
    rw [h1, (N8_2Fin.cont_path h.fac.gen).2] at hhalf
    exact N64_5Fin.zero_not_half hhalf
  · rw [hw, hc s, ite_eq_right]
    intro h0
    rw [h0] at hhalf
    exact N64_5Fin.zero_not_half hhalf

/-- **The rest of the path in the chart of the head.** -/
theorem rest (h : Cut w a t) : (a.liftedFuture t).start = pt 0 ∧ (a.liftedFuture t).trace ⊆ closure half ∧
    (a.liftedFuture t).map (segChart (a.segment t)) = a.path.after (a.segment t) := by
  obtain ⟨d, hd⟩ := (N8_2Fin.Pre.of_facts h.fac).exists_cuts h.pos h.lt
  obtain ⟨h1, h2⟩ := N11_4Gate.tail_cut h.fac h.gst h.pos h.lt
  rw [N8_2Fin.rpath_cuts h.fac hd] at h1 h2
  have h3 := Classical.epsilon_spec (p := fun c : Curve => c.start = pt 0 ∧ c.trace ⊆ closure half ∧ c.map (a.zipChart t) = a.future t) ⟨d.path, hd.tail.2, h2, h1.symm⟩
  refine ⟨h3.1, h3.2.1, ?_⟩
  refine Eq.trans ?_ h3.2.2
  exact map_congr_half h.chart h3.2.1

end Cut

end IGBlueprint.Lib.N78_Myq
