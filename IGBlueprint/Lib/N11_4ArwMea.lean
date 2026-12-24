import IGBlueprint.Lib.N11_4ArwRoot
import IGBlueprint.Lib.N11_4ArwNrm
import IGBlueprint.Lib.N11_4ArwLst
import IGBlueprint.Lib.N11_4ArvMeas

/-!
# Node 11.4, the arrival at `redraw` and `walk s`: the charts are a measurable function of the key (`MeasStepG`)

As `N11_4ArvMeas`. The chart is given by its values at `0` and at the pole and by the inner point (`N11_4ArwBor`, `N11_4ArwNrm`);
its marks are the last points over the slit and the far levels (`N11_4ArwLst`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arw

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit)

variable {J : Junction} {Z : Set Sph} {r : Side → ℝ} {k : Key} {U : Set Sph} {a a' : ChordData} {b ℓ m : Side → ℝ}

theorem countable_side : Countable Side := by
  have := finite_side
  infer_instance

theorem measurableSet_shore_meets (J : Junction) (t : Side) {V : Set Sph} (hV : IsOpen V) :
    MeasurableSet {k : Key | (shoreOf J k t ∩ V).Nonempty} := by
  unfold shoreOf
  split_ifs
  · exact MeasurableSet.const _
  · have e : {k : Key | (bar J k t ∩ V).Nonempty} =
        (fun k : Key => k.1 t) ⁻¹' {c : Curve | (c.trace ∩ N11_4Rdg.shiftH J ⁻¹' V).Nonempty} := by
      ext k
      show (N11_4Rdg.shiftH J '' (k.1 t).trace ∩ V).Nonempty ↔ ((k.1 t).trace ∩ N11_4Rdg.shiftH J ⁻¹' V).Nonempty
      rw [← image_inter_preimage, image_nonempty]
    rw [e]
    exact (measurableSet_trace_meets (hV.preimage (N11_4Rdg.shiftH J).continuous)).preimage
      ((measurable_pi_apply t).comp measurable_fst)

theorem measurableSet_gcut_meets (J : Junction) {V : Set Sph} (hV : IsOpen V) :
    MeasurableSet {k : Key | (gcut J k ∩ V).Nonempty} := by
  have := countable_side
  have e : {k : Key | (gcut J k ∩ V).Nonempty} = ({_k : Key | ((halfᶜ ∪ (Win J)ᶜ) ∩ V).Nonempty} ∪
      Prod.snd ⁻¹' {c : Curve | (c.trace ∩ V).Nonempty}) ∪ ⋃ t, {k : Key | (shoreOf J k t ∩ V).Nonempty} := by
    ext k
    simp only [gcut, union_inter_distrib_right, iUnion_inter, union_nonempty, nonempty_iUnion, mem_union, mem_iUnion,
      mem_preimage, mem_ofPred_eq]
  rw [e]
  exact ((MeasurableSet.const _).union (measurable_snd (measurableSet_trace_meets hV))).union
    (MeasurableSet.iUnion fun t => measurableSet_shore_meets J t hV)

/-- What the marks see. -/
def seenA (J : Junction) (k : Key) : Set Sph := k.2.trace ∪ (Win J)ᶜ

theorem isClosed_seenA (J : Junction) (k : Key) : IsClosed (seenA J k) :=
  (isClosed_trace k.2).union (isOpen_near J.e _).isClosed_compl

theorem measurableSet_seenA_meets (J : Junction) {V : Set Sph} (hV : IsOpen V) :
    MeasurableSet {k : Key | (seenA J k ∩ V).Nonempty} := by
  have e : {k : Key | (seenA J k ∩ V).Nonempty} =
      Prod.snd ⁻¹' {c : Curve | (c.trace ∩ V).Nonempty} ∪ {_k : Key | ((Win J)ᶜ ∩ V).Nonempty} := by
    ext k
    simp only [seenA, union_inter_distrib_right, union_nonempty, mem_union, mem_preimage, mem_ofPred_eq]
  rw [e]
  exact (measurable_snd (measurableSet_trace_meets hV)).union (MeasurableSet.const _)

/-- The word with one mark on each side. -/
def wdM (r : Side → ℝ) (β : Side → ℝ) : Word := ⟨[(-β .left, r .left)], [(β .right, r .right)]⟩

theorem measurable_wdM (r : Side → ℝ) {Z : Type} [MeasurableSpace Z] {β : Z → Side → ℝ} (h : ∀ s, Measurable fun z => β z s) :
    Measurable fun z => wdM r (β z) := by
  refine measurable_comap_iff.2 (Measurable.prodMk ?_ ?_)
  · refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
    match i with
    | 0 => exact Lib.N11_4W.measurable_some'.comp ((h .left).neg.prodMk measurable_const)
    | n + 1 => exact measurable_const
  · refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
    match i with
    | 0 => exact Lib.N11_4W.measurable_some'.comp ((h .right).prodMk measurable_const)
    | n + 1 => exact measurable_const

theorem ChartA.word_eq (C : ChartA J Z r k U a b ℓ m) : a.w = wdM r b := by
  have h1 : a.w.left = _ := C.word .left
  have h2 : a.w.right = _ := C.word .right
  have h3 : a.w = ⟨a.w.left, a.w.right⟩ := rfl
  rw [h3, h1, h2]
  simp [wdM, Side.sign]

/-- Only the word and the values on the closed half plane matter. -/
theorem ChartA.congr (C : ChartA J Z r k U a b ℓ m) (hw : a'.w = a.w) (hf : EqOn a'.f a.f (closure half))
    (hg : a'.good) : ChartA J Z r k U a' b ℓ m := by
  have hr : ∀ x : ℝ, a'.f (realPt x) = a.f (realPt x) := fun x => hf (N2_9.realPt_mem_closure_half x)
  exact
    { good := hg
      region := (hf.mono subset_closure).image_eq.trans C.region
      launch := (hf zero_mem_closure_half).trans C.launch
      goal := (hf pole_mem_closure_half).trans C.goal
      word := fun s => by rw [hw]; exact C.word s
      unit := by
        obtain ⟨z, h1, h2, h3⟩ := C.unit
        exact ⟨z, h1, h2, (hf (subset_closure (mem_image_of_mem pt h1))).trans h3⟩
      order := C.order
      mark := fun s => by rw [hr]; exact C.mark s
      outer := fun s y hy => by rw [hr]; exact C.outer s y hy
      low := fun s y hy => by rw [hr]; exact C.low s y hy
      middle := fun s y hy => by rw [hr]; exact C.middle s y hy
      bank := fun s y hy => by
        obtain ⟨t, h1, h2, h3, h4⟩ := C.bank s y hy
        exact ⟨t, h1, by rw [hr]; exact h2, h3, fun y' hy' => by rw [hr]; exact h4 y' hy'⟩
      inj := fun u hu v hv h1 h2 e => C.inj u hu v hv (by rwa [← hf hu]) (by rwa [← hf hu]) (by rwa [← hf hu, ← hf hv])
      tip := fun v hv e => C.tip v hv (by rwa [← hf hv]) }

/-- **B6**: the charts can be chosen measurably. -/
theorem measStepG : MeasStepG := by
  intro J hJ Z r
  set P : Sph := (J.box .free).F.box.F (((-1 / 2 : ℝ)) : ℂ) with hP
  set u : ℂ := value P with hu
  obtain ⟨Φ, hΦm, hΦ⟩ := exists_borel_inner (fun k : Key => gcut J k) (isClosed_gcut J)
    (fun V hV => measurableSet_gcut_meets J hV) u (fun k => k.2.start)
    (fun _ => J.e.turn (pt 0)) (N1_1.measurable_start.comp measurable_snd) measurable_const
  have hΦ1 : ∀ x, Measurable fun k => Φ k x := fun x => hΦm.comp (measurable_id.prodMk measurable_const)
  have hlast := fun s : Side => exists_measurable_last (φ := fun k y => Φ k (realPt (s.sign * y)))
    (fun y => hΦ1 _) (L := seenA J) fun V hV => measurableSet_seenA_meets J hV
  choose β hβm hβ using hlast
  refine ⟨fun k => ⟨wdM r fun s => β s k, Φ k⟩, measurable_comap_iff.2 ((measurable_wdM r hβm).prodMk
    (measurable_pi_iff.2 hΦ1)), fun k U a b ℓ m hk hd C => ⟨b, ℓ, m, ?_⟩⟩
  have hreg : a.f '' half = U := C.region
  have hUh : U ⊆ half := hreg ▸ C.good.2.2
  have hPU : P ∈ U := hd.inner (mem_image_of_mem _ (by
    refine ⟨?_, ?_⟩
    · rw [ofReal_re]; constructor <;> norm_num
    · rw [ofReal_im, abs_zero]; norm_num))
  have hpu : pt u = P := by
    obtain ⟨w, -, e⟩ := hUh hPU
    rw [hu, ← e]
    rfl
  have hU : N11_4BorelChart.region (gcut J k) u = U := by
    obtain ⟨z, hz, h⟩ := hd.comp
    have h1 : pt u ∈ U := hpu ▸ hPU
    rw [h] at h1 ⊢
    exact (connectedComponentIn_eq h1).symm
  have hext : Extended a.f half U := by
    have := C.good.2.1
    rwa [show a.region = U from C.region] at this
  have h0 : a.f (pt 0) = k.2.start := C.launch
  have hp : a.f pole = J.e.turn (pt 0) := C.goal
  have hN : NormalI U u k.2.start (J.e.turn (pt 0)) a.f := by
    obtain ⟨z, h1, h2, h3⟩ := C.unit
    exact ⟨hext, h0, hp, z, h1, h2, h3.trans hpu.symm⟩
  have l0 : LocalAt U k.2.start := h0 ▸ localAt_of_unique hext zero_mem_closure_half fun v hv e =>
    C.tip v hv (e.trans h0)
  have l2 : LocalAt U (J.e.turn (pt 0)) := hp ▸ localAt_of_unique hext pole_mem_closure_half fun v hv e =>
    C.end_once hk hv (e.trans hp)
  have hNk := hΦ k ⟨a.f, hU.symm ▸ hN⟩ fun f g hf hg => normalI_unique hUh (hU ▸ hf) (hU ▸ hg) l0 l2
  rw [hU] at hNk
  have heq : EqOn (Φ k) a.f (closure half) := normalI_unique hUh hNk hN l0 l2
  have hbk : (fun s => β s k) = b := by
    funext s
    refine hβ s k ?_ (isClosed_seenA J k) (b s) (C.pos s) ?_ fun y hy h => ?_
    · exact hNk.1.2.comp_continuous (continuous_realPt.comp (continuous_const.mul continuous_id))
        fun y => N2_9.realPt_mem_closure_half _
    · show Φ k (realPt (s.sign * b s)) ∈ seenA J k
      rw [heq (N2_9.realPt_mem_closure_half _)]
      exact C.mark s
    · have h' : Φ k (realPt (s.sign * y)) ∈ seenA J k := h
      rw [heq (N2_9.realPt_mem_closure_half _)] at h'
      obtain ⟨-, h1, h2⟩ := C.outer s y hy
      exact h'.elim h1 fun h3 => h3 h2
  have hwk : wdM r (fun s => β s k) = a.w := by rw [hbk, C.word_eq]
  refine C.congr hwk heq ⟨?_, ?_, ?_⟩
  · show (wdM r fun s => β s k).ready
    rw [hwk]
    exact C.good.1
  · show Extended (Φ k) half (Φ k '' half)
    rw [hNk.1.1.2.2.1.image_eq]
    exact hNk.1
  · show Φ k '' half ⊆ half
    rw [hNk.1.1.2.2.1.image_eq]
    exact hUh

end Lib.N11_4Arw
end IGBlueprint
