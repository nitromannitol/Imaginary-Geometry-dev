import IGBlueprint.Lib.N11_4ArvRoot
import IGBlueprint.Lib.N11_4RdgMeas
import IGBlueprint.Lib.N1_1RestartJoin

/-!
# Node 11.4, the arrival: the charts are a measurable function of the key (`MeasStepA`)

As in `N11_4RdgMeas`. The three values are the tip, the right corner and the end; the base point lies near the end, where
no slit comes. The left mark is the only point over the left corner.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {J : Junction} {r : Side → ℝ} {k : Key} {a a' : ChordData} {b ℓ : Side → ℝ}

/-- The slit lies on a member of the compact family. -/
theorem SlitKey.on_member (hk : SlitKey J k) : ∃ c ∈ J.midK J.i, k.2.trace ⊆ c.trace := by
  obtain ⟨c, hc, e⟩ := hk.fam
  refine ⟨c, hc, ?_⟩
  rw [e]
  refine (N15_3G1Cut.trace_through_subset c _).trans (image_mono (Icc_subset_Icc le_rfl ?_))
  exact (N15_3G1Cut.firstTime_mem c _).2

/-- The slit does not come near the end. -/
theorem SlitKey.off_end (hJ : J.OK) (hk : SlitKey J k) : Disjoint k.2.trace (closure (J.e.near (5 * J.L))) := by
  obtain ⟨c, hc, h⟩ := hk.on_member
  exact ((hJ.central.midCompact J.i).2 c hc).2.2.2.2.1.1.mono_left h

/-- The complement of the cut is a component of itself. -/
theorem SlitDomain.comp (hd : SlitDomain J k) : IsComp (acut J k)ᶜ (acut J k)ᶜ := by
  obtain ⟨z, hz⟩ := hd.open_conn.nonempty
  exact ⟨z, hz, (hd.open_conn.isPreconnected.connectedComponentIn hz).symm⟩

/-- A point near the end which lies in every alternative domain. -/
theorem exists_base (hJ : J.OK) : ∃ u : ℂ, ∀ k : Key, SlitKey J k → pt u ∈ (acut J k)ᶜ := by
  set t : ℝ := Real.exp (-(5 * J.L)) / 2 with ht
  have ht0 : 0 < t := by positivity
  set q : Sph := J.e.turn (pt (t * I)) with hq
  have hqh : q ∈ half := (turn_mem_half J.e _).2 ⟨t * I, by show 0 < (t * I : ℂ).im; simpa using ht0, rfl⟩
  have hqn : q ∈ J.e.near (5 * J.L) := by
    rw [near_eq_preimage, mem_preimage, show turnHomeo J.e q = pt (t * I) from (turnHomeo J.e).symm_apply_apply _]
    refine mem_image_of_mem _ ?_
    rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact half_lt_self (Real.exp_pos _)
  obtain ⟨u, hu, e⟩ := hqh
  refine ⟨u, fun k hk => ?_⟩
  rw [show pt u = q from e]
  rintro ((h | h) | h)
  · exact h (e ▸ mem_image_of_mem _ hu)
  · exact h (near_sub J.e (by linarith [hJ.pos]) hqn)
  · exact disjoint_left.1 (hk.off_end hJ) h (subset_closure hqn)

theorem measurableSet_acut_meets (J : Junction) {V : Set Sph} (hV : IsOpen V) :
    MeasurableSet {k : Key | (acut J k ∩ V).Nonempty} := by
  have e : {k : Key | (acut J k ∩ V).Nonempty} =
      {_k : Key | ((halfᶜ ∪ far J) ∩ V).Nonempty} ∪ Prod.snd ⁻¹' {c : Curve | (c.trace ∩ V).Nonempty} := by
    ext k
    show ((halfᶜ ∪ far J ∪ k.2.trace) ∩ V).Nonempty ↔ ((halfᶜ ∪ far J) ∩ V).Nonempty ∨ (k.2.trace ∩ V).Nonempty
    rw [union_inter_distrib_right, union_nonempty]
  rw [e]
  exact (MeasurableSet.const _).union (measurable_snd (measurableSet_trace_meets hV))

/-- The word with the marks at `b` on the left and at `1` on the right. -/
def wdA (r : Side → ℝ) (β : ℝ) : Word := ⟨[(-β, r .left)], [(1, r .right)]⟩

theorem measurable_wdA (r : Side → ℝ) {Z : Type} [MeasurableSpace Z] {β : Z → ℝ} (h : Measurable β) :
    Measurable fun z => wdA r (β z) := by
  refine measurable_comap_iff.2 (Measurable.prodMk ?_ measurable_const)
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
  match i with
  | 0 => exact Lib.N11_4W.measurable_some'.comp (h.neg.prodMk measurable_const)
  | n + 1 => exact measurable_const

theorem SlitChart.word_eq (C : SlitChart J r k a b ℓ) : a.w = wdA r (b .left) := by
  have h1 : a.w.left = _ := C.word .left
  have h2 : a.w.right = _ := C.word .right
  have h3 : a.w = ⟨a.w.left, a.w.right⟩ := rfl
  rw [h3, h1, h2, C.unit]
  simp [wdA, Side.sign]

/-- Only the word and the values on the closed half plane matter. -/
theorem SlitChart.congr (C : SlitChart J r k a b ℓ) (hw : a'.w = a.w) (hf : EqOn a'.f a.f (closure half))
    (hg : a'.good) : SlitChart J r k a' b ℓ := by
  have hr : ∀ x : ℝ, a'.f (realPt x) = a.f (realPt x) := fun x => hf (N2_9.realPt_mem_closure_half x)
  exact
    { good := hg
      region := (hf.mono subset_closure).image_eq.trans C.region
      launch := (hf zero_mem_closure_half).trans C.launch
      goal := (hf pole_mem_closure_half).trans C.goal
      word := fun s => by rw [hw]; exact C.word s
      unit := C.unit
      short := C.short
      mark := fun s => by rw [hr]; exact C.mark s
      outer := fun s y hy => by rw [hr]; exact C.outer s y hy
      middle := fun s y hy => by rw [hr]; exact C.middle s y hy
      bank := fun s y hy => by
        obtain ⟨t, h1, h2, h3⟩ := C.bank s y hy
        exact ⟨t, h1, by rw [hr]; exact h2, fun y' hy' => by rw [hr]; exact h3 y' hy'⟩
      inj := fun u hu v hv h1 h2 e => C.inj u hu v hv (by rwa [← hf hu]) (by rwa [← hf hu]) (by rwa [← hf hu, ← hf hv])
      tip := fun v hv e => C.tip v hv (by rwa [← hf hv]) }

/-- The point over a corner is the only one. -/
theorem SlitChart.corner_once (C : SlitChart J r k a b ℓ) (hd : SlitDomain J k) (s : Side) {v : Sph}
    (hv : v ∈ closure half) (e : a.f v = corner J (arriveSide J.e s)) : v = realPt (s.sign * b s) := by
  have hext : Extended a.f half (acut J k)ᶜ := by
    have := C.good.2.1
    rwa [show a.region = (acut J k)ᶜ from C.region] at this
  refine preimage_unique (isClosed_acut J k) hd.comp hext (p := corner J (arriveSide J.e s)) ?_ (hd.corner _) hv
    (N2_9.realPt_mem_closure_half _) e (C.mark s)
  exact Or.inl (Or.inr (C.mark s ▸ C.middle s (b s) ⟨(C.short s).2.le, le_rfl⟩))

/-- **A4**: the charts can be chosen measurably. -/
theorem measStepA : MeasStepA := by
  intro J hJ r
  obtain ⟨u, hu⟩ := exists_base hJ
  set A : Side → Sph := fun s => corner J (arriveSide J.e s) with hA
  obtain ⟨Φ, hΦm, hΦ⟩ := N11_4BorelChart.exists_borel_chart (fun k : Key => acut J k) (isClosed_acut J)
    (fun V hV => measurableSet_acut_meets J hV) u (fun k => k.2.start) (fun _ => A .right)
    (fun _ => J.e.turn (pt 0)) (N1_1.measurable_start.comp measurable_snd) measurable_const measurable_const
  have hΦ1 : ∀ x, Measurable fun k => Φ k x := fun x => hΦm.comp (measurable_id.prodMk measurable_const)
  obtain ⟨y, hym, hy⟩ := N11_4Rdg.exists_measurable_point Φ hΦ1 (S := closure half) isClosed_closure
    ⟨_, zero_mem_closure_half⟩ (A .left)
  have hvm : Measurable value := N11_4BorelChart.measurable_value
  set β : Key → ℝ := fun k => -(value (y k)).re with hβ
  have hβm : Measurable β := (Complex.measurable_re.comp (hvm.comp hym)).neg
  refine ⟨fun k => ⟨wdA r (β k), Φ k⟩, measurable_comap_iff.2 ((measurable_wdA r hβm).prodMk
    (measurable_pi_iff.2 hΦ1)), fun k a b ℓ hk hd C => ⟨b, ℓ, ?_⟩⟩
  set U : Set Sph := (acut J k)ᶜ with hUd
  have hU : N11_4BorelChart.region (acut J k) u = U :=
    hd.open_conn.isPreconnected.connectedComponentIn (hu k hk)
  have hreg : a.f '' half = U := C.region
  have hUh : U ⊆ half := hreg ▸ C.good.2.2
  have hext : Extended a.f half U := by
    have := C.good.2.1
    rwa [show a.region = U from C.region] at this
  have h0 : a.f (pt 0) = k.2.start := C.launch
  have h1 : a.f (pt 1) = A .right := by
    have := C.mark .right
    rw [C.unit, show Side.right.sign * (1 : ℝ) = 1 by simp [Side.sign]] at this
    refine Eq.trans ?_ this
    simp [realPt]
  have hp : a.f pole = J.e.turn (pt 0) := C.goal.trans (point_eq hJ)
  have hN : N11_4BorelChart.Normal U k.2.start (A .right) (J.e.turn (pt 0)) a.f := ⟨hext, h0, h1, hp⟩
  have l0 : LocalAt U k.2.start := h0 ▸ localAt_of_unique hext zero_mem_closure_half fun v hv e =>
    C.tip v hv (e.trans h0)
  have l1 : LocalAt U (A .right) := h1 ▸ localAt_of_unique hext one_mem_closure_half fun v hv e =>
    (C.corner_once hd .right hv (e.trans h1)).trans (C.corner_once hd .right one_mem_closure_half h1).symm
  have l2 : LocalAt U (J.e.turn (pt 0)) := hp ▸ localAt_of_unique hext pole_mem_closure_half fun v hv e =>
    C.inj _ pole_mem_closure_half v hv (by rw [hp]; exact fun h => h (point_near J _))
      (by rw [hp]; exact fun h => turn_line J.e (hk.half h)) e
  have hNk := hΦ k ⟨a.f, hU.symm ▸ hN⟩ fun f g hf hg => normal_unique hUh (hU ▸ hf) (hU ▸ hg) l0 l1 l2
  rw [hU] at hNk
  have heq : EqOn (Φ k) a.f (closure half) := normal_unique hUh hNk hN l0 l1 l2
  have hyk : y k = realPt (-b .left) := by
    have h2 := C.mark .left
    rw [show Side.left.sign * b .left = -b .left by simp [Side.sign]] at h2
    have hc := N2_9.realPt_mem_closure_half (-b .left)
    refine hy k hNk.1.2 _ hc ((heq hc).trans h2) fun v hv e => ?_
    rw [C.corner_once hd .left hv ((heq hv).symm.trans e), show Side.left.sign * b .left = -b .left by simp [Side.sign]]
  have hbk : β k = b .left := by
    show -(value (y k)).re = _
    rw [hyk]
    show -(((-b .left : ℝ) : ℂ)).re = _
    rw [ofReal_re, neg_neg]
  have hwk : wdA r (β k) = a.w := by rw [hbk, C.word_eq]
  refine C.congr hwk heq ⟨?_, ?_, ?_⟩
  · show (wdA r (β k)).ready
    rw [hwk]
    exact C.good.1
  · show Extended (Φ k) half (Φ k '' half)
    rw [hNk.1.1.2.2.1.image_eq]
    exact hNk.1
  · show Φ k '' half ⊆ half
    rw [hNk.1.1.2.2.1.image_eq]
    exact hUh

end Lib.N11_4Arv
end IGBlueprint
