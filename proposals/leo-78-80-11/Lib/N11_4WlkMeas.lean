import IGBlueprint.Lib.N11_4RdgDefs
import IGBlueprint.Lib.N11_4BorelChart
import IGBlueprint.Lib.S2_N11_4NormalChart
import IGBlueprint.Lib.S2_N11_4AltWord
import IGBlueprint.Lib.S2_N11_4Access
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, the redrawn chord: the charts are a measurable function of the key (`MeasStep`)

The chart of a key is the only one which takes three given values at `0`, `1` and the pole, so
`N11_4BorelChart.exists_borel_chart` gives it; the left mark is the only point over a fixed point of the wall.

Copy of `N11_4RdgMeas` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk.Rdg

open IGBlueprint.Lib.N11_4Rdg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

/-- The preimage of a fixed point is a measurable function of the chart, where it is the only one. (The proof of
`N11_4F.exists_measurable_preimage`, which asks for an injective chart.) -/
theorem exists_measurable_point {Z : Type*} [MeasurableSpace Z] (Φ : Z → SphereMap)
    (hm : ∀ x, Measurable fun z => Φ z x) {S : Set Sph} (hS : IsClosed S) (hne : S.Nonempty)
    (q : Sph) : ∃ y : Z → Sph, Measurable y ∧ ∀ z, ContinuousOn (Φ z) S →
      ∀ x ∈ S, Φ z x = q → (∀ v ∈ S, Φ z v = q → v = x) → y z = x := by
  classical
  have : BorelSpace Sph := ⟨rfl⟩
  let _ : MetricSpace Sph := CurveBorel.sphMetric
  have hSc : IsCompact S := hS.isCompact
  have : Nonempty S := hne.to_subtype
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  set d : ℕ → Sph := fun n => (TopologicalSpace.denseSeq S n : Sph) with hd
  have hdS : ∀ n, d n ∈ S := fun n => (TopologicalSpace.denseSeq S n).2
  set g : ℕ → Z → ℝ := fun i z => dist (Φ z (d i)) q with hg
  have hgm : ∀ i, Measurable (g i) := fun i => (hm (d i)).dist measurable_const
  set m : Z → ℝ := fun z => ⨅ i, g i z with hmm
  have hmmeas : Measurable m := Measurable.iInf hgm
  have hbdd : ∀ z, BddBelow (range fun i => g i z) := fun z =>
    ⟨0, forall_mem_range.2 fun i => dist_nonneg⟩
  have hex : ∀ (n : ℕ) z, ∃ i, g i z < m z + 1 / (n + 1) := fun n z =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  set y : ℕ → Z → Sph := fun n z => d (Nat.find (hex n z)) with hy
  have hym : ∀ n, Measurable (y n) := fun n =>
    (measurable_from_top (f := d)).comp (measurable_find (hex n) fun i =>
      measurableSet_lt (hgm i) (hmmeas.add_const _))
  set C : Set Z := {z | ∃ c, Tendsto (fun n => y n z) atTop (𝓝 c)} with hC
  have hCm : MeasurableSet C := measurableSet_exists_tendsto hym
  set Y : Z → Sph := fun z => if h : z ∈ C then h.choose else d 0 with hY
  have hYm : Measurable Y := by
    refine measurable_of_tendsto_metrizable (f := fun n => C.piecewise (y n) fun _ => d 0)
      (fun n => (hym n).piecewise hCm measurable_const) (tendsto_pi_nhds.2 fun z => ?_)
    by_cases h : z ∈ C
    · simp only [piecewise_eq_of_mem _ _ _ h, hY, dite_eq_left h]
      exact h.choose_spec
    · simp only [piecewise_eq_of_notMem _ _ _ h, hY, dite_eq_right h]
      exact tendsto_const_nhds
  refine ⟨Y, hYm, fun z hcont x hxS hx hinj => ?_⟩
  have hsmall : ∀ ε > 0, ∃ i, g i z < ε := fun ε hε => by
    have h1 : ContinuousOn (fun v => dist (Φ z v) q) S := continuous_dist.comp_continuousOn (hcont.prodMk continuousOn_const)
    have h2 : Continuous fun v : S => dist (Φ z v) q := h1.domRestrict
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq S).exists_mem_open
      (isOpen_lt h2 continuous_const) (s := {v : S | dist (Φ z v) q < ε})
      ⟨⟨x, hxS⟩, show dist (Φ z x) q < ε by rw [hx, dist_self]; exact hε⟩
    exact ⟨i, hi⟩
  have hm0 : m z ≤ 0 := le_of_forall_pos_lt_add fun ε hε => by
    obtain ⟨i, hi⟩ := hsmall ε hε
    rw [zero_add]
    exact (ciInf_le (hbdd z) i).trans_lt hi
  have hlim : Tendsto (fun n => y n z) atTop (𝓝 x) := by
    refine tendsto_nhds.2 fun U hU hxU => ?_
    have hK : IsCompact (S \ U) := hSc.diff hU
    have hev : ∀ᶠ n : ℕ in atTop, ∀ v ∈ S \ U, 1 / ((n : ℝ) + 1) < dist (Φ z v) q := by
      rcases (S \ U).eq_empty_or_nonempty with h0 | h0
      · exact Eventually.of_forall fun n v hv => by rw [h0] at hv; exact hv.elim
      obtain ⟨v0, hv0, hmin⟩ := hK.exists_isMinOn h0
        (continuous_dist.comp_continuousOn ((ContinuousOn.mono hcont sdiff_subset).prodMk (continuousOn_const (c := q))))
      have hpos : 0 < dist (Φ z v0) q := by
        refine dist_pos.2 fun e => hv0.2 ?_
        rwa [hinj _ hv0.1 e]
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos)).mono
        fun n hn v hv => hn.trans_le (isMinOn_iff.1 hmin v hv)
    refine hev.mono fun n hn => ?_
    by_contra hnu
    have h1 := Nat.find_spec (hex n z)
    have h2 := hn (y n z) ⟨hdS _, hnu⟩
    exact lt_irrefl _ (h2.trans (h1.trans_le (by linarith)))
  have hzC : z ∈ C := ⟨x, hlim⟩
  have hYz : Y z = x := by
    rw [hY]
    simp only [dite_eq_left hzC]
    exact tendsto_nhds_unique hzC.choose_spec hlim
  exact hYz


variable {J : Junction} {r : Side → ℝ} {r₀ ε : ℝ} {K₁ U U₀ S : Set Sph} {k : Key} {a a' : ChordData}
  {b ℓ : Side → ℝ}

/-- Only the word and the values on the closed half plane matter. -/
theorem chart_congr (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) (hw : a'.w = a.w) (hf : EqOn a'.f a.f (closure half))
    (hg : a'.good) : RedrawChart J r r₀ K₁ ε k U a' b ℓ := by
  have hr : ∀ x : ℝ, a'.f (realPt x) = a.f (realPt x) := fun x => hf (N2_9.realPt_mem_closure_half x)
  have hreg : a'.region = a.region := (hf.mono subset_closure).image_eq
  have h0 : a'.f (pt 0) = a.f (pt 0) := hf zero_mem_closure_half
  have hp : a'.f pole = a.f pole := hf pole_mem_closure_half
  have hsl : ∀ u ∈ half ∪ seg ℓ, u ∈ closure half := by
    rintro u (h | ⟨x, -, rfl⟩)
    · exact subset_closure h
    · exact N2_9.realPt_mem_closure_half x
  exact
    { good := hg
      region := hreg.trans C.region
      launch := h0.trans C.launch
      goal := hp.trans C.goal
      word := fun s => by rw [hw]; exact C.word s
      pos := C.pos
      mark := fun s => by rw [hr]; exact C.mark s
      wall := fun u hu hn => by rw [hf hu]; exact C.wall u hu hn
      wall_inj := fun u hu v hv h e => C.wall_inj u hu v hv (by rwa [← hf hu]) (by rwa [← hf hu, ← hf hv])
      unit := C.unit
      side_mark := fun s => by rw [hr]; exact C.side_mark s
      short := C.short
      shore := fun s y hy h => by rw [hr]; exact C.shore s y hy h
      rest := fun u hu h1 h2 => by rw [hf hu]; exact C.rest u hu h1 h2
      inj := fun u hu v hv e => C.inj u hu v hv (by rwa [← hf (hsl u hu), ← hf hv]) }

/-- The word with the marks at `b` on the left and at `1` on the right. -/
def wd1 (r : Side → ℝ) (β : ℝ) : Word :=
  ⟨[(0, r .left), (-β, -r .left)], [(0, r .right), (1, -r .right)]⟩

theorem measurable_wd1 (r : Side → ℝ) {Z : Type} [MeasurableSpace Z] {β : Z → ℝ} (h : Measurable β) :
    Measurable fun z => wd1 r (β z) := by
  refine measurable_comap_iff.2 (Measurable.prodMk ?_ measurable_const)
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
  match i with
  | 0 => exact measurable_const
  | 1 => exact Lib.N11_4W.measurable_some'.comp (h.neg.prodMk measurable_const)
  | n + 2 => exact measurable_const

theorem word_eq (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) : a.w = wd1 r (b .left) := by
  have h1 : a.w.left = _ := C.word .left
  have h2 : a.w.right = _ := C.word .right
  have h3 : a.w = ⟨a.w.left, a.w.right⟩ := rfl
  rw [h3, h1, h2, C.unit]
  simp [wd1, Side.sign]

/-- **R4**: the charts can be chosen measurably. -/
theorem measStepG : MeasStepG := by
  intro J hJ r₀ K₁ U₀ S D r ε hε
  have hE : (J.box .free).F.box.valid := (hJ.box).valid.1
  set E := (J.box .free).F.box with hEd
  set u : ℂ := value (E.F ⟨1, 0⟩) with hu
  have hfr : (⟨1, 0⟩ : ℂ) ∈ EndBox.frame := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hpu : pt u = E.F ⟨1, 0⟩ := by
    obtain ⟨w, -, e⟩ := hE.2.2 (mem_image_of_mem _ hfr)
    rw [hu, ← e]
    rfl
  set A : Side → Sph := fun s => E.F ⟨r₀, ε * (s.sign * (5 / 4))⟩ with hA
  obtain ⟨Φ, hΦm, hΦ⟩ := N11_4BorelChart.exists_borel_chart (fun k : Key => rcut J K₁ k)
    (fun k => isClosed_keyCut (N17_2Far.isOpen_half.isClosed_compl.union D.closed) _ _)
    (fun V hV => measurableSet_keyCut_meets _ _ hV) u (fun _ => J.e.turn (pt 0)) (fun _ => A .right)
    (fun _ => E.F ⟨r₀, 0⟩) measurable_const measurable_const measurable_const
  have hΦ1 : ∀ x, Measurable fun k => Φ k x := fun x => hΦm.comp (measurable_id.prodMk measurable_const)
  obtain ⟨y, hym, hy⟩ := exists_measurable_point Φ hΦ1 (S := closure half) isClosed_closure
    ⟨_, zero_mem_closure_half⟩ (A .left)
  have hvm : Measurable value := N11_4BorelChart.measurable_value
  set β : Key → ℝ := fun k => -(value (y k)).re with hβ
  have hβm : Measurable β := (Complex.measurable_re.comp (hvm.comp hym)).neg
  refine ⟨fun k => ⟨wd1 r (β k), Φ k⟩, measurable_comap_iff.2 ((measurable_wd1 r hβm).prodMk
    (measurable_pi_iff.2 hΦ1)), fun k U a b ℓ R C => ⟨b, ℓ, ?_⟩⟩
  have hU : N11_4BorelChart.region (rcut J K₁ k) u = U := by
    obtain ⟨z, hz, h⟩ := R.comp
    have h1 : pt u ∈ U := hpu ▸ R.inner (mem_image_of_mem _ (by
      refine ⟨⟨show (-1 : ℝ) < 1 by norm_num, show (1 : ℝ) < r₀ by linarith [D.range.1]⟩, ?_⟩
      show |(0 : ℝ)| < 8 / 5
      norm_num))
    rw [h] at h1 ⊢
    exact (connectedComponentIn_eq h1).symm
  have hreg : a.f '' half = U := C.region
  have hUh : U ⊆ half := hreg ▸ C.good.2.2
  have hext : Extended a.f half U := by
    have := C.good.2.1
    rwa [show a.region = U from C.region] at this
  have h0 : a.f (pt 0) = J.e.turn (pt 0) :=
    C.launch.trans (congrArg (fun e => End.turn e (pt 0)) (hJ.box).side)
  have h1 : a.f (pt 1) = A .right := by
    have := C.side_mark .right
    rw [C.unit, show Side.right.sign * (1 : ℝ) = 1 by simp [Side.sign]] at this
    refine Eq.trans ?_ this
    simp [realPt]
  have hp : a.f pole = E.F ⟨r₀, 0⟩ := C.goal.trans D.launch
  have hN : N11_4BorelChart.Normal U (J.e.turn (pt 0)) (A .right) (E.F ⟨r₀, 0⟩) a.f := ⟨hext, h0, h1, hp⟩
  have hεa : ∀ s : Side, |ε * (s.sign * (5 / 4))| < 8 / 5 := fun s => by
    rcases hε with rfl | rfl <;> cases s <;> norm_num [Side.sign, abs_of_pos]
  have l0 : LocalAt U (J.e.turn (pt 0)) := h0 ▸ localAt_of_unique hext zero_mem_closure_half fun v hv e =>
    C.inj _ (Or.inr ⟨0, ⟨by linarith [(C.short .left).1], (C.short .right).1⟩, by simp [realPt]⟩) v hv e
  have l1 : LocalAt U (A .right) := h1 ▸ localAt_of_unique hext one_mem_closure_half fun v hv e =>
    C.wall_inj _ one_mem_closure_half v hv (h1 ▸ ⟨_, ⟨rfl, hεa _⟩, rfl⟩) e
  have l2 : LocalAt U (E.F ⟨r₀, 0⟩) := hp ▸ localAt_of_unique hext pole_mem_closure_half fun v hv e =>
    C.wall_inj _ pole_mem_closure_half v hv (hp ▸ ⟨_, ⟨rfl, by norm_num⟩, rfl⟩) e
  have hNk := hΦ k ⟨a.f, hU.symm ▸ hN⟩ fun f g hf hg => normal_unique hUh (hU ▸ hf) (hU ▸ hg) l0 l1 l2
  rw [hU] at hNk
  have heq : EqOn (Φ k) a.f (closure half) := normal_unique hUh hNk hN l0 l1 l2
  have hyk : y k = realPt (-b .left) := by
    have h2 := C.side_mark .left
    rw [show Side.left.sign * b .left = -b .left by simp [Side.sign]] at h2
    have hc := N2_9.realPt_mem_closure_half (-b .left)
    refine hy k hNk.1.2 _ hc ((heq hc).trans h2) fun v hv e => ?_
    exact C.wall_inj _ hc v hv (h2 ▸ ⟨_, ⟨rfl, hεa _⟩, rfl⟩) (((heq hv).symm.trans e).trans h2.symm)
  have hbk : β k = b .left := by
    show -(value (y k)).re = _
    rw [hyk]
    show -(((-b .left : ℝ) : ℂ)).re = _
    rw [ofReal_re, neg_neg]
  have hwk : wd1 r (β k) = a.w := by rw [hbk, word_eq C]
  refine chart_congr C hwk heq ⟨?_, ?_, ?_⟩
  · show (wd1 r (β k)).ready
    rw [hwk]
    exact C.good.1
  · show Extended (Φ k) half (Φ k '' half)
    rw [hNk.1.1.2.2.1.image_eq]
    exact hNk.1
  · show Φ k '' half ⊆ half
    rw [hNk.1.1.2.2.1.image_eq]
    exact hUh


end Lib.N11_4Wlk.Rdg
end IGBlueprint
