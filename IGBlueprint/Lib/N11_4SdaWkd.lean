import IGBlueprint.Lib.N11_4ArbRoot

/-! # Node 11.4, the arrival of a walk: chords with a mark between the levels `15L` and `20L`

`ArrChord.OK.clean` asks that no mark lies within the level `20L`. A walk may touch its wall there after its central arc has left (`startIn` keeps the later
path only out of the levels up to `15L`), and leaves a mark. `OKW` is `ArrChord.OK` with `clean` up to the level `15L` only. The geometry of such a chord is that of
`bare x`, the same chord with the bare word, which has `OK` with the weights `0`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Sda

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv

/-- The levels up to `15L`. -/
def Wn (J : Junction) : Set Sph := J.e.near (-(15 * J.L))

/-- `ArrChord.OK` with the clause `clean` up to the level `15L` only. -/
structure OKW (J : Junction) (κ : Shape) (x : ArrChord) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop where
  good : (x.zoomed J κ).good
  bounded : (x.zoomed J κ).bounded N₀ B₀
  tip : x.d.launch = x.P.finish
  launch : (x.zoomed J κ).launch ∈ (J.box κ).F.box.v
  goal : (x.zoomed J κ).goal = J.e.turn (pt 0)
  central : startIn (J.box κ).K J.e (20 * J.L) (15 * J.L) (x.back J κ)
  crossing : (x.back J κ).through (J.box κ).F.box.w ∈ (J.box κ).F.K
  first : (x.back J κ).trace ∩ (J.box κ).F.box.v ⊆ {(x.back J κ).start}
  flanks : ∀ t, J.flankOK (J.flank κ t) t x.D (x.height J κ) (x.c t)
  region : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) x.d.region
  banks : ∀ s, bank x.d.f s ⊆ (x.c (arriveSide J.e s)).trace ∪ x.P.trace
  meets : ((x.zoomed J κ).region ∩ (J.box κ).F.box.area).Nonempty
  readings : ∀ s, ∀ u ∈ s.ray, (x.zoomed J κ).f (realPt u) ∈ J.e.near (-(20 * J.L)) →
    (x.d.f (realPt u) ∉ x.P.trace → x.d.w.cum s |u| = r s) ∧
    (x.d.f (realPt u) ∉ ⋃ t, (x.c t).trace → x.d.w.cum s |u| = 0)
  clean : ∀ u ∈ x.d.w.marks, u ≠ 0 → (x.zoomed J κ).f (realPt u) ∉ Wn J
  path_simple : x.P.Simple
  path_base : x.P.start ∉ half
  tip_off : ∀ t, x.P.finish ∉ (x.c t).trace
  far_off : x.d.f pole ∉ x.P.trace
  center : Disjoint ((J.box κ).F.box.fromW (x.back J κ)).trace
    ((J.box κ).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})

/-- The chord with the bare word. -/
def bare (x : ArrChord) : ArrChord := ⟨x.D, ⟨Word.bare, x.d.f⟩, x.c, x.P⟩

variable {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem bare_cum (s : Side) (y : ℝ) : Word.bare.cum s y = 0 := by cases s <;> rfl

theorem OKW.of_ok (hJ : 0 < J.L) (ok : x.OK J κ r N₀ B₀) : OKW J κ x r N₀ B₀ :=
  ⟨ok.good, ok.bounded, ok.tip, ok.launch, ok.goal, ok.central, ok.crossing, ok.first, ok.flanks, ok.region, ok.banks, ok.meets, ok.readings,
    fun u hu h0 h => ok.clean u hu h0 (near_sub J.e (by linarith) h), ok.path_simple, ok.path_base, ok.tip_off, ok.far_off, ok.center⟩

/-- **The geometry of the chord.** -/
theorem OKW.bare (ok : OKW J κ x r N₀ B₀) : (bare x).OK J κ 0 N₀ B₀ where
  good := ⟨N4_6.ready_bare, ok.good.2⟩
  bounded := fun s => ⟨by cases s <;> exact Nat.zero_le _, fun y hy => by
    show |Word.bare.cum s y| ≤ B₀
    rw [bare_cum, abs_zero]
    exact (abs_nonneg _).trans ((ok.bounded s).2 y hy)⟩
  tip := ok.tip
  launch := ok.launch
  goal := ok.goal
  central := ok.central
  crossing := ok.crossing
  first := ok.first
  flanks := ok.flanks
  region := ok.region
  banks := ok.banks
  meets := ok.meets
  readings := fun s u _ _ => ⟨fun _ => bare_cum s _, fun _ => bare_cum s _⟩
  clean := fun u hu => by
    have h : u ∈ Word.bare.marks := hu
    rcases h with h | ⟨i, -⟩ | ⟨i, -⟩
    · exact fun h0 => absurd h h0
    · exact i.elim0
    · exact i.elim0
  path_simple := ok.path_simple
  path_base := ok.path_base
  tip_off := ok.tip_off
  far_off := ok.far_off
  center := ok.center

/-- `N11_4Arv.cum_bank_zero` (its proof), with the window `W` and with what it uses of the word as hypotheses. -/
theorem cum_bank_zero {J : Junction} {κ : Shape} {x : ArrChord} {N₀ : ℕ} {B₀ : ℝ}
    (ok : (bare x).OK J κ 0 N₀ B₀) (ho : x.d.w.ordered) {W : Set Sph} (hcln : ∀ u ∈ x.d.w.marks, u ≠ 0 → (x.zoomed J κ).f (realPt u) ∉ W)
    (hrd : ∀ s, ∀ u ∈ s.ray, (x.zoomed J κ).f (realPt u) ∈ W → x.d.f (realPt u) ∉ ⋃ t, (x.c t).trace → x.d.w.cum s |u| = 0) {n : ℕ} {Q : Partition n} {φ : SphereMap}
    (hc : ChangesTwo (x.zoomed J κ) Q φ) (h0 : φ (pt 0) = pt 0) (hp : pole ∈ fitDom Q)
    (hpole : φ pole = pole) {ρ : ℝ} (hρ : 0 < ρ)
    (hnear : ∀ z ∈ Metric.ball (0 : ℂ) ρ, 0 < z.im → pt z ∈ Q.common) {s : Side} {y : ℝ}
    (hy : y ∈ s.ray) (hI : ∀ t ∈ uIcc 0 y, realPt t ∈ fitDom Q)
    (hout : ∀ t ∈ uIcc 0 y, φ (realPt t) ∉ half)
    (hW : ∀ t ∈ uIcc 0 y, t ∈ s.ray → Q.d.f (realPt t) ∈ W)
    {u : ℝ} (hu : u ∈ s.ray) (e : φ (realPt y) = realPt u) : x.d.w.cum s |u| = 0 := by
  have hsub : ∀ t ∈ uIcc 0 y, uIcc 0 t ⊆ uIcc 0 y := fun t ht =>
    uIcc_subset_uIcc left_mem_uIcc ht
  have hray : ∀ t ∈ uIcc 0 y, t ≠ 0 → t ∈ s.ray := by
    intro t ht ht0
    change 0 < s.sign * y at hy
    change 0 < s.sign * t
    rcases mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases s <;>
      simp only [Side.sign] at hy ⊢ <;> rcases lt_or_gt_of_ne ht0 with h | h <;> linarith
  set g : ℝ → ℝ := fun t => (value (φ (realPt t))).re with hg
  have hval : ∀ t ∈ uIcc 0 y, φ (realPt t) = realPt (g t) ∧ (t ≠ 0 → g t ∈ s.ray) := by
    intro t ht
    by_cases ht0 : t = 0
    · have e0 : φ (realPt t) = pt 0 := by
        rw [ht0]
        exact h0
      refine ⟨?_, fun h => absurd ht0 h⟩
      have : g t = 0 := by
        show (value (φ (realPt t))).re = 0
        rw [e0]
        rfl
      rw [this, e0]
      rfl
    · obtain ⟨v, hv, ev⟩ := change_side hc.toChanges hc.int hc.diff h0 hp hpole hρ hnear (hray t ht ht0)
        (fun a ha => hI a (hsub t ht ha)) (fun a ha => hout a (hsub t ht ha))
      have : g t = v := by
        show (value (φ (realPt t))).re = v
        rw [ev]
        rfl
      exact ⟨this ▸ ev, fun _ => this ▸ hv⟩
  have hgy : g y = u := by
    show (value (φ (realPt y))).re = u
    rw [e]
    rfl
  have hg0 : g 0 = 0 := by
    show (value (φ (realPt 0))).re = 0
    rw [show φ (realPt 0) = pt 0 from h0]
    rfl
  have hcont : ContinuousOn g (uIcc 0 y) := by
    have h1 : ContinuousOn (fun t => φ (realPt t)) (uIcc 0 y) :=
      hc.cont.comp (OnePoint.continuous_coe.comp continuous_ofReal).continuousOn hI
    intro t ht
    have h2 : ContinuousAt value (φ (realPt t)) := by
      rw [(hval t ht).1]
      exact OnePoint.continuousAt_coe.2 (continuousAt_id : ContinuousAt (fun z : ℂ => z) _)
    have h3 : ContinuousWithinAt (fun t => value (φ (realPt t))) (uIcc 0 y) t := Filter.Tendsto.comp h2 (h1 t ht)
    exact continuous_re.continuousAt.comp_continuousWithinAt h3
  have hread : ∀ t ∈ uIcc 0 y, t ≠ 0 →
      (x.zoomed J κ).f (realPt (g t)) ∈ W := by
    intro t ht ht0
    have h := hc.agree (hI t ht)
    rw [Function.comp_apply, (hval t ht).1] at h
    rw [h]
    exact hW t ht (hray t ht ht0)
  -- there is no mark between the tip and `u`
  have hmark : ∀ i : Fin (x.d.w.atSide s).length, |((x.d.w.atSide s).get i).1| ≤ |u| →
      ((x.d.w.atSide s).get i).1 = 0 := by
    intro i hi
    by_contra hne
    set m := ((x.d.w.atSide s).get i).1 with hm
    have hord : x.d.w.ordered := ho
    have hsm : m ∈ x.d.w.marks ∧ 0 ≤ s.sign * m := by
      cases s
      · refine ⟨mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩), ?_⟩
        have : m ≤ 0 := hord.2.1 i
        simp only [Side.sign]
        linarith
      · refine ⟨mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩), ?_⟩
        have : 0 ≤ m := hord.2.2.2 i
        simp only [Side.sign]
        linarith
    have hmu : m ∈ uIcc 0 u := by
      have h1 : 0 < s.sign * u := hu
      have h2 := hsm.2
      cases s <;> simp only [Side.sign] at h1 h2
      · have h3 : u < 0 := by linarith
        have h4 : m ≤ 0 := by linarith
        rw [abs_of_neg h3, abs_of_nonpos h4] at hi
        exact mem_uIcc.2 (Or.inr ⟨by linarith, h4⟩)
      · have h3 : 0 < u := by linarith
        have h4 : 0 ≤ m := by linarith
        rw [abs_of_pos h3, abs_of_nonneg h4] at hi
        exact mem_uIcc.2 (Or.inl ⟨h4, hi⟩)
    obtain ⟨t, ht, htm⟩ := intermediate_value_uIcc hcont (hg0.symm ▸ hgy.symm ▸ hmu)
    have ht0 : t ≠ 0 := fun h => hne (by rw [← htm, h, hg0])
    exact hcln m hsm.1 hne (htm ▸ hread t ht ht0)
  -- so the reading at `u` is that at any point nearer to the tip
  have hsame : ∀ v : ℝ, v ≠ 0 → |v| ≤ |u| → x.d.w.cum s |u| = x.d.w.cum s |v| := by
    intro v _ hv
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : |((x.d.w.atSide s).get i).1| ≤ |u|
    · have h' : |((x.d.w.atSide s).get i).1| ≤ |v| := by
        rw [hmark i h, abs_zero]
        exact abs_nonneg v
      rw [ite_eq_left h, ite_eq_left h']
    · rw [ite_eq_right h, ite_eq_right fun h' => h (h'.trans hv)]
  -- and near the tip the chord is off the flanks
  set a : ℕ → ℝ := fun k => y * (1 / ((k : ℝ) + 1)) with ha
  have hak : ∀ k, a k ∈ uIcc 0 y ∧ a k ≠ 0 := by
    intro k
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hy0 : y ≠ 0 := by
      intro h
      change 0 < s.sign * y at hy
      rw [h, mul_zero] at hy
      exact lt_irrefl _ hy
    refine ⟨?_, mul_ne_zero hy0 h1.ne'⟩
    rcases le_total 0 y with h | h
    · exact mem_uIcc.2 (Or.inl ⟨mul_nonneg h h1.le, mul_le_of_le_one_right h h2⟩)
    · refine mem_uIcc.2 (Or.inr ⟨?_, mul_nonpos_of_nonpos_of_nonneg h h1.le⟩)
      have := mul_le_mul_of_nonpos_left h2 h
      simpa only [mul_one] using this
  have hat : Tendsto a atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul y
    rwa [mul_zero] at this
  have hgt : Tendsto (fun k => g (a k)) atTop (𝓝 0) := by
    have h1 := (hcont 0 left_mem_uIcc).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hat, Eventually.of_forall fun k => (hak k).1⟩)
    rwa [hg0] at h1
  have hft : Tendsto (fun k => x.d.f (realPt (g (a k)))) atTop (𝓝 (x.d.f (pt 0))) := by
    have h1 : ∀ v : ℝ, realPt v ∈ closure half := by
      intro v
      exact N2_9.realPt_mem_closure_half v
    refine ((arr_continuousOn (x := bare x) ok : ContinuousOn x.d.f (closure half)) (pt 0) zero_mem_closure_half).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => h1 _⟩)
    have h2 : Continuous realPt := OnePoint.continuous_coe.comp continuous_ofReal
    exact (h2.tendsto 0).comp hgt
  have hoff : ∀ᶠ k in atTop, x.d.f (realPt (g (a k))) ∉ ⋃ t, (x.c t).trace := by
    have := finite_side
    have hF : IsClosed (⋃ t, (x.c t).trace) :=
      isClosed_iUnion_of_finite fun t => isClosed_trace (x.c t)
    refine hft.eventually (hF.isOpen_compl.mem_nhds ?_)
    rw [show x.d.f (pt 0) = x.P.finish from ok.tip]
    intro h
    obtain ⟨t, ht⟩ := mem_iUnion.1 h
    exact ok.tip_off t ht
  have hsmall : ∀ᶠ k in atTop, |g (a k)| ≤ |u| := by
    have hu0 : (0 : ℝ) < |u| := by
      refine abs_pos.2 fun h => ?_
      change 0 < s.sign * u at hu
      rw [h, mul_zero] at hu
      exact lt_irrefl _ hu
    have h1 := hgt.abs
    rw [abs_zero] at h1
    exact (h1.eventually (gt_mem_nhds hu0)).mono fun k hk => hk.le
  obtain ⟨k, hk1, hk2⟩ := (hoff.and hsmall).exists
  have hv : g (a k) ∈ s.ray := (hval _ (hak k).1).2 (hak k).2
  have hv0 : g (a k) ≠ 0 := by
    intro h
    change 0 < s.sign * g (a k) at hv
    rw [h, mul_zero] at hv
    exact lt_irrefl _ hv
  rw [hsame _ hv0 hk2]
  exact hrd s _ hv (hread _ (hak k).1 (hak k).2) hk1

end Lib.N11_4Sda
end IGBlueprint
