import IGBlueprint.Lib.N11_4ArvFit
import IGBlueprint.Lib.N11_4ArrivalDesign
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 11.4, the arrival: readings on the banks, lifts and regions from the images

Taken over from the last state of the other group (`N11_4ArrivalDesign.lean`, branch `team/w3`), texts and names unchanged.
Two small errors of that file are repaired in `cum_bank_zero` (one composition, one name).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

/-- Along a segment of a ray of the alternative chart which is read inside the window, the chord's
own reading is the one near its tip, which is nothing. The path may touch the flanks there. -/
theorem cum_bank_zero {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : x.OK J κ r N₀ B₀) {n : ℕ} {Q : Partition n} {φ : SphereMap}
    (hc : ChangesTwo (x.zoomed J κ) Q φ) (h0 : φ (pt 0) = pt 0) (hp : pole ∈ fitDom Q)
    (hpole : φ pole = pole) {ρ : ℝ} (hρ : 0 < ρ)
    (hnear : ∀ z ∈ Metric.ball (0 : ℂ) ρ, 0 < z.im → pt z ∈ Q.common) {s : Side} {y : ℝ}
    (hy : y ∈ s.ray) (hI : ∀ t ∈ uIcc 0 y, realPt t ∈ fitDom Q)
    (hout : ∀ t ∈ uIcc 0 y, φ (realPt t) ∉ half)
    (hW : ∀ t ∈ uIcc 0 y, t ∈ s.ray → Q.d.f (realPt t) ∈ J.e.near (-(20 * J.L)))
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
      (x.zoomed J κ).f (realPt (g t)) ∈ J.e.near (-(20 * J.L)) := by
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
    have hord : x.d.w.ordered := ok.good.1.1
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
    exact ok.clean m hsm.1 hne (htm ▸ hread t ht ht0)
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
    refine (arr_continuousOn ok (pt 0) zero_mem_closure_half).tendsto.comp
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
  exact (ok.readings s _ hv (hread _ (hak k).1 (hak k).2)).2 hk1

/-- The lift of a curve of the chord's chart to the alternative chart, when the alternative common
part covers the region of the chord near its image. -/
theorem lift_of_cover {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n} {φ : SphereMap}
    (hQ : Partition.validW Q N B δ) (hd : d.good) (hc : ChangesTwo d Q φ) (h0 : φ (pt 0) = pt 0)
    {c : Curve} (hs : c.Simple) (h0c : c.start = pt 0) (hcl : c.trace ⊆ closure half)
    (hcover : ∀ p ∈ (c.map d.f).trace, ∀ᶠ z in 𝓝 p, z ∈ d.region → z ∈ Q.d.f '' Q.common) :
    ∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
      c'.map Q.d.f = c.map d.f ∧ c.trace ⊆ φ '' c'.trace := by
  set E := closure Q.common with hE
  have hEc : E ⊆ closure half := subset_union_left.trans (fitDom_subset_closure hQ)
  have hEf : E ⊆ fitDom Q := subset_union_left
  have hEk : IsCompact E := isClosed_closure.isCompact
  have hφc : ContinuousOn φ E := hc.cont.mono hEf
  have hφi : InjOn φ E := hc.inj.mono hEf
  set K := φ '' E with hK
  have hKk : IsCompact K := hEk.image_of_continuousOn hφc
  have hdc : ContinuousOn d.f (closure half) := hd.2.1.2
  have hsub : c.trace ⊆ K := by
    intro u hu
    have : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hu)
    have h1 : Tendsto d.f (𝓝[half] u) (𝓝 (d.f u)) := (hdc u (hcl hu)).mono subset_closure
    have h2 := h1.eventually (hcover (d.f u)
      (by rw [N19_2.trace_map_eq hcl hdc]; exact mem_image_of_mem _ hu))
    refine hKk.isClosed.mem_of_tendsto (b := 𝓝[half] u) (f := fun z => z)
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_
    filter_upwards [h2, self_mem_nhdsWithin] with z hz hzh
    obtain ⟨v, hv, e⟩ := hz (hd.2.1.1.2.2.1.mapsTo hzh)
    have hvE : v ∈ E := subset_closure hv
    have hφv : φ v ∈ half := hc.int (Or.inl hv)
    have e2 : d.f (φ v) = d.f z := (hc.agree (hEf hvE)).trans e
    exact hd.2.1.1.2.2.1.injOn hφv hzh e2 ▸ mem_image_of_mem φ hvE
  set ψ : SphereMap := Function.invFunOn φ E with hψ
  have hleft : ∀ v ∈ E, ψ (φ v) = v := fun v hv => hφi.leftInvOn_invFunOn hv
  have hright : ∀ u ∈ K, φ (ψ u) = u ∧ ψ u ∈ E := by
    intro u hu
    exact ⟨Function.invFunOn_eq hu, Function.invFunOn_mem hu⟩
  have hψm : MapsTo ψ K E := fun u hu => (hright u hu).2
  have hψi : InjOn ψ K := fun u hu v hv e => by
    rw [← (hright u hu).1, ← (hright v hv).1, e]
  have hψc : ContinuousOn ψ K := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨φ '' (E ∩ t),
      ((hEk.inter_right ht).image_of_continuousOn (hφc.mono inter_subset_left)).isClosed, ?_⟩
    ext u
    constructor
    · rintro ⟨hut, huK⟩
      exact ⟨⟨ψ u, ⟨(hright u huK).2, hut⟩, (hright u huK).1⟩, huK⟩
    · rintro ⟨⟨v, ⟨hvE, hvt⟩, rfl⟩, huK⟩
      exact ⟨by rwa [mem_preimage, hleft v hvE], huK⟩
  obtain ⟨hs', htr⟩ := N27_4.map_simple_trace hKk hsub hψc hψi hs
  have hE' : (c.map ψ).trace ⊆ E := by
    rw [htr]
    exact (hψm.mono_left hsub).image_subset
  refine ⟨c.map ψ, hs', ?_, hE'.trans hEc, ?_, fun u hu => ?_⟩
  · have h00 : pt 0 ∈ E := by
      have h := core_mapsTo_closure hQ zero_mem_closure_half
      have e : Q.core (pt 0) = pt 0 := hQ.2.2.2.2.1.1.2.1
      rwa [e] at h
    rw [N27_4.start_map_eq hKk hsub hψc, h0c]
    conv_lhs => rw [← h0]
    exact hleft _ h00
  · have hQc : ContinuousOn Q.d.f E := (hQ.1.2.1.2 : ContinuousOn Q.d.f (closure half)).mono hEc
    rw [N17_2Chart.map_map hKk hEk hsub hψc hψm hQc]
    refine N17_2Chart.map_congr hsub fun u hu => ?_
    have h := hc.agree (hEf (hright u hu).2)
    rw [Function.comp_apply] at h ⊢
    rw [← h, (hright u hu).1]
  · rw [htr]
    exact ⟨ψ u, mem_image_of_mem _ hu, (hright u (hsub hu)).1⟩

/-- A region of a chart which is the whole complement of `K` is a component of it. -/
theorem isComp_of_region_eq {f : SphereMap} {U : Region} {K : Set Sph} (hf : Extended f half U)
    (hΩ : U = Kᶜ) : IsComp Kᶜ U := by
  have h1 : IsPreconnected half := by
    have : half = pt '' QuantumZipper.H := rfl
    rw [this]
    exact (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hpc : IsPreconnected Kᶜ := by
    rw [← hΩ, ← hf.1.2.2.1.image_eq]
    exact h1.image _ (hf.2.mono subset_closure)
  have hne : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure_half
  obtain ⟨z1, hz1⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin : half ∈ 𝓝[half] (pt 0))
  have hz : f z1 ∈ Kᶜ := hΩ ▸ hf.1.2.2.1.mapsTo hz1
  refine ⟨f z1, hz, ?_⟩
  rw [hΩ]
  exact (hpc.subset_connectedComponentIn hz subset_rfl).antisymm (connectedComponentIn_subset _ _)

/-- The two regions from the position of the image of the fit domain: near it the two cuts agree. -/
theorem slitRegions_of_image {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n}
    (hQ : Partition.validW Q N B δ) (hQg : Q.d.good)
    {K T : Set Sph} (hK : IsClosed K) (hT : IsClosed T) (hhK : halfᶜ ⊆ K) (hhT : halfᶜ ⊆ T)
    (hΩ : Q.d.region = Kᶜ) (hD : IsComp Tᶜ d.region) (hd : d.good) (hpole : Q.d.f pole ∈ K)
    (hmeet : ∃ q ∈ fitDom Q, Q.d.f q ∈ d.region)
    (hfar : ∀ q ∈ fitDom Q, Q.d.f q ∉ closure (T \ K))
    (hfar' : ∀ q ∈ fitDom Q, Q.d.f q ∉ closure (K \ T))
    (hl : LocalAt d.region d.launch) : SlitRegions d Q := by
  have hf : Extended Q.d.f half Q.d.region := hQg.2.1
  have hEc : fitDom Q ⊆ closure half := fitDom_subset_closure hQ
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have hDo : IsOpen d.region := by
    obtain ⟨z0, -, h⟩ := hD
    exact h ▸ hT.isOpen_compl.connectedComponentIn
  have hDT : d.region ⊆ Tᶜ := by
    obtain ⟨z0, -, h⟩ := hD
    exact h ▸ connectedComponentIn_subset _ _
  have hΩc : IsComp Kᶜ Q.d.region := isComp_of_region_eq hf hΩ
  have hW : ∀ q ∈ fitDom Q, ∃ W ∈ 𝓝[half] q, IsPreconnected W ∧ W ⊆ half ∧
      ∀ z ∈ W, Q.d.f z ∉ T ∧ (Q.d.f q ∈ d.region → Q.d.f z ∈ d.region) := by
    intro q hq
    have hc : Tendsto Q.d.f (𝓝[half] q) (𝓝 (Q.d.f q)) :=
      (hf.2 q (hEc hq)).mono subset_closure
    have h1 : ∀ᶠ z in 𝓝[half] q, Q.d.f z ∉ T := by
      filter_upwards [hc (isClosed_closure.isOpen_compl.mem_nhds (hfar q hq)),
        self_mem_nhdsWithin] with z hz hzh hzT
      exact hz (subset_closure ⟨hzT, hΩ.subset (hf.1.2.2.1.mapsTo hzh)⟩)
    have h2 : ∀ᶠ z in 𝓝[half] q, Q.d.f q ∈ d.region → Q.d.f z ∈ d.region := by
      by_cases h : Q.d.f q ∈ d.region
      · filter_upwards [hc (hDo.mem_nhds h)] with z hz _
        exact hz
      · exact Eventually.of_forall fun _ h' => absurd h' h
    obtain ⟨W, hWs, hWn, hWc, hWh⟩ := half_local (h1.and h2)
    exact ⟨W, hWn, hWc, hWh, fun z hz => hWs hz⟩
  choose! W hWn hWc hWh hWf using hW
  set S := ⋃ q ∈ fitDom Q, W q with hS
  have hSc : IsPreconnected S :=
    preconnected_collar (fitDom_preconnected hQ) hEc W hWn hWc hWh
  have hSh : S ⊆ half := iUnion₂_subset hWh
  have himg : IsPreconnected (Q.d.f '' S) :=
    hSc.image _ (hf.2.mono (hSh.trans subset_closure))
  have himgT : Q.d.f '' S ⊆ Tᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
    exact (hWf q hq z hzq).1
  have hSD : Q.d.f '' S ⊆ d.region := by
    obtain ⟨q0, hq0, hmem⟩ := hmeet
    have : (𝓝[half] q0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hEc hq0)
    obtain ⟨z1, hz1⟩ := Filter.nonempty_of_mem (hWn q0 hq0)
    have hz1D : Q.d.f z1 ∈ d.region := (hWf q0 hq0 z1 hz1).2 hmem
    have hz1S : z1 ∈ S := mem_iUnion₂.2 ⟨q0, hq0, hz1⟩
    have h := himg.subset_connectedComponentIn (mem_image_of_mem _ hz1S) himgT
    obtain ⟨z0, -, e⟩ := hD
    rw [e] at hz1D ⊢
    rwa [connectedComponentIn_eq hz1D]
  refine ⟨fun q hq => ?_, fun q hq p hp e => ?_, fun w hw hwh => ?_, hl⟩
  · filter_upwards [hWn q hq] with z hz
    exact hSD (mem_image_of_mem _ (mem_iUnion₂.2 ⟨q, hq, hz⟩))
  · have hc : Tendsto d.f (𝓝[half] p) (𝓝 (Q.d.f q)) :=
      e ▸ (hd.2.1.2 p hp).mono subset_closure
    filter_upwards [hc (isClosed_closure.isOpen_compl.mem_nhds (hfar' q hq)),
      self_mem_nhdsWithin] with z hz hzh
    rw [hΩ]
    intro hzK
    exact hz (subset_closure ⟨hzK, hDT (hd.2.1.1.2.2.1.mapsTo hzh)⟩)
  · have hwd : w ∈ fitDom Q := Or.inl hw
    have hwK := boundary_mem_cut hK hhK hΩc hf hpole (hEc hwd) hwh
    have hwT : Q.d.f w ∈ T := by
      by_contra h
      exact hfar' w hwd (subset_closure ⟨hwK, h⟩)
    exact fun h => hDT h hwT

/-- `shieldsAll_pair` when the chart of the chord is not injective on its boundary: the lift is given
with the change of charts. -/
theorem shieldsAll_pair_two {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n} {φ : SphereMap}
    (hQ : Partition.validW Q N B δ) (hc : ChangesTwo d Q φ) {use : Curve → Prop}
    (halt : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
      use (c.map Q.d.f) → c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded)
    (hlift : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half → use (c.map d.f) →
      ∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
        c'.map Q.d.f = c.map d.f ∧ c.trace ⊆ φ '' c'.trace) :
    (pair d Q φ).shieldsAll use := by
  intro t
  cases t
  swap
  · exact halt
  intro _ c hs h0 hcl hu
  change c.trace ⊆ closure (pull d Q φ).common ∧ Disjoint c.trace (pull d Q φ).excluded
  change use (c.map d.f) at hu
  obtain ⟨c', hs', h0', hcl', he, hlie⟩ := hlift c hs h0 hcl hu
  obtain ⟨hin, hdis⟩ := halt c' hs' h0' hcl' (he ▸ hu)
  have hfit : closure Q.common ⊆ fitDom Q := subset_union_left
  constructor
  · intro u hu'
    obtain ⟨v, hv, rfl⟩ := hlie hu'
    rw [pull_common]
    exact (((hc.cont.mono hfit) v (hin hv)).mono subset_closure).mem_closure_image (hin hv)
  · rw [Set.disjoint_left]
    intro u hu' hex
    obtain ⟨v, hv, rfl⟩ := hlie hu'
    obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 hex
    change φ (Q.gate i w) = φ v at e
    have hg : Q.gate i w ∈ fitDom Q := Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hw⟩)
    have hgv : Q.gate i w = v := hc.inj hg (hfit (hin hv)) e
    exact Set.disjoint_left.1 hdis hv (mem_iUnion.2 ⟨i, w, hw, hgv⟩)

end Lib.N11_4Arv
end IGBlueprint
