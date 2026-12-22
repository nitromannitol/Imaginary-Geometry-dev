import IGBlueprint.Lib.N28_2P9Def
import IGBlueprint.Lib.N28_2P2cReads
import IGBlueprint.Lib.N28_2P1Bank
import IGBlueprint.Lib.N28_2P2bMap
import IGBlueprint.Lib.N27_5FinConF

/-!
# Node 28.2, piece P9: the boundary values of a flat field in an independent chart

The field with the constant boundary values `l` and `r` is the field of the one-force word of weight `0` plus a bounded
harmonic function with constant boundary values. The reading function of `N28_2P2cReads` gives the boundary values of the
first part in all inlays of a measurable family at once. An inlay is increasing on its base and fixes the origin, so
the harmonic function, read through it, keeps its boundary values on both sides (`bank_harm`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P9

namespace Bnk

/-! ### The law of the flat field -/

/-- The harmonic function which carries the one-force word of weight `0` to the values `l` and `r`. -/
def gap (k l r : ℝ) (z : ℂ) : ℝ := (⟨N27_4Fin.twoSided l r, {0}⟩ : Steps).mean z - (Word.one .right 0 0).mean k z

theorem flat_spec (l r : ℝ) : InteractingSLE.IsBoundedHarmonicExtension (N27_4Fin.twoSided l r) (({0} : Finset ℝ) : Set ℝ)
    (⟨N27_4Fin.twoSided l r, {0}⟩ : Steps).mean :=
  N25_6Fin.mean_spec (d := ⟨N27_4Fin.twoSided l r, {0}⟩) (N27_4Fin.twoSided_valid l r)

theorem continuousOn_flat (l r : ℝ) : ContinuousOn (⟨N27_4Fin.twoSided l r, {0}⟩ : Steps).mean H := fun z hz =>
  ((flat_spec l r).1 z hz).1.continuousAt.continuousWithinAt

theorem continuousOn_gap (k l r : ℝ) : ContinuousOn (gap k l r) H :=
  (continuousOn_flat l r).sub (N2_2Integrand.continuousOn_mean _ k)

/-- The boundary value on the side `i`. -/
theorem gap_lim (k l r : ℝ) (i : Side) {x : ℝ} (hx : x ∈ i.ray) :
    Tendsto (gap k l r) (𝓝[H] (x : ℂ)) (𝓝 (i.select l r - i.sign * lam k)) := by
  obtain ⟨h1, h2⟩ := N28_2P1.one_heights k 0 .right i hx
  have h3 := (N2_2Integrand.mean_ext (Word.one .right 0 0) k).2.2 x h1
  have h4 : (Word.one .right 0 0).heights k x = i.sign * lam k := by
    rw [h2]; split_ifs <;> ring
  have h5 : x ≠ 0 := by
    rintro rfl
    have : 0 < i.sign * (0 : ℝ) := hx
    simp at this
  have h6 : N27_4Fin.twoSided l r x = i.select l r := by
    have h7 : 0 < i.sign * x := hx
    unfold N27_4Fin.twoSided
    cases i <;> simp only [Side.sign] at h7
    · rw [ite_eq_left (by linarith)]; rfl
    · rw [ite_eq_right (by linarith)]; rfl
  have h8 := (flat_spec l r).2.2 x (by simpa using h5)
  rw [h6] at h8
  rw [← h4]
  exact h8.sub h3

theorem prob_flat (l r : ℝ) : IsProbabilityMeasure (flat l r) :=
  N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm
    ((continuousOn_flat l r).locallyIntegrableOn hWin.isOpen.measurableSet)

/-- **The flat field minus the harmonic function** is the field of the one-force word of weight `0`. -/
theorem flat_law (k l r : ℝ) :
    (flat l r).map (fun g => g - regular hWin (gap k l r)) = (Word.one .right 0 0).field k := by
  have hm : LocallyIntegrableOn (⟨N27_4Fin.twoSided l r, {0}⟩ : Steps).mean (points hWin) :=
    (continuousOn_flat l r).locallyIntegrableOn hWin.isOpen.measurableSet
  have hw := N37_3.locInt_mean k (Word.one .right 0 0)
  have hg : LocallyIntegrableOn (gap k l r) (points hWin) :=
    (continuousOn_gap k l r).locallyIntegrableOn hWin.isOpen.measurableSet
  unfold flat Steps.law Word.field
  rw [N37_3.gffLaw_eq_map_add hm, N37_3.gffLaw_eq_map_add hw,
    Measure.map_map (N25_2.measurable_sub_fld _) (N25_2.measurable_add_fld _)]
  congr 1
  funext T
  refine N25_2.fld_ext fun φ => ?_
  show T φ + regular hWin _ φ - regular hWin _ φ = T φ + regular hWin _ φ
  rw [N25_2.regular_apply hm, N25_2.regular_apply hg, N25_2.regular_apply hw, add_sub_assoc, ← integral_sub
    (N37_3.integrable_mul_test_of_loc hm φ) (N37_3.integrable_mul_test_of_loc hg φ)]
  congr 2
  funext z
  unfold gap
  ring

/-! ### One inlay -/

section
variable {N : Nest} {V : Set ℂ} {c : ℂ} {B : ℂ → ℂ} {β : ℂ → ℝ}

/-- A regular field read through an inlay. -/
theorem coord_add (hN : N.valid) (hV : V ⊆ H) (h : Inlay N V c B β) (σ : ℝ) {u : ℂ → ℝ} (hu : ContinuousOn u H)
    (g : HField) : coordField N.middle.inside B β σ (g + regular hWin u) =
      coordField N.middle.inside B β σ g + regular N.middle.inside (u ∘ B) := by
  have hM := N25_6Fin.middle_le hN
  have hMH : points N.middle.inside ⊆ H := hM
  have hBm := h.maps hV
  have hd := h.holo.mono hMH
  have hi := h.bij.injOn.mono hMH
  have hm : MapsTo B (points N.middle.inside) (points hWin) := hBm.mono_left hMH
  have hβ : ContinuousOn (fun z => -σ * β z) (points N.middle.inside) := continuousOn_const.mul (h.lift.1.mono hMH)
  have huB : ContinuousOn (u ∘ B) (points N.middle.inside) := hu.comp hd.continuousOn hm
  have e1 : g + regular hWin u = pullAdd hWin (fun z => z) u g := by
    rw [← N27_5Fin.add_regular le_rfl hu, N28_2Fin.restrict_self]
  have e2 : coordField N.middle.inside B β σ g + regular N.middle.inside (u ∘ B) =
      pullAdd N.middle.inside (fun z => z) (u ∘ B) (coordField N.middle.inside B β σ g) := by
    rw [← N27_5Fin.add_regular le_rfl huB, N28_2Fin.restrict_self]
  rw [e1, e2]
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp (f := fun z => z) differentiableOn_id (injOn_id _) (fun _ hz => hz) hu hd hi hm hβ,
    N4_6FieldCompose.pullAdd_comp (g := fun z => z) hd hi hm hβ differentiableOn_id (injOn_id _) (fun _ hz => hz) huB]
  exact N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) fun z _ => add_comm _ _

/-- **An inlay keeps the sides of the origin**: it is continuous at the base, with real values of the same sign. -/
theorem side_lim (hN : N.valid) (hV : V ⊆ H) (h : Inlay N V c B β) (i : Side) {x : ℝ} (hx : x ∈ bankOf N i) :
    (B x).re ∈ i.ray ∧ Tendsto B (𝓝[H] (x : ℂ)) (𝓝[H] (((B x).re : ℝ) : ℂ)) := by
  obtain ⟨h1, h2⟩ := N28_2P1.bankOf_sub hN i hx
  have hw := hN.2.2.2.2
  have hxo : x ∈ Ioo N.outer.l N.outer.r := ⟨hw.1.trans h1.1, h1.2.trans hw.2.1⟩
  have hxf : x ∈ N.outer.flat := Ioo_subset_Icc_self hxo
  have h0 : (0 : ℝ) ∈ N.outer.flat := ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
  have hB0 : (B (0 : ℝ)).re = 0 := by rw [Complex.ofReal_zero, h.zero, Complex.zero_re]
  have hre : B x = (((B x).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h.real x hxf)
  refine ⟨?_, ?_⟩
  · have h3 : 0 < i.sign * x := h2
    show 0 < i.sign * (B x).re
    cases i <;> simp only [Side.sign] at h3 ⊢
    · have := h.mono hN hxf h0 (by linarith : x < 0)
      simp only [hB0] at this
      linarith
    · have := h.mono hN h0 hxf (by linarith : 0 < x)
      simp only [hB0] at this
      linarith
  · obtain ⟨ε, hε, h4, -⟩ := N28_2P2b.base_ball hN.2.2.1 hxo
    have h5 : closure (points N.outer.inside) ∈ 𝓝[H] (x : ℂ) :=
      Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, fun w hw => subset_closure (h4 w hw.1 hw.2)⟩
    have h6 := (h.cont x (N37_3.mem_closure_points hN.2.2.1 hxf)).tendsto.mono_left
      (nhdsWithin_le_of_mem h5)
    rw [← hre]
    exact tendsto_nhdsWithin_iff.2 ⟨h6, eventually_nhdsWithin_of_forall fun z hz => h.maps hV hz⟩

/-- **The harmonic function read through an inlay** keeps its boundary values. -/
theorem bank_harm (hN : N.valid) (hV : V ⊆ H) (h : Inlay N V c B β) (k l r : ℝ) (i : Side) :
    BankVal N i (regular N.middle.inside (gap k l r ∘ B)) (i.select l r - i.sign * lam k) := by
  obtain ⟨hb, hbs⟩ := N28_2P1.bankOf_bump hN i
  have hc : ContinuousOn (gap k l r ∘ B) H := (continuousOn_gap k l r).comp h.holo.continuousOn (h.maps hV)
  have h1 : Tendsto (fun n => ∫ z, (gap k l r ∘ B) z * BankTest.bankFun (bumpIn (bankOf N i)) n z) atTop
      (𝓝 (i.select l r - i.sign * lam k)) := N28_2P1.bank_average hb hc fun x hx => by
    obtain ⟨h2, h3⟩ := side_lim hN hV h i (hbs hx)
    exact (gap_lim k l r i h2).comp h3
  refine h1.congr' ?_
  filter_upwards [N28_2P1.coe_bankTest hb (N28_2P1.middle_near hN i)] with n hn
  rw [N25_2.regular_apply ((hc.mono (N25_6Fin.middle_le hN)).locallyIntegrableOn N.middle.inside.isOpen.measurableSet), hn]

/-- The boundary values of a field from those of its first part. -/
theorem bank_of_reads (hN : N.valid) (hV : V ⊆ H) (h : Inlay N V c B β) (k l r : ℝ) {x : Curve} {g : HField}
    (hr : Reads k 0 .right N B β (x, g - regular hWin (gap k l r))) (i : Side) :
    BankVal N i (coordField N.middle.inside B β (chi k) g) (i.select l r) := by
  have h1 := hr.2 i
  rw [(N28_2P1.one_heights k 0 .right i (N28_2P1.sign_mem_ray i)).2] at h1
  have h2 := h1.add (bank_harm hN hV h k l r i)
  have h3 : i.sign * lam k * (1 + if i = Side.right then (0 : ℝ) else 0) + (i.select l r - i.sign * lam k) =
      i.select l r := by split_ifs <;> ring
  rw [h3] at h2
  have h4 := coord_add hN hV h (chi k) (continuousOn_gap k l r) (g - regular hWin (gap k l r))
  rw [sub_add_cancel] at h4
  rw [h4]
  exact h2

end

end Bnk

open Bnk

/-! ### The family -/

/-- **The boundary values of a flat field in an independent normalized chart**, in all inlays of a family at once. -/
theorem ae_flat {k : ℝ} (hk : flowing k) (l r : ℝ) {N : Nest} (hN : N.valid) {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {T : Set X} {V : T → Set ℂ} (hV : ∀ a, IsOpen (V a) ∧ V a ⊆ H)
    (hVm : MeasurableSet {q : T × ℂ | q.2 ∈ V q.1}) {C : Set (T × ℂ)} (hC : MeasurableSet C)
    (hC1 : ∀ a c c', (a, c) ∈ C → (a, c') ∈ C → c = c') :
    ∀ᵐ q ∂μ.prod (flat l r), ∀ (h : q.1 ∈ T) (c : ℂ), ((⟨q.1, h⟩ : T), c) ∈ C → ∀ (B : ℂ → ℂ) (β : ℂ → ℝ),
      Inlay N (V ⟨q.1, h⟩) c B β → BankVal N .left (coordField N.middle.inside B β (chi k) q.2) l ∧
        BankVal N .right (coordField N.middle.inside B β (chi k) q.2) r := by
  set w := Word.one .right 0 0 with hw
  have ho : w.ordered := (N4_6.ready_one .right (by norm_num)).1
  have hP : IsProbabilityMeasure (paired k w) := N4_1.isProbabilityMeasure_paired hk.1 ho
  obtain ⟨G, hG, hGp⟩ := N15_6.exists_fieldGraph hk.1 ho
  let S : HField → Curve × HField := fun g => (G (g - regular hWin (gap k l r)), g - regular hWin (gap k l r))
  have hGi : Measurable fun g : HField => (G g, g) := hG.prodMk measurable_id
  have hS : Measurable S := (hG.comp (N25_2.measurable_sub_fld _)).prodMk (N25_2.measurable_sub_fld _)
  have hlaw : (flat l r).map S = paired k w := by
    have h1 : (flat l r).map S = (w.field k).map fun g => (G g, g) := by
      rw [← flat_law k l r, Measure.map_map hGi (N25_2.measurable_sub_fld _)]
      rfl
    rw [h1, ← N4_1.paired_snd' hk.1 ho, Measure.map_map hGi measurable_snd]
    conv_rhs => rw [← Measure.map_id (μ := paired k w)]
    refine Measure.map_congr (hGp.mono fun p hp => ?_)
    exact Prod.ext hp rfl
  have hfl := prob_flat l r
  have hprod : (μ.prod (flat l r)).map (Prod.map id S) = μ.prod (paired k w) := by
    rw [← Measure.map_prod_map _ _ measurable_id hS, Measure.map_id, hlaw]
  have key := ae_reads_on hk (show (-2 : ℝ) < 0 by norm_num) .right hN μ hV hVm hC hC1
  rw [← hw, ← hprod] at key
  filter_upwards [ae_of_ae_map (measurable_id.prodMap hS).aemeasurable key] with q hq h c hc B β hB
  have h1 := hq h c hc B β hB
  exact ⟨bank_of_reads hN (hV _).2 hB k l r h1 .left, bank_of_reads hN (hV _).2 hB k l r h1 .right⟩

end IGBlueprint.Lib.N28_2P9
