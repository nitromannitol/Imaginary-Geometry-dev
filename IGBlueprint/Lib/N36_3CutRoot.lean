import IGBlueprint.S35Targets
import IGBlueprint.Lib.N36_3CutDefs
import IGBlueprint.Lib.N36_3Disk
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N36_3CutLevel
import IGBlueprint.Lib.N36_3CutAll
import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N36_3ProbeChange
import IGBlueprint.Lib.N7_4PassChart

/-!
# Node 36.3: transport of the usual tree at a cut

`cut_restart` (restart at a level in the cut domain), `probe_change` (change of probes of the bare
tree, for a seed list independent of the field) and `cut_transport` (the field seen in the cut
domain has the bare law, and late excursions of the usual tree are read from the bare tree).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

variable (K : ℝ) (z : SeedList)

/-- Strong Markov at the cut, coordinate change and target change. -/
theorem cut_restart (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K) (hz : inHalf z) (n : ℕ) :
    ∃ (b : ℝ) (R : Type) (_ : MeasurableSpace R) (E : HField → R) (T : HField → HField)
      (Y : R → SeedList) (Φ : R → Sph → Sph),
      b ∈ Ioo (1/((n:ℝ)+2)) (1/((n:ℝ)+1)) ∧
      AEMeasurable E ((cleWord K).field K) ∧ AEMeasurable T ((cleWord K).field K) ∧ Measurable Y ∧
      ((cleWord K).field K).map (fun h => (E h, T h)) =
        (((cleWord K).field K).map E).prod (Word.bare.field K) ∧
      (∀ᵐ r ∂((cleWord K).field K).map E, inHalf (Y r)) ∧
      ∀ᵐ h ∂(cleWord K).field K,
        ContinuousOn (Φ (E h)) (closure half) ∧
        MapsTo (Φ (E h)) (closure half) (closure half) ∧
        InjOn (Φ (E h)) half ∧
        (∀ x ∈ closure half \ half, Φ (E h) x ∉ Φ (E h) '' half) ∧
        gapAt (radialTarget K (cleWord K) (z 0) h) 2 (levelTime K z h b) = b ∧
        0 < levelTime K z h b ∧ levelTime K z h b ≤ cutTime K z h n ∧
        (∀ q, (radialTarget K (cleWord K) (z q) h).life = ⊤ ∧
          (radialTarget K (cleWord K) (z q) h).valid) ∧
        (∀ q, (radialTarget K .bare (Y (E h) q) (T h)).life = ⊤ ∧
          (radialTarget K .bare (Y (E h) q) (T h)).valid) ∧
        CutMatchAt K z h (levelTime K z h b) (T h) (Φ (E h)) (Y (E h)) := by
  have hK4 : 4 < K := hK.1
  have hu (q : ℕ) : z q ∈ H := hz.1.1 (mem_range_self _)
  have hint (q : ℕ) := N35_3.interiorGraph_of_branching hK4 (cle_branching K hK4) (hu q)
  have hagree := fun v' hv' u' hu' (hne : u' ≠ v') =>
    (h35 K (cleWord K) hK4 (cle_branching K hK4) half pole (pt 0) exchange
      IGBlueprint.Lib.N7_4.stripChart_exchange).2.2.2 v' hv' u' hu' hne
  exact cut_restart_of_pairs hK hz n fun m hm =>
    ae_pairAgree_cle hK4 (hu 0) (hu m) (Ne.symm hm) (hint 0) (hint m) hagree

/-- Change of probes in the bare tree, for a seed list independent of the field. -/
theorem probe_change (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K) (hz : inHalf z)
    {R : Type} [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ] (Y : R → SeedList)
    (hY : Measurable Y) (hμ : ∀ᵐ r ∂μ, inHalf (Y r)) :
    ∀ᵐ p ∂μ.prod (Word.bare.field K),
      (∀ q, (radialTarget K .bare (Y p.1 q) p.2).life = ⊤ ∧
        (radialTarget K .bare (Y p.1 q) p.2).valid) →
      ∀ a, occursAt K .bare 1 (Y p.1) p.2 a → ∃ b, occursAt K .bare 1 z p.2 b ∧
        ∀ l, completesAt K .bare 1 z p.2 b l → completesAt K .bare 1 (Y p.1) p.2 a l := by
  have hK4 : 4 < K := hK.1
  refine probe_change_of_pairs K hK4 z hz (fun u v hu hv huv => ?_) μ Y hY hμ
  have hagree := fun v' hv' u' hu' (hne : u' ≠ v') =>
    (h35 K Word.bare hK4 (bare_branching K hK4) half pole (pt 0) exchange
      IGBlueprint.Lib.N7_4.stripChart_exchange).2.2.2 v' hv' u' hu' hne
  refine ae_pairAgree (by linarith) Word.bare 1 hu hv huv
    (N35_3.interiorGraph_of_branching hK4 (bare_branching K hK4) hu)
    (N35_3.interiorGraph_of_branching hK4 (bare_branching K hK4) hv) hagree
    (Or.inr fun x hx => ⟨⟨1, by show 1 < 3; omega⟩, rfl, rfl, rfl, ?_⟩)
  change fullTurn - 2 * (x - ((0 : ℝ) : ℂ)).arg ∈ Ioo 0 (2 * π)
  have h0 : 0 < x.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hx.le) fun e => ?_
    exact hx.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  have h1 : x.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr hx.ne')
  rw [Complex.ofReal_zero, sub_zero, fullTurn]
  constructor <;> linarith

theorem cut_transport (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K) (hz : inHalf z)
    (n : ℕ) : ∃ T : HField → HField, AEMeasurable T ((cleWord K).field K) ∧
      ((cleWord K).field K).map T = Word.bare.field K ∧
      ∀ᵐ h ∂(cleWord K).field K, ∃ φ : Sph → Sph, ContinuousOn φ (closure half) ∧
        MapsTo φ (closure half) (closure half) ∧
        ∀ a, occursAt K (cleWord K) 2 z h a → Late K z h n a →
          ∃ b, occursAt K .bare 1 z (T h) b ∧
            ∀ l, completesAt K .bare 1 z (T h) b l →
              completesAt K (cleWord K) 2 z h a (l.map φ) := by
  obtain ⟨b, R, _, E, T, Y, Φ, -, hE, hT, hY, hlaw, hin, hgood⟩ := cut_restart K z h35 hK hz n
  have hK0 : (0 : ℝ) < K := by linarith [hK.1]
  have hprob : ∀ w : Word, w.branching K → IsProbabilityMeasure (w.field K) := fun w hw => by
    haveI := N4_1.isProbabilityMeasure_paired hK0 (w := w) hw.1.1
    rw [← N4_1.paired_snd' hK0 hw.1.1]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have := hprob (cleWord K) (cle_branching K hK.1)
  have := hprob .bare (bare_branching K hK.1)
  have : IsProbabilityMeasure (((cleWord K).field K).map E) := (Measure.isProbabilityMeasure_map_iff hE).2 inferInstance
  have hET : AEMeasurable (fun h => (E h, T h)) ((cleWord K).field K) := hE.prodMk hT
  refine ⟨T, hT, ?_, ?_⟩
  · have h1 := congrArg (Measure.map Prod.snd) hlaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hET] at h1
    simpa [Function.comp_def, Measure.map_snd_prod] using h1
  · have h1 := probe_change K z h35 hK hz _ Y hY hin
    rw [← hlaw] at h1
    filter_upwards [hgood, ae_of_ae_map hET h1,
      ae_of_ae_map hE hin] with h hg hp hi
    obtain ⟨hφ, hm, hinj, hbd, -, hc0, hcn, hr, hr', hM⟩ := hg
    refine ⟨Φ (E h), hφ, hm, fun a ha hl => ?_⟩
    obtain ⟨b', hb, h2⟩ := match_transport_at K z hK hz _ h (T h) _ _ hi hr hr' hφ hm hinj hbd hM
      a ha (late_lateAt hz (hr 0) hc0 hcn hl)
    obtain ⟨c, hc, h3⟩ := hp hr' b' hb
    exact ⟨c, hc, fun l hl' => h2 l (h3 l hl')⟩

end IGBlueprint.Lib.N36_3
