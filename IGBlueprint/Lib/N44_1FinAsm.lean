import IGBlueprint.Lib.N44_1FinExi
import IGBlueprint.Lib.N33_1FinDetRead
import IGBlueprint.Lib.N33_1FinDetMove
import IGBlueprint.Lib.N33_1FinDetChart
import IGBlueprint.Lib.N33_1FinAsm

/-!
# Node 44.1 from the steps

`realizes_of`: the area path in a bounded Jordan domain. `reverse_of`: the exchanged field. `of_steps`: the node from the steps, 43.3
and 43.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (arm flip inp)
open IGBlueprint.Lib.N33_1Fin (Grows)
open IGBlueprint.Lib.N22_1Fin (StdAe)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

variable {K : ℝ} {w : Word} {G : HGraph}

theorem closed_half : IsCompact (closure half) := isClosed_closure.isCompact

theorem chart_closure {U : Window} {x y : Sph} {f : SphereMap} (hf : StripChart f (onSphere U) x y) :
    f '' closure half = closure (onSphere U) := by
  refine Subset.antisymm (N19_2.image_closure_subset hf) (closure_minimal ?_ (closed_half.image_of_continuousOn hf.1.1.2).isClosed)
  rw [← hf.1.1.1.2.2.1.image_eq]
  exact image_mono subset_closure

/-- The arms of the filling have area zero. -/
theorem ae_null (S : All) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) (hK : 8 ≤ K) (hw : w.twoEnded K) {v : ℂ}
    (hv : v ∈ H) (s : Side) : ∀ᵐ g ∂w.field K, volume (H ∩ pt ⁻¹' (leg K w s v g).trace) = 0 := by
  have := prob K w
  refine S.null _ _ (aem_leg h43 hK hw hv s) v fun u hu huv => ?_
  filter_upwards [h44 K w v u hK hw hv hu, ae_shape h43 hK hw hu ∅] with g h1 h2 h3
  have h4 := (h1 s).1
  rw [ite_eq_right huv.symm] at h4
  have h5 : pt u ∈ (∅ : Set Sph) := by
    rw [← h4]; exact ⟨h3, 0, ⟨le_rfl, zero_le_one⟩, (h2 s.opp).2.1⟩
  exact h5

/-- What holds almost surely in the domain `U`. -/
theorem ae_in (S : All) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) (hK : 8 ≤ K) (hw : w.twoEnded K)
    (hG : Good K w G) {U : Window} {x y : Sph} {f : SphereMap} (hf : StripChart f (onSphere U) x y) :
    ∀ᵐ g ∂w.field K, Crosses (G g) ∧ Grows U ((G g).map f) ∧ ((G g).map f).trace = closure (onSphere U) := by
  obtain ⟨z₀, hz₀, -⟩ := list_through (v := Complex.I) (show 0 < Complex.I.im by simp)
  have hzH : ∀ i, z₀ i ∈ H := fun i => hz₀.1.1 ⟨i, rfl⟩
  have h1 := ae_all_iff.2 fun i => ae_all_iff.2 fun s : Side => ae_null S h43 h44 hK hw (hzH i) s
  filter_upwards [hG z₀ hz₀, h1] with g ⟨h2, h3⟩ h4
  have h5 := h3.cross
  refine ⟨h5, N33_1Fin.transportStep U x y f hf _ h5.2.2.subset (S.grow _ _ _ h2 h3 fun s i => h4 i s), ?_⟩
  rw [N19_2.trace_map_eq h5.2.2.subset hf.1.1.2, h5.2.2]
  exact chart_closure hf

/-- The area path gives the curve, through its values at rational times. -/
theorem curve_of_path {U : Window} {c d : Curve} (hc : ∃ a, areaClock U c a) (hd : ∃ a, areaClock U d a)
    (h : ∀ q : ℚ, areaPath U c q = areaPath U d q) : c = d := by
  have h1 : areaClock U c (areaPath U c) := Classical.epsilon_spec hc
  have h2 : areaClock U d (areaPath U d) := Classical.epsilon_spec hd
  have e : areaPath U c = areaPath U d :=
    Continuous.ext_on Rat.denseRange_cast h1.1 h2.1 (by rintro _ ⟨q, rfl⟩; exact h q)
  rw [← h1.2.2.2.1, ← h2.2.2.2.1, e]

theorem realizes_of (S : All) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) (hK : 8 ≤ K) (hw : w.twoEnded K)
    (hh : highOrder flip K w (highFill flip K w)) (hG : Good K w (highFill flip K w)) {U : Window} {x y : Sph} {f : SphereMap}
    (hb : Bornology.IsBounded (points U)) (hf : StripChart f (onSphere U) x y) : realizesHigh flip K w U f := by
  have := prob K w
  set G := highFill flip K w
  have hne := N33_1Fin.nonempty_of_chart hf
  have hin := ae_in S h43 h44 hK hw hG hf
  have hsub : ∀ {c : Curve}, Crosses c → c.trace ⊆ closure half := fun h => h.2.2.subset
  have hm : AEMeasurable (fun g => (G g).map f) (w.field K) := by
    have h1 := N17_2Chart.aemeasurable_map (P := (w.field K).map G) (g := f) closed_half hf.1.1.2 (by
      refine N22_1Fin.ae_map_of_ae' hh.1 (std K w) (N26_1Fin.stdAe_std _) ?_
      exact hin.mono fun g h => hsub h.1)
    exact h1.comp_measurable hh.1
  have hclock : ∀ᵐ g ∂w.field K, ∃! a, areaClock U ((G g).map f) a := hin.mono fun g h =>
    N33_1Fin.clockStep U hb hne _ (h.2.2.symm ▸ subset_closure) h.2.1
  have ha : AEMeasurable (areaPath U ∘ fun g => (G g).map f) (w.field K) := by
    obtain ⟨F, hF, hFe⟩ := hm
    have h1 : AEMeasurable (areaPath U) ((w.field K).map F) := by
      refine N33_1Fin.readStep U hb hne _ (N22_1Fin.ae_map_of_ae' hF (std K w) (N26_1Fin.stdAe_std _) ?_)
      filter_upwards [hin, hFe] with g h2 h3
      rw [← h3]; exact ⟨h2.2.2.symm ▸ subset_closure, h2.2.1⟩
    refine (h1.comp_measurable hF).congr ?_
    filter_upwards [hFe] with g h3
    exact congrArg (areaPath U) h3.symm
  have hchart := N33_1Fin.chartStep K U x y f hf
  -- the path gives the curve, and the curve gives the field
  have haG : Recovers (w.field K) (areaPath U ∘ fun g => (G g).map f) G := by
    let R : (ℝ → Sph) → ℚ → Sph := fun a q => a q
    have hR : Measurable R := measurable_pi_iff.2 fun q => measurable_pi_apply _
    have h1 : Recovers (w.field K) (areaPath U ∘ fun g => (G g).map f) (fun g => R (areaPath U ((G g).map f))) :=
      ⟨ha, R, hR, ae_of_all _ fun _ => rfl⟩
    refine N30_4Fin.Recovers.trans h1 ?_
    have : BorelSpace Sph := ⟨rfl⟩
    have : StandardBorelSpace Sph := inferInstance
    refine N32_3Fin.recovers_std (std K w) (hR.comp_aemeasurable ha) hh.1.aemeasurable (hin.and hclock) fun g h2 g' h3 he => ?_
    have h4 := curve_of_path h2.2.exists h3.2.exists fun q => congrFun he q
    obtain ⟨F, -, hF⟩ := hchart.1
    rw [← hF _ (hsub h2.1.1), ← hF _ (hsub h3.1.1), h4]
  have hai := N30_4Fin.Recovers.trans haG hh.2.1
  refine ⟨ha, hai, ?_, fun α hα => ?_, fun z hz => ?_⟩
  · filter_upwards [hin, hclock] with g h1 h2
    exact ⟨h1.2.2, h2, h1.2.1.1⟩
  · obtain ⟨hAm, B, hBm, hB⟩ := hchart.2 α hα
    have h1 : Recovers (w.field K) id (fieldIn U f α K) := ⟨aemeasurable_id, _, hAm, ae_of_all _ fun _ => rfl⟩
    have h2 : Recovers (w.field K) (fieldIn U f α K) id := ⟨hAm.aemeasurable, B, hBm, ae_of_all _ fun g => hB g⟩
    have h3 : Recovers (w.field K) id (areaPath U ∘ fun g => (G g).map f) := by
      obtain ⟨F, hF, hFe⟩ := ha
      exact ⟨aemeasurable_id, F, hF, hFe.mono fun _ h => h.symm⟩
    exact ⟨N30_4Fin.Recovers.trans h2 h3, N30_4Fin.Recovers.trans hai h1⟩
  · filter_upwards [hin, hG z hz] with g h1 h2
    have h3 := S.agree U x y f hb hf z hz (G g) h1.1 h2.2.visits h1.2.1
    rw [h2.2.order] at h3
    exact h3

/-! ### The exchanged field -/

theorem neg_inv_seeds {z : SeedList} (hz : inHalf z) : inHalf fun i => -(z i)⁻¹ := by
  have hH : ∀ v ∈ H, -v⁻¹ ∈ H := fun v hv => by
    obtain ⟨u, hu, he⟩ := N17_2Raw.mapsTo_exchange_half ⟨v, hv, rfl⟩
    rw [N33_1Fin.exchange_pt (fun h => by subst h; exact lt_irrefl _ (show 0 < (0 : ℂ).im from hv))] at he
    exact OnePoint.coe_injective he ▸ hu
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  have hne : ∀ v ∈ H, v ≠ 0 := fun v hv h => by subst h; exact lt_irrefl _ (show 0 < (0 : ℂ).im from hv)
  refine ⟨⟨?_, fun v hv => ?_⟩, fun i j h => hz.2 (inv_injective (neg_injective h))⟩
  · rintro _ ⟨i, rfl⟩; exact hH _ (hzH i)
  · have h1 : ContinuousAt (fun v : ℂ => -v⁻¹) (-v⁻¹) := (continuousAt_inv₀ (hne _ (hH v hv))).neg
    have h2 : -(-v⁻¹)⁻¹ = v := by rw [inv_neg, inv_inv, neg_neg]
    rw [mem_closure_iff_nhds]
    intro O hO
    rw [← h2] at hO
    obtain ⟨_, h3, i, rfl⟩ := mem_closure_iff_nhds.1 (hz.1.2 (hH v hv)) _ (h1 hO)
    exact ⟨_, h3, i, rfl⟩

theorem reverse_of (S : All) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) (hK : 8 ≤ K) (hw : w.twoEnded K)
    {U : Window} {x y : Sph} {f : SphereMap} (hb : Bornology.IsBounded (points U)) (hf : StripChart f (onSphere U) x y) :
    reverseHigh flip K w U f := by
  obtain ⟨z, hz, -⟩ := list_through (v := Complex.I) (show 0 < Complex.I.im by simp)
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  have hz' := neg_inv_seeds hz
  obtain ⟨hj, hlaw, -⟩ := h43 K w U x y f _ ∅ hK hw (hzH 0) hb hf
  refine ⟨hlaw, ?_⟩
  have h1 := (highFill_spec S h43 h44 hK hw).2
  have h2 := (highFill_spec S h43 h44 hK hj).2
  have h3 := h2 _ hz'
  rw [← hlaw.2] at h3
  have hex := ae_all_iff.2 fun i => (h43 K w U x y f _ ∅ hK hw (hzH i) hb hf).2.2.2.2
  have hin := ae_in S h43 h44 hK hw h1 hf
  filter_upwards [h1 z hz, ae_of_ae_map hlaw.1 h3, hex, hin] with g ⟨a1, a2⟩ ⟨b1, b2⟩ c hin
  have e1 : ∀ s i, legs K (w.complement K) (fun i => -(z i)⁻¹) (exchangeSigned K g) s i = (legs K w z g s.opp i).map exchange :=
      fun s i => by
    have h4 := (c i s.opp).2.1.2.1
    rw [show s.opp.opp = s by cases s <;> rfl] at h4
    refine Eq.trans ?_ h4.symm
    show (arm flip (atLabel K (w.complement K) (-(z i)⁻¹) (exchangeSigned K g)) s).path = _
    unfold atLabel exchangeSigned
    rw [neg_neg]
    rfl
  have e2 := S.turn _ _ _ _ _ _ a1 a2 b1 b2 (fun _ => rfl) e1
  refine ⟨e2, fun t => ?_⟩
  have hs := a2.cross.2.2.subset
  have hs' := b2.cross.2.2.subset
  have e3 : (highFill flip K (w.complement K) (exchangeSigned K g)).map (f ∘ exchange) = ((highFill flip K w g).map f).rev := by
    rw [← N17_2Chart.map_map closed_half closed_half hs' N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
      hf.1.1.2, e2, N3_2.rev_map closed_half hs hf.1.1.2]
  rw [e3]
  exact N33_1Fin.revStep U _ (N33_1Fin.clockStep U hb (N33_1Fin.nonempty_of_chart hf) _ (hin.2.2.symm ▸ subset_closure) hin.2.1) t

/-- **Node 44.1 from the steps, 43.3 and 43.4.** -/
theorem of_steps (S : All) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) : Statement flip := by
  intro K w U a b f hK hw hb hf
  obtain ⟨h1, h2⟩ := highFill_spec S h43 h44 hK hw
  exact ⟨h1, fun G hG => highOrder_unique S hG h1, realizes_of S h43 h44 hK hw h1 h2 hb hf,
    reverse_of S h43 h44 hK hw hb hf⟩

end IGBlueprint.Lib.N44_1Fin
