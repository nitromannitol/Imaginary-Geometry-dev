import IGBlueprint.Lib.N13_2FinJnt
import IGBlueprint.Lib.N13_2FinFlp
import IGBlueprint.S07

/-!
# Node 13.2: both passes under an inclusion

`walk_ac`: the image of the double pass along a wall `v` under an inclusion `E` of regions which agree on
the side of the walk is absolutely continuous with respect to the double pass along the image wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb Walk)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u v : Wall} {E : SphereMap} {T : ℝ ≃o ℝ} {a b : ℝ}

/-- The map on pairs of arcs given by a map of the closed half-plane. -/
def pmap (E : SphereMap) (ab : WalkPair) : WalkPair := (ab.1.map (E ∘ fold), ab.2.map (E ∘ fold))

theorem cont_fold (hE : ContinuousOn E (closure half)) : Continuous (E ∘ fold) :=
  hE.comp_continuous continuous_fold fold_mem

theorem measurable_pmap (hE : ContinuousOn E (closure half)) : Measurable (pmap E) :=
  ((N17_2Chart.continuous_mapCurve (cont_fold hE)).measurable.comp measurable_fst).prodMk
    ((N17_2Chart.continuous_mapCurve (cont_fold hE)).measurable.comp measurable_snd)

theorem map_fold {c : Curve} (hc : c.trace ⊆ closure half) : c.map (E ∘ fold) = c.map E :=
  N17_2Chart.map_congr hc fun z hz => by
    show E (fold z) = E z
    rw [fold_eq hz]

theorem ends_sub {x : St} {c : Curve} (hx : Inv k s u x) (hc : N8_1Fin.Ends s x c) :
    (arcOf x c).trace ⊆ closure half :=
  arc_sub hx (ends_walk hc)

/-- **Null values of linked double passes.** -/
theorem walk_zero (hk : ordinary k) (hE : Inc s E T a b) (hv : v.valid) (hu : u = mvU (reO s T) v)
    {φ : WalkPair → ℝ≥0∞} (n m : ℕ)
    (hg' : gd k s (ΨJ k s (φ ∘ pmap E) m v) (GJ k s (φ ∘ pmap E) m v) (fun _ => True) n (ini k s v))
    (hg : gd k s (ΨJ k s φ m u) (GJ k s φ m u) (fun _ => True) n (ini k s u))
    (h0 : WJ k s φ n m u = 0) : WJ k s (φ ∘ pmap E) n m v = 0 := by
  have hr0 : reO s T 0 = 0 := by rw [reO_apply, mul_zero, hE.zero, mul_zero]
  have huv : u.valid := by rw [hu]; exact mvU_valid hr0 hv
  refine pass_zero hk hE.emb (u := u) (v := v) ?_ n _ _ (inv_ini hv) (inv_ini huv)
    (link_ini hE hv hu) hg' hg h0
  intro x' x c' c hx' hx hc' hc he hA' hA hz
  obtain ⟨F, T₁, a₁, b₁, hF, hch, hem', hem, hval, hrem⟩ :=
    rem_link hk hE hu hx' hx hc' hc hA'.1 hA.1 he
  set A' := arcOf x' c' with hAd'
  set A := arcOf x c with hAd
  have hAs : A'.trace ⊆ closure half := ends_sub hx' hc'
  obtain ⟨T₂, a₂, b₂, hF₂, hinv⟩ := inc_exchange hF
  have hr1 : reO s T₁ 0 = 0 := by rw [reO_apply, mul_zero, hF.zero, mul_zero]
  have hflip : (remOf s u A).flip = mvU (reO s.opp T₂) (remOf s v A').flip := by
    rw [hrem]
    exact flip_mv hr1 hval hinv
  have hfv : (remOf s v A').flip.valid := flip_valid hval
  have hfu : (remOf s u A).flip.valid := by
    rw [hflip]
    exact mvU_valid (by rw [reO_apply, mul_zero, hF₂.zero, mul_zero]) hfv
  refine pass_zero hk hF₂.emb (s := s.opp) (u := (remOf s u A).flip) (v := (remOf s v A').flip) ?_ m _ _
    (inv_ini hfv) (inv_ini hfu) (link_ini hF₂ hfv hflip) hA'.2 hA.2 hz
  intro y' y d' d hy' hy hd' hd hde _ _ hzz
  set D' := arcOf y' d' with hDd'
  set D := arcOf y d with hDd
  have hDs : D'.trace ⊆ closure half := ends_sub hy' hd'
  show φ (pmap E (A', D'.map (ret s A' ∘ exchange))) = 0
  change φ (A, D.map (ret s A ∘ exchange)) = 0 at hzz
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hxm := N17_2Raw.mapsTo_exchange
  have hxc := N17_2Rev.continuous_exchange
  have hc1 : ContinuousOn (ret s A' ∘ exchange) (closure half) := hem'.cont.comp hxc.continuousOn hxm
  have hm1 : MapsTo (ret s A' ∘ exchange) (closure half) (closure half) := hem'.maps.comp hxm
  have hsub : (D'.map (ret s A' ∘ exchange)).trace ⊆ closure half := by
    rw [(N7_3Fin.map_facts hDs hc1).2.2]
    exact (image_mono hDs).trans hm1.image_subset
  have e1 : A'.map (E ∘ fold) = A := by rw [map_fold hAs, he]
  have e2 : (D'.map (ret s A' ∘ exchange)).map (E ∘ fold) = D.map (ret s A ∘ exchange) := by
    rw [map_fold hsub, hde, N17_2Chart.map_map hK hK hDs hc1 hm1 hE.emb.cont,
      N17_2Chart.map_map hK hK hDs hF₂.emb.cont hF₂.emb.maps
        (hem.cont.comp hxc.continuousOn hxm)]
    refine N17_2Chart.map_congr hDs fun z hz => ?_
    simp only [Function.comp_apply]
    rw [N3_2.exchange_exchange]
    exact hch _ (hxm hz)
  unfold pmap
  rw [e1, e2]
  exact hzz

/-- **Double passes under an inclusion of regions.** -/
theorem walk_ac (hk : ordinary k) (hE : Inc s E T a b) (hv : v.valid) :
    (directWalkLaw k s v).map (pmap E) ≪ directWalkLaw k s (mvU (reO s T) v) := by
  have hr0 : reO s T 0 = 0 := by rw [reO_apply, mul_zero, hE.zero, mul_zero]
  have hD' : Dbl k s v := dbl_of (base_of IGBlueprint.n7_3 hk hv)
  have hD : Dbl k s (mvU (reO s T) v) :=
    dbl_of (base_of IGBlueprint.n7_3 hk (mvU_valid hr0 hv))
  have hp := measurable_pmap hE.emb.cont
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have hφ : Measurable (N.indicator (1 : WalkPair → ℝ≥0∞)) := measurable_one.indicator hN
  unfold directWalkLaw at h0 ⊢
  rw [← lintegral_indicator_one hN, lintegral_map' hφ.aemeasurable hD.meas] at h0
  rw [← lintegral_indicator_one hN, lintegral_map hφ hp]
  change ∫⁻ a, (N.indicator (1 : WalkPair → ℝ≥0∞) ∘ pmap E) a ∂_ = 0
  rw [lintegral_map' (hφ.comp hp).aemeasurable hD'.meas]
  refine zero_of hk hD' (hφ.comp hp) fun n m => ?_
  exact walk_zero hk hE hv rfl n m (up_joint hk hD' (hφ.comp hp) n m).2 (up_joint hk hD hφ n m).2
    (low_zero hk hD hφ h0 n m)

end IGBlueprint.Lib.N13_2Fin
