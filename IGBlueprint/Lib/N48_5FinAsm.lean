import IGBlueprint.Lib.N48_5FinDefs
import IGBlueprint.Lib.N37_3KerA
import IGBlueprint.Lib.N44_1FinCod
import IGBlueprint.Lib.N51_3FinShp
import IGBlueprint.Lib.N51_3FinNst
import IGBlueprint.Lib.N51_3FinInp
import IGBlueprint.Lib.N36_2FinTarEnd

/-!
# Node 48.5: the assembly

`treeStep_of`: the tour is the plain filling, from the three steps. `stopped_congr`: a stopped filling can be changed on a null set.
`statement_of`: the statement from the identification, 36.2 and 68.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_5Fin

open IGBlueprint IGBlueprint.Lib

/-- Two points which are visited once are visited at different times. -/
theorem prior_total {A : Curve} {v w : ℂ} (hvw : v ≠ w) (hv : N36_2Fin.Once A v) (hw : N36_2Fin.Once A w) : Prior A w v ↔ ¬ Prior A v w := by
  have h : ∀ {x : ℂ}, N36_2Fin.Once A x → A.firstTime {pt x} ∈ A.times (pt x) := fun {x} ⟨t, ht, hu⟩ => by
    have e : A.times (pt x) = {t} := Subset.antisymm (fun s hs => hu s hs) (singleton_subset_iff.2 ht)
    have : A.firstTime {pt x} = t := by
      show sInf _ = t
      have e' : {s ∈ unitInterval | A.run s ∈ ({pt x} : Set Sph)} = {t} := e
      rw [e', csInf_pair]; exact inf_eq_right.2 ht.1.2
    rw [this]; exact ht
  have hne : A.firstTime {pt v} ≠ A.firstTime {pt w} := fun e => by
    have h1 := (h hv).2
    have h2 := (h hw).2
    rw [e] at h1
    exact hvw (OnePoint.coe_injective (h1.symm.trans h2))
  constructor
  · intro h1 h2; exact lt_asymm h1 h2
  · intro h1; exact lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hne)

/-- A list of seeds which contains two given points. -/
theorem list_two {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) : ∃ z : SeedList, inHalf z ∧ ∃ i j, z i = v ∧ z j = w := by
  obtain ⟨d, hd⟩ := N51_3Fin.exists_inHalf
  have hc : (range d ∪ {v, w}).Countable := (countable_range d).union (Set.toFinite _).countable
  obtain ⟨z, hz, hr⟩ := N51_3Fin.list_of hc (union_subset hd.1.1 (by rintro x (rfl | rfl); exacts [hv, hw]))
    (hd.1.2.trans (closure_mono subset_union_left))
  obtain ⟨i, hi⟩ : v ∈ range z := by rw [hr]; exact Or.inr (Or.inl rfl)
  obtain ⟨j, hj⟩ : w ∈ range z := by rw [hr]; exact Or.inr (Or.inr rfl)
  exact ⟨z, hz, i, j, hi, hj⟩

/-- Almost every pair is off the diagonal. -/
theorem pair_ne : ∀ᵐ p ∂HA.prod HA, p.1 ≠ p.2 :=
  (Measure.AbsolutelyContinuous.prod Measure.absolutelyContinuous_restrict Measure.absolutelyContinuous_restrict).ae_le N36_2Fin.Fub.ne_ae

/-- Three null sets in the order `v`, `w`, `g` give almost every pair. -/
theorem ae_pair {P : Measure HField} [SFinite P] {E : Set ((ℂ × ℂ) × HField)} (hE : MeasurableSet E)
    (h : ∀ᵐ v ∂HA, ∀ᵐ w ∂HA, ∀ᵐ g ∂P, ((v, w), g) ∈ E) : ∀ᵐ p ∂HA.prod HA, ∀ᵐ g ∂P, (p, g) ∈ E :=
  (Measure.ae_prod_iff_ae_ae (N49_2Fin.ae_meas hE)).2 h

/-- The cell at `w` has the point `v`, then the cell at `v` has the point `w`. -/
theorem cell_symm (h35 : Open35_3) (h49 : N49_2Fin.Stm49_2) {K : ℝ} (hK : narrow K) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) :
    ∀ᵐ g ∂Word.bare.field K, pt w ∈ Fusion.cell (fusedAt K .bare g v) → pt v ∈ Fusion.cell (fusedAt K .bare g w) := by
  obtain ⟨e, he⟩ := N51_3Fin.exists_good
  obtain ⟨z, hz, i, j, rfl, rfl⟩ := list_two hv hw
  have hI := N51_3Fin.inputs_of h35 h49
  have hb := N36_2Fin.bare_branching (K := K) hK.1
  have h5 := ((hI.2.2.1 K .bare e hK hb he).1.2.1 (z i) hv).2.2 (z j) hw
  filter_upwards [h5, N51_1Fin.cell_of_past hI.1 hK hb hv hw, N51_1Fin.Tre.list_ae hI.1 hK hb he hv] with g a b c h
  rw [← b (a h).1.2.1]
  exact c.1.mem

/-- **The identification**, from the steps. -/
theorem treeStep_of (S : N36_2Fin.Steps) (h49 : N49_2Fin.Stm49_2) (s1 : PairStep) (s2 : CellStep) (s3 : TourStep) : TreeStep := by
  intro K hK G hG
  have hS := N49_2Fin.steps_of S
  obtain ⟨e, he⟩ := N51_3Fin.exists_good
  have hP := (S.repaired K hK.1).1.1
  have h1 := s1 hS K hK
  have hsw : MeasurePreserving Prod.swap (HA.prod HA) (HA.prod HA) := Measure.measurePreserving_swap
  have h2 := Measure.ae_ae_of_ae_prod ((h1.and (hsw.quasiMeasurePreserving.ae h1)).and (N49_2Fin.pairs_mem.and pair_ne))
  have hin : ∀ z, inHalf z → ∀ᵐ g ∂Word.bare.field K, ∀ i, N67_2Fin.inserted RF (fusedAt K .bare g (z i)) (G g) := fun z hz => by
    filter_upwards [hG.2 e he z hz] with g h4
    obtain ⟨Z, v, T, -, -, -, -, h, -⟩ := h4
    exact fun i => (h i).2.1
  have key : ∀ᵐ v ∂HA, ∀ᵐ w ∂HA, ∀ᵐ g ∂Word.bare.field K, (Prior (G g) w v ↔ Prior (plainFill K g) w v) := by
    filter_upwards [h2, N36_2Fin.Fub.HA_mem] with v a hv
    have hc := s2 S K hK G hG.1.1.1 v hv (by
      obtain ⟨z, hz, i, -, rfl, -⟩ := list_two hv hv
      filter_upwards [hin z hz, hG.1.1.2.2.2.2 z hz, hG.1.1.2.2.1] with g b1 b2 b3 using ⟨b1 i, b3.2.2.2.1, b2.1 i⟩)
    filter_upwards [a, hc] with w ⟨⟨a1, a2⟩, ⟨_, hw⟩, hne⟩ a3
    obtain ⟨z, hz, i, j, rfl, rfl⟩ := list_two hv hw
    filter_upwards [a1, a2, a3, s3 S.h35 h49 K hK z hz e he, hG.2 e he z hz, hG.1.1.2.2.2.2 z hz, hP.2.2.2.2 z hz, cell_symm S.h35 h49 hK hw hv]
      with g b1 b2 b3 h3 h4 h5 h6 h7
    have tA := prior_total hne (h5.1 i) (h5.1 j)
    have tP := prior_total hne (h6.1 i) (h6.1 j)
    change Prior (plainFill K g) (z j) (z i) ↔ Rule K (z i) (z j) g at b1
    change Prior (plainFill K g) (z i) (z j) ↔ Rule K (z j) (z i) g at b2
    by_cases a : pt (z j) ∈ Fusion.cell (fusedAt K .bare g (z i))
    · exact (b3 a).trans b1.symm
    refine ⟨fun h => ?_, fun h => h3 _ h4 h5 i j a (b1.1 h)⟩
    by_contra h'
    exact lt_asymm h (h3 _ h4 h5 j i (fun b => a (h7 b)) (b2.1 (not_not.1 fun h8 => h' (tP.2 h8))))
  have hmeas : MeasurableSet {q : (ℂ × ℂ) × HField | Prior (G q.2) q.1.2 q.1.1 ↔ Prior (plainFill K q.2) q.1.2 q.1.1} :=
    (((hG.1.1.1.comp measurable_snd).prodMk measurable_fst) N49_2Fin.meas_prior).iff
      (((hP.1.comp measurable_snd).prodMk measurable_fst) N49_2Fin.meas_prior)
  have h3 := (Measure.ae_ae_comm hmeas).1 (ae_pair hmeas key)
  filter_upwards [h3, hG.1.1.2.2.1, hP.2.2.1, N51_3Fin.sparse_ae hG.1.1.1 hG.1.1.2.2.2.2, N51_3Fin.sparse_ae hP.1 hP.2.2.2.2] with g a b c d e
  exact N36_2Fin.orderStep _ _ b.2.2.2.1 c.2.2.2.1 d e a

/-! ### Changes on null sets -/

theorem phys_congr {K : ℝ} {w : Word} {G G' : HGraph} (h : G =ᵐ[w.field K] G') {f : SphereMap} {U : Window}
    (hG : N36_2Fin.physicalFilling K w G f U) : N36_2Fin.physicalFilling K w G' f U := by
  have hY : (fun g => (G g).map f) =ᵐ[w.field K] fun g => (G' g).map f := h.mono fun g hg => by show (G g).map f = _; rw [hg]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hG
  refine ⟨h1.congr (hY.mono fun g hg => by show areaPath U _ = areaPath U _; rw [hg]), ?_, N37_3Kr.recovers_congr hY .rfl h3, fun a ha => ?_, fun v hv => ?_⟩
  · filter_upwards [h2, hY] with g a b using b ▸ a
  · exact ⟨N37_3Kr.recovers_congr hY .rfl (h4 a ha).1, N37_3Kr.recovers_congr .rfl hY (h4 a ha).2⟩
  · filter_upwards [h5 v hv, hY] with g a b using b ▸ a

theorem stopped_congr {K : ℝ} {w : Word} {G G' : HGraph} (h : G =ᵐ[w.field K] G') (hm : Measurable G') (hG : stoppedFilling K w G) :
    stoppedFilling K w G' := by
  obtain ⟨⟨⟨-, h1, h2, h3, h4⟩, h5⟩, h6⟩ := hG
  refine ⟨⟨⟨hm, N37_3Kr.recovers_congr h .rfl h1, ?_, fun v hv => ?_, fun z hz => ?_⟩, fun U a b f hU hf => phys_congr h (h5 U a b f hU hf)⟩,
    fun z hz => ?_⟩
  · filter_upwards [h2, h] with g a b using b ▸ a
  · filter_upwards [h3 v hv, h] with g a b using b ▸ a
  · filter_upwards [h4 z hz, h] with g a b using b ▸ a
  · filter_upwards [h6 z hz, h] with g a b using b ▸ a

/-! ### The statement -/

theorem profile_bare {K : ℝ} (hK : narrow K) : Word.bare.stoppedProfile K :=
  ⟨N36_2Fin.bare_legal, fun e r _ => by
    rw [show Word.bare.cum e r = 0 by cases e <;> rfl]; unfold avoid; exact ⟨by norm_num, by linarith [hK.1]⟩⟩

theorem rev_signed (K : ℝ) : exchangeSigned K = reverseSigned K := funext fun g => (N48_1Fin.rev_exch K g).symm

/-- The reversed plain filling, exchanged back. -/
theorem back (A : Curve) : ((A.map exchange).rev.rev.map exchange) = A := by
  rw [N14_1.rev_rev_curve, N15_8Fin.map_comp N17_2Rev.continuous_exchange N17_2Rev.continuous_exchange,
    N15_8Fin.map_ident _ (f := exchange ∘ exchange) fun q => N3_2.exchange_exchange q]

/-- **48.5** from the identification of the two fillings, 36.2 and 68.3. -/
theorem statement_of (h36 : N36_2Fin.Repaired36_2) (h51 : N68_3Fin.Open51_3 RF) (h68 : N68_3Fin.Statement RF) (hT : TreeStep) : Statement := by
  intro K hK
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨⟨hF, -⟩, -, hPh, -⟩ := h36 K hK.1
  have hm := hF.1
  obtain ⟨a1, -, -, a4⟩ := h68 K .bare hK (profile_bare hK)
  have hTr := hT K hK _ (h51 K .bare hK ⟨(profile_bare hK).1, fun e r hr => ((profile_bare hK).2 e r hr).2⟩)
  have hc : Word.bare.complement K = criticalPair K := N36_2Fin.bare_compl K
  have hw' : (criticalPair K).stoppedProfile K := ⟨N7_1.legal_adj (by unfold crit; linarith [hK.1]) (by unfold crit; linarith [hK.1]), fun e r hr => by
    rw [show (criticalPair K).cum e r = crit K by cases e; exacts [N7_1.cum_adj_left _ _ hr, N7_1.cum_adj_right _ _ hr]]; unfold avoid crit
    exact ⟨by linarith [hK.1], by linarith [hK.1]⟩⟩
  obtain ⟨b1, -, -, -⟩ := h68 K (criticalPair K) hK hw'
  rw [hc, rev_signed] at a4
  have hTm := N48_1Fin.meas_revSigned K
  have hpair : treeFill RF K (criticalPair K) =ᵐ[(criticalPair K).field K] pairedFill K := by
    have h1 : ∀ᵐ g ∂(criticalPair K).field K, ((treeFill RF K .bare (reverseSigned K g)).rev.map exchange) = treeFill RF K (criticalPair K) g ∧
        treeFill RF K .bare (reverseSigned K g) = plainFill K (reverseSigned K g) := by
      have h2 := a4.and hTr
      rw [← N48_1Fin.law_rev' hK0] at h2
      filter_upwards [ae_of_ae_map hTm.aemeasurable h2] with g hg
      rw [N48_1Fin.rev_rev] at hg; exact hg
    filter_upwards [h1] with g hg
    rw [← hg.1, hg.2]
    exact (N48_1Fin.rev_exchange _).symm
  have hmp : Measurable (pairedFill K) := N48_1Fin.meas_pairG hm
  refine ⟨N48_1Fin.real_of hK0 hm hF.2.1, stopped_congr hpair hmp b1, stopped_congr hTr hm a1, ae_of_all _ fun g => ?_, ae_of_all _ fun g => ?_⟩
  · show _ = ((plainFill K (reverseSigned K (reverseSigned K g))).map exchange).rev
    rw [N48_1Fin.rev_rev, N48_1Fin.rev_exchange]
  · exact back _

end IGBlueprint.Lib.N48_5Fin
