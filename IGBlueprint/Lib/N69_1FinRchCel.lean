import IGBlueprint.Lib.N69_1FinRchRnd
import IGBlueprint.Lib.N69_1FinCel

/-!
# Node 69.1 for any alphabet: all gaps at once have good cells

As `N69_1FinPas` and `N69_1FinCel`. `carries_efl`: the charts read from the codes carry measurable curves to measurable curves. **`cell_ae`**: for almost every
field, all gaps before the boundary have a cell in which `GapGood` holds for the alphabet.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Rch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (planOf)
open IGBlueprint.Lib.N57_2Fin (Jc Gc Gc_half good_of)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)
open IGBlueprint.Lib.N77_3Fin (HP ext ext_eq)
open IGBlueprint.Lib.N69_1Fin (Prg run_at same_prg Jw Cx Crl Fy rh Okx Efld charts_efl Fib prZ meas_prZ Drw null_ev exists_code_choice meas_crl Gp wall_inh wall_graph plan_congr chart_congr gen_empty isComp_sub)

section Carry
variable {u : ℂ}
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] IGBlueprint.curveTopology

theorem carries_efl {Ω : Type} [MeasurableSpace Ω] {c : Ω → Cx} (hc : Measurable c) (h : ∀ ω, Okx u (c ω)) : Carries fun ω => Fy (c ω) := by
  intro ρ X hX hs
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have h2 := CurveBorel.continuous_ofRaw.measurable.comp (N4_6RandomMap.measurable_rawImage hK ⟨pt 0, N9_8.realPt_mem_closure_half 0⟩)
  have h3 : AEMeasurable (fun p : Ω × HField => ((c p.1).2, X p)) ρ := (hc.snd.comp measurable_fst).aemeasurable.prodMk hX
  refine (h2.comp_aemeasurable h3).congr ?_
  filter_upwards [hs] with p hp
  have h1 : rh (c p.1) = 1 := by obtain ⟨L, R, n, h4⟩ := h p.1; exact h4.one
  have e : ∀ q ∈ closure half, Fy (c p.1) q = ext (c p.1).2 q := fun q _ => by
    unfold Fy; rw [h1]
    have : dilation 1 q = q := by
      induction q using OnePoint.rec with
      | infty => rfl
      | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; rw [Complex.ofReal_one, one_mul]
    show ext _ (dilation 1 q) = _
    rw [this]
  exact N4_6RandomMap.rawImage_eq hK ((N77_3Fin.ext_cont _).continuousOn.congr e) (fun z => ((e z z.2).trans (ext_eq _ z.2)).symm) hp

end Carry

variable {A : Set ℝ} [Alph A] {D : HitBook} {K : ℝ} {u : ℂ} {w : Word} {F F' : SphereMap} {μ : Measure HField} {Z : HField → BankPair} {X : HField → Curve}
  {κ : BankPair → Measure HField}

/-- What holds for almost every field in the half-plane, for a map of the half-plane. -/
def Fine (A : Set ℝ) (D : HitBook) (K : ℝ) (Q : HField → Prop) (F : SphereMap) (h : HField) : Prop :=
  GapGood A D K F h ∧ (∀ q ∈ Pool A, Prg K (planOf q D F) (centeredOut (dual K) h)) ∧ Q h ∧ (Gc K h).trace ⊆ closure half

/-- **The good set of pairs.** -/
theorem good_set (h42 : Open42_2) (hK : narrow K) (hu : u ∈ H) (ν : Measure (Curve × Curve)) [IsFiniteMeasure ν] {c : Curve × Curve → Cx} (hc : Measurable c)
    (h : ∀ z, Okx u (c z)) {Q : HField → Prop} (hQ : ∀ᵐ h ∂Jc K, Q h) :
    ∃ S : Set ((Curve × Curve) × HField), MeasurableSet S ∧ (∀ᵐ z ∂ν, ∀ᵐ h ∂Jc K, (z, h) ∈ S) ∧ ∀ p ∈ S, Fine A D K Q (Fy (c p.1)) p.2 := by
  have := N7_1F.isProb_word K (criticalPair K)
  have hF := charts_efl hc h
  have hC : ∀ᵐ z ∂ν, Chart (Fy (c z)) := Eventually.of_forall fun z => by obtain ⟨L, R, n, h2⟩ := h z; exact h2.chart
  have a1 := good_prod (A := A) (D := D) h42 hK ν hF hC (carries_efl hc h)
  have a2 := (ways (A := A) (D := D) hK.1 ν hF hC).1
  have a3 : ∀ᵐ p ∂ν.prod (Jw K), Q p.2 ∧ (Gc K p.2).trace ⊆ closure half := Measure.quasiMeasurePreserving_snd.ae (hQ.and (Gc_half hK))
  obtain ⟨S, h1, h2, h3⟩ := (a1.and (a2.and a3)).exists_measurable_mem
  exact ⟨S, h2, Measure.ae_ae_of_ae_prod h1, fun p hp => h3 p hp⟩

/-- **All gaps at once.** -/
theorem typ_step [IsProbabilityMeasure μ] (h42 : Open42_2) (hK : narrow K) (hu : u ∈ H) (hZ : AEMeasurable Z μ) (hX : AEMeasurable X μ) (hG : Given μ Z id κ)
    {Q : HField → Prop} (hQ : ∀ᵐ h ∂Jc K, Q h) (n : ℕ) : ∀ᵐ g ∂μ, ∀ C d, Fib K u Z X κ n g C d →
      ∃ y, Crl u (Z g .left) (Z g .right) n y ∧ Fine A D K Q (Fy y) (d.coverField K u g) ∧ C.piece (X g) = (Gc K (d.coverField K u g)).map (d.f ∘ exchange) := by
  have hne : Nonempty HField := μ.nonempty_of_neZero
  have mp : AEMeasurable (fun g => prZ (Z g)) μ := meas_prZ.comp_aemeasurable hZ
  obtain ⟨G, hG1, hG2⟩ := exists_code_choice u n (μ.map fun g => prZ (Z g))
  have b1 := ae_of_ae_map mp hG2
  set M : Set (Curve × Curve) := {z | Crl u z.1 z.2 n (G z)} with hM
  have mM : MeasurableSet M := (meas_crl u n).preimage (measurable_id.prodMk hG1)
  rcases M.eq_empty_or_nonempty with hM0 | ⟨z₀, hz₀⟩
  · filter_upwards [b1] with g h1 C d hF
    have h2 : prZ (Z g) ∈ M := h1 hF.gp.code
    rw [hM0] at h2; exact h2.elim
  set c : Curve × Curve → Cx := fun z => if z ∈ M then G z else G z₀ with hc
  have mc : Measurable c := Measurable.ite mM hG1 measurable_const
  have hok : ∀ z, Okx u (c z) := fun z => by
    by_cases hz : z ∈ M
    · rw [hc]; simp only [ite_eq_left hz]; exact ⟨_, _, _, hz⟩
    · rw [hc]; simp only [ite_eq_right hz]; exact ⟨_, _, _, hz₀⟩
  obtain ⟨S, mS, hS, hS'⟩ := good_set (A := A) (D := D) h42 hK hu (μ.map fun g => prZ (Z g)) mc hok hQ
  have b2 := ae_of_ae_map mp hS
  have b3 : ∀ᵐ g ∂μ, ∀ᵐ y ∂κ (Z g), Z y = Z g := by
    have h1 : ∀ᵐ x ∂μ.map Z, ∀ᵐ y ∂κ x, hZ.mk Z y = x := N64_6Fin.fib_pair hG (S := {q | hZ.mk Z q.2 = q.1})
      (measurableSet_eq_fun (hZ.measurable_mk.comp measurable_snd) measurable_fst) (hZ.ae_eq_mk.mono fun g hg => hg.symm)
    filter_upwards [ae_of_ae_map hZ (h1.and (N61_2Fin.ae_fib hG hZ.ae_eq_mk))] with g ⟨h2, h3⟩
    filter_upwards [h2, h3] with y h4 h5
    exact h5.trans h4
  have key : ∀ k : ℤ, ∀ᵐ g ∂μ, (∃ C d, Fib K u Z X κ n g C d ∧ prZ (Z g) ∈ M ∧ ∀ g', d.coverField K u g' = Efld K u k (c (prZ (Z g))) g') →
      g ∈ {g | (prZ (Z g), Efld K u k (c (prZ (Z g))) g) ∈ S ∧ Drw K (c (prZ (Z g))) (X g) (Efld K u k (c (prZ (Z g))) g)} := fun k => by
    refine N36_2Fin.of_cond hG (null_ev hu hZ hX mc hok k mS) ?_
    filter_upwards [b2, b3] with g h2 h3 ⟨C, d, hF, hm, he⟩
    have hy : Crl u (Z g .left) (Z g .right) n (c (prZ (Z g))) := by rw [hc]; simp only [ite_eq_left hm]; exact hm
    have h4 := h2.and (Gc_half hK)
    rw [← hF.good.law.2] at h4
    filter_upwards [h3, ae_of_ae_map hF.good.law.1 h4, hF.good.chord] with g' e1 ⟨e2, e3⟩ e4
    show (prZ (Z g'), _) ∈ S ∧ Drw K _ (X g') _
    rw [e1, ← he g']
    refine ⟨e2, ?_⟩
    unfold Drw
    rw [mapOn_eq e3, (hF.gp.code_ends hy).1, (hF.gp.code_ends hy).2]
    exact e4.trans (N60_4Fin.map_congr fun x hx => hF.gp.same1 hy (N17_2Raw.mapsTo_exchange (e3 hx)))
  filter_upwards [b1, ae_all_iff.2 key] with g h1 h2 C d hF
  have hm : prZ (Z g) ∈ M := h1 hF.gp.code
  have hy : Crl u (Z g .left) (Z g .right) n (c (prZ (Z g))) := by rw [hc]; simp only [ite_eq_left hm]; exact hm
  obtain ⟨k, hk⟩ := hF.gp.field hu hF.lft hy
  obtain ⟨h3, h4⟩ := h2 k ⟨C, d, hF, hm, hk K⟩
  rw [← hk K g] at h3 h4
  have h5 := hS' _ h3
  refine ⟨_, hy, h5, ?_⟩
  unfold Drw at h4
  rw [mapOn_eq h5.2.2.2, (hF.gp.code_ends hy).1, (hF.gp.code_ends hy).2] at h4
  exact h4.trans (N60_4Fin.map_congr fun x hx => (hF.gp.same1 hy (N17_2Raw.mapsTo_exchange (h5.2.2.2 hx))).symm)

theorem good_congr (hK : narrow K) (hF : Chart F) (e : EqOn F F' (closure half)) {Q : HField → Prop} {h : HField} (hf : Fine A D K Q F h) : GapGood A D K F' h := by
  have hF' := chart_congr hF e
  have e' := e.mono subset_closure
  have hP : ∀ q ∈ Pool A, Prg K (planOf q D F') (centeredOut (dual K) h) := fun q hq => plan_congr (D := D) e' q ▸ hf.2.1 q hq
  have hr : ∀ q ∈ Pool A, runG D K F' q h = runG D K F q h := fun q hq => by
    obtain ⟨N, a1, a2, a3⟩ := run_at hK.1 hF (hf.2.1 q hq)
    obtain ⟨M, b1, b2, b3⟩ := run_at hK.1 hF' (hP q hq)
    rw [← plan_congr (D := D) e' q] at b1 b2 b3
    have hE : N = M := le_antisymm (not_lt.1 fun h' => a3 M h' b2) (not_lt.1 fun h' => b3 N h' a2)
    rw [a1, b1, hE]
  have hw : ∀ q ∈ Pool A, wayG D K F' q h = wayG D K F q h := fun q hq => by unfold wayG; rw [hr q hq]
  have hf1 := hf.1
  refine ⟨fun q hq => hr q hq ▸ hf1.done q hq, fun q hq => hw q hq ▸ hf1.simple q hq, fun q hq => hw q hq ▸ hf1.start q hq, fun q hq => hw q hq ▸ hf1.finish q hq,
    fun q hq => hw q hq ▸ hf1.chord q hq, hf1.half, fun q hq θ i l ht hd => same_prg hK.1 hF' hq hP ht hd, hf1.dense.trans (closure_mono ?_)⟩
  refine iUnion₂_subset fun q hq => iUnion_subset fun hr' => ?_
  have h1 : q ∈ Fresh A D F' := by unfold Fresh at hq ⊢; rw [← e'.image_eq]; exact hq
  have h2 : q ∈ Pool A := ⟨hq.1.1, hq.1.2.1⟩
  have h3 : (wayG D K F' q h).map F' = (wayG D K F q h).map F := by
    rw [hw q h2]; exact N60_4Fin.map_congr fun x hx => (e (((hf1.chord q h2).trans hf1.half) hx)).symm
  rw [← h3] at hr'
  rw [← hw q h2]
  exact subset_iUnion₂_of_subset q h1 (subset_iUnion_of_subset hr' subset_rfl)

/-- **All gaps at once have good cells.** -/
theorem cell_ae (h66 : N50_1Fin.Open66_3) (h42 : Open42_2) (D : HitBook) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {Q : HField → Prop}
    (hQ : ∀ᵐ h ∂(criticalPair K).field K, Q h) : ∀ᵐ g ∂w.field K, ∀ x ∈ commonInterior (geometricBanks K w u g), ∀ C,
      Before (geometricBanks K w u g) C x → ∃ d, Cell A D K w u Q g C d := by
  have hprob : IsProbabilityMeasure (w.field K) := N15_8Fin.isProb_field K w
  obtain ⟨⟨l1, l2, l3⟩, ⟨κ, hG, hκ⟩, -⟩ := h66 K w u hK hw hu
  have T := ae_all_iff.2 fun n => typ_step (A := A) (D := D) h42 hK hu l1 l2 hG (Q := fun h => Q h ∧ jointGraph ((K, (wallB K).innerWord K), h) = Gc K h) (hQ.and (wall_graph hK)) n
  filter_upwards [T, l3, ae_of_ae_map l1 hκ] with g t ⟨sh, _⟩ ⟨e, he⟩ x hx C hC
  obtain ⟨hv, hl⟩ := he.1.1 C hC.1
  have ho := sh.2.2.2.2
  have hg := gen_empty hu ho.1 hx hC hv.1
  have hgood := good_of hK hv.2.2.2.1 hg hl (he.2.2.1.mono fun g h => h C hC.1)
  have gp : Gp u (geometricBanks K w u g) (fullLift K w u g) C (sInf {i | pt (planeList i) ∈ C.U}) (e C) :=
    ⟨ho.1.1, sh.1.2.1, ho.1.2.2.2 C hC.1, hC.1, ho.2.1.mono (N47_2Fin.disk_closed hC.1), ho.2.2.1.mono (subset_biUnion_of_mem (u := fun C : Chamber => C.U) hC.1),
      fun x hx hn => (isComp_sub (ho.2.2.2.1 C hC.1) hn).2 ⟨x, N47_2Fin.front_rim hC.1 hx, rfl⟩, rfl, hv.1, hv.2.1, hv.2.2.1.1⟩
  obtain ⟨y, hy, hf, hp⟩ := t _ C (e C) ⟨gp, hv.2.2.2.2.1, hgood⟩
  refine ⟨⟨(e C).f, (e C).turn, wallB K⟩, ⟨hv.1, hv.2.1, hv.2.2.1, wall_inh hK rfl hg, hv.2.2.2.2⟩, ?_, rfl, good_congr hK hy.chart (gp.same_cov hy) hf, hf.2.2.1.1⟩
  exact hp.trans (congrArg (fun c : Curve => c.map ((e C).f ∘ exchange)) hf.2.2.1.2.symm)

end IGBlueprint.Lib.N69_1Rch
