import IGBlueprint.Lib.N76_8FinRep
import IGBlueprint.Lib.N19_4FinInj

/-!
# Node 76.8: the law of the projected path is not reversible above eight

`ker_sym`: if the law of the curve is invariant under the inverted reversal and the curve determines the pair of walls, then the law of the curve
given the walls is invariant with exchanged walls. `crl_ne`: this would identify the critical chord with the unweighted chord, against 19.4.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N48_4Fin (Chd crd)
open IGBlueprint.Lib.N74_0Fin (meas_swapReversed)
open IGBlueprint.Lib.N74_3Fin (crl fr tl one one_eq fr_half crl_prob crl_half meas_fr std_of)
open IGBlueprint.Lib.N77_2Fin (ng ng_lifts meas_inv inv_invol)

variable {K : ℝ} {a c a' c' : Passage} {l l' : Lens}

/-! ### Kernels -/

theorem lint_push {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {F : Ω → X} (hF : AEMeasurable F P) {g : X → ℝ≥0∞}
    (hg : AEMeasurable g (P.map F)) {A : Set X} (hA : MeasurableSet A) : ∫⁻ ω in F ⁻¹' A, g (F ω) ∂P = ∫⁻ x, A.indicator g x ∂P.map F := by
  rw [←lintegral_indicator₀ (hF.nullMeasurableSet_preimage hA),lintegral_map' (hg.indicator hA) hF]
  rfl

/-- **A conditional law depends on the joint law only.** -/
theorem given_law {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F F' : Ω → X} {G G' : Ω → Y}
    {k : X → Measure Y} (h : Given P F' G' k) (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    (e : P.map (fun ω => (F' ω,G' ω)) = P.map fun ω => (F ω,G ω)) : Given P F G k := by
  obtain ⟨hF',hG',h1,h2,h3⟩ := h
  have e1 : P.map F' = P.map F := by
    have := congrArg (Measure.map Prod.fst) e
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hF'.prodMk hG'),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hF.prodMk hG)] at this
  refine ⟨hF,hG,e1 ▸ h1,e1 ▸ h2,fun A B hA hB => ?_⟩
  have h4 := h3 A B hA hB
  have k1 : ∀ {F₁ : Ω → X} {G₁ : Ω → Y}, AEMeasurable F₁ P → AEMeasurable G₁ P →
      P {ω | F₁ ω ∈ A ∧ G₁ ω ∈ B} = P.map (fun ω => (F₁ ω,G₁ ω)) (A ×ˢ B) := fun hF₁ hG₁ => by
    rw [Measure.map_apply_of_aemeasurable (hF₁.prodMk hG₁) (hA.prod hB)]; rfl
  have mB : AEMeasurable (fun x => k x B) (P.map F') := (Measure.measurable_coe hB).comp_aemeasurable h1
  rw [k1 hF' hG',e,lint_push hF' mB hA,e1] at h4
  rw [k1 hF hG]
  exact h4.trans (lint_push (g := fun x => k x B) hF (e1 ▸ mB) hA).symm

theorem swap_swap (z : DirectedPair) : swapReversed (swapReversed z) = z := Prod.ext (inv_invol _) (inv_invol _)

/-- Conditioning on the exchanged pair. -/
theorem given_swap {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → DirectedPair} {G : Ω → Y}
    {k : DirectedPair → Measure Y} (h : Given P F G k) : Given P (fun ω => swapReversed (F ω)) G fun z => k (swapReversed z) := by
  obtain ⟨hF,hG,h1,h2,h3⟩ := h
  have ms := meas_swapReversed
  have hs : AEMeasurable (fun ω => swapReversed (F ω)) P := ms.comp_aemeasurable hF
  have e : (P.map fun ω => swapReversed (F ω)).map swapReversed = P.map F := by
    rw [AEMeasurable.map_map_of_aemeasurable ms.aemeasurable hs]
    exact congrArg (fun f => P.map f) (funext fun ω => swap_swap (F ω))
  rw [←e] at h1 h2
  refine ⟨hs,hG,h1.comp_aemeasurable ms.aemeasurable,ae_of_ae_map ms.aemeasurable h2,fun A B hA hB => ?_⟩
  have := h3 (swapReversed ⁻¹' A) B (ms hA) hB
  simp only [swap_swap]
  exact this

/-- **The kernel of a reversible curve which determines its pair.** -/
theorem ker_sym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hP : StdAe P) {F : Ω → DirectedPair} {G : Ω → Curve}
    {ν : DirectedPair → Measure Curve} (h : Given P F G ν) (hJ : (P.map G).map invertedReverse = P.map G) (hr : ∀ᵐ ω ∂P, Rep (G ω) (F ω)) :
    (P.map F).map swapReversed = P.map F ∧ ∀ᵐ ω ∂P, ν (F ω) = (ν (swapReversed (F ω))).map invertedReverse := by
  have hF := h.1
  have hG := h.2.1
  obtain ⟨k,hk,hk1⟩ := N26_1Fin.inj_factor hP hG hF (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl)
    (E := {ω | Rep (G ω) (F ω)}) hr fun x hx y hy hxy => rep_uniq (A := G x) hx (by rw [hxy]; exact hy)
  have q1 : ∀ᵐ A ∂P.map G, Rep A (k A) := N26_1Fin.ae_push hP hG (q := fun A => Rep A (k A)) (by
    filter_upwards [hr,hk1] with ω h1 h2
    rwa [←h2])
  have q2 : ∀ᵐ A ∂P.map G, Rep (invertedReverse A) (k (invertedReverse A)) := by
    rw [←hJ] at q1
    exact ae_of_ae_map meas_inv.aemeasurable q1
  have q3 : ∀ᵐ ω ∂P, swapReversed (F ω) = k (invertedReverse (G ω)) := by
    filter_upwards [ae_of_ae_map hG (q1.and q2),hk1] with ω ⟨h1,h2⟩ h3
    rw [h3]
    exact rep_uniq (rep_turn h1) h2
  let Φ : Curve → DirectedPair × Curve := fun A => (k A,A)
  have hΦ : Measurable Φ := hk.prodMk measurable_id
  have e : P.map (fun ω => (swapReversed (F ω),invertedReverse (G ω))) = P.map fun ω => (F ω,G ω) := by
    have e1 : P.map (fun ω => (swapReversed (F ω),invertedReverse (G ω))) = P.map (Φ ∘ invertedReverse ∘ G) :=
      Measure.map_congr (q3.mono fun ω h => Prod.ext h rfl)
    have e2 : P.map (fun ω => (F ω,G ω)) = P.map (Φ ∘ G) := Measure.map_congr (hk1.mono fun ω h => Prod.ext h rfl)
    rw [e1,e2,←AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (meas_inv.comp_aemeasurable hG),
      ←AEMeasurable.map_map_of_aemeasurable meas_inv.aemeasurable hG,hJ,AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hG]
  have g3 := given_law (given_swap (N73_1Fin.given_map_right h meas_inv)) hF hG e
  refine ⟨?_,N27_1Fin.given_unique h g3 (std_of (P.map G))⟩
  have hs : AEMeasurable (fun ω => swapReversed (F ω)) P := meas_swapReversed.comp_aemeasurable hF
  have hR : AEMeasurable (fun ω => invertedReverse (G ω)) P := meas_inv.comp_aemeasurable hG
  have a1 : (P.map fun ω => (F ω,G ω)).map Prod.fst = P.map F := AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hF.prodMk hG)
  have a2 : (P.map fun ω => (swapReversed (F ω),invertedReverse (G ω))).map Prod.fst = P.map fun ω => swapReversed (F ω) :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hs.prodMk hR)
  have a3 : (P.map F).map swapReversed = P.map fun ω => swapReversed (F ω) := AEMeasurable.map_map_of_aemeasurable meas_swapReversed.aemeasurable hF
  exact a3.trans (a2.symm.trans ((congrArg (Measure.map Prod.fst) e).trans a1))

/-! ### Chords -/

theorem cd_crl (hK : 8 ≤ K) : ∀ᵐ b ∂crl K, Cd b := by
  have hc : -2 < crit K := by unfold crit; linarith
  have hfl : (criticalPair K).filling K := ⟨N7_1.legal_adj hc hc,fun s r hr => by
    unfold criticalPair
    rw [N5_3Fin.cum_adjacent _ _ s hr]; cases s <;> exact le_rfl⟩
  filter_upwards [N19_1Cor.fill_facts (by linarith) hfl] with b h
  have h1 := N48_4Fin.chd_of_facts h
  exact ⟨h1.sub,h1.st,h1.fn,fun v hv => ⟨h1.st' v ⟨hv.1,hv.2.le⟩,h1.fn' v ⟨hv.1.le,hv.2⟩⟩,h1.real⟩

theorem cd_bar (hK : 8 ≤ K) : ∀ᵐ b ∂bar K, Cd b := by
  have := crl_prob (K := K) (by linarith)
  rw [←crl_fr hK one_pos]
  exact N26_1Fin.ae_push (std_of (crl K)) (meas_fr one_pos).aemeasurable (q := Cd) ((cd_crl hK).mono fun b h => cd_turn h one_pos)

/-- **The two chords have different laws** above eight. -/
theorem crl_ne (hK : 8 < K) : crl K ≠ bar K := fun h => by
  have hK0 : 0 < K := by linarith
  have hc : 0 < crit K := by unfold crit; linarith
  rw [←adj_bare hK0] at h
  exact hc.ne' (N19_4Fin.adj_inj hK0 hc.le hc.le le_rfl le_rfl h).1

/-- **A lens determines the law of the chord from its projection.** -/
theorem one_law (hK : 8 ≤ K) (G : Gap a c l) (h1 : AEMeasurable (one l) (crl K)) (h2 : AEMeasurable (one l) (bar K))
    (e : (crl K).map (one l) = (bar K).map (one l)) : crl K = bar K := by
  have := crl_prob (K := K) (by linarith)
  have := bar_prob (K := K) (by linarith)
  obtain ⟨g,hg,h⟩ := N26_1Fin.inj_factor (std_of (crl K+bar K)) (F := one l) (h1.add_measure h2) (G := id) aemeasurable_id (c := id) (d := id)
    measurable_id measurable_id (ae_of_all _ fun _ => rfl) (E := {b | Cd b}) (ae_add_measure_iff.2 ⟨cd_crl hK,cd_bar hK⟩)
    fun b hb b' hb' hbb => one_inj G hb hb' hbb
  obtain ⟨k1,k2⟩ := ae_add_measure_iff.1 h
  have key : ∀ {m : Measure Curve}, AEMeasurable (one l) m → (∀ᵐ b ∂m, id b = g (one l b)) → m = (m.map (one l)).map g := fun {m} hm hb => by
    rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hm]
    exact Measure.map_id.symm.trans (Measure.map_congr hb)
  rw [key h1 k1,e,←key h2 k2]

/-- Two gaps with the same projected walls give the same projected chords. -/
theorem one_same {z : DirectedPair} (G : Gap a c l) (G' : Gap a' c' l') (h1 : a.lifts z.1) (h2 : c.lifts z.2) (h1' : a'.lifts z.1)
    (h2' : c'.lifts z.2) {b : Curve} (hb : b.trace ⊆ closure half) : one l b = one l' b := by
  obtain ⟨n,o,o',ea,ec⟩ := N74_3Fin.lifts_move G.str G'.str h1 h2 h1' h2'
  have h3 := N74_3Fin.lens_move ea ec G.str G.inc
  have hd : points (N36_2Fin.dl l n).dom = points l'.dom := by
    rw [N46_3Fin.dom_full G'.conn G'.inc,N74_3Fin.gap_move G.str ea ec,←N46_3Fin.dom_full G.conn G.inc]; rfl
  have h4 := N74_3Fin.chart_same G'.str h3 (N36_2Fin.scaled_dl.2 G.scl) G'.inc G'.scl hd
  rw [one_eq G.str G.inc hb,one_eq G'.str G'.inc hb]
  refine N1_2.ofFun_congr fun t ht => ?_
  rw [←h4 (fr_half hb t ht)]
  exact (N36_2Fin.expPacked_dk n _).symm

/-- The law of the critical chord between two projected walls. -/
def Hg (K : ℝ) (z : DirectedPair) (ν : Measure Curve) : Prop :=
  ∃ a c l, Gap a c l ∧ a.lifts z.1 ∧ c.lifts z.2 ∧ AEMeasurable (one l) (crl K) ∧ ν = (crl K).map (one l)

theorem hg_uniq (hK : 4 < K) {z : DirectedPair} {ν ν' : Measure Curve} (h : Hg K z ν) (h' : Hg K z ν') : ν = ν' := by
  obtain ⟨a,c,l,G,l1,l2,-,rfl⟩ := h
  obtain ⟨a',c',l',G',l1',l2',-,rfl⟩ := h'
  exact Measure.map_congr ((crl_half hK).mono fun b hb => one_same G G' l1 l2 l1' l2' hb)

/-- **No pair of walls** has a reversible law of the chord. -/
theorem no_sym (hK : 8 < K) {z : DirectedPair} {ν ν' : Measure Curve} (h : Hg K z ν) (h' : Hg K (swapReversed z) ν') : ν ≠ ν'.map invertedReverse := by
  intro e
  obtain ⟨a,c,l,G,l1,l2,m1,rfl⟩ := h
  obtain ⟨a',c',l',G',l1',l2',m2,rfl⟩ := h'
  have hK4 : 4 < K := by linarith
  have := crl_prob hK4
  obtain ⟨r,hr,Gt⟩ := G'.turn
  have t1 : (ng c').lifts z.1 := by have := ng_lifts l2'; rwa [show invertedReverse (swapReversed z).2 = z.1 from inv_invol _] at this
  have t2 : (ng a').lifts z.2 := by have := ng_lifts l1'; rwa [show invertedReverse (swapReversed z).1 = z.2 from inv_invol _] at this
  have hf := crl_fr hK.le hr
  have mf := meas_fr hr
  have h1 : ∀ᵐ b ∂crl K, one l (fr r b) = invertedReverse (one l' b) := by
    filter_upwards [cd_crl hK.le] with b hb
    have hb' := cd_turn hb hr
    rw [one_same G Gt l1 l2 t1 t2 hb'.sub]
    exact N74_3Fin.one_turn hr G'.str G'.inc hb.sub hb'.sub
  have h2 : AEMeasurable (fun b => one l (fr r b)) (crl K) := (meas_inv.comp_aemeasurable m2).congr (h1.mono fun _ h => h.symm)
  have h3 : AEMeasurable (one l) ((crl K).map (fr r)) := N77_1Fin.aem_of_comp (std_of (crl K)) mf.aemeasurable h2
  have h4 : (bar K).map (one l) = ((crl K).map (one l')).map invertedReverse := by
    rw [←hf,AEMeasurable.map_map_of_aemeasurable h3 mf.aemeasurable,AEMeasurable.map_map_of_aemeasurable meas_inv.aemeasurable m2]
    exact Measure.map_congr h1
  rw [hf] at h3
  exact crl_ne hK (one_law hK.le G m1 h3 (e.trans h4.symm))

end IGBlueprint.Lib.N76_8Fin
