import IGBlueprint.Lib.N72_4FinMir

/-!
# Node 72.4: `MirGiven`, and so `FibStep`

`given_pull`: a conditional law under a map of the space which keeps the information. `rec_mir`: the record of the reflected path is a measurable function of the
record of the path. `mirGiven`: the conditional law of the reflected pair after the collision. `fibStep`: **`FibStep`** from the used part of 72.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec rad T hK0 marked_ordered ae_all Used72_2 reflected mirN Rfl mark_rfl mir_rad measurable_mirN mirN_mirN T_mir rev_eq)
open IGBlueprint.Lib.N35_2Fin (Good)

section
variable {Ω Ω' X X' Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]

/-- **A conditional law under a map which keeps the information.** -/
theorem given_pull {P : Measure Ω} {Φ : Ω → Ω'} (hΦ : AEMeasurable Φ P) {F : Ω → X} (hF : AEMeasurable F P) {F' : Ω' → X'} {G' : Ω' → Y} {K' : X' → Measure Y}
    (h : Given (P.map Φ) F' G' K') {m : X → X'} {m' : X' → X} (hm : Measurable m) (hm' : Measurable m')
    (h1 : ∀ᵐ ω ∂P, F' (Φ ω) = m (F ω)) (h2 : ∀ᵐ ω ∂P, F ω = m' (F' (Φ ω))) :
    Given P F (fun ω => G' (Φ ω)) (fun z => K' (m z)) := by
  have e : (P.map F).map m = (P.map Φ).map F' := by
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hF, AEMeasurable.map_map_of_aemeasurable h.1 hΦ]
    exact Measure.map_congr (h1.mono fun ω hω => hω.symm)
  have h3 := h.2.2.1
  have h4 := h.2.2.2.1
  rw [← e] at h3 h4
  refine ⟨hF, h.2.1.comp_aemeasurable hΦ, h3.comp_aemeasurable hm.aemeasurable, ae_of_ae_map hm.aemeasurable h4, fun A B hA hB => ?_⟩
  have h5 := h.2.2.2.2 (m' ⁻¹' A) B (hm' hA) hB
  have hS : NullMeasurableSet (F' ⁻¹' (m' ⁻¹' A)) (P.map Φ) := h.1.nullMeasurableSet_preimage (hm' hA)
  have hG : NullMeasurableSet (G' ⁻¹' B) (P.map Φ) := h.2.1.nullMeasurableSet_preimage hB
  have hK : AEMeasurable (fun ω => K' (F' ω) B) (P.map Φ) := (Measure.measurable_coe hB).comp_aemeasurable (h.2.2.1.comp_aemeasurable h.1)
  have e1 : {ω | F' ω ∈ m' ⁻¹' A ∧ G' ω ∈ B} = F' ⁻¹' (m' ⁻¹' A) ∩ G' ⁻¹' B := rfl
  rw [e1, Measure.map_apply₀ hΦ (hS.inter hG), ← lintegral_indicator₀ hS, lintegral_map' (hK.indicator₀ hS) hΦ] at h5
  rw [← lintegral_indicator₀ (hF.nullMeasurableSet_preimage hA)]
  refine Eq.trans (measure_congr ?_) (h5.trans (lintegral_congr_ae ?_))
  · filter_upwards [h2] with ω hω
    refine propext ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    · show m' (F' (Φ ω)) ∈ A; rw [← hω]; exact h.1
    · show F ω ∈ A; rw [hω]; exact h.1
  · filter_upwards [h1, h2] with ω a1 a2
    by_cases hω : F ω ∈ A
    · rw [indicator_of_mem (show Φ ω ∈ F' ⁻¹' (m' ⁻¹' A) by show m' (F' (Φ ω)) ∈ A; rwa [← a2]), indicator_of_mem (show ω ∈ F ⁻¹' A from hω), a1]
    · rw [indicator_of_notMem (show Φ ω ∉ F' ⁻¹' (m' ⁻¹' A) by show ¬ m' (F' (Φ ω)) ∈ A; rwa [← a2]), indicator_of_notMem (show ω ∉ F ⁻¹' A from hω)]
end

/-! ### The records -/

/-- The word of the reflected record. -/
def mwd (n : ℕ) (b : CircleWord) (d : CircleWord) : CircleWord :=
  ⟨-d.w, List.ofFn fun i : b.Idx => (2 * π - (d.data.getD (n - 1 - i.val) (0, 0, 0)).1, b.ρ i, b.turns i)⟩

/-- The reflected record. -/
def mR (n : ℕ) (b : CircleWord) (z : Rec) : Rec :=
  (z.1, (fun s => -z.2.1.1 s, fun i s => if i < n then 2 * π - z.2.1.2.1 (n - 1 - i) s else z.2.1.2.1 i s, z.2.1.2.2), mwd n b z.2.2)

theorem measurable_mwd (n : ℕ) (b : CircleWord) : Measurable (mwd n b) := by
  refine measurable_iff_comap_le.2 ?_
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.1 (measurable_w.neg.prodMk (measurable_comap_iff.2 (Measurable.of_eval fun i => ?_)))
  show Measurable fun d : CircleWord => (List.ofFn fun i : b.Idx => (2 * π - (d.data.getD (n - 1 - i.val) (0, 0, 0)).1, b.ρ i, b.turns i))[i]?
  by_cases h : i < b.data.length
  · have e : (fun d : CircleWord => (List.ofFn fun i : b.Idx => (2 * π - (d.data.getD (n - 1 - i.val) (0, 0, 0)).1, b.ρ i, b.turns i))[i]?) =
        fun d => some (2 * π - (d.data.getD (n - 1 - i) (0, 0, 0)).1, b.ρ ⟨i, h⟩, b.turns ⟨i, h⟩) := by
      funext d; simp [h]
    rw [e]
    refine N21_3.measurable_some_comp (Measurable.prodMk ?_ measurable_const)
    have e2 : (fun d : CircleWord => d.data.getD (n - 1 - i) (0, 0, 0)) = fun d => (d.data[n - 1 - i]?).getD (0, 0, 0) := by
      funext d; exact List.getD_eq_getElem?_getD ..
    have h3 : Measurable fun d : CircleWord => d.data.getD (n - 1 - i) (0, 0, 0) := e2 ▸ (measurable_getD (0, 0, 0)).comp (measurable_data _)
    exact measurable_const.sub (measurable_fst.comp h3)
  · have e : (fun d : CircleWord => (List.ofFn fun i : b.Idx => (2 * π - (d.data.getD (n - 1 - i.val) (0, 0, 0)).1, b.ρ i, b.turns i))[i]?) = fun _ => none := by
      funext d; simp [h]
    rw [e]; exact measurable_const

theorem measurable_mR (n : ℕ) (b : CircleWord) : Measurable (mR n b) := by
  have h : Measurable fun ρ : Rec => ρ.2.1 := measurable_fst.comp measurable_snd
  have hV : ∀ i s, Measurable fun ρ : Rec => ρ.2.1.2.1 i s := fun i s =>
    (measurable_pi_apply s).comp ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp h)))
  refine measurable_fst.prodMk (Measurable.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)) ((measurable_mwd n b).comp (measurable_snd.comp measurable_snd)))
  · exact Measurable.of_eval fun s => ((measurable_pi_apply s).comp (measurable_fst.comp h)).neg
  · refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
    by_cases hi : i < n
    · simp only [hi, ite_true]; exact measurable_const.sub (hV _ s)
    · simp only [hi, ite_false]; exact hV _ s
  · exact measurable_snd.comp (measurable_snd.comp h)

theorem rec_mir {a b : CircleWord} (h : Rfl a b) (r : Radial) (t : ℝ≥0) : (mirN a.data.length r).record b t = mR a.data.length b (r.record a t) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show CircleWord.mk _ _ = CircleWord.mk _ _
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  have hi : a.data.length - 1 - i.val < a.data.length := (h.op i).isLt
  rw [h.mV]
  congr 2
  show _ = ((r.atCut a t).data.getD (a.data.length - 1 - i.val) (0, 0, 0)).1
  simp [Radial.atCut, List.getD_eq_getElem?_getD, hi]
  rfl

theorem rfl_symm {a b : CircleWord} (h : Rfl a b) : Rfl b a := by
  refine ⟨h.wb, h.wa, fun z hz => ?_, ?_⟩
  · rw [h.eq, List.mem_reverse, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact h.flat y hy
  · rw [h.eq, List.map_reverse, List.reverse_reverse, List.map_map]
    refine (List.map_id' _).symm.trans (List.map_congr_left fun z _ => ?_)
    obtain ⟨x, y, w⟩ := z
    show _ = (2 * π - (2 * π - x), y, w); rw [sub_sub_cancel]

/-! ### The conditional law -/

variable {p : ConeProfile}

theorem const_mir (hK : 0 < p.K) : p.C + (reflected p).C - (markedWord p).total * π / Real.sqrt p.K = 3 * period (dual p.K) / 2 := by
  rw [N72_3Fin.total_marked]
  have e : (reflected p).C = p.C := rfl
  have hl : lam p.K = π / Real.sqrt p.K := rfl
  rw [e]
  unfold ConeProfile.C
  rw [hl]; ring

/-- **The reflection takes the law of the pair to the law of the reflected pair.** -/
theorem mirror_law (hp : Fit p) : (markedLaw p).map (fun x => (mirN (markedWord p).data.length x.1, mf (3 * period (dual p.K) / 2) x.2)) = markedLaw (reflected p) := by
  have hq := N72_3Fin.fit_rfl hp
  obtain ⟨ε, hε, h1, -⟩ := ae_goodW hp
  obtain ⟨ε', hε', h1', -⟩ := ae_goodW hq
  have h := mirror_kernel (β := -p.b) (C := p.C) (C' := (reflected p).C) (hK0 hp) (mark_rfl p) (marked_ordered hp.1) (h1.not_killed hε) (h1'.not_killed hε')
    (mir_rad hp).symm
  rw [const_mir (hK0 hp)] at h
  exact h.symm

/-- **`MirGiven`.** -/
theorem mirGiven (h72 : Used72_2) : MirGiven := by
  intro p hp hq
  set c := 3 * period (dual p.K) / 2 with hc
  set n := (markedWord p).data.length with hn
  have hr := mark_rfl p
  let Φ : DiskPair → DiskPair := fun x => (reverseDriver p x.1, mf c x.2)
  let Φ' : DiskPair → DiskPair := fun x => (mirN n x.1, mf c x.2)
  have hΦ' : Measurable Φ' := ((measurable_mirN _).comp measurable_fst).prodMk ((meas_mf _).comp measurable_snd)
  have hfr : ∀ᵐ x ∂markedLaw p, x.1.frozen (markedWord p) := by
    have := N72_3Fin.ae_frozen hp ((ae_all h72 hp).mono fun r h => h.1.life)
    rw [← N72_3Fin.marginal hp] at this
    exact ae_of_ae_map (N72_3Fin.ae_fst hp) this
  have he : ∀ᵐ x ∂markedLaw p, Φ x = Φ' x := hfr.mono fun x hx => Prod.ext (rev_eq hx) rfl
  have hR : ∀ x, rcd (reflected p) (Φ' x) = mR n (markedWord (reflected p)) (rcd p x) := fun x => by
    show (mirN n x.1).record _ (T (reflected p) (mirN n x.1)) = _
    rw [T_mir, rec_mir hr]; rfl
  have hR' : ∀ x, rcd p x = mR n (markedWord p) (rcd (reflected p) (Φ' x)) := fun x => by
    show _ = mR n _ ((mirN n x.1).record _ (T (reflected p) (mirN n x.1)))
    have h1 := rec_mir (rfl_symm hr) (mirN n x.1) (T (reflected p) (mirN n x.1))
    rw [hr.len, ← hn, mirN_mirN, T_mir] at h1
    rw [T_mir]
    exact h1
  have hG := given_fut h72 hq
  rw [← mirror_law hp] at hG
  have h1 := given_pull hΦ'.aemeasurable (measurable_rcd h72 hp) hG (measurable_mR n _) (measurable_mR n (markedWord p)) (ae_of_all _ hR) (ae_of_all _ hR')
  obtain ⟨ε, -, -, hg⟩ := ae_goodW hq
  have hg' : ∀ᵐ x ∂markedLaw p, Good (markedWord (reflected p)) ε p.K (p.b / Real.sqrt p.K) (Φ' x).1 := by
    rw [← N72_3Fin.marginal hq, ← mirror_law hp, Measure.map_map measurable_fst hΦ'] at hg
    have := ae_of_ae_map (measurable_fst.comp hΦ').aemeasurable hg
    have e : -(reflected p).b = p.b := neg_neg _
    rw [e] at this
    exact this
  refine ⟨Φ, mwd n (markedWord (reflected p)), ε, fun x g h => Prod.ext rfl (mf_unique h).symm, fun d => rfl, ?_, ?_⟩
  · have e : -(reflected p).b = p.b := neg_neg _
    rw [e] at h1
    refine ⟨h1.1, h1.2.1.congr (he.mono fun x hx => ?_), h1.2.2.1, h1.2.2.2.1, fun A B hA hB => ?_⟩
    · show fut (reflected p) (Φ' x) = fut (reflected p) (Φ x); rw [hx]
    · refine Eq.trans (measure_congr ?_) (h1.2.2.2.2 A B hA hB)
      filter_upwards [he] with x hx
      show (rcd p x ∈ A ∧ fut (reflected p) (Φ x) ∈ B) = (rcd p x ∈ A ∧ fut (reflected p) (Φ' x) ∈ B)
      rw [hx]
  · filter_upwards [he, hg'] with x hx h2
    rw [hx]
    exact ⟨(congrArg (fun z : Rec => z.2.2) (hR x)).symm, h2⟩

/-- **`FibStep`.** -/
theorem fibStep (h72 : Used72_2) : FibStep := fibStep_of h72 (mirGiven h72)

end IGBlueprint.Lib.N72_4Fin
