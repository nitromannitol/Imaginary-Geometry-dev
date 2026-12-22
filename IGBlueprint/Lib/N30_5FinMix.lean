import IGBlueprint.Lib.N30_5FinMixLoc

/-!
# Node 30.5: relative integers for mixed geometric schedules (`RelMixed`)

`pick`: countably many functions on Borel sets of records give one function. `exists_scenario`: a component of a sample whose
complete rays leave every compact set is seen in a late replay run. `relMixed`: the relative integers of a geometric schedule
with complete requests are read from its geometric record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_5FinFam IGBlueprint.Lib.N30_5FinMov IGBlueprint.Lib.N30_5Fin

/-- **One function from countably many functions on Borel sets.** -/
theorem pick {X ι : Type} [MeasurableSpace X] [Countable ι] [Nonempty ι] {C : ι → Set X} (hC : ∀ a, MeasurableSet (C a))
    {F : ι → X → ℤ} (hF : ∀ a, Measurable (F a)) : ∃ G : X → Option ℤ, Measurable G ∧
      ∀ z, (∃ a, z ∈ C a ∧ G z = some (F a z)) ∨ ((∀ a, z ∉ C a) ∧ G z = none) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let p : ℕ → X → Prop := fun k z => z ∈ C (e k) ∨ ∀ a, z ∉ C a
  have hp : ∀ k, MeasurableSet {z | p k z} := fun k => measurableSet_setOfPred.2 (Measurable.or (measurableSet_setOfPred.1 (hC _))
    (Measurable.forall fun a => measurableSet_setOfPred.1 (hC a).compl))
  have hex : ∀ z, ∃ k, p k z := fun z => by
    by_cases h : ∀ a, z ∉ C a
    · exact ⟨0, Or.inr h⟩
    · push Not at h
      obtain ⟨a, ha⟩ := h
      obtain ⟨k, rfl⟩ := he a
      exact ⟨k, Or.inl ha⟩
  let f : ℕ → X → Option ℤ := fun k z => if z ∈ C (e k) then some (F (e k) z) else none
  have hf : ∀ k, Measurable (f k) := fun k =>
    Measurable.ite (hC _) ((measurable_of_countable (fun j : ℤ => (some j : Option ℤ))).comp (hF _)) measurable_const
  refine ⟨fun z => f (Nat.find (hex z)) z, Measurable.find hf hp hex, fun z => ?_⟩
  have h1 := Nat.find_spec (hex z)
  by_cases h : z ∈ C (e (Nat.find (hex z)))
  · exact Or.inl ⟨_, h, ite_eq_left h⟩
  · exact Or.inr ⟨h1.resolve_left h, ite_eq_right h⟩

variable {n m : ℕ} {d : Survey n} {Ω : Type} {r : SurveyRun d m Ω} {x : Ω}

/-- **A component of the sample is seen in a late replay run.** -/
theorem exists_scenario [NeZero n] (H : Smp r x) (hc : Clo r x)
    (he : ∀ j, (r.s x j).atCut = .full → Ray.escapes d.b.U (d.z (r.s x j).label) (r.γ x (r.s x j).label)) {i j : Fin m}
    (h : r.sameComponent x i j) : ∃ (lab : Fin m → Fin n) (kd : Fin m → Fin 3) (k K : ℕ), r.Z x ∈ Crd lab kd d k K i j := by
  let lab : Fin m → Fin n := fun i => (r.s x i).label
  let kd : Fin m → Fin 3 := fun i => kn (r.s x i).atCut
  have hP : Pat r lab kd (fun x i => tcv (r.s x i).atCut) x := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  -- the finite requests stop before a common exit
  have h1 : ∀ i, ∃ k, kd i = 1 → tcv (r.s x i).atCut < et d (r.γ x) (lab i) k := fun i => by
    by_cases hi : kd i = 1
    · have h2 := H.val i
      rw [hP.cut hi] at h2
      obtain ⟨k, hk⟩ := h2
      exact ⟨k + 1, fun _ => hk.trans_lt ((N28_2Fin.walks_of_rg (H.rg _)).strict k)⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose k hk using h1
  have hN : Nr r lab kd (Finset.univ.sup k) x :=
    ⟨hP, fun i hi => (hk i hi).trans_le (et_mono (H.rg _) (Finset.le_sup (Finset.mem_univ i)))⟩
  -- the complete rays leave every window
  have hesc : ∀ l ∈ Lf lab kd, Ray.escapes d.b.U (d.z l) (r.γ x l) := fun l hl => by
    obtain ⟨j, hj, rfl⟩ := (mem_Lf lab kd).1 hl
    exact he j (kn_full.1 hj)
  have h2 : ∀ l, ∃ a, l ∈ Lf lab kd → ∀ a' ≥ a, tailOut d l (cc d (Lf lab kd) (r.γ x) l) (Finset.univ.sup k + 2) a' := fun l => by
    by_cases hl : l ∈ Lf lab kd
    · obtain ⟨a, ha⟩ := tail_of_escapes H.rg hl (hesc l hl) (Finset.univ.sup k + 2)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose a ha using h2
  obtain ⟨K₀, hK⟩ := same_replay H hc h
  refine ⟨lab, kd, Finset.univ.sup k, max K₀ (Finset.univ.sup a), (mem_Crd H.rg H.seeds i j).2 ⟨hN, ⟨fun l hl => ?_, fun l hl N => ?_⟩,
    hK _ (le_max_left _ _) lab kd _ hP⟩⟩
  · exact ha l hl _ ((Finset.le_sup (Finset.mem_univ l)).trans (le_max_right _ _))
  · obtain ⟨b, hb⟩ := tail_of_escapes H.rg hl (hesc l hl) N
    exact ⟨b, hb b le_rfl⟩

/-- **Relative integers for mixed geometric schedules.** -/
theorem relMixed (d : Survey n) : RelMixed d := by
  intro _ hM ho m Ω _ P r hs hr
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ i => i.elim0, measurable_const, ae_of_all _ fun _ _ => funext fun i => i.elim0⟩
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  obtain ⟨x₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : NeZero n := ⟨fun h => (h ▸ (r.s x₀ ⟨0, hm⟩).label).elim0⟩
  have hrg := (N30_2FinG.ae_rays hs).2
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hs.2.2.2.2.2.2.1 i).1
  let ι := (Fin m → Fin n) × (Fin m → Fin 3) × ℕ × ℕ
  have : Nonempty ι := ⟨(fun i => (r.s x₀ i).label, fun _ => 0, 0, 0)⟩
  choose F hF hFe using fun (i j : Fin m) (a : ι) => loc hM ho hs hr a.1 a.2.1 a.2.2.1 a.2.2.2 i j
  choose G hG hGe using fun i j : Fin m => pick (C := fun a : ι => Crd a.1 a.2.1 d a.2.2.1 a.2.2.2 i j)
    (fun a => measurableSet_Crd _ _ i j) (hF i j)
  have hesc : ∀ᵐ x ∂P, x ∈ esc r → ∀ j, (r.s x j).atCut = .full →
      Ray.escapes d.b.U (d.z (r.s x j).label) (r.γ x (r.s x j).label) := by
    by_cases hU : d.b.U = ⊤
    · filter_upwards [ae_plane hs hU] with x hx _ j _
      obtain ⟨e, he, i, hi⟩ := hx (r.s x j).label
      rw [hi]; exact escapes_plane hU _ he i
    · exact ae_of_all _ fun x hx => hx.resolve_left hU
  refine ⟨fun z i j => G i j z, measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => hG i j, ?_⟩
  filter_upwards [hrg, ae_clo hs, hesc, ae_all_iff.2 fun j => (hr.2 j).1,
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 (hFe i j)] with x h1 h2 h3 h4 h5 hx
  have H : Smp r x := ⟨h1, h4, hz⟩
  funext i j
  rcases hGe i j (r.Z x) with ⟨a, ha, h6⟩ | ⟨ha, h6⟩
  · have h7 := (mem_Crd h1 hz i j).1 ha
    rw [h6, h5 i j a ha, ite_eq_left (replay_same h7.1.1 H h7.2.2)]
  · rw [h6, ite_eq_right fun h => ?_]
    obtain ⟨lab, kd, k, K, h7⟩ := exists_scenario H (h2 H hx) (h3 hx) h
    exact ha (lab, kd, k, K) h7

end IGBlueprint.Lib.N30_5FinMix
