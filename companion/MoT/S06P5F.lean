import MoT.S06P5D
import MoT.S06P1BLater
import MoT.S06P2

/-!
# P5, part F: entrance times and marks are measurable

By `mem_ent_iff` the entrance times are the values of a countable family of measurable times. The mark is the complete field at one of the hits,
which are stopping times; the complete field at a stopping time is known at the block ends after the gap (`S06P1B.later_stop`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P5

open Anc6 Sk06 S06P2

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- A function put together from countably many measurable ones. -/
theorem patch {β ι : Type} [Countable ι] [MeasurableSpace β] {f : Ω → β} {X : Set Ω} (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hX : ∀ᵐ ω ∂P, ω ∈ X → ∃ i, ω ∈ A i) (hf : ∀ i, ∃ F : Ω → β, Measurable F ∧ ∀ᵐ ω ∂P, ω ∈ A i → f ω = F ω) :
    AEMeasurable f (P.restrict X) := by
  have h1 : AEMeasurable f (P.restrict (⋃ i, A i)) := by
    rw [aemeasurable_iUnion_iff]
    intro i
    obtain ⟨F, hF, hF'⟩ := hf i
    exact ⟨F, hF, (ae_restrict_iff' (hA i)).2 hF'⟩
  refine h1.mono_measure (Measure.restrict_mono_ae ?_)
  filter_upwards [hX] with ω h hω
  exact mem_iUnion.2 (h hω)

/-- **The complete field in the chart of a legal cut is measurable.** -/
theorem aemeasurable_cutField (E : Exploration γ w P 𝒢 D S H pos) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (plus P 𝒢) τ) :
    AEMeasurable (cutField H τ) (P.restrict (Legal D S τ)) := by
  have h1 : ∀ j : ℕ, ∃ g : Ω → Option (Fld quantumStrip), Measurable g ∧ ∀ᵐ ω ∂P, g ω =
      if ω ∈ Legal D S τ ∧ ∃ s : ℝ≥0, τ ω ≤ s ∧ s ≤ (S j ω : WithTop ℝ≥0) ∧ D s ω = 0 then some (cutField H τ ω) else none := fun j => by
    have hS := stop_plus (P := P) (E.stop j)
    obtain ⟨g, hg, hg'⟩ := (S06P1B.later_stop E hτ hS).2
    exact ⟨g, hg.mono hS.measurableSpace_le le_rfl, hg'⟩
  choose g hg hg' using h1
  have h2 : MeasurableSet ({none} : Set (Option (Fld quantumStrip))) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  refine patch (fun j => g j ⁻¹' {none}ᶜ) (fun j => hg j h2.compl) ?_ fun j =>
    ⟨fun ω => (g j ω).elim 0 id, (S06P1.measurable_elim 0 measurable_id).comp (hg j), ?_⟩
  · filter_upwards [ae_path E, ae_all_iff.2 hg'] with ω p h hL
    obtain ⟨j, hj⟩ := p.exhaust (tm τ ω)
    refine ⟨j, ?_⟩
    have h3 : ∃ s : ℝ≥0, τ ω ≤ s ∧ s ≤ (S j ω : WithTop ℝ≥0) ∧ D s ω = 0 :=
      ⟨S j ω, by rw [← coe_tm hL.1]; exact WithTop.coe_le_coe.2 hj, le_rfl, p.zero j⟩
    show g j ω ∉ ({none} : Set _)
    rw [h j, ite_eq_left ⟨hL, h3⟩]
    simp
  · filter_upwards [hg' j] with ω h hω
    replace hω : g j ω ∉ ({none} : Set _) := hω
    by_cases h3 : ω ∈ Legal D S τ ∧ ∃ s : ℝ≥0, τ ω ≤ s ∧ s ≤ (S j ω : WithTop ℝ≥0) ∧ D s ω = 0
    · rw [h, ite_eq_left h3]; rfl
    · rw [h, ite_eq_right h3] at hω
      exact absurd rfl hω

/-- **The entrance times as a countable family of measurable times**, which are hits of `r` at legal cuts that are stopping times. -/
theorem exists_family (E : Exploration γ w P 𝒢 D S H pos) (r : ℝ) :
    ∃ (e τ : ℕ × ℕ → Ω → WithTop ℝ≥0), (∀ q, Measurable (e q)) ∧ (∀ q, IsStoppingTime (plus P 𝒢) (τ q)) ∧
      ∀ᵐ ω ∂P, entSet D S H r ω = vals e ω ∧ ∀ q, e q ω ≠ ⊤ → e q ω = τ q ω ∧ ω ∈ Legal D S (τ q) := by
  have h1 : ∀ q : ℕ × ℕ, StopAE P 𝒢 (obs D S H γ (eps q.1) q.2) := fun q => obs_stop E (eps_pos q.1) q.2
  have h2 : ∀ q : ℕ × ℕ, StopAE P 𝒢 (hit D S H r (obs D S H γ (eps q.1) q.2)) := fun q => hit_stop E r (h1 q)
  choose ρ hρ hρ' using h1
  choose τ hτ hτ' using h2
  have h3 : ∀ q, ∃ a : Ω → ℝ, Measurable a ∧ ∀ᵐ ω ∂P, ω ∈ Legal D S (ρ q) → a0 H (tm (ρ q) ω) ω = a ω := fun q => by
    obtain ⟨a, ha, ha'⟩ := (S06P1.future_stop E (hρ q)).2.2.1
    refine ⟨fun ω => a ω 0, (measurable_pi_apply 0).comp (ha.mono (hρ q).measurableSpace_le le_rfl), ?_⟩
    filter_upwards [ha'] with ω h hL using h hL 0
  choose a ha ha' using h3
  -- the hits after an observation below `r`
  let B : ℕ × ℕ → Set Ω := fun q => Legal D S (ρ q) ∩ {ω | a q ω < r}
  have hB : ∀ q, MeasurableSet (B q) := fun q =>
    ((hρ q).measurableSpace_le _ (S06P1.future_stop E (hρ q)).1).inter (ha q measurableSet_Iio)
  have mOn : ∀ {A : Set Ω} {σ : Ω → WithTop ℝ≥0}, MeasurableSet A → Measurable σ → Measurable (onSet A σ) := fun hA hσ =>
    Measurable.ite hA hσ measurable_const
  let h : ℕ × ℕ → Ω → WithTop ℝ≥0 := fun q => onSet (B q) (τ q)
  have hm : ∀ q, Measurable (h q) := fun q => mOn (hB q) (hτ q).measurable'
  let G : ℕ × ℕ → Set Ω := fun q => ⋂ l, ⋂ _ : l ≥ q.1, ⋃ i', {ω | h (l, i') ω = h q ω}
  have hG : ∀ q, MeasurableSet (G q) := fun q => MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun i' =>
    (stop_const (P := P) (hm (l, i'))).measurableSpace_le _
      (IsStoppingTime.measurableSet_eq_stopping_time (stop_const (hm (l, i'))) (stop_const (hm q)))
  refine ⟨fun q => onSet (G q) (h q), τ, fun q => mOn (hG q) (hm q), hτ, ?_⟩
  filter_upwards [ae_path E, ae_all_iff.2 hρ', ae_all_iff.2 hτ', ae_all_iff.2 ha'] with ω p e1 e2 e3
  have hL : ∀ q, ω ∈ Legal D S (ρ q) ↔ ω ∈ Legal D S (obs D S H γ (eps q.1) q.2) := fun q => by
    unfold Legal tm; simp only [mem_ofPred_eq, e1]
  have key : ∀ (q : ℕ × ℕ) (t : ℝ≥0), h q ω = t ↔ HitFrom γ D S H ω r (eps q.1) q.2 t := fun q t => by
    show onSet (B q) (τ q) ω = t ↔ _
    rw [onSet_eq, ← e2 q]
    have e4 : tm (ρ q) ω = tm (obs D S H γ (eps q.1) q.2) ω := by unfold tm; rw [e1 q]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h3, ?_⟩
      rw [← e4, e3 q h1]; exact h2
    · rintro ⟨h1, h2⟩
      have h3 := (hL q).2 (p.hit_spec r _ (by rw [h1]; exact WithTop.coe_ne_top)).1
      refine ⟨⟨h3, ?_⟩, h1⟩
      show a q ω < r
      rw [← e3 q h3, e4]; exact h2
  have keyG : ∀ (q : ℕ × ℕ) (t : ℝ≥0), onSet (G q) (h q) ω = t ↔
      HitFrom γ D S H ω r (eps q.1) q.2 t ∧ ∀ l ≥ q.1, ∃ i', HitFrom γ D S H ω r (eps l) i' t := fun q t => by
    rw [onSet_eq, key q t, and_comm]
    refine and_congr_right fun h1 => ?_
    have h2 := (key q t).2 h1
    show ω ∈ ⋂ l, ⋂ _ : l ≥ q.1, ⋃ i', {ω | h (l, i') ω = h q ω} ↔ _
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq, h2]
    exact forall₂_congr fun l _ => exists_congr fun i' => key (l, i') t
  refine ⟨?_, fun q hq => ?_⟩
  · ext t
    rw [mem_ent_iff p]
    constructor
    · rintro ⟨L, i, h1⟩; exact ⟨(L, i), (keyG (L, i) t).2 h1⟩
    · rintro ⟨q, hq⟩; exact ⟨q.1, q.2, (keyG q t).1 hq⟩
  · have h1 := (WithTop.coe_untop _ hq).symm
    have h2 := ((keyG q _).1 h1).1.1
    refine ⟨h1.trans (h2.symm.trans (e2 q)), ?_⟩
    have h3 := (p.hit_spec r _ (by rw [h2]; exact WithTop.coe_ne_top)).2.1
    unfold Legal tm at h3 ⊢
    simp only [mem_ofPred_eq, ← e2 q]
    exact h3

/-- Entrance times and marks are measurable, if only finitely many entrances come before each block end. -/
theorem measurable_ent_mark (E : Exploration γ w P 𝒢 D S H pos) (r : ℝ) (k : ℕ)
    (hfin : ∀ᵐ ω ∂P, ∀ j, (entSet D S H r ω ∩ Iic (S j ω)).Finite) :
    AEMeasurable (ent D S H r k) P ∧ AEMeasurable (mark D S H r k) (P.restrict {ω | ent D S H r k ω ≠ ⊤}) := by
  obtain ⟨e, τ, he, hτ, hv⟩ := exists_family E r
  have hN := measurable_nth he k
  have h1 : ∀ᵐ ω ∂P, ent D S H r k ω = nthTime (vals e ω) k := by
    filter_upwards [hv] with ω h
    unfold ent; rw [h.1]
  refine ⟨⟨_, hN, h1⟩, ?_⟩
  refine patch (fun q => {ω | e q ω = nthTime (vals e ω) k} \ {ω | e q ω = ⊤}) (fun q => ?_) ?_ fun q => ?_
  · have h2 := stop_const (P := P) (he q)
    exact (h2.measurableSpace_le _ (IsStoppingTime.measurableSet_eq_stopping_time h2 (stop_const hN))).diff h2.measurableSet_eq_top
  · filter_upwards [ae_path E, hv, h1, hfin] with ω p h h2 hf hω
    have hA : ∀ T : ℝ≥0, {a ∈ entSet D S H r ω | a < T}.Finite := fun T => by
      obtain ⟨j, hj⟩ := p.exhaust T
      exact (hf j).subset fun a ha => ⟨ha.1, ha.2.le.trans hj⟩
    obtain ⟨t, ht, ht'⟩ := nth_mem hA hω
    rw [h.1] at ht
    obtain ⟨q, hq⟩ := ht
    refine ⟨q, ?_, fun h3 : e q ω = ⊤ => ?_⟩
    · show e q ω = _
      rw [← h2, hq]; exact ht'.symm
    · rw [hq] at h3; exact WithTop.coe_ne_top h3
  · have h2 := aemeasurable_cutField E (hτ q)
    have hL : MeasurableSet (Legal D S (τ q)) := (hτ q).measurableSpace_le _ (S06P1.future_stop E (hτ q)).1
    refine ⟨h2.mk, h2.measurable_mk, ?_⟩
    filter_upwards [(ae_restrict_iff' hL).1 h2.ae_eq_mk, hv, h1] with ω h3 h4 h5 hω
    obtain ⟨h6, h7⟩ := h4.2 q hω.2
    rw [← h3 h7]
    have h8 : ent D S H r k ω = τ q ω := h5.trans (hω.1.symm.trans h6)
    unfold mark cutField tm
    rw [h8]

end MoT.S06P5
