import IGBlueprint.Lib.N34_5FinMesRd

/-!
# Node 34.5, `MeasStep`: the domains of a chain are measurable

`sub_iff`: a compact set is in the domain of a level if and only if it is in the component of the origin of a finite union of rational disks
which is in the domains of all the marks up to this level. `Rd.mble`: all components of the chain are jointly measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N34_5FinMes
open IGBlueprint IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N2_3

/-- The component of the origin in an open set is exhausted by the components in finite unions of rational disks. -/
theorem exists_code {V : Window} (hV : IsPreconnected (points V)) (h0 : (0 : ℂ) ∈ points V) {K : Set ℂ} (hK : IsCompact K)
    (hKV : K ⊆ points V) : ∃ n, K ⊆ connectedComponentIn (oSet (sn V n)) 0 := by
  refine hK.elim_directed_cover (fun n => connectedComponentIn (oSet (sn V n)) 0) (fun n => (isOpen_oSet _).connectedComponentIn)
    (fun z hz => ?_) (Monotone.directed_le fun a b hab => connectedComponentIn_mono _ (oSet_mono (sn_mono V hab)))
  have hp : IsPathConnected (points V) := V.isOpen.isConnected_iff_isPathConnected.1 ⟨⟨0, h0⟩, hV⟩
  obtain ⟨γ, hγ⟩ := hp.joinedIn 0 h0 z (hKV hz)
  have hc : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨n, hn⟩ := exists_sn (V := V) hc (range_subset_iff.2 hγ)
  have h1 : (0 : ℂ) ∈ range γ := ⟨0, γ.source⟩
  exact mem_iUnion.2 ⟨n, (isPreconnected_range γ.continuous).subset_connectedComponentIn h1 hn ⟨1, γ.target⟩⟩

namespace Rd
variable {Ω : Type} [MeasurableSpace Ω] {G : Set Ω} {u : ℂ} {Tu : Ω → ℝ} {T S : ℕ → Ω → ℝ} {W : ℕ → Ω → Window} {P : ℕ → Ω → ℂ} {Δ : ℕ → Ω → ℝ}
  {C : Ω → ℝ → ℂ} {x : Ω → Inward} (D : Rd G u Tu T S W P Δ C x)
include D

theorem surv {h : Ω} (hh : h ∈ G) {t : ℝ} (ht : t < Tu h) :
    points ((x h).U ((x h).A t)) = connectedComponentIn ((x h).η '' Iic t)ᶜ 0 :=
  ((D.phys h hh).2.2.2.2.2.2.2 t (by rw [D.int h hh]; exact ht)).2

/-- **The domain of a level.** -/
theorem sub_iff {h : Ω} (hh : h ∈ G) (s : ℝ) {K : Set ℂ} (hK : IsCompact K) : K ⊆ points ((x h).U s) ↔
    ∃ c : Finset ℕ, K ⊆ connectedComponentIn (oSet c) 0 ∧ ∀ i, T i h < Tu h → S i h ≤ s → (fun z => z + u) '' kSet c ⊆ points (W i h) := by
  obtain ⟨t, ht, rfl⟩ : s ∈ (x h).A '' (x h).I := by rw [(D.phys h hh).2.2.2.2.2.2.1]; trivial
  rw [D.int h hh] at ht
  have ht : t < Tu h := ht
  have hm := (D.phys h hh).2.2.2.2.2.1
  rw [D.int h hh] at hm
  have h0 : (0 : ℂ) ∈ ((x h).η '' Iic t)ᶜ := by
    rintro ⟨r, hr, he⟩
    exact ((D.phys h hh).2.2.2.2.2.2.2 r (by rw [D.int h hh]; exact lt_of_le_of_lt hr ht)).1 he
  constructor
  · intro hKU
    have hV : IsPreconnected (points ((x h).U ((x h).A t))) := by rw [D.surv hh ht]; exact isPreconnected_connectedComponentIn
    have h1 : (0 : ℂ) ∈ points ((x h).U ((x h).A t)) := by rw [D.surv hh ht]; exact mem_connectedComponentIn h0
    obtain ⟨n, hn⟩ := exists_code hV h1 hK hKU
    refine ⟨_, hn, fun i hi hs => ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h2 := kSet_sn_subset _ n hz
    have h3 : z ∈ points ((x h).U (S i h)) := by
      rcases le_total (T i h) t with h4 | h4
      · rw [← D.lev h hh i hi, D.surv hh hi]
        rw [D.surv hh ht] at h2
        exact connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 h4))) h2
      · have h5 : S i h = (x h).A t := le_antisymm hs (D.lev h hh i hi ▸ hm ht hi h4)
        rw [h5]; exact h2
    rw [D.dom h hh i hi] at h3
    exact h3
  · rintro ⟨c, h1, h2⟩
    refine h1.trans ?_
    by_cases h3 : (0 : ℂ) ∈ oSet c
    swap
    · rw [connectedComponentIn_eq_empty h3]; exact empty_subset _
    rw [D.surv hh ht]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn h3) ?_
    -- the curve before the time does not meet the disks
    have h4 : ∀ r < t, (x h).η r ∉ oSet c := by
      intro r hr hrc
      obtain ⟨_, h5, i, rfl⟩ := (D.tdense h hh).inter_open_nonempty (Ioo r t) isOpen_Ioo (nonempty_Ioo.2 hr)
      have hi : T i h < Tu h := h5.2.trans ht
      have h6 : S i h ≤ (x h).A t := D.lev h hh i hi ▸ hm hi ht h5.2.le
      have h7 : (x h).η r ∈ points ((x h).U (S i h)) := by
        rw [D.dom h hh i hi]; exact h2 i hi h6 (mem_image_of_mem _ (oSet_subset_kSet c hrc))
      rw [← D.lev h hh i hi, D.surv hh hi] at h7
      exact connectedComponentIn_subset _ _ h7 (mem_image_of_mem _ h5.1.le)
    rintro z hz ⟨r, hr, rfl⟩
    have hz := connectedComponentIn_subset _ _ hz
    rcases (show r ≤ t from hr).lt_or_eq with h5 | rfl
    · exact h4 r h5 hz
    have hc := (D.phys h hh).2.2.1
    rw [D.int h hh] at hc
    have h5 : ∀ᶠ r' in 𝓝[<] r, (x h).η r' ∈ oSet c :=
      ((hc.continuousAt (Iio_mem_nhds ht)).eventually ((isOpen_oSet c).mem_nhds hz)).filter_mono nhdsWithin_le_nhds
    obtain ⟨r', h6, h7⟩ := (h5.and self_mem_nhdsWithin).exists
    exact h4 r' h7 h6

theorem meas_U : Measurable fun p : Ω × ℝ => (sel G x p.1).U p.2 := by
  refine N34_5FinPrj.meas_of_sub fun K hK => ?_
  have hG : MeasurableSet {p : Ω × ℝ | p.1 ∈ G} := measurable_fst D.mG
  have : {p : Ω × ℝ | K ⊆ points ((sel G x p.1).U p.2)} = ({p : Ω × ℝ | p.1 ∈ G} ∩
      ⋃ c : Finset ℕ, {_p | K ⊆ connectedComponentIn (oSet c) 0} ∩ ⋂ i, ({p : Ω × ℝ | T i p.1 < Tu p.1}ᶜ ∪ ({p | S i p.1 ≤ p.2}ᶜ ∪
        {p | (fun z => z + u) '' kSet c ⊆ points (W i p.1)}))) ∪ ({p : Ω × ℝ | p.1 ∈ G}ᶜ ∩ {_p | K ⊆ points (⊥ : Window)}) := by
    ext p
    by_cases hp : p.1 ∈ G
    · have h1 : (sel G x p.1).U = (x p.1).U := by unfold sel; rw [ite_eq_left hp]; rfl
      show K ⊆ points ((sel G x p.1).U p.2) ↔ _
      rw [h1, D.sub_iff hp p.2 hK]
      constructor
      · rintro ⟨c, h2, h3⟩
        refine Or.inl ⟨hp, mem_iUnion.2 ⟨c, h2, mem_iInter.2 fun i => ?_⟩⟩
        by_cases h4 : T i p.1 < Tu p.1
        · by_cases h5 : S i p.1 ≤ p.2
          · exact Or.inr (Or.inr (h3 i h4 h5))
          · exact Or.inr (Or.inl h5)
        · exact Or.inl h4
      · rintro (h2 | h2)
        · obtain ⟨c, h3, h4⟩ := mem_iUnion.1 h2.2
          refine ⟨c, h3, fun i h5 h6 => ?_⟩
          rcases mem_iInter.1 h4 i with h7 | h7 | h7
          · exact absurd h5 h7
          · exact absurd h6 h7
          · exact h7
        · exact absurd hp h2.1
    · have h1 : (sel G x p.1).U = fun _ => ⊥ := by unfold sel; rw [ite_eq_right hp]; rfl
      show K ⊆ points ((sel G x p.1).U p.2) ↔ _
      rw [h1]
      exact ⟨fun h => Or.inr ⟨hp, h⟩, fun h => h.elim (fun h => absurd h.1 hp) fun h => h.2⟩
  rw [this]
  refine (hG.inter (MeasurableSet.iUnion fun c => (MeasurableSet.const _).inter (MeasurableSet.iInter fun i => ?_))).union
    (hG.compl.inter (MeasurableSet.const _))
  refine (measurable_fst (D.meas_act i)).compl.union ((measurableSet_le ((D.mS i).comp measurable_fst) measurable_snd).compl.union ?_)
  exact ((D.mW i).comp measurable_fst) (measurableSet_subset_window ((isCompact_kSet c).image (by fun_prop)))

end Rd

/-- **All components are jointly measurable.** -/
theorem Rd.mble {G : Set PlaneField} {u : ℂ} {Tu : PlaneField → ℝ} {T S : ℕ → PlaneField → ℝ} {W : ℕ → PlaneField → Window}
    {P : ℕ → PlaneField → ℂ} {Δ : ℕ → PlaneField → ℝ} {C : PlaneField → ℝ → ℂ} {x : PlaneField → Inward} (D : Rd G u Tu T S W P Δ C x) :
    Mble (sel G x) := ⟨D.meas_I, D.meas_η, D.meas_A, D.meas_U, D.meas_w, D.meas_v⟩

end IGBlueprint.Lib.N34_5FinMes
