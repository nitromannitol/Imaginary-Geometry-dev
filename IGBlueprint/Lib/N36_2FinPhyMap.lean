import IGBlueprint.Lib.N17_3FinClock
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N7_4FinBS
import IGBlueprint.Lib.N14_1BankAgreement
import IGBlueprint.Lib.N10_10FinView
import IGBlueprint.Fillings

/-!
# Node 36.2, step `PhysStep`: projections in a chart

`f` is continuous and injective on the closed half-plane. `active_map`: it carries the active region of a past to the active region of
the image. `projects_map`: **it carries projections to projections.** The image of a curve has a new clock, which is not assumed to be
strict: where the collapse is flat, one end of the flat interval has the same new time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N36_2Fin.Phy

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N17_3Fin

local notation "I" => unitInterval

variable {f : SphereMap} {a b : Curve} {x : Sph} {T : ℝ → ℝ}

/-! ### Regions -/

theorem cptH : IsCompact (closure half) := isClosed_closure.isCompact

theorem subH : half ⊆ closure half := subset_closure

theorem closure_map (hf : ContinuousOn f (closure half)) {C : Region} (hC : C ⊆ half) :
    closure (f '' C) = f '' closure C := by
  have h1 : closure C ⊆ closure half := closure_mono hC
  refine Subset.antisymm ?_ ((hf.mono h1).image_closure)
  exact closure_minimal (image_mono subset_closure) (((isClosed_closure.isCompact).image_of_continuousOn (hf.mono h1)).isClosed)

theorem comp_map (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {S : Region} (hS : S ⊆ half) {z : Sph}
    (hz : z ∈ S) : connectedComponentIn (f '' S) (f z) = f '' connectedComponentIn S z := by
  have hS' := hS.trans subH
  have hsub := connectedComponentIn_subset S z
  refine Subset.antisymm ?_ ?_
  · set C := connectedComponentIn (f '' S) (f z)
    have hC : C ⊆ f '' S := connectedComponentIn_subset _ _
    have hg := N14_1.continuousOn_inverseOn cptH hf hi
    have h1 : IsPreconnected (InverseOn f (closure half) '' C) :=
      isPreconnected_connectedComponentIn.image _ (hg.mono (hC.trans (image_mono hS')))
    have h2 : ∀ p ∈ S, InverseOn f (closure half) (f p) = p := fun p hp =>
      hi (N14_1.inverseOn_spec (mem_image_of_mem f (hS' hp))).1 (hS' hp) (N14_1.inverseOn_spec (mem_image_of_mem f (hS' hp))).2
    have h3 : InverseOn f (closure half) '' C ⊆ connectedComponentIn S z := by
      refine h1.subset_connectedComponentIn ⟨f z, mem_connectedComponentIn (mem_image_of_mem f hz), h2 z hz⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hC hq
      rw [h2 p hp]; exact hp
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hC hq
    exact ⟨p, h2 p hp ▸ h3 (mem_image_of_mem _ hq), rfl⟩
  · exact (isPreconnected_connectedComponentIn.image f (hf.mono (hsub.trans hS'))).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hz, rfl⟩ (image_mono hsub)

/-- **The active region in the chart.** -/
theorem active_map (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {P : Region} (hP : P ⊆ closure half)
    (hx : x ∈ closure half) : activeRegion (f '' half) (f x) (f '' P) = f '' activeRegion half x P := by
  have h1 : f x ∈ f '' P ↔ x ∈ P := hi.mem_image_iff hP hx
  have h2 : f '' half \ f '' P = f '' (half \ P) := by
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      exact ⟨p, ⟨hp, fun h' => h ⟨p, h', rfl⟩⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp.1, rfl⟩, fun h => hp.2 ((hi.mem_image_iff hP (subH hp.1)).1 h)⟩
  unfold activeRegion
  by_cases h : x ∈ P
  · rw [ite_eq_left (h1.2 h), ite_eq_left h, image_empty]
  · rw [ite_eq_right (fun h' => h (h1.1 h')), ite_eq_right h, h2]
    have hs : half \ P ⊆ half := sdiff_subset
    have key : ∀ z ∈ half \ P, f x ∈ closure (connectedComponentIn (f '' (half \ P)) (f z)) ↔
        x ∈ closure (connectedComponentIn (half \ P) z) := fun z hz => by
      have hc := (connectedComponentIn_subset (half \ P) z).trans hs
      rw [comp_map hf hi hs hz, closure_map hf hc]
      exact hi.mem_image_iff (closure_mono hc) hx
    ext q
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h3⟩
      exact ⟨z, ⟨hz, (key z hz).1 h3⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h3⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (key z hz).2 h3⟩

/-! ### Clocks -/

theorem clock_of (hf : ContinuousOn f (closure half)) (ha : a.trace ⊆ closure half) : ∃ φ, Clocked (a.map f) (f ∘ a.run) φ :=
  clocked_fun (hf.comp (N1_2.continuousOn_run a) fun t ht => ha ⟨t, ht, rfl⟩)

theorem clock_zero {c : Curve} {q : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked c q φ) : φ 0 = 0 := by
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  obtain ⟨s, hs, e⟩ := h.surj h0
  exact le_antisymm (e ▸ h.mono h0 hs hs.1) (h.maps h0).1

theorem past_map {φ : ℝ → ℝ} (h : Clocked (a.map f) (f ∘ a.run) φ) {s : ℝ} (hs : s ∈ I) :
    ((a.map f).part 0 (φ s)).trace = f '' (a.part 0 s).trace := by
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  rw [N15_1.trace_part _ le_rfl (h.maps hs).1 (h.maps hs).2, N15_1.trace_part _ le_rfl hs.1 hs.2, ← image_comp]
  have h1 := h.image h0 hs hs.1
  have h2 := h.image' h0 hs
  rw [clock_zero h] at h1 h2
  exact Subset.antisymm h1 h2

theorem past_half (ha : a.trace ⊆ closure half) {s : ℝ} (hs : s ∈ I) : (a.part 0 s).trace ⊆ closure half := by
  rw [N15_1.trace_part _ le_rfl hs.1 hs.2]
  rintro _ ⟨r, hr, rfl⟩
  exact ha ⟨r, ⟨hr.1, hr.2.trans hs.2⟩, rfl⟩

theorem survivor_map (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (ha : a.trace ⊆ closure half)
    (hx : x ∈ closure half) {φ : ℝ → ℝ} (h : Clocked (a.map f) (f ∘ a.run) φ) {s : ℝ} (hs : s ∈ I) :
    (a.map f).survivor (f '' half) (f x) (φ s) = f '' a.survivor half x s := by
  unfold Curve.survivor
  rw [past_map h hs, active_map hf hi (past_half ha hs) hx]

theorem survivor_sub {s : ℝ} : a.survivor half x s ⊆ closure half := by
  unfold Curve.survivor activeRegion
  split_ifs
  · exact empty_subset _
  · exact fun z hz => subH hz.1.1

/-- The two ends of the fibre of a collapse. -/
theorem fibre (hT : erasureClock T) {r : ℝ} (hr : r ∈ I) : ∃ α ∈ I, ∃ β ∈ I, T α = r ∧ T β = r ∧ ¬flatInterior T α ∧
    ¬flatInterior T β ∧ ∀ s ∈ I, T s = r → α ≤ s ∧ s ≤ β := by
  obtain ⟨h1, h2, h3⟩ := hT
  have hc : IsCompact (I ∩ T ⁻¹' {r}) :=
    isCompact_Icc.of_isClosed_subset (h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hn : (I ∩ T ⁻¹' {r}).Nonempty := by
    rw [← h3] at hr
    obtain ⟨s, hs, e⟩ := hr
    exact ⟨s, hs, e⟩
  obtain ⟨α, hα, hα'⟩ := hc.exists_isLeast hn
  obtain ⟨β, hβ, hβ'⟩ := hc.exists_isGreatest hn
  refine ⟨α, hα.1, β, hβ.1, hα.2, hβ.2, ?_, ?_, fun s hs e => ⟨hα' ⟨hs, e⟩, hβ' ⟨hs, e⟩⟩⟩
  · rintro ⟨s, hs, u, hu, h4, h5, h6⟩
    have : T s = r := le_antisymm ((h2 hs hα.1 h4.le).trans_eq hα.2) ((hα.2.symm.trans_le (h2 hα.1 hu h5.le)).trans_eq h6.symm)
    exact absurd (hα' ⟨hs, this⟩) (not_le.2 h4)
  · rintro ⟨s, hs, u, hu, h4, h5, h6⟩
    have : T u = r := le_antisymm (h6.symm.trans_le ((h2 hs hβ.1 h4.le).trans_eq hβ.2)) (hβ.2.symm.trans_le (h2 hβ.1 hu h5.le))
    exact absurd (hβ' ⟨hu, this⟩) (not_le.2 h5)

/-! ### The collapse and the projection -/

theorem collapse_trace (h : a.collapse half x b T) : b.trace ⊆ a.trace := by
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨α, hα, -, -, e, -, hn, -⟩ := fibre h.1 hr
  rw [← e, ← (h.2.2.2 α hα).2.1 hn]
  exact ⟨α, hα, rfl⟩

/-- **The collapse in the chart.** -/
theorem collapse_map (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (ha : a.trace ⊆ closure half)
    (hx : x ∈ closure half) (h : a.collapse half x b T) : ∃ T', (a.map f).collapse (f '' half) (f x) (b.map f) T' := by
  have hb := (collapse_trace h).trans ha
  obtain ⟨φ, hφ⟩ := clock_of hf ha
  obtain ⟨ψ, hψ⟩ := clock_of hf hb
  obtain ⟨hT, e1, e2, H⟩ := h
  have hTI : ∀ s ∈ I, T s ∈ I := fun s hs => hT.2.2 ▸ mem_image_of_mem T hs
  have hinj : ∀ {P Q : Region}, P ⊆ closure half → Q ⊆ closure half → (f '' P = f '' Q ↔ P = Q) := fun hP hQ =>
    hi.image_eq_image_iff hP hQ
  -- equal new times give equal old values of the collapse
  have k1 : ∀ s ∈ I, ∀ t ∈ I, φ s = φ t → T s = T t := fun s hs t ht e => by
    refine ((H s hs).2.2 t ht).2 ((hinj survivor_sub survivor_sub).1 ?_)
    rw [← survivor_map hf hi ha hx hφ hs, ← survivor_map hf hi ha hx hφ ht, e]
  have k2 : ∀ s ∈ I, ∀ t ∈ I, ψ (T s) = ψ (T t) → T s = T t := fun s hs t ht e => by
    refine ((H s hs).2.2 t ht).2 ?_
    rw [(H s hs).1, (H t ht).1]
    refine (hinj survivor_sub survivor_sub).1 ?_
    rw [← survivor_map hf hi hb hx hψ (hTI s hs), ← survivor_map hf hi hb hx hψ (hTI t ht), e]
  choose! σ hσ hσe using fun t (ht : t ∈ I) => hφ.surj ht
  have k3 : ∀ s ∈ I, ψ (T (σ (φ s))) = ψ (T s) := fun s hs => by
    rw [k1 _ (hσ _ (hφ.maps hs)) s hs (hσe _ (hφ.maps hs))]
  have hm : MonotoneOn (fun t => ψ (T (σ t))) I := fun s hs t ht hst => by
    refine hψ.mono (hTI _ (hσ s hs)) (hTI _ (hσ t ht)) ?_
    rcases le_total (σ s) (σ t) with h1 | h1
    · exact hT.2.1 (hσ s hs) (hσ t ht) h1
    · have h2 := hφ.mono (hσ t ht) (hσ s hs) h1
      rw [hσe s hs, hσe t ht] at h2
      rw [le_antisymm hst h2]
  have him : (fun t => ψ (T (σ t))) '' I = I := by
    refine Subset.antisymm ?_ fun r hr => ?_
    · rintro _ ⟨t, ht, rfl⟩; exact hψ.maps (hTI _ (hσ t ht))
    · obtain ⟨r', hr', rfl⟩ := hψ.surj hr
      have hr2 := hr'
      rw [← hT.2.2] at hr2
      obtain ⟨s, hs, rfl⟩ := hr2
      exact ⟨φ s, hφ.maps hs, k3 s hs⟩
  have hc : ContinuousOn (fun t => ψ (T (σ t))) I := by
    have hmaps : ∀ t ∈ I, ψ (T (σ t)) ∈ I := fun t ht => him ▸ mem_image_of_mem _ ht
    have h1 : Monotone fun u : I => (⟨ψ (T (σ u)), hmaps u u.2⟩ : I) := fun u v huv => Subtype.coe_le_coe.1 (hm u.2 v.2 huv)
    have h2 : Function.Surjective fun u : I => (⟨ψ (T (σ u)), hmaps u u.2⟩ : I) := fun v => by
      have h3 : (v : ℝ) ∈ (fun t => ψ (T (σ t))) '' I := him.symm ▸ v.2
      obtain ⟨u, hu, e⟩ := h3
      exact ⟨⟨u, hu⟩, Subtype.ext e⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp (h1.continuous_of_surjective h2)
  refine ⟨fun t => ψ (T (σ t)), ⟨hc, hm, him⟩, ?_, ?_, fun t ht => ?_⟩
  · rw [N6_4Fin.finish_map_on ha hf, e1]
  · rw [N6_4Fin.finish_map_on hb hf, e2]
  obtain ⟨s, hs, rfl⟩ := hφ.surj ht
  refine ⟨?_, fun hn => ?_, fun u hu => ?_⟩
  · simp only [k3 s hs]
    rw [survivor_map hf hi ha hx hφ hs, survivor_map hf hi hb hx hψ (hTI s hs), (H s hs).1]
  · obtain ⟨α, hα, β, hβ, a1, a2, a3, a4, a5⟩ := fibre hT (hTI s hs)
    obtain ⟨c1, c2⟩ := a5 s hs rfl
    have key : ∀ γ ∈ I, T γ = T s → ¬flatInterior T γ → φ γ = φ s → (a.map f).run (φ s) = (b.map f).run (ψ (T (σ (φ s)))) := by
      intro γ hγ g1 g2 g3
      rw [k3 s hs, ← g1, hψ.run _ (hTI γ hγ), ← g3, hφ.run γ hγ]
      exact congrArg f ((H γ hγ).2.1 g2)
    rcases (hφ.mono hα hs c1).eq_or_lt with g | g
    · exact key α hα a1 a3 g
    rcases (hφ.mono hs hβ c2).eq_or_lt with g' | g'
    · exact key β hβ a2 a4 g'.symm
    · refine absurd ⟨φ α, hφ.maps hα, φ β, hφ.maps hβ, g, g', ?_⟩ hn
      simp only [k3 α hα, k3 β hβ, a1, a2]
  · obtain ⟨v, hv, rfl⟩ := hφ.surj hu
    simp only [k3 s hs, k3 v hv]
    rw [survivor_map hf hi ha hx hφ hs, survivor_map hf hi ha hx hφ hv, hinj survivor_sub survivor_sub, ← (H s hs).2.2 v hv]
    exact ⟨k2 s hs v hv, fun h => by rw [h]⟩

/-- **The projection in the chart.** -/
theorem projects_map (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (ha : a.trace ⊆ closure half)
    (h : a.projectsTo half x b) : (a.map f).projectsTo (f '' half) (f x) (b.map f) := by
  obtain ⟨hx, h1⟩ := h
  have hxh := ha hx
  have h0 : a.start ∈ closure half := ha ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  refine ⟨by rw [N19_2.trace_map_eq ha hf]; exact mem_image_of_mem f hx, ?_⟩
  rw [N6_4Fin.start_map_on ha hf]
  by_cases e : x = a.start
  · rw [ite_eq_left e] at h1
    rw [ite_eq_left (congrArg f e), h1]
    refine N10_10Fin.map_const fun p hp => ?_
    rw [DefectA06.trace_const] at hp
    rw [mem_singleton_iff.1 hp]
  · rw [ite_eq_right e] at h1
    rw [ite_eq_right fun h => e (hi hxh h0 h)]
    obtain ⟨T, hT⟩ := h1
    rw [N7_4Fin.map_through ha hf (A := {x}) (B := {f x}) isClosed_singleton fun q hq => by
      rw [mem_singleton_iff, mem_singleton_iff]; exact (hi.eq_iff hq hxh).symm]
    exact collapse_map hf hi ((N15_1.trace_part a le_rfl (N2_9.firstTime_nonneg a _) (N2_9.firstTime_le_one a _)).subset.trans
      (by rintro _ ⟨r, hr, rfl⟩; exact ha ⟨r, ⟨hr.1, hr.2.trans (N2_9.firstTime_le_one a _)⟩, rfl⟩)) hxh hT

end IGBlueprint.Lib.N36_2Fin.Phy
