import MoT.Item14Def
import MoT.Anc11Def
import MoT.Anc15Def

/-! # Definitions and lemmas for `AncItems` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- The inverse of a length clock is continuous. -/
theorem clock_inv {ℓ : ℝ → ℝ≥0∞} (hm : StrictMonoOn ℓ unitInterval) (hc : ContinuousOn ℓ unitInterval) :
    ∃ g : ℝ≥0∞ → ℝ, ContinuousOn g (Icc (ℓ 0) (ℓ 1)) ∧ MapsTo g (Icc (ℓ 0) (ℓ 1)) unitInterval ∧
      (∀ u ∈ unitInterval, g (ℓ u) = u) ∧ ∀ y ∈ Icc (ℓ 0) (ℓ 1), ℓ (g y) = y := by
  have hs : SurjOn ℓ unitInterval (Icc (ℓ 0) (ℓ 1)) := intermediate_value_Icc zero_le_one hc
  have h1 : ∀ y ∈ Icc (ℓ 0) (ℓ 1), Function.invFunOn ℓ unitInterval y ∈ unitInterval := fun y hy => Function.invFunOn_mem (hs hy)
  have h2 : ∀ y ∈ Icc (ℓ 0) (ℓ 1), ℓ (Function.invFunOn ℓ unitInterval y) = y := fun y hy => Function.invFunOn_eq (hs hy)
  have h3 : ∀ u ∈ unitInterval, Function.invFunOn ℓ unitInterval (ℓ u) = u := fun u hu => hm.injOn.leftInvOn_invFunOn hu
  refine ⟨Function.invFunOn ℓ unitInterval, ?_, h1, h3, h2⟩
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨ℓ '' (t ∩ unitInterval), ?_, ?_⟩
  · exact ((isCompact_Icc.inter_left ht).image_of_continuousOn (hc.mono inter_subset_right)).isClosed
  · ext y
    constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨_, ⟨hy, h1 y hy'⟩, h2 y hy'⟩, hy'⟩
    · rintro ⟨⟨u, ⟨hu, hu'⟩, rfl⟩, hy'⟩
      exact ⟨by show Function.invFunOn ℓ unitInterval (ℓ u) ∈ t; rwa [h3 u hu'], hy'⟩

theorem clock_image {ℓ : ℝ → ℝ≥0∞} {g : ℝ≥0∞ → ℝ} (hm : StrictMonoOn ℓ unitInterval)
    (h2 : MapsTo g (Icc (ℓ 0) (ℓ 1)) unitInterval) (h3 : ∀ u ∈ unitInterval, g (ℓ u) = u) : g '' Icc (ℓ 0) (ℓ 1) = unitInterval := by
  refine Subset.antisymm h2.image_subset fun u hu => ⟨ℓ u, ⟨?_, ?_⟩, h3 u hu⟩
  · exact hm.monotoneOn unitInterval.zero_mem hu hu.1
  · exact hm.monotoneOn hu unitInterval.one_mem hu.2

/-- The clock carries dense sets of times to dense sets of positions. -/
theorem clock_dense {ℓ : ℝ → ℝ≥0∞} (hc : ContinuousOn ℓ unitInterval) {T : Set ℝ}
    (hT : Ioo (0 : ℝ) 1 ⊆ closure T) : Ioo (ℓ 0) (ℓ 1) ⊆ closure (ℓ '' T) := by
  intro y hy
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hc ⟨hy.1.le, hy.2.le⟩
  have h0 : 0 < u := lt_of_le_of_ne hu.1 fun h => by rw [← h] at hy; exact lt_irrefl _ hy.1
  have h1 : u < 1 := lt_of_le_of_ne hu.2 fun h => by rw [h] at hy; exact lt_irrefl _ hy.2
  exact mem_closure_image (hc.continuousAt (Icc_mem_nhds h0 h1)) (hT ⟨h0, h1⟩)

/-- The bank points of a piece sit at times strictly between `0` and `1`. -/
theorem piece_time {γ : ℝ} {K : Region} {V : Window} {n : ℕ} {A : (Fin n → Curve) → Side → Curve} {r : RawChain (Dec V n)} {d : CutData}
    (hd : d.Of γ K A r) {m : ℕ} (hm : (d.out m).isSome) (s : Side) {x : ℝ} (hx : 0 < x) : (d.piece m).u s x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h, c, -, hp, -⟩ := hd.1 m l' g hg
  obtain ⟨ha, -, hb, -, -, hu, -⟩ := (hp.2 s).2
  have : (d.piece m).u s x ∈ Ioo ((d.piece m).a s) ((d.piece m).b s) := hu ▸ mem_image_of_mem _ hx
  exact ⟨ha.trans_lt this.1, this.2.trans_le hb⟩

/-- A competitor in one bead, together with the sampled realization in the other beads, is a realization of the whole quotient. -/
theorem competitor_realization {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} (hd : IsCut γ r d) {ℓ : ℕ → ℝ → ℝ≥0∞}
    {p₀ : ℕ → ℝ≥0∞ → Sph} (hℓ : InterfaceClock γ r d ℓ)
    (h₀ : LenRealization γ (fun s => (d s).out) {i | (r i).isSome} (fun i => ℓ i 0) (fun i => ℓ i 1) (fun s => (d s).idx) p₀
      (fun s m => ((d s).piece m).F)) {i : ℕ} (hi : (r i).isSome) {P : ℝ → Sph} {G : Side → ℕ → SphereMap} (hP : Competitor d i P G)
    {g : ℝ≥0∞ → ℝ} (g1 : ContinuousOn g (Icc (ℓ i 0) (ℓ i 1))) (g2 : MapsTo g (Icc (ℓ i 0) (ℓ i 1)) unitInterval)
    (g3 : ∀ u ∈ unitInterval, g (ℓ i u) = u) :
    LenRealization γ (fun s => (d s).out) {i | (r i).isSome} (fun i => ℓ i 0) (fun i => ℓ i 1) (fun s => (d s).idx)
      (Function.update p₀ i (P ∘ g)) (fun s m => if (d s).idx m = i then G s m else ((d s).piece m).F) := by
  obtain ⟨hm, hc⟩ := hℓ.1 i hi
  have him : (P ∘ g) '' Icc (ℓ i 0) (ℓ i 1) = P '' unitInterval := by rw [image_comp, clock_image hm g2 g3]
  refine ⟨h₀.lt, h₀.disj, h₀.into, h₀.onto, h₀.arc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases h : j = i
    · subst h; rw [Function.update_self]; exact hP.cont.comp g1 g2
    · rw [Function.update_of_ne h]; exact h₀.cont j hj
  · intro j hj
    by_cases h : j = i
    · subst h; rw [Function.update_self, Function.comp_apply, g3 0 unitInterval.zero_mem]; exact hP.start
    · rw [Function.update_of_ne h]; exact h₀.start j hj
  · intro j hj
    by_cases h : j = i
    · subst h; rw [Function.update_self, Function.comp_apply, g3 1 unitInterval.one_mem]; exact hP.finish
    · rw [Function.update_of_ne h]; exact h₀.finish j hj
  · intro j hj
    by_cases h : j = i
    · subst h; rw [Function.update_self]; exact hP.inside.comp g2
    · rw [Function.update_of_ne h]; exact h₀.inside j hj
  · intro s m hsm
    by_cases h : (d s).idx m = i
    · obtain ⟨U, hU, hG⟩ := hP.conf s m hsm h
      refine ⟨U, ?_, by simpa only [h, ite_true] using hG⟩
      simp only [h, Function.update_self]
      rwa [him]
    · obtain ⟨U, hU, hG⟩ := h₀.conf s m hsm
      refine ⟨U, ?_, by simpa only [h, ite_false] using hG⟩
      simp only [Function.update_of_ne h]
      exact hU
  · intro s m s' m' hsm hsm' ht hG
    by_cases h : (d s).idx m = i
    · have h' : (d s').idx m' = i := (show (d s).idx m = (d s').idx m' from ht) ▸ h
      simp only [h, h', ite_true] at hG
      obtain ⟨U, hU, hu⟩ := hP.conf s m hsm h
      have := (hP.fill U hU).unique (y₁ := (s, m)) (y₂ := (s', m')) ⟨hsm, h, hu.2.2.1.image_eq⟩
        ⟨hsm', h', by rw [← hG]; exact hu.2.2.1.image_eq⟩
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    · have h' : ¬ (d s').idx m' = i := (show (d s).idx m = (d s').idx m' from ht) ▸ h
      simp only [h, h', ite_false] at hG
      exact h₀.distinct s m s' m' hsm hsm' ht hG
  · intro j hj
    by_cases h : j = i
    · subst h
      obtain ⟨T, hT, hT', hl⟩ := hP.land
      refine ⟨ℓ j '' T, ?_, clock_dense hc hT', fun s m x hsm hj' hx hy => ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        have hu' : u ∈ unitInterval := ⟨(hT hu).1.le, (hT hu).2.le⟩
        exact ⟨hm unitInterval.zero_mem hu' (hT hu).1, hm hu' unitInterval.one_mem (hT hu).2⟩
      · have hj'' : (d s).idx m = j := hj'
        have hpos := hℓ.2 s m x hsm hx
        rw [hj''] at hpos
        have ht := piece_time (hd s) hsm s.opp hx
        have ht' : ((d s).piece m).u s.opp x ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
        obtain ⟨u, hu, hu'⟩ := hy
        have he : u = ((d s).piece m).u s.opp x :=
          hm.injOn ⟨(hT hu).1.le, (hT hu).2.le⟩ ht' (hu'.trans hpos.symm)
        simp only [hj'', ite_true, Function.update_self, Function.comp_apply]
        rw [← hpos, g3 _ ht']
        exact hl s m x hsm hj'' hx (he ▸ hu)
    · obtain ⟨T, hT, hT', hl⟩ := h₀.land j hj
      refine ⟨T, hT, hT', fun s m x hsm hj' hx hy => ?_⟩
      have hj'' : (d s).idx m ≠ i := fun h' => h ((show (d s).idx m = j from hj').symm.trans h')
      simp only [hj'', ite_false, Function.update_of_ne h]
      exact hl s m x hsm hj' hx hy
  · intro s m x hsm hx
    by_cases h : (d s).idx m = i
    · simp only [h, ite_true]; exact hP.outer s m x hsm h hx
    · simp only [h, ite_false]; exact h₀.outer s m x hsm hx

end MoT.Anc
