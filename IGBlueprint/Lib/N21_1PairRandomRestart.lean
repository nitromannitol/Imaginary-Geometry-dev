import IGBlueprint.Lib.N21_1PairRawStratum

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

theorem rawStatePath_frozen (a : CircleWord) (z : RawState a) :
    (rawStatePath a z).frozen a := by
  refine ⟨continuous_const,fun _ => continuous_const,fun n hn => ?_,fun t ht => ?_⟩
  · funext t
    simp [rawStatePath,not_lt.2 hn]
  · exact ⟨rfl,fun _ => rfl⟩

/-- On each initial-measurable contact stratum, patch outside the
stratum by a fixed reference state and use the uniform-margin
positive-width construction. -/
theorem exists_radial_restart_on_stratum {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0<q) (a : CircleWord) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB₀ : ∀ ω, B 0 ω=0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    {z : Ω → RawState a} (hzm : Measurable[F 0] z)
    (hOrder : ∀ ω, Monotone (rawStateGap a (z ω)))
    (hRange : ∀ ω i, rawStateGap a (z ω) i∈Icc 0 (2*π))
    (hLive : ∀ ω, ¬(rawStateWord a (z ω)).killed)
    (hNoOpp : ∀ ω, ¬((∃ i : a.Idx,rawStateGap a (z ω) i=0) ∧
      (∃ i : a.Idx,rawStateGap a (z ω) i=2*π)))
    (d : RawStratumIndex a) :
    ∃ X : Ω → Radial, Measurable X ∧ Adapted F (fun t ω => (X ω).past t) ∧
      (∀ ω, (X ω).frozen a) ∧
      ∃ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) ∧
        ∀ᵐ ω ∂P, z ω∈rawStratum a d → RawWindow q μ a (B · ω) (z ω) (X ω) (τ ω) := by
  by_cases he : ∃ ω, z ω∈rawStratum a d
  · obtain ⟨ω₀,h₀⟩ := he
    let b := rawStateWord a (z ω₀)
    let s (ω : Ω) := if z ω∈rawStratum a d then ω else ω₀
    have hs (ω : Ω) : z (s ω)∈rawStratum a d := by
      by_cases h : z ω∈rawStratum a d <;> simp [s,h,h₀]
    let v (ω : Ω) := rawReindex a (z ω₀) (z (s ω))
    have hvm : Measurable[F 0] v := by
      apply (continuous_rawReindex a (z ω₀)).measurable.comp
      have he : (fun ω => z (s ω))=fun ω => if z ω∈rawStratum a d then z ω else z ω₀ := by
        funext ω
        by_cases h : z ω∈rawStratum a d <;> simp [s,h]
      rw [he]
      exact Measurable.ite (hzm (measurableSet_rawStratum a d)) hzm measurable_const
    have hbo : ¬((∃ i : b.Idx,b.gap i=0) ∧ (∃ i : b.Idx,b.gap i=2*π)) := by
      rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
      obtain ⟨i,rfl⟩ := (rawCutLabel a (z ω₀)).surjective i
      obtain ⟨j,rfl⟩ := (rawCutLabel a (z ω₀)).surjective j
      exact hNoOpp ω₀ ⟨⟨i,by simpa only [b,rawCutLabel_gap] using hi⟩,⟨j,by simpa only [b,rawCutLabel_gap] using hj⟩⟩
    have hvo (ω : Ω) : Monotone (rawStateGap b (v ω)) := by
      intro i j hij
      obtain ⟨i,rfl⟩ := (rawCutLabel a (z ω₀)).surjective i
      obtain ⟨j,rfl⟩ := (rawCutLabel a (z ω₀)).surjective j
      simpa only [b,v,rawReindex_gap] using hOrder (s ω) (show i≤j from hij)
    have hvr (ω : Ω) (j : b.Idx) : rawStateGap b (v ω) j∈Icc 0 (2*π) := by
      obtain ⟨i,rfl⟩ := (rawCutLabel a (z ω₀)).surjective j
      simpa only [b,v,rawReindex_gap] using hRange (s ω) i
    have hvp (ω : Ω) (j : b.Idx) :
        (b.gap j=0 ↔ rawStateGap b (v ω) j=0) ∧
        (b.gap j=2*π ↔ rawStateGap b (v ω) j=2*π) := by
      obtain ⟨i,rfl⟩ := (rawCutLabel a (z ω₀)).surjective j
      simpa only [b,v,rawCutLabel_gap,rawReindex_gap] using rawStratum_pattern h₀ (hs ω) i
    have hvmargin (ω : Ω) (j : b.Idx) (hj : ¬(b.gap j=0 ∨ b.gap j=2*π)) :
        rawStateGap b (v ω) j∈Icc (2*rawMargin d.2.2) (2*π-2*rawMargin d.2.2) := by
      obtain ⟨i,rfl⟩ := (rawCutLabel a (z ω₀)).surjective j
      simpa only [b,v,rawReindex_gap] using rawStratum_margin h₀ (hs ω)
        (show ¬(rawStateGap a (z ω₀) i=0 ∨ rawStateGap a (z ω₀) i=2*π) from by
          simpa only [b,rawCutLabel_gap] using hj)
    obtain ⟨X,hXm,hXa,hXf,τ,hτ,hX⟩ := exists_radial_warm_restart (μ := μ) hq (hLive ω₀) hbo
      hB hBc hB₀ hnull hvm (rawMargin_pos d.2.2) (rawMargin_small d.2.2) hvo hvr hvp hvmargin
    refine ⟨X,hXm,hXa,fun ω => (frozen_rawCutWord a (z ω₀) (X ω)).1 (hXf ω),τ,hτ,?_⟩
    filter_upwards [hX] with ω hx hω
    have hh := rawWindow_rawCutWord hx
    have hsz : z (s ω)=z ω := by simp [s,hω]
    simpa only [hsz] using hh
  · let R := rawStatePath a (0,fun _ => 0)
    refine ⟨fun _ => R,measurable_const,fun _ => measurable_const,fun _ => rawStatePath_frozen a _,fun _ => 0,?_,?_⟩
    · exact isStoppingTime_const _ _
    · exact ae_of_all _ fun ω h => (he ⟨ω,h⟩).elim

/-- Countably many contact strata and rational interior margins cover
every ordered live random state with no simultaneous opposite contacts. -/
theorem exists_radial_random_restart {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0<q) (a : CircleWord) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB₀ : ∀ ω, B 0 ω=0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    {z : Ω → RawState a} (hzm : Measurable[F 0] z)
    (hOrder : ∀ ω, Monotone (rawStateGap a (z ω)))
    (hRange : ∀ ω i, rawStateGap a (z ω) i∈Icc 0 (2*π))
    (hLive : ∀ ω, ¬(rawStateWord a (z ω)).killed)
    (hNoOpp : ∀ ω, ¬((∃ i : a.Idx,rawStateGap a (z ω) i=0) ∧
      (∃ i : a.Idx,rawStateGap a (z ω) i=2*π))) :
    ∃ X : Ω → Radial, Measurable X ∧ Adapted F (fun t ω => (X ω).past t) ∧
      (∀ ω, (X ω).frozen a) ∧
      ∃ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) ∧
        ∀ᵐ ω ∂P, RawWindow q μ a (B · ω) (z ω) (X ω) (τ ω) := by
  obtain ⟨d,hd⟩ := exists_surjective_nat (RawStratumIndex a)
  let p (n : ℕ) (ω : Ω) : Prop := z ω∈rawStratum a (d n)
  have hp (ω : Ω) : ∃ n, p n ω := by
    obtain ⟨j,hj⟩ := exists_rawStratum a (z ω) (hRange ω)
    obtain ⟨n,rfl⟩ := hd j
    exact ⟨n,hj⟩
  have hpMeas (n : ℕ) : MeasurableSet[F 0] {ω | p n ω} := hzm (measurableSet_rawStratum a (d n))
  let k (ω : Ω) := Nat.find (hp ω)
  have hk (ω : Ω) : p (k ω) ω := Nat.find_spec (hp ω)
  have hkm : Measurable[F 0] k := measurable_find hp hpMeas
  have he (n : ℕ) := exists_radial_restart_on_stratum (μ := μ) hq a hB hBc hB₀ hnull
    hzm hOrder hRange hLive hNoOpp (d n)
  choose X hXm hXa hXf τ hτ hX using he
  let Y (ω : Ω) := X (k ω) ω
  let η (ω : Ω) := τ (k ω) ω
  have hchoose {m : MeasurableSpace Ω} {α : Type} [MeasurableSpace α]
      (hm : Measurable[m] k) {g : ℕ → Ω → α} (hg : ∀ n, Measurable[m] (g n)) :
      Measurable[m] (fun ω => g (k ω) ω) := by
    letI : MeasurableSpace Ω := m
    have hh : Measurable (fun p : Ω × ℕ => g p.2 p.1) :=
      measurable_from_prod_countable_left hg
    exact hh.comp (measurable_id.prodMk hm)
  refine ⟨Y,hchoose (hkm.mono (F.le 0) le_rfl) hXm,
    fun t => hchoose (hkm.mono (F.mono (show 0 ≤ t from bot_le)) le_rfl) (fun n => hXa n t),
    fun ω => hXf (k ω) ω,η,?_,?_⟩
  · intro t
    have hset : {ω | (η ω : WithTop ℝ≥0)≤t}=
        ⋃ n : ℕ, {ω | k ω=n} ∩ {ω | (τ n ω : WithTop ℝ≥0)≤t} := by
      ext ω
      simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun h => ⟨k ω,rfl,h⟩,by rintro ⟨n,hn,h⟩; simpa only [η,hn] using h⟩
    rw [hset]
    exact MeasurableSet.iUnion fun n =>
      ((hkm.mono (F.mono (show 0 ≤ t from bot_le)) le_rfl) (measurableSet_singleton n)).inter (hτ n t)
  · have hall : ∀ᵐ ω ∂P, ∀ n, p n ω → RawWindow q μ a (B · ω) (z ω) (X n ω) (τ n ω) :=
      ae_all_iff.2 hX
    filter_upwards [hall] with ω hw
    exact hw (k ω) (hk ω)

end IGBlueprint.Lib.N21_1Pair
