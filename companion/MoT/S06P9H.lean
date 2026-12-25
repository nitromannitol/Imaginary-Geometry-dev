import MoT.S06P9G
import MoT.S06P2

/-!
# 6.P9, part H: the clock is a Borel function of the original space (09-marks 329 to 331)

The components with area larger than `ε` which have ended by the time `t` are counted, up to one, by the area observations up to `t` (6.P2), and these are stopping times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P9

open Anc6 Sk06 S06P2

variable {γ w : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}

/-! ## The number of observations -/

variable (γ D S H) in
/-- The number of the area observations of level `ε` up to the time `t`. -/
def obsNum (ε : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ∑' i, if obs D S H γ ε i ω ≤ t then 1 else 0

theorem obsNum_eq {ε : ℝ} {t : ℝ≥0} (h : {i | obs D S H γ ε i ω ≤ t}.Finite) :
    (obsNum γ D S H ε t ω).toReal = {i | obs D S H γ ε i ω ≤ t}.ncard := by
  have e : obsNum γ D S H ε t ω = ({i | obs D S H γ ε i ω ≤ t}.encard : ℝ≥0∞) := by
    rw [← ENNReal.tsum_set_one, tsum_subtype {i | obs D S H γ ε i ω ≤ t} (fun _ => (1 : ℝ≥0∞))]
    refine tsum_congr fun i => ?_
    simp only [indicator_apply]
    rfl
  rw [e, ← h.cast_ncard_eq]
  simp

theorem aemeasurable_obsNum [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ} (E : Exploration γ w P 𝒢 D S H pos) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ≥0) : AEMeasurable (obsNum γ D S H ε t) P := by
  refine AEMeasurable.tsum fun i => ?_
  obtain ⟨τ, hτ, he⟩ := obs_stop E hε i
  refine ⟨fun ω => if τ ω ≤ t then 1 else 0, Measurable.ite ((plus P 𝒢).le t _ (hτ t)) measurable_const measurable_const, ?_⟩
  filter_upwards [he] with ω h
  rw [h]

/-- The observations up to `t` are as many as the components with area `> ε` which have ended, or one more. -/
theorem obs_count (p : Path γ D S H pos ω) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    {i | obs D S H γ ε i ω ≤ t}.Finite ∧
    {g : Gap D S ω | g.1.2 ≤ t ∧ ENNReal.ofReal ε < g.area γ H}.ncard ≤ {i | obs D S H γ ε i ω ≤ t}.ncard ∧
    {i | obs D S H γ ε i ω ≤ t}.ncard ≤ {g : Gap D S ω | g.1.2 ≤ t ∧ ENNReal.ofReal ε < g.area γ H}.ncard + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := p.obs_spec hε
  have hfin : {i | obs D S H γ ε i ω ≤ t}.Finite := by
    obtain ⟨j, hj⟩ := p.exhaust (t + 1)
    refine (h2 j).subset fun i hi => lt_of_le_of_lt hi (WithTop.coe_lt_coe.2 ((lt_add_one t).trans_le hj))
  have h5 : ∀ g : Gap D S ω, ∃ i, ENNReal.ofReal ε < g.area γ H → ∃ s ∈ Ioo g.1.1 g.1.2, obs D S H γ ε i ω = s := fun g => by
    by_cases hg : ENNReal.ofReal ε < g.area γ H
    · obtain ⟨i, hi, -⟩ := h3 g hg
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose φ hφ using h5
  set B := {g : Gap D S ω | g.1.2 ≤ t ∧ ENNReal.ofReal ε < g.area γ H}
  have hinj : InjOn φ B := fun g hg g' hg' e => by
    obtain ⟨s, hs, h⟩ := hφ g hg.2
    obtain ⟨s', hs', h'⟩ := hφ g' hg'.2
    rw [← e, h] at h'
    rw [← WithTop.coe_injective h'] at hs'
    exact gap_eq hs hs'
  have hsub : φ '' B ⊆ {i | obs D S H γ ε i ω ≤ t} := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨s, hs, h⟩ := hφ g hg.2
    show obs D S H γ ε (φ g) ω ≤ t
    rw [h]
    exact WithTop.coe_le_coe.2 (hs.2.le.trans hg.1)
  have key : ∀ i, obs D S H γ ε i ω ≤ t → ∃ (g : Gap D S ω) (s : ℝ≥0), s ∈ Ioo g.1.1 g.1.2 ∧ obs D S H γ ε i ω = s ∧ s ≤ t ∧ φ g = i ∧
      ENNReal.ofReal ε < g.area γ H := fun i hi => by
    have hne : obs D S H γ ε i ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hi
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hne
    have hl := (h1 i hne).1
    rw [Legal, mem_ofPred_eq, tm_eq hs.symm] at hl
    obtain ⟨g, hg⟩ := p.exists_gap hl.2.1 hl.2.2
    have ha := h4 g i s hg hs.symm
    refine ⟨g, s, hg, hs.symm, WithTop.coe_le_coe.1 (hs ▸ hi), ?_, ha⟩
    exact (h3 g ha).unique (hφ g ha) ⟨s, hg, hs.symm⟩
  refine ⟨hfin, ?_, ?_⟩
  · rw [← hinj.ncard_image]; exact ncard_le_ncard hsub hfin
  · rw [← hinj.ncard_image]
    have hfB := hfin.subset hsub
    by_cases hx : ∃ i₀, obs D S H γ ε i₀ ω ≤ t ∧ i₀ ∉ φ '' B
    · obtain ⟨i₀, h6, h7⟩ := hx
      refine (ncard_le_ncard (t := insert i₀ (φ '' B)) (fun i hi => ?_) (hfB.insert _)).trans (ncard_insert_le _ _)
      by_cases h8 : i ∈ φ '' B
      · exact Or.inr h8
      · obtain ⟨g, s, a1, -, a3, a4, a5⟩ := key i hi
        obtain ⟨g', s', b1, -, b3, b4, b5⟩ := key i₀ h6
        have c1 : t ∈ Ioo g.1.1 g.1.2 := ⟨a1.1.trans_le a3, not_le.1 fun h => h8 ⟨g, ⟨h, a5⟩, a4⟩⟩
        have c2 : t ∈ Ioo g'.1.1 g'.1.2 := ⟨b1.1.trans_le b3, not_le.1 fun h => h7 ⟨g', ⟨h, b5⟩, b4⟩⟩
        exact Or.inl (by rw [← a4, ← b4, gap_eq c1 c2])
    · push Not at hx
      exact (ncard_le_ncard (fun i hi => hx i hi) hfB).trans (Nat.le_succ _)

/-! ## The clock on the original space -/

theorem count_at {m : Size} {f : ℝ≥0 → ℝ≥0} (h : CountClock D S ω γ w H m f) (t : ℝ≥0) :
    Tendsto (fun ε : ℝ => ((largeBy D S ω γ H m ε t).ncard : ℝ) / (tailOf γ w m ε).toReal) (𝓝[>] 0) (𝓝 (f t : ℝ)) :=
  (tendstoLocallyUniformlyOn_univ.2 h.2).tendsto_at (mem_univ t)

theorem clock_unique {m : Size} {f f' : ℝ≥0 → ℝ≥0} (h : CountClock D S ω γ w H m f) (h' : CountClock D S ω γ w H m f') : f = f' :=
  funext fun t => NNReal.coe_injective (tendsto_nhds_unique (count_at h t) (count_at h' t))

variable (γ w D S H) in
/-- The clock of the area counts. -/
def clockA (ω : Ω) : ℝ≥0 → ℝ≥0 := if h : ∃ f, CountClock D S ω γ w H .area f then h.choose else 0

theorem clockA_eq {f : ℝ≥0 → ℝ≥0} (h : CountClock D S ω γ w H .area f) : clockA γ w D S H ω = f := by
  have hh : ∃ f, CountClock D S ω γ w H .area f := ⟨f, h⟩
  unfold clockA; rw [dite_eq_left hh]; exact clock_unique hh.choose_spec h

/-- The levels `1/(n+1)`. -/
def lev (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem lev_pos (n : ℕ) : 0 < lev n := by unfold lev; positivity

theorem lev_tendsto : Tendsto lev atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall lev_pos⟩

/-- The clock is the limit of the normalized numbers of observations. -/
theorem tendsto_obsNum (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {r : RawChain HField} {e : Gap D S ω → ℕ}
    (P : Placed γ w D S H pos ω r e) (t : ℝ≥0) :
    Tendsto (fun n => (obsNum γ D S H (lev n) t ω).toReal / (tailOf γ w .area (lev n)).toReal) atTop (𝓝 (clock₀ S r e t : ℝ)) := by
  have h1 := (count_at (P.count hγ hw hw' .area) t).comp lev_tendsto
  have h2 := (tailOf_inv hγ hw hw' .area).comp lev_tendsto
  have h3 := h1.add h2
  rw [add_zero] at h3
  have hB : ∀ n, largeBy D S ω γ H .area (lev n) t = {g : Gap D S ω | g.1.2 ≤ t ∧ ENNReal.ofReal (lev n) < g.area γ H} := fun n => by
    ext g; exact and_congr_right fun _ => by rw [P.area_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h3 (fun n => ?_) fun n => ?_
  all_goals
    have hT := tailOf_pos hγ hw hw' .area (lev_pos n)
    obtain ⟨a1, a2, a3⟩ := obs_count P.p (lev_pos n) t
    simp only [Function.comp, hB, obsNum_eq a1]
  · exact div_le_div_of_nonneg_right (by exact_mod_cast a2) hT.le
  · rw [← one_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast a3) hT.le

end MoT.S06P9
