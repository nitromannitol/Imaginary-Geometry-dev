import IGBlueprint.Lib.N5_4Transfer
import IGBlueprint.Lib.N4_5ZY
import IGBlueprint.Lib.N6_1Curve

/-!
# Node 5.4: landings of curves and of stages

`Land J F` is the set of curves that visit the real set `J` with their part up to this visit in the
plane set `F`; `SLand J F` is the same for the trace of a stage.

* `mem_land_ofRaw`, `mem_land_through`: a landing does not depend on the parametrization, nor on
  what the curve does after its first visit of a closed set off `F`.
* `path_mem_land`: the path of a stage lands iff its trace does.
* `nullMeasurableSet_land`: the landing event is measurable up to a null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint

local notation "I" => unitInterval

/-- Curves that visit `J` with their part up to this visit in `F`. -/
def Land (J : Set ℝ) (F : Set ℂ) : Set Curve :=
  {c | ∃ t : I, c.rep t ∈ realPt '' J ∧ ∀ u : I, u ≤ t → c.rep u ∈ pt '' F}

/-- Stages whose trace visits `J` within the lifetime with its part up to this visit in `F`. -/
def SLand (J : Set ℝ) (F : Set ℂ) (c : Stage) : Prop :=
  ∃ s₀ : ℝ≥0, (s₀ : ℝ≥0∞) ≤ c.life ∧ (∃ x ∈ J, c.η s₀ = ((x : ℝ) : ℂ)) ∧ ∀ s ≤ s₀, c.η s ∈ F

variable {J : Set ℝ} {F : Set ℂ}

theorem land_of_match {p q : RawCurve} (hm : matchCost q p = 0)
    (h : ∃ t : I, p t ∈ realPt '' J ∧ ∀ u : I, u ≤ t → p u ∈ pt '' F) :
    ∃ t : I, q t ∈ realPt '' J ∧ ∀ u : I, u ≤ t → q u ∈ pt '' F := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨τ, hτ, hall⟩ := N5_4.match_transfer hm σ
  refine ⟨τ, hτ ▸ h1, fun u hu => ?_⟩
  obtain ⟨v, hv, he⟩ := hall u hu
  exact he ▸ h2 v hv

theorem mem_land_ofRaw {p : RawCurve} : Curve.ofRaw p ∈ Land J F ↔
    ∃ t : I, p t ∈ realPt '' J ∧ ∀ u : I, u ≤ t → p u ∈ pt '' F :=
  ⟨land_of_match (by rw [CurveBorel.matchCost_comm]; exact N5_4.rep_match p),
    land_of_match (N5_4.rep_match p)⟩

theorem mem_land_run {c : Curve} : c ∈ Land J F ↔
    ∃ t : I, c.run t ∈ realPt '' J ∧ ∀ u : I, u ≤ t → c.run u ∈ pt '' F := by
  simp only [N1_2.run_eq_rep]
  rfl

theorem land_mono {J' : Set ℝ} {F' : Set ℂ} (hJ : J ⊆ J') (hF : F ⊆ F') : Land J F ⊆ Land J' F' :=
  fun _ ⟨t, h1, h2⟩ => ⟨t, image_mono hJ h1, fun u hu => image_mono hF (h2 u hu)⟩

/-! ### The part up to a closed set -/

theorem firstTime_hit {U : Set Sph} (hU : IsClosed U) (c : Curve) :
    c.firstTime U ∈ I ∧ (c.run (c.firstTime U) ∈ U ∨ c.firstTime U = 1) := by
  set S : Set ℝ := {t ∈ I | c.run t ∈ U} with hS
  have hSc : IsClosed S := by
    have : S = I ∩ c.run ⁻¹' U := rfl
    rw [this]
    exact isClosed_Icc.inter (hU.preimage (N17_2Window.continuous_run c))
  have hcl : IsClosed (insert (1 : ℝ) S) := by
    rw [insert_eq]; exact isClosed_singleton.union hSc
  have hsub : insert (1 : ℝ) S ⊆ I := insert_subset ⟨zero_le_one, le_rfl⟩ fun t ht => ht.1
  have hm : c.firstTime U ∈ insert (1 : ℝ) S :=
    hcl.csInf_mem (insert_nonempty _ _) ⟨0, fun t ht => (hsub ht).1⟩
  refine ⟨hsub hm, ?_⟩
  rcases hm with h | h
  · exact Or.inr h
  · exact Or.inl h.2

/-- **A landing off a closed set is decided by the part up to that set.** -/
theorem mem_land_through {U : Set Sph} (hU : IsClosed U) (hd : Disjoint (pt '' F) U) (c : Curve) :
    c.through U ∈ Land J F ↔ c ∈ Land J F := by
  obtain ⟨hI, hhit⟩ := firstTime_hit hU c
  set τ : I := ⟨c.firstTime U, hI⟩ with hτ
  have e : c.through U = Curve.ofRaw (N6_1C.cut.curry (c.rep, τ)) := N6_1C.part_eq c τ
  rw [e, mem_land_ofRaw]
  have hc : ∀ u : I, (N6_1C.cut.curry (c.rep, τ)) u = c.rep (N6_1C.tmul τ u) := fun u => rfl
  simp only [hc]
  -- a time before `τ` is a product
  have hdiv : ∀ v : I, ∀ w : I, v ≤ N6_1C.tmul τ w → ∃ u : I, u ≤ w ∧ N6_1C.tmul τ u = v := by
    intro v w hv
    have hv' : (v : ℝ) ≤ τ * w := hv
    rcases τ.2.1.lt_or_eq with h0 | h0
    · have h1 : (v : ℝ) / τ ≤ w := by rw [div_le_iff₀ h0]; linarith
      refine ⟨⟨(v : ℝ) / τ, div_nonneg v.2.1 h0.le, h1.trans w.2.2⟩, h1, Subtype.ext ?_⟩
      show (τ : ℝ) * ((v : ℝ) / τ) = v
      field_simp
    · refine ⟨0, w.2.1, Subtype.ext ?_⟩
      show (τ : ℝ) * 0 = v
      rw [← h0, zero_mul] at hv'
      rw [mul_zero]
      exact le_antisymm v.2.1 hv'
  constructor
  · rintro ⟨u, h1, h2⟩
    refine ⟨_, h1, fun v hv => ?_⟩
    obtain ⟨u', hu', rfl⟩ := hdiv v u hv
    exact h2 u' hu'
  · rintro ⟨σ, h1, h2⟩
    have hle : σ ≤ N6_1C.tmul τ 1 := by
      show (σ : ℝ) ≤ τ * 1
      rw [mul_one]
      by_contra hlt
      rw [not_le] at hlt
      have hF := h2 τ (le_of_lt hlt)
      rcases hhit with h | h
      · rw [show c.run (c.firstTime U) = c.rep τ from N1_2.run_eq_rep c τ] at h
        exact Set.disjoint_left.1 hd hF h
      · have : (τ : ℝ) = 1 := h
        linarith [σ.2.2]
    obtain ⟨u, -, rfl⟩ := hdiv σ 1 hle
    exact ⟨u, h1, fun v hv => h2 _ (show (τ : ℝ) * v ≤ τ * u from
      mul_le_mul_of_nonneg_left hv τ.2.1)⟩

/-! ### Stages -/

/-- The raw path of a good stage lands iff its trace does. -/
theorem raw_mem_land {c : Stage} (hc : c ∈ PathMeasurable.good)
    (hconst : c.life ≠ ⊤ → ∀ v : ℝ≥0, c.life.toNNReal ≤ v → c.η v = c.η c.life.toNNReal) :
    Curve.ofRaw (PathMeasurable.raw c) ∈ Land J F ↔ SLand J F c := by
  rw [mem_land_ofRaw]
  have hraw : ∀ u : I, PathMeasurable.raw c u = c.fromTime u := fun u => by
    rw [PathMeasurable.raw_apply, ite_eq_left hc]
  simp only [hraw]
  have hphi : ∀ v : ℝ≥0, (v : ℝ) / (1 + v) ∈ I := fun v =>
    ⟨div_nonneg v.coe_nonneg (by positivity), (N15_1.phi_lt_one v.coe_nonneg).le⟩
  constructor
  · rintro ⟨τ, h1, h2⟩
    -- a time `v` with the landing value and `v/(1+v) ≤ τ`, at most the lifetime
    have key : ∃ v : ℝ≥0, (v : ℝ≥0∞) ≤ c.life ∧ pt (c.η v) ∈ realPt '' J ∧
        (v : ℝ) / (1 + v) ≤ τ := by
      rcases τ.2.2.lt_or_eq with hlt | h1'
      · have e1 : c.fromTime τ = pt (c.η (N15_1.tau τ)) := N6_2.fromTime_of_lt hlt
        have e2 : (N15_1.tau τ : ℝ) / (1 + N15_1.tau τ) = τ := by
          rw [N15_1.coe_tau τ.2.1 hlt, N15_1.phi_tau hlt]
        by_cases hle : (N15_1.tau τ : ℝ≥0∞) ≤ c.life
        · exact ⟨_, hle, e1 ▸ h1, e2.le⟩
        · have htop : c.life ≠ ⊤ := ne_top_of_lt (not_le.1 hle)
          have hle' : c.life.toNNReal ≤ N15_1.tau τ := by
            rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal htop]
            exact (not_le.1 hle).le
          refine ⟨c.life.toNNReal, (ENNReal.coe_toNNReal htop).le, ?_, ?_⟩
          · rw [← hconst htop _ hle', ← e1]; exact h1
          · rw [← e2]
            rcases hle'.lt_or_eq with h | h
            · exact (N15_1.phi_lt (NNReal.coe_nonneg _) (NNReal.coe_lt_coe.2 h)).le
            · rw [h]
      · have hend : c.fromTime τ = c.endPoint := by simp [Stage.fromTime, h1']
        have htop : c.life ≠ ⊤ := by
          intro h
          rw [hend, Stage.endPoint, ite_eq_left h] at h1
          obtain ⟨x, -, hx⟩ := h1
          exact OnePoint.coe_ne_infty _ hx
        refine ⟨c.life.toNNReal, (ENNReal.coe_toNNReal htop).le, ?_, ?_⟩
        · rw [hend, Stage.endPoint, ite_eq_right htop] at h1; exact h1
        · rw [h1']; exact (N15_1.phi_lt_one (NNReal.coe_nonneg _)).le
    obtain ⟨v, hv, hvJ, hvτ⟩ := key
    refine ⟨v, hv, ?_, fun s hs => ?_⟩
    · obtain ⟨x, hx, he⟩ := hvJ
      exact ⟨x, hx, (OnePoint.coe_injective he).symm⟩
    · have hle : (⟨_, hphi s⟩ : I) ≤ τ := by
        show (s : ℝ) / (1 + s) ≤ τ
        refine le_trans ?_ hvτ
        rcases hs.lt_or_eq with h | h
        · exact (N15_1.phi_lt s.coe_nonneg (NNReal.coe_lt_coe.2 h)).le
        · rw [h]
      have := h2 _ hle
      rw [show c.fromTime ((⟨_, hphi s⟩ : I) : ℝ) = pt (c.η s) from N15_1.fromTime_phi c] at this
      obtain ⟨z, hz, he⟩ := this
      exact OnePoint.coe_injective he ▸ hz
  · rintro ⟨s₀, -, ⟨x, hx, hxe⟩, h2⟩
    refine ⟨⟨_, hphi s₀⟩, ?_, fun u hu => ?_⟩
    · rw [show c.fromTime ((⟨_, hphi s₀⟩ : I) : ℝ) = pt (c.η s₀) from N15_1.fromTime_phi c, hxe]
      exact ⟨x, hx, rfl⟩
    · have hu' : (u : ℝ) ≤ (s₀ : ℝ) / (1 + s₀) := hu
      have hlt : (u : ℝ) < 1 := hu'.trans_lt (N15_1.phi_lt_one s₀.coe_nonneg)
      rw [N6_2.fromTime_of_lt hlt]
      refine ⟨_, h2 (N15_1.tau u) ?_, rfl⟩
      have := N15_1.tau_le u.2.1 hu' (N15_1.phi_lt_one s₀.coe_nonneg)
      refine this.trans (le_of_eq (NNReal.eq ?_))
      rw [N15_1.coe_tau (hphi s₀).1 (N15_1.phi_lt_one s₀.coe_nonneg)]
      exact N15_1.tau_inv s₀.coe_nonneg

/-- **The path of a generated stage lands iff its trace does.** -/
theorem path_mem_land {c : Stage} (hg : c.generated) : c.path ∈ Land J F ↔ SLand J F c := by
  have hc := PathMeasurable.good_of_generated hg
  rw [PathMeasurable.path_eq_raw hc]
  refine raw_mem_land hc fun htop v hv => hg.2.2.1 v ?_
  rw [← ENNReal.coe_toNNReal htop]
  exact ENNReal.coe_le_coe.2 hv

/-! ### Measurability -/

theorem mem_land_iff_clq (hJ : IsCompact J) (hJne : J.Nonempty) (hJ0 : (0 : ℝ) ∉ J)
    (hF : IsCompact F) {c : Curve} (h0 : c.run 0 = pt 0) :
    c ∈ Land J F ↔ N5_4.CLQ (realPt '' J) (pt '' F) univ c := by
  have hK : IsClosed (realPt '' J) := (hJ.image N15_1.continuous_realPt).isClosed
  have hF' : IsClosed (pt '' F) := (hF.image OnePoint.continuous_coe).isClosed
  rw [mem_land_run]
  constructor
  · rintro ⟨t, h1, h2⟩
    have ht0 : 0 < (t : ℝ) := by
      refine lt_of_le_of_ne t.2.1 fun h => ?_
      rw [← h, h0] at h1
      obtain ⟨x, hx, he⟩ := h1
      have : ((x : ℝ) : ℂ) = 0 := OnePoint.coe_injective he
      exact hJ0 (by rwa [show x = 0 by exact_mod_cast this] at hx)
    refine N5_4.clq_of (J := J) (T := pt '' F) (U := univ) (d := False) subset_rfl subset_rfl
      subset_rfl isOpen_univ ⟨t, ⟨ht0, t.2.2⟩, h1, ?_, fun _ _ _ => mem_univ _, fun h => h.elim⟩
    rintro _ ⟨s, hs, rfl⟩
    exact h2 ⟨s, hs.1, hs.2.trans t.2.2⟩ hs.2
  · intro h
    obtain ⟨t, ht, h1, h2, -⟩ := N5_4.confinedLanding_of_clq (J := J) (T := pt '' F) (U := univ) hK
      (hJne.image _) subset_rfl hF' subset_rfl isOpen_univ subset_rfl h
    exact ⟨⟨t, ht.1.le, ht.2⟩, h1, fun u hu => h2 ⟨u, ⟨u.2.1, hu⟩, rfl⟩⟩

theorem nullMeasurableSet_land (hJ : IsCompact J) (hJne : J.Nonempty) (hJ0 : (0 : ℝ) ∉ J)
    (hF : IsCompact F) {μ : Measure Curve} (h0 : ∀ᵐ c ∂μ, c.run 0 = pt 0) :
    NullMeasurableSet (Land J F) μ := by
  refine NullMeasurableSet.congr (N5_4.measurableSet_CLQ (realPt '' J) (pt '' F) univ
    (hF.image OnePoint.continuous_coe).isClosed).nullMeasurableSet ?_
  filter_upwards [h0] with c hc
  exact propext (mem_land_iff_clq hJ hJne hJ0 hF hc).symm

end IGBlueprint.Lib.N5_4Fin
