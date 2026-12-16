import IGBlueprint.Lib.N17_2Layout

/-!
# Node 17.2: the kernel sees the chambers of the layout

`HasCut` asserts the validity of the layout of almost every curve, but the conditional law of the
pieces at almost every layout `L`. Validity is not a measurable property of the layout, so it is
transported through the kernel: the kernel at `L` charges only curves whose layout has the
observed data of `L` (`ae_obs`), and an open chamber is determined by its observed data on a
countable dense set (`chamber_eq`). Hence the chambers of almost every layout are marked and lie
in `half` at the active indices (`ae_valid`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N17_2Cell

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N17_2Mix IGBlueprint.Lib.N17_2Layout

attribute [local instance] sphMetric sph_secondCountable

theorem sph_borel' : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borel'

/-! ### The kernel sees measurable observations -/

theorem ae_obs {Λ Y : Type} [MeasurableSpace Λ] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y] [T1Space Y] {P : Measure Curve}
    [IsFiniteMeasure P] {F : Curve → Λ} {K : Λ → Measure Curve} (hF : Measurable F)
    (hK : Measurable K) (h : Given P F id K) (g : Λ → Y) (hg : Measurable g) :
    ∀ᵐ x ∂P.map F, ∀ᵐ c ∂K x, g (F c) = g x := by
  let B := TopologicalSpace.countableBasis Y
  haveI : Countable B := (TopologicalSpace.countable_countableBasis Y).to_subtype
  have hBm : ∀ b : B, MeasurableSet (F ⁻¹' (g ⁻¹' (b : Set Y))) := fun b =>
    hF (hg (TopologicalSpace.isOpen_of_mem_countableBasis b.2).measurableSet)
  have h2 : ∀ᵐ x ∂P.map F, ∀ b : B,
      K x (F ⁻¹' (g ⁻¹' (b : Set Y))) = (g ⁻¹' (b : Set Y)).indicator 1 x := by
    rw [ae_all_iff]
    exact fun b => ae_given_preimage hF hK h
      (hg (TopologicalSpace.isOpen_of_mem_countableBasis b.2).measurableSet)
  filter_upwards [h2, h.2.2.2.1] with x hx hpx
  have h3 : ∀ b : B, ∀ᵐ c ∂K x, g x ∈ (b : Set Y) → g (F c) ∈ (b : Set Y) := fun b => by
    by_cases hb : g x ∈ (b : Set Y)
    · have e := hx b
      rw [indicator_of_mem (show x ∈ g ⁻¹' (b : Set Y) from hb), Pi.one_apply] at e
      have hae : ∀ᵐ c ∂K x, c ∈ F ⁻¹' (g ⁻¹' (b : Set Y)) := by
        rw [ae_iff]
        exact (prob_compl_eq_zero_iff (hBm b)).2 e
      filter_upwards [hae] with c hc _
      exact hc
    · exact Eventually.of_forall fun c hc => absurd hc hb
  filter_upwards [ae_all_iff.2 h3] with c hc
  by_contra hne
  obtain ⟨b, hbB, hxb, hbsub⟩ :=
    (TopologicalSpace.isBasis_countableBasis Y).exists_subset_of_mem_open
      (mem_compl_singleton_iff.2 (Ne.symm hne)) isOpen_compl_singleton
  exact hbsub (hc ⟨b, hbB⟩ hxb) rfl

/-! ### Chambers from their observed data -/

/-- The observed distance to the complement. -/
def cd (C : Chamber) (z : Sph) : ℝ := sInf {r | ∃ u ∈ C.Uᶜ, r = sdist z u}

theorem cd_bdd (C : Chamber) (z : Sph) : BddBelow {r | ∃ u ∈ C.Uᶜ, r = sdist z u} :=
  ⟨0, by
    rintro _ ⟨u, -, rfl⟩
    exact N17_2Far.sdist_nonneg z u⟩

theorem cd_le {C : Chamber} {z u : Sph} (hu : u ∈ C.Uᶜ) : cd C z ≤ sdist z u :=
  csInf_le (cd_bdd C z) ⟨u, hu, rfl⟩

theorem le_cd {C : Chamber} (hn : C.Uᶜ.Nonempty) {z : Sph} {r : ℝ}
    (h : ∀ u ∈ C.Uᶜ, r ≤ sdist z u) : r ≤ cd C z := by
  obtain ⟨u₀, hu₀⟩ := hn
  refine le_csInf ⟨_, u₀, hu₀, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

theorem cd_sub_le {C : Chamber} (hn : C.Uᶜ.Nonempty) (z z' : Sph) :
    cd C z ≤ cd C z' + sdist z z' := by
  have : cd C z - sdist z z' ≤ cd C z' := le_cd hn fun u hu => by
    have h1 := cd_le (z := z) hu
    have h2 := sdist_triangle z z' u
    linarith
  linarith

theorem continuous_cd {C : Chamber} (hn : C.Uᶜ.Nonempty) : Continuous (cd C) := by
  have hK : (0 : ℝ) ≤ π / 2 := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (π / 2)) fun z z' => ?_).continuous
  rw [Real.coe_toNNReal _ hK, Real.dist_eq, abs_sub_le_iff]
  have h1 := cd_sub_le hn z z'
  have h2 := cd_sub_le hn z' z
  have h3 := sdist_le_dist z z'
  have h4 := sdist_le_dist z' z
  rw [dist_comm z' z] at h4
  constructor <;> linarith

theorem cd_eq_zero_iff {C : Chamber} (ho : IsOpen C.U) (hn : C.Uᶜ.Nonempty) {z : Sph} :
    cd C z = 0 ↔ z ∈ C.Uᶜ := by
  constructor
  · intro h
    by_contra hz
    rw [mem_compl_iff, not_not] at hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho z hz
    have : r ≤ cd C z := le_cd hn fun u hu => by
      have hnot : u ∉ Metric.ball z r := fun hb => hu (hball hb)
      rw [Metric.mem_ball, not_lt, dist_comm] at hnot
      exact hnot.trans (dist_le_sdist z u)
    linarith
  · intro hz
    refine le_antisymm ?_ (le_cd hn fun u _ => N17_2Far.sdist_nonneg z u)
    have := cd_le (z := z) hz
    rwa [sdist_self] at this

/-- **Open chambers are determined by their observed data on a dense set.** -/
theorem chamber_eq {A B : Chamber} (hA : IsOpen A.U) (hB : IsOpen B.U) (hAn : A.Uᶜ.Nonempty)
    (hBn : B.Uᶜ.Nonempty) {S : Set Sph} (hS : Dense S) (hd : ∀ z ∈ S, cd A z = cd B z)
    (he : A.enter = B.enter) (hl : A.leave = B.leave) : A = B := by
  have h1 : cd A = cd B := Continuous.ext_on hS (continuous_cd hAn) (continuous_cd hBn) hd
  have hc : A.Uᶜ = B.Uᶜ := by
    ext z
    rw [← cd_eq_zero_iff hA hAn, ← cd_eq_zero_iff hB hBn, h1]
  have hU : A.U = B.U := compl_injective hc
  rcases A with ⟨U, e, l⟩
  rcases B with ⟨U', e', l'⟩
  rw [Chamber.mk.injEq]
  exact ⟨hU, he, hl⟩

/-- The observation of a chamber (the map defining its measurable structure). -/
def obsC (C : Chamber) : (Sph → ℝ) × Sph × Sph × Bool × Bool :=
  ((fun z => sInf {r | ∃ u ∈ C.Uᶜ, r = sdist z u}), C.enter, C.leave, decide (IsOpen C.U),
    decide (C.U = univ))

theorem measurable_obsC : Measurable obsC := comap_measurable _

/-! ### The chambers of almost every layout -/

theorem ae_chamber {Λ : Type} [MeasurableSpace Λ] {P : Measure Curve} [IsFiniteMeasure P]
    {F : Curve → Λ} {K : Λ → Measure Curve} (hF : Measurable F) (hK : Measurable K)
    (h : Given P F id K) (dsk : Λ → ℕ → Chamber) (hdsk : ∀ i, Measurable fun L => dsk L i) :
    ∀ᵐ x ∂P.map F, ∀ᵐ c ∂K x, ∀ i, (dsk (F c) i).marked → (dsk (F c) i).U ⊆ half →
      dsk (F c) i = dsk x i := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense Sph
  haveI : Countable S := hSc.to_subtype
  have hob := measurable_obsC
  have a1 : ∀ i (z : S), ∀ᵐ x ∂P.map F, ∀ᵐ c ∂K x, cd (dsk (F c) i) z = cd (dsk x i) z :=
    fun i z => ae_obs hF hK h (fun L => cd (dsk L i) z)
      (((measurable_pi_apply (z : Sph)).comp (measurable_fst.comp hob)).comp (hdsk i))
  have a2 : ∀ i, ∀ᵐ x ∂P.map F, ∀ᵐ c ∂K x, (dsk (F c) i).enter = (dsk x i).enter :=
    fun i => ae_obs hF hK h (fun L => (dsk L i).enter)
      ((measurable_fst.comp (measurable_snd.comp hob)).comp (hdsk i))
  have a3 : ∀ i, ∀ᵐ x ∂P.map F, ∀ᵐ c ∂K x, (dsk (F c) i).leave = (dsk x i).leave :=
    fun i => ae_obs hF hK h (fun L => (dsk L i).leave)
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hob))).comp (hdsk i))
  have a4 := ae_bits hF hK h (fun L i => decide (IsOpen (dsk L i).U)) fun i =>
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hob)))).comp
      (hdsk i)
  have a5 := ae_bits hF hK h (fun L i => decide ((dsk L i).U = univ)) fun i =>
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hob)))).comp
      (hdsk i)
  have b1 : ∀ᵐ x ∂P.map F, ∀ i (z : S), ∀ᵐ c ∂K x, cd (dsk (F c) i) z = cd (dsk x i) z := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact a1 i
  filter_upwards [b1, ae_all_iff.2 a2, ae_all_iff.2 a3, a4, a5] with x h1 h2 h3 h4 h5
  have c1 : ∀ᵐ c ∂K x, ∀ i (z : S), cd (dsk (F c) i) z = cd (dsk x i) z :=
    ae_all_iff.2 fun i => ae_all_iff.2 (h1 i)
  filter_upwards [c1, ae_all_iff.2 h2, ae_all_iff.2 h3, h4, h5] with c d1 d2 d3 d4 d5
  intro i hm hh
  have hfo : StripChart (dsk (F c) i).chart (dsk (F c) i).U (dsk (F c) i).enter
      (dsk (F c) i).leave := Classical.epsilon_spec hm
  have hAo : IsOpen (dsk (F c) i).U := hfo.1.1.1.2.1.1
  have hAn : (dsk (F c) i).Uᶜ.Nonempty := ⟨pole, fun hp => N17_2Comp.pole_not_mem_half (hh hp)⟩
  have e4 := decide_eq_decide.1 (congrFun d4 i)
  have e5 := decide_eq_decide.1 (congrFun d5 i)
  have hBo : IsOpen (dsk x i).U := e4.1 hAo
  have hBn : (dsk x i).Uᶜ.Nonempty := nonempty_compl.2 fun hU => by
    obtain ⟨p, hp⟩ := hAn
    exact hp (by rw [e5.2 hU]; exact mem_univ p)
  exact chamber_eq hAo hBo hAn hBn hSd (fun z hz => d1 i ⟨z, hz⟩) (d2 i) (d3 i)

/-- **Validity at almost every layout.** -/
theorem ae_valid {Λ : Type} [MeasurableSpace Λ] {P : Measure Curve} [IsFiniteMeasure P]
    {F : Curve → Λ} {K : Λ → Measure Curve} (hF : Measurable F) (hK : Measurable K)
    (h : Given P F id K) (act : Λ → ℕ → Bool) (hact : ∀ i, Measurable fun L => act L i)
    (dsk : Λ → ℕ → Chamber) (hdsk : ∀ i, Measurable fun L => dsk L i)
    (hv : ∀ᵐ c ∂P, ∀ i, act (F c) i = true → (dsk (F c) i).marked ∧ (dsk (F c) i).U ⊆ half) :
    ∀ᵐ x ∂P.map F, ∀ i, act x i = true → (dsk x i).marked ∧ (dsk x i).U ⊆ half := by
  filter_upwards [ae_kernel hF hK h hv, ae_bits hF hK h act hact, ae_chamber hF hK h dsk hdsk,
    h.2.2.2.1] with x h1 h2 h3 hpx
  haveI : (ae (K x)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨c, hc1, hc2, hc3⟩ := (h1.and (h2.and h3)).exists
  intro i hi
  have hi' : act (F c) i = true := by
    rw [hc2]
    exact hi
  obtain ⟨hm, hh⟩ := hc1 i hi'
  rw [← hc3 i hm hh]
  exact ⟨hm, hh⟩

end IGBlueprint.Lib.N17_2Cell
