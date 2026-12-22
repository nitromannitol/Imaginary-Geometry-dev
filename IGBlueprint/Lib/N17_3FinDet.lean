import IGBlueprint.Lib.N17_3FinComp
import IGBlueprint.Lib.N17_1FinProd

/-!
# Node 17.3: a path is determined by its pieces in the gaps

`Runs L G c`: the path traverses the chambers of `G` in the order opposite to that of `L`. `runs_eq`: the pieces
determine such a path. `runs_star`: the reversed reflection of a path. `pieces_unique`: the law of such a path is
determined by the laws of its pieces, if they are independent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (starPath)
open IGBlueprint.Lib.N17_1Fin (measurable_piece pieces_prod)

local notation "I" => unitInterval

/-- The path traverses the chambers of `G` against the order of `L`. -/
structure Runs (L : Curve) (G : Set Chamber) (c : Curve) : Prop where
  tiled : Tiled c G
  order : ∀ C ∈ G, ∀ D ∈ G, C ≠ D → (C.prior D c ↔ L.precedes D.enter C.leave)

theorem runs_of {L R c : Curve} (h : frontierOrder L R c) : Runs L {C | C.gap L R} c :=
  ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩

/-! ### Enumeration -/

theorem tiled_countable {c : Curve} {G : Set Chamber} (h : Tiled c G) : G.Countable := by
  refine PairwiseDisjoint.countable_of_isOpen (s := fun C => Ioo (C.first c) (C.last c)) ?_
    (fun _ _ => isOpen_Ioo) fun C hC => nonempty_Ioo.2 (h.1 C hC).2.2.2.1
  intro C hC D hD hne
  refine disjoint_left.2 fun x h1 h2 => ?_
  rcases h.2.1 C hC D hD hne with h3 | h3
  · exact absurd (h1.2.le.trans h3) (not_le.2 h2.1)
  · exact absurd (h2.2.le.trans h3) (not_le.2 h1.1)

/-- An enumeration of a countable family of chambers. -/
theorem exists_enum {G : Set Chamber} (h : G.Countable) : ∃ (A : Set ℕ) (E : ℕ → Chamber), InjOn E A ∧ E '' A = G := by
  obtain ⟨f, hf⟩ := countable_iff_exists_injOn.1 h
  have h1 : ∀ C ∈ G, Function.invFunOn f G (f C) = C := fun C hC => hf.leftInvOn_invFunOn hC
  refine ⟨f '' G, Function.invFunOn f G, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ e
    rw [h1 C hC, h1 D hD] at e; rw [e]
  · rw [image_image]
    ext C
    constructor
    · rintro ⟨D, hD, rfl⟩; show Function.invFunOn f G (f D) ∈ G; rwa [h1 D hD]
    · exact fun hC => ⟨C, hC, h1 C hC⟩

/-- The traversal of a tiled path. -/
theorem laid_of {c : Curve} {G : Set Chamber} (h : Tiled c G) {A : Set ℕ} {E : ℕ → Chamber} (hE : InjOn E A)
    (hG : ∀ i ∈ A, E i ∈ G) (hG' : ∀ C ∈ G, ∃ i ∈ A, E i = C) :
    Laid c.run A E (fun i => (E i).first c) fun i => (E i).last c := by
  have ht : ∀ i ∈ A, (E i).piece c = c.part ((E i).first c) ((E i).last c) := fun _ _ => rfl
  have hI : ∀ i ∈ A, (E i).first c ∈ I ∧ (E i).last c ∈ I ∧ c.run ((E i).first c) = (E i).enter ∧
      c.run ((E i).last c) = (E i).leave := fun i hi => by
    obtain ⟨-, h1, h2, -⟩ := h.1 _ (hG i hi)
    exact ⟨(N17_2Step.firstTime_spec h1).1, (N17_2Step.firstTime_spec h2).1, (N17_2Step.firstTime_spec h1).2,
      (N17_2Step.firstTime_spec h2).2⟩
  have htr : ∀ i ∈ A, ((E i).piece c).trace = c.run '' Icc ((E i).first c) ((E i).last c) := fun i hi =>
    N15_1.trace_part c (hI i hi).1.1 (h.1 _ (hG i hi)).2.2.2.1.le (hI i hi).2.1.2
  refine ⟨⟨fun i hi => ⟨(hI i hi).1.1, (h.1 _ (hG i hi)).2.2.2.1, (hI i hi).2.1.2⟩, fun i hi j hj hij =>
    h.2.1 _ (hG i hi) _ (hG j hj) fun e => hij (hE hi hj e), fun a b ha hab hb => ?_⟩,
    fun i hi => (hI i hi).2.2.1, fun i hi => (hI i hi).2.2.2, fun i hi => ?_, fun i hi => ?_,
    fun i hi => marked_ne (h.1 _ (hG i hi)).1⟩
  · obtain ⟨C, hC, hx⟩ := h.2.2 a b ha hab hb
    obtain ⟨i, hi, rfl⟩ := hG' C hC
    exact ⟨i, hi, hx⟩
  · rw [← htr i hi]; exact (h.1 _ (hG i hi)).2.2.2.2.1
  · rw [← htr i hi]; exact (h.1 _ (hG i hi)).2.2.2.2.2

/-- **The pieces determine the path.** -/
theorem runs_eq {L : Curve} {G : Set Chamber} {c d : Curve} (hc : Runs L G c) (hd : Runs L G d)
    (h : ∀ C ∈ G, C.piece c = C.piece d) : c = d := by
  obtain ⟨A, E, hE, hG⟩ := exists_enum (tiled_countable hc.tiled)
  have h1 : ∀ i ∈ A, E i ∈ G := fun i hi => hG ▸ mem_image_of_mem E hi
  have h2 : ∀ C ∈ G, ∃ i ∈ A, E i = C := fun C hC => by rw [← hG] at hC; exact hC
  refine (laid_of hc.tiled hE h1 h2).curve_eq (laid_of hd.tiled hE h1 h2) (fun i hi j hj hij => ?_)
    fun i hi => h _ (h1 i hi)
  have hne : E i ≠ E j := fun e => hij (hE hi hj e)
  exact (hc.order _ (h1 i hi) _ (h1 j hj) hne).trans (hd.order _ (h1 i hi) _ (h1 j hj) hne).symm

/-! ### The reversed reflection -/

/-- The time of a single visit. -/
theorem visit_unique {c : Curve} {x : Sph} (h : c.visits x = 1) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (h1 : c.run s = x)
    (h2 : c.run t = x) : s = t := by
  obtain ⟨r, hr⟩ := encard_eq_one.1 h
  have e1 : s ∈ c.times x := ⟨hs, h1⟩
  have e2 : t ∈ c.times x := ⟨ht, h2⟩
  rw [hr] at e1 e2
  exact (mem_singleton_iff.1 e1).trans (mem_singleton_iff.1 e2).symm

/-- **The reversed reflection of a path with single visits of the ends.** -/
theorem runs_star {L : Curve} (hL : L.Simple) (hL' : halfChord L) {G : Set Chamber} {c : Curve} (hc : Runs L G c)
    (hv : ∀ C ∈ G, c.visits C.enter = 1 ∧ c.visits C.leave = 1) (hU : ∀ C ∈ G, C.U ⊆ half) :
    Runs (starPath L) (mate '' G) (starPath c) ∧
      ∀ C ∈ G, (mate C).piece (starPath c) = (turn true (C.piece c)).map antiH := by
  obtain ⟨A, E, hE, hG⟩ := exists_enum (tiled_countable hc.tiled)
  have h1 : ∀ i ∈ A, E i ∈ G := fun i hi => hG ▸ mem_image_of_mem E hi
  have h2 : ∀ C ∈ G, ∃ i ∈ A, E i = C := fun C hC => by rw [← hG] at hC; exact hC
  have hl := laid_of hc.tiled hE h1 h2
  have hq : ContinuousOn (fun s => (antiH ∘ c.run) (1 - s)) I := back_run (homeo_run antiH)
  obtain ⟨φ, hφ⟩ := clocked_fun hq
  rw [← rev_map_fun c antiH] at hφ
  change Clocked (starPath c) _ φ at hφ
  have hb := (hl.move antiH).back
  have hk := hb.clock hφ
  have hm : ∀ i, ((E i).image antiH).flip = mate (E i) := fun i => rfl
  -- the first visits
  have hsym : ∀ {s : ℝ}, s ∈ I → 1 - s ∈ I := fun hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hfirst : ∀ {x : Sph}, c.visits x = 1 → ∀ {t : ℝ}, t ∈ I → c.run t = x →
      (starPath c).firstTime {antiExchange x} = φ (1 - t) := by
    intro x hx t ht he
    refine hφ.first (hsym ht) ?_ fun s hs hs' => ?_
    · show antiExchange (c.run (1 - (1 - t))) = _
      rw [sub_sub_cancel, he]
    · have := visit_unique hx (hsym hs) ht (N3_2.anti_invol.injective hs') he
      linarith
  have hu : ∀ i ∈ A, (mate (E i)).first (starPath c) = φ (1 - (E i).last c) := fun i hi =>
    hfirst (hv _ (h1 i hi)).2 (hl.mem_v hi) (hl.leave i hi)
  have hv' : ∀ i ∈ A, (mate (E i)).last (starPath c) = φ (1 - (E i).first c) := fun i hi =>
    hfirst (hv _ (h1 i hi)).1 (hl.mem_u hi) (hl.enter i hi)
  have hpart : ∀ i ∈ A, (mate (E i)).piece (starPath c) = (turn true ((E i).piece c)).map antiH := by
    intro i hi
    show (starPath c).part ((mate (E i)).first (starPath c)) ((mate (E i)).last (starPath c)) = _
    rw [hu i hi, hv' i hi, hφ.part hq (hb.mem_u hi) (hb.mem_v hi) (hb.data.1 i hi).2.1.le (hk.data.1 i hi).2.1]
    exact part_back c antiH _ _
  have htrace : ∀ i ∈ A, ((mate (E i)).piece (starPath c)).trace =
      (starPath c).run '' Icc (φ (1 - (E i).last c)) (φ (1 - (E i).first c)) := by
    intro i hi
    show ((starPath c).part ((mate (E i)).first (starPath c)) ((mate (E i)).last (starPath c))).trace = _
    rw [hu i hi, hv' i hi]
    exact N15_1.trace_part _ (hk.data.1 i hi).1 (hk.data.1 i hi).2.1.le (hk.data.1 i hi).2.2
  have hprior : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      ((mate (E i)).prior (mate (E j)) (starPath c) ↔ (E j).prior (E i) c) := by
    intro i hi j hj hij
    show (mate (E i)).last _ ≤ (mate (E j)).first _ ↔ _
    rw [hv' i hi, hu j hj]
    exact (hb.clock_order hφ hi hj hij).trans (sub_le_sub_iff_left 1)
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, fun C hC => ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨i, hi, rfl⟩ := h2 C hC
    refine ⟨⟨_, strip_anti (hU _ hC) (chart_spec (hc.tiled.1 _ hC).1)⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact N3_2.star_trace_iff.2 (hc.tiled.1 _ hC).2.2.1
    · exact N3_2.star_trace_iff.2 (hc.tiled.1 _ hC).2.1
    · rw [hu i hi, hv' i hi]; exact (hk.data.1 i hi).2.1
    · rw [htrace i hi]; exact hk.inside i hi
    · rw [htrace i hi]; exact hk.rim i hi
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne
    obtain ⟨i, hi, rfl⟩ := h2 C hC
    obtain ⟨j, hj, rfl⟩ := h2 D hD
    have hij : i ≠ j := fun e => hne (by rw [e])
    rw [hprior i hi j hj hij, hprior j hj i hi hij.symm]
    exact (hc.tiled.2.1 _ hC _ hD fun e => hij (hE hi hj e)).symm
  · intro s t hs hst ht
    obtain ⟨i, hi, hx⟩ := hk.data.2.2 s t hs hst ht
    refine ⟨mate (E i), mem_image_of_mem _ (h1 i hi), ?_⟩
    show (Ioo s t ∩ Ioo _ _).Nonempty
    rw [hu i hi, hv' i hi]; exact hx
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne
    obtain ⟨i, hi, rfl⟩ := h2 C hC
    obtain ⟨j, hj, rfl⟩ := h2 D hD
    have hij : i ≠ j := fun e => hne (by rw [e])
    rw [hprior i hi j hj hij, hc.order _ hD _ hC fun e => hij (hE hi hj e.symm)]
    exact (star_order hL hL').symm
  · obtain ⟨i, hi, rfl⟩ := h2 C hC
    exact hpart i hi

/-! ### The law -/

theorem pieces_indep {μ : Measure Curve} [IsProbabilityMeasure μ] {G : Set Chamber} {K : Chamber → Measure Curve}
    (h : independentPieces μ G K) : iIndepFun (fun C : G => C.1.piece) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  exact pieces_prod h.2 S (fun C : G => C.1) (Subtype.val_injective.injOn) (fun C _ => C.2) sets hsets

/-- Laws under which countably many observations are independent, have equal laws and determine the point. -/
theorem law_eq {ι X Y : Type} [Countable ι] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {f : ι → X → Y} (hf : ∀ i, Measurable (f i)) {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : iIndepFun f μ) (hν : iIndepFun f ν) (h : ∀ i, μ.map (f i) = ν.map (f i))
    {p : X → Prop} (hp : ∀ c d, p c → p d → (∀ i, f i c = f i d) → c = d) (gμ : ∀ᵐ c ∂μ, p c)
    (gν : ∀ᵐ c ∂ν, p c) : μ = ν := by
  let Φ : X → ι → Y := fun c i => f i c
  have hΦ : Measurable Φ := measurable_pi_iff.2 hf
  have hmap : μ.map Φ = ν.map Φ := by
    have h1 : μ.map Φ = Measure.infinitePi fun i => μ.map (f i) := hμ.map_fun_eq_infinitePi_map hf
    have h2 : ν.map Φ = Measure.infinitePi fun i => ν.map (f i) := hν.map_fun_eq_infinitePi_map hf
    rw [h1, h2]
    congr 1
    funext i
    exact h i
  obtain ⟨S, hS, hSg, hSμ, hSν⟩ : ∃ S : Set X, MeasurableSet S ∧ (∀ c ∈ S, p c) ∧ μ Sᶜ = 0 ∧ ν Sᶜ = 0 := by
    have h1 : (μ + ν) {c | ¬ p c} = 0 := by
      rw [Measure.add_apply, ae_iff.1 gμ, ae_iff.1 gν, add_zero]
    have h2 : (μ + ν) (toMeasurable (μ + ν) {c | ¬ p c}) = 0 := by rw [measure_toMeasurable, h1]
    rw [Measure.add_apply, add_eq_zero] at h2
    refine ⟨(toMeasurable (μ + ν) {c | ¬ p c})ᶜ, (measurableSet_toMeasurable _ _).compl, fun c hc => ?_, ?_, ?_⟩
    · by_contra hn; exact hc (subset_toMeasurable _ _ hn)
    · rw [compl_compl]; exact h2.1
    · rw [compl_compl]; exact h2.2
  have hinj : InjOn Φ S := fun c hc d hd e => hp c d (hSg c hc) (hSg d hd) fun i => congrFun e i
  have key : ∀ (ρ : Measure X), ρ Sᶜ = 0 → ∀ A, MeasurableSet A → ρ A = ρ.map Φ (Φ '' (A ∩ S)) := by
    intro ρ hρ A hA
    have hm : MeasurableSet (Φ '' (A ∩ S)) :=
      (hA.inter hS).image_of_measurable_injOn hΦ (hinj.mono inter_subset_right)
    rw [Measure.map_apply hΦ hm]
    refine measure_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρ] with c hc
    rw [mem_compl_iff, not_not] at hc
    refine propext ⟨fun h => mem_image_of_mem Φ ⟨h, hc⟩, ?_⟩
    rintro ⟨d, ⟨hd, hd'⟩, e⟩
    exact hinj hd' hc e ▸ hd
  ext A hA
  rw [key μ hSμ A hA, key ν hSν A hA, hmap]

/-- **The law of a path with independent pieces.** -/
theorem pieces_unique {L : Curve} {G : Set Chamber} {K : Chamber → Measure Curve} {μ ν : Measure Curve}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : independentPieces μ G K) (hν : independentPieces ν G K)
    (gμ : ∀ᵐ c ∂μ, Runs L G c) (gν : ∀ᵐ c ∂ν, Runs L G c) : μ = ν := by
  obtain ⟨c₀, h₀⟩ := gμ.exists
  have hcount : Countable G := (tiled_countable h₀.tiled).to_subtype
  have e1 := pieces_indep hμ
  have e2 := pieces_indep hν
  have e3 : ∀ C : G, μ.map C.1.piece = ν.map C.1.piece := fun C =>
    (hμ.1 C.1 C.2).2.trans (hν.1 C.1 C.2).2.symm
  exact law_eq (f := fun C : G => C.1.piece) (fun C => measurable_piece C.1) e1 e2 e3 (p := Runs L G)
    (fun c d hc hd h => runs_eq hc hd fun C hC => h ⟨C, hC⟩) gμ gν

end IGBlueprint.Lib.N17_3Fin
