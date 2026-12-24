import IGBlueprint.Lib.N78_MxpBHtr

/-!
# Node 78.1, `chambers_exist`: from the source to the law of what is seen

Taken over from the other group, `proposals/w1-decorlaw-root/DL78/PiecesChambers.lean`, commit 949428d3, proofs unchanged, under another name space.
`held_facts` uses `held_trace`.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped Real Topology
open Filter

namespace IGBlueprint.Lib.N78_MxpB

open IGBlueprint IGBlueprint.E3 AnnularCut

/-! ### F0: from the source to the law of what is seen -/

/-- What holds at almost every sample holds almost everywhere for the law of its image, measurable or not, when the
source is standard Borel and the target is countably separated (compact sets of the source have compact images). -/
theorem ae_map_of_ae_image {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace.CountablySeparated Y] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → Y) (hf : AEMeasurable f μ)
    (Q : Y → Prop) (h : ∀ᵐ ω ∂μ, Q (f ω)) : ∀ᵐ y ∂(μ.map f), Q y := by
  obtain ⟨g, gm, gi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  have h' : ∀ᵐ ω ∂μ, Q (hf.mk f ω) := by
    filter_upwards [h, hf.ae_eq_mk] with ω a b using b ▸ a
  rw [Measure.map_congr hf.ae_eq_mk]
  set F := hf.mk f with hFdef
  have hF : Measurable F := hf.measurable_mk
  obtain ⟨B, Bsub, Bm, Bae⟩ : ∃ B ⊆ {ω | Q (F ω)}, MeasurableSet B ∧ μ Bᶜ = 0 := by
    refine ⟨(toMeasurable μ {ω | ¬ Q (F ω)})ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · intro ω hω
      by_contra hn
      exact hω (subset_toMeasurable _ _ hn)
    · rw [compl_compl, measure_toMeasurable]
      exact ae_iff.1 h'
  letI := upgradeStandardBorel Ω
  have polt : PolishSpace Ω := inferInstance
  have bort : BorelSpace Ω := inferInstance
  obtain ⟨t', le, cont, pol⟩ := (gm.comp hF).exists_continuous
  have bor : @BorelSpace Ω t' _ := by
    refine @BorelSpace.mk Ω t' _ ?_
    rw [MeasureTheory.borel_eq_borel_of_le pol polt le]
    exact bort.measurable_eq
  have key : ∀ n : ℕ, ∃ K ⊆ B, @IsCompact Ω t' K ∧ MeasurableSet K ∧ μ (B \ K) ≤ ((n : ENNReal) + 1)⁻¹ := by
    intro n
    letI := t'
    haveI := pol
    haveI := bor
    obtain ⟨K, KB, Kc, lt⟩ := Bm.exists_isCompact_lt_add (measure_ne_top μ B)
      (ε := ((n : ENNReal) + 1)⁻¹) (ENNReal.inv_ne_zero.2 (by simp))
    have Km : MeasurableSet K := Kc.isClosed.measurableSet
    refine ⟨K, KB, Kc, Km, ?_⟩
    rw [measure_diff KB Km.nullMeasurableSet (measure_ne_top μ K)]
    exact tsub_le_iff_left.2 lt.le
  choose K KB Kc Km small using key
  set M : Set Y := ⋃ n, g ⁻¹' ((g ∘ F) '' K n) with hM
  have Mm : MeasurableSet M :=
    MeasurableSet.iUnion fun n => gm (@IsCompact.isClosed _ _ _ _ (@IsCompact.image Ω _ t' _ _ _ (Kc n) cont)).measurableSet
  have Msub : M ⊆ {y | Q y} := by
    intro y hy
    obtain ⟨n, ω, hω, e⟩ := mem_iUnion.1 hy
    have : F ω = y := gi e
    exact this ▸ Bsub (KB n hω)
  have null : μ (B \ F ⁻¹' M) = 0 := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) zero_le
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    have sub : B \ F ⁻¹' M ⊆ B \ K n := by
      refine diff_subset_diff_right fun ω hω => ?_
      exact mem_iUnion.2 ⟨n, ω, hω, rfl⟩
    refine (measure_mono sub).trans ((small n).trans (le_trans ?_ hn.le))
    exact ENNReal.inv_le_inv.2 le_self_add
  have : (μ.map F) Mᶜ = 0 := by
    rw [Measure.map_apply hF Mm.compl]
    refine measure_mono_null (t := Bᶜ ∪ (B \ F ⁻¹' M)) (fun ω hω => ?_) (measure_union_null Bae null)
    by_cases hb : ω ∈ B
    · exact Or.inr ⟨hb, hω⟩
    · exact Or.inl hb
  exact ae_iff.2 (measure_mono_null (fun y hy hyM => hy (Msub hyM)) this)

theorem separated_of_injective {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountablySeparated β] (f : α → β) (hf : Measurable f) (hi : Function.Injective f) :
    MeasurableSpace.CountablySeparated α := by
  obtain ⟨g, gm, gi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated β
  refine ⟨⟨range fun n : ℕ => (g ∘ f) ⁻¹' {b | b n = true}, countable_range _, ?_, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact (gm.comp hf) ((measurableSet_singleton true).preimage (measurable_pi_apply n))
  · intro x _ y _ h
    refine hi (gi (funext fun n => ?_))
    have := h _ ⟨n, rfl⟩
    exact Bool.eq_iff_iff.2 this

theorem separated_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ha : MeasurableSpace.CountablySeparated α) (hb : MeasurableSpace.CountablySeparated β) :
    MeasurableSpace.CountablySeparated (α × β) := by
  obtain ⟨f, fm, fi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated α
  obtain ⟨g, gm, gi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated β
  exact separated_of_injective (fun x : α × β => (f x.1, g x.2))
    ((fm.comp measurable_fst).prodMk (gm.comp measurable_snd)) (fi.prodMap gi)

theorem separated_marks : MeasurableSpace.CountablySeparated Marks := by
  have r : MeasurableSpace.CountablySeparated (ℝ × ℝ) := inferInstance
  have opt : MeasurableSpace.CountablySeparated (Option (ℝ × ℝ)) := by
    obtain ⟨g, gm, gi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℝ × ℝ)
    refine ⟨⟨insert {none} (range fun n : ℕ => some '' (g ⁻¹' {b | b n = true})), (countable_range _).insert _,
      ?_, ?_⟩⟩
    · rintro s (rfl | ⟨n, rfl⟩)
      · exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
      · refine MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_, ?_, rfl⟩)
        exact gm ((measurableSet_singleton true).preimage (measurable_pi_apply n))
    · intro x _ y _ h
      have h0 := h {none} (mem_insert _ _)
      cases x with
      | none => exact (h0.1 rfl).symm
      | some a =>
        cases y with
        | none => exact h0.2 rfl
        | some b =>
          refine congrArg some (gi (funext fun n => ?_))
          have := h _ (mem_insert_of_mem _ ⟨n, rfl⟩)
          rw [(Option.some_injective _).mem_set_image, (Option.some_injective _).mem_set_image] at this
          exact Bool.eq_iff_iff.2 this
  obtain ⟨g, gm, gi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (Option (ℝ × ℝ))
  have mget : Measurable fun (l : List (ℝ × ℝ)) (i : ℕ) => l[i]? := comap_measurable _
  let F : List (ℝ × ℝ) → ℕ → (ℕ → Bool) := fun l i => g l[i]?
  have mF : Measurable F := measurable_pi_iff.2 fun i => gm.comp ((measurable_pi_apply i).comp mget)
  refine separated_of_injective F mF ?_
  intro a b h
  exact List.ext_getElem? fun i => gi (congrFun h i)

theorem separated_observation : MeasurableSpace.CountablySeparated OuterObservation := by
  have c : MeasurableSpace.CountablySeparated Curve := inferInstance
  have m : MeasurableSpace.CountablySeparated Marks := separated_marks
  have a : MeasurableSpace.CountablySeparated (Bool → ℝ × ℝ) := inferInstance
  have z : MeasurableSpace.CountablySeparated (Bool → ℤ) := inferInstance
  have w : MeasurableSpace.CountablySeparated (Bool → ℂ) := inferInstance
  have q : MeasurableSpace.CountablySeparated (Bool → ℂ × ℝ) := inferInstance
  have all := separated_prod (separated_prod c c) (separated_prod a (separated_prod m
    (separated_prod z (separated_prod w q))))
  refine @separated_of_injective _ _ _ _ all (fun M : OuterObservation =>
    (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)) (comap_measurable _) ?_
  intro a b h
  cases a; cases b
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  subst h1 h2 h3 h4 h5 h6
  rfl

theorem separated_cut : MeasurableSpace.CountablySeparated AnnularCut := by
  have c : MeasurableSpace.CountablySeparated Curve := inferInstance
  have r : MeasurableSpace.CountablySeparated ℝ := inferInstance
  have all := separated_prod separated_observation (separated_prod c (separated_prod r
    (separated_prod r (separated_prod r r))))
  refine @separated_of_injective _ _ _ _ all (fun I : AnnularCut =>
    (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) (comap_measurable _) ?_
  intro a b h
  cases a; cases b
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  subst h1 h2 h3 h4 h5 h6
  rfl

theorem separated_seen : MeasurableSpace.CountablySeparated Seen := by
  have c : MeasurableSpace.CountablySeparated Curve := inferInstance
  exact separated_prod separated_cut (separated_prod c c)

/-- A successful trial carries a marked and separated cut. -/
theorem cut_of_test {e : Exp} (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ)
    (h : (trialMap e δ u D x γ v).test = true) :
    (trialMap e δ u D x γ v).data.marked ∧ (trialMap e δ u D x γ v).data.separated := by
  have s : Succeeds e δ u D x γ := (trial_test _ _ _ _ _ _).1 h
  have e1 : trialMap e δ u D x γ v =
      goodTrial e δ (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) x γ v := by
    unfold trialMap; rw [dif_pos s]
  have deep : DeepCut u D (obs e δ x γ) x (cutLevel u D (obs e δ x γ)) := s.2
  obtain ⟨-, ⟨-, -, ex, -, -⟩, -⟩ := deep
  have c := Classical.epsilon_spec ex
  rw [e1]
  exact ⟨c.2.2.2.1, c.2.2.2.2.1⟩
theorem held_facts (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ)
    (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair)
    (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      z.1.marked ∧ z.1.separated ∧ z.1.region \ z.2.1.trace = z.1.region \ inRegion z.1 z.2.2 := by
  have := S.sb
  have := S.fin
  obtain ⟨-, -, hκ, hid, -⟩ := hML
  set T := S.trial δ u D with hT
  have obsT : Measurable fun x : OuterTrial =>
      (x.observation,x.data,x.auxiliary,x.crossing,x.full,x.field,x.test) := comap_measurable _
  have mtest : Measurable fun x : OuterTrial => x.test := obsT.snd.snd.snd.snd.snd.snd
  have mseen : Measurable (seenOf j) := by
    have mfull : Measurable fun x : OuterTrial => x.full := obsT.snd.snd.snd.snd.fst
    have mcross : Measurable fun x : OuterTrial => x.crossing := obsT.snd.snd.snd.fst
    have mdata : Measurable fun x : OuterTrial => x.data := obsT.snd.fst
    have mpr : Measurable fun y : DirectedPair => pr y j := by
      unfold pr
      cases j
      · exact measurable_fst
      · exact measurable_snd
    exact mdata.prodMk ((mpr.comp mfull).prodMk (mpr.comp mcross))
  have mtestset : MeasurableSet {x : OuterTrial | x.test = true} := mtest (measurableSet_singleton true)
  set E : Set S.Ω := {ω | (T ω).test = true} with hE
  have Em : NullMeasurableSet E S.μ := hae.nullMeasurableSet_preimage mtestset
  have fm : AEMeasurable (fun ω => seenOf j (T ω)) (S.μ.restrict E) :=
    mseen.comp_aemeasurable hae.restrict
  set d : Seen → ENNReal := fun z => κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) with hd
  have dm : AEMeasurable d ρ := by
    have h1 := (Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable hκ
    have h2 := h1.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
      Measurable fun z : Seen => (z.1, z.2.2))
    refine h2.congr (ae_of_all _ fun z => ?_)
    exact Measure.restrict_apply_univ _
  have law : (S.μ.restrict E).map (fun ω => seenOf j (T ω)) = ρ.withDensity d := by
    refine Measure.ext fun A hA => ?_
    have m1 : MeasurableSet {x : OuterTrial | (seenOf j x ∈ A ∧ pr x.crossing (!j) ∈ (univ : Set Curve)) ∧
        x.test = true} := by
      have : {x : OuterTrial | (seenOf j x ∈ A ∧ pr x.crossing (!j) ∈ (univ : Set Curve)) ∧ x.test = true} =
          seenOf j ⁻¹' A ∩ {x | x.test = true} := by
        ext x; simp
      rw [this]
      exact (mseen hA).inter mtestset
    have q := hid A univ hA MeasurableSet.univ
    rw [show S.R δ u D = S.μ.map T from rfl, Measure.map_apply_of_aemeasurable hae m1] at q
    rw [Measure.map_apply_of_aemeasurable fm hA, Measure.restrict_apply₀' Em, withDensity_apply d hA]
    simp only [univ_inter] at q
    rw [show (∫⁻ a in A, d a ∂ρ) = ∫⁻ z in A, κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) ∂ρ from rfl, ← q]
    congr 1
    ext ω
    simp [hE]
  have : MeasurableSpace.CountablySeparated Seen := separated_seen
  have good : ∀ᵐ ω ∂(S.μ.restrict E), (seenOf j (T ω)).1.marked ∧ (seenOf j (T ω)).1.separated ∧
      (seenOf j (T ω)).1.region \ (seenOf j (T ω)).2.1.trace =
        (seenOf j (T ω)).1.region \ inRegion (seenOf j (T ω)).1 (seenOf j (T ω)).2.2 := by
    refine (ae_restrict_iff'₀ Em).2 ?_
    filter_upwards [held_trace p P hp hP u hu δ hm ht J hJ e S D j] with ω hgeo hω
    have c := cut_of_test δ u D (S.X ω) (S.Γ ω) (S.U ω) (e := e) hω
    refine ⟨c.1, c.2, ?_⟩
    show (T ω).data.region \ (pr (T ω).full j).trace =
      (T ω).data.region \ inRegion (T ω).data (pr (T ω).crossing j)
    rw [← diff_self_inter, inter_comm, hgeo hω, inter_comm, diff_self_inter]
  have := ae_map_of_ae_image (S.μ.restrict E) (fun ω => seenOf j (T ω)) fm
    (fun z : Seen => z.1.marked ∧ z.1.separated ∧ z.1.region \ z.2.1.trace = z.1.region \ inRegion z.1 z.2.2) good
  rw [law] at this
  filter_upwards [(ae_withDensity_iff' dm).1 this] with z hz hpos
  exact hz hpos.ne'

end IGBlueprint.Lib.N78_MxpB
