import IGBlueprint.Lib.N34_4SlitLens
import IGBlueprint.Lib.N34_4ChordHits
/-! Node 34.4, wallContacts: for `k ≤ 8/3` the second wall meets both sheets of the first at
times arbitrarily far back and ahead. The statements of nodes 29.5, 29.7 and 29.8 are hypotheses
in their frozen types. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N34_3 IGBlueprint.Lib.N29_5
open IGBlueprint.Lib.N29_1 (ProperLine)

/-- The two lines come close on the two time windows. -/
def meetWin (Λ : ℚ → Ray → ℂ) (i : ℤ) (α β M : ℚ) : Set (Ray × Ray) :=
  {t | ∀ n : ℕ, ∃ q r : ℚ, α ≤ q ∧ q ≤ β ∧ |r| ≤ M ∧
    ‖deck i (Λ q t.1) - Λ r t.2‖ < 1/((n:ℝ)+1)}

/-- Contacts of the two lines beyond every time, read at rational times. -/
def cofSet (Λ : ℚ → Ray → ℂ) (i : ℤ) : Set (Ray × Ray) :=
  {t | ∀ N : ℕ, (∃ m : ℕ, t ∈ meetWin Λ i ((N:ℚ) + 1/((m:ℚ)+2)) ((N:ℚ)+(m:ℚ)+2) ((m:ℚ)+1)) ∧
    (∃ m : ℕ, t ∈ meetWin Λ i (-(N:ℚ)-(m:ℚ)-2) (-(N:ℚ) - 1/((m:ℚ)+2)) ((m:ℚ)+1))}

theorem measurableSet_meetWin {Λ : ℚ → Ray → ℂ} (hΛ : ∀ q, Measurable (Λ q)) (i : ℤ)
    (α β M : ℚ) : MeasurableSet (meetWin Λ i α β M) := by
  unfold meetWin
  simp only [setOf_forall, setOf_exists, setOf_and]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r =>
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ?_))
  refine measurableSet_lt (Measurable.norm (Measurable.sub ?_ ?_)) measurable_const
  · unfold deck
    exact ((hΛ q).comp measurable_fst).add measurable_const
  · exact (hΛ r).comp measurable_snd

theorem measurableSet_cofSet {Λ : ℚ → Ray → ℂ} (hΛ : ∀ q, Measurable (Λ q)) (i : ℤ) :
    MeasurableSet (cofSet Λ i) := by
  have e : cofSet Λ i = ⋂ N : ℕ,
      (⋃ m : ℕ, meetWin Λ i ((N:ℚ) + 1/((m:ℚ)+2)) ((N:ℚ)+(m:ℚ)+2) ((m:ℚ)+1)) ∩
      (⋃ m : ℕ, meetWin Λ i (-(N:ℚ)-(m:ℚ)-2) (-(N:ℚ) - 1/((m:ℚ)+2)) ((m:ℚ)+1)) := by
    ext t
    simp only [cofSet, mem_setOf_eq, mem_iInter, mem_inter_iff, mem_iUnion]
  rw [e]
  exact MeasurableSet.iInter fun N =>
    (MeasurableSet.iUnion fun m => measurableSet_meetWin hΛ i _ _ _).inter
      (MeasurableSet.iUnion fun m => measurableSet_meetWin hΛ i _ _ _)

/-- Closeness at rational times of a window is a contact on the closed window. -/
theorem meet_iff {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {α β M : ℚ}
    (hαβ : α < β) (hM : 0 < M) :
    (∀ n : ℕ, ∃ q r : ℚ, α ≤ q ∧ q ≤ β ∧ |r| ≤ M ∧ ‖f q - g r‖ < 1/((n:ℝ)+1)) ↔
      ∃ u ∈ Icc (α:ℝ) β, ∃ s ∈ Icc (-(M:ℝ)) M, f u = g s := by
  have hab : (α:ℝ) < β := by exact_mod_cast hαβ
  have hM' : (-(M:ℝ)) < M := by
    have : (0:ℝ) < M := by exact_mod_cast hM
    linarith
  set d : ℝ × ℝ → ℝ := fun z => ‖f z.1 - g z.2‖ with hd
  have hdc : Continuous d := ((hf.comp continuous_fst).sub (hg.comp continuous_snd)).norm
  set K : Set (ℝ × ℝ) := Icc (α:ℝ) β ×ˢ Icc (-(M:ℝ)) M with hK
  constructor
  · intro H
    have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hKn : K.Nonempty :=
      (nonempty_Icc.2 hab.le).prod (nonempty_Icc.2 hM'.le)
    obtain ⟨z, hz, hmin⟩ := hKc.exists_isMinOn hKn hdc.continuousOn
    have h0 : d z ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, r, h1, h2, h3, h4⟩ := H n
      have hmem : ((q:ℝ), (r:ℝ)) ∈ K := by
        have h5 := abs_le.1 h3
        have e1 : (α:ℝ) ≤ q := by exact_mod_cast h1
        have e2 : (q:ℝ) ≤ β := by exact_mod_cast h2
        have e3 : -(M:ℝ) ≤ r := by exact_mod_cast h5.1
        have e4 : (r:ℝ) ≤ M := by exact_mod_cast h5.2
        exact ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩
      have h6 : d z ≤ d ((q:ℝ), (r:ℝ)) := hmin hmem
      have h7 : d ((q:ℝ), (r:ℝ)) < 1/((n:ℝ)+1) := by
        simpa [hd] using h4
      linarith
    have h1 : f z.1 - g z.2 = 0 := norm_le_zero_iff.1 h0
    exact ⟨z.1, hz.1, z.2, hz.2, sub_eq_zero.1 h1⟩
  · rintro ⟨u, hu, s, hs, he⟩ n
    have hpos : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    set U : Set (ℝ × ℝ) := d ⁻¹' Iio (1/((n:ℝ)+1)) with hU
    have hUo : IsOpen U := isOpen_Iio.preimage hdc
    have hUm : (u, s) ∈ U := by
      show d (u, s) < 1/((n:ℝ)+1)
      simpa [hd, he] using hpos
    have hcl : (u, s) ∈ closure (Ioo (α:ℝ) β ×ˢ Ioo (-(M:ℝ)) M) := by
      rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hM'.ne]
      exact ⟨hu, hs⟩
    have hne := mem_closure_iff.1 hcl U hUo hUm
    have hopen : IsOpen (U ∩ (Ioo (α:ℝ) β ×ˢ Ioo (-(M:ℝ)) M)) :=
      hUo.inter (isOpen_Ioo.prod isOpen_Ioo)
    have hden : DenseRange (Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    obtain ⟨⟨q, r⟩, hqr⟩ := hden.exists_mem_open hopen hne
    obtain ⟨h1, h2, h3⟩ := hqr
    have e1 : (α:ℝ) ≤ q := h2.1.le
    have e2 : (q:ℝ) ≤ β := h2.2.le
    have e3 : -(M:ℝ) ≤ r := h3.1.le
    have e4 : (r:ℝ) ≤ M := h3.2.le
    refine ⟨q, r, by exact_mod_cast e1, by exact_mod_cast e2, ?_, ?_⟩
    · exact abs_le.2 ⟨by exact_mod_cast e3, by exact_mod_cast e4⟩
    · have h4 : d ((q:ℝ), (r:ℝ)) < 1/((n:ℝ)+1) := h1
      simpa [hd] using h4

theorem cofSet_iff {a b : Ray} (ha : NiceRay a) (hb : NiceRay b) {Λ : ℚ → Ray → ℂ}
    (hΛa : ∀ q : ℚ, Λ q a = Ray.logPath ⊤ a q) (hΛb : ∀ q : ℚ, Λ q b = Ray.logPath ⊤ b q)
    (i : ℤ) : (a, b) ∈ cofSet Λ i ↔ Cof (deck i ∘ Ray.logPath ⊤ a) (Ray.logPath ⊤ b) := by
  set f : ℝ → ℂ := deck i ∘ Ray.logPath ⊤ a with hfd
  set g : ℝ → ℂ := Ray.logPath ⊤ b with hgd
  have hf : Continuous f := by
    have : Continuous (deck i) := by
      unfold deck; exact continuous_id.add continuous_const
    exact this.comp ha.1
  have hg : Continuous g := hb.1
  have key : ∀ α β M : ℚ, α < β → 0 < M → ((a, b) ∈ meetWin Λ i α β M ↔
      ∃ u ∈ Icc (α:ℝ) β, ∃ s ∈ Icc (-(M:ℝ)) M, f u = g s) := by
    intro α β M h1 h2
    rw [← meet_iff hf hg h1 h2]
    unfold meetWin
    simp only [mem_setOf_eq, hΛa, hΛb, hfd, hgd, Function.comp_apply]
  have hwin : ∀ (N m : ℕ), (N:ℚ) + 1/((m:ℚ)+2) < (N:ℚ)+(m:ℚ)+2 ∧
      -(N:ℚ)-(m:ℚ)-2 < -(N:ℚ) - 1/((m:ℚ)+2) := by
    intro N m
    have h1 : (1:ℚ)/((m:ℚ)+2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0:ℚ) ≤ m := Nat.cast_nonneg m
      linarith
    have : (0:ℚ) ≤ m := Nat.cast_nonneg m
    constructor <;> linarith
  have hMpos : ∀ m : ℕ, (0:ℚ) < (m:ℚ)+1 := fun m => by positivity
  have pick : ∀ (e s : ℝ), 0 < e → ∀ v : ℝ, ∃ m : ℕ, 1/((m:ℝ)+2) ≤ e ∧ v ≤ (m:ℝ)+2 ∧
      |s| ≤ (m:ℝ)+1 := by
    intro e s he v
    obtain ⟨m, hm⟩ := exists_nat_ge (max (1/e) (max v |s|))
    have h1 : 1/e ≤ (m:ℝ) := le_trans (le_max_left _ _) hm
    have h2 : v ≤ (m:ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have h3 : |s| ≤ (m:ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    refine ⟨m, ?_, by linarith, by linarith⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ he] at h1
    nlinarith
  constructor
  · intro H t
    constructor
    · obtain ⟨N, hN⟩ := exists_nat_gt (-t)
      obtain ⟨m, hm⟩ := (H N).2
      obtain ⟨u, hu, s, -, he⟩ := (key _ _ _ (hwin N m).2 (hMpos m)).1 hm
      have h1 : u ≤ -(N:ℝ) - 1/((m:ℝ)+2) := by
        have := hu.2
        push_cast at this
        exact this
      have h2 : (0:ℝ) < 1/((m:ℝ)+2) := by positivity
      exact ⟨u, by linarith, s, he.symm⟩
    · obtain ⟨N, hN⟩ := exists_nat_gt t
      obtain ⟨m, hm⟩ := (H N).1
      obtain ⟨u, hu, s, -, he⟩ := (key _ _ _ (hwin N m).1 (hMpos m)).1 hm
      have h1 : (N:ℝ) + 1/((m:ℝ)+2) ≤ u := by
        have := hu.1
        push_cast at this
        exact this
      have h2 : (0:ℝ) < 1/((m:ℝ)+2) := by positivity
      exact ⟨u, by linarith, s, he.symm⟩
  · intro H N
    constructor
    · obtain ⟨u, hu, s, he⟩ := (H N).2
      obtain ⟨m, h1, h2, h3⟩ := pick (u - N) s (by linarith) (u - N)
      refine ⟨m, (key _ _ _ (hwin N m).1 (hMpos m)).2 ⟨u, ?_, s, ?_, he.symm⟩⟩
      · have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        push_cast
        exact ⟨by linarith, by linarith⟩
      · push_cast
        exact abs_le.1 h3
    · obtain ⟨u, hu, s, he⟩ := (H (-N)).1
      obtain ⟨m, h1, h2, h3⟩ := pick (-N - u) s (by linarith) (-N - u)
      refine ⟨m, (key _ _ _ (hwin N m).2 (hMpos m)).2 ⟨u, ?_, s, ?_, he.symm⟩⟩
      · push_cast
        exact ⟨by linarith, by linarith⟩
      · push_cast
        exact abs_le.1 h3

theorem wall_contacts_of
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    (h29_8 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      let p := Seed.flow k α β
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      let B := fun x => (X x).companion (γ x 1)
      (∀ h, conicPair p P θ h γ →
        Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
        Conditional P A (fun x => (B x,(X x).groundField p (h x))) (LensGraphs p (θ 0) (θ 1))) ∧
      (∀ (U : Window) m (h : Ω → Fld U), properData U m →
        RayFamily (.proper U m) p P (fun _ => 0) θ h γ →
          ∀ᵐ x ∂P, properLensGraph p (θ 0) (θ 1) (h x) (X x) (γ x 1)))
    (k : ℝ) (hk : 2 < k) (hu : k ≤ 8/3) : WallContacts k := by
  intro Ω _ P H γ hprob hconic
  haveI := hprob
  have hk4 : k < 4 := lt_of_le_of_lt hu (by norm_num)
  have hk0 : 0 < k := by linarith
  have hflow : flowing k := ⟨hk0, hk4⟩
  have hchi := chi_pos_of_lt hk0 hk4
  set p := Seed.flow k 0 0 with hpd
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hpq : p.q = k := rfl
  have hq : p.q < 4 := by rw [hpq]; linarith
  have hav : avoid p.q ≤ p.ρ := by
    show avoid k ≤ 2-k+fullTurn*0/lam k
    rw [mul_zero, zero_div, add_zero]; unfold avoid; linarith
  have hpr : p.r = period k := flow_r_period hk0
  set θ : Fin 2 → ℝ := ![π/2, 3*π/2] with hθ
  have hθ0 : θ 0 = π/2 := rfl
  have hθ1 : θ 1 = 3*π/2 := rfl
  have hσ : p.σ = chi k := rfl
  have hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) := by
    have e1 : θ 1 - θ 0 = π := by rw [hθ0, hθ1]; ring
    rw [e1, hpr, hσ, period, mul_div_cancel_right₀ _ hchi.ne']
    exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  obtain ⟨G, Λ, hGm, hΛ, hG1, hGae⟩ := exists_reader_all hgood hq hav
  have h8 : Conditional P (fun x => (γ x 0).ground)
      (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField p (H x)))
      (LensGraphs p (θ 0) (θ 1)) := by
    have h1 : θ 1 < p.r / chi k := by
      rw [hθ1, hpr, period, mul_div_cancel_right₀ _ hchi.ne']
      linarith [Real.pi_pos]
    exact ((h29_8 k 0 0 P θ γ hflow (by linarith) (by rw [hθ0]; positivity)
      (by rw [hθ0, hθ1]; linarith [Real.pi_pos]) h1).1 H hconic).2
  obtain ⟨K, hG, hK⟩ := h8
  set A : Ω → Ray := fun x => (γ x 0).ground with hA
  set BF : Ω → Ray × PlaneField :=
    fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField p (H x)) with hBF
  haveI : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  haveI : Nonempty (Ray × PlaneField) := ⟨BF (Classical.arbitrary Ω)⟩
  obtain ⟨κ, hκ, hκK, hpair⟩ := N1_1.map_pair_eq_compProd hG
  have hturn : ∀ (e : PlaneRay), (∀ i : ℤ, (e.addIndex i).sequence ∈ G) →
      ∀ i n : ℤ, Ray.addIndex (e.addIndex i).sequence n ∈ G := fun e he i n => by
    rw [PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]; exact he _
  have hlog : ∀ (a : Ray) (n : ℤ) (t : ℝ),
      Ray.logPath ⊤ (Ray.addIndex a n) t = deck n (Ray.logPath ⊤ a t) :=
    fun a n t => N27_1.TurnShift.logPath_addIndex ⊤ a n t
  have hs0 := ae_sample hgood (hconic.2.2.2.1 0) hGae
  have hs1 := ae_sample hgood (hconic.2.2.2.1 1) hGae
  have hslit := slitLens p P θ H γ h29_5 h29_7 hgood hq hav hconic hd
  have hbase : ∀ᵐ x ∂P, A x ∈ G ∧ (BF x).1 ∈ G := by
    filter_upwards [hs0, hs1] with x ⟨e0, he0, i0, h0⟩ ⟨e1, he1, i1, h1⟩
    constructor
    · show Ray.addIndex (γ x 0) (γ x 0).groundIndex ∈ G
      generalize (γ x 0).groundIndex = g
      rw [h0]; exact hturn e0 he0 i0 g
    · show Ray.addIndex (γ x 1) (γ x 0).groundIndex ∈ G
      generalize (γ x 0).groundIndex = g
      rw [h1]; exact hturn e1 he1 i1 g
  set W : Set (Ray × (Ray × PlaneField)) :=
    {t | t.1 ∈ G ∧ t.2.1 ∈ G ∧ (t.1, t.2.1) ∈ closeSet Λ} with hW
  have hsnd : Measurable fun t : Ray × (Ray × PlaneField) => (t.1, t.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hWm : MeasurableSet W :=
    (measurable_fst hGm).inter (((measurable_fst.comp measurable_snd) hGm).inter
      (hsnd (measurableSet_closeSet hΛ)))
  set Q : Ray → Prop := fun a => ∃ j : Lens, SlitLens p (θ 0) a j ∧
    points j.dom = gapOf p (θ 0) a with hQdef
  have hraw : ∀ᵐ x ∂P, (A x, BF x) ∈ W ∧ Q (A x) := by
    filter_upwards [hbase, hslit] with x ⟨hAG, hBG⟩ ⟨hQx, hcl, _, _⟩
    refine ⟨⟨hAG, hBG, ?_⟩, hQx⟩
    exact (closeSet_iff (p := p) (θ := θ 0) (hG1 _ hAG).1 (hG1 _ hBG).1 (hG1 _ hAG).2
      (hG1 _ hBG).2).2 hcl
  have hm : AEMeasurable (fun x => (A x, BF x)) P := hG.1.prodMk hG.2.1
  have hWae : ∀ᵐ a ∂P.map A, ∀ᵐ y ∂κ a, (a, y) ∈ W := by
    refine Measure.ae_ae_of_ae_compProd (p := fun t => t ∈ W) ?_
    rw [← hpair]
    exact (ae_map_iff hm hWm).2 (hraw.mono fun x hx => hx.1)
  set E : Set (Ray × (Ray × PlaneField)) :=
    {t | t.1 ∈ G ∧ t.2.1 ∈ G ∧ (t.1, t.2.1) ∈ cofSet Λ 0 ∧ (t.1, t.2.1) ∈ cofSet Λ 1} with hE
  have hEm : MeasurableSet E :=
    (measurable_fst hGm).inter (((measurable_fst.comp measurable_snd) hGm).inter
      ((hsnd (measurableSet_cofSet hΛ 0)).inter (hsnd (measurableSet_cofSet hΛ 1))))
  set Bad : Set Ray := {a | κ a (Prod.mk a ⁻¹' Eᶜ) ≠ 0} with hBad
  have hBadm : MeasurableSet Bad :=
    (Kernel.measurable_kernel_prodMk_left hEm.compl) (measurableSet_singleton 0).compl
  have h2m : (-2 : ℝ) < -(k/2) := by linarith
  have hword : coneWord p ((θ 1 - θ 0) * p.σ) = Word.adjacent (-(k/2)) (-(k/2)) := by
    have hdθ : (θ 1 - θ 0) * p.σ = π * chi k := by
      rw [hθ0, hθ1, hσ]; ring
    have hlam : π * chi k / lam k = 2 - k/2 := by
      obtain ⟨s, hs, hsk⟩ : ∃ s : ℝ, 0 < s ∧ Real.sqrt k = s := ⟨_, Real.sqrt_pos.2 hk0, rfl⟩
      have hk2 : k = s^2 := by rw [← hsk, Real.sq_sqrt hk0.le]
      have hl : lam k = π / s := by
        show π / Real.sqrt k = π / s
        rw [hsk]
      have hc : chi k = 2/s - s/2 := by
        show 2 / Real.sqrt k - Real.sqrt k / 2 = 2/s - s/2
        rw [hsk]
      have hπ := Real.pi_ne_zero
      have e : π * (2/s - s/2) / (π/s) = 2 - s^2/2 := by field_simp <;> ring
      rw [hl, hc, e, hk2]
    have hr2 : (p.r - π * chi k) / lam k = 2 - k/2 := by
      rw [hpr, period, ← hlam]; congr 1; ring
    rw [hdθ]
    unfold coneWord
    rw [hpq, hr2, hlam]
    congr 1 <;> ring
  have hword' : (Word.adjacent (-(k/2)) (-(k/2))).ordered :=
    (N5_2.ready_of_legal (N6_3FinishMiss.legal_adjacent h2m h2m)).1
  have hnotbad : ∀ᵐ x ∂P, A x ∉ Bad := by
    filter_upwards [hbase, hraw, ae_of_ae_map hG.1 (hK.and hκK), ae_of_ae_map hG.1 hWae]
      with x ⟨hAG, _⟩ ⟨_, hQx⟩ ⟨hgraph, hker⟩ hfib
    have hNA := (hG1 _ hAG).1
    obtain ⟨j, hj, hpts⟩ := hQx
    have hlaw := hgraph.1 j ⟨hj.1, hj.2.1⟩
    rw [hword] at hlaw
    have hfst : (K (A x)).map (fun y => j.transit p (θ 1) y.1) =
        chordal k (Word.adjacent (-(k/2)) (-(k/2))) := by
      have h1 := AEMeasurable.map_map_of_aemeasurable (measurable_fst.aemeasurable) hlaw.1
      rw [hlaw.2, hpq, N15_6.paired_fst hk0 hword'] at h1
      exact h1.symm
    have hhits : ∀ᵐ y ∂K (A x), HitsEnds (j.transit p (θ 1) y.1) := by
      have hc := chordHits k hk hk4
      rw [← hfst] at hc
      exact ae_of_ae_map (measurable_fst.comp_aemeasurable hlaw.1) hc
    have key : ∀ᵐ y ∂κ (A x), (A x, y) ∈ E := by
      rw [hker] at hfib ⊢
      filter_upwards [hfib, hhits] with y hy hh
      obtain ⟨-, hyG, hclose⟩ := hy
      have hNy := (hG1 _ hyG).1
      have hcl := (closeSet_iff (p := p) (θ := θ 0) hNA hNy (hG1 _ hAG).2
        (hG1 _ hyG).2).1 hclose
      have ha0 : N34_3.ProperLine (sheets p (θ 0) (A x) 0) := properLine_of hNA 0 fun t => rfl
      have ha1 : N34_3.ProperLine (sheets p (θ 0) (A x) 1) := properLine_of hNA 1 fun t => rfl
      have hb : N34_3.ProperLine (sheets p (θ 1) y.1 0) := properLine_of hNy 0 fun t => rfl
      have hin := trace_room p (θ 0) (θ 1) (A x) y.1 j hj hpts hb hcl
      have hline : ∀ a : Passage, a.I = univ → N34_3.ProperLine a → a.line := fun a h c =>
        ⟨h, c.cont, c.inj, c.bot, c.top⟩
      have hIa : {t | Ray.live ⊤ (A x) t} = univ := eq_univ_of_forall hNA.2.2.2.2.2.2
      have hIb : {t | Ray.live ⊤ y.1 t} = univ := eq_univ_of_forall hNy.2.2.2.2.2.2
      have hcof := readBack p (θ 0) (θ 1) (A x) y.1 j hj hin (hline _ hIa ha0) (hline _ hIa ha1)
        (hline _ hIb hb) hh
      have e : ∀ (u : ℝ) (z : Ray) (i : ℤ),
          (sheets p u z i).pos = deck i ∘ Ray.logPath ⊤ z := fun u z i => by
        funext t; rw [sheets_pos]; rfl
      have e0 : deck 0 ∘ Ray.logPath ⊤ y.1 = Ray.logPath ⊤ y.1 := by
        funext t
        simp [deck]
      simp only [e] at hcof
      rw [e0] at hcof
      exact ⟨hAG, hyG, (cofSet_iff hNA hNy (hG1 _ hAG).2 (hG1 _ hyG).2 0).2 hcof.1,
        (cofSet_iff hNA hNy (hG1 _ hAG).2 (hG1 _ hyG).2 1).2 hcof.2⟩
    show ¬ (κ (A x) (Prod.mk (A x) ⁻¹' Eᶜ) ≠ 0)
    rw [not_not]
    exact ae_iff.1 key
  have hEae : ∀ᵐ x ∂P, (A x, BF x) ∈ E := by
    have h1 : ∀ᵐ a ∂P.map A, ∀ᵐ y ∂κ a, (a, y) ∈ E := by
      have h0 : ∀ᵐ a ∂P.map A, a ∉ Bad := (ae_map_iff hG.1 hBadm.compl).2 hnotbad
      filter_upwards [h0] with a ha
      exact ae_iff.2 (not_not.1 ha)
    have h2 : ∀ᵐ t ∂(P.map A) ⊗ₘ κ, t ∈ E := (Measure.ae_compProd_iff hEm).2 h1
    rw [← hpair] at h2
    exact (ae_map_iff hm hEm).1 h2
  filter_upwards [hEae] with x ⟨hAG, hBG, hc0, hc1⟩
  have c0 := (cofSet_iff (hG1 _ hAG).1 (hG1 _ hBG).1 (hG1 _ hAG).2 (hG1 _ hBG).2 0).1 hc0
  have c1 := (cofSet_iff (hG1 _ hAG).1 (hG1 _ hBG).1 (hG1 _ hAG).2 (hG1 _ hBG).2 1).1 hc1
  have hAx : A x = Ray.addIndex (γ x 0) (γ x 0).groundIndex := rfl
  have hBx : (BF x).1 = Ray.addIndex (γ x 1) (γ x 0).groundIndex := rfl
  rw [hAx, hBx] at c0 c1
  revert c0 c1
  generalize (γ x 0).groundIndex = g
  intro c0 c1
  have back : ∀ (i : ℤ), Cof (deck i ∘ Ray.logPath ⊤ (Ray.addIndex (γ x 0) g))
      (Ray.logPath ⊤ (Ray.addIndex (γ x 1) g)) →
      Cof (sheets p (π/2) (γ x 0) i).pos (sheets p (3*π/2) (γ x 1) 0).pos := by
    intro i c
    have e1 : deck i ∘ Ray.logPath ⊤ (Ray.addIndex (γ x 0) g) =
        deck g ∘ (sheets p (π/2) (γ x 0) i).pos := by
      funext t
      simp only [Function.comp_apply]
      rw [sheets_pos, hlog, deck_deck, deck_deck, add_comm]
    have e2 : Ray.logPath ⊤ (Ray.addIndex (γ x 1) g) =
        deck g ∘ (sheets p (3*π/2) (γ x 1) 0).pos := by
      funext t
      simp only [Function.comp_apply]
      rw [sheets_pos, hlog, deck_zero]
    rw [e1, e2] at c
    have hcan : ∀ φ : ℝ → ℂ, deck (-g) ∘ (deck g ∘ φ) = φ := fun φ => by
      funext s
      simp only [Function.comp_apply, deck_deck, neg_add_cancel]
      simp [deck]
    intro t
    have := Cof.deck c (-g) t
    rwa [hcan, hcan] at this
  exact ⟨back 0 c0, back 1 c1⟩

end IGBlueprint.Lib.N34_4
