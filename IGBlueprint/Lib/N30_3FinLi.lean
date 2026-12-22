import IGBlueprint.Lib.N30_3FinLiWt
import IGBlueprint.Lib.N30_3FinCoStep
import IGBlueprint.Lib.N30_3FinGeo
import IGBlueprint.Lib.N30_3FinKAll

/-!
# Node 30.3: the law at a limit of records (`LimitStep`)

`stage_form`: at the record of one stage the law of the integers is a discrete Gaussian law on the free
displacements, with the cost of the plates of this stage. `charged_free`: other displacements have no mass.
`limit_step_of`: the conditional laws converge along the stages (`levy_kernel`), a displacement whose limit
weight is positive has bounded costs (`liminf_fin`, `bdd_of_liminf`), and `limit_alg` gives the limit law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinLi

open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_3Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB QuantumZipper.K3
open IGBlueprint.Lib.N30_3FinCo (freeG lap_add plateQ_par plateQ_nonneg free_of pin_J Pin0 Diff0 measurable_diff0
  ae_mass locInt ext_refl)

variable {n m m' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}
  {r : SurveyRun d m Ω} {r' : SurveyRun d m' Ω} {x : Ω}

/-! ### One stage -/

/-- The cost increases with the sets. -/
theorem cost_mono {U : Window} {E E' : Plates m} {a : Charges m} (h : ∀ i, E i ⊆ E' i)
    (hex : ∃ g, plateValues U E' a g) : plateCost U E a ≤ plateCost U E' a := by
  obtain ⟨g, hg⟩ := hex
  refine csInf_le_csInf ⟨0, ?_⟩ ⟨_, g, hg, rfl⟩ ?_
  · rintro _ ⟨f, hf, rfl⟩
    rw [N30_3FinPl.energy_gd (U := U) ⟨f, hf.1, hf.2.1, hf.2.2.1⟩]; positivity
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨f, ⟨hf.1, hf.2.1, hf.2.2.1, fun i => ?_⟩, rfl⟩
    obtain ⟨V, h1, h2, h3⟩ := hf.2.2.2 i
    exact ⟨V, h1, (h i).trans h2, h3⟩

omit [MeasurableSpace Ω] in
/-- **The law of the integers at one stage.** -/
theorem stage_form (hb : LocallyIntegrableOn d.b.m (points d.b.U)) (pf : PF r r' x) (B : AddSubgroup (Charges m))
    (𝒱 : AddSubgroup (zsSub (d.b.U : Set ℂ))) (hz : ∀ v ∈ 𝒱, ∀ l, d.z l ∈ Flat v.1) {κ : Measure (Charges m)}
    [IsProbabilityMeasure κ] {N : Charges m → Fld d.b.U} (J : Charges m)
    (hB : ∀ a ∈ B, ∃ v ∈ 𝒱, x ∈ Hit r r' v.1 a)
    (hm : ∀ v ∈ 𝒱, ∀ a, x ∈ Hit r r' v.1 a →
      κ {J + a} = κ {J} * ENNReal.ofReal (Real.exp (expo d r' x v (-d.p.r) (N J)))) (h0 : κ {J} ≠ 0) :
    ∃ f : Charges m → ℝ, (∀ a ∈ B, ∀ b ∈ B, f (a + b) = f a + f b) ∧
      (∀ a ∈ B, (κ {J + a}).toReal =
        (κ {J}).toReal * Real.exp (f a - d.p.r ^ 2 * plateCost d.b.U (plt r r' x) a / 2)) ∧
      (∀ a ∈ B, ∃ v ∈ 𝒱, x ∈ Hit r r' v.1 a ∧
        expo d r' x v (-(d.p.r / 2)) (N J) = f a / 2 - d.p.r ^ 2 * plateCost d.b.U (plt r r' x) a / 8) ∧
      (∀ a ∈ B, ∀ b ∈ B, plateCost d.b.U (plt r r' x) (a + b) + plateCost d.b.U (plt r r' x) (a - b) =
        2 * plateCost d.b.U (plt r r' x) a + 2 * plateCost d.b.U (plt r r' x) b) ∧
      ∀ a ∈ B, 0 ≤ plateCost d.b.U (plt r r' x) a := by
  obtain ⟨W, hW, hA⟩ := pf.win
  let G : zsSub (d.b.U : Set ℂ) → ℝ := fun v => -d.p.r * (N J (cmTestOn v) - regular d.b.U d.b.m (cmTestOn v))
  have hcost : ∀ v ∈ 𝒱, ∀ a, x ∈ Hit r r' v.1 a →
      plateQ d.b.U (hole r' x) v.1 = plateCost d.b.U (plt r r' x) a := fun v hv a h =>
    hit_cost plateTopo N30_3FinPl.plate_min pf (hz v hv) h
  have hGadd : ∀ v w, G (v + w) = G v + G w := fun v w => by
    show -d.p.r * (N J (cmTestOn (v + w)) - regular d.b.U d.b.m (cmTestOn (v + w))) = _
    rw [lap_add, map_add, map_add]
    show _ = -d.p.r * (N J (cmTestOn v) - regular d.b.U d.b.m (cmTestOn v)) +
      -d.p.r * (N J (cmTestOn w) - regular d.b.U d.b.m (cmTestOn w))
    ring
  have hJ : 0 < (κ {J}).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have key : ∀ v ∈ 𝒱, ∀ a, x ∈ Hit r r' v.1 a → (κ {J + a}).toReal =
      (κ {J}).toReal * Real.exp (G v - d.p.r ^ 2 * plateCost d.b.U (plt r r' x) a / 2) := fun v hv a h => by
    rw [hm v hv a h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← hcost v hv a h]
    unfold expo
    rw [neg_sq, ← N25_2.regular_apply hb]
  choose! w hw𝒱 hw using hB
  refine ⟨fun a => G (w a), fun a ha b hb' => ?_, fun a ha => key _ (hw𝒱 a ha) a (hw a ha),
    fun a ha => ⟨w a, hw𝒱 a ha, hw a ha, ?_⟩, fun a ha b hb' => ?_, fun a ha => ?_⟩
  · have hab := B.add_mem ha hb'
    have e1 := key _ (hw𝒱 _ hab) _ (hw _ hab)
    rw [key _ (𝒱.add_mem (hw𝒱 a ha) (hw𝒱 b hb')) _
      (hit_add pf (hz _ (hw𝒱 a ha)) (hz _ (hw𝒱 b hb')) (hw a ha) (hw b hb'))] at e1
    have e2 := Real.exp_injective (mul_left_cancel₀ hJ.ne' e1)
    show G (w (a + b)) = G (w a) + G (w b)
    rw [← hGadd]; linarith
  · rw [← hcost _ (hw𝒱 a ha) a (hw a ha)]
    unfold expo
    rw [← N25_2.regular_apply hb]
    show _ = -d.p.r * (N J (cmTestOn (w a)) - regular d.b.U d.b.m (cmTestOn (w a))) / 2 - _
    ring
  · have h1 := hit_add pf (hz _ (hw𝒱 a ha)) (hz _ (hw𝒱 b hb')) (hw a ha) (hw b hb')
    have h2 := hit_add pf (hz _ (hw𝒱 a ha)) (hz _ (𝒱.neg_mem (hw𝒱 b hb'))) (hw a ha)
      (hit_neg pf (hz _ (hw𝒱 b hb')) (hw b hb'))
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h2
    rw [← hcost _ (𝒱.add_mem (hw𝒱 a ha) (hw𝒱 b hb')) _ h1, ← hcost _ (𝒱.sub_mem (hw𝒱 a ha) (hw𝒱 b hb')) _ h2,
      ← hcost _ (hw𝒱 a ha) a (hw a ha), ← hcost _ (hw𝒱 b hb') b (hw b hb')]
    exact plateQ_par hW hA _ _
  · rw [← hcost _ (hw𝒱 a ha) a (hw a ha)]; exact plateQ_nonneg hW hA _

/-- **Charged displacements are free**, at the record of any prolongation. -/
theorem charged_free [NeZero n] (hrel : r.relativeKnown P) (hE : Ext P r r') {K : Reports n → Measure (Charges m)}
    (hG : Given P r'.Z r.J K) (hK : Measurable K) :
    ∀ᵐ x ∂P, ∀ a, K (r'.Z x) {r.J x + a} ≠ 0 → a ∈ r.free x := by
  obtain ⟨-, f, hf, hfe⟩ := hrel
  obtain ⟨-, f₀, hf₀, he⟩ := recovers_of_prefix (r₁ := r) (r₂ := r') hE.γ hG.1 hE.pre
  have hfl : ∀ x, fl (m := m) (r.Z x) = flags (r.s x) := fun x => by
    funext k
    show (if (entry (Schedule.record d.b.U d.z (r.γ x) (r.s x) .geometric) k).2.1 = .seed then true else false) = _
    rw [entry_record]; rfl
  have hc1 := ae_mass hG hK (p := fun L k => Pin0 d.b.U (fl (m := m) (f₀ L)) k)
    (fun k => ((measurable_fl (m := m)).comp hf₀) (Set.to_countable {q | Pin0 d.b.U q k}).measurableSet)
    (he.mono fun x hx => by rw [hx, hfl]; exact pin_J r x)
  have hc2 := ae_mass hG hK (p := fun L k => Diff0 f (f₀ L) k) (fun k => hf₀ (measurable_diff0 hf k)) (by
    filter_upwards [hfe, he] with x hx h0 i j
    rw [h0, hx]
    by_cases hij : r.sameComponent x i j
    · exact Or.inr (ite_eq_left hij)
    · exact Or.inl (ite_eq_right hij))
  filter_upwards [hfe, he, hc1, hc2] with x h1 h2 h3 h4 a ha
  have h5 := h3 _ ha
  have h6 := h4 _ ha
  rw [h2] at h5 h6
  rw [hfl] at h5
  exact free_of r x h1 h5 h6

omit [MeasurableSpace Ω] in
/-- The collected observed sets increase along the stages. -/
theorem plt_mono {m₁ m₂ : ℕ} {r₁ : SurveyRun d m₁ Ω} {r₂ : SurveyRun d m₂ Ω} (hγ : r₂.γ = r₁.γ)
    (h : (List.ofFn (r₁.s x)).IsPrefix (List.ofFn (r₂.s x))) (i : Fin m) : plt r r₁ x i ⊆ plt r r₂ x i := by
  obtain ⟨hm, hs⟩ := prefix_apply h
  unfold plt
  by_cases hi : r.active x i
  · rw [ite_eq_left hi, ite_eq_left hi]
    refine iUnion₂_subset fun l hl y hy => mem_iUnion₂.2 ⟨Fin.castLE hm l, by rw [hs l]; exact hl, ?_⟩
    unfold SurveyRun.pieces SurveyRun.active at hy ⊢
    rw [hs l, hγ]; exact hy
  · rw [ite_eq_right hi]; exact empty_subset _

/-! ### The limit -/

/-- **The law at a limit of records.** -/
theorem limit_step_of (hT : TiltDown) : LimitStep := by
  intro n m Ω _ d P r hs ha hc hpos hrel g hg
  obtain ⟨hp, -, -, hfits, hprob, -, hray, -⟩ := id hs
  have hr : 0 < d.p.r := N21_3Fin.r_pos hp
  have hn : NeZero n := by
    refine ⟨fun h0 => ?_⟩
    obtain ⟨x, i, -⟩ := hpos.exists
    subst h0
    exact (r.s x i).label.elim0
  obtain ⟨𝒱, h𝒱c, h𝒱z, h𝒱⟩ := plateRich d.b.U d.z fun l => (hray l).1
  obtain ⟨hst, hge⟩ := hg
  have hE : ∀ j, Ext P r (g.stage j) := fun j => ⟨rfl, rfl, (hst j).1, (hst j).2,
    hge.mono fun x hx => (hx j).1, hge.mono fun x hx => (hx j).2.2.1⟩
  -- the kernels and the weights of all prolongations
  have hker : ∀ (m' : ℕ) (q : SurveyRun d m' Ω), ∃ K N, Ext P r q → Kern P r q 𝒱 K N := fun m' q => by
    by_cases h : Ext P r q
    · obtain ⟨K, N, hk⟩ := kernAll P r q hs hpos h 𝒱 h𝒱c h𝒱z
      exact ⟨K, N, fun _ => hk⟩
    · exact ⟨fun _ => 0, fun _ _ => 0, fun h' => absurd h' h⟩
  choose K N hk using hker
  have hw : ∀ (k a : Charges m) (m' : ℕ) (q : SurveyRun d m' Ω), ∃ S, Ext P r q →
      Wgt P r q 𝒱 (K m' q) (N m' q) k a S := fun k a m' q => by
    by_cases h : Ext P r q
    · obtain ⟨S, hS⟩ := exists_wgt hr.ne' h𝒱c ⟨0, 𝒱.zero_mem⟩ h𝒱z (hk m' q h) (pf_of stage_geo hs hpos h) k a
      exact ⟨S, fun _ => hS⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose S hS using hw
  have hlim : ∀ᵐ x ∂P, ∀ k a, liminf (fun j => S k a _ (g.stage j) ((g.stage j).Z x)) atTop ≠ ⊤ :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun a =>
      liminf_fin hT hs hpos (ext_refl ha hc) h𝒱c h𝒱z g.stage hE K N (S k a) hk (hS k a)
  -- the limit of the kernels
  obtain ⟨K', hG', hK'm, hK'p, hconv⟩ := levy_kernel (Z := fun j => (g.stage j).Z)
    (fun j => (hk _ _ (hE j)).given) (fun j => (hk _ _ (hE j)).meas) fun j =>
      recovers_of_prefix (r₁ := g.stage j) (r₂ := g.stage (j + 1)) rfl (hk _ _ (hE (j + 1))).given.1
        (hge.mono fun x hx => (hx j).2.1)
  refine ⟨K', hG', ?_⟩
  filter_upwards [hge, hlim, hconv, pos_of_given hG' hK'm,
    ae_all_iff.2 fun j => pos_of_given (hk _ _ (hE j)).given (hk _ _ (hE j)).meas,
    ae_all_iff.2 fun j => charged_free hrel (hE j) (hk _ _ (hE j)).given (hk _ _ (hE j)).meas,
    ae_all_iff.2 fun j => pf_of stage_geo hs hpos (hE j), ae_all_iff.2 fun j => (hk _ _ (hE j)).move,
    ae_all_iff.2 fun j => ae_all_iff.2 fun k => ae_all_iff.2 fun a => (hS k a _ _ (hE j)).on]
    with x hx hxl hxc hx0 hxj hxf hpf hmv hon
  have hprobj : ∀ j, IsProbabilityMeasure (K _ (g.stage j) ((g.stage j).Z x)) := fun j => (hk _ _ (hE j)).prob _
  have hprob' : IsProbabilityMeasure (K' (g.records x)) := hK'p _
  -- plates at each stage
  have hplate : ∀ j, ∀ a ∈ freeG r x, ∃ f, plateValues d.b.U (plt r (g.stage j) x) a f := fun j a ha' =>
    ((plateTopo d.b.U (plt r (g.stage j) x) (r.anchor x) (r.active x) (hpf j).act fun i hi => ite_eq_right hi).1 a).2
      fun i u hi hu hiu => ha'.2.1 i u ((hx j).2.2.2 i u hi hu hiu)
  have hform := fun j => stage_form (locInt hfits.1) (hpf j) (freeG r x) 𝒱 h𝒱z (r.J x)
    (N := N _ (g.stage j) ((g.stage j).Z x))
    (fun a ha' => exists_hit h𝒱z h𝒱 (hpf j) ha'.1 ha'.2.2 (hplate j a ha'))
    (fun v hv a hva => by
      have h1 := (hmv j v hv hva.1 (r.J x)).1
      rwa [hva.2] at h1) (hxj j)
  choose f hf1 hf2 hf3 hf4 hf5 using hform
  let p : ℕ → Charges m → ℝ := fun j k => (K _ (g.stage j) ((g.stage j).Z x) {k}).toReal
  let p' : Charges m → ℝ := fun k => (K' (g.records x) {k}).toReal
  let Q : ℕ → Charges m → ℝ := fun j a => plateCost d.b.U (plt r (g.stage j) x) a
  have hpos' : ∀ k, 0 < p' k ↔ 0 < K' (g.records x) {k} := fun k => by
    rw [ENNReal.toReal_pos_iff]; exact ⟨fun h => h.1, fun h => ⟨h, measure_lt_top _ _⟩⟩
  have hp'J : 0 < p' (r.J x) := (hpos' _).2 (pos_iff_ne_zero.2 hx0)
  have hmono : ∀ a ∈ freeG r x, Monotone fun j => Q j a := fun a ha' => monotone_nat_of_le_succ fun j =>
    cost_mono (plt_mono rfl (hx j).2.1) (hplate (j + 1) a ha')
  obtain ⟨h1, L, hL⟩ := limit_alg (freeG r x) d.p.r (r.J x) p p' Q
    (fun j => ENNReal.toReal_pos (hxj j) (measure_ne_top _ _))
    (fun j a ha' => by
      by_contra h
      refine ha' (hxf j a fun h0 => h ?_)
      show (K _ (g.stage j) ((g.stage j).Z x) {r.J x + a}).toReal = 0
      rw [h0]; rfl)
    (fun j => ⟨f j, hf1 j, hf2 j⟩) hf4 hf5 hmono hxc hp'J
    (fun a ha' hpa => by
      refine bdd_of_liminf (q := d.p.r) (u := fun j => p j (r.J x)) (w := fun j => p j (r.J x + a))
        (ℓ := fun j => f j a) hr.ne' (hxc _) (hxc _) hp'J hpa (fun j => ENNReal.toReal_nonneg) (hmono a ha')
        (fun j => hf2 j a ha') ?_
      have h2 := hxl (r.J x) a
      have h3 : (fun j => S (r.J x) a _ (g.stage j) ((g.stage j).Z x)) = fun j =>
          ENNReal.ofReal (p j (r.J x) * Real.exp (f j a / 2 - d.p.r ^ 2 * Q j a / 8)) := by
        funext j
        obtain ⟨v, hv, hva, hve⟩ := hf3 j a ha'
        rw [hon j _ _ v hv hva, hve, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [h3] at h2
      exact h2)
  refine ⟨hprob', fun a => ?_, L, fun a ha' => hL a ha'.1 ha'.2.2⟩
  rw [← hpos']
  exact (h1 a).trans ⟨fun h => ⟨h.1, fun j => hplate j a h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

end IGBlueprint.Lib.N30_3FinLi
