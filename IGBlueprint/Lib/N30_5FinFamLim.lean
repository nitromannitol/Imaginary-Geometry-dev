import IGBlueprint.Lib.N30_3FinClosed
import IGBlueprint.Lib.N30_4FinJoiE

/-!
# Node 30.5, `FamilyLaw`: the law at a limit of records, with joins

`limit_join`: the limit clause of 30.3 for stages in which components may join. Nothing is assumed on the joins, but
the relative integers of every stage are read from its geometry. `charged_join`: a displacement with positive mass at the
record of a stage has equal entries on the components of this stage. At a fixed sample the components of the stages do not
change after some stage, and from this stage on the proof of 30.3 applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinFam

open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinLi LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB QuantumZipper.K3
open IGBlueprint.Lib.N30_3FinCo (freeG Diff0 measurable_diff0 ae_mass locInt ext_refl)
open IGBlueprint.Lib.N30_4FinJoi (J_sub idx)

variable {n m m' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}
  {r : SurveyRun d m Ω} {r' : SurveyRun d m' Ω} {x : Ω}

/-- **Charged displacements are constant on the components** of the prolongation whose record is given. -/
theorem charged_join (hrel : r'.relativeKnown P) (hE : Ext P r r') {K : Reports n → Measure (Charges m)}
    (hG : Given P r'.Z r.J K) (hK : Measurable K) :
    ∀ᵐ x ∂P, ∀ a, K (r'.Z x) {r.J x + a} ≠ 0 → ∀ i u, r.active x i → r.active x u →
      r.anchor x i ∈ connectedComponentIn (hole r' x) (r.anchor x u) → a i = a u := by
  by_cases hm : m ≤ m'
  swap
  · filter_upwards [hE.pre] with x hx
    exact absurd (prefix_apply hx).1 hm
  obtain ⟨-, f, hf, hfe⟩ := hrel
  let f' : Reports n → Fin m → Fin m → Option ℤ := fun L i j => f L (Fin.castLE hm i) (Fin.castLE hm j)
  have hf' : Measurable f' := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hf)
  have key : ∀ᵐ x ∂P, ∀ i u, r.active x i → r.active x u →
      r.anchor x i ∈ connectedComponentIn (hole r' x) (r.anchor x u) → f' (r'.Z x) i u = some (r.J x i - r.J x u) := by
    filter_upwards [hfe, hE.pre] with x h1 h2 i u hi hu h
    obtain ⟨_, hs⟩ := prefix_apply h2
    have hact : ∀ i, r.active x i → r'.active x (Fin.castLE hm i) := fun i hi => by
      show (r'.s x _).atCut ≠ .seed
      rw [hs i]; exact hi
    have hanc : ∀ i, r'.anchor x (Fin.castLE hm i) = r.anchor x i := fun i => by
      show d.z (r'.s x _).label = _
      rw [hs i]; rfl
    have hidx : ∀ i, idx r' x (Fin.castLE hm i) = idx r x i := fun i => by
      show (r'.s x _).index _ _ (r'.γ x) = _
      rw [hs i, hE.γ]; rfl
    have h3 : r'.sameComponent x (Fin.castLE hm i) (Fin.castLE hm u) :=
      ⟨hact i hi, hact u hu, by rw [hanc, hanc]; exact h⟩
    show f (r'.Z x) _ _ = _
    rw [h1]
    show (if r'.sameComponent x _ _ then _ else _) = _
    rw [ite_eq_left h3, J_sub h3.1 h3.2.1, J_sub hi hu, hidx, hidx]
  have hneg : ∀ᵐ x ∂P, ∀ i u, f' (r'.Z x) i u = none ∨ f' (r'.Z x) i u = some (r.J x i - r.J x u) := by
    filter_upwards [hfe, hE.pre] with x h1 h2 i u
    obtain ⟨_, hs⟩ := prefix_apply h2
    have hact : ∀ i, r'.active x (Fin.castLE hm i) → r.active x i := fun i hi => by
      have hi : (r'.s x _).atCut ≠ .seed := hi
      rw [hs i] at hi; exact hi
    have hidx : ∀ i, idx r' x (Fin.castLE hm i) = idx r x i := fun i => by
      show (r'.s x _).index _ _ (r'.γ x) = _
      rw [hs i, hE.γ]; rfl
    show f (r'.Z x) _ _ = _ ∨ f (r'.Z x) _ _ = _
    rw [h1]
    by_cases h3 : r'.sameComponent x (Fin.castLE hm i) (Fin.castLE hm u)
    · refine Or.inr ((ite_eq_left h3).trans ?_)
      rw [J_sub h3.1 h3.2.1, J_sub (hact i h3.1) (hact u h3.2.1), hidx, hidx]
    · exact Or.inl (ite_eq_right h3)
  have hc := ae_mass hG hK (p := fun L k => Diff0 f' L k) (fun k => measurable_diff0 hf' k) hneg
  filter_upwards [key, hc] with x h1 h2 a ha i u hi hu h
  have h3 := h2 _ ha i u
  rw [h1 i u hi hu h] at h3
  have h4 : r.J x i - r.J x u = (r.J x i + a i) - (r.J x u + a u) :=
    Option.some_injective _ (h3.resolve_left (Option.some_ne_none _))
  linarith

/-- The displacements which are constant along a relation. -/
def conG (S : Fin m → Fin m → Prop) : AddSubgroup (Charges m) where
  carrier := {a | ∀ i u, S i u → a i = a u}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {a b} ha hb i u h => by
    show a i + b i = a u + b u
    rw [ha i u h, hb i u h]
  neg_mem' := fun {a} ha i u h => by
    show -a i = -a u
    rw [ha i u h]

/-- An increasing sequence of relations on a finite set is constant from some index on. -/
theorem exists_stable {S : ℕ → Fin m → Fin m → Prop} (hS : ∀ j j', j ≤ j' → ∀ i u, S j i u → S j' i u) :
    ∃ j₀, ∀ j i u, S j i u → S j₀ i u := by
  have h : ∀ q : Fin m × Fin m, ∃ N, ∀ j, S j q.1 q.2 → S N q.1 q.2 := fun q => by
    by_cases h : ∃ j, S j q.1 q.2
    · obtain ⟨N, hN⟩ := h
      exact ⟨N, fun _ _ => hN⟩
    · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ h⟩
  choose N hN using h
  exact ⟨Finset.univ.sup N, fun j i u hj => hS _ _ (Finset.le_sup (Finset.mem_univ (i, u))) i u (hN (i, u) j hj)⟩

/-- **The law at a limit of records, with joins.** -/
theorem limit_join (hs : d.samples P r.h r.γ) (ha : r.geometric P) (hc : r.compact P)
    (hpos : ∀ᵐ x ∂P, x ∈ r.positive) (hrel : r.relativeKnown P) (g : Advances r)
    (hst : ∀ j, (g.stage j).geometric P ∧ (g.stage j).compact P) (hrelj : ∀ j, (g.stage j).relativeKnown P)
    (hge : ∀ᵐ x ∂P, ∀ j, (List.ofFn (r.s x)).IsPrefix (List.ofFn (g.requests j x)) ∧
      (List.ofFn (g.requests j x)).IsPrefix (List.ofFn (g.requests (j+1) x)) ∧
      (∀ l, (g.stage j).active x l → ∃ i, r.active x i ∧ (g.requests j x l).label = (r.s x i).label)) :
    ∃ K, Given P g.records r.J K ∧ Measurable K ∧ (∀ w, IsProbabilityMeasure (K w)) ∧ ∀ᵐ x ∂P,
      latticeLaw d.p.r (r.lattice x (g.plates x)) (limitingCost d.b.U (g.plates x)) (r.J x) (K (g.records x)) := by
  obtain ⟨hp, -, -, hfits, hprob, -, hray, -⟩ := id hs
  have hr : 0 < d.p.r := N21_3Fin.r_pos hp
  have hn : NeZero n := by
    refine ⟨fun h0 => ?_⟩
    obtain ⟨x, i, -⟩ := hpos.exists
    subst h0
    exact (r.s x i).label.elim0
  obtain ⟨𝒱, h𝒱c, h𝒱z, h𝒱⟩ := plateRich d.b.U d.z fun l => (hray l).1
  have hE : ∀ j, Ext P r (g.stage j) := fun j => ⟨rfl, rfl, (hst j).1, (hst j).2,
    hge.mono fun x hx => (hx j).1, hge.mono fun x hx => (hx j).2.2⟩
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
      liminf_fin N30_3FinTd.tilt_down hs hpos (ext_refl ha hc) h𝒱c h𝒱z g.stage hE K N (S k a) hk (hS k a)
  -- the limit of the kernels
  obtain ⟨K', hG', hK'm, hK'p, hconv⟩ := levy_kernel (Z := fun j => (g.stage j).Z)
    (fun j => (hk _ _ (hE j)).given) (fun j => (hk _ _ (hE j)).meas) fun j =>
      recovers_of_prefix (r₁ := g.stage j) (r₂ := g.stage (j + 1)) rfl (hk _ _ (hE (j + 1))).given.1
        (hge.mono fun x hx => (hx j).2.1)
  refine ⟨K', hG', hK'm, hK'p, ?_⟩
  filter_upwards [hge, hlim, hconv, pos_of_given hG' hK'm,
    ae_all_iff.2 fun j => pos_of_given (hk _ _ (hE j)).given (hk _ _ (hE j)).meas,
    ae_all_iff.2 fun j => charged_free hrel (hE j) (hk _ _ (hE j)).given (hk _ _ (hE j)).meas,
    ae_all_iff.2 fun j => charged_join (hrelj j) (hE j) (hk _ _ (hE j)).given (hk _ _ (hE j)).meas,
    ae_all_iff.2 fun j => pf_of stage_geo hs hpos (hE j), ae_all_iff.2 fun j => (hk _ _ (hE j)).move,
    ae_all_iff.2 fun j => ae_all_iff.2 fun k => ae_all_iff.2 fun a => (hS k a _ _ (hE j)).on]
    with x hx hxl hxc hx0 hxj hxf hxg hpf hmv hon
  have hprobj : ∀ j, IsProbabilityMeasure (K _ (g.stage j) ((g.stage j).Z x)) := fun j => (hk _ _ (hE j)).prob _
  have hprob' : IsProbabilityMeasure (K' (g.records x)) := hK'p _
  -- the plates and the components of the stages
  let E : ℕ → Plates m := fun j => plt r (g.stage j) x
  have hEm : ∀ i, Monotone fun j => E j i := fun i => monotone_nat_of_le_succ fun j =>
    plt_mono (r₁ := g.stage j) (r₂ := g.stage (j + 1)) rfl (hx j).2.1 i
  let R : ℕ → Fin m → Fin m → Prop := fun j i u =>
    r.active x i ∧ r.active x u ∧ r.anchor x i ∈ connectedComponentIn (⋃ l, E j l) (r.anchor x u)
  have hR : ∀ j j', j ≤ j' → ∀ i u, R j i u → R j' i u := fun j j' hjj i u h =>
    ⟨h.1, h.2.1, connectedComponentIn_mono _ (iUnion_mono fun l => hEm l hjj) h.2.2⟩
  obtain ⟨j₀, hj₀⟩ := exists_stable hR
  let B : AddSubgroup (Charges m) := freeG r x ⊓ conG (R j₀)
  have htop : ∀ j a, (∃ f, plateValues d.b.U (E j) a f) ↔ a ∈ conG (R j) := fun j a =>
    ((plateTopo d.b.U (E j) (r.anchor x) (r.active x) (hpf j).act fun i hi => ite_eq_right hi).1 a).trans
      ⟨fun h i u hiu => h i u hiu.1 hiu.2.1 hiu.2.2, fun h i u hi hu hiu => h i u ⟨hi, hu, hiu⟩⟩
  have hBj : ∀ j, ∀ a ∈ B, a ∈ conG (R j) := fun j a ha' i u h => ha'.2 i u (hj₀ j i u h)
  have hplate : ∀ j, ∀ a ∈ B, ∃ f, plateValues d.b.U (E j) a f := fun j a ha' => (htop j a).2 (hBj j a ha')
  have hform := fun j => stage_form (locInt hfits.1) (hpf j) B 𝒱 h𝒱z (r.J x)
    (N := N _ (g.stage j) ((g.stage j).Z x))
    (fun a ha' => exists_hit h𝒱z h𝒱 (hpf j) ha'.1.1 ha'.1.2.2 (hplate j a ha'))
    (fun v hv a hva => by
      have h1 := (hmv j v hv hva.1 (r.J x)).1
      rwa [hva.2] at h1) (hxj j)
  choose f hf1 hf2 hf3 hf4 hf5 using hform
  let p : ℕ → Charges m → ℝ := fun j k => (K _ (g.stage j) ((g.stage j).Z x) {k}).toReal
  let p' : Charges m → ℝ := fun k => (K' (g.records x) {k}).toReal
  let Q : ℕ → Charges m → ℝ := fun j a => plateCost d.b.U (E j) a
  have hpos' : ∀ k, 0 < p' k ↔ 0 < K' (g.records x) {k} := fun k => by
    rw [ENNReal.toReal_pos_iff]; exact ⟨fun h => h.1, fun h => ⟨h, measure_lt_top _ _⟩⟩
  have hp'J : 0 < p' (r.J x) := (hpos' _).2 (pos_iff_ne_zero.2 hx0)
  have hmono : ∀ a ∈ B, Monotone fun j => Q j a := fun a ha' => monotone_nat_of_le_succ fun j =>
    cost_mono (plt_mono rfl (hx j).2.1) (hplate (j + 1) a ha')
  have hbdd : ∀ a ∈ B, 0 < p' (r.J x + a) → BddAbove (range fun j => Q j a) := fun a ha' hpa => by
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
    exact h2
  -- the range of the costs from the stage `j₀` on
  have hrange : ∀ a ∈ B, (BddAbove (range fun j => Q (j + j₀) a) ↔ BddAbove (range fun j => Q j a)) ∧
      (BddAbove (range fun j => Q j a) → sSup (range fun j => Q (j + j₀) a) = sSup (range fun j => Q j a)) :=
    fun a ha' => by
      have h1 : range (fun j => Q (j + j₀) a) ⊆ range fun j => Q j a := by
        rintro _ ⟨j, rfl⟩; exact ⟨j + j₀, rfl⟩
      refine ⟨⟨fun ⟨C, hC⟩ => ⟨C, ?_⟩, fun h => h.mono h1⟩, fun hb => le_antisymm (csSup_le_csSup hb (range_nonempty _) h1)
        (csSup_le (range_nonempty _) ?_)⟩
      · rintro _ ⟨j, rfl⟩
        exact (hmono a ha' (Nat.le_add_right j j₀)).trans (hC ⟨j, rfl⟩)
      · rintro _ ⟨j, rfl⟩
        exact (hmono a ha' (Nat.le_add_right j j₀)).trans (le_csSup (hb.mono h1) ⟨j, rfl⟩)
  obtain ⟨h1, L, hL⟩ := limit_alg B d.p.r (r.J x) (fun j => p (j + j₀)) p' (fun j => Q (j + j₀))
    (fun j => ENNReal.toReal_pos (hxj _) (measure_ne_top _ _))
    (fun j a ha' => by
      by_contra h
      have h0 : K _ (g.stage (j + j₀)) ((g.stage (j + j₀)).Z x) {r.J x + a} ≠ 0 := fun h0 => h (by
        show (K _ (g.stage (j + j₀)) ((g.stage (j + j₀)).Z x) {r.J x + a}).toReal = 0
        rw [h0]; rfl)
      refine ha' ⟨hxf _ a h0, fun i u hiu => ?_⟩
      have h2 := hR j₀ (j + j₀) (Nat.le_add_left _ _) i u hiu
      refine hxg (j + j₀) a h0 i u h2.1 h2.2.1 ?_
      rw [← (hpf (j + j₀)).un]; exact h2.2.2)
    (fun j => ⟨f (j + j₀), hf1 _, hf2 _⟩) (fun j => hf4 _) (fun j => hf5 _)
    (fun a ha' j j' h => hmono a ha' (Nat.add_le_add_right h j₀)) (fun k => (hxc k).comp (tendsto_add_atTop_nat j₀)) hp'J
    (fun a ha' hpa => (hrange a ha').1.2 (hbdd a ha' hpa))
  have hmem : ∀ a, a ∈ r.lattice x (g.plates x) ↔ a ∈ B ∧ BddAbove (range fun j => Q j a) := fun a =>
    ⟨fun h => ⟨⟨h.1, (htop j₀ a).1 (h.2.1 j₀)⟩, h.2.2⟩, fun h => ⟨h.1.1, fun j => hplate j a h.1, h.2⟩⟩
  refine ⟨hprob', fun a => ?_, L, fun a ha' => ?_⟩
  · rw [← hpos', hmem]
    exact (h1 a).trans (and_congr_right fun h => (hrange a h).1)
  · obtain ⟨h2, h3⟩ := (hmem a).1 ha'
    refine (hL a h2 ((hrange a h2).1.2 h3)).trans ?_
    rw [(hrange a h2).2 h3]
    rfl

end IGBlueprint.Lib.N30_5FinFam
