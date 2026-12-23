import IGBlueprint.Lib.N30_5FinHelStop
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N28_2FinFine

/-!
# Node 30.5, `RelHeld`: the time of a cut and the records at a time

`life`: the lifetime of a ray. `tm`: the time of a cut (the lifetime for a complete ray). `ctm`: the cut with a given
time. `ct_any`: the entry of a request, also of a complete one, gives the entry of every earlier cut.
`rec_mono`, `rd_dead`: the records with a cut at the time `t` increase and show whether the ray lives at `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinHel

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_3FinTd
  IGBlueprint.Lib.N30_4FinJoi

variable {n m : ℕ} {p : Seed} {V : Window} {g : Ray}

/-! ### The time of a cut -/

/-- The lifetime. -/
def life (V : Window) (g : Ray) : EReal := ⨆ k, (Ray.endTime V g k : EReal)

theorem live_iff (h : Rg p V g) (t : ℝ) : Ray.live V g t ↔ (t : EReal) < life V g := by
  constructor
  · intro ht
    obtain ⟨k, hk⟩ := (N28_2Fin.walks_of_rg h).level ht
    exact lt_iSup_iff.2 ⟨k, EReal.coe_lt_coe_iff.2 hk⟩
  · intro ht
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 ht
    exact ⟨k, (EReal.coe_lt_coe_iff.1 hk).le⟩

/-- The time of a cut. -/
def tm (V : Window) (g : Ray) : RayCut → EReal
  | .seed => ⊥
  | .cut s => s
  | .full => life V g

theorem byTime_tm (h : Rg p V g) (c : RayCut) (t : ℝ) : c.byTime V g t ↔ tm V g c ≤ t := by
  cases c with
  | seed => simp [RayCut.byTime, tm]
  | cut s => simp [RayCut.byTime, tm]
  | full => exact (not_congr (live_iff h t)).trans not_lt

theorem bot_lt_tm (c : RayCut) (hc : c ≠ .seed) : ⊥ < tm V g c := by
  cases c with
  | seed => exact absurd rfl hc
  | cut s => exact EReal.bot_lt_coe s
  | full => exact (EReal.bot_lt_coe _).trans_le (le_iSup (fun k => (Ray.endTime V g k : EReal)) 0)

/-- The cut with a given time. -/
def ctm (σ : Bool) (ζ T : EReal) : RayCut :=
  if σ = true then .seed else if T < ζ then .cut T.toReal else .full

theorem ctm_seed {σ : Bool} {ζ T : EReal} : ctm σ ζ T = .seed ↔ σ = true := by
  unfold ctm; split_ifs with h1 h2 <;> simp [h1]

theorem ctm_valid (h : Rg p V g) {σ : Bool} {T : EReal} (h0 : ⊥ < T) : (ctm σ (life V g) T).valid V g := by
  unfold ctm
  split_ifs with h1 h2
  · trivial
  · refine (live_iff h _).2 ?_
    rwa [EReal.coe_toReal (h2.trans_le le_top).ne h0.ne']
  · trivial

theorem ctm_byTime (h : Rg p V g) {σ : Bool} {T : EReal} (h0 : ⊥ < T) (t : ℝ) :
    (ctm σ (life V g) T).byTime V g t ↔ σ = true ∨ T ≤ t ∨ life V g ≤ t := by
  rw [byTime_tm h]
  unfold ctm
  split_ifs with h1 h2
  · simp [h1, tm]
  · rw [or_iff_right h1]
    simp only [tm, EReal.coe_toReal (h2.trans_le le_top).ne h0.ne']
    exact ⟨Or.inl, fun h3 => h3.elim id fun h4 => h2.le.trans h4⟩
  · rw [or_iff_right h1]
    simp only [tm]
    exact ⟨Or.inr, fun h3 => h3.elim (fun h4 => (not_lt.1 h2).trans h4) id⟩

/-- A valid cut is given by its time. -/
theorem ctm_tm (h : Rg p V g) {c : RayCut} (hc : c.valid V g) :
    ctm (decide (c = .seed)) (life V g) (tm V g c) = c := by
  unfold ctm
  cases c with
  | seed => simp
  | cut s =>
    have h1 := (live_iff h s).1 hc
    simp [tm, h1]
  | full => simp [tm]

/-! ### The entries of one ray -/

variable {U : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} {i : Fin n}

/-- **The entry of a request gives the entry of every earlier cut.** -/
theorem ct_any (hN : ∀ i, Rg p (around U (z i)) (γ i)) {s : ℝ} {c : RayCut} (h0 : c ≠ .seed)
    (h : (s : EReal) ≤ tm (around U (z i)) (γ i) c ∨ c = .full) (b b' : Bool) :
    ct U z (s, rep1 U z γ .geometric 0 ⟨i, c, b⟩) = rep1 U z γ .geometric 0 ⟨i, .cut s, b'⟩ := by
  cases c with
  | seed => exact absurd rfl h0
  | cut t => exact ct_eq hN (EReal.coe_le_coe_iff.1 (h.resolve_right (by simp))) b b'
  | full =>
    set ix := Request.index ⟨i, .full, b⟩ U z γ with hix
    rw [rep1_geo_ref 0 ix ⟨i, .cut s, b'⟩, geo_rep1 hN ix ⟨i, .cut s, b'⟩ .geometric]
    show geo U z (_, false) = geo U z (_, false)
    refine congrArg (fun e => geo U z (e, false)) (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    show (fun k => N27_3K2.absR (s, (γ i k).addIndex (-ix))) = fun k => ((γ i k).absolute s).addIndex (-ix)
    funext k
    rw [N27_3K2.absR_eq (r := (s, (γ i k).addIndex (-ix))) (good_addIndex ((hN i).adm k).good _)]
    rfl

/-- The exhausting windows of all rays. -/
def Wx (U : Window) (z : Fin n → ℂ) (k : ℕ) (i : Fin n) : Window := exhauster (around U (z i)) k

theorem ex_Wx (hN : ∀ i, Rg p (around U (z i)) (γ i)) (k : ℕ) :
    ex U z (Wx U z) γ i k = Ray.endTime (around U (z i)) (γ i) k := by
  have h := hN i
  have hW : exitWindow (exhauster (around U (z i)) k) (around U (z i)) := (h.ex.1 k).1
  obtain ⟨l, hkl, -, -, e⟩ := h.level hW.1 hW.2.2 k
  have h3 := (h.adm l).exitTime_restrict hW.1 (exhausts_mono h.ex hkl)
  rw [consistent_read h.ex h.cons h.adm hkl] at h3
  show xt _ _ _ = _
  exact (xt_eq h hW).symm.trans (e.trans h3.symm)

/-- The entries of the rays which are complete at the time of the cut. -/
def Dd (U : Window) (z : Fin n → ℂ) : Set (Entry n) := ⋂ k, OutE U z (Wx U z) k

theorem measurableSet_Dd (U : Window) (z : Fin n → ℂ) : MeasurableSet (Dd U z) :=
  MeasurableSet.iInter fun k => measurableSet_OutE U z (Wx U z) k

theorem mem_Dd (hN : ∀ i, Rg p (around U (z i)) (γ i)) (t : ℝ) (b : Bool) :
    rep1 U z γ .geometric 0 ⟨i, .cut t, b⟩ ∈ Dd U z ↔ life (around U (z i)) (γ i) ≤ t := by
  unfold Dd life
  rw [mem_iInter, iSup_le_iff]
  refine forall_congr' fun k => ?_
  rw [mem_OutE (W := Wx U z) hN (fun k i => ((hN i).ex.1 k).1) k t 0, ex_Wx hN, EReal.coe_le_coe_iff]

/-! ### The records at a time -/

variable {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω} {l : Ω → Fin n}

theorem rec_mono [NeZero n] (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) {s t : ℝ} (hst : s ≤ t)
    {A : Set Ω} (h : Rd P (snocRun r l fun _ => .cut s).Z A) : Rd P (snocRun r l fun _ => .cut t).Z A := by
  refine h.comp (f := fun M => M.take m ++ [ct d.b.U d.z (s, entry M m)]) (measurable_append (measurable_take m)
    ((measurable_ct _ _).comp (measurable_const.prodMk (measurable_entry m)))) (hrg.mono fun x hx => ?_)
  rw [take_snocZ, entry_snocZ, Z_snoc, ct_eq hx hst false false]

theorem rd_dead [NeZero n] (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) (t : ℝ) :
    Rd P (snocRun r l fun _ => .cut t).Z {x | life (around d.b.U (d.z (l x))) (r.γ x (l x)) ≤ t} := by
  refine ⟨(fun M => entry M m) ⁻¹' Dd d.b.U d.z, measurable_entry m (measurableSet_Dd _ _), hrg.mono fun x hx => ?_⟩
  rw [mem_preimage, entry_snocZ, mem_Dd hx]; rfl

/-- The event that a flag of the older record is set. -/
theorem rd_older [NeZero n] {A : Set Ω} (h : Rd P r.Z A) (c : Ω → RayCut) : Rd P (snocRun r l c).Z A :=
  h.comp (measurable_take m) (ae_of_all _ fun x => take_snocZ x)

/-! ### Measurability of the cut -/

theorem aem_flag {S : Set Ω} (h : NullMeasurableSet S P) : AEMeasurable (fun x => decide (x ∈ S)) P := by
  refine NullMeasurable.aemeasurable fun B _ => ?_
  by_cases h1 : true ∈ B <;> by_cases h2 : false ∈ B
  · convert nullMeasurableSet_univ (μ := P) using 1
    ext x; by_cases hx : x ∈ S <;> simp [hx, h1, h2]
  · convert h using 1
    ext x; by_cases hx : x ∈ S <;> simp [hx, h1, h2]
  · convert h.compl using 1
    ext x; by_cases hx : x ∈ S <;> simp [hx, h1, h2]
  · convert nullMeasurableSet_empty (μ := P) using 1
    ext x; by_cases hx : x ∈ S <;> simp [hx, h1, h2]

theorem aem_time {T : Ω → EReal} (h : ∀ t : ℝ, NullMeasurableSet {x | T x ≤ t} P) : AEMeasurable T P := by
  have h1 : ∀ c : EReal, NullMeasurableSet {x | T x ≤ c} P := fun c => by
    induction c with
    | bot =>
      have : {x | T x ≤ ⊥} = ⋂ q : ℚ, {x | T x ≤ ((q : ℝ) : EReal)} := by
        ext x
        simp only [mem_iInter, mem_ofPred_eq]
        exact ⟨fun h q => h.trans bot_le, fun h => ereal_le_of_rat fun q _ => h q⟩
      rw [this]
      exact NullMeasurableSet.iInter fun q => h q
    | coe t => exact h t
    | top =>
      have : {x | T x ≤ ⊤} = univ := by ext x; simp
      rw [this]; exact nullMeasurableSet_univ
  exact NullMeasurable.aemeasurable (measurable_of_Iic (α := EReal) (δ := NullMeasurableSpace Ω P) h1)

theorem aem_ctm {σ : Ω → Bool} {ζ T : Ω → EReal} (h1 : AEMeasurable σ P) (h2 : AEMeasurable ζ P) (h3 : AEMeasurable T P) :
    AEMeasurable (fun x => ctm (σ x) (ζ x) (T x)) P := by
  have h : Measurable fun q : Bool × EReal × EReal => ctm q.1 q.2.1 q.2.2 := by
    refine Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const (Measurable.ite ?_
      (measurable_cutOf.comp (measurable_snd.comp measurable_snd).ereal_toReal) measurable_const)
    exact measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)
  exact h.comp_aemeasurable (h1.prodMk (h2.prodMk h3))

end IGBlueprint.Lib.N30_5FinHel
