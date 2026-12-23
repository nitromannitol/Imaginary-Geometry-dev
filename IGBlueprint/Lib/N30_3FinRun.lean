import IGBlueprint.Lib.N30_3FinState
import IGBlueprint.Lib.N25_1FinPin
import IGBlueprint.Lib.N25_1FinAsm

/-!
# Node 30.3: records of a geometric run under a translation of the field

`shift_run`: let `v` be a smooth function with compact support which is locally a constant integer
near all seeds. On the event `Gd r v` that it is so on all observed sets, and in the plane vanishes at
the first positive request, the record, the relative integers and the field of a geometric run have,
under the density of the translation, the law of the same record, the integers moved by `chg r v` and
the field moved by `p.r • v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2FinG LQGMetric LQGMetric.MarkovHarm
  LQGMetric.MarkovZB

variable {n m : ℕ}

/-! ### Origins and flags -/

theorem origin_eq_Oc (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m) :
    Request.origin U z γ (List.ofFn s) =
      Oc U (flags s, fun k => if (s k).atCut = .seed then 0 else (s k).index U z γ) := by
  unfold Request.origin Oc flags
  split_ifs with hU
  · rw [List.ofFn_eq_map, List.find?_map]
    have hp : ((fun r : Request n => r.atCut != RayCut.seed) ∘ s) =
        fun k => !(if (s k).atCut = RayCut.seed then true else false) := by
      funext k
      simp only [Function.comp_apply]
      by_cases h : (s k).atCut = RayCut.seed <;> simp [h]
    rw [hp]
    cases hf : (List.finRange m).find? (fun k => !(if (s k).atCut = RayCut.seed then true else false))
      with
    | none => rfl
    | some k =>
      have hk := List.find?_some hf
      have hk' : ¬ (s k).atCut = RayCut.seed := by
        intro h; simp [h] at hk
      simp [hk']
  · rfl

theorem find_first {q : Fin m → Bool} {k : Fin m} (h : (List.finRange m).find? q = some k) :
    q k = true ∧ ∀ j < k, q j = false := by
  obtain ⟨h1, i, hi, h2, h3⟩ := List.find?_eq_some_iff_getElem.1 h
  refine ⟨h1, fun j hj => ?_⟩
  have hik : (i : ℕ) = k := by
    have := congrArg Fin.val h2
    simpa using this
  have hj' : (j : ℕ) < i := by rw [hik]; exact hj
  have h4 := h3 j hj'
  simpa using h4

/-- The effect of a turn of all active requests on the origin and the relative integers. -/
theorem turn_ints (U : Window) (f : Fin m → Bool) (a c : Fin m → ℤ) (N : ℤ)
    (hN : U ≠ ⊤ → N = 0) (hpos : ∃ k, f k = false)
    (hfirst : U = ⊤ → ∀ i, f i = false → (∀ j < i, f j = true) → c i = 0) :
    Oc U (f, fun k => if f k = true then 0 else a k + (c k + N)) =
        Oc U (f, fun k => if f k = true then 0 else a k) + N ∧
      ∀ i, Fc U (f, fun k => if f k = true then 0 else a k + (c k + N)) i =
        Fc U (f, fun k => if f k = true then 0 else a k) i + if f i = true then 0 else c i := by
  have key : Oc U (f, fun k => if f k = true then 0 else a k + (c k + N)) =
      Oc U (f, fun k => if f k = true then 0 else a k) + N := by
    unfold Oc
    by_cases hU : U = ⊤
    · rw [ite_eq_left hU, ite_eq_left hU]
      cases hf : (List.finRange m).find? (fun k => !f k) with
      | none =>
        obtain ⟨k, hk⟩ := hpos
        have := List.find?_eq_none.1 hf k (List.mem_finRange k)
        simp [hk] at this
      | some k =>
        obtain ⟨h1, h2⟩ := find_first hf
        have h1' : f k = false := by simpa using h1
        have h3 := hfirst hU k h1' fun j hj => by simpa using h2 j hj
        simp [h1', h3]
    · rw [ite_eq_right hU, ite_eq_right hU, hN hU, add_zero]
  refine ⟨key, fun i => ?_⟩
  unfold Fc
  rw [key]
  by_cases hi : f i = true
  · simp [hi]
  · simp only [hi, Bool.false_eq_true, ite_false]
    ring

/-! ### The data read from the state -/

section Read

variable [NeZero n]

/-- The seed flags in a record. -/
def fl (L : Reports n) : Fin m → Bool := fun k => if (entry L k).2.1 = .seed then true else false

/-- The integers of the requests, from the state for the normalized rays and the integers at time
zero. -/
def idn (q : St n × (Fin n → ℤ)) : Fin m → ℤ := fun k =>
  if fl (m := m) q.1.1 k = true then 0 else FR (m := m) q.1.1 k + q.1.2.1 + q.2 (entry q.1.1 k).1

/-- The labels in a record. -/
def lb (L : Reports n) : Fin m → Fin n := fun k => (entry L k).1

theorem measurable_fl : Measurable (fl (n := n) (m := m)) := measurable_pi_iff.2 fun k =>
  Measurable.ite ((measurable_fst.comp (measurable_snd.comp (measurable_entry k))) measurableSet_seed)
    measurable_const measurable_const

theorem measurable_lb : Measurable (lb (n := n) (m := m)) := measurable_pi_iff.2 fun k =>
  measurable_fst.comp (measurable_entry k)

theorem measurable_idn : Measurable (idn (n := n) (m := m)) := by
  refine measurable_pi_iff.2 fun k => ?_
  have h1 : Measurable fun q : St n × (Fin n → ℤ) => fl (m := m) q.1.1 k :=
    (measurable_pi_apply k).comp (measurable_fl.comp (measurable_fst.comp measurable_fst))
  have h2 : Measurable fun q : St n × (Fin n → ℤ) => FR (m := m) q.1.1 k :=
    (measurable_pi_apply k).comp (measurable_FR.comp (measurable_fst.comp measurable_fst))
  have h3 : Measurable fun q : St n × (Fin n → ℤ) => q.2 (entry q.1.1 k).1 := by
    have h4 : Measurable fun a : (Fin n → ℤ) × Fin n => a.1 a.2 :=
      measurable_from_prod_countable_left fun l => measurable_pi_apply l
    exact h4.comp (measurable_snd.prodMk (measurable_fst.comp ((measurable_entry k).comp
      (measurable_fst.comp measurable_fst))))
  exact Measurable.ite (h1 (measurableSet_singleton true)) measurable_const
    ((h2.add (measurable_fst.comp (measurable_snd.comp measurable_fst))).add h3)

/-- Record, relative integers and field from the state. -/
def back (U : Window) (z : Fin n → ℂ) (r : ℝ) (q : St n × (Fin n → ℤ) × Fld U) :
    Reports n × (Fin m → ℤ) × Fld U :=
  (toGeo U z q.1.1, Fc U (fl q.1.1, idn (q.1, q.2.1)),
    shift q.2.2 (-(Oc U (fl (m := m) q.1.1, idn (q.1, q.2.1)) : ℝ) * r))

theorem measurable_back (U : Window) (z : Fin n → ℂ) (r : ℝ) :
    Measurable (back (m := m) U z r) := by
  have h1 : Measurable fun q : St n × (Fin n → ℤ) × Fld U => q.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun q : St n × (Fin n → ℤ) × Fld U =>
      (fl (m := m) q.1.1, idn (m := m) (q.1, q.2.1)) :=
    (measurable_fl.comp h1).prodMk (measurable_idn.comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd)))
  have h3 : Measurable (Oc (m := m) U) := measurable_of_countable _
  have h4 : Measurable fun j : ℤ => -(j : ℝ) * r := measurable_of_countable _
  exact ((measurable_toGeo U z).comp h1).prodMk (((measurable_Fc U).comp h2).prodMk
    (measurable_shift.comp ((measurable_snd.comp measurable_snd).prodMk (h4.comp (h3.comp h2)))))

variable {U : Window} {z : Fin n → ℂ} {p : Seed} {W : Fin n → ℕ → Window} {g : Fin n → Ray}
  {s : Schedule n m}

theorem fl_sta : fl (sta U z W g s).1 = flags s := by
  funext k
  show (if (entry (Schedule.record U z (nrm U z W g) s .all) k).2.1 = .seed then true else false) = _
  rw [entry_record]; rfl

theorem lb_sta (k : Fin m) : (entry (sta U z W g s).1 k).1 = (s k).label := by
  show (entry (Schedule.record U z (nrm U z W g) s .all) k).1 = _
  rw [entry_record]; rfl

theorem reg_of_rg {V : Window} {a : Ray} (h : Rg p V a) : Reg V a :=
  ⟨⟨(h.adm 0).good.1, (h.adm 0).good.2.1⟩, (h.cons 0).1.2.2⟩

theorem idn_sta (hrg : ∀ i, Rg p (around U (z i)) (g i)) (hc : Schedule.noFull s)
    (ν : Fin n → ℤ) (k : Fin m) : idn (sta U z W g s, ν) k = if flags s k = true then 0 else
      (s k).index U z g - lab (stops U z W g) (s k).label + ν (s k).label := by
  unfold idn
  rw [fl_sta, lb_sta]
  by_cases hk : (s k).atCut = .seed
  · simp [flags, hk]
  · have h1 : flags s k = false := by simp [flags, hk]
    simp only [h1, Bool.false_eq_true, ite_false]
    have h2 : FR (m := m) (sta U z W g s).1 = Jv U z (nrm U z W g) s :=
      FR_eq U z (nrm U z W g) s hc fun i _ => reg_of_rg (rg_nrm hrg _)
    have h3 : (sta U z W g s).2.1 = Request.origin U z (nrm U z W g) (List.ofFn s) := rfl
    rw [h2, h3, Jv, ite_eq_left hk]
    have h4 : (s k).index U z (nrm U z W g) = (s k).index U z g + -lab (stops U z W g) (s k).label :=
      index_spin U z g _ _
    rw [h4]; ring

end Read

/-! ### The run -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {d : Survey n}

/-- The change of the relative integers. -/
def chg (r : SurveyRun d m Ω) (v : ℂ → ℝ) (x : Ω) (i : Fin m) : ℤ :=
  if r.active x i then ⌊v (d.z (r.s x i).label)⌋ else 0

/-- The event that `v` is locally a constant integer on all observed sets, and vanishes at the first
positive request in the plane. -/
def Gd (r : SurveyRun d m Ω) (v : ℂ → ℝ) : Set Ω :=
  {x | (∀ i, (r.s x i).seen d.b.U d.z (r.γ x) ⊆ Flat v) ∧
    (d.b.U = ⊤ → ∀ i, r.active x i → (∀ j < i, ¬ r.active x j) → chg r v x i = 0)}

theorem flags_iff (s : Schedule n m) (k : Fin m) : flags s k = false ↔ (s k).atCut ≠ .seed := by
  unfold flags; by_cases h : (s k).atCut = .seed <;> simp [h]

theorem flags_iff' (s : Schedule n m) (k : Fin m) : flags s k = true ↔ ¬ (s k).atCut ≠ .seed := by
  unfold flags; by_cases h : (s k).atCut = .seed <;> simp [h]

omit mΩ in
theorem run_J (r : SurveyRun d m Ω) (x : Ω) : r.J x = Jv d.b.U d.z (r.γ x) (r.s x) := by
  funext i
  unfold SurveyRun.J Jv SurveyRun.active
  by_cases h : (r.s x i).atCut = .seed <;> simp [h, SurveyRun.origin]

/-- The identity for a measurable field. -/
theorem shift_run₀ (H : OneShift) (r : SurveyRun d m Ω) (hs : d.samples P r.h r.γ)
    (hh : Measurable r.h) (ha : r.geometric P) (hc : r.compact P) (hpos : ∀ᵐ x ∂P, x ∈ r.positive)
    (v : zsSub (d.b.U : Set ℂ)) (hz : ∀ l, d.z l ∈ Flat v.1) (hn : Nonempty (Fin n)) :
    NullMeasurableSet (Gd r v.1) P ∧
    ∀ {F : Reports n × (Fin m → ℤ) × Fld d.b.U → ℝ≥0∞}, Measurable F →
      ∫⁻ x in Gd r v.1, F (r.Z x, r.J x, r.field x) ∂P =
        ∫⁻ x in Gd r v.1, wgt d.b d.p.r v (r.h x) *
          F (r.Z x, fun i => r.J x i + chg r v.1 x i, r.field x + d.p.r • regular d.b.U v.1) ∂P := by
  have : NeZero n := ⟨(Fin.pos_iff_nonempty.2 hn).ne'⟩
  obtain ⟨hγ', hrg⟩ := ae_rays hs
  obtain ⟨hp, -, -, hf⟩ := hs
  have hP : IsProbabilityMeasure P := hf.2.1
  have hγ : ∀ l, AEMeasurable (fun x => r.γ x l) P := fun l => (hf.2.2.2.1 l).2.1
  have hzU : ∀ l, d.z l ∈ points d.b.U := fun l => (hf.2.2.2.1 l).1
  let O := flatW v.1 d.b.U
  choose W hW using fun l => exists_wins (O := O) (z := d.z l) ⟨hz l, hzU l⟩
  have hO : O ≤ d.b.U := fun w hw => hw.2
  have hin : ∀ l k, insideCompactly (W l k) (around d.b.U (d.z l)) := fun l k =>
    inside_around hO ((hW l).cpt k) ((hW l).sub k)
  let c : Fin n → ℤ := fun l => ⌊v.1 (d.z l)⌋
  have hcst : ∀ l k, ConstOn v.1 (W l k) (d.z l) (c l) := fun l k =>
    constOn_wins v.2.1.continuous (hW l) k
  let E : Set Ω := {x | ∀ i, (r.s x i).seen d.b.U d.z (r.γ x) ⊆ points O}
  have hEm : NullMeasurableSet E P := nullMeasurableSet_seen hγ hrg hW hin ha
  let σ : Ω → St n := fun x => sta d.b.U d.z W (r.γ x) (r.s x)
  have hσ : AEMeasurable σ P := aemeasurable_sta hγ hrg hW hin ha
  -- the condition at the first positive request
  let Q₀ : Set ((Fin m → Bool) × (Fin m → Fin n)) := {q | d.b.U = ⊤ → ∀ i, q.1 i = false →
    (∀ j < i, q.1 j = true) → c (q.2 i) = 0}
  let Q : Set (St n) := (fun q => (fl (m := m) q.1, lb (m := m) q.1)) ⁻¹' Q₀
  have hQ : MeasurableSet Q := ((measurable_fl.comp measurable_fst).prodMk
    (measurable_lb.comp measurable_fst)) (Set.to_countable Q₀).measurableSet
  have hval := ae_all_iff.2 fun j => (ha.2 j).1
  have hQx : ∀ x, σ x ∈ Q ↔ (d.b.U = ⊤ → ∀ i, r.active x i → (∀ j < i, ¬ r.active x j) →
      chg r v.1 x i = 0) := fun x => by
    show (d.b.U = ⊤ → ∀ i, fl (m := m) (σ x).1 i = false → (∀ j < i, fl (m := m) (σ x).1 j = true) →
      c (lb (m := m) (σ x).1 i) = 0) ↔ _
    refine imp_congr_right fun _ => forall_congr' fun i => ?_
    have h1 : fl (m := m) (σ x).1 = flags (r.s x) := fl_sta
    have h2 : lb (m := m) (σ x).1 i = (r.s x i).label := lb_sta i
    rw [h1, h2, flags_iff]
    refine imp_congr_right fun hi => imp_congr (forall_congr' fun j => imp_congr_right fun _ =>
      flags_iff' _ _) ?_
    rw [chg, ite_eq_left (show r.active x i from hi)]
  have hG : ∀ᵐ x ∂P, x ∈ Gd r v.1 ↔ x ∈ E ∧ σ x ∈ Q := by
    filter_upwards [hrg, hval] with x h1 h2
    rw [hQx]
    refine and_congr (forall_congr' fun i => ⟨fun h w hw => ⟨h hw, ?_⟩, fun h w hw => (h hw).1⟩) Iff.rfl
    exact seen_sub (h1 _) (hzU _) (h2 i) hw
  have hGm : NullMeasurableSet (Gd r v.1) P :=
    (hEm.inter (hσ.nullMeasurableSet_preimage hQ)).congr (hG.mono fun x hx => propext hx.symm)
  refine ⟨hGm, fun {F} hF => ?_⟩
  -- reading back
  have hb : ∀ᵐ x ∂P, ∀ (ν : Fin n → ℤ) (g : Fld d.b.U) (N : ℤ), (d.b.U ≠ ⊤ → N = 0) → σ x ∈ Q →
      back (m := m) d.b.U d.z d.p.r (σ x, fun l => lab (stops d.b.U d.z W (r.γ x)) l + (c l + N), g) =
        (r.Z x, fun i => r.J x i + chg r v.1 x i, shift g (-((r.origin x + N : ℤ) : ℝ) * d.p.r)) ∧
      back (m := m) d.b.U d.z d.p.r (σ x, lab (stops d.b.U d.z W (r.γ x)), g) =
        (r.Z x, r.J x, shift g (-(r.origin x : ℝ) * d.p.r)) := by
    filter_upwards [hrg, hc, hpos] with x h1 h2 h3 ν g N hN hxQ
    have hfl : fl (m := m) (σ x).1 = flags (r.s x) := fl_sta
    have hZ : toGeo d.b.U d.z (σ x).1 = r.Z x := by
      show toGeo d.b.U d.z (Request.report d.b.U d.z (nrm d.b.U d.z W (r.γ x)) _ .all) = _
      rw [← report_geo (rg_nrm h1)]
      exact report_spin d.b.U d.z (r.γ x) _ _
    have h4 : idn (m := m) (σ x, fun l => lab (stops d.b.U d.z W (r.γ x)) l + (c l + N)) = fun k =>
        if flags (r.s x) k = true then 0 else
          (r.s x k).index d.b.U d.z (r.γ x) + (c (r.s x k).label + N) := funext fun k => by
      rw [show idn (σ x, _) k = _ from idn_sta h1 h2 _ k]
      by_cases hk : flags (r.s x) k = true
      · rw [ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_right hk, ite_eq_right hk]; ring
    have h5 : idn (m := m) (σ x, lab (stops d.b.U d.z W (r.γ x))) = fun k =>
        if flags (r.s x) k = true then 0 else (r.s x k).index d.b.U d.z (r.γ x) := funext fun k => by
      rw [show idn (σ x, _) k = _ from idn_sta h1 h2 _ k]
      by_cases hk : flags (r.s x) k = true
      · rw [ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_right hk, ite_eq_right hk]; ring
    have hidx : (fun k => if flags (r.s x) k = true then 0 else (r.s x k).index d.b.U d.z (r.γ x)) =
        fun k => if (r.s x k).atCut = .seed then 0 else (r.s x k).index d.b.U d.z (r.γ x) :=
      funext fun k => by unfold flags; by_cases hk : (r.s x k).atCut = .seed <;> simp [hk]
    have hO' : r.origin x = Oc d.b.U (flags (r.s x), fun k => if flags (r.s x) k = true then 0 else
        (r.s x k).index d.b.U d.z (r.γ x)) := by
      rw [hidx]; exact origin_eq_Oc _ _ _ _
    have hJ' : r.J x = Fc d.b.U (flags (r.s x), fun k => if flags (r.s x) k = true then 0 else
        (r.s x k).index d.b.U d.z (r.γ x)) := by
      rw [hidx, run_J]; exact Jv_eq_Fc _ _ _ _
    obtain ⟨h6, h7⟩ := turn_ints d.b.U (flags (r.s x))
      (fun k => (r.s x k).index d.b.U d.z (r.γ x)) (fun k => c (r.s x k).label) N hN
      (by obtain ⟨k, hk⟩ := h3; exact ⟨k, (flags_iff _ _).2 hk⟩) (fun hU i hi hj => by
        have := (hQx x).1 hxQ hU i ((flags_iff _ _).1 hi) fun j hj' => (flags_iff' _ _).1 (hj j hj')
        rwa [chg, ite_eq_left (show r.active x i from (flags_iff _ _).1 hi)] at this)
    refine ⟨?_, ?_⟩
    · unfold back
      simp only [hfl, h4, hZ, h6, ← hO']
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      show Fc _ _ i = r.J x i + chg r v.1 x i
      rw [h7 i, ← hJ', chg]
      by_cases hi : r.active x i
      · rw [ite_eq_left hi, ite_eq_right (by rw [(flags_iff _ _).2 hi]; simp)]
      · rw [ite_eq_right hi, ite_eq_left ((flags_iff' _ _).2 hi)]
    · unfold back
      simp only [hfl, h5, hZ, ← hO', ← hJ']
  have hF' : Measurable fun q : St n × (Fin n → ℤ) × Fld d.b.U =>
      Q.indicator (1 : St n → ℝ≥0∞) q.1 * F (back (m := m) d.b.U d.z d.p.r q) :=
    ((measurable_one.indicator hQ).comp measurable_fst).mul (hF.comp (measurable_back _ _ _))
  have key := state_shift H hp hf hh hn hrg v c hW hin hcst ha hF'
  rw [← lintegral_indicator₀ hGm, ← lintegral_indicator₀ hGm]
  rw [← lintegral_indicator₀ hEm, ← lintegral_indicator₀ hEm] at key
  refine Eq.trans (lintegral_congr_ae ?_) (key.trans (lintegral_congr_ae ?_))
  · filter_upwards [hG, hb] with x h1 h2
    by_cases hx : x ∈ Gd r v.1
    · obtain ⟨h3, h4⟩ := h1.1 hx
      rw [indicator_of_mem hx, indicator_of_mem h3]
      show _ = Q.indicator 1 (σ x) * F (back (m := m) d.b.U d.z d.p.r
        (σ x, lab (stops d.b.U d.z W (r.γ x)), r.h x))
      rw [indicator_of_mem h4, (h2 (fun _ => 0) (r.h x) 0 (fun _ => rfl) h4).2]
      simp [SurveyRun.field]
    · rw [indicator_of_notMem hx]
      by_cases h3 : x ∈ E
      · rw [indicator_of_mem h3]
        show 0 = Q.indicator 1 (σ x) * _
        rw [indicator_of_notMem fun h4 => hx (h1.2 ⟨h3, h4⟩), zero_mul]
      · rw [indicator_of_notMem h3]
  · filter_upwards [hG, hb] with x h1 h2
    by_cases hx : x ∈ Gd r v.1
    · obtain ⟨h3, h4⟩ := h1.1 hx
      rw [indicator_of_mem hx, indicator_of_mem h3]
      show _ * (Q.indicator 1 (σ x) * F (back (m := m) d.b.U d.z d.p.r
        (σ x, fun l => lab (stops d.b.U d.z W (r.γ x)) l + (c l + turnN d.b d.p.r v (r.h x)),
          turnF d.b d.p.r v (r.h x)))) = _
      rw [indicator_of_mem h4, (h2 (fun _ => 0) (turnF d.b d.p.r v (r.h x))
        (turnN d.b d.p.r v (r.h x)) (fun hU => turnN_proper hU _ _) h4).1]
      have h5 : shift (turnF d.b d.p.r v (r.h x))
          (-((r.origin x + turnN d.b d.p.r v (r.h x) : ℤ) : ℝ) * d.p.r) =
          r.field x + d.p.r • regular d.b.U v.1 := by
        refine N25_2Pin.fld_ext fun φ => ?_
        simp only [turnF, SurveyRun.field, N25_2Pin.shift_apply, fld_add_apply]
        push_cast; ring
      rw [h5]
      simp
    · rw [indicator_of_notMem hx]
      by_cases h3 : x ∈ E
      · rw [indicator_of_mem h3]
        show _ * (Q.indicator 1 (σ x) * _) = 0
        rw [indicator_of_notMem fun h4 => hx (h1.2 ⟨h3, h4⟩), zero_mul, mul_zero]
      · rw [indicator_of_notMem h3]

/-- **The identity for a geometric run.** -/
theorem shift_run (H : OneShift) (r : SurveyRun d m Ω) (hs : d.samples P r.h r.γ)
    (ha : r.geometric P) (hc : r.compact P) (hpos : ∀ᵐ x ∂P, x ∈ r.positive)
    (v : zsSub (d.b.U : Set ℂ)) (hz : ∀ l, d.z l ∈ Flat v.1) (hn : Nonempty (Fin n)) :
    NullMeasurableSet (Gd r v.1) P ∧
    ∀ {F : Reports n × (Fin m → ℤ) × Fld d.b.U → ℝ≥0∞}, Measurable F →
      ∫⁻ x in Gd r v.1, F (r.Z x, r.J x, r.field x) ∂P =
        ∫⁻ x in Gd r v.1, wgt d.b d.p.r v (r.h x) *
          F (r.Z x, fun i => r.J x i + chg r v.1 x i, r.field x + d.p.r • regular d.b.U v.1) ∂P := by
  have hh : AEMeasurable r.h P := hs.2.2.2.2.2.1.1
  let r' : SurveyRun d m Ω := ⟨hh.mk _, r.γ, r.s⟩
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hs' : d.samples P r'.h r'.γ := ⟨hs.1, hs.2.1, hs.2.2.1, family_congr hs.2.2.2 hh.ae_eq_mk⟩
  obtain ⟨h1, h2⟩ := shift_run₀ H r' hs' hh.measurable_mk ha hc hpos v hz hn
  refine ⟨h1, fun {F} hF => ?_⟩
  have hfield : ∀ᵐ x ∂P, r'.h x = r.h x ∧ r'.field x = r.field x := hh.ae_eq_mk.mono fun x hx => by
    refine ⟨hx.symm, ?_⟩
    show shift (hh.mk _ x) _ = shift (r.h x) _
    rw [← hx]; rfl
  refine Eq.trans (lintegral_congr_ae ?_) ((h2 hF).trans (lintegral_congr_ae ?_))
  · filter_upwards [ae_restrict_of_ae hfield] with x hx
    show _ = F (r.Z x, r.J x, r'.field x)
    rw [hx.2]
  · filter_upwards [ae_restrict_of_ae hfield] with x hx
    show wgt d.b d.p.r v (r'.h x) * F (r.Z x, fun i => r.J x i + chg r v.1 x i,
      r'.field x + d.p.r • regular d.b.U v.1) = _
    rw [hx.1, hx.2]

end IGBlueprint.Lib.N30_3Fin
