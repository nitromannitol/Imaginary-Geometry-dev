import IGBlueprint.Lib.PrintedP5Near
import IGBlueprint.Lib.PrintedP5Carry
import IGBlueprint.Lib.PrintedP5Core
import IGBlueprint.Lib.N25_3

/-!
# Theorem 1.7 of Imaginary Geometry IV: the line at a stopping time is a local set

`offStopped_local`: the line of the field, stopped at a positive stopping time which it reaches, is measurable; its
points form a nonempty compact subset of the domain, whose complement is an allowed window; the line is contained in
the sense of node 25.3; and the field splits into a mean and a field with zero boundary values off the line, given
the line as a curve and the mean.

The reason is `Nice.stopped_eq`: if two fields agree on a window `W` and the stopped line of the first one lies in
`W`, then the second one has the same stopped line. So the event that the line lies in `W`, together with the line on
this event, is a function of the field on `W` (`Nice.seen_eq`, `condExp_seen`). For the containment this is all
(`contained_line`); for the splitting it gives the locality which node 25.1 asks for (`localOn_line`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-! ### Sets which are read from a map -/

section Read

variable {Ω C : Type} [MeasurableSpace Ω] [MeasurableSpace C] {P : Measure Ω} {pr : Ω → C}

/-- A set which is a union of fibres of a measurable map, up to a null set, is the preimage of a measurable set. -/
theorem read_of_fibres [StandardBorelSpace Ω] [StandardBorelSpace C] (hpr : Measurable pr) {G S : Set Ω}
    (hG : ∀ᵐ x ∂P, x ∈ G) (hS : NullMeasurableSet S P)
    (h : ∀ x ∈ G, ∀ y ∈ G, pr x = pr y → (x ∈ S ↔ y ∈ S)) :
    ∃ D : Set C, MeasurableSet D ∧ ∀ᵐ x ∂P, x ∈ S ↔ pr x ∈ D := by
  obtain ⟨S', -, hS', hSS'⟩ := hS.exists_measurable_superset_ae_eq
  have hgood : ∀ᵐ x ∂P, x ∈ G ∧ (x ∈ S ↔ x ∈ S') := by
    filter_upwards [hG, hSS'.mem_iff] with x h1 h2 using ⟨h1, h2.symm⟩
  obtain ⟨E, hEs, hE, hEP⟩ : ∃ E : Set Ω, (∀ x ∈ E, x ∈ G ∧ (x ∈ S ↔ x ∈ S')) ∧ MeasurableSet E ∧
      ∀ᵐ x ∂P, x ∈ E := by
    refine ⟨(toMeasurable P {x | ¬(x ∈ G ∧ (x ∈ S ↔ x ∈ S'))})ᶜ, fun x hx => ?_,
      (measurableSet_toMeasurable _ _).compl, ?_⟩
    · by_contra h1
      exact hx (subset_toMeasurable _ _ h1)
    · rw [ae_iff]
      simp only [mem_compl_iff, not_not, ofPred_mem_eq]
      rw [measure_toMeasurable]
      exact hgood
  obtain ⟨g, hg, hgE⟩ := Lib.AeFactor.exists_factor (Z := Bool) hpr (φ := fun x => decide (x ∈ S'))
    (measurable_to_bool (by simpa [preimage] using hS')) hE
    (ψ := fun y => if h : ∃ x ∈ E, pr x = y then decide (h.choose ∈ S') else false) (fun x hx => by
      have hex : ∃ x' ∈ E, pr x' = pr x := ⟨x, hx, rfl⟩
      rw [dite_eq_left hex]
      obtain ⟨h1, h2⟩ := hex.choose_spec
      have h3 := h x (hEs x hx).1 _ (hEs _ h1).1 h2.symm
      rw [(hEs x hx).2, (hEs _ h1).2] at h3
      simp only [h3])
  refine ⟨g ⁻¹' {true}, hg (measurableSet_singleton _), ?_⟩
  filter_upwards [hEP] with x hx
  rw [(hEs x hx).2, mem_preimage, ← hgE x hx]
  simp

/-- The indicator of a set which is read from a map is its own conditional expectation. -/
theorem condExp_read [IsFiniteMeasure P] {S : Set Ω} (hS : NullMeasurableSet S P)
    (h : ∃ D : Set C, MeasurableSet D ∧ ∀ᵐ x ∂P, x ∈ S ↔ pr x ∈ D) :
    condExp (readSigma P pr) P (S.indicator fun _ => (1 : ℝ)) =ᵐ[P] S.indicator fun _ => (1 : ℝ) := by
  obtain ⟨S', -, hS', hSS'⟩ := hS.exists_measurable_superset_ae_eq
  obtain ⟨D, hD, hDS⟩ := h
  have e : (S'.indicator fun _ => (1 : ℝ)) =ᵐ[P] S.indicator fun _ => (1 : ℝ) :=
    indicator_ae_eq_of_ae_eq_set hSS'
  have hm : MeasurableSet[readSigma P pr] S' := by
    refine Lib.N22_1Fin.mem_readSigma.2 ⟨hS', D, hD, ?_⟩
    filter_upwards [hDS, hSS'.mem_iff] with x h1 h2 using h2.trans h1
  refine (condExp_congr_ae e.symm).trans ?_
  rw [condExp_of_stronglyMeasurable (Lib.N21_3.readSigma_le P pr)
    (stronglyMeasurable_const.indicator hm) ((integrable_const _).indicator hS')]
  exact e

end Read

/-! ### Windows and curves -/

theorem measurableSet_away {G W : Set ℂ} (hG : IsOpen G) (hW : IsOpen W) :
    MeasurableSet {c : Curve | Disjoint (offSet c) (G \ W)} := by
  obtain ⟨K, hK, -, hKG, -⟩ := hG.exists_iUnion_isClosed
  have e : {c : Curve | Disjoint (offSet c) (G \ W)} = ⋂ n, {c : Curve | Disjoint (offSet c) (K n \ W)} := by
    ext c
    rw [mem_iInter]
    show Disjoint (offSet c) (G \ W) ↔ ∀ n, Disjoint (offSet c) (K n \ W)
    rw [← hKG, iUnion_sdiff, disjoint_iUnion_right]
  rw [e]
  exact MeasurableSet.iInter fun n => measurableSet_disjoint_offSet ((hK n).sdiff hW)

/-- The window which is left when a curve is taken out is read from the curve. -/
theorem measurable_awayWin (U : Window) : Measurable fun c : Curve => win (points U \ offSet c) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : (fun c : Curve => win (points U \ offSet c)) ⁻¹' {W : Window | (G \ points W).Nonempty} =
      {_c | (G \ points U).Nonempty} ∪ {c : Curve | Disjoint (offSet c) ((G ∩ points U) \ ∅)}ᶜ := by
    ext c
    show (G \ interior (points U \ offSet c)).Nonempty ↔
      (G \ points U).Nonempty ∨ ¬ Disjoint (offSet c) ((G ∩ points U) \ ∅)
    have e1 : interior (points U \ offSet c) = points U ∩ (closure (offSet c))ᶜ := by
      rw [sdiff_eq, interior_inter, interior_compl, show interior (points U) = points U from U.isOpen.interior_eq]
    rw [e1, sdiff_empty, not_disjoint_iff_nonempty_inter]
    constructor
    · rintro ⟨z, hz, hzc⟩
      by_cases hzU : z ∈ points U
      · refine Or.inr ((closure_inter_open_nonempty_iff (hG.inter U.isOpen)).1 ⟨z, ?_, hz, hzU⟩)
        by_contra h
        exact hzc ⟨hzU, h⟩
      · exact Or.inl ⟨z, hz, hzU⟩
    · rintro (⟨z, hz, hzU⟩ | ⟨z, hz, hzG, hzU⟩)
      · exact ⟨z, hz, fun h => hzU h.1⟩
      · exact ⟨z, hzG, fun h => h.2 (subset_closure hz)⟩
  rw [e]
  exact (MeasurableSet.const _).union (measurableSet_away (hG.inter U.isOpen) isOpen_empty).compl

/-- The curve, if it lies in the window `W`. -/
def seen (U W : Window) (c : Curve) : Option Curve :=
  if Disjoint (offSet c) (points U \ points W) then some c else none

theorem measurable_seen (U W : Window) : Measurable (seen U W) :=
  Measurable.ite (measurableSet_away U.isOpen W.isOpen) Lib.N25_1.measurable_option_some measurable_const

theorem wall_win {b : Background} {S : Set ℂ} (hS : IsClosed S) (hU : S ⊆ points b.U) :
    b.wall (win (points b.U \ S)) = S := by
  have e : points (win (points b.U \ S)) = points b.U \ S := (b.U.isOpen.sdiff hS).interior_eq
  show points b.U \ points (win (points b.U \ S)) = S
  rw [e]
  ext z
  exact ⟨fun h => by_contra fun h' => h.2 ⟨h.1, h'⟩, fun h => ⟨hU h, fun h' => h'.2 h⟩⟩

theorem allowed_win {b : Background} {S : Set ℂ} (hS : IsCompact S) (hc : IsConnected S)
    (h2 : ∃ w ∈ S, ∃ z ∈ S, z ≠ w) : b.allowed (win (points b.U \ S)) := by
  refine ⟨fun z hz => (interior_subset hz).1, fun hU => ?_⟩
  obtain ⟨w, hw, hz⟩ := h2
  have h1 := Lib.N25_1Fin.adm_of_anch (Lib.N25_1Fin.anch_compl_at hS.isClosed hc hw hz)
  have e : win (points b.U \ S) = ⟨Sᶜ, hS.isClosed.isOpen_compl⟩ := by
    apply TopologicalSpace.Opens.ext
    show interior (points b.U \ S) = Sᶜ
    rw [hU]
    show interior (univ \ S) = Sᶜ
    rw [← compl_eq_univ_sdiff, hS.isClosed.isOpen_compl.interior_eq]
  rw [e]
  exact h1

/-! ### The backgrounds -/

theorem valid_of_core {b : Background} {p : Seed} (hb : offCoreFits b p) (hk : flowing p.q) : b.valid := by
  rcases hb with hb | rfl
  · exact hb.1.1
  · exact Or.inr ⟨rfl, rfl, Lib.N26_1.period_pos hk⟩

theorem plane_of_core {b : Background} {p : Seed} (hb : offCoreFits b p) (hk : flowing p.q) (hU : b.U = ⊤) :
    ∃ r > 0, b.gauge = .turns r := by
  rcases hb with hb | rfl
  · exact absurd hU hb.2
  · exact ⟨_, Lib.N26_1.period_pos hk, rfl⟩

open IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N46_2Fin

/-- Equal pinned restrictions are restrictions which agree up to an integer times the period. -/
theorem alike_of_localize {b : Background} {p : Seed} (hb : offCoreFits b p) (hk : flowing p.q) {O : Window}
    {f f' : Fld b.U} (e : b.gauge.localize O f = b.gauge.localize O f') : Alike p O f f' := by
  unfold Alike
  rcases hb with ⟨hb, hU⟩ | rfl
  · have hg : b.gauge = .absolute := by
      rcases hb.1 with h | h
      · exact h.2.2.2
      · exact absurd h.1 hU
    rw [hg] at e
    have e' : restrictField O f = restrictField O f' := e
    rw [e']
    exact fc_refl _ _
  · by_cases hO : (points O).Nonempty
    · have : Fact (points O).Nonempty := ⟨hO⟩
      have hr : 0 < period p.q := Lib.N26_1.period_pos hk
      have e' : (reduceField (period p.q) (restrictField O f)).rep =
        (reduceField (period p.q) (restrictField O f')).rep := e
      have e'' := congrArg (reduceField (period p.q)) e'
      rw [N21_2Fin.reduce_rep hr, N21_2Fin.reduce_rep hr] at e''
      rw [show (sd p.q).r = period p.q from N34_4.flow_r_period hk.1]
      exact N25_2Pin.reduce_eq_iff.1 e''
    · have := N25_2.subsingleton_fld hO
      rw [Subsingleton.elim (restrictField O f) (restrictField O f')]
      exact fc_refl _ _

/-! ### Fields whose line is as it should be -/

variable {p : Seed} {Φ : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {u : ℂ} {U W : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {C : ℚ → Set (ℚ → Option Curve)}

/-- The ray `a` is the line of the field, and `T` is a size which it reaches and which is read from its past. -/
structure Nice (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (Φ : WPField (sd p.q).r → PlaneRay) (φ v : ℝ)
    (u : ℂ) (C : ℚ → Set (ℚ → Option Curve)) (f : Fld U) (a : OffRay) (T : ℝ) : Prop where
  cont : a.continuation p u v f
  gh : Gh hk hG Φ φ (Complex.exp u) f
  rule : StopRule C a T
  pos : 0 < T
  reach : ∃ t : ℝ, 0 ≤ t ∧ a.size t = T

namespace Nice

variable {f f' : Fld U} {a a' : OffRay} {T T' : ℝ}

theorem time (h : Nice hk hG Φ φ v u C f a T) : ∃ t : ℝ, 0 < t ∧ a.size t = T ∧ offTime a T = t := by
  obtain ⟨t, ht, hT⟩ := h.reach
  have ha := arcy_of_cont h.cont
  have h0 : t ≠ 0 := by
    rintro rfl
    rw [N53_1Fin.size_zero ha] at hT
    exact h.pos.ne hT
  exact ⟨t, lt_of_le_of_ne ht h0.symm, hT, by rw [← hT, offTime_size ha ht]⟩

theorem contPos (h : Nice hk hG Φ φ v u C f a T) : Continuous a.pos := Complex.continuous_exp.comp h.cont.1.1

theorem compact (h : Nice hk hG Φ φ v u C f a T) : IsCompact (offSet (offStopped a T)) := by
  rw [offSet_stopped h.cont.1.1]
  exact isCompact_Icc.image h.contPos

theorem nonempty (h : Nice hk hG Φ φ v u C f a T) : (offSet (offStopped a T)).Nonempty := by
  rw [offSet_stopped h.cont.1.1]
  exact (nonempty_Icc.2 (offTime_nonneg a T)).image _

theorem connected (h : Nice hk hG Φ φ v u C f a T) : IsConnected (offSet (offStopped a T)) := by
  rw [offSet_stopped h.cont.1.1]
  exact (isConnected_Icc (offTime_nonneg a T)).image _ h.contPos.continuousOn

theorem sub (h : Nice hk hG Φ φ v u C f a T) : offSet (offStopped a T) ⊆ points U := by
  rw [offSet_stopped h.cont.1.1]
  exact (image_subset_range _ _).trans (h.cont.1.2.2.1.trans sdiff_subset)

theorem two (h : Nice hk hG Φ φ v u C f a T) :
    ∃ w ∈ offSet (offStopped a T), ∃ z ∈ offSet (offStopped a T), z ≠ w := by
  obtain ⟨t, ht, -, e⟩ := h.time
  obtain ⟨d, hd, -, hi⟩ := (arcy_of_cont h.cont).2 t ht
  rw [offSet_stopped h.cont.1.1, e]
  have h1 : max 0 (t - d) < t := max_lt ht (by linarith)
  exact ⟨_, ⟨t, ⟨ht.le, le_rfl⟩, rfl⟩, _, ⟨max 0 (t - d), ⟨le_max_left _ _, h1.le⟩, rfl⟩, fun h2 =>
    h1.ne (hi ⟨le_max_right _ _, by linarith⟩ ⟨by linarith, by linarith⟩ h2)⟩

theorem allowed {b : Background} {f : Fld b.U} (h : Nice hk hG Φ φ v u C f a T) :
    b.allowed (win (points b.U \ offSet (offStopped a T))) := allowed_win h.compact h.connected h.two

theorem wall {b : Background} {f : Fld b.U} (h : Nice hk hG Φ φ v u C f a T) :
    b.wall (win (points b.U \ offSet (offStopped a T))) = offSet (offStopped a T) :=
  wall_win h.compact.isClosed h.sub

theorem stopped_eq (hv : φ * (sd p.q).σ = v) (hW : W ≤ U) (h : Nice hk hG Φ φ v u C f a T)
    (h' : Nice hk hG Φ φ v u C f' a' T') (H : Alike p W f f')
    (hd : Disjoint (offSet (offStopped a T)) (points U \ points W)) : offStopped a' T' = offStopped a T := by
  obtain ⟨t, ht, hT, e⟩ := h.time
  refine (stop_alike hv H hW h.gh h'.gh h.cont h'.cont h.rule h'.rule ht.le hT fun r hr => ?_).2
  have h1 : a.pos r ∈ offSet (offStopped a T) := by
    rw [offSet_stopped h.cont.1.1, e]
    exact ⟨r, hr, rfl⟩
  by_contra h2
  exact Set.disjoint_left.1 hd h1 ⟨h.sub h1, h2⟩

/-- **Two fields which agree on a window see the same line there.** -/
theorem seen_eq (hv : φ * (sd p.q).σ = v) (hW : W ≤ U) (h : Nice hk hG Φ φ v u C f a T)
    (h' : Nice hk hG Φ φ v u C f' a' T') (H : Alike p W f f') :
    seen U W (offStopped a T) = seen U W (offStopped a' T') := by
  by_cases hd : Disjoint (offSet (offStopped a T)) (points U \ points W)
  · rw [stopped_eq hv hW h h' H hd]
  · by_cases hd' : Disjoint (offSet (offStopped a' T')) (points U \ points W)
    · rw [stopped_eq hv hW h' h H.symm hd']
    · unfold seen
      rw [ite_eq_right hd, ite_eq_right hd']

end Nice

/-! ### The stopped line is measurable -/

theorem aemeasurable_stopped {P : Measure (Fld U)} {F : Fld U → OffRay} (hF : Measurable F) {T : Fld U → ℝ}
    (hT : AEMeasurable T P) (hn : ∀ᵐ f ∂P, Arcy (F f) ∧ ∃ t : ℝ, 0 ≤ t ∧ (F f).size t = T f) :
    AEMeasurable (fun f => offStopped (F f) (T f)) P := by
  have hpath : Measurable fun f => pathOf (F f) := measurable_pathOf.comp hF
  have h1 : AEMeasurable (fun f => offTime (F f) (T f)) P := by
    have key : ∀ s : ℝ, NullMeasurableSet {f | offTime (F f) (T f) ≤ s} P := by
      intro s
      have h2 : NullMeasurableSet ({_f : Fld U | 0 ≤ s} ∩ {f | T f ≤ (rayOf (pathOf (F f))).size s}) P :=
        (MeasurableSet.const _).nullMeasurableSet.inter (nullMeasurableSet_le hT
          (measurable_size.comp (hpath.prodMk measurable_const)).aemeasurable)
      refine h2.congr ?_
      filter_upwards [hn] with f hf
      obtain ⟨ha, t, ht, hts⟩ := hf
      refine propext ?_
      show (0 ≤ s ∧ T f ≤ (rayOf (pathOf (F f))).size s) ↔ offTime (F f) (T f) ≤ s
      rw [pathOf_ray ha.1, ← hts, offTime_size ha ht]
      constructor
      · rintro ⟨h0, h1⟩
        by_contra h2
        exact absurd (size_lt ha h0 (not_le.1 h2)) (not_lt.2 h1)
      · intro h1
        refine ⟨ht.trans h1, ?_⟩
        rcases h1.eq_or_lt with h2 | h2
        · rw [h2]
        · exact (size_lt ha ht h2).le
    have h3 : NullMeasurable (fun f => offTime (F f) (T f)) P := by
      have h4 : @Measurable (NullMeasurableSpace (Fld U) P) ℝ _ _ (fun f => offTime (F f) (T f)) :=
        measurable_of_Iic fun s => key s
      exact fun s hs => h4 hs
    exact h3.aemeasurable
  refine (measurable_lifted.comp_aemeasurable (hpath.aemeasurable.prodMk h1)).congr ?_
  filter_upwards [hn] with f hf
  show (rayOf (pathOf (F f))).liftedPart (offTime (F f) (T f)) = _
  rw [pathOf_ray hf.1.1]
  rfl

/-! ### The line in a window is read from the field on this window -/

section Local

variable {b : Background} {F : Fld b.U → OffRay} {T : Fld b.U → ℝ}

/-- What is seen of the line from a window is read from the field on the window. -/
theorem condExp_seen [IsProbabilityMeasure b.law] (hb : offCoreFits b p) (hv : φ * (sd p.q).σ = v)
    (hn : ∀ᵐ f ∂b.law, Nice hk hG Φ φ v u C f (F f) (T f))
    (hH : AEMeasurable (fun f => offStopped (F f) (T f)) b.law) {W : Window} (hW : W ≤ b.U)
    {S : Set (Option Curve)} (hS : MeasurableSet S) :
    let Q := {f | seen b.U W (offStopped (F f) (T f)) ∈ S}
    condExp (readSigma b.law id) b.law (Q.indicator fun _ => (1 : ℝ)) =ᵐ[b.law] Q.indicator (fun _ => (1 : ℝ)) ∧
    condExp (readSigma b.law (b.gauge.localize W ∘ id)) b.law (Q.indicator fun _ => (1 : ℝ)) =ᵐ[b.law]
      Q.indicator (fun _ => (1 : ℝ)) := by
  intro Q
  have hQ : NullMeasurableSet Q b.law := ((measurable_seen b.U W).comp_aemeasurable hH).nullMeasurable hS
  have := LQGMetric.standardBorelSpace_distOn b.U
  have := LQGMetric.standardBorelSpace_distOn W
  constructor
  · refine condExp_read hQ (read_of_fibres measurable_id hn hQ fun x _ y _ e => ?_)
    rw [show x = y from e]
  · refine condExp_read hQ (read_of_fibres
      ((N25_3Fin.measurable_localize (valid_of_core hb hk) hW).comp measurable_id) hn hQ fun x hx y hy e => ?_)
    show seen b.U W (offStopped (F x) (T x)) ∈ S ↔ seen b.U W (offStopped (F y) (T y)) ∈ S
    rw [Nice.seen_eq hv hW hx hy (alike_of_localize hb hk e)]

/-- **The stopped line is contained in the sense of node 25.3.** -/
theorem contained_line [IsProbabilityMeasure b.law] (hb : offCoreFits b p) (hv : φ * (sd p.q).σ = v)
    (hn : ∀ᵐ f ∂b.law, Nice hk hG Φ φ v u C f (F f) (T f))
    (hH : AEMeasurable (fun f => offStopped (F f) (T f)) b.law) :
    Containment b b.law id fun f => win (points b.U \ offSet (offStopped (F f) (T f))) := by
  intro O hO B hB E Y
  have hS : MeasurableSet ((some : Curve → Option Curve) '' {c | win (points b.U \ offSet c) ∈ B}) :=
    measurableSet_someImage (measurable_awayWin b.U hB)
  obtain ⟨h1, h2⟩ := condExp_seen hb hv hn hH hO hS
  have e : (E.indicator fun _ => (1 : ℝ)) =ᵐ[b.law] {f | seen b.U O (offStopped (F f) (T f)) ∈
      (some : Curve → Option Curve) '' {c | win (points b.U \ offSet c) ∈ B}}.indicator fun _ => (1 : ℝ) := by
    refine indicator_ae_eq_of_ae_eq_set ?_
    filter_upwards [hn] with f hf
    refine propext ?_
    show (b.wall (win (points b.U \ offSet (offStopped (F f) (T f)))) ⊆ points O ∧
      win (points b.U \ offSet (offStopped (F f) (T f))) ∈ B) ↔ _
    rw [hf.wall]
    unfold seen
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨_, h4, ?_⟩
      rw [ite_eq_left (Set.disjoint_left.2 fun z hz hz' => hz'.2 (h3 hz))]
    · rintro ⟨c, hc, hce⟩
      by_cases hd : Disjoint (offSet (offStopped (F f) (T f))) (points b.U \ points O)
      · rw [ite_eq_left hd] at hce
        obtain rfl := Option.some.inj hce
        refine ⟨fun z hz => by_contra fun hz' => Set.disjoint_left.1 hd hz ⟨hf.sub hz, hz'⟩, hc⟩
      · rw [ite_eq_right hd] at hce
        exact absurd hce (by simp)
  exact ((condExp_congr_ae e).trans h1).trans ((condExp_congr_ae e).trans h2).symm

/-- **The stopped line is local on every window.** -/
theorem localOn_line [IsProbabilityMeasure b.law] (hb : offCoreFits b p) (hv : φ * (sd p.q).σ = v)
    (hn : ∀ᵐ f ∂b.law, Nice hk hG Φ φ v u C f (F f) (T f))
    (hH : AEMeasurable (fun f => offStopped (F f) (T f)) b.law) {W : Window} (hW : W ≤ b.U)
    {h0 : Fld b.U → Fld b.U} (h0m : Measurable h0) (h0e : id =ᵐ[b.law] h0) :
    N25_1.LocalOn b b.law h0 (fun f => offStopped (F f) (T f))
      (fun f => win (points b.U \ offSet (offStopped (F f) (T f)))) W := by
  set L : Fld b.U → Fld W := b.gauge.localize W with hL
  have hLm : Measurable L := N25_3Fin.measurable_localize (valid_of_core hb hk) hW
  set K := condDistrib h0 (L ∘ h0) b.law with hKe
  have hK : Given b.law (L ∘ h0) h0 K :=
    N21_2.given_condDistrib (hLm.comp h0m).aemeasurable h0m.aemeasurable
  have hDm : Measurable fun f => seen b.U W (hH.mk _ f) := (measurable_seen _ _).comp hH.measurable_mk
  refine ⟨K, inferInstance, hK, fun f g hf hg => ?_⟩
  intro Z_W
  have e : ∀ᵐ x ∂b.law, Z_W x = seen b.U W (hH.mk _ x) := by
    filter_upwards [hn, hH.ae_eq_mk] with x hx hx'
    rw [← hx']
    show (if b.wall (win (points b.U \ offSet (offStopped (F x) (T x)))) ⊆ points W then
      some (offStopped (F x) (T x)) else none) = seen b.U W (offStopped (F x) (T x))
    rw [hx.wall]
    unfold seen
    refine if_congr ⟨fun h => Set.disjoint_left.2 fun z hz hz' => hz'.2 (h hz), fun h z hz => ?_⟩ rfl rfl
    exact by_contra fun hz' => Set.disjoint_left.1 h hz ⟨hx.sub hz, hz'⟩
  have h1 := N25_3.SwapRecord h0m hLm hK hDm (fun S hS => by
    obtain ⟨h2, h3⟩ := condExp_seen hb hv hn hH hW hS
    have e1 : readSigma b.law id = readSigma b.law h0 := N21_1Pair.disk_readSigma_congr h0e
    have e2 : readSigma b.law (L ∘ id) = readSigma b.law (L ∘ h0) :=
      N21_1Pair.disk_readSigma_congr (h0e.mono fun x hx => congrArg L hx)
    rw [e1] at h2
    rw [e2] at h3
    have e3 : (((fun f => seen b.U W (hH.mk _ f)) ⁻¹' S).indicator (1 : Fld b.U → ℝ)) =ᵐ[b.law]
        {f | seen b.U W (offStopped (F f) (T f)) ∈ S}.indicator fun _ => (1 : ℝ) := by
      refine indicator_ae_eq_of_ae_eq_set ?_
      filter_upwards [hH.ae_eq_mk] with x hx
      refine propext ?_
      show seen b.U W (hH.mk _ x) ∈ S ↔ seen b.U W (offStopped (F x) (T x)) ∈ S
      rw [← hx]
    exact ((condExp_congr_ae e3).trans h2).trans ((condExp_congr_ae e3).trans h3).symm) f g hf hg
  calc (∫⁻ x, f (Z_W x) * g (h0 x) ∂b.law)
      = ∫⁻ x, f (seen b.U W (hH.mk _ x)) * g (h0 x) ∂b.law :=
        lintegral_congr_ae (e.mono fun x hx => by simp only [hx])
    _ = ∫⁻ x, f (seen b.U W (hH.mk _ x)) * (∫⁻ t, g t ∂K (L (h0 x))) ∂b.law := h1
    _ = _ := lintegral_congr_ae (e.mono fun x hx => by simp only [hx]; rfl)

end Local

set_option linter.unusedVariables false in
/-- **A2.** The line at a stopping time is measurable and is a local set, together with the record of the line. -/
theorem offStopped_local {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U) {v : ℝ}
    {F : Fld b.U → OffRay} (hF : OffGraph b p u v F)
    {T : Fld b.U → ℝ} (hT : RecordStop b.law (fun f => offPast (F f)) T)
    (hpos : ∀ᵐ f ∂b.law, 0 < T f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F f).size t = T f) :
    let H := fun f => offStopped (F f) (T f)
    let A := fun f => win (points b.U \ offSet (H f))
    AEMeasurable H b.law ∧
    (∀ᵐ f ∂b.law, IsCompact (offSet (H f)) ∧ (offSet (H f)).Nonempty ∧ offSet (H f) ⊆ points b.U ∧
      b.allowed (A f)) ∧
    Containment b b.law id A ∧
    ∃ M : Fld b.U → Fld b.U,
      SplitMean b b.law (readSigma b.law fun f => (H f, b.gauge.pin (M f))) id A M := by
  intro H A
  have hq : flowing p.q := ⟨hp.1, hk⟩
  have hbg : Bgd b p := hb.imp And.left id
  have hval := valid_of_core hb hq
  have := hbg.isProb hp hq
  obtain ⟨hG, ⟨Φ, hΦ⟩, -⟩ := graph28_3 frozen27_5 N28_2Proof.n28_2 hq
  have hv : v / (sd p.q).σ * (sd p.q).σ = v := div_mul_cancel₀ _ (N28_2Fin.σ_ne (good hq) hq.2)
  have hr : ∀ s : ℚ, ∃ C : Set (ℚ → Option Curve), ∀ᵐ f ∂b.law, T f ≤ s ↔ offPast (F f) s ∈ C := by
    intro s
    obtain ⟨B, ⟨C, -, rfl⟩, h⟩ := hT.2 (s : ℝ)
    exact ⟨C, h⟩
  choose C hC using hr
  have hn : ∀ᵐ f ∂b.law, Nice hq hG Φ (v / (sd p.q).σ) v u C f (F f) (T f) := by
    filter_upwards [hF.2, hbg.lift hp hq (ae_gst hq hG hΦ (v / (sd p.q).σ) (Complex.exp u)),
      ae_all_iff.2 hC, hpos] with f h1 h2 h3 h4
    exact ⟨h1.1, fun L hL => (h2 L hL).imp fun g hg => ⟨hg.1.1, hg.2⟩, h3, h4.1, h4.2⟩
  have hH : AEMeasurable H b.law :=
    aemeasurable_stopped hF.1 hT.1 (hn.mono fun f hf => ⟨arcy_of_cont hf.cont, hf.reach⟩)
  refine ⟨hH, hn.mono fun f hf => ⟨hf.compact, hf.nonempty, hf.sub, hf.allowed⟩, contained_line hb hv hn hH, ?_⟩
  obtain ⟨M, -, hM⟩ := N25_1.germMean_of_local hval (plane_of_core hb hq) (P := b.law) (h := id)
    ⟨aemeasurable_id, Measure.map_id⟩ hH (A := A)
    ⟨hH, _, measurable_awayWin b.U, ae_of_all _ fun _ => rfl⟩ (fun f z hz => (interior_subset hz).1)
    (hn.mono fun f hf => N25_3Fin.adm_allowed hval hf.allowed)
    (hn.mono fun f hf => by
      show (b.wall (win (points b.U \ offSet (offStopped (F f) (T f))))).Nonempty
      rw [hf.wall]
      exact hf.nonempty)
    fun W hW _ => localOn_line hb hv hn hH hW (aemeasurable_id.measurable_mk) aemeasurable_id.ae_eq_mk
  exact ⟨M, hM⟩

end IGBlueprint.PrintedP5
