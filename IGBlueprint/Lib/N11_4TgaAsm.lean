import IGBlueprint.Lib.N11_4TgaDefs
import IGBlueprint.Lib.N11_4SqgRef
import IGBlueprint.Lib.N11_4SqiFin
import IGBlueprint.Lib.N11_4Sqj
import IGBlueprint.Lib.N11_4SqkTop
import IGBlueprint.Lib.N11_4SqlRoot
import IGBlueprint.Lib.N11_4SqgRoot
import IGBlueprint.Lib.N11_4SqpWin
import IGBlueprint.Lib.N11_4SqoOri
import IGBlueprint.Lib.N11_4MiddleRoot
import IGBlueprint.Lib.N11_4CardMRestore

/-! # Node 11.4: `TrimGateStmt` from its parts

`Table`: one Borel gate for each side, a function of the finitely many pairs and of the arcs. `gate`: the gates in the picture. `seats_of`: the clauses of `Seats` at one chord. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tga
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
open IGBlueprint.Lib.N11_4Sqg (Pair Arc Lies Setup Ini Faces RefGate RefStep WindowStep lft rgt)

theorem ini_sub {K : Set Curve} {a : Curve} (h : Ini K a) : ∃ c ∈ K, a.trace ⊆ c.trace := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, by obtain ⟨t, ht, rfl⟩ := h; exact trace_part_sub c ⟨le_rfl, zero_le_one⟩ ht⟩

/-! ## The dilation -/

theorem dil_cont (t : ℝ) : Continuous (dilation (Real.exp t)) := N17_2Rev.continuous_dilation (Real.exp_pos _)

theorem dil_val (t : ℝ) {p : Sph} (hp : p ≠ pole) : value (dilation (Real.exp t) p) = ((Real.exp t : ℝ) : ℂ) * value p := by
  rw [← N17_2Chart.pt_value hp]; rfl

/-- The conformal clause after a dilation. -/
theorem conf_dil {g : ℂ → Sph} {δ e : ℝ} (he : e ∈ Ioc (0 : ℝ) 1) (hh : ∀ p ∈ N11_4Scw.inner, g p ∈ half) (t : ℝ)
    (hd : DifferentiableOn ℂ (value ∘ g ∘ N11_4.stretch e) (N11_4Sqo.strp e))
    (hb : δ ≤ ‖deriv (value ∘ g ∘ N11_4.stretch e) rCenter‖ / ‖(value ∘ g ∘ N11_4.stretch e) rCenter‖) :
    DifferentiableOn ℂ (value ∘ (dilation (Real.exp t) ∘ g) ∘ N11_4.stretch e) (N11_4Sqo.strp e) ∧
      δ ≤ ‖deriv (value ∘ (dilation (Real.exp t) ∘ g) ∘ N11_4.stretch e) rCenter‖ / ‖(value ∘ (dilation (Real.exp t) ∘ g) ∘ N11_4.stretch e) rCenter‖ := by
  set c : ℂ := ((Real.exp t : ℝ) : ℂ) with hc
  have c0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have eq : EqOn (value ∘ (dilation (Real.exp t) ∘ g) ∘ N11_4.stretch e) (fun z => c * (value ∘ g ∘ N11_4.stretch e) z) (N11_4Sqo.strp e) :=
    fun z hz => dil_val t (N11_4Sqo.half_fin' (hh _ (N11_4Sqo.st_inner he.1 hz)))
  have so : IsOpen (N11_4Sqo.strp e) := (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have rc : rCenter ∈ N11_4Sqo.strp e := ⟨by simp [rCenter, he.1], by simp [rCenter]; norm_num⟩
  refine ⟨(hd.const_mul c).congr eq, ?_⟩
  rw [(eq.eventuallyEq_of_mem (so.mem_nhds rc)).deriv_eq, eq rc, deriv_const_mul_field, norm_mul, norm_mul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 c0)]
  exact hb

theorem dil_level (t : ℝ) {p : Sph} (hp : p ∈ half) : level (dilation (Real.exp t) p) = level p + t := by
  obtain ⟨z, hz, rfl⟩ := hp
  exact level_dil t (fun h => by rw [h] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz))

theorem meas_dil {α : Type} [MeasurableSpace α] {a : α → ℝ} {f : α → Sph} (ha : Measurable a) (hf : Measurable f) :
    Measurable fun x => dilation (Real.exp (a x)) (f x) := by
  have h : Measurable fun x => (a x, f x) := ha.prodMk hf
  exact continuous_dilation_exp.measurable.comp h

theorem tr_closed (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

/-! ## The gates of the finitely many pairs -/

/-- For each pair and each side: two windows without common points, and the gates. -/
structure Table (n : ℕ) (N C : Fin n → Set Sph) (KA : Set Curve) (KB : Side → Set Curve) (M E : Fin n → Side → Set Sph) (δ R : ℝ)
    (g : Fin n → Side → Curve × Curve → ℂ → Sph) : Prop where
  pair : ∀ i s, Pair (M i s) (E i s)
  subN : ∀ i s, N i ⊆ M i s
  subC : ∀ i s, C i ⊆ E i s
  apart : ∀ i, closure half \ (M i .left ∪ E i .left) ⊆ M i .right ∪ E i .right
  pos : 0 < δ
  one : δ ≤ 1
  lies : ∀ i s, Lies (M i s) (E i s) R
  meas : ∀ i s, Measurable fun p : (Curve × Curve) × ℂ => g i s p.1 p.2
  alt : ∀ i s a b, (∃ δ', RefGate (M i s) (E i s) a b δ' (g i s (a, b))) ∨ ∀ p, g i s (a, b) p = pt 0
  gate : ∀ i s a b, Ini KA a → Ini (KB s) b → Faces (M i s) (E i s) (lft (ori s) a b) (rgt (ori s) a b) →
    RefGate (M i s) (E i s) (lft (ori s) a b) (rgt (ori s) a b) δ (g i s (lft (ori s) a b, rgt (ori s) a b))

theorem table_of (hR : RefStep) (hW : WindowStep) {n : ℕ} {N C : Fin n → Set Sph} {KA : Set Curve} {KB : Side → Set Curve}
    (h : ∀ i s, Setup (N i) (C i) KA (KB s)) : ∃ M E δ R g, Table n N C KA KB M E δ R g := by
  choose M₀ E₀ M₁ E₁ p₀ p₁ n₀ c₀ n₁ c₁ ap using fun i => hW (N i) (C i) (h i .left).pair
  let M : Fin n → Side → Set Sph := fun i s => s.select (M₀ i) (M₁ i)
  let E : Fin n → Side → Set Sph := fun i s => s.select (E₀ i) (E₁ i)
  have hp : ∀ i s, Pair (M i s) (E i s) := fun i s => by cases s; exacts [p₀ i, p₁ i]
  have hn : ∀ i s, N i ⊆ M i s := fun i s => by cases s; exacts [n₀ i, n₁ i]
  have hc : ∀ i s, C i ⊆ E i s := fun i s => by cases s; exacts [c₀ i, c₁ i]
  have S : ∀ i s, Setup (M i s) (E i s) KA (KB s) := fun i s => (h i s).mono (hp i s) (hn i s) (hc i s)
  choose δ g d m r f using fun q : Fin n × Side => hR _ _ _ _ ((S q.1 q.2).swap (ori q.2))
  choose R hr using fun q : Fin n × Side => (S q.1 q.2).lies
  obtain ⟨δ₀, d₀, dl⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q, δ₀ ≤ δ q := by
    rcases isEmpty_or_nonempty (Fin n × Side) with he | he
    · exact ⟨1, one_pos, fun i => he.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min δ
      exact ⟨δ i, d i, hi⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ q, R q ≤ R₀ := by
    obtain ⟨b, hb⟩ := (Set.finite_range R).bddAbove
    exact ⟨b, fun q => hb ⟨q, rfl⟩⟩
  refine ⟨M, E, min δ₀ 1, R₀, fun i s => g (i, s), hp, hn, hc, ap, lt_min d₀ one_pos, min_le_right _ _,
    fun i s p k k' => (hr (i, s) p k k').trans (hR₀ _), fun i s => m (i, s), fun i s a b => (r (i, s) a b).imp (fun h => ⟨_, h⟩) id,
    fun i s a b ha hb F => (f (i, s) _ _ ?_ ?_ F).mono ((min_le_left _ _).trans (dl _))⟩
  · cases s; exacts [hb, ha]
  · cases s; exacts [ha, hb]

/-! ## The gates in the picture -/

/-- The gate `i` in the picture for the key `k` at the height `D`. -/
def pic (J : Junction) (κ : Shape) {n : ℕ} (ix : Curve × (Side → Curve) → Fin n) (g : Fin n → Side → Curve × Curve → ℂ → Sph) (D : ℝ) (k : Key) (i : Fin 2) (p : ℂ) : Sph :=
  dilation (Real.exp (J.e.sign * D)) (g (ix (slim J κ k)) (sd i)
    (lft (ori (sd i)) (arcA J κ k) (arcB J κ k (departSide J.e (sd i))), rgt (ori (sd i)) (arcA J κ k) (arcB J κ k (departSide J.e (sd i)))) p)

theorem arcA_slim (J : Junction) (κ : Shape) (k : Key) : arcA J κ k = tailOf (backN J κ) (movedTo J.e (J.box κ).off (slim J κ k).1) := rfl
theorem arcB_slim (J : Junction) (κ : Shape) (k : Key) (t : Side) : arcB J κ k t = tailOf (backN J κ) ((slim J κ k).2 t) := rfl

theorem pic_slim {J : Junction} {κ : Shape} {n : ℕ} (ix : Curve × (Side → Curve) → Fin n) (g : Fin n → Side → Curve × Curve → ℂ → Sph) (D : ℝ) {k k' : Key}
    (h : slim J κ k = slim J κ k') (i : Fin 2) : pic J κ ix g D k i = pic J κ ix g D k' i := by
  have e1 : arcA J κ k = arcA J κ k' := by rw [arcA_slim, arcA_slim, h]
  have e2 : ∀ t, arcB J κ k t = arcB J κ k' t := fun t => by rw [arcB_slim, arcB_slim, h]
  funext p
  unfold pic
  rw [h, e1, e2]

theorem meas_sel {n : ℕ} {g : Fin n → Side → Curve × Curve → ℂ → Sph} (hg : ∀ i s, Measurable fun p : (Curve × Curve) × ℂ => g i s p.1 p.2) (s : Side) :
    Measurable fun p : Fin n × ((Curve × Curve) × ℂ) => g p.1 s p.2.1 p.2.2 :=
  measurable_from_prod_countable_right fun i => hg i s

theorem pic_meas {J : Junction} {κ : Shape} {n : ℕ} {ix : Curve × (Side → Curve) → Fin n} {g : Fin n → Side → Curve × Curve → ℂ → Sph}
    (hx : Measurable ix) (hg : ∀ i s, Measurable fun p : (Curve × Curve) × ℂ => g i s p.1 p.2) (h1 : Measurable (trimKey J)) (h2 : Measurable (slim J κ))
    (h3 : Measurable (arcA J κ)) (h4 : ∀ t, Measurable fun k => arcB J κ k t) (i : Fin 2) :
    Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => pic J κ ix g p.1.1.1 (trimKey J p.1) i p.2 := by
  have k1 : Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => trimKey J p.1 := h1.comp measurable_fst
  have a1 := h3.comp k1
  have a2 := (h4 (departSide J.e (sd i))).comp k1
  have pr : Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => ((lft (ori (sd i)) (arcA J κ (trimKey J p.1)) (arcB J κ (trimKey J p.1) (departSide J.e (sd i))),
      rgt (ori (sd i)) (arcA J κ (trimKey J p.1)) (arcB J κ (trimKey J p.1) (departSide J.e (sd i)))) : Curve × Curve) := by
    cases ori (sd i)
    · exact a2.prodMk a1
    · exact a1.prodMk a2
  exact meas_dil ((measurable_fst.comp (measurable_fst.comp measurable_fst)).const_mul _)
    ((meas_sel hg (sd i)).comp ((hx.comp (h2.comp k1)).prodMk (pr.prodMk measurable_snd)))

theorem rails_long : withRails ⊆ N11_4Scw.long := fun _ h => ⟨le_of_lt h.1, h.2⟩

theorem pic_cont {J : Junction} {κ : Shape} {n : ℕ} {N C : Fin n → Set Sph} {KA : Set Curve} {KB : Side → Set Curve} {M E : Fin n → Side → Set Sph} {δ R : ℝ}
    {ix : Curve × (Side → Curve) → Fin n} {g : Fin n → Side → Curve × Curve → ℂ → Sph} (T : Table n N C KA KB M E δ R g) (D : ℝ) (k : Key) (i : Fin 2) :
    ContinuousOn (pic J κ ix g D k i) withRails := by
  refine (dil_cont _).comp_continuousOn ?_
  rcases T.alt (ix (slim J κ k)) (sd i) (lft (ori (sd i)) (arcA J κ k) (arcB J κ k (departSide J.e (sd i))))
    (rgt (ori (sd i)) (arcA J κ k) (arcB J κ k (departSide J.e (sd i)))) with ⟨_, _, _, _, _, _, h⟩ | h
  · exact h.cont.mono rails_long
  · exact continuousOn_const.congr fun p _ => h p

theorem gate_in {N C : Set Sph} {a b : Curve} {δ : ℝ} {g : ℂ → Sph} (h : RefGate N C a b δ g) {p : ℂ} (hp : p ∈ N11_4Scw.inner) :
    g p ∈ half ∧ g p ∉ N ∪ C ∧ g p ∉ a.trace ∪ b.trace := by
  obtain ⟨N', C', -, hN, hC, h⟩ := h
  have k := h.inside p hp.1 hp.2
  simp only [N11_4Sqg.cutOf, mem_compl_iff, mem_union, not_or, not_not] at k
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := k
  exact ⟨h1, fun q => q.elim (fun q => h2 (hN q)) fun q => h3 (hC q), fun q => q.elim h4 h5⟩

/-! ## One chord -/

theorem turn_other {e e' : End} (h : e ≠ e') : e.turn (e'.turn (pt 0)) = pole ∧ (e'.turn (pt 0) = pt 0 ∨ e'.turn (pt 0) = pole) := by
  cases e <;> cases e'
  · exact absurd rfl h
  · exact ⟨exch_zero, Or.inr exch_zero⟩
  · exact ⟨exch_zero, Or.inl rfl⟩
  · exact absurd rfl h

theorem dil_zero (c : ℝ) : dilation c (pt 0) = pt 0 := by rw [dil_pt, mul_zero]

theorem dil_end (c : ℝ) {p : Sph} (h : p = pt 0 ∨ p = pole) : dilation c p = p := by
  rcases h with rfl | rfl
  exacts [dil_zero c, rfl]

theorem end_cl {p : Sph} (h : p = pt 0 ∨ p = pole) : p ∈ closure half ∧ p ∉ half := by
  rcases h with rfl | rfl
  · exact ⟨N11_4.zero_mem_closure_half, half_not_zero⟩
  · exact ⟨N4_5.pole_mem_closure_half, half_not_pole⟩

/-- The goal lies beyond all levels. -/
theorem goal_far {J J' : Junction} (h : J.e ≠ J'.e) : J'.e.turn (pt 0) ∈ farC J := by
  obtain ⟨h1, h2⟩ := turn_other h
  refine ⟨(end_cl h2).1, fun k => ?_⟩
  have k : low (-(-(14 * J.L))) (J.e.turn (J'.e.turn (pt 0))) := k
  rw [h1] at k
  exact k.elim (fun k => OnePoint.infty_ne_coe 0 k) fun k => k.1 rfl

/-- The end point lies in the hull. -/
theorem end_back (J : Junction) (κ : Shape) : ∃ p ∈ backN J κ, p ∉ half := by
  have h2 : J.e.turn (pt 0) = pt 0 ∨ J.e.turn (pt 0) = pole := by
    cases J.e
    · exact Or.inl rfl
    · exact Or.inr exch_zero
  have h1 : J.e.turn (J.e.turn (pt 0)) = pt 0 := by
    cases J.e
    · rfl
    · show exchange (exchange (pt 0)) = pt 0
      rw [exch_zero, exch_pole]
  refine ⟨_, subset_closure (Or.inl (Or.inl (Or.inl ⟨(end_cl h2).1, ?_⟩))), (end_cl h2).2⟩
  show low _ (J.e.turn (J.e.turn (pt 0)))
  rw [h1]
  exact Or.inl rfl

theorem flk_union (J : Junction) (x : MidChord) (s : Side) : (⋃ t, (x.c t).trace) = flk J x s ∪ flk J x s.opp := by
  unfold flk departSide
  ext p
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨t, h⟩
    cases s <;> cases t <;> split_ifs <;> first | exact Or.inl h | exact Or.inr h
  · rintro (h | h) <;> exact ⟨_, h⟩

/-- **The clauses of `Seats` at one chord.** -/
theorem seats_of {κ : Shape} (h3 : SiteStep κ) (h4 : OrderStep κ) (h5 : ExitStep κ)
    {J₀ J₁ : Junction} (hE : MidChord.Ends J₀ J₁) (a₀ : J₀.allows κ) (a₁ : J₁.allows κ) {r₀ r₁ : Side → ℝ} (hr₀ : ∀ s, -2 < r₀ s) (hr₁ : ∀ s, -2 < r₁ s)
    {ρ : Side → Sph → ℝ} (hρ : ∀ s, Measurable (ρ s)) {N₀ : ℕ} {B₀ : ℝ} (L₀ : J₀.LabelRoom κ) {x : MidChord} (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (hf : Fits J₀ κ (x.key J₀ J₁ κ).2.1) {N C : Set Sph} {KA : Set Curve} {KB : Side → Set Curve} (S : ∀ t, Setup N C KA (KB t))
    (H : Hull J₀ κ (x.key J₀ J₁ κ).2.1 N C KA KB)
    (hB : ∀ t, dilation (scl J₀ x) '' (arcB J₀ κ (x.key J₀ J₁ κ).2.1 t).trace ⊆ ((trim J₀ J₁ κ x).2.1 t).trace)
    {M E : Side → Set Sph} (hp : ∀ s, Pair (M s) (E s)) (hN : ∀ s, N ⊆ M s) (hC : ∀ s, C ⊆ E s) (ha : closure half \ (M .left ∪ E .left) ⊆ M .right ∪ E .right) :
    Seats x.d (flk J₀ x) x.P.trace (scl J₀ x) (backN J₀ κ) M E (arcA J₀ κ (x.key J₀ J₁ κ).2.1) (fun s => arcB J₀ κ (x.key J₀ J₁ κ).2.1 (departSide J₀.e s)) := by
  have s3 := h3 J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ L₀ x ok hs hf N C KA KB (S .left).pair H
  have s4 := h4 J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ L₀ x ok hs hf N C KA KB (S .left).pair H
  obtain ⟨D, d1, d2, d3, d4, d5⟩ := h5 J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ L₀ x ok hs hf N C KA KB (S .left).pair H
  set k := (x.key J₀ J₁ κ).2.1 with hk
  have U : ∀ s, N ∪ C ⊆ M s ∪ E s := fun s => union_subset_union (hN s) (hC s)
  refine ⟨fun s => ?_, isClosed_closure, H.conn, end_back J₀ κ, fun s => H.back.trans (hN s), H.leaveA, fun s => H.leaveB _, ha⟩
  obtain ⟨o1, o2, o3, o4, o5⟩ := s3 s
  obtain ⟨p, q, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := s4 s
  refine
    { good := ok.good
      region := by rw [← flk_union]; exact ok.region
      chord := ⟨_, (hs _).1, (hs _).2, rfl⟩
      closedY := N11_4Tga.tr_closed _
      closedP := N11_4Tga.tr_closed _
      own := ok.banks s
      opp := ok.banks s.opp
      pos := Real.exp_pos _
      pair := hp s
      arcA := ⟨H.isA.simple, H.isA.sub, hN s H.isA.start, hC s H.isA.finish⟩
      arcB := ⟨(H.isB _).simple, (H.isB _).sub, hN s (H.isB _).start, hC s (H.isB _).finish⟩
      meet := ?_
      railA := o3.trans inter_subset_right
      railB := (hB _).trans (trim_flank_sub J₀ J₁ κ x _)
      offA := fun p hp hn => o1 p hp fun k => hn (U s k)
      offB := fun p hp hn => o2 p hp fun k => hn (U s k)
      cover := o4.trans (image_mono (union_subset_union_left _ (union_subset_union_left _ (U s))))
      goal := ?_
      marks := fun v hv k => o5 v hv (image_mono (sdiff_subset_sdiff_right (U s)) k)
      order := ⟨p, q, q1, q2, q3, q4, q5, q6, q7, q8, fun y hy => image_mono (hN s) (q9 y hy), fun y hy => image_mono (hC s) (q10 y hy)⟩
      far := ⟨D, d1, d2, fun p hp => image_mono (hC s) (d3 p hp), d4, d5⟩ }
  · obtain ⟨c, hc, h1⟩ := ini_sub H.iniA
    obtain ⟨c', hc', h2⟩ := ini_sub (H.iniB (departSide J₀.e s))
    exact ((inter_subset_inter h1 h2).trans ((S _).meet c hc c' hc')).trans (hC s)
  · rw [ok.goal]
    exact ⟨_, hC s (H.far (goal_far hE.other)), dil_end _ (turn_other hE.other).2⟩

/-- **The gates**, from the parts. -/
theorem trimGate_of' (hR : RefStep) (hW : WindowStep) (hF : FaceStep) (hS : ShutStep) {κ : Shape} (h0 : FitsStep κ) (h1 : HullStep κ) (h2 : ArcStep κ)
    (h3 : SiteStep κ) (h4 : OrderStep κ) (h5 : ExitStep κ) (h6 : ReadStep κ) : TrimGateStmt κ := by
  intro J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ L₀ _
  obtain ⟨n, N, C, KA, KB, ix, mx, S, hH⟩ := h1 J₀ hE.ok₀ L₀
  obtain ⟨m1, m2, m3, m4, hA⟩ := h2 J₀ J₁ hE a₀ a₁
  obtain ⟨M, E, δ, R, g, T⟩ := table_of hR hW (KB := fun s => KB (departSide J₀.e s)) fun i s => S i _
  have main : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      Hull J₀ κ (x.key J₀ J₁ κ).2.1 (N (ix (slim J₀ κ (x.key J₀ J₁ κ).2.1))) (C (ix (slim J₀ κ (x.key J₀ J₁ κ).2.1))) KA KB ∧
      Seats x.d (flk J₀ x) x.P.trace (scl J₀ x) (backN J₀ κ) (M (ix (slim J₀ κ (x.key J₀ J₁ κ).2.1))) (E (ix (slim J₀ κ (x.key J₀ J₁ κ).2.1)))
        (arcA J₀ κ (x.key J₀ J₁ κ).2.1) (fun s => arcB J₀ κ (x.key J₀ J₁ κ).2.1 (departSide J₀.e s)) ∧
      ∀ s, RefGate (M (ix (slim J₀ κ (x.key J₀ J₁ κ).2.1)) s) (E (ix (slim J₀ κ (x.key J₀ J₁ κ).2.1)) s)
        (lft (ori s) (arcA J₀ κ (x.key J₀ J₁ κ).2.1) (arcB J₀ κ (x.key J₀ J₁ κ).2.1 (departSide J₀.e s)))
        (rgt (ori s) (arcA J₀ κ (x.key J₀ J₁ κ).2.1) (arcB J₀ κ (x.key J₀ J₁ κ).2.1 (departSide J₀.e s))) δ
        (g (ix (slim J₀ κ (x.key J₀ J₁ κ).2.1)) s (lft (ori s) (arcA J₀ κ (x.key J₀ J₁ κ).2.1) (arcB J₀ κ (x.key J₀ J₁ κ).2.1 (departSide J₀.e s)),
          rgt (ori s) (arcA J₀ κ (x.key J₀ J₁ κ).2.1) (arcB J₀ κ (x.key J₀ J₁ κ).2.1 (departSide J₀.e s)))) := by
    intro x ok hs
    have hf := h0 J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ x ok hs
    have H := hH _ hf
    have Q := seats_of h3 h4 h5 hE a₀ a₁ hr₀ hr₁ hρ L₀ ok hs hf (S _) H (hA r₀ r₁ ρ N₀ B₀ x ok hs).2 (T.pair _) (T.subN _) (T.subC _) (T.apart _)
    exact ⟨H, Q, fun s => T.gate _ s _ _ H.iniA (H.iniB _) (hF _ _ _ _ _ _ _ _ _ _ (Q.seat s))⟩
  refine ⟨fun k i => pic J₀ κ ix g k.1.1 k.2.1 i, fun z i => pic J₀ κ ix g z.1.1 (trimKey J₀ z) i, pic_meas mx T.meas m1 m2 m3 m4,
    ⟨univ, MeasurableSet.univ, fun _ _ _ => mem_univ _, fun z _ i => pic_cont T _ _ i⟩, ⟨δ, T.pos, T.one, ?_⟩, ⟨R, ?_⟩, fun x ok hs => ?_⟩
  · rintro _ ⟨x, ok, hs, rfl⟩ i
    have G := (main x ok hs).2.2 (sd i)
    have hi := fun p hp => (gate_in G (p := p) hp).1
    obtain ⟨_, _, _, _, _, G⟩ := G
    obtain ⟨e, he, k1, k2⟩ := G.conf
    rw [min_eq_left T.one] at he
    exact ⟨e, he, conf_dil ⟨T.pos.trans_le he.1, he.2⟩ hi _ k1 k2⟩
  · rintro _ ⟨x, ok, hs, rfl⟩ i
    have rc : rCenter ∈ N11_4Scw.inner := ⟨⟨by simp [rCenter], by simp [rCenter]; norm_num⟩, by simp [rCenter]; norm_num⟩
    obtain ⟨k1, k2, -⟩ := gate_in ((main x ok hs).2.2 (sd i)) rc
    left
    have h := T.lies _ (sd i) _ (subset_closure k1) k2
    have e := dil_level (J₀.e.sign * x.D₀) k1
    show |level (dilation (Real.exp (J₀.e.sign * x.D₀)) _) - J₀.e.sign * x.D₀| ≤ R
    rw [e, add_sub_cancel_right]
    exact h
  · obtain ⟨H, Q, G⟩ := main x ok hs
    obtain ⟨e1, e2⟩ := hA r₀ r₁ ρ N₀ B₀ x ok hs
    have hf := h0 J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ x ok hs
    refine h6 J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ L₀ x ok hs _ _ KA KB (S _ .left).pair H _ _ _ (T.subC _)
      (h3 J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ L₀ x ok hs hf _ _ KA KB (S _ .left).pair H .left).2.2.1 e2 (fun i p _ => ?_)
      (hS _ _ _ _ _ _ _ _ _ _ _ Q T.pos G)
    exact congrFun (pic_slim ix g x.D₀ e1 i) p

theorem trimGate_of (hF : FaceStep) (hS : ShutStep) {κ : Shape} (h0 : FitsStep κ) (h1 : HullStep κ) (h2 : ArcStep κ)
    (h3 : SiteStep κ) (h4 : OrderStep κ) (h5 : ExitStep κ) (h6 : ReadStep κ) : TrimGateStmt κ :=
  trimGate_of' (N11_4Sqg.refStep_of N11_4Sqi.chartStep N11_4Sqj.coverStep N11_4Sqk.roomStep N11_4Sql.pickStep) N11_4Sqp.windowStep hF hS h0 h1 h2 h3 h4 h5 h6

end IGBlueprint.Lib.N11_4Tga
