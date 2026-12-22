import IGBlueprint.LensFields
import IGBlueprint.Lib.N34_3_RayRead
import IGBlueprint.Lib.N34_3_Gap
import IGBlueprint.Lib.N34_3_SepTools
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N27_1TurnShift
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N4_7Dim

/-! Node 34.3, card 04: one measurable reader for all turns of a sampled ray,
the measurable events "the second line lies in the closed gap of the first" and
"the two physical lines are disjoint", and the exhaustion of the second line by
its transit through the lens. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- One measurable reader serving every turn. -/
theorem exists_reader_all {p : Seed} (hp : p.good) (hq : p.q < 4) (hav : avoid p.q ≤ p.ρ) :
    ∃ G : Set Ray, ∃ Λ : ℚ → Ray → ℂ, MeasurableSet G ∧ (∀ q, Measurable (Λ q)) ∧
      (∀ a ∈ G, NiceRay a ∧ ∀ q : ℚ, Λ q a = Ray.logPath ⊤ a q) ∧
      ∀ᵐ e ∂p.rayLaw, ∀ i : ℤ, (e.addIndex i).sequence ∈ G := by
  choose Gi Λi hGm hΛm hG hae using fun i : ℤ => exists_reader hp hq hav i
  set G : Set Ray := ⋃ i, Gi i with hGd
  have hGmeas : MeasurableSet G := MeasurableSet.iUnion hGm
  set en := Denumerable.eqv ℤ
  set P : ℕ → Ray → Prop := fun n a => a ∈ Gi (en.symm n) ∨ a ∉ G with hP
  have hex : ∀ a, ∃ n, P n a := fun a => by
    by_cases ha : a ∈ G
    · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
      exact ⟨en i, Or.inl (by simpa using hi)⟩
    · exact ⟨0, Or.inr ha⟩
  refine ⟨G, fun q a => Λi (en.symm (Nat.find (hex a))) q a, hGmeas, fun q => ?_,
    fun a ha => ?_, ?_⟩
  · exact Measurable.find (f := fun n a => Λi (en.symm n) q a) (p := P)
      (fun n => hΛm _ q) (fun n => (hGm _).union hGmeas.compl) hex
  · have h := (Nat.find_spec (hex a)).resolve_right (not_not_intro ha)
    exact ⟨(hG _ a h).1, (hG _ a h).2⟩
  · filter_upwards [ae_all_iff.2 hae] with e he i
    exact mem_iUnion.2 ⟨i, he i⟩

/-- A property of the unmarked ray holds for the sampled ray of a plane sample. -/
theorem ae_sample {p : Seed} (hp : p.good) {P : Measure Ω} {z : ℂ} {θ : ℝ} {h : Ω → PlaneField}
    {γ : Ω → Ray} (hs : RaySample (.plane p.r) p P z θ h γ) {Q : PlaneRay → Prop}
    (hQ : ∀ᵐ e ∂p.rayLaw, Q e) :
    ∀ᵐ x ∂P, ∃ e : PlaneRay, Q e ∧ ∃ i : ℤ, γ x = (e.addIndex i).sequence := by
  obtain ⟨-, -, hs⟩ := hs
  dsimp only at hs
  rw [if_pos (show (Background.plane p.r).U = ⊤ from rfl)] at hs
  replace hs : ∃ e : Ω → PlaneRay,
      HasLawOn P (fun x => (e x, reduceField p.r (moveField ⊤ z (θ*p.σ) (h x)))) (entrance p) ∧
      ∀ᵐ x ∂P, ∃ i : ℤ, ((e x).addIndex i).aligned p (moveField ⊤ z (θ*p.σ) (h x)) ∧
        γ x = ((e x).addIndex i).sequence := hs
  obtain ⟨e, hlaw, hae⟩ := hs
  have hm : AEMeasurable e P := measurable_fst.comp_aemeasurable hlaw.1
  have hmap : P.map e = p.rayLaw := by
    have h1 := AEMeasurable.map_map_of_aemeasurable (measurable_fst.aemeasurable) hlaw.1
    rw [hlaw.2, N24_5.map_fst_entrance hp] at h1
    exact h1.symm
  rw [← hmap] at hQ
  filter_upwards [ae_of_ae_map hm hQ, hae] with x hx ⟨i, _, hi⟩
  exact ⟨e x, hx, i, hi⟩

/-- The stored curve is the exponential of the log path of its stage code. -/
theorem eta_eq_exp {e : PlaneRay} (hc : Continuous e.η) {a : Ray} (ha : NiceRay a) (i : ℤ)
    (he : a = (e.addIndex i).sequence) (s : ℝ) :
    e.η s = Complex.exp (Ray.logPath ⊤ a s) := by
  obtain ⟨hf, -, -, hinj, -, hbig, -⟩ := ha
  obtain ⟨n, hn⟩ := hbig (s+2)
  set τ := e.exitTime (exhauster ⊤ n) with hτ
  have hstage : ∀ q : ℚ, (a n).η q = e.η (min τ q) := fun q => by
    rw [he]; rfl
  have hτs : s + 1 ≤ τ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨q1, h1, h2⟩ := exists_rat_btwn (show s+1 < s+2 by linarith)
    obtain ⟨q2, h3, h4⟩ := exists_rat_btwn h2
    have e1 := hn q1 h2.le
    have e2 := hn q2 h4.le
    rw [hstage, min_eq_left (hcon.le.trans h1.le)] at e1
    rw [hstage, min_eq_left (hcon.le.trans (h1.le.trans h3.le))] at e2
    have := hinj (e1.symm.trans e2)
    exact absurd this (ne_of_lt h3)
  have heq : EqOn e.η (fun t => Complex.exp (Ray.logPath ⊤ a t))
      (Iio (s+1) ∩ range ((↑) : ℚ → ℝ)) := by
    rintro t ⟨ht, q, rfl⟩
    have ht' : (q:ℝ) < s+1 := ht
    have := hn q (by linarith)
    rwa [hstage, min_eq_right (ht'.le.trans hτs)] at this
  have hcl := heq.closure hc (Complex.continuous_exp.comp hf)
  exact hcl (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
    (show s ∈ Iio (s+1) from mem_Iio.2 (by linarith)))

/-- A line whose position is a turned copy of a nice log path is proper. -/
theorem properLine_of {a : Passage} {y : Ray} (hy : NiceRay y) (j : ℤ)
    (h : ∀ t, a.pos t = deck j (Ray.logPath ⊤ y t)) : ProperLine a := by
  obtain ⟨hf, hbot, htop, hinj, -, -, -⟩ := hy
  have e : a.pos = fun t => deck j (Ray.logPath ⊤ y t) := funext h
  refine ⟨?_, fun s t hst => ?_, ?_, ?_⟩
  · rw [e]; exact hf.add continuous_const
  · rw [h, h] at hst
    have h' : Ray.logPath ⊤ y s = Ray.logPath ⊤ y t := by
      unfold deck at hst; exact add_right_cancel hst
    exact hinj (by simp only [h'])
  · refine hbot.congr fun t => ?_
    rw [h]; simp [deck]
  · refine htop.congr fun t => ?_
    rw [h]; simp [deck]

theorem exp_deck (j : ℤ) (w : ℂ) : Complex.exp (deck j w) = Complex.exp w := by
  have : Complex.exp ((fullTurn:ℂ) * j * Complex.I) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨j, by unfold fullTurn; push_cast; ring⟩
  unfold deck
  rw [Complex.exp_add, this, mul_one]

theorem deck_zero (w : ℂ) : deck 0 w = w := by simp [deck]

section Events

variable {G : Set Ray} {Λ : ℚ → Ray → ℂ}

/-- The second line lies in the closed gap of the first, read at rationals. -/
def closeSet (Λ : ℚ → Ray → ℂ) : Set (Ray × Ray) :=
  {t | ∀ q : ℚ, ∀ n : ℕ, ∃ w : ℚ × ℚ, ‖ratPt w - Λ q t.2‖ < 1/((n:ℝ)+1) ∧
    Escapes (fun r => Λ r t.1) 1 w ∧
    Escapes (fun r => Λ r t.1 + (fullTurn:ℂ) * Complex.I) (-1) w}

theorem measurableSet_closeSet (hΛ : ∀ q, Measurable (Λ q)) : MeasurableSet (closeSet Λ) := by
  unfold closeSet
  simp only [setOf_forall, setOf_exists, setOf_and]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun w => ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_lt ((measurable_const.sub ((hΛ q).comp measurable_snd)).norm)
      measurable_const
  · exact measurableSet_escapes (Λ := fun r (t : Ray × Ray) => Λ r t.1)
      (fun r => (hΛ r).comp measurable_fst) 1 w
  · exact measurableSet_escapes
      (Λ := fun r (t : Ray × Ray) => Λ r t.1 + (fullTurn:ℂ) * Complex.I)
      (fun r => ((hΛ r).comp measurable_fst).add measurable_const) (-1) w

/-- The two physical lines are apart on every compact stretch. -/
def apartSet (Λ : ℚ → Ray → ℂ) : Set (Ray × Ray) :=
  {t | ∀ N : ℕ, ∃ m : ℕ, ∀ q r : ℚ, |(q:ℝ)| ≤ N → |(r:ℝ)| ≤ N →
    1/((m:ℝ)+1) ≤ ‖Complex.exp (Λ q t.1) - Complex.exp (Λ r t.2)‖}

theorem measurableSet_apartSet (hΛ : ∀ q, Measurable (Λ q)) : MeasurableSet (apartSet Λ) := by
  unfold apartSet
  simp only [setOf_forall, setOf_exists]
  refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun r =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  refine measurableSet_le measurable_const (Measurable.norm (Measurable.sub ?_ ?_))
  · exact Complex.measurable_exp.comp ((hΛ q).comp measurable_fst)
  · exact Complex.measurable_exp.comp ((hΛ r).comp measurable_snd)

/-- The gap between a line and its first turn. -/
def gapOf (p : Seed) (θ : ℝ) (a : Ray) : Set ℂ :=
  (sheets p θ a 0).gapRegion (sheets p θ a 1)

theorem sheets_pos (p : Seed) (θ : ℝ) (a : Ray) (j : ℤ) (t : ℝ) :
    (sheets p θ a j).pos t = deck j (Ray.logPath ⊤ a t) := rfl

theorem properPath_of {a : Ray} (ha : NiceRay a) : ProperPath (Ray.logPath ⊤ a) :=
  ⟨ha.1, ha.2.1, ha.2.2.1⟩

theorem mem_gapOf_iff {p : Seed} {θ : ℝ} {a : Ray} (ha : NiceRay a)
    (hΛ : ∀ q : ℚ, Λ q a = Ray.logPath ⊤ a q) (w : ℚ × ℚ) :
    ratPt w ∈ gapOf p θ a ↔ Escapes (fun r => Λ r a) 1 w ∧
      Escapes (fun r => Λ r a + (fullTurn:ℂ) * Complex.I) (-1) w := by
  have h0 : range (sheets p θ a 0).pos = range (Ray.logPath ⊤ a) := by
    congr 1; funext t; rw [sheets_pos, deck_zero]
  have h1 : range (sheets p θ a 1).pos =
      range (fun t => Ray.logPath ⊤ a t + (fullTurn:ℂ) * Complex.I) := by
    congr 1; funext t; rw [sheets_pos]; simp [deck]
  have hf := properPath_of ha
  rw [escapes_above (Λ := fun r => Λ r a) hf hΛ w,
    escapes_below (Λ := fun r => Λ r a + (fullTurn:ℂ) * Complex.I)
      (hf.add ((fullTurn:ℂ) * Complex.I)) (fun q => by simp only [hΛ]) w]
  unfold gapOf Passage.gapRegion Passage.above Passage.below
  rw [mem_inter_iff, mem_setOf_eq, mem_setOf_eq, h0, h1]

theorem isOpen_gapOf {p : Seed} {θ : ℝ} {a : Ray} (ha : NiceRay a) : IsOpen (gapOf p θ a) := by
  have h0 : ProperLine (sheets p θ a 0) := properLine_of ha 0 fun t => rfl
  have h1 : ProperLine (sheets p θ a 1) := properLine_of ha 1 fun t => rfl
  have hc : ∀ b : Passage, ProperLine b → IsClosed (range b.pos) := fun b hb =>
    ProperPath.isClosed_range ⟨hb.cont, hb.bot, hb.top⟩
  exact (isOpen_above (hc _ h0)).inter (isOpen_below (hc _ h1))

theorem closeSet_iff {p : Seed} {θ : ℝ} {a b : Ray} (ha : NiceRay a) (hb : NiceRay b)
    (hΛa : ∀ q : ℚ, Λ q a = Ray.logPath ⊤ a q) (hΛb : ∀ q : ℚ, Λ q b = Ray.logPath ⊤ b q) :
    (a, b) ∈ closeSet Λ ↔ ∀ t, Ray.logPath ⊤ b t ∈ closure (gapOf p θ a) := by
  constructor
  · intro h t
    have hq : ∀ q : ℚ, Ray.logPath ⊤ b q ∈ closure (gapOf p θ a) := fun q => by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨w, hw, he⟩ := h q n
      refine ⟨ratPt w, (mem_gapOf_iff ha hΛa w).2 he, ?_⟩
      rw [dist_comm, dist_eq_norm, ← hΛb]
      exact hw.trans hn
    have hcl : IsClosed (Ray.logPath ⊤ b ⁻¹' closure (gapOf p θ a)) :=
      isClosed_closure.preimage hb.1
    have : closure (range ((↑) : ℚ → ℝ)) ⊆ Ray.logPath ⊤ b ⁻¹' closure (gapOf p θ a) :=
      hcl.closure_subset_iff.2 (range_subset_iff.2 hq)
    exact this (Rat.denseRange_cast t)
  · intro h q n
    have hε : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    have hcl := h q
    have hmem : Ray.logPath ⊤ b q ∈ closure (gapOf p θ a) := hcl
    have hopen : IsOpen (gapOf p θ a ∩ Metric.ball (Ray.logPath ⊤ b q) (1/((n:ℝ)+1))) :=
      (isOpen_gapOf ha).inter Metric.isOpen_ball
    obtain ⟨u, hu1, hu2⟩ := Metric.mem_closure_iff.1 hmem _ hε
    have hne : (gapOf p θ a ∩ Metric.ball (Ray.logPath ⊤ b q) (1/((n:ℝ)+1))).Nonempty :=
      ⟨u, hu1, by rw [Metric.mem_ball, dist_comm]; exact hu2⟩
    have hdense : DenseRange ratPt := by
      have : DenseRange (fun w : ℚ × ℚ => Complex.equivRealProdCLM.symm
          (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) w)) :=
        (Complex.equivRealProdCLM.symm.surjective.denseRange).comp
          (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
          Complex.equivRealProdCLM.symm.continuous
      have e : ratPt = fun w : ℚ × ℚ => Complex.equivRealProdCLM.symm
          (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) w) := by
        funext w
        apply Complex.ext <;> simp [ratPt, Complex.equivRealProdCLM_symm_apply]
      rw [e]; exact this
    obtain ⟨w, hw⟩ := hdense.exists_mem_open hopen hne
    refine ⟨w, ?_, (mem_gapOf_iff ha hΛa w).1 hw.1⟩
    have := hw.2
    rwa [Metric.mem_ball, dist_eq_norm, ← hΛb] at this

theorem disjoint_of_apartSet {a b : Ray} (ha : NiceRay a) (hb : NiceRay b)
    (hΛa : ∀ q : ℚ, Λ q a = Ray.logPath ⊤ a q) (hΛb : ∀ q : ℚ, Λ q b = Ray.logPath ⊤ b q)
    (h : (a, b) ∈ apartSet Λ) (s t : ℝ) :
    Complex.exp (Ray.logPath ⊤ a s) ≠ Complex.exp (Ray.logPath ⊤ b t) := by
  intro hst
  set f := fun u => Complex.exp (Ray.logPath ⊤ a u) with hf
  set g := fun u => Complex.exp (Ray.logPath ⊤ b u) with hg
  have hfc : Continuous f := Complex.continuous_exp.comp ha.1
  have hgc : Continuous g := Complex.continuous_exp.comp hb.1
  obtain ⟨N, hN⟩ := exists_nat_gt (max |s| |t| + 1)
  obtain ⟨m, hm⟩ := h N
  have hε : (0:ℝ) < 1/((m:ℝ)+1)/2 := by positivity
  have near : ∀ (f : ℝ → ℂ), Continuous f → ∀ s : ℝ, |s| < N →
      ∃ q : ℚ, |(q:ℝ)| ≤ N ∧ ‖f q - f s‖ < 1/((m:ℝ)+1)/2 := by
    intro f hf s hs
    have hopen : IsOpen {u : ℝ | ‖f u - f s‖ < 1/((m:ℝ)+1)/2 ∧ |u| < N} :=
      (isOpen_lt ((hf.sub continuous_const).norm) continuous_const).inter
        (isOpen_lt continuous_abs continuous_const)
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen
      ⟨s, by rw [sub_self, norm_zero]; exact hε, hs⟩
    exact ⟨q, hq.2.le, hq.1⟩
  have hsN : |s| < N := lt_of_le_of_lt (le_max_left _ _) (by linarith)
  have htN : |t| < N := lt_of_le_of_lt (le_max_right _ _) (by linarith)
  obtain ⟨q, hq, hq'⟩ := near f hfc s hsN
  obtain ⟨r, hr, hr'⟩ := near g hgc t htN
  have h1 := hm q r hq hr
  rw [hΛa, hΛb] at h1
  have h2 : ‖f q - g r‖ < 1/((m:ℝ)+1) := by
    have hfg : f s = g t := hst
    have : f q - g r = (f q - f s) - (g r - g t) := by rw [hfg]; ring
    rw [this]
    exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
  exact absurd h1 (not_le.2 h2)

theorem mem_apartSet_of {a b : Ray} (ha : NiceRay a) (hb : NiceRay b)
    (hΛa : ∀ q : ℚ, Λ q a = Ray.logPath ⊤ a q) (hΛb : ∀ q : ℚ, Λ q b = Ray.logPath ⊤ b q)
    (h : ∀ s t : ℝ, Complex.exp (Ray.logPath ⊤ a s) ≠ Complex.exp (Ray.logPath ⊤ b t)) :
    (a, b) ∈ apartSet Λ := by
  intro N
  set F : ℝ × ℝ → ℝ := fun u => ‖Complex.exp (Ray.logPath ⊤ a u.1) -
    Complex.exp (Ray.logPath ⊤ b u.2)‖ with hF
  have hFc : Continuous F :=
    (((Complex.continuous_exp.comp ha.1).comp continuous_fst).sub
      ((Complex.continuous_exp.comp hb.1).comp continuous_snd)).norm
  have hK : IsCompact (Icc (-(N:ℝ)) N ×ˢ Icc (-(N:ℝ)) N) := isCompact_Icc.prod isCompact_Icc
  have h0 : (0:ℝ) ∈ Icc (-(N:ℝ)) N :=
    ⟨neg_nonpos.2 (Nat.cast_nonneg _), Nat.cast_nonneg _⟩
  have hne : (Icc (-(N:ℝ)) N ×ˢ Icc (-(N:ℝ)) N).Nonempty := ⟨(0,0), h0, h0⟩
  obtain ⟨u, -, hu⟩ := hK.exists_isMinOn hne hFc.continuousOn
  have hpos : 0 < F u := norm_pos_iff.2 (sub_ne_zero.2 (h u.1 u.2))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
  refine ⟨m, fun q r hq hr => ?_⟩
  rw [hΛa, hΛb]
  have : ((q:ℝ), (r:ℝ)) ∈ Icc (-(N:ℝ)) N ×ˢ Icc (-(N:ℝ)) N := ⟨abs_le.1 hq, abs_le.1 hr⟩
  exact hm.le.trans (hu this)

end Events

/-- A line in the closed gap whose transit is a chord inside the half plane
stays strictly inside the gap. -/
theorem transit_exhausts (j : Lens) (a0 a1 b : Passage) (ha0 : ProperLine a0)
    (ha1 : ProperLine a1) (hb : ProperLine b) (hd : Disjoint (range a0.pos) (range a1.pos))
    (hinc : j.incident a0 a1) (hG : points j.dom = a0.gapRegion a1)
    (hcl : ∀ t, b.pos t ∈ closure (a0.gapRegion a1))
    (hstart : (j.traversal b.packedLine).start = pt 0)
    (hfin : (j.traversal b.packedLine).finish = pole)
    (hopen : (j.traversal b.packedLine).openTrace ⊆ half) :
    ∀ t, b.pos t ∈ a0.gapRegion a1 := by
  intro t
  obtain ⟨hv, -, hw⟩ := hinc
  obtain ⟨he, hx⟩ := entry_exit ha0 ha1 hd hv hw
  obtain ⟨-, hmaps, hcont, hbij, -⟩ := hv
  set q := b.packedLine with hqd
  set g := InverseOn j.chart (closure half) with hgd
  have hroom : j.room = packed '' a0.gapRegion a1 := by unfold Lens.room; rw [hG]
  have hKc : IsCompact (closure half) := isClosed_closure.isCompact
  have hg : ∀ y ∈ closure j.room, g y ∈ closure half ∧ j.chart (g y) = y := fun y hy => by
    obtain ⟨x, hx1, hx2⟩ := hbij.surjOn hy
    exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = y) ⟨x, hx1, hx2⟩
  have hgc : ContinuousOn g (closure j.room) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨j.chart '' (C ∩ closure half), ?_, ?_⟩
    · exact ((hKc.inter_left hC).image_of_continuousOn (hcont.mono inter_subset_right)).isClosed
    · ext y
      constructor
      · rintro ⟨hy, hyr⟩
        exact ⟨⟨g y, ⟨hy, (hg y hyr).1⟩, (hg y hyr).2⟩, hyr⟩
      · rintro ⟨⟨x, ⟨hxC, hxH⟩, rfl⟩, hyr⟩
        refine ⟨?_, hyr⟩
        have h1 := hg _ hyr
        have : g (j.chart x) = x := hbij.injOn h1.1 hxH h1.2
        show g (j.chart x) ∈ C
        rwa [this]
  have he0 : j.chart (pt 0) = pt (-1) := he
  have he1 : j.chart pole = pt 1 := hx
  have hmem : ∀ u, packed (b.pos u) ∈ closure j.room := fun u => by
    rw [hroom]
    exact image_closure_subset_closure_image continuous_packed ⟨_, hcl u, rfl⟩
  have htr : q.trace ⊆ closure j.room := by
    refine (packedLine_trace hb).trans ?_
    rintro y (hy | ⟨u, ⟨s, rfl⟩, rfl⟩)
    · rcases hy with rfl | rfl
      · rw [← he0]; exact hbij.mapsTo zero_mem_closure_half
      · rw [← he1]; exact hbij.mapsTo pole_mem_closure_half
    · exact hmem s
  have hrun : MapsTo q.run unitInterval (closure j.room) := fun u hu =>
    htr (mem_image_of_mem _ hu)
  have hrc : ContinuousOn (fun u => g (q.run u)) unitInterval :=
    hgc.comp (N1_2.continuousOn_run q) hrun
  set r : RawCurve := ⟨fun u => g (q.run u), hrc.restrict⟩ with hr
  have htrav : j.traversal q = Curve.ofRaw r := by
    have hbet : q.between j.entry j.exit = q := by
      have hs : q.start = pt (-1) := packedLine_start hb
      have hf : q.finish = pt 1 := packedLine_finish hb
      rw [he, hx, ← hs, ← hf]
      exact between_ends (packedLine_simple hb)
    unfold Lens.traversal
    rw [hbet]
    exact N17_2Chart.ofFun_eq fun u => rfl
  have hq : packed (b.pos t) ∈ q.trace := by
    have : packed (b.pos t) ∈ q.openTrace := by
      rw [hqd, packedLine_openTrace hb]
      exact ⟨_, ⟨t, rfl⟩, rfl⟩
    exact image_mono Ioo_subset_Icc_self this
  obtain ⟨u, hu, hut⟩ := hq
  set w := g (packed (b.pos t)) with hwd
  have hwt : w ∈ (j.traversal q).trace := by
    rw [htrav, N4_7Dim.trace_ofRaw]
    exact ⟨⟨u, hu⟩, by show g (q.run u) = w; rw [hut]⟩
  have hwc := hg _ (hmem t)
  rw [← hwd] at hwc
  have hw0 : w ≠ pt 0 := fun h => by
    have := hwc.2
    rw [h, he0] at this
    exact packed_ne_pt (b.pos t) (s := -1) (by norm_num) (by simpa using this.symm)
  have hw1 : w ≠ pole := fun h => by
    have := hwc.2
    rw [h, he1] at this
    exact packed_ne_pt (b.pos t) (s := 1) (by norm_num) (by simpa using this.symm)
  have hwo : w ∈ (j.traversal q).openTrace := by
    obtain ⟨v, hv, hvw⟩ := hwt
    rcases eq_or_lt_of_le hv.1 with h0 | h0
    · exact absurd (hvw.symm.trans (by rw [← h0]; exact hstart)) hw0
    rcases eq_or_lt_of_le hv.2 with h1 | h1
    · exact absurd (hvw.symm.trans (by rw [h1]; exact hfin)) hw1
    exact ⟨v, ⟨h0, h1⟩, hvw⟩
  have := hmaps (hopen hwo)
  rw [hwc.2, hG] at this
  obtain ⟨v, hv, hvt⟩ := this
  rwa [packed_injective hvt] at hv

end IGBlueprint.Lib.N34_3
