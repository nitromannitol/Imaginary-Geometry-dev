import IGBlueprint.Lib.N27_1FinRdE
import IGBlueprint.Lib.N27_1FinOut

/-!
# Node 27.1: the first clause

`lands_null`: the landing event is null-measurable for every finite almost standard law which charges
only fine rays. `wallTrial`: the first clause of node 27.1.
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N22_1Fin (StdAe Good)

local notation "V₀" => around hWin Complex.I

theorem rat_le {W : Set ℝ} (hW : IsOpen W) {f : ℝ → ℝ} (hf : ContinuousOn f W) {a : ℝ}
    (h : ∀ q : ℚ, (q : ℝ) ∈ W → f q ≤ a) : ∀ t ∈ W, f t ≤ a := by
  intro t ht
  by_contra h1
  have h2 : IsOpen (W ∩ f ⁻¹' Ioi a) := hf.isOpen_inter_preimage hW isOpen_Ioi
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open h2 ⟨t, ht, not_le.1 h1⟩
  exact absurd (h q hq.1) (not_le.2 hq.2)

/-! ### Null-measurable predicates -/

section NM

variable {X : Type} [MeasurableSpace X]

/-- The predicate is measurable for the completed law. -/
def NM (Q : Measure X) (q : X → Prop) : Prop := NullMeasurableSet {x | q x} Q

variable {Q : Measure X}

theorem NM.of {q : X → Prop} (h : Measurable q) : NM Q q := (measurableSet_setOf.2 h).nullMeasurableSet

theorem NM.and {q r : X → Prop} (h : NM Q q) (h' : NM Q r) : NM Q fun x => q x ∧ r x :=
  NullMeasurableSet.inter h h'

theorem NM.ex {ι : Type} [Countable ι] {q : ι → X → Prop} (h : ∀ i, NM Q (q i)) : NM Q fun x => ∃ i, q i x := by
  have h1 := NullMeasurableSet.iUnion h
  unfold NM
  convert h1 using 1
  ext x; simp

theorem NM.all {ι : Type} [Countable ι] {q : ι → X → Prop} (h : ∀ i, NM Q (q i)) : NM Q fun x => ∀ i, q i x := by
  have h1 := NullMeasurableSet.iInter h
  unfold NM
  convert h1 using 1
  ext x; simp

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [IsFiniteMeasure Q]

theorem NM.allB (hQ : StdAe Q) {q : X → Y → Prop} (h : Measurable fun y : X × Y => q y.1 y.2) :
    NM Q fun x => ∀ y, q x y := forall_null hQ (R := {y | q y.1 y.2}) (measurableSet_setOf.2 h)

theorem NM.exB (hQ : StdAe Q) {q : X → Y → Prop} (h : Measurable fun y : X × Y => q y.1 y.2) :
    NM Q fun x => ∃ y, q x y := proj_null hQ (R := {y | q y.1 y.2}) (measurableSet_setOf.2 h)

theorem meas_lt {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x < g x :=
  measurableSet_setOf.1 (measurableSet_lt hf hg)

theorem meas_le {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x ≤ g x :=
  measurableSet_setOf.1 (measurableSet_le hf hg)

theorem meas_abs {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => |f x - g x| :=
  (hf.sub hg).norm

theorem meas_eqC {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x = g x :=
  measurableSet_setOf.1 (measurableSet_eq_fun hf hg)

end NM

/-- The measurable form of the landing event. -/
def LandsB (k : ℝ) (e : Side) (J : Set ℝ) (o ε : ℝ) (L : Set (Ray × ℝ)) (p P : Ray × ℝ → ℂ)
    (A : Ray × ℝ × ℝ → ℝ) (xx : Ray → ℝ) (γ : Ray) : Prop :=
  (∀ t : ℝ, (γ, t) ∈ L → ‖p (γ, t)‖ < 2) ∧
  (∃ q : ℚ, (γ, (q : ℝ)) ∈ L ∧
    ∀ y : ℝ × ℝ, (γ, y.1) ∈ L → (q : ℝ) < y.1 → y.2 < y.1 → ¬ p (γ, y.2) = p (γ, y.1)) ∧
  (xx γ ∈ J ∧ |xx γ| < 2) ∧
  (∀ n : ℕ, ∃ c : ℚ, (γ, (c : ℝ)) ∈ L ∧
    ∀ t : ℝ, (γ, t) ∈ L → (c : ℝ) < t → ‖p (γ, t) - xx γ‖ ≤ 1 / (n + 1)) ∧
  (∃ c : ℚ, (γ, (c : ℝ)) ∈ L ∧ ∀ y : ℝ × ℝ, (γ, y.1) ∈ L → (γ, y.2) ∈ L → (c : ℝ) < y.1 → (c : ℝ) < y.2 →
    ‖P (γ, y.1) - P (γ, y.2)‖ < ε) ∧
  ∃ j : ℤ, 0 = o + j * period k + e.select (-lam k) (lam k - period k) - e.sign * lam k ∧
    ∃ c : ℚ, (γ, (c : ℝ)) ∈ L ∧ ∀ u : ℝ, (γ, u) ∈ L → (c : ℝ) < u → 0 < (p (γ, u)).im ∧
      ∀ n : ℕ, ∃ d : ℚ, (γ, (d : ℝ)) ∈ L ∧ ∀ t : ℚ, (γ, (t : ℝ)) ∈ L → (d : ℝ) < t → u < t →
        |A (γ, u, t) - (((xx γ : ℂ) - p (γ, u)).arg + j * fullTurn)| ≤ 1 / (n + 1)

theorem landsB_null {Q : Measure Ray} [IsFiniteMeasure Q] (hQ : StdAe Q) (k : ℝ) (e : Side) {J : Set ℝ}
    (hJ : MeasurableSet J) (o ε : ℝ) {L : Set (Ray × ℝ)} (hL : MeasurableSet L) {p P : Ray × ℝ → ℂ}
    (hp : Measurable p) (hP : Measurable P) {A : Ray × ℝ × ℝ → ℝ} (hA : Measurable A) {xx : Ray → ℝ}
    (hx : Measurable xx) : NM Q (LandsB k e J o ε L p P A xx) := by
  have hLm : ∀ {Y : Type} [MeasurableSpace Y] {f : Ray × Y → ℝ}, Measurable f →
      Measurable fun y : Ray × Y => (y.1, f y) ∈ L := fun hf =>
    measurableSet_setOf.1 ((measurable_fst.prodMk hf) hL)
  have hL0 : ∀ q : ℝ, NM Q fun γ : Ray => (γ, q) ∈ L := fun q =>
    NM.of (measurableSet_setOf.1 ((measurable_id.prodMk measurable_const) hL))
  have hpm : ∀ {Y : Type} [MeasurableSpace Y] {f : Ray × Y → ℝ}, Measurable f →
      Measurable fun y : Ray × Y => p (y.1, f y) := fun hf => hp.comp (measurable_fst.prodMk hf)
  have hPm : ∀ {Y : Type} [MeasurableSpace Y] {f : Ray × Y → ℝ}, Measurable f →
      Measurable fun y : Ray × Y => P (y.1, f y) := fun hf => hP.comp (measurable_fst.prodMk hf)
  have hx' : ∀ {Y : Type} [MeasurableSpace Y], Measurable fun y : Ray × Y => ((xx y.1 : ℝ) : ℂ) := fun {_} _ =>
    Complex.measurable_ofReal.comp (hx.comp measurable_fst)
  refine NM.and ?_ (NM.and ?_ (NM.and ?_ (NM.and ?_ (NM.and ?_ ?_))))
  · exact NM.allB hQ ((hLm measurable_snd).imp (meas_lt (hpm measurable_snd).norm measurable_const))
  · refine NM.ex fun q => (hL0 q).and (NM.allB hQ ?_)
    exact (hLm measurable_snd.fst).imp (Measurable.imp (meas_lt measurable_const measurable_snd.fst)
      (Measurable.imp (meas_lt measurable_snd.snd measurable_snd.fst)
        (Measurable.not (meas_eqC (hpm measurable_snd.snd) (hpm measurable_snd.fst)))))
  · exact ((hx hJ).inter (measurableSet_lt hx.norm measurable_const)).nullMeasurableSet
  · refine NM.all fun n => NM.ex fun c => (hL0 c).and (NM.allB hQ ?_)
    exact (hLm measurable_snd).imp (Measurable.imp (meas_lt measurable_const measurable_snd)
      (meas_le ((hpm measurable_snd).sub hx').norm measurable_const))
  · refine NM.ex fun c => (hL0 c).and (NM.allB hQ ?_)
    exact (hLm measurable_snd.fst).imp ((hLm measurable_snd.snd).imp (Measurable.imp
      (meas_lt measurable_const measurable_snd.fst) (Measurable.imp
        (meas_lt measurable_const measurable_snd.snd)
          (meas_lt ((hPm measurable_snd.fst).sub (hPm measurable_snd.snd)).norm measurable_const))))
  · refine NM.ex fun j => NM.and (NM.of measurable_const) (NM.ex fun c => (hL0 c).and (NM.allB hQ ?_))
    refine (hLm measurable_snd).imp (Measurable.imp (meas_lt measurable_const measurable_snd)
      (Measurable.and (meas_lt measurable_const (Complex.measurable_im.comp (hpm measurable_snd)))
      (Measurable.forall fun n => Measurable.exists fun d => Measurable.and (hLm measurable_const)
      (Measurable.forall fun t => Measurable.imp (hLm measurable_const) (Measurable.imp
        measurable_const (Measurable.imp (meas_lt measurable_snd measurable_const) (meas_le ?_ measurable_const)))))))
    refine meas_abs ?_ ?_
    · exact hA.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    · exact (Complex.measurable_arg.comp (hx'.sub (hpm measurable_snd))).add_const _

/-- The landing event is null-measurable. -/
theorem lands_null {Q : Measure Ray} [IsFiniteMeasure Q] (hQ : StdAe Q) (hn : ∀ᵐ γ ∂Q, Nice V₀ γ)
    (k : ℝ) (e : Side) {J : Set ℝ} (hJ : MeasurableSet J) : NullMeasurableSet {γ | Lands k e J γ} Q := by
  obtain ⟨L, p, A, hF⟩ := exists_fam hWin Complex.I k 0
  obtain ⟨P, hP, hPe⟩ := exists_path_read V₀
  obtain ⟨ε, hε, hdd⟩ := exp_slope_near
  let xx : Ray → ℝ := fun γ => (limUnder atTop fun n => p (γ, tm V₀ n γ)).re
  have hxm : Measurable xx := Complex.measurable_re.comp
    (lim_meas fun n => hF.mp.comp (measurable_id.prodMk (measurable_tm V₀ n)))
  let o : ℝ := -0 * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r
  refine (landsB_null hQ k e hJ o ε hF.mL hF.mp hP hF.mA hxm).congr ?_
  filter_upwards [hn] with γ h
  have hv0 : ∀ t, (deck 0 ∘ Ray.logPath V₀ γ) t = Ray.logPath V₀ γ t := fun t => by simp [deck]
  set b := Passage.ray hWin Complex.I γ k 0 with hb
  have hw := h.fine.walks
  have hI : ∀ t, (γ, t) ∈ L ↔ t ∈ b.I := hF.eL γ h
  have hp : ∀ t ∈ b.I, p (γ, t) = b.pos t := hF.ep γ h
  have hA := hF.eA γ h
  have ho : IsOpen b.I := N28_2Fin.isOpen_alive hw
  have hl : ∀ t ∈ b.I, Iic t ⊆ b.I := fun t ht => low_alive ht
  have hne : b.I.Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  have hlate : ∀ {q : ℝ → Prop}, (∀ᶠ t in late b.I, q t) ↔ ∃ c : ℚ, (c : ℝ) ∈ b.I ∧ ∀ t ∈ b.I, (c : ℝ) < t → q t :=
    late_iff ho hl hne
  have hNB : (late b.I).NeBot := by
    refine ⟨fun h0 => ?_⟩
    have h1 : ∀ᶠ t in late b.I, False := by rw [h0]; exact eventually_bot
    obtain ⟨c, hc, h2⟩ := hlate.1 h1
    obtain ⟨u, hu, h3⟩ := exists_Ico_subset_of_mem_nhds (ho.mem_nhds hc) ⟨(c : ℝ) + 1, by linarith⟩
    exact h2 (((c : ℝ) + u) / 2) (h3 ⟨by linarith, by linarith⟩) (by linarith)
  refine propext ((lands_iff h.fine).trans ?_).symm
  have hpos : ∀ t ∈ b.I, b.pos t = posAt V₀ γ t + Complex.I := fun t ht => h.fine.pos_eq ht
  constructor
  · rintro ⟨h1, ⟨s, hs, h2⟩, x, hx, hx2, j, ⟨h3, h4⟩, h5⟩
    have hxx : xx γ = x := by
      have h6 : Tendsto (fun n => p (γ, tm V₀ n γ)) atTop (𝓝 (x : ℂ)) := by
        refine (h3.comp (late_tm h)).congr fun n => ?_
        show b.pos (Ray.endTime V₀ γ n) = p (γ, tm V₀ n γ)
        rw [tm_eq h, hp _ (N25_6Fin.endTime_alive n)]
      show (limUnder atTop fun n => p (γ, tm V₀ n γ)).re = x
      rw [h6.limUnder_eq, Complex.ofReal_re]
    refine ⟨fun t ht => ?_, ?_, ?_, fun n => ?_, ?_, j, h5, ?_⟩
    · rw [hp t ((hI t).1 ht)]; exact h1 t ((hI t).1 ht)
    · obtain ⟨c, hc, h6⟩ := hlate.1 (mem_of_superset (N25_6Fin.late_mem hs) fun t ht => ht.2 : ∀ᶠ t in late b.I, s < t)
      refine ⟨c, (hI _).2 hc, fun y hy h7 h8 => ?_⟩
      have h9 := (hI _).1 hy
      rw [hp _ h9, hp _ (hl _ h9 h8.le)]
      exact h2 _ h9 (h6 _ h9 h7) _ h8
    · rw [hxx]; exact ⟨hx, hx2⟩
    · obtain ⟨c, hc, h6⟩ := hlate.1 (h3.eventually (closedBall_mem_nhds (x : ℂ) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
      refine ⟨c, (hI _).2 hc, fun t ht hct => ?_⟩
      have h7 := (hI _).1 ht
      rw [hp t h7, hxx, ← dist_eq_norm]
      exact h6 t h7 hct
    · have h6 : Tendsto (posAt V₀ γ) (late (Alive V₀ γ)) (𝓝 ((x : ℂ) - Complex.I)) := by
        refine (h3.sub_const Complex.I).congr' ?_
        exact mem_of_superset (N25_6Fin.late_mem hne.some_mem) fun t ht => by
          show b.pos t - Complex.I = posAt V₀ γ t
          rw [hpos t ht.1, add_sub_cancel_right]
      have h7 : (x : ℂ) - Complex.I ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this
      obtain ⟨c₀, hc₀, h8⟩ := log_cauchy h h7 h6 hε
      obtain ⟨c, hc, h9⟩ := hlate.1 (mem_of_superset (N25_6Fin.late_mem hc₀) fun t ht => ht.2 : ∀ᶠ t in late b.I, c₀ < t)
      refine ⟨c, (hI _).2 hc, fun y hy hy' h10 h11 => ?_⟩
      have hy := (hI _).1 hy
      have hy' := (hI _).1 hy'
      rw [hPe γ h _ hy, hPe γ h _ hy', ← hv0, ← hv0]
      exact h8 _ hy _ hy' (h9 _ hy h10) (h9 _ hy' h11)
    · obtain ⟨c, hc, h6⟩ := hlate.1 h4
      refine ⟨c, (hI _).2 hc, fun u hu hcu => ?_⟩
      have hu := (hI _).1 hu
      obtain ⟨h7, h8⟩ := h6 u hu hcu
      rw [hp u hu, hxx]
      refine ⟨h7, fun n => ?_⟩
      obtain ⟨d, hd, h9⟩ := hlate.1 (h8.eventually (closedBall_mem_nhds _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
      refine ⟨d, (hI _).2 hd, fun t ht hdt hut => ?_⟩
      have ht := (hI _).1 ht
      rw [hA t ht u hut, ← Real.dist_eq]
      exact h9 t ht hdt
  · rintro ⟨h1, ⟨q, hq, h2⟩, ⟨hx, hx2⟩, h3, ⟨c, hc, h4⟩, j, h5, d, hd, h6⟩
    refine ⟨fun t ht => ?_, ⟨q, (hI _).1 hq, fun t ht hqt u hut => ?_⟩, xx γ, hx, hx2, j, ⟨?_, ?_⟩, h5⟩
    · rw [← hp t ht]; exact h1 t ((hI t).2 ht)
    · rw [← hp t ht, ← hp u (hl t ht hut.le)]
      exact h2 (t, u) ((hI t).2 ht) hqt hut
    · refine Metric.tendsto_nhds.2 fun r hr => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      obtain ⟨c', hc', h7⟩ := h3 n
      refine hlate.2 ⟨c', (hI _).1 hc', fun t ht hct => ?_⟩
      rw [dist_eq_norm, ← hp t ht]
      exact (h7 t ((hI t).2 ht) hct).trans_lt hn
    · refine (hlate.2 ⟨c, (hI _).1 hc, fun u hu hcu => hcu⟩ : ∀ᶠ u in late b.I, (c : ℝ) < u).mp
        (hlate.2 ⟨d, (hI _).1 hd, fun u hu hdu hcu => ?_⟩)
      obtain ⟨h7, h8⟩ := h6 u ((hI u).2 hu) hdu
      rw [hp u hu] at h7 h8
      refine ⟨h7, Metric.tendsto_nhds.2 fun r hr => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      obtain ⟨c', hc', h9⟩ := h8 n
      have hW : IsOpen (b.I ∩ Ioi (max u c')) := ho.inter isOpen_Ioi
      have hcont := ray_arg_cont (θ := 0) (k := k) hdd h hu (W := b.I ∩ Ioi (max u c'))
        (fun t ht => ⟨ht.1, lt_of_le_of_lt (le_max_left u (c' : ℝ)) ht.2⟩) (fun t ht => by
          have h10 : u < t := (le_max_left _ _).trans_lt ht.2
          have := h4 (t, u) ((hI t).2 ht.1) ((hI u).2 hu) (hcu.trans h10) hcu
          rwa [hPe γ h _ ht.1, hPe γ h _ hu, ← hv0, ← hv0] at this)
      have h11 := rat_le hW (f := fun t => |b.arg u t - (((xx γ : ℂ) - b.pos u).arg + j * fullTurn)|)
        (hcont.sub continuousOn_const).abs (a := 1 / ((n : ℝ) + 1)) (fun q hq => by
          have h12 : u < q := (le_max_left _ _).trans_lt hq.2
          have h13 := h9 q ((hI _).2 hq.1) ((le_max_right _ _).trans_lt hq.2) h12
          rwa [hA _ hq.1 u h12] at h13)
      refine hlate.2 ?_
      have h14 : ∀ᶠ t in late b.I, max u c' < t := by
        rcases max_choice u (c' : ℝ) with h15 | h15 <;> rw [h15]
        · exact mem_of_superset (N25_6Fin.late_mem hu) fun t ht => ht.2
        · exact mem_of_superset (N25_6Fin.late_mem ((hI _).1 hc')) fun t ht => ht.2
      obtain ⟨c'', hc'', h16⟩ := hlate.1 h14
      refine ⟨c'', hc'', fun t ht hct => ?_⟩
      rw [Real.dist_eq]
      exact (h11 t ⟨ht, h16 t ht hct⟩).trans_lt hn

theorem stdAe_nice {Q : Measure Ray} (h : ∀ᵐ γ ∂Q, ∀ n, γ n ∈ Good) : StdAe Q :=
  ⟨RayStd, inferInstance, inferInstance, encR, decR, measurable_encR, measurable_decR,
    h.mono fun _ hx => decR_encR hx⟩

/-- **The first clause of node 27.1**: a first landing of zero height difference. -/
theorem wallTrial {k : ℝ} (hk : flowing k) (e : Side) {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    WallTrial k e J := by
  obtain ⟨n₀, hn₀⟩ := exists_level₀
  obtain ⟨hprob, -, hfine, -⟩ := rec_law (μ := e.sign * lam k) hk hn₀
  set P := maximal (.flow k 0 0) V₀ (fun _ => e.sign * lam k) with hP
  have hfst : Measurable (Prod.fst : MaxPair V₀ → Ray) := measurable_fst
  have hms : MeasurableSet {γ : Ray | ∀ n, γ n ∈ Good} := by
    rw [show {γ : Ray | ∀ n, γ n ∈ Good} = ⋂ n, (fun γ : Ray => γ n) ⁻¹' Good by ext; simp]
    exact MeasurableSet.iInter fun n => (measurable_pi_apply n) N22_1Fin.measurableSet_good
  have hstd : StdAe (P.map Prod.fst) :=
    stdAe_nice ((ae_map_iff hfst.aemeasurable hms).2 (hfine.mono fun x hx => hx.2))
  have hn : ∀ᵐ γ ∂P.map Prod.fst, Nice V₀ γ :=
    N22_1Fin.ae_map_of_ae' hfst (N26_1Fin.stdAe_max (hfine.mono fun x hx => hx.2)) hstd
      (hfine.mono fun x hx => ⟨hx.1, hx.2⟩)
  have hA := lands_null hstd hn k e hJ.measurableSet
  obtain ⟨B, hBA, hB, hBe⟩ := hA.exists_measurable_subset_ae_eq
  refine ⟨Prod.fst ⁻¹' B, hfst hB, fun x hx => hBA hx, ?_⟩
  rw [← Measure.map_apply hfst hB, measure_congr hBe, Measure.map_apply₀ hfst.aemeasurable hA]
  exact pos_iff_ne_zero.2 (lands_not_null hk e hJ h0)

end IGBlueprint.Lib.N27_1Fin
