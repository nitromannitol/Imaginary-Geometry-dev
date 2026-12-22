import IGBlueprint.Lib.N30_1FinRule
import IGBlueprint.Lib.N30_1RecordedFlattening
import IGBlueprint.Lib.N30_1ClockSwitch

/-!
# Node 30.1: contacts of simple arcs read from paths with the pair rule

`contact_overlap`: the times at which one simple arc runs along another one form an open set with finitely many boundary
points. `contact_flat`: off finitely many points the arc has, at every contact, a chart in which the other arc is the real
axis and in which it does not switch between the two sides. `goalContact` is the statement for all pairs of a family.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin

/-- An order connected set of reals has at most two boundary points. -/
theorem contact_frontier_finite {S : Set ℝ} (hS : S.OrdConnected) : (frontier S).Finite := by
  have h1 : frontier S ⊆ {p | IsGLB S p} ∪ {p | IsLUB S p} := by
    intro p hp
    have hc : p ∈ closure S := frontier_subset_closure hp
    by_contra! hn
    obtain ⟨h2, h3⟩ := not_or.1 hn
    have ha : ∃ a ∈ S, a < p := by
      by_contra! h
      exact h2 (isGLB_of_mem_closure (fun a ha => h a ha) hc)
    have hb : ∃ b ∈ S, p < b := by
      by_contra! h
      exact h3 (isLUB_of_mem_closure (fun a ha => h a ha) hc)
    obtain ⟨a, haS, hap⟩ := ha
    obtain ⟨b, hbS, hpb⟩ := hb
    exact hp.2 (interior_mono (Ioo_subset_Icc_self.trans (hS.out haS hbS))
      (by rw [interior_Ioo]; exact ⟨hap, hpb⟩))
  refine Finite.subset (Finite.union ?_ ?_) h1
  · exact Subsingleton.finite fun p hp q hq => IsGLB.unique hp hq
  · exact Subsingleton.finite fun p hp q hq => IsLUB.unique hp hq

/-- A simple arc `w` on the unit interval, constant outside, read from the path `x` by the clock `g`. -/
structure ArcOf (w x : ℝ → ℂ) (g : ℝ → ℝ) : Prop where
  cont : Continuous w
  inj : InjOn w (Icc 0 1)
  low : ∀ t < 0, w t = w 0
  high : ∀ t > 1, w t = w 1
  clock : ContinuousOn g (Ioo 0 1)
  mono : StrictMonoOn g (Ioo 0 1)
  read : ∀ r ∈ Ioo (0 : ℝ) 1, w r = x (g r)

namespace ArcOf

variable {w v x y : ℝ → ℂ} {g h : ℝ → ℝ}

/-- The clock takes all values between two of its values. -/
theorem onto (A : ArcOf w x g) {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hs : s ∈ Icc (g a) (g b)) :
    ∃ r ∈ Icc a b, g r = s :=
  intermediate_value_Icc hab (A.clock.mono fun _ hr => ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩) hs

theorem clock_at (A : ArcOf w x g) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : ContinuousAt g r :=
  A.clock.continuousAt (isOpen_Ioo.mem_nhds hr)

theorem image_nhds (A : ArcOf w x g) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : g '' Ioo 0 1 ∈ 𝓝 (g r) := by
  have ha : r / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩
  have hb : (r + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine mem_of_superset (Icc_mem_nhds (A.mono ha hr (by linarith [hr.1])) (A.mono hr hb (by linarith [hr.2])))
    fun s hs => ?_
  obtain ⟨q, hq, he⟩ := A.onto ha.1 (by linarith [hr.1]) hb.2 hs
  exact ⟨q, ⟨ha.1.trans_le hq.1, hq.2.trans_lt hb.2⟩, he⟩

/-- The path is injective on the times of a compact piece of the arc. -/
theorem inj_path (A : ArcOf w x g) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    InjOn x (Icc (g a) (g b)) := by
  intro s hs t ht he
  obtain ⟨p, hp, rfl⟩ := A.onto ha hab hb hs
  obtain ⟨q, hq, rfl⟩ := A.onto ha hab hb ht
  have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hp.1, hp.2.trans_lt hb⟩
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hq.1, hq.2.trans_lt hb⟩
  rw [← A.read p hp', ← A.read q hq'] at he
  rw [A.inj (Ioo_subset_Icc_self hp') (Ioo_subset_Icc_self hq') he]

/-- The times at which `w` runs along `v` in the same direction. -/
def runs (x y : ℝ → ℂ) (g h : ℝ → ℝ) : Set ℝ :=
  Ioo 0 1 ∩ g ⁻¹' {s | ∃ t ∈ h '' Ioo 0 1, Germ x y s t}

theorem runs_ordConnected (A : ArcOf w x g) (B : ArcOf v y h) (hp : PairRule x y) :
    (runs x y g h).OrdConnected := by
  have hJ : (h '' Ioo 0 1).OrdConnected := (isPreconnected_Ioo.image h B.clock).ordConnected
  refine ⟨fun a ha b hb c hc => ?_⟩
  have hc1 : c ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩
  exact ⟨hc1, (hp.conv _ hJ).out ha.2 hb.2
    ⟨A.mono.monotoneOn ha.1 hc1 hc.1, A.mono.monotoneOn hc1 hb.1 hc.2⟩⟩

theorem runs_subset (A : ArcOf w x g) (B : ArcOf v y h) :
    runs x y g h ⊆ interior (w ⁻¹' (v '' Icc 0 1)) := by
  rintro τ ⟨hτ, _, ⟨ρ, hρ, rfl⟩, ε, hε, σ, hσ, hF⟩
  rw [mem_interior_iff_mem_nhds]
  have hI : Icc (g τ - ε) (g τ + ε) ∈ 𝓝 (g τ) := Icc_mem_nhds (by linarith) (by linarith)
  have hσc : ContinuousAt σ (g τ) := hF.cont.continuousAt hI
  have hσg : Tendsto (fun r => σ (g r)) (𝓝 τ) (𝓝 (h ρ)) := by
    have := hσc.tendsto.comp (A.clock_at hτ).tendsto
    rwa [hσ] at this
  filter_upwards [isOpen_Ioo.mem_nhds hτ, (A.clock_at hτ).tendsto hI, hσg (B.image_nhds hρ)] with r hr h1 h2
  obtain ⟨q, hq, he⟩ := h2
  refine ⟨q, Ioo_subset_Icc_self hq, ?_⟩
  rw [B.read q hq, he, A.read r hr]
  exact hF.pos _ h1

/-- **Every common piece contains a time of a common run.** -/
theorem exists_run (A : ArcOf w x g) (B : ArcOf v y h) (hp : PairRule x y) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1) (hin : ∀ r ∈ Icc a b, w r ∈ v '' Icc 0 1) (h0 : ∀ r ∈ Icc a b, w r ≠ v 0)
    (h1 : ∀ r ∈ Icc a b, w r ≠ v 1) : ∃ r ∈ Icc a b, r ∈ runs x y g h := by
  have hI : ∀ r ∈ Icc a b, r ∈ Ioo (0 : ℝ) 1 := fun r hr => ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩
  set P := Icc (0 : ℝ) 1 ∩ v ⁻¹' (w '' Icc a b) with hP
  have hPc : IsCompact P :=
    isCompact_Icc.inter_right ((isCompact_Icc.image A.cont).isClosed.preimage B.cont)
  have hPi : ∀ ρ ∈ P, ρ ∈ Ioo (0 : ℝ) 1 := by
    rintro ρ ⟨hρ, r, hr, he⟩
    refine ⟨lt_of_le_of_ne hρ.1 ?_, lt_of_le_of_ne hρ.2 ?_⟩
    · rintro rfl; exact h0 r hr he
    · rintro rfl; exact h1 r hr he
  have hPn : P.Nonempty := by
    obtain ⟨ρ, hρ, he⟩ := hin a (left_mem_Icc.2 hab.le)
    exact ⟨ρ, hρ, a, left_mem_Icc.2 hab.le, he.symm⟩
  obtain ⟨p, hpP, hpm⟩ := hPc.exists_isLeast hPn
  obtain ⟨q, hqP, hqm⟩ := hPc.exists_isGreatest hPn
  have hp1 := hPi p hpP
  have hq1 := hPi q hqP
  have hpq : p ≤ q := hpm hqP
  set q' := (q + 1) / 2 with hq'
  have hqq : q < q' := by rw [hq']; linarith [hq1.2]
  have hq1' : q' ∈ Ioo (0 : ℝ) 1 := ⟨by rw [hq']; linarith [hq1.1], by rw [hq']; linarith [hq1.2]⟩
  have hsub : x '' Icc (g a) (g b) ⊆ y '' Icc (h p) (h q') := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨r, hr, rfl⟩ := A.onto ha hab.le hb hs
    obtain ⟨ρ, hρ, he⟩ := hin r hr
    have hρP : ρ ∈ P := ⟨hρ, r, hr, he.symm⟩
    refine ⟨h ρ, ⟨B.mono.monotoneOn hp1 (hPi ρ hρP) (hpm hρP),
      B.mono.monotoneOn (hPi ρ hρP) hq1' ((hqm hρP).trans hqq.le)⟩, ?_⟩
    rw [← B.read ρ (hPi ρ hρP), he, A.read r (hI r hr)]
  obtain ⟨s, hs, t, ht, hst⟩ := hp.run (g a) (g b) (h p) (h q')
    (A.mono (hI a (left_mem_Icc.2 hab.le)) (hI b (right_mem_Icc.2 hab.le)) hab)
    (B.mono hp1 hq1' (hpq.trans_lt hqq)) hsub (B.inj_path hp1.1 (hpq.trans hqq.le) hq1'.2)
  obtain ⟨r, hr, rfl⟩ := A.onto ha hab.le hb hs
  obtain ⟨ρ, hρ, rfl⟩ := B.onto hp1.1 (hpq.trans hqq.le) hq1'.2 ht
  exact ⟨r, hr, hI r hr, _, ⟨ρ, ⟨hp1.1.trans_le hρ.1, hρ.2.trans_lt hq1'.2⟩, rfl⟩, hst⟩

/-- The overlap is covered by the closure of the runs. -/
theorem overlap_subset (A : ArcOf w x g) (B : ArcOf v y h) (hp : PairRule x y) :
    interior (w ⁻¹' (v '' Icc 0 1)) ∩ Ioo 0 1 ⊆ closure (runs x y g h) := by
  rintro p ⟨hpW, hp1⟩
  rw [mem_closure_iff]
  intro O hO hpO
  let Q (z : ℂ) : Set ℝ := {r | r ∈ Icc (0 : ℝ) 1 ∧ w r = z}
  have hQ : ∀ z, (Q z).Finite := fun z =>
    Subsingleton.finite fun r hr s hs => A.inj hr.1 hs.1 (hr.2.trans hs.2.symm)
  let U := O ∩ (interior (w ⁻¹' (v '' Icc 0 1)) ∩ Ioo 0 1)
  have hU : IsOpen U := hO.inter (isOpen_interior.inter isOpen_Ioo)
  have hinf : (U ∩ (Q (v 0) ∪ Q (v 1))ᶜ).Nonempty :=
    ((infinite_of_mem_nhds p (hU.mem_nhds ⟨hpO, hpW, hp1⟩)).sdiff ((hQ _).union (hQ _))).nonempty
  obtain ⟨q, hq⟩ := hinf
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hU.inter ((hQ (v 0)).union (hQ (v 1))).isClosed.isOpen_compl) q hq
  have hI : ∀ r ∈ Icc (q - ε / 2) (q + ε / 2), r ∈ U ∩ (Q (v 0) ∪ Q (v 1))ᶜ := fun r hr => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2])
  have hab : q - ε / 2 < q + ε / 2 := by linarith
  obtain ⟨r, hr, hrG⟩ := A.exists_run B hp (hI _ (left_mem_Icc.2 hab.le)).1.2.2.1 hab
    (hI _ (right_mem_Icc.2 hab.le)).1.2.2.2 (fun r hr => interior_subset (s := w ⁻¹' (v '' Icc 0 1)) (hI r hr).1.2.1)
    (fun r hr he => (hI r hr).2 (Or.inl ⟨Ioo_subset_Icc_self (hI r hr).1.2.2, he⟩))
    (fun r hr he => (hI r hr).2 (Or.inr ⟨Ioo_subset_Icc_self (hI r hr).1.2.2, he⟩))
  exact ⟨r, (hI r hr).1.1, hrG⟩

/-- A path which is constant on an open set has no boundary point of a preimage there. -/
theorem no_frontier {T : Set ℂ} {S : Set ℝ} (hS : IsOpen S) {z : ℂ} (hc : ∀ t ∈ S, w t = z) {p : ℝ} (hp : p ∈ S) :
    p ∉ frontier (interior (w ⁻¹' T)) := by
  intro h
  obtain ⟨q, hqS, hqW⟩ := mem_closure_iff.1 (frontier_subset_closure h) S hS hp
  have hz : z ∈ T := by
    rw [← hc q hqS]; exact interior_subset (s := w ⁻¹' T) hqW
  have h1 : S ⊆ interior (w ⁻¹' T) := interior_maximal (fun t ht => by
    show w t ∈ T
    rw [hc t ht]; exact hz) hS
  rw [isOpen_interior.frontier_eq] at h
  exact h.2 (h1 hp)

/-- **The overlap of two arcs has finitely many boundary points.** -/
theorem overlap_finite (A : ArcOf w x g) (B : ArcOf v y h) (hp : PairRule x y) :
    (frontier (interior (w ⁻¹' (v '' Icc 0 1)))).Finite := by
  refine Finite.subset ((Set.toFinite {(0 : ℝ), 1}).union (contact_frontier_finite (A.runs_ordConnected B hp))) ?_
  intro p hpf
  rcases lt_trichotomy p 0 with h0 | h0 | h0
  · exact (no_frontier isOpen_Iio A.low h0 hpf).elim
  · exact Or.inl (Or.inl h0)
  rcases lt_trichotomy p 1 with h1 | h1 | h1
  · right
    have hc : p ∈ closure (interior (w ⁻¹' (v '' Icc 0 1)) ∩ Ioo 0 1) := by
      rw [mem_closure_iff]
      intro O hO hpO
      obtain ⟨q, hq, hqW⟩ := mem_closure_iff.1 (frontier_subset_closure hpf) (O ∩ Ioo 0 1) (hO.inter isOpen_Ioo)
        ⟨hpO, h0, h1⟩
      exact ⟨q, hq.1, hqW, hq.2⟩
    rw [isOpen_interior.frontier_eq] at hpf
    exact ⟨closure_minimal (A.overlap_subset B hp) isClosed_closure hc,
      fun hi => hpf.2 (A.runs_subset B (interior_subset hi))⟩
  · exact Or.inl (Or.inr h1)
  · exact (no_frontier isOpen_Ioi A.high h1 hpf).elim

/-- **The contacts of two arcs off finitely many points.** -/
theorem contact_flat (A : ArcOf w x g) (B : ArcOf v y h) (hp : PairRule x y) : ∃ Bad : Set ℂ, Bad.Finite ∧
    ∀ τ ∈ Ioo (0 : ℝ) 1, w τ ∈ v '' Icc 0 1 → w τ ∉ Bad →
      ∃ (F : ℂ ≃ₜ ℂ) (N : Set ℂ), F 0 = w τ ∧ IsOpen N ∧ F 0 ∈ N ∧
        (∀ z ∈ N, z ∈ v '' Icc 0 1 ↔ (F.symm z).im = 0) ∧ NoSwitch (fun u => (F.symm (w u)).im) τ := by
  obtain ⟨Bad, hBad, hturn⟩ := hp.turn
  refine ⟨Bad ∪ {v 0, v 1}, hBad.union (Set.toFinite _), ?_⟩
  rintro τ hτ ⟨ρ, hρ, he⟩ hn
  have hρ1 : ρ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hρ.1 ?_, lt_of_le_of_ne hρ.2 ?_⟩
    · rintro rfl; exact hn (Or.inr (Or.inl he.symm))
    · rintro rfl; exact hn (Or.inr (Or.inr he.symm))
  have hwx := A.read τ hτ
  have hvy := B.read ρ hρ1
  obtain ⟨F, ⟨hF0, hFl⟩, hs⟩ := hturn (g τ) (h ρ) (by rw [← hwx, ← hvy, he])
    (fun hB => hn (Or.inl (by rw [hwx]; exact hB)))
  have hline : ∀ᶠ u in 𝓝 ρ, (F (v u)).im = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hρ1, (B.clock_at hρ1).tendsto.eventually hFl] with u hu h1
    rw [B.read u hu]; exact h1
  obtain ⟨N, hNo, hN0, hN⟩ := N30_1RecordedFlattening.exists_real_bank_of_local_line B.cont.continuousOn B.inj hρ1 F
    (by rw [hvy]; exact hF0) hline
  have hsymm : F.symm 0 = w τ := by rw [← he, hvy, ← hF0, F.symm_apply_apply]
  refine ⟨F.symm, N, hsymm, hNo, by rw [hsymm, ← he]; exact hN0, fun z hz => hN z hz, ?_⟩
  obtain ⟨hl, hr⟩ := N30_1ClockSwitch.tendsto_sides (A.clock_at hτ) (isOpen_Ioo.mem_nhds hτ) A.mono
  have hev : ∀ᶠ u in 𝓝 τ, w u = x (g u) := by
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with u hu using A.read u hu
  have key : ∀ (S : Set ℂ) (R R' : Filter ℝ), R ≤ 𝓝 τ → Tendsto g R R' →
      (∃ᶠ u in R, F (w u) ∈ S) → ∃ᶠ s in R', F (x s) ∈ S := fun S R R' h1 h2 h3 =>
    h2.frequently ((h3.and_eventually (hev.filter_mono h1)).mono fun u hu => by rw [← hu.2]; exact hu.1)
  constructor
  · rintro ⟨ha, hb⟩
    exact hs.1 ⟨key {z | 0 < z.im} _ _ nhdsWithin_le_nhds hl ha, key {z | z.im < 0} _ _ nhdsWithin_le_nhds hr hb⟩
  · rintro ⟨ha, hb⟩
    exact hs.2 ⟨key {z | z.im < 0} _ _ nhdsWithin_le_nhds hl ha, key {z | 0 < z.im} _ _ nhdsWithin_le_nhds hr hb⟩

end ArcOf

/-- The plane form of a simple record. -/
theorem arcOf_curve {c : Curve} (hs : c.Simple) (hf : c.trace ⊆ pt '' (univ : Set ℂ)) {x : ℝ → ℂ} {g : ℝ → ℝ}
    (hc : ContinuousOn g (Ioo 0 1)) (hm : StrictMonoOn g (Ioo 0 1))
    (hr : ∀ r ∈ Ioo (0 : ℝ) 1, value (c.run r) = x (g r)) :
    ArcOf (value ∘ c.run) x g ∧ c.finiteTrace = (value ∘ c.run) '' Icc 0 1 := by
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hlow : ∀ t < 0, c.run t = c.run 0 := fun t ht => by
    have hn : t ∉ unitInterval := fun h => absurd h.1 (not_le.2 ht)
    unfold Curve.run
    rw [dite_eq_right hn, dite_eq_left h0, ite_eq_left ht]; rfl
  have hhigh : ∀ t > 1, c.run t = c.run 1 := fun t ht => by
    have hn : t ∉ unitInterval := fun h => absurd h.2 (not_le.2 ht)
    unfold Curve.run
    rw [dite_eq_right hn, dite_eq_left h1, ite_eq_right (by linarith)]; rfl
  have hall : ∀ t, c.run t ∈ c.trace := fun t => by
    rcases lt_or_ge t 0 with h | h
    · rw [hlow t h]; exact ⟨0, h0, rfl⟩
    rcases lt_or_ge 1 t with h' | h'
    · rw [hhigh t h']; exact ⟨1, h1, rfl⟩
    · exact ⟨t, ⟨h, h'⟩, rfl⟩
  have hpt : ∀ t, pt (value (c.run t)) = c.run t := fun t => by
    obtain ⟨z, -, hz⟩ := hf (hall t)
    rw [← hz]; rfl
  refine ⟨⟨?_, ?_, fun t ht => congrArg value (hlow t ht), fun t ht => congrArg value (hhigh t ht), hc, hm, hr⟩, ?_⟩
  · refine continuous_iff_continuousAt.2 fun t => ContinuousAt.comp ?_ (N17_2Window.continuous_run c).continuousAt
    rw [← hpt t]; exact N1_1.continuousAt_value _
  · intro s hs' t ht he
    refine hs hs' ht ?_
    rw [← hpt s, ← hpt t]; exact congrArg pt he
  · ext z
    constructor
    · rintro ⟨t, ht, he⟩
      exact ⟨t, ht, congrArg value he⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (hpt t).symm⟩

/-- **Contacts of simple arcs which are read from paths with the pair rule.** -/
theorem goalContact : GoalContact := by
  intro m c X g hs hf _ hc hmono hr hp
  have hA := fun i => arcOf_curve (hs i) (hf i) (hc i) (hmono i) (hr i)
  constructor
  · intro i j _
    rw [(hA j).2]
    exact (hA i).1.overlap_finite (hA j).1 (hp i j)
  · intro i j _
    obtain ⟨Bad, hB, h1⟩ := (hA i).1.contact_flat (hA j).1 (hp i j)
    refine ⟨Bad, hB, fun τ hτ hm hn => ?_⟩
    rw [(hA j).2] at hm ⊢
    obtain ⟨F, N, a1, a2, a3, a4, a5⟩ := h1 τ hτ hm hn
    exact ⟨F, N, a1, a2, a3, a4, a5.1, a5.2⟩

end IGBlueprint.Lib.N30_1Fin
