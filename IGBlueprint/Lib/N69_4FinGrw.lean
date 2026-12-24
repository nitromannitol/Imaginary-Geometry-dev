import IGBlueprint.Lib.N69_4FinPla
import IGBlueprint.Lib.N69_4FinLog
import IGBlueprint.Lib.N69_4FinCag
import IGBlueprint.Lib.N69_1FinCrv
import IGBlueprint.Lib.N40_4FinVis
import IGBlueprint.Lib.N69_4FinPth

/-!
# Node 69.4: the two banks on two neighbouring sheets, up to the exit from a set

`zero_of`: near the target the two banks satisfy `Grm` of 69.1, so the upper bank is on the sheet next to the lower bank. `two_lgc`: the two banks run along
two sheets `a`, `c`, each up to a point which is not over the set `Q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_1Fin (ctr lg Mm Om mm_lg om_left ctr_mem Grm Ecn sh Pr)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)

local notation "I" => unitInterval

variable {u : ℂ} {Z : BankPair} {X : Curve} {a c : Passage} {m : ℤ} {E T : Side → ℝ} {κ : Side → ℝ → ℝ}

/-- A line with real part below `b` only before `q`. -/
theorem low_part {L : ℝ → ℂ} (hL : ProperLine L) (q : ℝ) : ∃ b : ℝ, ∀ r, (L r).re < b → r < q := by
  obtain ⟨R, hR⟩ := (hL.hi.eventually_ge_atTop 0).exists_forall_of_atTop
  obtain ⟨r₀, -, h0⟩ := (isCompact_Icc (a := q) (b := max q R)).exists_isMinOn ⟨q, le_rfl, le_max_left _ _⟩
    (Complex.continuous_re.comp hL.cont).continuousOn
  refine ⟨min (L r₀).re 0, fun r hr => not_le.1 fun h => ?_⟩
  rcases le_total r (max q R) with h1 | h1
  · exact absurd (h0 ⟨h, h1⟩ : (L r₀).re ≤ (L r).re) (not_le.2 (hr.trans_le (min_le_left _ _)))
  · exact absurd (hR r ((le_max_right _ _).trans h1) : 0 ≤ (L r).re) (not_le.2 (hr.trans_le (min_le_right _ _)))

theorem deck_re (n : ℤ) (z : ℂ) : (deck n z).re = z.re := by simp [deck, fullTurn]

/-- **The upper bank is on the next sheet.** -/
theorem zero_of (hu : u ∈ H) (hO : Z.occupiedAt u X) (hX : X.finish = pt 0) (S : Sht a c) (h1 : Lgc u (Z .right) a.pos (E .right) 0 (T .right) (κ .right))
    (h2 : Lgc u (Z .left) c.pos (E .left) m (T .left) (κ .left)) : m = 0 := by
  have hd0 : ∀ z, deck 0 z = z := fun z => by simp [deck]
  have hl : ∀ s, ProperLine (sh a c m s) := fun s => by
    cases s
    · exact N29_2.properLine_deck S.lc m
    · exact S.la
  have hT0 : ∀ s, 0 < T s := fun s => by cases s; exacts [h2.T0, h1.T0]
  have hlt : ∀ s, ∀ t ∈ Ioo 0 (T s), κ s t < E s := fun s => by cases s; exacts [h2.lt, h1.lt]
  have hmo : ∀ s, StrictMonoOn (κ s) (Ioo 0 (T s)) := fun s => by cases s; exacts [h2.mono, h1.mono]
  have hsu : ∀ s, ∀ r < E s, ∃ t ∈ Ioo 0 (T s), κ s t = r := fun s => by cases s; exacts [h2.surj, h1.surj]
  have heq : ∀ s, ∀ t ∈ Ioo 0 (T s), value ((Z s).run t) ∈ H ∧ (Z s).run t = pt (value ((Z s).run t)) ∧ lg u (value ((Z s).run t)) = sh a c m s (κ s t) := fun s t ht => by
    cases s
    · exact ⟨(h2.half t ht).1, (h2.half t ht).2, h2.eq t ht⟩
    · exact ⟨(h1.half t ht).1, (h1.half t ht).2, (h1.eq t ht).trans (hd0 _)⟩
  -- the common time
  obtain ⟨T', t0, t1, t2⟩ : ∃ T', 0 < T' ∧ (∀ s, T' < T s) ∧ T' < 1 := by
    refine ⟨min (min (T .left) (T .right)) 1 / 2, by have := lt_min (lt_min (hT0 .left) (hT0 .right)) one_pos; linarith, fun s => ?_, ?_⟩
    · have := lt_min (lt_min (hT0 .left) (hT0 .right)) one_pos
      have h3 : min (min (T .left) (T .right)) 1 ≤ T s := by cases s; exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)]
      linarith
    · have := min_le_right (min (T .left) (T .right)) 1; linarith
  have tI : ∀ s, T' ∈ Ioo 0 (T s) := fun s => ⟨t0, t1 s⟩
  choose bs hbs using fun s => low_part (hl s) (κ s T')
  set b := min (min (bs .left) (bs .right)) (Real.log (ctr u).im) with hb
  have hb1 : ∀ s, b ≤ bs s := fun s => by cases s; exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)]
  -- the early time
  have h3 : ∀ s, ∃ t ∈ Ioo 0 (T s), ∀ r ∈ Ioo 0 t, (sh a c m s (κ s r)).re < b - 1 := fun s => by
    obtain ⟨R, hR⟩ := ((hl s).lo.eventually_lt_atBot (b - 1)).exists_forall_of_atBot
    obtain ⟨t, ht, e⟩ := hsu s (min R (κ s T')) ((min_le_right _ _).trans_lt (hlt s _ (tI s)))
    refine ⟨t, ht, fun r hr => hR _ ?_⟩
    have := hmo s ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2
    exact (this.le.trans e.le).trans (min_le_left _ _)
  choose ts hts hlow using h3
  set T₀ := min (min (ts .left) (ts .right)) T' with hT₀
  have k0 : 0 < T₀ := lt_min (lt_min (hts .left).1 (hts .right).1) t0
  have k1 : ∀ s, T₀ ≤ ts s := fun s => by cases s; exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)]
  have G : Grm u Z X a c m b T₀ T' κ := by
    refine ⟨hu, hO, ⟨S.la, S.lc, S.h1, S.h2⟩, fun ζ h => om_left (h.trans_le (min_le_right _ _)) hu, k0, min_le_right _ _, t2, fun s t ht => ?_,
      fun s => (hmo s).mono (Ioo_subset_Ioo_right (t1 s).le), fun s t ht => hlow s t ⟨ht.1, ht.2.trans_le (k1 s)⟩, fun s x hx => ?_, fun s t ht x hx => ?_, S.fra, S.frc⟩
    · obtain ⟨g1, g2, g3⟩ := heq s t ⟨ht.1, ht.2.trans (t1 s)⟩
      obtain ⟨g4, g5⟩ := mm_lg hu g1
      rw [g3] at g4 g5
      exact ⟨g4, by rw [g5]; exact g2⟩
    · have g1 := hbs s x (hx.trans_le (hb1 s))
      obtain ⟨t, ht, e⟩ := hsu s x (g1.trans (hlt s _ (tI s)))
      exact ⟨t, ⟨ht.1, ((hmo s).lt_iff_lt ht (tI s)).1 (by rw [e]; exact g1)⟩, e⟩
    · have ht2 : t ∈ Ioo 0 (T s) := ⟨ht.1, ht.2.trans (t1 s)⟩
      obtain ⟨t', ht', e⟩ := hsu s x (hx.trans (hlt s t ht2))
      exact ⟨t', ⟨ht'.1, (((hmo s).lt_iff_lt ht' ht2).1 (by rw [e]; exact hx)).trans ht.2⟩, e⟩
  -- an early contact
  have W := G.wk
  have r0 : ∀ s, (Z s).run 0 = pt 0 := fun s => ((hO.1.1.1 s).2.1).trans hX
  have hk : IsClosed ((Z .right).run '' Icc T₀ 1) := (isCompact_Icc.image (N60_4Fin.run_cont _)).isClosed
  have hk0 : (Z .left).run 0 ∈ ((Z .right).run '' Icc T₀ 1)ᶜ := by
    rintro ⟨t, ht, e⟩
    have := W.simple .right ⟨k0.le.trans ht.1, ht.2⟩ mem0 (e.trans ((r0 _).trans (r0 _).symm))
    linarith [ht.1]
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 ((N60_4Fin.run_cont (Z .left)).continuousAt.eventually (hk.isOpen_compl.mem_nhds hk0))
  have k2 : T₀ < 1 := (min_le_right _ _).trans_lt t2
  obtain ⟨_, ⟨t, ht, rfl⟩, hc⟩ := hO.2.2.2.2.2.2 (min (δ/2) T₀) ⟨lt_min (by linarith) k0, (min_le_right _ _).trans_lt k2⟩
  obtain ⟨t', ht', e⟩ := hc.2
  have ht2 : t < T₀ := ht.2.trans_le (min_le_right _ _)
  have q1 : t' < T₀ := by
    by_contra h
    refine h4 (y := t) ?_ ⟨t', ⟨not_lt.1 h, ht'.2⟩, e⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    linarith [ht.2, min_le_left (δ/2) T₀]
  have q0 : 0 < t' := ht'.1.lt_of_ne fun h => by
    have := W.simple .left ⟨ht.1.le, (ht2.trans k2).le⟩ mem0 (e.symm.trans (by rw [← h, r0, r0]))
    linarith [ht.1]
  exact G.mz (x := (Z .left).run t) (τ := fun s => s.select t t') ⟨hc, fun s => by cases s; exacts [⟨ht.1, ht2⟩, ⟨q0, q1⟩], fun s => by cases s; exacts [rfl, e]⟩

theorem below_dk {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (n : ℤ) : Below (deck n ∘ f) (deck n ∘ g) :=
  N40_4Fin.below_shift hf hg h n

theorem dk_dk (m n : ℤ) (z : ℂ) : deck m (deck n z) = deck (m + n) z := by simp only [deck]; push_cast; ring

/-- Two sheets moved by the same number of turns. -/
theorem Sht.turn (S : Sht a c) (n : ℤ) : Sht { a with pos := deck n ∘ a.pos } { c with pos := deck n ∘ c.pos } := by
  have hi : ∀ {z w : ℂ}, deck n z = deck n w → z = w := fun h => by simpa [deck] using h
  have hj : ∀ (j : ℤ) (f : ℝ → ℂ), deck j ∘ (deck n ∘ f) = deck n ∘ (deck j ∘ f) := fun j f => funext fun t => by
    simp only [Function.comp_apply, dk_dk, add_comm]
  have hr : ∀ {f : ℝ → ℂ} {z : ℂ}, z ∉ range f → deck n z ∉ range (deck n ∘ f) := fun h ⟨t, e⟩ => h ⟨t, hi e⟩
  refine ⟨N29_2.properLine_deck S.la n, N29_2.properLine_deck S.lc n, below_dk S.la S.lc S.h1 n, ?_, fun x₁ x₂ hx => ?_, fun x₁ x₂ hx => ?_⟩
  · show Below (deck n ∘ c.pos) (deck 1 ∘ (deck n ∘ a.pos))
    rw [hj]; exact below_dk S.lc (N29_2.properLine_deck S.la 1) S.h2 n
  · obtain ⟨x, h, h1, h2⟩ := S.fra x₁ x₂ hx
    exact ⟨x, h, hr h1, by show deck n (a.pos x) ∉ range (deck (-1) ∘ (deck n ∘ c.pos)); rw [hj]; exact hr h2⟩
  · obtain ⟨x, h, h1, h2⟩ := S.frc x₁ x₂ hx
    exact ⟨x, h, hr h1, by show deck n (c.pos x) ∉ range (deck 1 ∘ (deck n ∘ a.pos)); rw [hj]; exact hr h2⟩

/-- **The two banks on two sheets**, up to a point which is not over `Q`. -/
theorem two_lgc (hu : u ∈ H) (hO : Z.occupiedAt u X) (hX : X.finish = pt 0) (S : Sht a c) {k : ℝ} {b : Steps} {h : HField} {Q : Set ℂ}
    (hS : Starts2 k b (ctr u) h Q a c) (hp : ∀ s : Side, (halfPath k s.θ b (ctr u) h).Prefix ((Z s).map (coverOut u))) :
    ∃ a c, Sht a c ∧ ∀ s, ∃ E T κ, Lgc u (Z s) (sl a c s) E 0 T κ ∧ ctr u + Complex.exp (sl a c s E) ∉ Q := by
  have hl : ∀ s, ProperLine (sl a c s) := fun s => by cases s; exacts [S.lc, S.la]
  have key : ∀ s, ∃ E m T κ, Lgc u (Z s) (sl a c s) E m T κ ∧ ctr u + Complex.exp (sl a c s E) ∉ Q := fun s => by
    obtain ⟨E, x, x1, x2, x3⟩ := hS s
    have hsub : (Z s).trace ⊆ Z.closed := fun z hz => N66_1Fin.rim_closed Z (by cases s; exacts [Or.inl hz, Or.inr hz])
    obtain ⟨m, T, κ, h1, -⟩ := lgc_of hu (hO.1.1.1 s).1 (((hO.1.1.1 s).2.1).trans hX) (hsub.trans hO.1.2.2.1)
      ((N66_1Fin.out_cont hu).comp_continuousOn (hO.2.1.mono hsub)) x (fun _ => rfl) (hl s).cont (hl s).inj x1 (pre_trans x3 (hp s))
    exact ⟨E, m, T, κ, h1, x2⟩
  choose E m T κ h1 h2 using key
  -- the sheet of the lower bank is the first one
  set n := m .right with hn
  have he : ∀ s r, Complex.exp (deck n (sl a c s r)) = Complex.exp (sl a c s r) := fun s r => N29_5Fin.exp_deck _ _
  have hd0 : ∀ z, deck 0 z = z := fun z => by simp [deck]
  refine ⟨_, _, S.turn n, fun s => ⟨E s, T s, κ s, ?_, ?_⟩⟩
  · have g1 : Lgc u (Z .right) (deck n ∘ a.pos) (E .right) 0 (T .right) (κ .right) :=
      { h1 .right with eq := fun t ht => ((h1 .right).eq t ht).trans (hd0 _).symm }
    have g2 : Lgc u (Z .left) (deck n ∘ c.pos) (E .left) (m .left - n) (T .left) (κ .left) :=
      { h1 .left with eq := fun t ht => ((h1 .left).eq t ht).trans (by rw [Function.comp_apply, dk_dk, sub_add_cancel]; rfl) }
    have g3 := zero_of hu hO hX (S.turn n) g1 g2
    rw [g3] at g2
    cases s
    exacts [g2, g1]
  · cases s
    · show ctr u + Complex.exp (deck n (c.pos _)) ∉ Q
      rw [N29_5Fin.exp_deck]; exact h2 .left
    · show ctr u + Complex.exp (deck n (a.pos _)) ∉ Q
      rw [N29_5Fin.exp_deck]; exact h2 .right

end IGBlueprint.Lib.N69_4Fin
