import IGBlueprint.Lib.N53_1FinConCtc
import IGBlueprint.Lib.N53_1FinGenStp
import IGBlueprint.Lib.N53_1FinFloFol

/-!
# Node 53.1: an arm of a cell is a flow path of the cell

`Smp.flo`: while the arm is in the closed cell and has not merged with its wall, it is a path `Flo` of the unsigned field of the cell. `Smp.flow`: up to the merging
time it is a path `Flow`. `Rdc`: the arm follows the curves of the list inside the cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc)
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N36_2Fin (ang)

variable {p : Seed} {d : Walls} {l : Lens} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay} {w u : ℂ} {S : Set Sample}
  {g : PlaneField} {c : Side → ℝ → ℂ} {K : ℝ} {ι : Type} {q : ℕ → ℂ} {v : ι → Window × Window} {x : ℂ}

/-- The path of the arm in the half-plane. -/
def bth (l : Lens) (c : Side → ℝ → ℂ) (e : Side) (t : ℝ) : ℂ := bk l (c e t)

theorem Along.cut {C : Curve} {β : ℝ → ℂ} {a b a' b' : ℝ} {σ : ℝ → ℝ} (h : Along C β a b σ) (ha : a ≤ a') (hb : b' ≤ b) : Along C β a' b' σ :=
  ⟨h.cont.mono (Icc_subset_Icc ha hb), h.mono.mono (Icc_subset_Icc ha hb), fun r hr => h.mem r (Icc_subset_Icc ha hb hr)⟩

theorem co_bck {x y : ℝ → ℂ} {s t : ℝ} (h : Co (neg x) (neg y) (-s) (-t)) : ∃ s' < s, ∃ t' < t, Co x y s' t' := by
  obtain ⟨u, hu, σ, h0, hσ⟩ := h
  have hu : -s < u := hu
  set m := (-s + u) / 2 with hm
  have m1 : -s < m := by rw [hm]; linarith
  have m2 : m < u := by rw [hm]; linarith
  have hI : ∀ r ∈ Icc (-m) s, -r ∈ Icc (-s) u := fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨-m, by linarith, -σ m, ?_, s, by show -m < s; linarith, fun r => -σ (-r), by simp, ?_, fun a ha b hb hab => ?_, fun r hr => ?_⟩
  · have := hσ.mono ⟨le_rfl, hu.le⟩ ⟨m1.le, m2.le⟩ m1
    rw [h0] at this; linarith
  · exact (hσ.cont.comp continuousOn_neg hI).neg
  · exact neg_lt_neg (hσ.mono (hI b hb) (hI a ha) (neg_lt_neg hab))
  · have := hσ.pos (-r) (hI r hr)
    simpa [neg] using this

/-- **The arms follow the curves of the list inside the cell.** -/
structure Rdc (K : ℝ) (p : Seed) (l : Lens) (g : PlaneField) (c : Side → ℝ → ℂ) (q : ℕ → ℂ) (v : ι → Window × Window) (x : ℂ) : Prop where
  ini : ∀ e, ∀ i : Ix q v, q i.1.1 = x → ∃ t > 0, ∃ σ, σ 0 = 0 ∧ Along (cds (dual K) (ang e) q v (ufd p l g) i) (bth l c e) 0 t σ
  cover : ∀ e, ∀ t > 0, c e t ∈ points l.dom → ∃ a < t, ∃ b > t, ∃ i : Ix q v, ∃ σ, 0 < σ a ∧ Along (cds (dual K) (ang e) q v (ufd p l g) i) (bth l c e) a b σ

namespace Smp
variable (M : Smp p d l hk hG F w u S g c)
include M

theorem locArc (e : Side) {t : ℝ} (ht : 0 < t) : LocArc (c e) t :=
  N29_12Fin.locArc_log (Eventually.of_forall fun r => (M.cont e).continuousAt) (M.arm e t ht).locArc

theorem zero_off (e : Side) {t : ℝ} (ht : t ≤ 0) (s : Side) : c e t ∉ range (wlin p d s) := by rw [M.zero e t ht]; exact M.dom_off M.mem s

/-- Before the merging time there is no common piece just before a contact. -/
theorem no_back {e : Side} {T : ℝ} (hT : ∀ t > 0, Runs (c e) (wlin p d e) t → T ≤ t) {t : ℝ} (htT : t ≤ T) (s : Side) {τ : ℝ} :
    ¬ Co (neg (c e)) (neg (wlin p d s)) (-t) (-τ) := fun h => by
  obtain ⟨t', ht', τ', -, h1⟩ := co_bck h
  have h2 : c e t' = wlin p d s τ' := by
    obtain ⟨m, hm, σ, h0, hσ⟩ := h1
    rw [← hσ.pos t' ⟨le_rfl, le_of_lt hm⟩, h0]
  have h3 : 0 < t' := not_le.1 fun h => M.zero_off e h s ⟨_, h2.symm⟩
  by_cases he : e = s
  · subst he; linarith [hT t' h3 (M.stay h3 h1)]
  · exact M.no_co he h3 h2 h1

/-- **A contact before the merging time.** -/
theorem bounce {e s : Side} {T : ℝ} (hT : ∀ t > 0, Runs (c e) (wlin p d e) t → T ≤ t) {t y₀ : ℝ} (ht : 0 < t) (htT : t < T) (hy : y₀ ∈ s.ray)
    (hc : c e t = l.liftMap (y₀ : ℝ)) {s₀ s₁ : ℝ} (h0 : s₀ < t) (h1 : t < s₁) (hin : ∀ r ∈ Icc s₀ t, c e r ∈ Cl l) :
    ∃ (T₀ : PlaneField) (R : Receiver) (A C : Passage) (s' t' : ℝ) (O : Window) (σ : ℝ → ℝ), ∃ v₀ ∈ Ico s₀ t, ∃ v₁ ∈ Ioc t s₁, ∃ D,
      Vis p.q (ang e) S (ufd p l g) (bth l c e) t v₀ v₁ y₀ (U := ⊤) T₀ R A C s' t' O σ ∧ (∀ r ∈ Icc t v₁, c e r ∈ Cl l) ∧
        A.signed C p.q s' t' R.s.opp D ∧ 0 < R.s.opp.sign * D := by
  obtain ⟨T₀, R, A, C, s', t', O, σ, -, v₀, h2, ⟨-, -, τ, h3, h4⟩ | ⟨v₁, h3, D, h4, h5, h6, h7, -⟩⟩ :=
    M.ctc ht hy hc h0 h1 hin fun τ _ => M.no_back hT htT.le s
  · exfalso
    by_cases he : e = s
    · subst he; linarith [hT t ht (M.stay ht h4)]
    · exact M.no_co he ht h3 h4
  · exact ⟨T₀, R, A, C, s', t', O, σ, v₀, h2, v₁, h3, D, h4, h5, h6, h7⟩

/-- The path in the half-plane is simple near each time. -/
theorem inj_near (e : Side) {t : ℝ} (ht : 0 < t) : ∃ ε > 0, ∀ I ⊆ Icc (t - ε) (t + ε), (∀ r ∈ I, c e r ∈ Cl l) → InjOn (bth l c e) I := by
  obtain ⟨ε, hε, -, h1⟩ := M.locArc e ht
  refine ⟨ε, hε, fun I hI hm a ha b hb h => h1 (hI ha) (hI hb) ?_⟩
  rw [← (bk_mem (hm a ha)).2, ← (bk_mem (hm b hb)).2]
  exact congrArg l.liftMap h

/-- The cases of a point of the arm in the closed cell. -/
theorem cases (e : Side) {t : ℝ} (h : c e t ∈ Cl l) : (bth l c e t ∈ H ∧ c e t ∈ points l.dom) ∨
    ∃ (s : Side) (y : ℝ), y ∈ s.ray ∧ bth l c e t = y ∧ c e t = l.liftMap (y : ℝ) := by
  by_cases h1 : c e t ∈ points l.dom
  · exact .inl ⟨(dom_iff M.lok h).2 h1, h1⟩
  · exact .inr (real_of M.lok h h1)

/-- **The arm in the closed cell before the merging time.** -/
theorem flo (hq : p.q = dual K) (hRg : Rigid (dual K) S) (hRd : ∀ y ∈ S, Reads (dual K) y.1 y.2.2) (Y : Rdc K p l g c q v x) (hx : bk l u = x)
    {e : Side} {Tm T : ℝ} (hTm : ∀ t > 0, Runs (c e) (wlin p d e) t → Tm ≤ t) (hT0 : 0 < T) (hT : T ≤ Tm) (hb : ∀ r ∈ Icc 0 T, c e r ∈ Cl l) :
    Flo K S q v (ufd p l g) x e (bth l c e) T := by
  have hkK : flowing (dual K) := hq ▸ hk
  have hcon : ∀ I ⊆ Icc 0 T, ContinuousOn (bth l c e) I := fun I hI => bk_cont M.lok M.val (M.cont e).continuousOn fun r hr => hb r (hI hr)
  -- the data at a contact
  have key : ∀ t ∈ Ioo 0 T, (bth l c e t).im = 0 → ∃ (y₀ : ℝ) (T₀ : PlaneField) (R : Receiver) (A C : Passage) (s' t' : ℝ) (O : Window) (σ : ℝ → ℝ) (v₀ v₁ D : ℝ),
      v₀ ∈ Ico 0 t ∧ v₁ ∈ Ioc t T ∧ InjOn (bth l c e) (Icc v₀ v₁) ∧ Vis (dual K) (ang e) S (ufd p l g) (bth l c e) t v₀ v₁ y₀ (U := ⊤) T₀ R A C s' t' O σ ∧
        A.signed C (dual K) s' t' R.s.opp D ∧ 0 < R.s.opp.sign * D := fun t ht hz => by
    rcases M.cases e (hb t ⟨ht.1.le, ht.2.le⟩) with ⟨h1, -⟩ | ⟨s, y, hy, -, h2⟩
    · have : 0 < (bth l c e t).im := h1; linarith
    obtain ⟨ε, hε, hi⟩ := M.inj_near e ht.1
    have hs0 : max 0 (t - ε) < t := max_lt ht.1 (by linarith)
    have hs1 : t < min T (t + ε) := lt_min ht.2 (by linarith)
    obtain ⟨T₀, R, A, C, s', t', O, σ, v₀, h3, v₁, h4, D, h5, -, h6, h7⟩ := M.bounce hTm ht.1 (ht.2.trans_le hT) hy h2 hs0 hs1
      fun r hr => hb r ⟨(le_max_left _ _).trans hr.1, hr.2.trans ht.2.le⟩
    rw [hq] at h5 h6
    refine ⟨y, T₀, R, A, C, s', t', O, σ, v₀, v₁, D, ⟨(le_max_left _ _).trans h3.1, h3.2⟩, ⟨h4.1, h4.2.trans (min_le_left _ _)⟩, hi _ ?_ ?_, h5, h6, h7⟩
    · exact Icc_subset_Icc ((le_max_right _ _).trans h3.1) (h4.2.trans (min_le_right _ _))
    · exact fun r hr => hb r ⟨(le_max_left _ _).trans (h3.1.trans hr.1), hr.2.trans (h4.2.trans (min_le_left _ _))⟩
  refine ⟨hT0, hcon _ Subset.rfl, fun t ht => ?_, ?_, fun t ht => ?_, fun i hi => ?_, fun t ht hz => ?_, fun t ht hz N hN => ?_, fun t ht hz => ?_⟩
  · obtain ⟨ε, hε, hi⟩ := M.inj_near e ht.1
    have hs1 : t < min T (t + ε) := lt_min ht.2 (by linarith)
    exact ⟨_, hs1, hi _ (Icc_subset_Icc (by linarith) (min_le_right _ _)) fun r hr => hb r ⟨ht.1.le.trans hr.1, hr.2.trans (min_le_left _ _)⟩⟩
  · show bk l (c e 0) = x
    rw [M.zero e 0 le_rfl, hx]
  · rcases M.cases e (hb t ⟨ht.1, ht.2.le⟩) with ⟨h1, -⟩ | ⟨s, y, hy, h1, -⟩
    · exact .inl h1
    · right
      rw [h1]
      refine ⟨Complex.ofReal_im y, fun h0 => ?_⟩
      have h0' : y = 0 := h0
      rw [h0'] at hy; simp [Side.ray] at hy
  · obtain ⟨t, ht, σ, h1, h2⟩ := Y.ini e i hi
    exact ⟨min t (T / 2), ⟨lt_min ht (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩, σ, h1, h2.cut le_rfl (min_le_left _ _)⟩
  · have h1 : c e t ∈ points l.dom := (dom_iff M.lok (hb t ⟨ht.1.le, ht.2.le⟩)).1 hz
    obtain ⟨a, ha, b, hb', i, σ, h2, h3⟩ := Y.cover e t ht.1 h1
    have a1 : max a (t / 2) < t := max_lt ha (by linarith [ht.1])
    have b1 : t < min b ((t + T) / 2) := lt_min hb' (by linarith [ht.2])
    refine ⟨max a (t / 2), ⟨lt_max_of_lt_right (by linarith [ht.1]), a1⟩, min b ((t + T) / 2), ⟨b1, (min_le_right _ _).trans_lt (by linarith [ht.2])⟩, i, σ, ?_,
      h3.cut (le_max_left _ _) (min_le_left _ _)⟩
    exact h2.trans_le (h3.mono.monotoneOn ⟨le_rfl, (ha.trans hb').le⟩ ⟨le_max_left _ _, a1.le.trans hb'.le⟩ (le_max_left _ _))
  · obtain ⟨y₀, T₀, R, A, C, s', t', O, σ, v₀, v₁, D, h1, h2, h3, h4, h5, h6⟩ := key t ht hz
    obtain ⟨r₀, r1, s, ρ, X, g₁, f, α, r2, t₁, r3, t₂, r4, τ, r5, r6, r7, r8⟩ := h4.cap h1.1 h2.1 h3 h5 h6 hN
    refine ⟨r₀, ⟨h1.1.trans_lt r1.1, r1.2⟩, s, ρ, X, g₁, f, α, r2, ?_⟩
    have ht₂ : 0 < t₂ := r3.1.trans_lt r4.1
    rcases r3.1.eq_or_lt with h7 | h7
    · right
      subst h7
      exact ⟨r5.symm.trans r6, t₂, ⟨ht₂, r4.2⟩, τ, r6, r7.trans h2.2, r8⟩
    · left
      refine ⟨?_, t₁, ⟨h7, r3.2⟩, τ, r5, r6, r8.cont.mono (Icc_subset_Icc_right r4.1.le), r8.mono.mono (Icc_subset_Icc_right r4.1.le), fun u hu => r8.along u ⟨hu.1, hu.2.trans r4.1.le⟩⟩
      rw [← r5, ← r6]
      exact r8.mono ⟨le_rfl, ht₂.le⟩ ⟨h7.le, r4.1.le⟩ h7
  · obtain ⟨y₀, T₀, R, A, C, s', t', O, σ, v₀, v₁, D, h1, h2, h3, h4, h5, h6⟩ := key t ht hz
    refine ⟨univ, univ_mem, fun r₀ hr₀ s ρ X g₁ f α C₀ t₁ ht₁ τ₀ τ1 τ2 hr => ?_⟩
    obtain ⟨t₂, r1, τ, r2, r3, r4⟩ := h4.goE hkK hRg hRd h2.1 C₀ ht₁ τ2 hr
    exact ⟨t₂, r1, τ, r2, r3.trans h2.2, r4⟩

end Smp
end IGBlueprint.Lib.N53_1Fin
