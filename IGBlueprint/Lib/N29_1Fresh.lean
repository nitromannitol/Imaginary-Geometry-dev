import IGBlueprint.Lib.N29_1Z
import IGBlueprint.S27Common

/-!
# Node 29.1, (C1) at fresh contacts: 27.5 for a conic pair

Both rays of a conic pair are sampled from one field, one seed and the center `0`. So 27.5,
applied with one sheet for both rays, has its common-field hypothesis by reflexivity. Countably
many sheets suffice: the principal branch and the branch across the positive axis, each shifted by
every multiple of `2πi`. At every contact of a log line of the first ray with a log line of the
second, some sheet of the family is marked for both, at the indices of the two lines.

Hence (`ae_localRule`): almost surely, at every contact of the log lines `a i` and `b j` whose
projections are fresh, 27.5's `LocalRule` holds for the projected pair. With no crossing and no
matched continuation there, the contact is `onSide` (`onSide_of_localRule`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

variable {e : PlaneRay}

/-! ### The tip point of a sampled ray -/

theorem around_top_zero : around ⊤ 0 = ⊤ := by simp [around]

theorem atPoint_sequence (he : TipProps e) (i : ℤ) (t : ℝ) :
    Ray.atPoint ⊤ 0 (e.addIndex i).sequence t = e.η t := by
  set γ := (e.addIndex i).sequence
  have hA : around ⊤ 0 = ⊤ := around_top_zero
  unfold Ray.atPoint
  rw [hA, add_zero]
  set n := sInf {n | t ≤ Ray.endTime ⊤ γ n}
  have hn : t ≤ Ray.endTime ⊤ γ n := Nat.sInf_mem (live_sequence he i t)
  rw [endTime_sequence he] at hn
  show ((γ n).absolute t).η t = _
  show (γ n).η (min t t) = _
  rw [min_self]
  show ((e.addIndex i).absolute ((e.addIndex i).exitTime (exhauster ⊤ n))).η t = _
  show (e.addIndex i).η (min ((e.addIndex i).exitTime (exhauster ⊤ n)) t) = _
  have : (e.addIndex i).exitTime (exhauster ⊤ n) = e.exitTime (exhauster ⊤ n) := rfl
  rw [this, min_eq_right hn]
  rfl

/-! ### A countable family of sheets at the center `0` -/

/-- The plane minus the nonnegative reals. -/
def negSlit : Set ℂ := {w | -w ∈ Complex.slitPlane}

theorem isOpen_negSlit : IsOpen negSlit :=
  Complex.isOpen_slitPlane.preimage continuous_neg

/-- The two windows: the slit plane (index `0`) and its negative (index `1`). -/
def sheetWin (b : Fin 2) : Window :=
  if b = 1 then ⟨negSlit, isOpen_negSlit⟩ else ⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩

/-- The branches of the logarithm on the two windows, shifted by `N` turns. -/
def sheetLog (b : Fin 2) (N : ℤ) (w : ℂ) : ℂ :=
  (if b = 1 then Complex.log (-w) + Real.pi * Complex.I else Complex.log w) +
    (N : ℂ) * (2 * Real.pi * Complex.I)

def sheetAt (b : Fin 2) (N : ℤ) : Sheet := ⟨0, sheetLog b N⟩

theorem exp_sheetLog {b : Fin 2} (N : ℤ) {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (sheetLog b N w) = w := by
  have hN : Complex.exp ((N : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_eq_one_iff.2 ⟨N, rfl⟩
  unfold sheetLog
  rw [Complex.exp_add, hN, mul_one]
  by_cases hb : b = 1
  · rw [if_pos hb, Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hw), Complex.exp_pi_mul_I]
    ring
  · rw [if_neg hb]
    exact Complex.exp_log hw

theorem sheetAt_over (b : Fin 2) (N : ℤ) : (sheetAt b N).«over» (sheetWin b) := by
  refine ⟨?_, fun w hw => ?_⟩
  · intro w hw
    show DifferentiableWithinAt ℂ (sheetLog b N) _ w
    unfold sheetLog
    by_cases hb : b = 1
    · rw [sheetWin, if_pos hb] at hw
      have hd : DifferentiableAt ℂ (fun w : ℂ => Complex.log (-w)) w :=
        (Complex.differentiableAt_log hw).comp w differentiableAt_id.neg
      simp only [if_pos hb]
      exact ((hd.add_const _).add_const _).differentiableWithinAt
    · rw [sheetWin, if_neg hb] at hw
      simp only [if_neg hb]
      exact ((Complex.differentiableAt_log hw).add_const _).differentiableWithinAt
  · show Complex.exp (sheetLog b N w) = w - 0
    rw [sub_zero]
    by_cases hb : b = 1
    · rw [sheetWin, if_pos hb] at hw
      have : -w ≠ 0 := Complex.slitPlane_ne_zero hw
      exact exp_sheetLog N (neg_ne_zero.1 this)
    · rw [sheetWin, if_neg hb] at hw
      exact exp_sheetLog N (Complex.slitPlane_ne_zero hw)

/-- Every log of a nonzero point is the value of a sheet of the family whose window contains it. -/
theorem exists_sheet {w : ℂ} (hw : Complex.exp w ≠ 0) :
    ∃ b N, Complex.exp w ∈ points (sheetWin b) ∧ sheetLog b N (Complex.exp w) = w := by
  set η := Complex.exp w
  have hshift : ∀ v : ℂ, Complex.exp v = η → ∃ N : ℤ, v + (N : ℂ) * (2 * Real.pi * Complex.I) = w :=
    by
    intro v hv
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hv.symm
    exact ⟨n, by rw [hn]⟩
  by_cases hs : η ∈ Complex.slitPlane
  · obtain ⟨N, hN⟩ := hshift (Complex.log η) (Complex.exp_log hw)
    exact ⟨0, N, hs, by simpa [sheetLog] using hN⟩
  · have hneg : -η ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      push Not at hs
      obtain ⟨hre, him⟩ := hs
      left
      simp only [Complex.neg_re]
      rcases lt_or_eq_of_le hre with h | h
      · linarith
      · exfalso
        exact hw (Complex.ext (by simpa using h) (by simpa using him))
    have hv : Complex.exp (Complex.log (-η) + Real.pi * Complex.I) = η := by
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hneg), Complex.exp_pi_mul_I]
      ring
    obtain ⟨N, hN⟩ := hshift _ hv
    exact ⟨1, N, hneg, by simpa [sheetLog, sheetWin] using hN⟩

/-! ### Positions of the log lines over the tip -/

theorem exp_deck (n : ℤ) (v : ℂ) : Complex.exp (deck n v) = Complex.exp v := by
  unfold deck fullTurn
  rw [Complex.exp_add]
  have : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (n : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n, by push_cast; ring⟩
  rw [this, mul_one]

theorem exp_logLine (he : LogProps e) (k i : ℤ) (p : Seed) (θ s : ℝ) :
    Complex.exp ((Passage.logLine ⊤ (e.addIndex k).sequence p θ i).pos s) =
      Ray.atPoint ⊤ 0 (e.addIndex k).sequence s := by
  rw [logLine_pos he.toTipProps k i ⊤ rfl p θ, atPoint_sequence he.toTipProps]
  simp only [Function.comp]
  rw [exp_deck, exp_tipLog (he.tip s) (he.ne s)]

theorem fromRay_plane (r : ℝ) (γ : Ray) (p : Seed) (θ : ℝ) (m : ℤ) :
    Passage.fromRay (Background.plane r).U 0 γ p θ m =
      (Passage.logLine ⊤ γ p θ m).project 0 := by
  show (Passage.logLine (around ⊤ 0) γ p θ m).project 0 = _
  rw [around_top_zero]

/-! ### 27.5 for a conic pair -/

theorem onSheet_conic {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ}
    {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray} (hp : p.good)
    (hg : RayFamily (Background.plane p.r) p P (fun _ => 0) θ h γ) (c : Fin 2) (b : Fin 2)
    (N : ℤ) :
    OnSheet P p.q (Background.plane p.r) p (θ c) h (fun x => γ x c) (sheetWin b) (sheetAt b N) :=
  ⟨hp, rfl, hg.1, hg.2.2.1, hg.2.2.2.1 c, le_top, sheetAt_over b N⟩

theorem typical_univ (k : ℝ) : Typical k (fun _ => univ) :=
  fun _ _ => Eventually.of_forall fun _ => mem_univ _

/-- **27.5 at the fresh contacts of a conic pair.** -/
theorem ae_localRule {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4)
    (hg : RayFamily (Background.plane p.r) p P (fun _ => 0) θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).fresh s →
      ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0).fresh t →
      ∃ (O : Window) (F : Fld O), LocalRule p.q (fun _ => univ) F
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t := by
  have := hg.2.1
  have hflow : flowing p.q := ⟨hp.1, hq⟩
  have H : ∀ᵐ x ∂P, ∀ bN : Fin 2 × ℤ, _ := ae_all_iff.2 fun bN : Fin 2 × ℤ =>
    n27_5 P p.q (sheetWin bN.1) (Background.plane p.r) (Background.plane p.r) p p
      (sheetAt bN.1 bN.2) (sheetAt bN.1 bN.2) (θ 0) (θ 1) h h (fun x => γ x 0) (fun x => γ x 1)
      hflow hg.2.1 (onSheet_conic hp hg 0 bN.1 bN.2) (onSheet_conic hp hg 1 bN.1 bN.2)
      (fun _ => univ) (typical_univ p.q)
  filter_upwards [H, ae_sample_shift hp hg (ae_logProps hp hq)] with x hx hS
  intro i j s t hst hfa hfb
  obtain ⟨e₀, he₀, k₀, hk₀⟩ := hS 0
  obtain ⟨e₁, he₁, k₁, hk₁⟩ := hS 1
  set w := (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s
  have hw0 : Complex.exp w = Ray.atPoint ⊤ 0 (γ x 0) s := by
    simp only [w, hk₀]
    exact exp_logLine he₀ k₀ i p (θ 0) s
  have hw1 : Complex.exp w = Ray.atPoint ⊤ 0 (γ x 1) t := by
    rw [hst]
    simp only [hk₁]
    exact exp_logLine he₁ k₁ j p (θ 1) t
  have hne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  obtain ⟨b, N, hmem, hlog⟩ := exists_sheet hne
  have hR := hx (b, N) rfl i j s t
  simp only [show (sheetAt b N).z = 0 from rfl, fromRay_plane] at hR
  refine ⟨sheetWin b, _, hR ⟨hfa, hfb, ?_⟩ ?_ ?_ ?_⟩
  · show Complex.exp w + 0 = Complex.exp ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t) + 0
    rw [hst]
  · show Complex.exp w + 0 ∈ _
    rw [add_zero]
    exact hmem
  · show sheetLog b N (Ray.atPoint ⊤ 0 (γ x 0) s) =
      deck i (Ray.logPath (around (Background.plane p.r).U 0) (γ x 0) s)
    rw [← hw0, hlog]
    show w = deck i (Ray.logPath (around ⊤ 0) (γ x 0) s)
    rw [around_top_zero]
    rfl
  · show sheetLog b N (Ray.atPoint ⊤ 0 (γ x 1) t) =
      deck j (Ray.logPath (around (Background.plane p.r).U 0) (γ x 1) t)
    rw [← hw1, hlog, hst]
    show _ = deck j (Ray.logPath (around ⊤ 0) (γ x 1) t)
    rw [around_top_zero]
    rfl

/-- From the local rule: with no crossing and no matched continuation, a contact is `onSide`. -/
theorem onSide_of_localRule {k : ℝ} {T : GatePair → Set HField} {O : Window} {F : Fld O}
    {A B : Passage} {s t : ℝ} (hR : LocalRule k T F A B s t)
    (hcross : ∀ e, ¬ A.crossesAt B s t e) (hmatch : ¬ A.matchedOut B k s t) :
    ∃ e, A.onSide B s t e := by
  have hsame : ¬ A.sameIn B s t := fun h => hmatch (hR.1 h).2
  obtain ⟨-, hrule⟩ := hR.2.1 hsame
  obtain ⟨⟨e, d, hsd⟩, hall, -⟩ := hrule
  obtain ⟨-, -, hlt, heq, hgt⟩ := hall e d hsd
  rcases lt_trichotomy (e.sign * d) 0 with h | h | h
  · exact absurd (hlt.1 h) (hcross e)
  · exact absurd (heq.1 h) hmatch
  · exact ⟨e, (hgt.1 h).1⟩

end IGBlueprint.Lib.N29_1
