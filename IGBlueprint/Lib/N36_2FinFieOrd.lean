import IGBlueprint.Lib.N36_2FinFieKnw
import IGBlueprint.Lib.N36_2FinFieDet
import IGBlueprint.Lib.N32_2FinNull

/-!
# Node 36.2, step `FieldStep`: the order of the seeds off the disk is known

`ordE a b`: the seed `a` is off the disk and before `b`, and `b` is off the disk or is the target. `ord_read`: this event is read from the
walls, the past and the field off the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Fie

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N32_3Fin
open IGBlueprint.Lib.N34_5Fin hiding off
open IGBlueprint.Lib.N34_5FinPrj

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {F : WPField (sd k).r → PlaneRay}

/-- The winding number is unique. -/
theorem winds_eq {c : Curve} {a : ℂ} {m n : ℤ} (h : c.winds a m) (h' : c.winds a n) : m = n := by
  obtain ⟨-, -, α, hα, h1, h2⟩ := h
  obtain ⟨-, -, β, hβ, h3, h4⟩ := h'
  have h5 := N29_1.arg_lifts_sub_const (A := unitInterval) isPreconnected_Icc hα hβ (fun t ht => ⟨h1 t ht, h3 t ht⟩)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have h6 : (m : ℝ) * fullTurn = n * fullTurn := by linarith
  have h8 : fullTurn ≠ 0 := by unfold fullTurn; positivity
  exact_mod_cast mul_right_cancel₀ h8 h6

/-- The rays from `z` and `a` determine whether `a` is before `u`. -/
theorem lt_det {e e' e₁ e₁' : ℂ → PlaneRay} {S : Set ℂ} {z a : ℂ} (W : World k e e' S) (W₁ : World k e₁ e₁' S) (hz : z ∈ S)
    (ha : a ∈ S) (hu : u ∈ S) (h1 : e z = e₁ z) (h2 : e' z = e₁' z) (h3 : e a = e₁ a) (h4 : e' a = e₁' a) :
    Lt e a u ↔ Lt e₁ a u := by
  have hzu := (det_z W W₁ hz h1 h2 hu).2
  rcases eq_or_ne a u with rfl | hau
  · exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h.1⟩
  rcases eq_or_ne z u with rfl | hzu'
  · exact (det_z W W₁ hz h1 h2 ha).1
  rcases eq_or_ne z a with rfl | hza
  · exact hzu
  have w1 := (windStep k e e' S W z hz a ha u hu hza hzu' hau).2
  have w2 := (windStep k e₁ e₁' S W₁ z hz a ha u hu hza hzu' hau).2
  have e1 : wlk e e' z a = wlk e₁ e₁' z a := by unfold wlk cv pth; rw [h1, h2, h3, h4]
  rw [e1] at w1
  have h5 := winds_eq w1 w2
  by_cases c1 : Lt e z u
  · have c2 := hzu.1 c1
    by_cases c3 : Lt e a u <;> by_cases c4 : Lt e₁ a u <;> simp [c1, c2, c3, c4] at h5 ⊢
  · have c2 : ¬ Lt e₁ z u := fun h => c1 (hzu.2 h)
    by_cases c3 : Lt e a u <;> by_cases c4 : Lt e₁ a u <;> simp [c1, c2, c3, c4] at h5 ⊢

/-- The place of the two seeds. -/
def plc (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (j : ℕ) (a b : ℂ) : Set PlaneField :=
  {h | h ∈ act k u q j ∧ a ∉ points (dsk k u q L R j h) ∧ (b ∉ points (dsk k u q L R j h) ∨ b = u)}

/-- The seed `a` is off the disk and before `b`, and `b` is off the disk or is the target. -/
def ordE (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (j : ℕ) (a b : ℂ) : Set PlaneField :=
  {h | (ctr k h).through a < (ctr k h).through b} ∩ plc k u q L R j a b

theorem plc_known (B : Base k u q L R) (hF : PlaneVersion (sd k) F)
    (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) (a b : ℂ) :
    Known (plaw (sd k)) (readSigma (plaw (sd k)) (wal L R j)) (plc k u q L R j a b) := by
  have hP := isProb_plaw (good B.flow)
  obtain ⟨h1, h2, -⟩ := act_read B hF hf j
  refine (known_iff_recovers h1.1).2 ?_
  obtain ⟨h0, f, hf', hfe⟩ := Recovers.pair h1 h2
  have hm : ∀ p : ℂ, MeasurableSet {x : Bool × Window | p ∈ points x.2} := fun p => by
    have h3 := N2_3.measurableSet_subset_window (isCompact_singleton (x := p))
    simp only [singleton_subset_iff] at h3
    exact measurable_snd h3
  have hs : MeasurableSet {x : Bool × Window | x.1 = true ∧ a ∉ points x.2 ∧ (b ∉ points x.2 ∨ b = u)} :=
    (measurable_fst (measurableSet_singleton true)).inter ((hm a).compl.inter ((hm b).compl.union (MeasurableSet.const _)))
  refine ⟨h0, fun x => decide (f x ∈ {x : Bool × Window | x.1 = true ∧ a ∉ points x.2 ∧ (b ∉ points x.2 ∨ b = u)}),
    measurable_to_bool (by
      have : (fun x => decide (f x ∈ {x : Bool × Window | x.1 = true ∧ a ∉ points x.2 ∧ (b ∉ points x.2 ∨ b = u)})) ⁻¹' {true} =
        f ⁻¹' {x : Bool × Window | x.1 = true ∧ a ∉ points x.2 ∧ (b ∉ points x.2 ∨ b = u)} := by ext x; simp
      rw [this]; exact hf' hs), ?_⟩
  filter_upwards [hfe] with h h3
  rw [h3]
  refine decide_eq_decide.2 ?_
  show (decide (h ∈ act k u q j) = true ∧ a ∉ points (Bw k u q L R j h) ∧ (b ∉ points (Bw k u q L R j h) ∨ b = u)) ↔ _
  rw [decide_eq_true_iff]
  refine and_congr_right fun ha => ?_
  rw [show Bw k u q L R j h = dsk k u q L R j h from ite_eq_left ha]

/-- **The order of the seeds off the disk** is read from the walls, the past and the field off the disk. -/
theorem ord_read (B : Base k u q L R) (hF : PlaneVersion (sd k) F)
    (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) {a b : ℂ}
    (ha : a ∈ dyadicSeeds ⊤) (hb : b ∈ dyadicSeeds ⊤) :
    Recovers (lawAt k u q j) (fun h => (wal L R j h, pst k q j h, N34_5Fin.off k u q L R j h))
      (fun h => decide (h ∈ ordE k u q L R j a b)) := by
  have hP := isProb_plaw (good B.flow)
  have hO := ok_ae B hF j
  have sa := dy_sub (q j) ha
  have sb := dy_sub (q j) hb
  have hk := plc_known B hF hf j a b
  have key : Known (plaw (sd k)) (readSigma (plaw (sd k)) (Seen (wal L R j) (Aw F u q L R j) (sec k L j)))
      ({h | Lt (rays F (π / 2) h) a b} ∩ plc k u q L R j a b) := by
    have hn := N32_2Fin.orderStep B.flow hF a ha b hb
    rcases eq_or_ne b u with hbu | hbu
    · refine ev_known B hF hf j ![a, a] ![π / 2, -π / 2] (fun i => ?_) hn (fun h h' O O' h1 => ?_) hk (ae_of_all _ fun h hh => ⟨hh.1, fun i => ?_⟩)
      · fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact lt_det O.good.world O'.good.world N32_3Fin.Good.mem_z sa sb (h1 0) (h1 1) (h1 2) (h1 3)
      · fin_cases i <;> exact ⟨sa, hh.2.1⟩
    · refine ev_known B hF hf j ![a, b] (fun _ => π / 2) (fun i => Or.inl rfl) hn (fun h h' O O' h1 => ?_) hk
        (ae_of_all _ fun h hh => ⟨hh.1, fun i => ?_⟩)
      · exact lt_congr (h1 2) (h1 3)
      · fin_cases i
        · exact ⟨sa, hh.2.1⟩
        · exact ⟨sb, hh.2.2.resolve_right hbu⟩
  have h1 := seen_read B hF hf j
  have h2 : Recovers (plaw (sd k)) (Seen (wal L R j) (Aw F u q L R j) (sec k L j))
      (fun h => decide (h ∈ {h | Lt (rays F (π / 2) h) a b} ∩ plc k u q L R j a b)) := (known_iff_recovers (N32_3FinSp.seen_aem (act_read B hF hf j).2.2
    (kernelStep B.flow hF (q j) (L j) (R j) (B.left j).2 (B.right j).2).1)).1 key
  refine Recovers.trans h1 ?_
  obtain ⟨a0, f, hf', hfe⟩ := h2
  refine ⟨a0.mono_ac (law_ac j), f, hf', (law_ac j).ae_le ?_⟩
  filter_upwards [hfe, hO] with h h3 O
  rw [h3]
  exact decide_eq_decide.2 (and_congr_left fun _ => O.good.full.thru.lt a sa b sb)

end IGBlueprint.Lib.N36_2Fin.Fie
