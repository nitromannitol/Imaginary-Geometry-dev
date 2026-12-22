import IGBlueprint.Lib.N29_12FinStrip
import IGBlueprint.Lib.N29_11FinPlane

/-!
# Node 29.12: the grid of conic lines

For a plane conic field the ray from the singularity of angle `α` is `con Φ α h`, and `S α` is a
sample of it. The line of height `t` is the lift of index `⌊t / r⌋` of the ray of the reduced angle
`ang p t`. By 29.2 these lines are ordered by height: `ae_grid`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {p : Seed} {Φ : WPField p.r → PlaneRay}

theorem σ_pos (hp : p.good) (hk : p.q < 4) : 0 < p.σ := chi_pos' ⟨hp.1, hk⟩

theorem r_pos (hp : p.good) : 0 < p.r := N21_2.seed_r_pos hp

/-- The conic ray of angle `α`. -/
def con (Φ : WPField p.r → PlaneRay) (α : ℝ) (h : PlaneField) : PlaneRay :=
  Φ (nf p.r 0 (α * p.σ) h)

theorem ae_con (hp : p.good) (hk : p.q < 4) (hΦ : PlaneVersion p Φ) (α : ℝ) :
    ∀ᵐ h ∂plaw p, Nice (con Φ α h) :=
  ae_read hp hΦ 0 _ (Q := fun y => Nice y.1) (ae_nice hp hk)

/-- A measurable sample of the conic ray. -/
structure Smp (p : Seed) (Φ : WPField p.r → PlaneRay) (α : ℝ) (S : PlaneField → Ray) : Prop where
  meas : Measurable S
  sample : RaySample (.plane p.r) p (plaw p) 0 α id S
  seq : ∀ᵐ h ∂plaw p, ∃ j : ℤ, S h = ((con Φ α h).addIndex j).sequence

theorem exists_smp (hp : p.good) (hk : p.q < 4) (hΦ : PlaneVersion p Φ) (α : ℝ) :
    ∃ S, Smp p Φ α S := by
  obtain ⟨S, h1, h2, h3⟩ := exists_sample hp hΦ 0 α
  refine ⟨S, h1, h2, ?_⟩
  have hc := ae_read hp hΦ 0 (α * p.σ)
    (Q := fun y => ∃ i : ℤ, (y.1.addIndex i).aligned p y.2.rep) (ae_entrance_aligned hp)
  have hr := r_pos hp
  filter_upwards [h3, hc, ae_con hp hk hΦ α] with h h4 ⟨i, h5⟩ hn
  set H := moveField (⊤ : Window) 0 (α * p.σ) h with hH
  set m := ⌊H (unitTest ⊤) / p.r⌋
  have hrep : shift (nf p.r 0 (α * p.σ) h).rep ((m : ℝ) * p.r) = H := by
    change shift (reduceField p.r H).rep ((m : ℝ) * p.r) = H
    rw [N21_2.rep_reduce hr, N21_2.canon, N25_2Pin.shift_shift]
    have hm : ((-m : ℤ) : ℝ) * p.r + (m : ℝ) * p.r = 0 := by push_cast; ring
    rw [hm, N25_2Pin.shift_zero]
  have hal := N29_1.aligned_add_int
    (N24_5Ray.atTip_of_generated (fun T => (hn.full.can.2 T).1) 0).1 h5 m
  change ((con Φ α h).addIndex (i + m)).aligned _
    (shift (nf p.r 0 (α * p.σ) h).rep ((m : ℝ) * p.r)) at hal
  rw [hrep] at hal
  exact ⟨i + m, h4 _ hal⟩

theorem fits_conic (hp : p.good) : (Background.plane p.r).fits p := by
  refine ⟨Or.inr ⟨rfl, rfl, r_pos hp⟩, ?_, fun _ => rfl⟩
  rw [show points (Background.plane p.r).U = univ from rfl]
  exact isConnected_univ

/-- The lift of index `i` of the ray of angle `α`. -/
def lf (p : Seed) (S : ℝ → PlaneField → Ray) (h : PlaneField) (α : ℝ) (i : ℤ) : ℝ → ℂ :=
  (Passage.logLine ⊤ (S α h) p α i).pos

theorem lf_eq {S : ℝ → PlaneField → Ray} {h : PlaneField} {α : ℝ} {j : ℤ}
    (hn : Nice (con Φ α h)) (hj : S α h = ((con Φ α h).addIndex j).sequence) (i : ℤ) :
    lf p S h α i = line (con Φ α h) (j + i) := by
  unfold lf
  rw [hj, N29_1.logLine_pos (logProps hn).toTipProps j i ⊤ rfl]; rfl

theorem lf_deck {S : ℝ → PlaneField → Ray} {h : PlaneField} {α : ℝ} (i n : ℤ) (s : ℝ) :
    lf p S h α (i + n) s = deck n (lf p S h α i s) := by
  show deck (i + n) _ = deck n (deck i _)
  unfold deck; push_cast; ring

variable {S : ℝ → PlaneField → Ray}

/-- Lines of two close angles alternate (29.2). -/
theorem ae_pair (h29 : Frozen29_2) (hp : p.good) (hk : p.q < 4) (hΦ : PlaneVersion p Φ)
    (hS : ∀ α, Smp p Φ α (S α)) {α β : ℝ} (hαβ : β - α ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ h ∂plaw p, ∀ i : ℤ, downSet (lf p S h α i) ⊆ downSet (lf p S h β i) ∧
      downSet (lf p S h β i) ⊆ downSet (lf p S h α (i + 1)) := by
  have := isProb_plaw hp
  have hγ : Measurable fun h : PlaneField => (![S α h, S β h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (hS α).meas
      · exact (hS β).meas
  have h1 := h29 p (plaw p) ![α, β] id (fun h => ![S α h, S β h]) hp hk
    ⟨fits_conic hp, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact (hS α).sample
      · exact (hS β).sample, indep_graph measurable_id hγ⟩ hαβ
  filter_upwards [h1, (hS α).seq, (hS β).seq, ae_con hp hk hΦ α, ae_con hp hk hΦ β]
    with h h2 ⟨i, hi⟩ ⟨j, hj⟩ hx hy
  have h3 : range (lf p S h β 0) ⊆ closure (upSet (lf p S h α 0)) ∩
      closure (downSet (lf p S h α 1)) := h2
  rw [lf_eq hx hi, lf_eq hx hi, lf_eq hy hj, add_zero, add_zero] at h3
  have h4 := alt_of_between hy hx h3
  intro n
  rw [lf_eq hx hi, lf_eq hx hi, lf_eq hy hj]
  have h5 := h4 (i + n)
  rw [show i + n + (j - i) = j + n by ring, add_assoc] at h5
  exact h5

/-- The reduced angle and the index of a height. -/
def ang (p : Seed) (t : ℝ) : ℝ := Int.fract (t / p.r) * p.r / p.σ
def idx (p : Seed) (t : ℝ) : ℤ := ⌊t / p.r⌋

theorem ang_idx (hp : p.good) (hk : p.q < 4) (t : ℝ) : ang p t * p.σ + idx p t * p.r = t := by
  unfold ang idx
  rw [div_mul_cancel₀ _ (σ_pos hp hk).ne', ← add_mul, Int.fract_add_floor,
    div_mul_cancel₀ _ (r_pos hp).ne']

theorem ang_add (hp : p.good) (t : ℝ) (n : ℤ) : ang p (t + n * p.r) = ang p t := by
  unfold ang
  rw [add_div, mul_div_cancel_right₀ _ (r_pos hp).ne', Int.fract_add_intCast]

theorem idx_add (hp : p.good) (t : ℝ) (n : ℤ) : idx p (t + n * p.r) = idx p t + n := by
  unfold idx
  rw [add_div, mul_div_cancel_right₀ _ (r_pos hp).ne', Int.floor_add_intCast]

theorem ang_mem (hp : p.good) (hk : p.q < 4) (t : ℝ) : ang p t ∈ Ico 0 (p.r / p.σ) := by
  have h1 := r_pos hp
  have h2 := σ_pos hp hk
  have h3 := Int.fract_nonneg (t / p.r)
  have h4 := Int.fract_lt_one (t / p.r)
  exact ⟨by unfold ang; positivity, div_lt_div_of_pos_right (by nlinarith) h2⟩

/-- The line of height `t`. -/
def pl (p : Seed) (S : ℝ → PlaneField → Ray) (h : PlaneField) (t : ℝ) : ℝ → ℂ :=
  lf p S h (ang p t) (idx p t)

/-- **The lines are ordered by height.** -/
theorem ae_grid (h29 : Frozen29_2) (hp : p.good) (hk : p.q < 4) (hΦ : PlaneVersion p Φ)
    (hS : ∀ α, Smp p Φ α (S α)) {T : Set ℝ} (hT : T.Countable)
    (hTr : ∀ t ∈ T, ∀ n : ℤ, t + n * p.r ∈ T) :
    ∀ᵐ h ∂plaw p, Grid p.r T (pl p S h) := by
  have hr := r_pos hp
  have hσ := σ_pos hp hk
  have hrσ : 0 < p.r / p.σ := div_pos hr hσ
  have a1 : ∀ᵐ h ∂plaw p, ∀ t ∈ T, Nice (con Φ (ang p t) h) ∧
      ∃ j : ℤ, S (ang p t) h = ((con Φ (ang p t) h).addIndex j).sequence :=
    (ae_ball_iff hT).2 fun t _ => (ae_con hp hk hΦ _).and (hS _).seq
  have a2 : ∀ᵐ h ∂plaw p, ∀ t ∈ T, ∀ i : ℤ,
      downSet (lf p S h (ang p t) i) ⊆ downSet (lf p S h (ang p t) (i + 1)) :=
    (ae_ball_iff hT).2 fun t _ => (ae_pair h29 hp hk hΦ hS (α := ang p t)
      (β := ang p t + p.r / p.σ / 2) ⟨by linarith, by linarith⟩).mono
        fun h h1 i => (h1 i).1.trans (h1 i).2
  have a3 : ∀ᵐ h ∂plaw p, ∀ t ∈ T, ∀ t' ∈ T, ang p t < ang p t' → ∀ i : ℤ,
      downSet (lf p S h (ang p t) i) ⊆ downSet (lf p S h (ang p t') i) ∧
      downSet (lf p S h (ang p t') i) ⊆ downSet (lf p S h (ang p t) (i + 1)) := by
    refine (ae_ball_iff hT).2 fun t _ => (ae_ball_iff hT).2 fun t' _ => ?_
    by_cases h : ang p t < ang p t'
    · have h1 := (ang_mem hp hk t).1
      have h2 := (ang_mem hp hk t').2
      exact (ae_pair h29 hp hk hΦ hS ⟨by linarith, by linarith⟩).mono fun _ h3 _ => h3
    · exact ae_of_all _ fun _ h' => absurd h' h
  filter_upwards [a1, a2, a3] with h b1 b2 b3
  have hmono : ∀ t ∈ T, Monotone fun i : ℤ => downSet (lf p S h (ang p t) i) := fun t ht =>
    monotone_int_of_le_succ (b2 t ht)
  refine ⟨hr, fun t ht => ?_, fun t ht t' ht' htt => ?_, hTr, fun t _ n s => ?_⟩
  · obtain ⟨h1, j, h2⟩ := b1 t ht
    show ProperLine (lf p S h (ang p t) (idx p t))
    rw [lf_eq h1 h2]; exact properLine h1 _
  · show downSet (lf p S h (ang p t) (idx p t)) ⊆ downSet (lf p S h (ang p t') (idx p t'))
    have e1 := ang_idx hp hk t
    have e2 := ang_idx hp hk t'
    have hle : idx p t ≤ idx p t' := Int.floor_le_floor (div_le_div_of_nonneg_right htt hr.le)
    rcases lt_trichotomy (ang p t) (ang p t') with h1 | h1 | h1
    · exact ((b3 t ht t' ht' h1 _).1).trans (hmono t' ht' hle)
    · rw [h1]; exact hmono t' ht' hle
    · have hlt : idx p t < idx p t' := by
        refine lt_of_le_of_ne hle fun h2 => ?_
        rw [h2] at e1
        nlinarith
      exact ((b3 t' ht' t ht h1 _).2).trans (hmono t' ht' (by omega))
  · show lf p S h (ang p (t + n * p.r)) (idx p (t + n * p.r)) s = _
    rw [ang_add hp, idx_add hp, lf_deck]; rfl

/-- The projection of the line of height `t`. -/
theorem ex_pl {h : PlaneField} {t : ℝ} (hn : Nice (con Φ (ang p t) h))
    (hj : ∃ j : ℤ, S (ang p t) h = ((con Φ (ang p t) h).addIndex j).sequence) :
    ex (pl p S h t) = pos (con Φ (ang p t) h) 0 := by
  obtain ⟨j, hj⟩ := hj
  show ex (lf p S h _ _) = _
  rw [lf_eq hn hj, ← prj_zero, prj_line hn]

theorem shift_move (z : ℂ) (c d : ℝ) (h : PlaneField) :
    shift (moveField ⊤ z c h) d = moveField ⊤ z (c + d) h := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, moveField_apply (maps_top z), moveField_apply (maps_top z)]
  ring

/-- The conic ray depends on the angle only through the height modulo `r`. -/
theorem con_ang (hp : p.good) (hk : p.q < 4) (α : ℝ) (h : PlaneField) :
    con Φ (ang p (α * p.σ)) h = con Φ α h := by
  unfold con
  have h1 := ang_idx hp hk (α * p.σ)
  have h2 : nf p.r 0 (α * p.σ) h = nf p.r 0 (ang p (α * p.σ) * p.σ) h := by
    unfold nf
    rw [← reduce_shift_int p.r (moveField ⊤ 0 (ang p (α * p.σ) * p.σ) h) (idx p (α * p.σ)),
      shift_move, h1]
  rw [h2]

end IGBlueprint.Lib.N29_12Fin
