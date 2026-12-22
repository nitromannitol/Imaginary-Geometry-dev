import IGBlueprint.Lib.N34_5FinAsmG
import IGBlueprint.Lib.N32_3FinCl
import IGBlueprint.Lib.N30_4FinCodRay

/-!
# Node 34.5, assembly: the survey

`srv`: the inward survey of node 34.2 for the contour with the clock of `ClockStep`. The history at the time of a mark is the number of
the mark, the past and the field off the disk. `Ok`: the deterministic facts. `Ok.act_iff`, `Ok.time`, `Ok.level`: the visits of the
survey are the marks before the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr)

section Survey

variable (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (e : PlaneField → Inward) (g : ℕ → PlaneField → ℤ) (m : ℤ)

abbrev Hst := Option (ℕ × (Curve × Patch))

/-- The clock at the mark `j`. -/
def ck (j : ℕ) (h : PlaneField) : ℝ := clk (ctr k h) (tm k q j h)

def hst (t : ℝ) (h : PlaneField) : Hst :=
  if H : ∃ j, h ∈ act k u q j ∧ ck k q j h = t then
    some (H.choose, (pst k q H.choose h, off k u q L R H.choose h)) else none

def pn (j : ℕ) (h : PlaneField) : ℤ :=
  (L j h).groundIndex + ⌊(moveField ⊤ u 0 h) (unitTest ⊤) / (ordinaryInversion k).r⌋

/-- **The survey.** -/
def srv : InwardSurvey (ordinaryInversion k) PlaneField Hst where
  h := fun h => reduceField (ordinaryInversion k).r (moveField ⊤ u 0 h)
  e := fun h => sph (ctr k h) (e h)
  labels := fun j => q j - u
  history := hst k u q L R
  turn := fun j h => g j h + m
  pin := pn k u L

/-- The word at the mark `j`. -/
def wrd (j : ℕ) (h : PlaneField) : CircleWord := (e h).word (ordinaryInversion k) (lev k q e j h) (g j h + m)

/-- The observation at the mark `j`. -/
def Zc (j : ℕ) (h : PlaneField) : ℝ × Hst × CircleWord :=
  (ck k q j h, some (j, (pst k q j h, off k u q L R j h)), wrd k q e g m j h)

end Survey

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ} {m : ℤ}
  {h : PlaneField}

/-- What holds for almost every field. -/
structure Ok (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (e : PlaneField → Inward) (h : PlaneField) : Prop where
  flow : flowing k
  sites : Sites q u
  geo : Geo k q (L · h) (R · h) (ctr k h)
  fine : Fine k u q (L · h) (R · h) (ctr k h) (e h)
  mono : StrictMono (clk (ctr k h))
  inv : ∀ t, unclk (ctr k h) (clk (ctr k h) t) = t
  chain : (sph (ctr k h) (e h)).chain

theorem ok_ae (s3 : ClockStep) (S : Setup k u q L R e g) : ∀ᵐ h ∂plaw (sd k), Ok k u q L R e h := by
  filter_upwards [S.geo, S.fine] with h h1 h2
  obtain ⟨_, _, _, F, _, _⟩ := h1.world
  obtain ⟨a1, a2, a3⟩ := s3 _ F.area
  exact ⟨S.flow, S.sites, h1, h2, a1, a2, a3 u _ h2.contour⟩

namespace Ok

variable (o : Ok k u q L R e h)
include o

theorem hit (i : ℕ) {t : ℝ} : (ctr k h).η t = q i ↔ t = tm k q i h := by
  obtain ⟨_, _, _, F, _, _⟩ := o.geo.world
  exact ⟨fun h1 => F.once _ (mem_range_self i) t h1, fun h1 => h1 ▸ F.thru.val _ (mem_range_self i)⟩

theorem tm_inj {i j : ℕ} (h1 : tm k q i h = tm k q j h) : i = j :=
  o.sites.dense.2 (((o.hit i).2 rfl).symm.trans ((o.hit j).2 h1))

theorem ck_inj {i j : ℕ} (h1 : ck k q i h = ck k q j h) : i = j := o.tm_inj (o.mono.injective h1)

theorem ck_le {i j : ℕ} : ck k q i h ≤ ck k q j h ↔ tm k q i h ≤ tm k q j h := o.mono.le_iff_le

theorem ck_lt {i j : ℕ} : ck k q i h < ck k q j h ↔ tm k q i h < tm k q j h := o.mono.lt_iff_lt

theorem I_eq : (e h).I = Iio ((ctr k h).through u) := o.fine.contour.1

theorem mem_I {j : ℕ} : tm k q j h ∈ (e h).I ↔ h ∈ act k u q j := by rw [o.I_eq]; rfl

theorem eta_ck (t : ℝ) (ht : t ∈ (e h).I) : (sph (ctr k h) (e h)).η (clk (ctr k h) t) = (ctr k h).η t - u := by
  show (e h).η (unclk _ (clk _ t)) = _
  rw [o.inv]; exact o.fine.contour.2.1 t ht

theorem A_ck (t : ℝ) : (sph (ctr k h) (e h)).A (clk (ctr k h) t) = (e h).A t := by
  show (e h).A (unclk _ (clk _ t)) = _
  rw [o.inv]

/-- The visits of a mark. -/
theorem visits (j : ℕ) : {t ∈ (sph (ctr k h) (e h)).I | (sph (ctr k h) (e h)).η t = q j - u} =
    {t | h ∈ act k u q j ∧ t = ck k q j h} := by
  ext t
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, h2⟩
    rw [o.eta_ck r hr, sub_left_inj] at h2
    have h3 := (o.hit j).1 h2
    subst h3
    exact ⟨o.mem_I.1 hr, rfl⟩
  · rintro ⟨h1, rfl⟩
    have h2 := o.mem_I.2 h1
    refine ⟨⟨_, h2, rfl⟩, ?_⟩
    show (sph _ _).η (clk _ _) = _
    rw [o.eta_ck _ h2, (o.hit j).2 rfl]

theorem act_iff (j : ℕ) : h ∈ (srv k u q L R e g m).active j ↔ h ∈ act k u q j := by
  constructor
  · intro h1
    have h2 : (srv k u q L R e g m).time j h ∈ {t ∈ (sph (ctr k h) (e h)).I | (sph (ctr k h) (e h)).η t = q j - u} := h1.1
    rw [o.visits j] at h2
    exact h2.1
  · intro h1
    show IsLeast {t ∈ (sph (ctr k h) (e h)).I | (sph (ctr k h) (e h)).η t = q j - u} (sInf _)
    have h2 : {t ∈ (sph (ctr k h) (e h)).I | (sph (ctr k h) (e h)).η t = q j - u} = {ck k q j h} := by
      rw [o.visits j]; ext t; exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
    show IsLeast _ (sInf {t ∈ (sph (ctr k h) (e h)).I | (sph (ctr k h) (e h)).η t = q j - u})
    rw [h2, csInf_singleton]
    exact ⟨rfl, fun _ h => (mem_singleton_iff.1 h).ge⟩

theorem time {j : ℕ} (h1 : h ∈ act k u q j) : (srv k u q L R e g m).time j h = ck k q j h := by
  have h2 : (srv k u q L R e g m).time j h ∈ {t ∈ (sph (ctr k h) (e h)).I | (sph (ctr k h) (e h)).η t = q j - u} :=
    ((o.act_iff (g := g) (m := m) j).2 h1).1
  rw [o.visits j] at h2
  exact h2.2

theorem level {j : ℕ} (h1 : h ∈ act k u q j) : (srv k u q L R e g m).s j h = lev k q e j h := by
  show (sph _ _).A _ = _
  rw [o.time h1]; exact o.A_ck _

theorem hst_eq {j : ℕ} (h1 : h ∈ act k u q j) : hst k u q L R (ck k q j h) h = some (j, (pst k q j h, off k u q L R j h)) := by
  have H : ∃ i, h ∈ act k u q i ∧ ck k q i h = ck k q j h := ⟨j, h1, rfl⟩
  unfold hst
  rw [dite_eq_left H]
  have h2 : H.choose = j := o.ck_inj H.choose_spec.2
  rw [h2]

theorem Z_eq {j : ℕ} (h1 : h ∈ act k u q j) : (srv k u q L R e g m).Z j h = Zc k u q L R e g m j h := by
  show ((srv k u q L R e g m).time j h, hst k u q L R ((srv k u q L R e g m).time j h) h,
    (sph (ctr k h) (e h)).word _ ((srv k u q L R e g m).s j h) _) = _
  rw [o.time h1, o.level h1, o.hst_eq h1]; rfl

omit o in
theorem period_eq (hk : flowing k) : (ordinaryInversion k).r = period k ∧ 0 < period k ∧ (Seed.flow k 0 0).r = period k := by
  have h1 : (0 : ℝ) < dual k := div_pos (by norm_num) hk.1
  have h2 : Real.sqrt (dual k) = 4 / Real.sqrt k := by
    unfold dual
    rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 := N28_3.sqrt_facts hk.1
  have hs := h3.1
  have hks : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  have hχ : chi k = (4 - k) / (2 * Real.sqrt k) := by
    show 2 / Real.sqrt k - Real.sqrt k / 2 = _
    field_simp
    nlinarith
  have hp : 0 < period k := by
    unfold period
    rw [hχ]
    exact mul_pos (by positivity) (div_pos (by linarith [hk.2]) (by positivity))
  refine ⟨?_, hp, N29_11Fin.sd_r hk⟩
  show (dual k - 6 + 2) * (π / Real.sqrt (dual k)) = 2 * π * chi k
  rw [h2, hχ]
  unfold dual
  have hk0 := hk.1.ne'
  field_simp
  nlinarith

/-- The field of the survey is the section at the mark. -/
theorem field_eq (j : ℕ) : (srv k u q L R e g m).field j h = fld k u L j h := by
  obtain ⟨h1, h2, h3⟩ := period_eq o.flow
  have hr : 0 < (ordinaryInversion k).r := h1 ▸ h2
  show shift (reduceField (ordinaryInversion k).r (moveField ⊤ u 0 h)).rep ((pn k u L j h : ℝ) * (ordinaryInversion k).r) =
    moveField ⊤ u 0 (shift h ((L j h).groundIndex * (Seed.flow k 0 0).r))
  rw [N21_2.rep_reduce hr, N21_2.canon, N21_2.shift_shift, N30_4FinCod.moveField_shift, h3, ← h1]
  congr 1
  unfold pn
  push_cast
  ring

/-- The gap of the two lifts at a mark. -/
theorem gap {j : ℕ} (h1 : h ∈ act k u q j) :
    (e h).w (lev k q e j h) - (e h).v (lev k q e j h) ∈ Ioo 0 fullTurn := (o.fine.ident j h1).2.2.1

theorem wrd_mem {j : ℕ} (h1 : h ∈ act k u q j) : wrd k q e g m j h ∈ Rcp (ordinaryInversion k).ρ := by
  have h2 := o.gap h1
  unfold fullTurn at h2
  exact mem_rcp ⟨by linarith [h2.1], by linarith [h2.2]⟩

end Ok

end IGBlueprint.Lib.N34_5Fin
