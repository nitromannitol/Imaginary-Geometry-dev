import IGBlueprint.Lib.N65_4FinMe4
import IGBlueprint.Lib.N65_2FinNew
import IGBlueprint.Lib.N57_2FinCev

/-!
# Node 65.4, the lap rule: the poles and the laps

`old_walk`: behind the joint the bank runs along the front of a comparison, and its real points are native for this comparison (65.2). `old_pole`: at inner times the
old banks are not over the pole. `new_contact`: a point of the new part before the foot which is not over the open half-plane is a contact with a positive number, and
it is not over the pole. `new_lap`, `native_lap`: the lap of a contact lies in the interval of `LapRule'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Fusion (rootedArm beforeFoot lap nativeOn oldNativeSheets genuineSheets)
open IGBlueprint.Lib.N65_2Fin (upp gg)
open IGBlueprint.Lib.N57_2Fin (wp wc_wp wp_ne wp_half wc_im)
open IGBlueprint.Lib.N65_3Fin (rest rest_ends rest_old end_end col fits old_nz tl root_arm before_mem lapAt_lapOf)

variable {d : Fusion}

/-- The fronts of the available comparisons are simple curves to the pole. -/
def FrontsOk (d : Fusion) : Prop := ∀ c ∈ radialComparisons d.K d.w d.u, c.available d.K d.w d.g → ∀ s,
  (c.front d.K d.w d.g s).Simple ∧ (c.front d.K d.w d.g s).finish = pole

/-- **An end of the old bank is an end of a front**, with the change of time. -/
theorem old_end (hS : oldNativeSheets d) (s : Side) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ c ∈ radialComparisons d.K d.w d.u, before d c ∧ c.available d.K d.w d.g ∧
      (∃ p ∈ Icc (0 : ℝ) 1, ((oldBanks d s).part x 1).map (coverOut d.u) = (c.front d.K d.w d.g s).part p 1) ∧
      ∀ z ∈ ((oldBanks d s).part x 1).trace, coverOut d.u z ∈ range realPt → nativeOn d c z := by
  obtain ⟨c, hc, hb, ⟨p, hp, e⟩, hn⟩ := hS s x hx
  have hav : c.available d.K d.w d.g := by obtain ⟨T, -, hrep⟩ := id hb; exact hrep.1
  exact ⟨c, hc, hb, hav, ⟨p, hp, e.symm⟩, hn⟩

theorem old_facts (h : Facts d) (s : Side) : (oldBanks d s).Simple ∧ (oldBanks d s).finish = pole ∧ (∀ r ∈ Ioc (0 : ℝ) 1, (oldBanks d s).run r ≠ pt 0) ∧
    ContinuousOn (coverOut d.u) (oldBanks d s).trace :=
  ⟨(h.glue.2.2.1.1.2.1.1.1 s).1, (h.glue.2.2.1.1.2.2.1 s).2, fun r hr hz => old_nz h.glue s ⟨r, ⟨hr.1.le, hr.2⟩, hz⟩,
    fun _ hx => (N59_2Fin.continuousAt_coverOut h.pos fun e' => old_nz h.glue s (e' ▸ hx)).continuousWithinAt⟩

/-- **The old banks are not over the pole.** -/
theorem old_pole (h : Facts d) (hS : oldNativeSheets d) (hF : FrontsOk d) (s : Side) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    coverOut d.u ((oldBanks d s).run x) ≠ pole := by
  obtain ⟨c, hc, -, hav, ⟨p, hp, e⟩, -⟩ := old_end hS s hx
  obtain ⟨hW, hWf⟩ := hF c hc hav s
  obtain ⟨o1, o2, o3, o4⟩ := old_facts h s
  obtain ⟨χ, hχ⟩ := cover_trk h.pos o1 o3 o4 hW hx.1.le hx.2 le_rfl hp.1 hp.2 le_rfl e
  intro he
  have h1 := hχ.runL
  rw [he] at h1
  exact hχ.lt'.ne (hW hp ⟨zero_le_one, le_rfl⟩ (h1.trans hWf.symm))

/-- **Behind the joint** the bank runs along the front of a comparison. -/
theorem old_walk (h : Facts d) (hS : oldNativeSheets d) (hF : FrontsOk d) (e : Side) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    coverOut d.u ((rest d e).run v) ≠ pole ∧ ∃ c ∈ radialComparisons d.K d.w d.u, c.available d.K d.w d.g ∧
      (coverOut d.u ((rest d e).run v) ∈ range realPt → nativeOn d c ((rest d e).run v)) ∧
      ∃ x ∈ Ioo 0 v, ∃ p ∈ Icc (0 : ℝ) 1, ((rest d e).part x 1).map (coverOut d.u) = (c.front d.K d.w d.g (col d e)).part p 1 := by
  have hf := fits h.pos h.glue h.rooted e
  obtain ⟨τ, hτ, e1⟩ := rest_old h.glue e
  have ends : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → ∃ x ∈ Ioo (0 : ℝ) 1, (rest d e).part t 1 = (oldBanks d (col d e)).part x 1 := fun {t} ht => by
    obtain ⟨x, hx, e2⟩ := end_end (oldBanks d (col d e)) hτ ht (by
      rw [← e1]; exact fun e' => ht.2.ne (hf.simple ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ e'))
    rw [← e1] at e2; exact ⟨x, hx, e2⟩
  constructor
  · obtain ⟨x, hx, e2⟩ := ends hv
    have h1 := congrArg Curve.start e2
    rw [N60_4Fin.part_start, N60_4Fin.part_start] at h1
    rw [h1]; exact old_pole h hS hF _ hx
  · have hx : v / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.1, hv.2]⟩
    obtain ⟨x, hx', e2⟩ := ends hx
    obtain ⟨c, hc, -, hav, ⟨p, hp, e3⟩, hn⟩ := old_end hS (col d e) hx'
    rw [← e2] at e3 hn
    refine ⟨c, hc, hav, hn _ ?_, v / 2, ⟨hx.1, by linarith [hv.1]⟩, p, hp, e3⟩
    rw [N60_4Fin.part_tr _ hx.1.le hx.2.le le_rfl]
    exact ⟨v, ⟨by linarith [hv.1], hv.2.le⟩, rfl⟩

/-! ### The new part -/

/-- Whole turns do not change the image. -/
theorem turn_same (h : N65_2Fin.Good d) (w : ℝ) (n : ℤ) : coverOut d.u (wp (gg d (w + n))) = coverOut d.u (wp (gg d w)) := by
  refine (N59_2Fin.coverOut_eq_iff h.pos (wp_ne _) (wp_ne _)).2 ?_
  have h1 : ∃ k : ℤ, (Fusion.side d).sign = k := by
    cases Fusion.side d with
    | left => exact ⟨-1, by norm_num [Side.sign]⟩
    | right => exact ⟨1, by norm_num [Side.sign]⟩
  obtain ⟨k, hk⟩ := h1
  rw [N57_2Fin.wp_up, N57_2Fin.wp_up, N62_7Fin.ex_up, N62_7Fin.ex_up, h.gg_turns, mul_add, Complex.exp_add, hk,
    show Complex.I * (((k : ℝ) * (n : ℝ) * (2 * π) : ℝ) : ℂ) = ((k * n : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The lap is a beginning of the old bank. -/
theorem lap_old (h : Facts d) {z : Sph} (hz : z ∈ (lap d).openTrace) : ∃ x ∈ Ioo (0 : ℝ) 1, (oldBanks d (Fusion.side d)).run x = z := by
  have e : oldBanks d (Fusion.side d) = (lap d).join (tl d) := h.glue.2.2.1.2.2.2.2.2.2.2.1
  have e' : (lap d).finish = (tl d).start := h.glue.2.2.1.2.2.2.1.trans h.glue.2.2.1.2.2.2.2.1.symm
  have hs : (lap d).Simple := h.glue.2.2.1.2.2.2.2.2.2.2.2.1
  obtain ⟨θ, hθ, e1, -⟩ := N60_4Fin.join_split e'
  rw [← e] at e1
  obtain ⟨r, hr, rfl⟩ := hz
  have hrun : ∀ r ∈ Icc (0 : ℝ) 1, (lap d).run r = (oldBanks d (Fusion.side d)).run (θ * r) := fun r hr => by
    rw [← e1]; exact N1_1.part_run _ hθ hr
  have hrI : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
  have h0 : θ ≠ 0 := fun h0 => hr.1.ne (hs ⟨le_rfl, zero_le_one⟩ hrI (by
    rw [hrun 0 ⟨le_rfl, zero_le_one⟩, hrun r hrI, h0, zero_mul, zero_mul]))
  have h1 : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
  exact ⟨θ * r, ⟨mul_pos h1 hr.1, by nlinarith [hr.1, hr.2, hθ.2]⟩, (hrun r hrI).symm⟩

/-- **The contacts of the new part.** -/
theorem new_contact (h : Facts d) (hS : oldNativeSheets d) (hF : FrontsOk d) (e : Side) {t : ℝ} (ht : t ∈ Ioo 0 (beforeFoot d e))
    (hn : coverOut d.u (upp d ((rootedArm d e).run t)) ∉ half) :
    t ∈ (rootedArm d e).lapContacts ∩ Iio (beforeFoot d e) ∧ 0 < (rootedArm d e).number t ∧ coverOut d.u (upp d ((rootedArm d e).run t)) ≠ pole := by
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le (before_mem h.glue e).2⟩
  have hcl : (rootedArm d e).run t ∈ closure half := (root_arm h.rooted e).2.2.2 ⟨t, Ioo_subset_Icc_self ht1, rfl⟩
  have hup : ∀ {x : Sph}, x ∈ half → upp d x ∈ half := fun {x} hx => (N65_3Fin.emb h.glue).2.2.2.2.2.1 ((N63_6Fin.toRight_half _ _).2 hx)
  have hfr : (rootedArm d e).run t ∈ frontier half := by
    rw [N17_2Far.isOpen_half.frontier_eq]
    exact ⟨hcl, fun hx => hn (N57_2Fin.out_half h.pos (hup hx))⟩
  have hB : t ∈ (rootedArm d e).lapContacts ∩ Iio (beforeFoot d e) := ⟨⟨ht1, hfr⟩, ht.2⟩
  have hw : 0 < (rootedArm d e).number t := ((h.glue.1.2.2.2.2.2.2.2.1 e).2 t hB).1
  refine ⟨hB, hw, ?_⟩
  set w := (rootedArm d e).number t with hwd
  have hx : upp d ((rootedArm d e).run t) = wp (gg d w) := by
    rw [← h.good.upp_lap, hwd]; congr 1; exact (lapAt_lapOf hfr hw.ne').symm
  have him : (gg d w).im = 0 := by
    have h1 : 0 ≤ (gg d w).im := by
      have h2 : upp d ((rootedArm d e).run t) ∈ closure half := MapsTo.closure_of_continuousOn (fun _ hx => hup hx) (N65_3Fin.upp_cont h.glue) hcl
      rw [hx] at h2
      have h3 := wc_im (wp_ne (gg d w)) h2
      rwa [wc_wp] at h3
    by_contra hc
    exact hn (hx ▸ N57_2Fin.out_half h.pos (wp_half (lt_of_le_of_ne h1 (Ne.symm hc))))
  have f1 := Int.floor_le w
  have f2 := Int.lt_floor_add_one w
  set v : ℝ := w - (1 + ⌊w⌋) with hv
  have hwv : v + ((1 + ⌊w⌋ : ℤ) : ℝ) = w := by rw [hv]; push_cast; ring
  have himv : (gg d v).im = 0 := by
    have h1 := h.good.gg_turns v (1 + ⌊w⌋)
    rw [hwv] at h1
    rw [h1, Complex.add_im, Complex.ofReal_im, add_zero] at him; exact him
  have hvI : v ∈ Ioo (-1 : ℝ) 0 := by
    refine ⟨lt_of_le_of_ne (by rw [hv]; linarith) fun e0 => h.good.gg_int (-1) ?_, by rw [hv]; linarith⟩
    push_cast; rw [e0]; exact himv
  obtain ⟨x, hx', h2⟩ := lap_old h (h.good.lap_open hvI)
  have h3 := turn_same h.good v (1 + ⌊w⌋)
  rw [hwv] at h3
  rw [hx, h3, ← h2]
  exact old_pole h hS hF _ hx'

theorem lap_arith (σ : Side) {q M : ℝ} (h : σ.sign * q ∈ Ioo (0 : ℝ) 1) : σ.opp.sign * (q + σ.sign * M) ∈ Ioo (-(M + 1)) (-M) := by
  cases σ <;> simp only [Side.sign, Side.opp] at h ⊢ <;> constructor <;> linarith [h.1, h.2]

/-- **The lap of a contact of the new part.** -/
theorem new_lap (hS : genuineSheets d) (e : Side) {t : ℝ} (ht : t ∈ (rootedArm d e).lapContacts ∩ Iio (beforeFoot d e))
    (hr : coverOut d.u (upp d ((rootedArm d e).run t)) ∈ range realPt) {m : ℕ} (hm : (m : ℝ) = 1 + ⌊(rootedArm d e).number t⌋) :
    (Fusion.side d).opp.sign * lapOf (upp d ((rootedArm d e).run t)) ∈ Ioo (-(m + 1 : ℝ)) (-m) := by
  obtain ⟨-, -, h1, h2, -⟩ := (hS.2 e).2 t ⟨ht, hr⟩
  rw [show lapOf (upp d ((rootedArm d e).run t)) = _ from h2, hm]; exact lap_arith _ h1

/-- **The lap of a native point.** -/
theorem native_lap {c : Candidate} {x : Sph} {y : ℝ} (h : nativeOn d c x) (hy : coverOut d.u x = realPt y) :
    0 < (c.direction (coverOut d.u x)).sign * (y - c.root) ∧
      (c.direction (coverOut d.u x)).sign * lapOf x ∈ Ioo (-(((0 : ℕ) : ℝ) + 1)) (-((0 : ℕ) : ℝ)) := by
  obtain ⟨h1, h2⟩ := h
  have h3 : (value (coverOut d.u x)).re = y := by rw [hy]; exact Complex.ofReal_re y
  unfold Candidate.direction at h2 ⊢
  rw [h3] at h1 h2 ⊢
  by_cases hlt : y < c.root
  · simp only [hlt, ite_true, Side.select, Side.sign, Nat.cast_zero] at h2 ⊢
    exact ⟨by linarith, by linarith [h2.2], by linarith [h2.1]⟩
  · have hgt : c.root < y := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h1)
    simp only [hlt, ite_false, Side.select, Side.sign, Nat.cast_zero] at h2 ⊢
    exact ⟨by linarith, by linarith [h2.1], by linarith [h2.2]⟩

end IGBlueprint.Lib.N65_4Fin
