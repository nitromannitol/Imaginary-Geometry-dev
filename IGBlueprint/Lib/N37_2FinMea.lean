import IGBlueprint.Lib.N37_2FinCho
import IGBlueprint.Lib.N30_4FinSMe
import IGBlueprint.Lib.N30_4FinOwHTip
import IGBlueprint.Lib.N27_1FinEdg
import IGBlueprint.Lib.N30_4FinOwGB

/-!
# Node 37.2: the good tips

`Pg`: the first piece in the cap at a tip is the cap graph without forces of the field, and the field minus the mean without forces
vanishes at the bank. `Gd`: if the mark is off the tip, this holds in all small caps. It depends on the past and on the field near
the tip only (`gd_past`, `gd_field`), and it is the trace of a Borel set (`exists_gd`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.PlaneTurn N22_1Fin N30_4FinSMe

/-- The first piece at the tip is the cap graph without forces, and the field vanishes at the bank. -/
def Pg (p : Seed) {B : Window} (z : ℂ) (θ R : ℝ) (e : PlaneRay) (h : Fld B) (s : ℝ) : Prop :=
  (e.tipChart p s R).cut (e.inward s) = capGraph p.q (.bare, R, ⟨hCap (2 * R), e.capField p s R z θ h⟩) ∧
    Nice (2 * R) (cen p.q (2 * R) (e.capField p s R z θ h))

/-- The tip at the time `s` is good if the mark is off the tip. -/
def Gd (p : Seed) {B : Window} (z : ℂ) (θ : ℝ) (e : PlaneRay) (h : Fld B) (s : ℝ) : Prop :=
  e.X s ∈ Ioo 0 (2 * π) → ∀ᶠ j in atTop, Pg p z θ (rad j) e h s

variable (p : Seed)

theorem exists_pg (hG : Measurable (capGraph p.q)) (B : Window) (z : ℂ) (θ : ℝ) {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) :
    ∃ S : Set (PlaneRay × Fld B × ℝ), MeasurableSet S ∧ ∀ (e : PlaneRay) (h : Fld B) (s : ℝ), Rr e s → Maps p B z R e s →
      ((e, h, s) ∈ S ↔ Pg p z θ R e h s) := by
  let Ω := {x : PlaneRay × Fld B × ℝ // Rr x.1 x.2.2 ∧ Maps p B z R x.1 x.2.2}
  have he : Measurable fun ω : Ω => ω.1.1 := measurable_fst.comp measurable_subtype_coe
  have hs : Measurable fun ω : Ω => ω.1.2.2 := (measurable_snd.comp measurable_snd).comp measurable_subtype_coe
  have hh : Measurable fun ω : Ω => ω.1.2.1 := (measurable_fst.comp measurable_snd).comp measurable_subtype_coe
  have hr : ∀ ω : Ω, Rr ω.1.1 ω.1.2.2 := fun ω => ω.2.1
  have h1 : Measurable fun ω : Ω => ω.1.1.capField p ω.1.2.2 R z θ ω.1.2.1 :=
    measurable_pair (F := fun k (ω : Ω) => ω.1.1.capField p ω.1.2.2 R z θ k)
      (measurable_capField p he hs hr hR hR' z θ fun ω => ω.2.2) hh
  have hpt := (N5_3Fin.measurable_mkPatch (hCap (2 * R))).comp h1
  have h3 : Measurable fun ω : Ω => capGraph p.q (.bare, R, ⟨hCap (2 * R), ω.1.1.capField p ω.1.2.2 R z θ ω.1.2.1⟩) :=
    hG.comp ((measurable_const (a := Word.bare)).prodMk ((measurable_const (a := R)).prodMk hpt))
  have h6 : MeasurableSet {ω : Ω | Pg p z θ R ω.1.1 ω.1.2.1 ω.1.2.2} :=
    (measurableSet_eq_fun (measurable_cut p he hs hr hR hR') h3).inter
      (((measurable_cen p.q (2 * R)).comp h1) (measurableSet_nice (2 * R)))
  obtain ⟨S, hS, hSe⟩ := h6
  exact ⟨S, hS, fun e h s h7 h8 => Set.ext_iff.1 hSe ⟨(e, h, s), h7, h8⟩⟩

/-- **The good tips form a Borel set.** -/
theorem exists_gd (hG : Measurable (capGraph p.q)) (B : Window) (z : ℂ) (θ : ℝ) :
    ∃ S : Set (PlaneRay × Fld B × ℝ), MeasurableSet S ∧ ∀ (e : PlaneRay) (h : Fld B) (s : ℝ), Rr e s → e.η s + z ∈ points B →
      ((e, h, s) ∈ S ↔ Gd p z θ e h s) := by
  have hS : ∀ j : ℕ, ∃ S : Set (PlaneRay × Fld B × ℝ), MeasurableSet S ∧ (8 * rad j < 1 →
      ∀ (e : PlaneRay) (h : Fld B) (s : ℝ), Rr e s → Maps p B z (rad j) e s →
        ((e, h, s) ∈ S ↔ Pg p z θ (rad j) e h s)) := fun j => by
    by_cases hj : 8 * rad j < 1
    · obtain ⟨S, h1, h3⟩ := exists_pg p hG B z θ (rad_pos j) hj
      exact ⟨S, h1, fun _ => h3⟩
    · exact ⟨∅, MeasurableSet.empty, fun h => absurd h hj⟩
  choose S hSm hSe using hS
  have hX : ∃ X : Set (PlaneRay × Fld B × ℝ), MeasurableSet X ∧ ∀ (e : PlaneRay) (h : Fld B) (s : ℝ), Rr e s →
      ((e, h, s) ∈ X ↔ e.X s ∈ Ioo 0 (2 * π)) := by
    let Ω := {x : PlaneRay × Fld B × ℝ // Rr x.1 x.2.2}
    have h1 := (measurable_angles (Ω := Ω) (e := fun ω => ω.1.1) (s := fun ω => ω.1.2.2)
      (measurable_fst.comp measurable_subtype_coe) ((measurable_snd.comp measurable_snd).comp measurable_subtype_coe)
      fun ω => ω.2).2
    obtain ⟨X, hX, hXe⟩ := h1 (measurableSet_Ioo (a := 0) (b := 2 * π))
    exact ⟨X, hX, fun e h s hr => Set.ext_iff.1 hXe ⟨(e, h, s), hr⟩⟩
  obtain ⟨X, hXm, hXe⟩ := hX
  refine ⟨{x | x ∈ X → ∀ᶠ j in atTop, x ∈ S j}, hXm.imp ?_, fun e h s hr hB => ?_⟩
  · simp only [eventually_atTop, ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hSm j
  · refine imp_congr (hXe e h s hr) (eventually_congr ?_)
    filter_upwards [ev_maps hr p hB, ev_eight] with j h1 h2 using hSe j h2 _ _ _ hr h1

variable {p} {z : ℂ} {θ : ℝ} {s : ℝ}

/-- Only the past counts. -/
theorem gd_past {B : Window} {a b : PlaneRay} {T : ℝ} (ha : Rr a s) (hb : Rr b s) (hg : a.geometricTo T) (hT : s < T)
    (h : SamePast a b T) (k : Fld B) : Gd p z θ a k s ↔ Gd p z θ b k s := by
  have hX : a.X s = b.X s := h.X (mem_Iic.2 hT.le)
  unfold Gd
  rw [hX]
  refine imp_congr_right fun _ => eventually_congr ?_
  filter_upwards [ev_time ha hg hT p (sub_pos.2 hT), ev_eight] with j h1 h2
  have h3 : SamePast a b s := h.mono hT.le
  unfold Pg
  rw [(cut_congr ha hb p (rad_pos j) h2 (h.mono (by linarith))).2, (capField_congr h3 p (rad j) z θ k).2]

/-- Only the field near the tip counts. -/
theorem gd_field {U B : Window} {e : PlaneRay} (hr : Rr e s) (hB : B ≤ U) (hs : e.η s + z ∈ points B) (h : Fld U) :
    Gd p z θ e (restrictField B h) s ↔ Gd p z θ e h s := by
  refine imp_congr_right fun _ => eventually_congr ?_
  filter_upwards [ev_maps hr p hs, ev_eight] with j h1 h2
  unfold Pg
  rw [← capField_restrict hr.tip.1 p (rad_pos j) h2 hB z θ h1 h]

/-! ### The mark -/

theorem lo_ne {e : PlaneRay} (hX : e.X s ∈ Ioo 0 (2 * π)) : N30_4FinOwG.Lo (-e.U s) (-e.V s) p.ρ ≠ 0 := by
  intro h0
  set o := e.tipChart p s 0 with ho
  have hz : 0 < o.z.im := by show 0 < (tz e s).im; rw [tz_im]; exact one_pos
  have hne : cis (-e.V s) ≠ o.poleImage := v_ne_pole p 0 (0 : Fin 1)
  have hn : ‖cis (-e.V s)‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I _
  have h1 : (o.inv (cis (-e.V s))).re = 0 := h0
  have h2 := N27_1Fin.im_inv_nonneg hz hn.le hne
  have h3 := N24_1Fin.f_inv hz hne
  have h4 : (o.inv (cis (-e.V s))).im = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) h2
    have h5 := N24_1Fin.f_mem_D hz h
    rw [h3] at h5
    have h6 : ‖cis (-e.V s)‖ < 1 := by simpa [D] using h5
    linarith
  have h5 : o.inv (cis (-e.V s)) = 0 := Complex.ext h1 h4
  rw [h5] at h3
  have hz0 : o.z ≠ 0 := fun h => by simp [h] at hz
  have h6 : o.f 0 = cis (-e.U s) := by
    show cis (-e.U s) * star o.z / o.z * (0 - o.z) / (0 - star o.z) = _
    have : star o.z ≠ 0 := star_ne_zero.2 hz0
    field_simp
    ring
  rw [h6] at h3
  unfold cis at h3
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  have h7 : -e.U s = -e.V s + n * (2 * π) := by
    have h8 : ((-e.U s : ℝ) : ℂ) * Complex.I = ((-e.V s + n * (2 * π) : ℝ) : ℂ) * Complex.I := by
      rw [hn]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h8
  have h8 : e.X s = n * (2 * π) := by unfold PlaneRay.V at h7; linarith
  rw [h8] at hX
  have hπ : 0 < 2 * π := by positivity
  have h9 : (0 : ℝ) < n := (mul_pos_iff_of_pos_right hπ).1 hX.1
  have h10 : (n : ℝ) < 1 := by have := hX.2; nlinarith
  have h11 : 0 < n := by exact_mod_cast h9
  have h12 : n < 1 := by exact_mod_cast h10
  omega

theorem ev_fs {e : PlaneRay} (hX : e.X s ∈ Ioo 0 (2 * π)) : ∀ᶠ j in atTop, 4 * rad j ≤ |N30_4FinOwG.Lo (-e.U s) (-e.V s) p.ρ| := by
  filter_upwards [ev_rad (c := |N30_4FinOwG.Lo (-e.U s) (-e.V s) p.ρ| / 4) (by have := abs_pos.2 (lo_ne (p := p) hX); positivity)]
    with j hj
  linarith

end IGBlueprint.Lib.N37_2Fin
