import IGBlueprint.Lib.N11_4SdvLen
import IGBlueprint.Lib.N11_4SglAll
import IGBlueprint.Lib.N11_4ScaKer
import IGBlueprint.Lib.N11_4ScaVal
import IGBlueprint.Lib.N11_4SdoTxt

/-! # Node 11.4, the end of a side: `GoodStepV`

The good set of `GoodStepW` is cut down to the pairs whose remaining wall has at most `4 n + 4` steps (`GoodN`); this holds almost surely (`down_law`).
There the wall of the pass is bounded by the wall of the label (`bed_bdd`), and with it the word of the domain. `goodStepV_all`: **`GoodStepV`**, both walks. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdv
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY view_good)
open IGBlueprint.Lib.N11_4Sge (middle_free GoodB inp inp_eq side_eq)
open IGBlueprint.Lib.N11_4Sca (GoodN meas_GoodN down_law fin_walks side_len bdd₂)
open IGBlueprint.Lib.N7_4 (remCode)
open IGBlueprint.Lib.N11_4Rdd2
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {x y : Curve}

/-- The pairs whose remaining wall has few steps. -/
def few (Φ : Strand A) : Set (Curve × Curve) := if Φ.i then univ else GoodN Φ.s Φ.u (4 * Φ.u.steps.length + 4)

theorem ana_few : Ana (few Φ) := by
  unfold few
  split_ifs
  · exact MeasurableSet.univ.ana
  · exact (meas_GoodN _ _ _).ana

theorem few_ae (hk : ordinary Φ.k) (hp : Φ.p.valid) (h1 : Φ.p.one = none) (hx : x ∈ Φ.mids false) : ∀ᵐ y ∂Φ.pre x, (x, y) ∈ few Φ := by
  unfold few
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · rw [ite_eq_left hi]; exact Eventually.of_forall fun _ => trivial
  · have hn : ¬ Φ.i = true := by rw [hi]; exact Bool.false_ne_true
    have fx := middle_free hx.1 Φ.s
    have hf := fin_walks hk (hp.1 Φ.s) fx
    unfold Strand.pre firstLaw
    rw [ite_eq_right hn, ite_eq_right hn, side_eq h1]
    exact ae_restrict_of_ae ((down_law hk (hp.1 Φ.s) fx).mono fun y h => h.1)

/-- The remaining wall is the one which is read from the pair. -/
theorem rem_beside (hu : Φ.u.valid) (hx : Middle x) {a : Curve} {v : Wall} (B : Beside Φ.s Φ.u x y a v) (hG : (x, y) ∈ GoodB Φ.s Φ.u) :
    remCode Φ.s (inp Φ.s Φ.u (x, y)) = v := by
  have e : inp Φ.s Φ.u (x, y) = (Φ.u.inSide (incident x Φ.s.sign), a) := by
    have := inp_eq hu (middle_free hx Φ.s) B.chord B.simple
    rwa [show a.map (incident x Φ.s.sign).chart = y from B.map] at this
  obtain ⟨⟨-, h2⟩, -⟩ := hG
  rw [e] at h2 ⊢
  exact N8_1Fin.wall_ext h2.1 B.valid h2.2.1 B.steps fun r hr => N7_3Fin.val_eq_of_ae h2.2.2 B.wall hr

/-- **The wall of a pass is bounded by the wall of the label.** -/
theorem bed_bdd (hp : Φ.p.valid) (hx : Middle x) {w : Wall} {φ : SphereMap} (B : BedOf Φ x y w φ) (hG : (x, y) ∈ few Φ) :
    w.bounded (4 * Φ.u.steps.length + 4) (|Φ.u.bottom| + ∑ i, |Φ.u.diff i|) := by
  unfold few at hG
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · obtain ⟨rfl, -⟩ := B.up hi
    exact ⟨(side_len _ _).trans_le (by omega), fun r _ => abs_val_inSide_le _ r⟩
  · have hn : ¬ Φ.i = true := by rw [hi]; exact Bool.false_ne_true
    rw [ite_eq_right hn] at hG
    obtain ⟨a, v, BB, rfl, -⟩ := B.down hi
    have h3 : (remCode Φ.s (inp Φ.s Φ.u (x, y))).steps.length ≤ 4 * Φ.u.steps.length + 4 := hG.2.2.2.1
    rw [rem_beside (hp.1 Φ.s) hx BB hG.1] at h3
    refine bdd₂ hp hx BB (by positivity) (fun r => ?_) h3
    unfold Wall.val
    refine (abs_add_le _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) _)
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _

/-- The domain at the gate has a word like the stroke which has come there. -/
theorem under_bdd (hk : ordinary Φ.k) {t : Side} {w : Wall} {φ : SphereMap} {P : Curve} {c : Cursor} {z b : Curve} {d : ChordData} (hw : w.valid)
    {n : ℕ} {B : ℝ} (hb : w.bounded n B) (U : Under t w φ Φ P c z b d) : d.bounded (4 * n + 2) (|avoid Φ.k| + B + 2) := by
  rw [U.stroke.dom]
  exact U.stroke.gate.bounded _ _ (tidy_bdd hk hw hb U.runs φ)

section
variable {T : Set ((View × (Curve × Curve)) × Curve)} {G₀ G₁ : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {κ₀ : Kernel (View × Curve) Curve}

/-- The good set may be made smaller. -/
theorem bed_cut (H : Geo Φ) (X : Bed Φ T G₀ w φ κ₀) (aG : Ana G₁) (h : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (x, y) ∈ G₁) :
    Bed Φ T (G₀ ∩ G₁) w φ κ₀ where
  law := fun x hx => by
    filter_upwards [X.law x hx, h x hx] with y h1 h2
    exact ⟨⟨h1.1, h2⟩, h1.2⟩
  bed := fun x y hG => X.bed x y hG.1
  anaT := X.anaT
  see := X.see
  seen := X.seen
  anaC := by
    have e : comes Φ (sd Φ) (goodV Φ (G₀ ∩ G₁)) w φ = comes Φ (sd Φ) (goodV Φ G₀) w φ ∩ Prod.fst ⁻¹' goodV Φ G₁ := by
      ext q
      exact ⟨fun ⟨a, b⟩ => ⟨⟨⟨a.1, a.2.1, a.2.2.1.1, a.2.2.2⟩, b⟩, ⟨a.1, a.2.1, a.2.2.1.2, a.2.2.2⟩⟩,
        fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a.1, a.2.1, ⟨a.2.2.1, c.2.2.1⟩, a.2.2.2⟩, b⟩⟩
    rw [e]
    exact X.anaC.inter ((ana_goodV H aG).preimage measurable_fst)
  fin := X.fin
  ker := fun v hv => X.ker v ⟨hv.1, hv.2.1, hv.2.2.1.1, hv.2.2.2⟩

/-- A good point is a point of the arrival, with a bounded word. -/
theorem place_bdd (X : Bed Φ T (G₀ ∩ few Φ) w φ κ₀) (hk : ordinary Φ.k) (hp : Φ.p.valid) (he : Φ.J₁.e = Φ.b) (q : (View × (Curve × Curve)) × Curve)
    (hq : q ∈ goods Φ T (goodV Φ (G₀ ∩ few Φ)) w φ) : ∃ x y d, PlacedW Φ x y q.1.2 q.2 d ∧
      d.bounded (4 * (4 * Φ.u.steps.length + 4) + 2) (|avoid Φ.k| + (|Φ.u.bottom| + ∑ i, |Φ.u.diff i|) + 2) ∧
      q.1.1 = Φ.view x y ∧ κ₀.comap rd meas_rd q = N11_4Sda.awl Φ d := by
  obtain ⟨⟨v, u⟩, m⟩ := q
  obtain ⟨q1, hv, c, z, b, d, U⟩ := hq
  change v ∈ goodV Φ (G₀ ∩ few Φ) at hv
  change Under (sd Φ) (w v) (φ v) Φ (way u m) c z b d at U
  have ev : Φ.view (resX v) (resY Φ.i v) = v := view_good hv
  have B := X.bed _ _ hv.2.2.1 hv.1 hv.2.1 (res_dummy v)
  have S := X.seen (resX v) (resY Φ.i v) u m hv.1 hv.2.1 (res_dummy v)
  rw [ev] at B S
  exact ⟨resX v, resY Φ.i v, d, placed_of hk he hv.1 hv.2.1 B (S q1) U, under_bdd hk B.valid (bed_bdd hp hv.1.1 B hv.2.2.1.2) U, ev.symm,
    X.ker v hv _ _ _ _ _ U⟩

end

/-- **`GoodStepV`**, part 2 of the arrival with bounded words, for both walks. -/
theorem goodStepV_all {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : N11_4Sdo.GoodStepV i k p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL A hA J₀ J₁ hB₀ hB₁ s hb
  refine ⟨80 * L₀, 4 * (4 * (p.wall s).steps.length + 4) + 2, |avoid k| + (|(p.wall s).bottom| + ∑ i, |(p.wall s).diff i|) + 2,
    fun Cp D' D₀ D₁ => ?_⟩
  intro Φ ok
  have hv : ∀ e, (A e).valid Φ.p e Φ.L := hA.used.1.redraw.1
  have G : Geo Φ := N11_4Sdc.geo_of hv hB₀ hB₁ le_rfl ok
  have hD : 40 * Φ.L < Φ.D := by
    have h2 : 80 * L₀ ≤ D' := ok.deep
    show 40 * L₀ < D'
    linarith
  obtain ⟨T, G₀, w, φ, κ₀, X₀⟩ := N11_4Sgc.exists_bed_all (Φ := Φ) hk hp h1 G hD hB₀ hB₁ ok hb
  have X := bed_cut G X₀ ana_few fun x hx => few_ae hk hp h1 hx
  have := X.fin
  exact ⟨κ₀.comap rd meas_rd, goods Φ T (goodV Φ (G₀ ∩ few Φ)) w φ, inferInstance, X.anaT.inter (X.anaC.preimage meas_rd),
    N11_4Sgl.laws X N11_4Sgs.offStep N11_4Sgl.lawStepP hk hp G hD hB₀ hB₁ ok hb, place_bdd X hk hp hB₁.at_⟩

end IGBlueprint.Lib.N11_4Sdv
