import IGBlueprint.Lib.N28_2FinPerLand
import IGBlueprint.Lib.N28_2P4
import IGBlueprint.Lib.N28_2P10Hit
import IGBlueprint.Lib.N28_2P10Zero

/-!
# Node 28.2, piece P10: after every return the conical ray returns again at once

A first return `τ` of the whole-plane ray, after a rational time `q`, to its past up to `q` is the first collision of the
force after `q`: an earlier collision would be a contact, and either an earlier return or the end of a loop, which would
separate the point `η τ` from the future (`first_of_return`). Collisions accumulate after `τ` (`ae_accumulate`), and
each of them gives a contact right before it (`contact_of_zero`), which cannot be with the simple piece after `τ`. The
statement `Rec` reads the path up to `E` only, so it passes to every ray of a sheet up to each of its exits (`ae_exits`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P10

open IGBlueprint.Lib.N28_1Fin (GoodPlane ae_goodPlane ae_interior repeat_sep collision_of_repeat)
open IGBlueprint.Lib.N28_2P4 (loop_of_plane past exitTime_congr)
open IGBlueprint.Lib.N28_2Fin (Fine ae_fine low_alive)
open IGBlueprint.Lib.N25_6Fin (Alive)

/-! ### The whole-plane ray -/

/-- After every first return before `E` there are contacts with the past arbitrarily soon. -/
def Rec (Y : ℝ → ℂ) (E : ℝ) : Prop :=
  ∀ (q : ℚ) (τ : ℝ), (q : ℝ) < τ → τ < E → (∃ w ≤ (q : ℝ), Y w = Y τ) →
    (∀ v ∈ Ioo (q : ℝ) τ, ∀ w ≤ (q : ℝ), Y w ≠ Y v) → ∀ δ > 0, ∃ v ∈ Ioo τ (τ + δ), v ≤ E ∧ ∃ w ≤ τ, Y w = Y v

theorem Rec.congr {Y Y' : ℝ → ℂ} {E : ℝ} (hY : ∀ t ≤ E, Y' t = Y t) (h : Rec Y E) : Rec Y' E := by
  intro q τ hq hτ ⟨w, hw, he⟩ hno δ hδ
  have hqE := hq.trans hτ
  rw [hY w (hw.trans hqE.le), hY τ hτ.le] at he
  obtain ⟨v, hv, hvE, w', hw', he'⟩ := h q τ hq hτ ⟨w, hw, he⟩ (fun v hv w hw => by
    have := hno v hv w hw
    rwa [hY w (hw.trans hqE.le), hY v (hv.2.trans hτ).le] at this) δ hδ
  exact ⟨v, hv, hvE, w', hw', by rwa [hY w' (hw'.trans hτ.le), hY v hvE]⟩

theorem mem_outer_of_closure {C : Set ℂ} (hC : IsClosed C) {z : ℂ} (hz : z ∈ closure (outer C)) (h : z ∉ C) :
    z ∈ outer C := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hC.isOpen_compl z h
  obtain ⟨w, ⟨U, h1, h2, h3, h4⟩, hwz⟩ := Metric.mem_closure_iff.1 hz r hr
  exact ⟨U ∪ ball z r, union_subset h1 hb, h2.union w h3 (mem_ball'.2 hwz) (convex_ball z r).isPreconnected,
    Or.inr (mem_ball_self hr), fun hbd => h4 (hbd.subset subset_union_left)⟩

variable {e : PlaneRay}

/-- Short pieces of the ray are simple. -/
theorem exists_simple (h : GoodPlane e) (m t : ℝ) :
    ∃ δ > 0, ∀ u v, m ≤ u → v ≤ t → v - u < δ → InjOn e.η (Icc u v) := by
  obtain ⟨l, hl, hi, hle⟩ := h.lift
  obtain ⟨δ, hδ, hs⟩ := repeat_sep (m := m) (t := t) hl.continuousOn hi.injOn fun s _ => hle s
  refine ⟨δ, hδ, fun u v hu hv huv x hx y hy he => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · linarith [hs x y (hu.trans hx.1) h1 (hy.2.trans hv) he, hx.1, hy.2]
  · linarith [hs y x (hu.trans hy.1) h1 (hx.2.trans hv) he.symm, hy.1, hx.2]

/-- A collision right after a rational time without collision gives a repeat. -/
theorem repeat_of_zero (h : GoodPlane e) (hX : ∀ c : ℚ, e.X c ∈ Ioo 0 (2 * π)) {r : ℚ} {v : ℝ} (hrv : (r : ℝ) < v)
    (hv : Zero e v) (hi : InjOn e.η (Icc r v)) : ∃ t ∈ Ioc (r : ℝ) v, ∃ w ≤ (r : ℝ), e.η w = e.η t := by
  obtain ⟨t, ht, h1⟩ := contact_of_zero h hrv (hX r) hv hi
  rcases h1 with h1 | ⟨w, hw, h1⟩
  · exact absurd h1 (h.ne t)
  · exact ⟨t, ht, w, hw, h1⟩

/-- **A first return is the first collision** after the rational time. -/
theorem first_of_return (h : GoodPlane e) (hX : ∀ c : ℚ, e.X c ∈ Ioo 0 (2 * π)) {q : ℚ} {τ : ℝ}
    (hr : ∃ w ≤ (q : ℝ), e.η w = e.η τ) (hno : ∀ v ∈ Ioo (q : ℝ) τ, ∀ w ≤ (q : ℝ), e.η w ≠ e.η v) :
    ∀ v ∈ Ico (q : ℝ) τ, ¬ Zero e v := by
  intro v hv h0
  rcases hv.1.eq_or_lt with h1 | h1
  · have := hX q
    rcases h0 with h0 | h0 <;> rw [← h1] at h0 <;> rw [h0] at this
    · exact lt_irrefl _ this.1
    · exact lt_irrefl _ this.2
  obtain ⟨δ, hδ, hs⟩ := exists_simple h q τ
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt h1 (show v - δ < v by linarith))
  have hqr := (le_max_left _ _).trans_lt hr1
  have hδr := (le_max_right _ _).trans_lt hr1
  obtain ⟨t, ht, w, hw, he⟩ := repeat_of_zero h hX hr2 h0 (hs r v hqr.le hv.2.le (by linarith))
  have htτ : t < τ := ht.2.trans_lt hv.2
  have hqt : (q : ℝ) < t := hqr.trans ht.1
  have hwq : (q : ℝ) < w := by
    by_contra! h2
    exact hno t ⟨hqt, htτ⟩ w h2 he
  have hwt : w < t := hw.trans_lt ht.1
  -- the loop from `w` to `t` separates the past from the future
  obtain ⟨h2, h3⟩ := loop_of_plane h hwt he
  obtain ⟨w₀, hw₀, he₀⟩ := hr
  have hC : IsClosed (e.η '' Icc w t) :=
    (isCompact_Icc.image (N28_1Fin.continuous_eta h)).isClosed
  have h4 : e.η τ ∉ e.η '' Icc w t := by
    rintro ⟨x, hx, hxe⟩
    exact hno x ⟨hwq.trans_le hx.1, hx.2.trans_lt htτ⟩ w₀ hw₀ (he₀.trans hxe.symm)
  refine disjoint_left.1 h2 ?_ (mem_outer_of_closure hC (h3 τ htτ.le) h4)
  exact mem_insert_of_mem _ ⟨w₀, hw₀.trans hqt.le, he₀⟩

theorem rec_of_plane (h : GoodPlane e) (hX : ∀ c : ℚ, e.X c ∈ Ioo 0 (2 * π))
    (hacc : ∀ (r : ℚ) (T : ℝ), (r : ℝ) ≤ T → Zero e T → (∀ v ∈ Ico (r : ℝ) T, ¬ Zero e v) →
      ∀ δ > 0, ∃ v ∈ Ioo T (T + δ), Zero e v) (E : ℝ) : Rec e.η E := by
  intro q τ hqτ hτE hr hno δ hδ
  have hz : Zero e τ := by
    obtain ⟨w, hw, he⟩ := hr
    exact collision_of_repeat h (hw.trans_lt hqτ) he
  obtain ⟨d, hd, hs⟩ := exists_simple h τ E
  obtain ⟨v, hv, h0⟩ := hacc q τ hqτ.le hz (first_of_return h hX hr hno) (min δ (min d (E - τ)))
    (lt_min hδ (lt_min hd (sub_pos.2 hτE)))
  have h1 : v < τ + δ := hv.2.trans_le (by gcongr; exact min_le_left _ _)
  have h2 : v < τ + d := hv.2.trans_le (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have h3 : v < τ + (E - τ) := hv.2.trans_le (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _))
  have hvE : v ≤ E := by linarith
  have hi := hs τ v le_rfl hvE (by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hv.1
  obtain ⟨t, ht, w, hw, he⟩ := repeat_of_zero h hX hr2 h0 (hi.mono (Icc_subset_Icc_left hr1.le))
  refine ⟨t, ⟨hr1.trans ht.1, ht.2.trans_lt h1⟩, ht.2.trans hvE, w, ?_, he⟩
  by_contra! hlt
  exact (hw.trans_lt ht.1).ne (hi ⟨hlt.le, hw.trans hr2.le⟩ ⟨(hr1.trans ht.1).le, ht.2⟩ he)

theorem ae_rec_plane {p : Seed} (hp : p.good) (hq : p.q < 4) (hc : p.ρ < avoid p.q) :
    ∀ᵐ e ∂p.rayLaw, ∀ E, Rec e.η E := by
  filter_upwards [ae_goodPlane hp hq, ae_accumulate hp hq hc,
    ae_all_iff.2 fun c : ℚ => ae_interior hp.1 hp.2 (N24_5.planeLaw_rayLaw hp) (c : ℝ)] with e h1 h2 h3
  exact rec_of_plane h1 h3 h2

/-! ### From the whole-plane ray to the rays of a sheet -/

section
variable {R : (ℝ → ℂ) → ℝ → Prop} (hR : ∀ {Y Y' : ℝ → ℂ} {E : ℝ}, (∀ t ≤ E, Y' t = Y t) → R Y E → R Y' E)
include hR

theorem exitRay_of {e : PlaneRay} {V : Window} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (hV : 0 ∈ points V) (h : ∀ E, R e.η E) : R (e.exitRay V).η ((e.exitRay V).exitTime V) := by
  rw [N23_1Fin.exitTime_exitRay hc h0 hV]
  refine hR (fun t ht => ?_) (h _)
  change e.η (min (e.exitTime V) t) = e.η t
  rw [min_eq_right ht]

/-- The path in a proper domain up to its exit. -/
theorem ae_exit {p : Seed} (hp : p.good) (hq : p.q < 4) (hpl : ∀ᵐ e ∂p.rayLaw, ∀ E, R e.η E) {U V : Window}
    {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) :
    ∀ᵐ x ∂exitJoint p m V U, R x.1.η (x.1.exitTime V) := by
  have hJ : ExitPrescription p m V (exitJoint p m V U) :=
    Classical.epsilon_spec ((N22_1Fin.n22_1_of p U m hp hU).1 V hV).1.exists
  have hm : Measurable fun x : ExitPair U => x.1.η :=
    (measurable_pi_iff.2 N24_5.measurable_rayη).comp measurable_fst
  have hL := N24_5.planeLaw_rayLaw hp
  have := hL.1
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ N24_5.Good := by
    filter_upwards [hL.2.1] with e he
    exact ⟨N24_5.continuous_U_of_generated he.1, N24_5.continuous_η_of_generated he.1, he.2.1⟩
  filter_upwards [N23_1Fin.ae_exists_stopped hgood V hm.aemeasurable
    (hJ.2.1.mono fun x hx => N23_1Fin.continuous_path_of_stopped hx.1 hx.2.1.1)
    (N22_1Fin.exit_tilt p U V m hp hq hU hV) (hL.2.1.and hpl)] with x hx
  obtain ⟨e, heg, ⟨he, ho⟩, hex⟩ := hx
  have h := exitRay_of hR heg.2.1 (he.1 0).1 hV.1 ho
  rwa [exitTime_congr (V := V) hex, hex] at h

/-- **A property of the path up to `E`** which the whole-plane ray has for every `E` holds for a sampled ray up to every
exit. -/
theorem ae_exits {Ω : Type} [MeasurableSpace Ω] {b : Background} {p : Seed} (hp : p.good) (hq : p.q < 4)
    (hpl : ∀ᵐ e ∂p.rayLaw, ∀ E, R e.η E) (hb : b.fits p) {P : Measure Ω} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U}
    {γ : Ω → Ray} (hs : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, ∀ n, R (γ x n).η (Ray.endTime (around b.U z) (γ x) n) := by
  obtain ⟨hz, -, hs⟩ := hs
  rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * p.σ) (h x)))
        (maximal p (around U z) fun w => m (w + z) + θ * p.σ) := by
      have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
      exact hs'
    have hV := N30_2Around.properData_around (θ * p.σ) h1 hU h3 h2 hz
    have hE := N25_1Fin.exitLaws_of (@N22_1Fin.n22_1_of) hp hV
    have h4 : ∀ᵐ y ∂maximal p (around U z) (fun w => m (w + z) + θ * p.σ), ∀ n,
        R (y.1 n).η (Ray.endTime (around U z) y.1 n) := ae_all_iff.2 fun n => by
      have h5 := ae_exit hR hp hq hpl hV (hE.ex.1 n).1
      rw [← (hE.max.2.2 n).2] at h5
      exact ae_of_ae_map (hE.max.2.2 n).1 h5
    rw [← hs'.2] at h4
    exact ae_of_ae_map hs'.1 h4
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    have hE := N25_1Fin.entLaws_of (fun p hp => IGBlueprint.n21_2 p hp) hp
    have hfull := hE.full
    have h1 : IsEntrance p (entrance p) :=
      Classical.epsilon_spec (IGBlueprint.n21_2 p hp).2
    have ho : ∀ᵐ y ∂entrance p, ∀ E, R y.1.η E := by
      have h2 := hpl
      rw [← h1.1.1] at h2
      exact ae_of_ae_map measurable_fst.aemeasurable h2
    rw [← he.2] at hfull ho
    filter_upwards [hal, ae_of_ae_map he.1 hfull, ae_of_ae_map he.1 ho] with x ⟨j, _, hj⟩ hx hx'
    have hr := N25_1Fin.rg_plane (p := p) hx j
    rw [hj, N25_1Fin.around_top hU]
    intro n
    have h0 := (hr.ex.1 n).1.1
    have hcont : Continuous (e x).η := N24_5.continuous_η_of_generated fun T => (hx.can.2 T).1
    have h5 := exitRay_of hR hcont (N22_1Fin.Starts.tendsto hx.st) h0 hx'
    exact h5

end

/-! ### The passage -/

/-- The contacts of the ray up to its exits are contacts of its passage. -/
theorem recurs_of {U : Window} {γ : Ray} {p : Seed} {θ : ℝ} {m : ℤ} (h : Fine (around U 0) γ)
    (hst : ∀ n, Rec (γ n).η (Ray.endTime (around U 0) γ n)) : Recurs (Passage.fromRay U 0 γ p θ m) := by
  set a := Passage.fromRay U 0 γ p θ m with ha
  have hlow : ∀ t ∈ a.I, Iic t ⊆ a.I := fun t ht => low_alive ht
  rintro τ ⟨hτ, q, hqτ, hq, hmem, hno⟩
  obtain ⟨N, hN⟩ := h.walks.level hτ
  have hpos : ∀ t ≤ Ray.endTime (around U 0) γ N, a.pos t = (γ N).η t := fun t ht => by
    have ht' : t ∈ Alive (around U 0) γ := ⟨N, ht⟩
    rw [ha, h.pos_eq ht', add_zero, (h.walks.read ht).2]
  have hrec := (hst N).congr hpos
  have hne : a.pos τ ≠ 0 := by
    rw [ha, h.pos_eq hτ, add_zero]
    exact h.ne_zero hτ
  have hret : ∃ w ≤ (q : ℝ), a.pos w = a.pos τ := by
    rcases h.earlier_subset hq hmem with h1 | ⟨w, hw, h1⟩
    · exact absurd h1 hne
    · exact ⟨w, hw, h1⟩
  have hearl : ∀ t ∈ a.I, ∀ w ≤ t, a.pos w ∈ a.earlier t := fun t ht w hw =>
    subset_closure ⟨w, ⟨hlow t ht hw, hw⟩, rfl⟩
  refine (nhdsGT_basis τ).frequently_iff.2 fun c hc => ?_
  obtain ⟨v, hv, -, w, hw, he⟩ := hrec q τ hqτ hN hret
    (fun v hv w hw he => hno v hv (he ▸ hearl q hq w hw)) (c - τ) (sub_pos.2 hc)
  rw [add_sub_cancel] at hv
  exact ⟨v, hv, he ▸ hearl τ hτ w hw⟩

/-- **After every return to its past the conical ray returns again at once.** -/
theorem cone_recurs {k : ℝ} (hk : flowing k) : ConeRecurs k := by
  intro Ω _ P _ b p θ h γ O l hp hr hS
  obtain ⟨hg, rfl, hb, -, hs, -, -⟩ := hS
  filter_upwards [ae_fine (@N22_1Fin.n22_1_of) (@N23_1Fin.n23_1) hg hk.2 hb hs,
    ae_exits Rec.congr hg hk.2 (ae_rec_plane hg hk.2 hp) hb hs] with x h1 h2
  intro m
  revert h1 h2
  rw [hr]
  exact fun h1 h2 => recurs_of h1 h2

end IGBlueprint.Lib.N28_2P10
