import MoT.S11C3L

/-!
# 11.C3, part M: the seam in the limit

`seam_limit`: in the limit law equal points of the curve are at equal lengths in the fields of the two pieces. At a finite height this is exact
(`finite`); the events are read near the root, so they pass to the limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV
open QuantumZipper (IsSimpleChord)
open IGBlueprint.Lib
open IGBlueprint.Lib.CurveBorel
open scoped Classical NNReal ENNReal

namespace MoT.S11C3

open Anc Sk11 S11ZA2 S13C2

attribute [local instance] sphMetric sph_secondCountable polish_sph borel_sph

variable {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} {y : Ω → ℝ}
  {𝒢 : Set Curve} (K : Pick γ 𝒢)

theorem measurable_tm : Measurable tm := by
  unfold tm
  have h1 : Measurable fun x : ℝ => x / (1 + x) := measurable_id.div (measurable_const.add measurable_id)
  exact continuous_projIcc.measurable.comp h1

theorem Pick.measurable_clk (s : Side) (R x : ℝ) : Measurable fun z : HField × Curve => K.clk s (nrm γ R z.1 s) z.2 x := by
  have h1 : Measurable fun z : HField × Curve => tm (K.lam s z.2 (nrm γ R z.1 s) * x) :=
    measurable_tm.comp (((K.measurable_lam s).comp (measurable_snd.prodMk ((measurable_nrm γ R s).comp measurable_fst))).mul_const x)
  have h2 : Measurable fun z : HField × Curve => (K.q s z.2).2.2.2 s.opp :=
    (measurable_pi_apply s.opp).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ((K.meas_q s).comp measurable_snd))))
  exact continuous_eval.measurable.comp (h2.prodMk h1)

/-- The size on the disk of radius `ρ` in the normalized chart of the side `s`, on the bank of the curve. -/
def Pick.lg (s : Side) (ρ R x : ℝ) (z : HField × Curve) : ℝ≥0∞ :=
  (Gauge.len s.opp).size γ (Metric.ball 0 ρ) (K.X s (nrm γ R z.1 s) z) x

theorem Pick.measurable_lg (s : Side) (ρ R x : ℝ) : Measurable (K.lg s ρ R x) :=
  (S11ZA.measurable_size (γ := γ) s.opp x).comp (measurable_const.prodMk (K.measurable_X' s R))

/-- The event that the times are ordered and the lengths are not. -/
def bad (ρ R x x' : ℝ) : Set (HField × Curve) := {z | z ∈ K.Ev ρ R ∧
  ((K.clk .left (nrm γ R z.1 .left) z.2 x ≤ K.clk .right (nrm γ R z.1 .right) z.2 x' ∧ K.lg .right ρ R x' z < K.lg .left ρ R x z) ∨
    (K.clk .right (nrm γ R z.1 .right) z.2 x' ≤ K.clk .left (nrm γ R z.1 .left) z.2 x ∧ K.lg .left ρ R x z < K.lg .right ρ R x' z))}

theorem measurable_bad (h𝒢 : MeasurableSet 𝒢) (ρ R x x' : ℝ) : MeasurableSet (bad K ρ R x x') :=
  (K.measurable_Ev h𝒢 ρ R).inter
    (((measurableSet_le (K.measurable_clk .left R x) (K.measurable_clk .right R x')).inter
      (measurableSet_lt (K.measurable_lg .right ρ R x') (K.measurable_lg .left ρ R x))).union
    ((measurableSet_le (K.measurable_clk .right R x') (K.measurable_clk .left R x)).inter
      (measurableSet_lt (K.measurable_lg .left ρ R x) (K.measurable_lg .right ρ R x'))))

theorem bad_local (h𝒢 : GoodSet γ w 𝒢) {ρ R : ℝ} (hR : 0 < R) (x x' : ℝ) (z z' : HField × Curve) (h : nearC R z = nearC R z')
    (hz : z ∈ bad K ρ R x x') : z' ∈ bad K ρ R x x' := by
  obtain ⟨g, c⟩ := z
  obtain ⟨g', c'⟩ := z'
  obtain ⟨hg, rfl⟩ := Prod.mk.inj h
  have hg : near R g = near R g' := hg
  obtain ⟨hx, hz⟩ := hz
  obtain ⟨η, hη, hpar⟩ := h𝒢.par c hx.1
  have e : ∀ s v, K.lg s ρ R v (g, c) = K.lg s ρ R v (g', c) := fun s v => by
    unfold Pick.lg
    rw [S11ZA.size_near s.opp ρ (Pick.ev_X hx hR hη hpar hg s)]
  refine ⟨Pick.ev_near hx hg, ?_⟩
  have e2 := nrm_near (γ := γ) hg
  show (K.clk .left (nrm γ R g' .left) c x ≤ K.clk .right (nrm γ R g' .right) c x' ∧ K.lg .right ρ R x' (g', c) < K.lg .left ρ R x (g', c)) ∨
    (K.clk .right (nrm γ R g' .right) c x' ≤ K.clk .left (nrm γ R g' .left) c x ∧ K.lg .left ρ R x (g', c) < K.lg .right ρ R x' (g', c))
  rw [← e2, ← e, ← e]
  exact hz

theorem bad_null (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω))
    (h𝒢 : GoodSet γ w 𝒢) {ρ R x x' : ℝ} (hR : 0 < R) (hx : x ∈ Ioo 0 ρ) (hx' : x' ∈ Ioo 0 ρ) : limLaw γ w (bad K ρ R x x') = 0 := by
  have := Fact.mk (And.intro hγ hw)
  have := hS.field.prob
  have hseen := aem_seen hγ hw hS
  have mA := measurable_bad K h𝒢.meas ρ R x x'
  have h1 := seen_set hγ hw hS hR mA (bad_local K h𝒢 hR x x')
  let E : Set (Ω × ℝ) := seen γ w σ S G ⁻¹' bad K ρ R x x' ∩ {q | R * scaleJ γ w σ (S q.1) (G q.1) q.2 < ‖tipOf S q.1‖}
  have hE : NullMeasurableSet E (P.prod volume) := (hseen.nullMeasurableSet_preimage mA).inter
    (nullMeasurableSet_lt ((aem_scaleJ hγ hw hS).const_mul R) (aem_fst (aem_tip hγ hw hS)).norm)
  have h2 := finite_late hγ hw hS hy hE (by
    rintro ω b p g l z ⟨⟨h1, h2⟩, h4⟩
    obtain ⟨-, -, h5⟩ := finite K g l z (par_scaled g.chord z.scale0) h1 (hx.1.trans hx.2) hR h4
    obtain ⟨h6, h7⟩ := h5 x hx x' hx'
    rcases h2 with h2 | h2
    · exact not_lt.2 (h6 h2.1) h2.2
    · exact not_lt.2 (h7 h2.1) h2.2)
  have h3 := h2.add (tip_late hγ hw hS hR)
  rw [add_zero] at h3
  refine le_antisymm (le_of_tendsto_of_tendsto' h1 h3 fun N => ?_) zero_le
  refine (measure_mono fun q hq => ?_).trans (measure_union_le _ _)
  rcases le_or_gt (‖tipOf S q.1‖) (R * scaleJ γ w σ (S q.1) (G q.1) q.2) with h | h
  exacts [Or.inr h, Or.inl ⟨hq, h⟩]

/-- The two orders are the same, on dense sets of distances. -/
theorem seam_rat (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω))
    (h𝒢 : GoodSet γ w 𝒢) : ∀ᵐ z ∂limLaw γ w, S11ZA2.Good γ (K.XI .left z) → S11ZA2.Good γ (K.XI .right z) → ∀ x x' : ℚ, (0 : ℝ) < x → (0 : ℝ) < x' →
      (K.clk .left (nrmI γ z.1 .left) z.2 x ≤ K.clk .right (nrmI γ z.1 .right) z.2 x' →
        len γ .right (K.XI .left z) x ≤ len γ .left (K.XI .right z) x') ∧
      (K.clk .right (nrmI γ z.1 .right) z.2 x' ≤ K.clk .left (nrmI γ z.1 .left) z.2 x →
        len γ .left (K.XI .right z) x' ≤ len γ .right (K.XI .left z) x) := by
  have h1 : ∀ᵐ z ∂limLaw γ w, ∀ (x x' : ℚ) (R : ℕ), (0 : ℝ) < x → (0 : ℝ) < x' → 0 < R → z ∉ bad K (x + x') R x x' := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun x' => ae_all_iff.2 fun R => ?_
    by_cases h : (0 : ℝ) < x ∧ (0 : ℝ) < x' ∧ 0 < R
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (bad_null K hγ hw hS hy h𝒢 (ρ := x + x') (x := x) (x' := x') (R := R) (Nat.cast_pos.2 h.2.2)
        ⟨h.1, by linarith [h.2.1]⟩ ⟨h.2.1, by linarith [h.1]⟩)] with z hz _ _ _
      exact hz
    · exact ae_of_all _ fun z h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  filter_upwards [h1, ae_lim hγ hw h𝒢] with z hz hg gL gR x x' hx hx'
  obtain ⟨η, hη, hpar⟩ := h𝒢.par _ hg.2
  obtain ⟨R, hR, hR0⟩ := ((tendsto_natCast_atTop_atTop.eventually (ev_large K hg.1 hg.2 hη hpar (x + x'))).and (eventually_gt_atTop 0)).exists
  have hR : z ∈ K.Ev ((x : ℝ) + x') R := hR
  have h2 := hz x x' R hx hx' hR0
  have en : nrm γ (R : ℝ) z.1 = nrmI γ z.1 := nrm_eq hg.1 (Nat.cast_pos.2 hR0) hR.2.1
  have eL : K.lg .left (x + x') R x z = len γ .right (K.XI .left z) x := by
    unfold Pick.lg; rw [en]; exact size_ball gL.edge.lim (by linarith)
  have eR : K.lg .right (x + x') R x' z = len γ .left (K.XI .right z) x' := by
    unfold Pick.lg; rw [en]; exact size_ball gR.edge.lim (by linarith)
  have h3 : ¬ ((K.clk .left (nrm γ R z.1 .left) z.2 x ≤ K.clk .right (nrm γ R z.1 .right) z.2 x' ∧
      K.lg .right (x + x') R x' z < K.lg .left (x + x') R x z) ∨
    (K.clk .right (nrm γ R z.1 .right) z.2 x' ≤ K.clk .left (nrm γ R z.1 .left) z.2 x ∧
      K.lg .left (x + x') R x z < K.lg .right (x + x') R x' z)) := fun h => h2 ⟨hR, h⟩
  rw [en, eL, eR] at h3
  push Not at h3
  exact h3

theorem rat_left {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] {f : ℝ → α} (hf : ContinuousOn f (Ioi 0)) {x : ℝ} (hx : 0 < x)
    {m : α} (h : m < f x) : ∃ q : ℚ, (0 : ℝ) < q ∧ (q : ℝ) < x ∧ m < f q := by
  obtain ⟨u, hu, hs⟩ := exists_Ioc_subset_of_mem_nhds ((hf.continuousAt (Ioi_mem_nhds hx)).eventually (lt_mem_nhds h)) ⟨x - 1, by linarith⟩
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (max_lt hu hx)
  exact ⟨q, (le_max_right _ _).trans_lt h1, h2, hs ⟨(le_max_left _ _).trans_lt h1, h2.le⟩⟩

theorem rat_right {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] {f : ℝ → α} (hf : ContinuousOn f (Ioi 0)) {x : ℝ} (hx : 0 < x)
    {m : α} (h : f x < m) : ∃ q : ℚ, (0 : ℝ) < q ∧ x < (q : ℝ) ∧ f q < m := by
  obtain ⟨u, hu, hs⟩ := exists_Ico_subset_of_mem_nhds ((hf.continuousAt (Ioi_mem_nhds hx)).eventually (gt_mem_nhds h)) ⟨x + 1, by linarith⟩
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hu
  exact ⟨q, hx.trans h1, h1, hs ⟨h1.le, h2⟩⟩

/-- One direction for two increasing continuous scales. -/
theorem order_one {t t' : ℝ → ℝ} {l l' : ℝ → ℝ≥0∞} (ht : StrictMonoOn t (Ioi 0)) (ht' : StrictMonoOn t' (Ioi 0)) (tc : ContinuousOn t (Ioi 0))
    (tc' : ContinuousOn t' (Ioi 0)) (hl : StrictMonoOn l (Ioi 0)) (hl' : StrictMonoOn l' (Ioi 0)) (lc : ContinuousOn l (Ioi 0))
    (lc' : ContinuousOn l' (Ioi 0)) (h : ∀ x x' : ℚ, (0 : ℝ) < x → (0 : ℝ) < x' → t x ≤ t' x' → l x ≤ l' x')
    {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') : (t x ≤ t' x' → l x ≤ l' x') ∧ (l x = l' x' → ¬ t x < t' x') := by
  constructor
  · intro e
    by_contra hcon
    obtain ⟨m, hm1, hm2⟩ := exists_between (not_le.1 hcon)
    obtain ⟨q, q0, q1, q2⟩ := rat_left lc hx hm2
    obtain ⟨q', q0', q1', q2'⟩ := rat_right lc' hx' hm1
    exact not_lt.2 (h q q' q0 q0' ((ht q0 hx q1).le.trans (e.trans (ht' hx' q0' q1').le))) (q2'.trans q2)
  · intro e hlt
    obtain ⟨m, hm1, hm2⟩ := exists_between hlt
    obtain ⟨q, q0, q1, q2⟩ := rat_right tc hx hm1
    obtain ⟨q', q0', q1', q2'⟩ := rat_left tc' hx' hm2
    exact absurd e (((hl hx q0 q1).trans_le (h q q' q0 q0' (q2.trans q2').le)).trans (hl' q0' hx' q1')).ne

/-- Two increasing continuous scales which are ordered in the same way at rational points are equal at the same points. -/
theorem order_iff {t t' : ℝ → ℝ} {l l' : ℝ → ℝ≥0∞} (ht : StrictMonoOn t (Ioi 0)) (ht' : StrictMonoOn t' (Ioi 0)) (tc : ContinuousOn t (Ioi 0))
    (tc' : ContinuousOn t' (Ioi 0)) (hl : StrictMonoOn l (Ioi 0)) (hl' : StrictMonoOn l' (Ioi 0)) (lc : ContinuousOn l (Ioi 0))
    (lc' : ContinuousOn l' (Ioi 0)) (h : ∀ x x' : ℚ, (0 : ℝ) < x → (0 : ℝ) < x' → (t x ≤ t' x' → l x ≤ l' x') ∧ (t' x' ≤ t x → l' x' ≤ l x))
    {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') : t x = t' x' ↔ l x = l' x' := by
  have h1 := order_one ht ht' tc tc' hl hl' lc lc' (fun x x' a b => (h x x' a b).1) hx hx'
  have h2 := order_one ht' ht tc' tc hl' hl lc' lc (fun x x' a b => (h x' x b a).2) hx' hx
  exact ⟨fun e => le_antisymm (h1.1 e.le) (h2.1 e.ge), fun e => le_antisymm (not_lt.1 (h2.2 e.symm)) (not_lt.1 (h1.2 e))⟩

/-- The clock of the curve on one side is increasing and continuous. -/
theorem clk_good (h𝒢 : GoodSet γ w 𝒢) {c : Curve} (hc : c ∈ 𝒢) (s : Side) {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (K.clk s p c) (Ioi 0) ∧ ContinuousOn (K.clk s p c) (Ioi 0) := by
  obtain ⟨η, hη, hpar⟩ := h𝒢.par c hc
  obtain ⟨-, -, -, p', hw, -, hu⟩ := K.spec hc hη hpar s hp
  have hl := K.lam_pos s c p
  have hm : StrictMonoOn (K.tim s c) (Ioi 0) := hu ▸ hw.mono
  have hi : K.tim s c '' Ioi 0 = Ioo 0 1 := hu ▸ hw.image
  have hcont : ContinuousOn (K.tim s c) (Ioi 0) := fun x hx =>
    (hm.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hx) (by
      rw [hi]; exact isOpen_Ioo.mem_nhds (hi ▸ mem_image_of_mem _ hx))).continuousWithinAt
  have hmap : MapsTo (fun x : ℝ => K.lam s c p * x) (Ioi 0) (Ioi 0) := fun x hx => mul_pos hl hx
  exact ⟨fun x hx x' hx' h => hm (hmap hx) (hmap hx') (mul_lt_mul_of_pos_left h hl), hcont.comp (by fun_prop) hmap⟩

theorem nrmI_pos {g : HField} (Hg : S11ZA2.Good γ g) (s : Side) : 0 < nrmI γ g s := by
  have hh : Tendsto (fun R : ℝ => R / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have h1 : ∀ᶠ R : ℝ in atTop, 1 < (Gauge.len .right).size γ (Metric.ball 0 R) g (R / 2) := by
    filter_upwards [hh.eventually ((Hg.grow .right).top.eventually (lt_mem_nhds ENNReal.one_lt_top)), eventually_gt_atTop 0] with R h2 h3
    rw [size_ball Hg.edge.lim (by linarith)]; exact h2
  obtain ⟨R, h2, h3⟩ := (h1.and (eventually_gt_atTop 0)).exists
  rw [← nrm_eq Hg h3 h2]; exact nrm_pos γ R g s

/-- The two fields in the limit are good. -/
theorem ae_XI (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω))
    (h𝒢 : GoodSet γ w 𝒢) : ∀ᵐ z ∂limLaw γ w, S11ZA2.Good γ (K.XI .left z) ∧ S11ZA2.Good γ (K.XI .right z) := by
  have h1 : ∀ᵐ p ∂wedges γ w, S11ZA2.Good γ p.1 ∧ S11ZA2.Good γ p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_unit hγ hw.le .left)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_unit hγ (by nlinarith [hγ.1, hγ.2]) .right))
  rw [← law_two K hγ hw hS hy h𝒢] at h1
  exact ae_of_ae_map ((K.measurable_XI .left).prodMk (K.measurable_XI .right)).aemeasurable h1

/-- **The seam in the limit.** -/
theorem seam_limit (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω))
    (h𝒢 : GoodSet γ w 𝒢) : ∀ᵐ z ∂limLaw γ w, ∀ x x' : ℝ, 0 < x → 0 < x' →
      (K.clk .left (nrmI γ z.1 .left) z.2 x = K.clk .right (nrmI γ z.1 .right) z.2 x' ↔
        len γ .right (K.XI .left z) x = len γ .left (K.XI .right z) x') := by
  filter_upwards [seam_rat K hγ hw hS hy h𝒢, ae_lim hγ hw h𝒢, ae_XI K hγ hw hS hy h𝒢] with z h1 h2 h3 x x' hx hx'
  have cL := clk_good K h𝒢 h2.2 .left (nrmI_pos h2.1 .left)
  have cR := clk_good K h𝒢 h2.2 .right (nrmI_pos h2.1 .right)
  have lL := h3.1.grow .right
  have lR := h3.2.grow .left
  exact order_iff cL.1 cR.1 cL.2 cR.2 lL.mono lR.mono lL.cont lR.cont (h1 h3.1 h3.2) hx hx'

end MoT.S11C3
