import IGBlueprint.S28ReturnsData
import IGBlueprint.S28Loops
import IGBlueprint.S27ArrivalData
import IGBlueprint.Lib.N28_2Defs
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N27_3Defs
import IGBlueprint.Lib.N27_3_Continuation
import IGBlueprint.Lib.N27_5CaptureDefs
import IGBlueprint.Lib.N28_2BridgeDefs
import IGBlueprint.Lib.N28_2RideClosed
import IGBlueprint.Lib.N28_2RideStep
import IGBlueprint.Lib.N28_2GridCode
import IGBlueprint.Lib.N28_2SheetEq
import IGBlueprint.Lib.N28_2StrandFresh
import IGBlueprint.Lib.N28_2FreshDense
import IGBlueprint.Lib.N28_2PlaneReg
import IGBlueprint.Lib.N28_2FreshSeen
import IGBlueprint.Lib.N28_2AcrossRide
import IGBlueprint.Lib.N28_2RowsTypical
import IGBlueprint.Lib.N28_2RowsFollow
import IGBlueprint.Lib.N28_2Complete
import IGBlueprint.Lib.N28_2ChooseFrame
import IGBlueprint.Lib.N27_3_Confined
import IGBlueprint.Lib.N27_1Final

/-! The bridge of node 28.2: every adapted planar stop can be read across.
The first-meeting rule and continuation of node 27.3 and the comparison at the
contacts (`contact_step`) are hypotheses. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5

variable {p : Seed} {R : N27_5.Test}

/-! ### Links -/

theorem ride_sup {a b : Passage} {k : ℝ} {U : Set ℂ} (hb : N27_3.Arc U b)
    {r s₁ S : ℝ} (h1 : s₁ < S) (hI : Icc r S ⊆ a.I) (hac : ContinuousOn a.pos (Icc r S))
    (hinj : InjOn a.pos (Icc r S)) (hal : ∀ s, a.localArc s)
    (hV : MapsTo a.pos (Icc r S) U) {f₁ : ℝ → ℝ} (hf₁ : Rides a b k r s₁ f₁)
    (hdis : Disjoint (b.earlier (f₁ r)) (a.pos '' Icc s₁ S))
    (step : ∀ s ∈ Ico s₁ S, ∀ f, Rides a b k r s f → ∃ s' > s, ∃ f', Rides a b k r s' f') :
    ∃ f, Rides a b k r S f := by
  let E : Set ℝ := {s | s ∈ Icc s₁ S ∧ ∃ f, Rides a b k r s f}
  have hE1 : s₁ ∈ E := ⟨⟨le_rfl, h1.le⟩, f₁, hf₁⟩
  have hbdd : BddAbove E := ⟨S, fun s hs => hs.1.2⟩
  have hle : s₁ ≤ sSup E := le_csSup hbdd hE1
  have hSle : sSup E ≤ S := csSup_le ⟨s₁, hE1⟩ fun s hs => hs.1.2
  have hG : ∃ f, Rides a b k r (sSup E) f := by
    rcases hle.eq_or_lt with h | h
    · rw [← h]; exact ⟨f₁, hf₁⟩
    · have hsub : Icc r (sSup E) ⊆ Icc r S := Icc_subset_Icc_right hSle
      refine ride_closed hb h (hsub.trans hI) (hac.mono hsub) (hinj.mono hsub) (fun y _ => hal y)
        (hV.mono_left hsub) hf₁
        (hdis.mono_right (image_mono (Icc_subset_Icc_right hSle))) ?_
      intro s' hs'
      obtain ⟨e, he, hse⟩ := exists_lt_of_lt_csSup ⟨s₁, hE1⟩ hs'.2
      obtain ⟨f, hf⟩ := he.2
      exact ⟨f, hf.mono (hf₁.1.trans_le hs'.1) hse.le⟩
  rcases hSle.eq_or_lt with h | h
  · rwa [h] at hG
  · exfalso
    obtain ⟨f, hf⟩ := hG
    obtain ⟨s', hs', f', hf'⟩ := step _ ⟨hle, h⟩ f hf
    have hm : min s' S ∈ E := by
      refine ⟨⟨le_min (hle.trans hs'.le) h1.le, min_le_right _ _⟩, f', hf'.mono ?_ (min_le_left _ _)⟩
      exact lt_min (hf.1.trans hs') ((hf₁.1).trans h1)
    exact absurd (le_csSup hbdd hm) (not_le.2 (lt_min hs' h))

theorem disk_prob {V : Window} (hV : Disk V) : IsProbabilityMeasure (diskLaw0 V) := by
  have hUa : LQGMetric.ZBAdmissible V := by
    obtain ⟨w₀, ρ, -, hball⟩ := hV
    exact LQGMetric.zbAdmissible_of_isBounded
      (show Bornology.IsBounded (points V) by rw [hball]; exact Metric.isBounded_ball)
  exact N25_2.isProbabilityMeasure_gffLaw hUa (locallyIntegrableOn_const 0)

theorem deck_add (m n : ℤ) (w : ℂ) : deck n (deck m w) = deck (m+n) w := by
  simp only [deck]; push_cast; ring

theorem turn_over {l : Sheet} {O : Window} (n : ℤ) (h : l.«over» O) :
    (turnSheet n l).«over» O := by
  refine ⟨h.1.add_const _, fun w hw => ?_⟩
  have h1 : (fullTurn : ℂ) * (n : ℂ) * Complex.I = (n : ℂ) * (2 * π * Complex.I) := by
    simp only [fullTurn]; push_cast; ring
  change Complex.exp (l.log w + (fullTurn : ℂ) * (n : ℂ) * Complex.I) = w - l.z
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact h.2 w hw

theorem turn_marked {l : Sheet} {U : Window} {γ : Ray} {s : ℝ} {j : ℤ} (n : ℤ)
    (h : l.marked U γ s j) : (turnSheet n l).marked U γ s (j+n) := by
  change deck n (l.log _) = deck (j+n) _
  rw [← deck_add]
  exact congrArg (deck n) h

theorem Frame.obs_le {F : Frame} (hv : F.valid p) : points F.O ⊆ points F.V :=
  subset_closure.trans hv.2.1.2

theorem Frame.sheet_over {F : Frame} (hv : F.valid p) {D : Window}
    (hD : points D ⊆ points F.O) : F.l.«over» D := by
  obtain ⟨N, hN, hl⟩ := hv.2.2.2.2.1
  have h : points D ⊆ points N := hD.trans (subset_closure.trans hN.2)
  exact ⟨hl.1.mono h, fun w hw => hl.2 w (h hw)⟩

theorem hit_of_seen {F : Frame} (hv : F.valid p) {x : PlanePair p} (hx : PlaneReg p x)
    {y : Draw} (hc : F.Copies p R x y) {i : ℤ} (hi : (x.1.addIndex i).aligned p x.2.rep)
    {s : ℝ} (hs : AtPlane R p x i s) (q : Fin 2) (hO : x.1.η s ∈ points F.O)
    (hm : F.l.marked ⊤ (x.1.addIndex i).sequence s (F.m q))
    (hfr : ∃ᶠ s' in 𝓝[<] s, (strand p x i (F.m q)).fresh s' ∧
      F.l.marked ⊤ (x.1.addIndex i).sequence s' (F.m q)) :
    Hit p.q (strand p x i (F.m q)) (F.row p y q) s := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 F.O.isOpen _ hO
  obtain ⟨D, l', hD, hDU, hpos, hDb, hz, hl, hm', hvis⟩ := hs (F.m q) (ε/2) (half_pos hε)
  have hpt := hx.point i s
  rw [hpt] at hDb
  have hcl : closure (points D) ⊆ points F.O := by
    refine (closure_mono hDb).trans ((Metric.closure_ball_subset_closedBall).trans ?_)
    exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hDisk : Disk D := by
    obtain ⟨u, v, r, hr, he⟩ := hD
    exact ⟨_, r, by exact_mod_cast hr, he⟩
  have hF := hv.2.2.2.1
  have he : F.l.log (x.1.η s) = l'.log (x.1.η s) := by
    have e1 : F.l.log (Ray.atPoint ⊤ F.l.z (x.1.addIndex i).sequence s) = _ := hm
    have e2 : l'.log (Ray.atPoint ⊤ l'.z (x.1.addIndex i).sequence s) = _ := hm'
    rw [hF, hpt] at e1
    rw [hz, hpt] at e2
    exact e1.trans e2.symm
  have hfield : F.l.field D p x.2.rep = l'.field D p x.2.rep :=
    sheet_eq p hDisk (hF.trans hz.symm) (Frame.sheet_over hv (subset_closure.trans hcl)) hl
      (hpt ▸ hpos) he _
  obtain ⟨j, n, w, h1, h2, h3⟩ := hc i hi q D s hD ⟨hDU.1, hcl⟩ hfr hpos (by
    rw [hfield]; exact hvis)
  exact ⟨_, ⟨(q,j,n), rfl, rfl⟩, w, h1, h2, h3⟩

theorem packet
    (first_rule : ∀ {k : ℝ}, flowing k → N27_3.First k)
    (continue_at : ∀ {k : ℝ}, flowing k → N27_3.ContinueAt k)
    (contact_step : ∀ {p : Seed}, p.good → p.q < 4 → p.ρ < avoid p.q → ∀ {F : Frame},
      F.valid p → ∀ {τ : PlaneRay → ℝ}, RecordStop p.rayLaw PlaneRay.past τ →
      F.Works p fun x _ y => F.Contact p x y (τ x.1))
    (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) {F : Frame}
    (hv : F.valid p) (hcop : F.Works p fun x _ y => F.Copies p R x y)
    {τ : PlaneRay → ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ) {B : HelperTest}
    (hB : typicalHelper p.q B) :
    ∀ᵐ x ∂entrance p, ∃ (f : Fld F.V) (y : Draw), F.Near p x f ∧ F.Copies p R x y ∧
      F.Contact p x y (τ x.1) ∧ F.Typical p B f y ∧ F.Regular p y ∧
      (∀ q, Confines p.q (F.row p y q)) ∧ ∀ q, Follow p.q (F.row p y q) := by
  obtain ⟨A₁, hA₁, h₁⟩ := hcop
  obtain ⟨A₂, hA₂, h₂⟩ := contact_step hp hk hc hv hτ
  haveI : IsMarkovKernel F.Q := hv.2.2.2.2.2.2.2.1
  haveI : IsProbabilityMeasure (diskLaw0 F.V) := disk_prob hv.1
  have e1 := Measure.ae_ae_of_ae_compProd (typical_rows hv hB)
  have e2 := Measure.ae_ae_of_ae_compProd (regular_rows hv)
  have e3 := Measure.ae_ae_of_ae_compProd 
    (confined_rows_of hp hk (first_rule ⟨hp.1, hk⟩) (continue_at ⟨hp.1, hk⟩) hv)
  have e4 := Measure.ae_ae_of_ae_compProd (follow_rows_of (continue_at ⟨hp.1, hk⟩) hv)
  have hall : ∀ᵐ f ∂diskLaw0 F.V, ∀ x ∈ A₁ ∩ A₂, F.Near p x f → ∃ y, F.Copies p R x y ∧
      F.Contact p x y (τ x.1) ∧ F.Typical p B f y ∧ F.Regular p y ∧
      (∀ q, Confines p.q (F.row p y q)) ∧ ∀ q, Follow p.q (F.row p y q) := by
    filter_upwards [h₁, h₂, e1, e2, e3, e4] with f h1 h2 h3 h4 h5 h6 x hx hN
    exact (((h1 x hx.1 hN).and (h2 x hx.2 hN)).and ((h3.and h4).and (h5.and h6))).exists.imp
      fun y hy => ⟨hy.1.1, hy.1.2, hy.2.1.1, hy.2.1.2, hy.2.2.1, hy.2.2.2⟩
  filter_upwards [complete hp hv hall, hA₁, hA₂] with x hx h1 h2
  obtain ⟨f, hf, hN⟩ := hx
  obtain ⟨y, hy⟩ := hf x ⟨h1, h2⟩ hN
  exact ⟨f, y, hN, hy⟩

theorem frames
    (first_rule : ∀ {k : ℝ}, flowing k → N27_3.First k)
    (continue_at : ∀ {k : ℝ}, flowing k → N27_3.ContinueAt k)
    (contact_step : ∀ {p : Seed}, p.good → p.q < 4 → p.ρ < avoid p.q → ∀ {F : Frame},
      F.valid p → ∀ {τ : PlaneRay → ℝ}, RecordStop p.rayLaw PlaneRay.past τ →
      F.Works p fun x _ y => F.Contact p x y (τ x.1))
    (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) (hr : Sites p.q R)
    {τ : PlaneRay → ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ) {B : HelperTest}
    (hB : typicalHelper p.q B) :
    ∀ᵐ x ∂entrance p, ∀ c : Code, Loggable (grid c) →
      ∃ l : Sheet, l.z = 0 ∧ l.«over» (grid c) ∧ ∀ (n : ℤ) (m : Fin 2 → ℤ),
        ∃ F : Frame, F.O = grid c ∧ F.l = turnSheet n l ∧ F.m = m ∧ F.valid p ∧
          ∃ (f : Fld F.V) (y : Draw), F.Near p x f ∧ F.Copies p R x y ∧
            F.Contact p x y (τ x.1) ∧ F.Typical p B f y ∧ F.Regular p y ∧
            (∀ q, Confines p.q (F.row p y q)) ∧ ∀ q, Follow p.q (F.row p y q) := by
  rw [ae_all_iff]
  intro c
  by_cases hg : Loggable (grid c)
  swap
  · exact Eventually.of_forall fun x h => absurd h hg
  obtain ⟨hcon, N, l, hN, hz, hl⟩ := hg
  obtain ⟨r, hr0, hrb⟩ := hN.1.isBounded.subset_ball_lt 0 (0 : ℂ)
  let V : Window := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hV : Disk V := ⟨0, r, hr0, rfl⟩
  have hOV : insideCompactly (grid c) V := ⟨hN.1, hrb⟩
  have hsub : points (grid c) ⊆ points N := subset_closure.trans hN.2
  have hall : ∀ᵐ x ∂entrance p, ∀ (n : ℤ) (m : Fin 2 → ℤ),
        ∃ F : Frame, F.O = grid c ∧ F.l = turnSheet n l ∧ F.m = m ∧ F.valid p ∧
          ∃ (f : Fld F.V) (y : Draw), F.Near p x f ∧ F.Copies p R x y ∧
            F.Contact p x y (τ x.1) ∧ F.Typical p B f y ∧ F.Regular p y ∧
            (∀ q, Confines p.q (F.row p y q)) ∧ ∀ q, Follow p.q (F.row p y q) := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro m
    obtain ⟨z, Q, hv, hw⟩ := choose_frame (R := R) hp hk hr hV hOV hcon (l := turnSheet n l) hz
      ⟨N, hN, turn_over n hl⟩ m
    filter_upwards [packet first_rule continue_at contact_step hp hk hc hv hw hτ hB] with x hx
    exact ⟨_, rfl, rfl, rfl, hv, hx⟩
  filter_upwards [hall] with x hx _
  exact ⟨l, hz, ⟨hl.1.mono hsub, fun w hw => hl.2 w (hsub hw)⟩, hx⟩

theorem plane_generated (hp : p.good) : ∀ᵐ x ∂entrance p, x.1.generated := by
  have hEnt : ∀ᵐ q ∂entrance p, q.1.canonical := (N24_5.isEntrance hp).2.2.1
  filter_upwards [hEnt] with x hx
  exact fun T => (hx.2 T).1

theorem bridge_root
    (first_rule : ∀ {k : ℝ}, flowing k → N27_3.First k)
    (continue_at : ∀ {k : ℝ}, flowing k → N27_3.ContinueAt k)
    (contact_step : ∀ {p : Seed}, p.good → p.q < 4 → p.ρ < avoid p.q → ∀ {F : Frame},
      F.valid p → ∀ {τ : PlaneRay → ℝ}, RecordStop p.rayLaw PlaneRay.past τ →
      F.Works p fun x _ y => F.Contact p x y (τ x.1))
    (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q)
    (hr : Sites p.q R) : Bridge p R := by
  intro τ hτ B hB
  have hf : flowing p.q := ⟨hp.1, hk⟩
  have hs : ShortHelpers p.q :=
    N27_3.confined hf (N27_1.Q025.n27_1_strict p.q hf).2 (first_rule hf) (continue_at hf)
  filter_upwards [frames first_rule continue_at contact_step hp hk hc hr hτ hB, plane_reg hp hk, fresh_seen_of hp hk hr hs,
    plane_generated hp] with x hfr hx hfs hgen
  intro i hi c u T t hbef hint htT hroom hseen j
  obtain ⟨a, b, d, S, O, l, ha, hud, hdb, hbt, hTS, hinjS, hcon, hOc, hOk, hz, hl, hmap⟩ := hroom
  obtain ⟨hcu, hcl, hinj⟩ := hbef
  have hut : u < t := hcl.1
  have htS : t < S := htT.trans_lt hTS
  have hca : c < a := ha.1
  have hau : a < u := ha.2
  -- the observation
  have hKc : IsCompact (x.1.η '' (Icc a d ∪ Icc b S)) :=
    (isCompact_Icc.union isCompact_Icc).image hx.cont
  obtain ⟨w, hKw, hwc, hwO⟩ := shrink hOc hKc hmap.image_subset
  obtain ⟨l₀, hz₀, hl₀, hF⟩ := hfr w ⟨hwc, O, l, hwO, hz, hl⟩
  have hmw : MapsTo x.1.η (Icc a d ∪ Icc b S) (points (grid w)) :=
    fun s hs => hKw ⟨s, hs, rfl⟩
  obtain ⟨j₁, hj₁⟩ := hx.marks i (grid w) l₀ hz₀ hl₀ b S (by linarith)
    fun s hs => hmw (Or.inr hs)
  obtain ⟨j₀, hj₀⟩ := hx.marks i (grid w) l₀ hz₀ hl₀ a d (by linarith)
    fun s hs => hmw (Or.inl hs)
  obtain ⟨F, hFO, hFl, hFm, hv, f, y, hN, hCo, hCt, hTy, hRe, hCf, hFo⟩ :=
    hF (j-j₁) ![j₀+(j-j₁), j]
  have hm0 : F.m 0 = j₀+(j-j₁) := by rw [hFm]; rfl
  have hm1 : F.m 1 = j := by rw [hFm]; rfl
  have hM0 : ∀ v ∈ Icc a d, F.l.marked ⊤ (x.1.addIndex i).sequence v (F.m 0) := by
    intro v hv'
    rw [hFl, hm0]
    exact turn_marked _ (hj₀ v hv')
  have hM1 : ∀ v ∈ Icc b S, F.l.marked ⊤ (x.1.addIndex i).sequence v (F.m 1) := by
    intro v hv'
    have h := turn_marked (j-j₁) (hj₁ v hv')
    rw [hFl, hm1]
    rwa [add_sub_cancel] at h
  have hMO : MapsTo x.1.η (Icc a d ∪ Icc b S) (points F.O) := by rw [hFO]; exact hmw
  have hit0 : ∀ s ∈ Ioc a d, Hit p.q (strand p x i (F.m 0)) (F.row p y 0) s := by
    intro s hs
    have h1 : s ∈ Icc a d := ⟨hs.1.le, hs.2⟩
    refine hit_of_seen hv hx hCo hi (hseen s ⟨by linarith [hs.1], by linarith [hs.2]⟩) 0
      (hMO (Or.inl h1)) (hM0 s h1) ?_
    refine ((fresh_dense hx hgen i (F.m 0) hinj
      ⟨by linarith [hs.1], by linarith [hs.2]⟩).and_eventually (Ioo_mem_nhdsLT hs.1)).mono ?_
    exact fun s' h => ⟨h.1, hM0 s' ⟨h.2.1.le, h.2.2.le.trans hs.2⟩⟩
  have hit1 : ∀ s ∈ Ioc b S, AtPlane R p x i s →
      (∃ᶠ s' in 𝓝[<] s, (strand p x i (F.m 1)).fresh s') →
      Hit p.q (strand p x i (F.m 1)) (F.row p y 1) s := by
    intro s hs h h2
    have h1 : s ∈ Icc b S := ⟨hs.1.le, hs.2⟩
    refine hit_of_seen hv hx hCo hi h 1 (hMO (Or.inr h1)) (hM1 s h1) ?_
    refine (h2.and_eventually (Ioo_mem_nhdsLT hs.1)).mono ?_
    exact fun s' h => ⟨h.1, hM1 s' ⟨h.2.1.le, h.2.2.le.trans hs.2⟩⟩
  -- separation of the two arcs
  have sep : ∀ v ∈ Ico c t, ∀ v' ∈ Icc t S, x.1.η v = x.1.η v' → v ∈ Ico u d := by
    intro v hv1 v' hv2 h
    rcases hv2.1.eq_or_lt with h2 | h2
    · have : v = u := hinj hv1 ⟨hcu.le, hut⟩ (by rw [h, ← h2]; exact hcl.2.1.symm)
      exact ⟨this.ge, this ▸ hud⟩
    · obtain ⟨v₂, hv₂, he⟩ := hcon v' ⟨h2, hv2.2⟩
        (hx.loop u t hcl v' h2 ⟨v, hv1.2.le, h⟩)
      have : v = v₂ := hinj hv1 ⟨by linarith [hv₂.1], by linarith [hv₂.2]⟩ (h.trans he.symm)
      exact this ▸ ⟨hv₂.1.le, hv₂.2⟩
  have hinj0 : InjOn x.1.η (Icc a d) := hinj.mono fun v hv' =>
    show v ∈ Ico c t from ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
  have hinj1 : InjOn x.1.η (Icc b S) := by
    intro v hv1 v' hv2 h
    rcases lt_or_ge v t with h1 | h1 <;> rcases lt_or_ge v' t with h2 | h2
    · exact hinj ⟨by linarith [hv1.1], h1⟩ ⟨by linarith [hv2.1], h2⟩ h
    · have := sep v ⟨by linarith [hv1.1], h1⟩ v' ⟨h2, hv2.2⟩ h
      linarith [this.2, hv1.1]
    · have := sep v' ⟨by linarith [hv2.1], h2⟩ v ⟨h1, hv1.2⟩ h.symm
      linarith [this.2, hv2.1]
    · exact hinjS ⟨h1, hv1.2⟩ ⟨h2, hv2.2⟩ h
  obtain ⟨hI0, hpos0, hloc0⟩ := hx.strand i (F.m 0)
  obtain ⟨hI1, hpos1, hloc1⟩ := hx.strand i (F.m 1)
  have hA : ∀ q, ∀ c ∈ F.row p y q, N27_3.Arc (points F.V) c := by
    rintro q c ⟨lab, -, rfl⟩
    exact (hRe lab).1
  -- the early helper
  obtain ⟨b₀, hb₀, r₀, s₀, f₀, har, hsu, hR₀, hE₀⟩ :=
    ride_start (a := strand p x i (F.m 0)) (hA 0) (hCf 0) (fun y _ => hloc0 y)
      (r₀ := a) (r₁ := u) (S := d) hau hud.le
      (by rw [hI0]; exact subset_univ _) (by rw [hpos0]; exact hx.cont.continuousOn)
      (by rw [hpos0]; exact hinj0) (N := points F.O ∩ (x.1.η '' Icc b S)ᶜ)
      (F.O.isOpen.inter (isCompact_Icc.image hx.cont).isClosed.isOpen_compl)
      (by
        rw [hpos0]
        intro v hv'
        refine ⟨hMO (Or.inl ⟨hv'.1.le, by linarith [hv'.2]⟩), ?_⟩
        rintro ⟨v', hv2, he⟩
        have hvc : v ∈ Ico c t := ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
        rcases lt_or_ge v' t with h2 | h2
        · have := hinj hvc ⟨by linarith [hv2.1], h2⟩ he.symm
          linarith [hv'.2, hv2.1]
        · have := sep v hvc v' ⟨h2, hv2.2⟩ he.symm
          linarith [this.1, hv'.2])
      ⟨(a+u)/2, ⟨by linarith, by linarith⟩, hit0 _ ⟨by linarith, by linarith⟩⟩
  rw [hpos0] at hE₀
  obtain ⟨lab₀, hlab₀, hbe₀⟩ := id hb₀
  have hreg₀ : N27_3.Arc (points F.V) b₀ := hbe₀ ▸ (hRe lab₀).1
  have hr₀d : Icc r₀ d ⊆ Icc a d := Icc_subset_Icc_left har.le
  obtain ⟨g₀, hG₀⟩ : ∃ g, Rides (strand p x i (F.m 0)) b₀ p.q r₀ d g := by
    refine ride_sup hreg₀ (hsu.trans hud) (by rw [hI0]; exact subset_univ _)
      (by rw [hpos0]; exact hx.cont.continuousOn) (by rw [hpos0]; exact hinj0.mono hr₀d)
      hloc0 ?_ hR₀ ?_ ?_
    · rw [hpos0]
      exact fun v hv' => Frame.obs_le hv (hMO (Or.inl (hr₀d hv')))
    · rw [hpos0]
      exact disjoint_left.2 fun v hv1 hv2 => (hE₀ hv1).2 hv2
    · intro s hs g hg
      exact ride_step (hA 0) (hFo 0) hb₀ (fun y _ => hloc0 y) hg
        (hit0 s ⟨by linarith [hR₀.1, hs.1], hs.2.le⟩)
  have hEq₀ : g₀ r₀ = f₀ r₀ := hG₀.start_eq hR₀
  -- the late helper
  obtain ⟨b₁, hb₁, r₁, s₁, f₁, hbr, hst, hR₁, hE₁⟩ :=
    ride_start (a := strand p x i (F.m 1)) (hA 1) (hCf 1) (fun y _ => hloc1 y)
      (r₀ := b) (r₁ := t) (S := S) hbt htS.le
      (by rw [hI1]; exact subset_univ _) (by rw [hpos1]; exact hx.cont.continuousOn)
      (by rw [hpos1]; exact hinj1)
      (N := points F.O ∩ (x.1.η '' Icc a d)ᶜ ∩ (b₀.earlier (f₀ r₀))ᶜ)
      ((F.O.isOpen.inter (isCompact_Icc.image hx.cont).isClosed.isOpen_compl).inter
        isClosed_closure.isOpen_compl)
      (by
        rw [hpos1]
        intro v hv'
        refine ⟨⟨hMO (Or.inr ⟨hv'.1.le, by linarith [hv'.2]⟩), ?_⟩, ?_⟩
        · rintro ⟨v', hv2, he⟩
          have := hinj ⟨by linarith [hv2.1], by linarith [hv2.2]⟩
            ⟨by linarith [hv'.1], hv'.2⟩ he
          linarith [hv'.1, hv2.2]
        · intro h
          exact (hE₀ h).1.2 ⟨v, ⟨hv'.1.le, by linarith [hv'.2]⟩, rfl⟩)
      ⟨(b+t)/2, ⟨by linarith, by linarith⟩, hit1 _ ⟨by linarith, by linarith⟩
        (hseen _ ⟨by linarith, by linarith⟩)
        (fresh_dense hx hgen i (F.m 1) hinj ⟨by linarith, by linarith⟩)⟩
  rw [hpos1] at hE₁
  obtain ⟨lab₁, hlab₁, hbe₁⟩ := id hb₁
  have hreg₁ : N27_3.Arc (points F.V) b₁ := hbe₁ ▸ (hRe lab₁).1
  have hr₁S : Icc r₁ S ⊆ Icc b S := Icc_subset_Icc_left hbr.le
  obtain ⟨g₁, hG₁⟩ : ∃ g, Rides (strand p x i (F.m 1)) b₁ p.q r₁ S g := by
    refine ride_sup hreg₁ (hst.trans htS) (by rw [hI1]; exact subset_univ _)
      (by rw [hpos1]; exact hx.cont.continuousOn) (by rw [hpos1]; exact hinj1.mono hr₁S)
      hloc1 ?_ hR₁ ?_ ?_
    · rw [hpos1]
      exact fun v hv' => Frame.obs_le hv (hMO (Or.inr (hr₁S hv')))
    · rw [hpos1]
      exact disjoint_left.2 fun v hv1 hv2 => (hE₁ hv1).2 hv2
    · intro s hs g hg
      have hsb : s ∈ Ioc b S := ⟨by linarith [hR₁.1, hs.1], hs.2.le⟩
      rcases lt_or_ge s t with h | h
      · exact ride_step (hA 1) (hFo 1) hb₁ (fun y _ => hloc1 y) hg
          (hit1 s hsb (hseen s ⟨by linarith [hsb.1], h⟩)
            (fresh_dense hx hgen i (F.m 1) hinj ⟨by linarith [hsb.1], h.le⟩))
      by_cases hcase : s = t ∨ x.1.η s ∈ x.1.η '' Ioo u d
      · refine hCt i hi c u d S ⟨hcu, hcl, hinj⟩ hint hud (hdb.trans hbt) htS hinjS hcon
          b₀ hb₀ b₁ hb₁ r₀ r₁ s g₀ g ⟨hca.trans har, hR₀.1.trans hsu⟩
          ⟨hdb.trans hbr, hR₁.1.trans hst⟩ ⟨h, hs.2⟩ ?_ (fun v hv' => hM0 v (hr₀d hv'))
          (fun v hv' => hM1 v (hr₁S hv')) hG₀ hg ?_ ?_ ?_ hcase
        · exact fun v hv' => hMO (hv'.imp (fun h => hr₀d h) fun h => hr₁S h)
        · rw [hEq₀]
          exact disjoint_left.2 fun v hv1 hv2 =>
            (hE₀ hv1).1.2 (image_mono hr₁S hv2)
        · rw [hg.start_eq hR₁]
          exact disjoint_left.2 fun v hv1 hv2 =>
            (hE₁ hv1).1.1.2 (image_mono hr₀d hv2)
        · rw [hEq₀, hg.start_eq hR₁]
          exact disjoint_left.2 fun v hv1 hv2 => (hE₁ hv2).1.2 hv1
      · rw [not_or] at hcase
        have hts : t < s := lt_of_le_of_ne h (Ne.symm hcase.1)
        have hnew : x.1.η s ∉ x.1.η '' Icc u t := fun h' =>
          hcase.2 (hcon s ⟨hts, hs.2.le⟩ h')
        exact ride_step (hA 1) (hFo 1) hb₁ (fun y _ => hloc1 y) hg
          (hit1 s hsb (hfs i hi s (fresh_of_new hx i 0 hcl hts hs.2 hinjS hnew))
            (fresh_before hx i (F.m 1) hcl hts
              (hinjS.mono (Icc_subset_Icc_right hs.2.le)) hnew).frequently)
  have hfin := across_of_ride hv hx hN hTy hRe hb₁ hG₁ (hR₁.1.trans hst) hTS
    (by rw [hpos1]; exact fun v hv' => hMO (Or.inr (hr₁S hv')))
    (fun v hv' => hM1 v (hr₁S hv'))
    (by rw [hG₁.start_eq hR₁]; exact fun v hv' => (hE₁ hv').1.1.1)
  rw [hm1] at hfin
  exact hfin

end IGBlueprint.Lib.N28_2
