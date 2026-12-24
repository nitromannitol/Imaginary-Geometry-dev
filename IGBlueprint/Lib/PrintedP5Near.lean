import IGBlueprint.Lib.N46_2FinLocA
import IGBlueprint.Lib.N46_2FinLocC
import IGBlueprint.Lib.PrintedP5Read

/-!
# Theorem 1.7 of Imaginary Geometry IV: fields which agree on a window have the same line inside it

`Alike p W h h'`: the two fields agree on the window `W` up to an integer times the period. As long as the line
of the first field stays in `W`, the line of the second one runs through the same points, with the same
logarithms (`follow_alike`): the first front is read off a small disk in `W`, and afterwards the flow is unique.
Hence the two lines have the same past up to that size, a stopping time which is reached there is the same for
both, and so is the stopped line (`stop_alike`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N46_2Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w u₀ : ℂ} {U W : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h h' : Fld U}

/-- The two fields agree on `W`, up to an integer times the period. -/
def Alike (p : Seed) (W : Window) (h h' : Fld U) : Prop :=
  fieldCongr (sd p.q).r (restrictField W h) (restrictField W h')

theorem Alike.symm (H : Alike p W h h') : Alike p W h' h := fc_symm H

/-- The fields on a sheet over a window inside `W` agree as well. -/
theorem Alike.sheet (H : Alike p W h h') {N : Window} (hN : N ≤ W) (hW : W ≤ U) (l : Sheet) :
    fieldCongr (sd p.q).r (l.field N p h) (l.field N p h') := by
  have h1 := fc_restrict hN H
  rw [N21_2Fin.restrict_restrict hN hW, N21_2Fin.restrict_restrict hN hW] at h1
  obtain ⟨j, hj⟩ := h1
  refine ⟨j, ?_⟩
  unfold Sheet.field
  rw [hj]
  exact add_right_comm _ _ _

/-- On a label the good plane fields of the two fields agree near a point of `W`. -/
theorem label_alike (H : Alike p W h h') (hW : W ≤ U) {L : Lab} (hL : L.ok U) {g g' : PlaneField}
    (hf : Fits p.q p h L g) (hf' : Fits p.q p h' L g') {x : ℂ} (hx : x ∈ points L.win) (hxW : x ∈ points W) :
    ∃ δ > 0, Metric.ball x δ ⊆ points L.win ∧
      fieldCongr (sd p.q).r (restrictField (ballWin x δ) g) (restrictField (ballWin x δ) g') := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (L.win.isOpen.inter W.isOpen) x ⟨hx, hxW⟩
  have h1 : ballWin x δ ≤ L.win := by
    show points (ballWin x δ) ⊆ _
    rw [points_ball]; exact fun y hy => (hsub hy).1
  have h2 : ballWin x δ ≤ W := by
    show points (ballWin x δ) ⊆ _
    rw [points_ball]; exact fun y hy => (hsub hy).2
  exact ⟨δ, hδ, fun y hy => (hsub hy).1,
    fc_trans (fc_symm (hf.restrict hL h1)) (fc_trans (H.sheet h2 hW L.sh) (hf'.restrict hL h1))⟩

/-- A path of ordinary rays of `h` is, inside `W`, a path of ordinary rays of `h'`. -/
theorem fl_alike (H : Alike p W h h') (hW : W ≤ U) (hh : Gh hk hG F φ w h') {y : ℝ → ℂ} {t : ℝ}
    (hx : Complex.exp (y t) ∈ points W) (hf : Fl hk hG F φ w p h y t) : Fl hk hG F φ w p h' y t := by
  obtain ⟨L, g, j, s, s', hL, hg, hfit, hx₀, hlog, -, -, hgm⟩ := hf
  obtain ⟨g', ⟨hg', -⟩, hfit'⟩ := hh L hL
  obtain ⟨δ, hδ, hsub, hN⟩ := label_alike H hW hL hfit hfit' hx₀ hx
  obtain ⟨i, v, v', h1, -, h3, h4⟩ := move_field hg hg' hN (i := j + 1) (s := s) hgm.pos
    (ε := δ / 2) (by linarith) (by linarith)
  exact ⟨L, g', i, v, v', hL, hg', hfit', hx₀, hlog, h1,
    fun q hq => hsub (Metric.ball_subset_ball (by linarith) (h4 q hq)), hgm.trans h3⟩

/-- A travel disk with its collar in `W` reads the same graph from both fields. -/
theorem read_alike (H : Alike p W h h') (hW : W ≤ U) {d : TravelDisk} (hd : d.collar ≤ W) (z : ℂ) (v : ℝ)
    (l : Sheet) : d.read p z v l h = d.read p z v l h' := by
  have h1 : reduceField (sd p.q).r (moveField (around d.collar z) z v (l.field d.collar p h)) =
      reduceField (sd p.q).r (moveField (around d.collar z) z v (l.field d.collar p h')) :=
    fc_move (fun y hy => N25_1Fin.mem_around.1 hy) (H.sheet hd hW l)
  exact congrArg (fun x => (d.graph p.q z x).map (translate z)) h1

/-- **As long as the line of `h` stays in `W`, the line of `h'` follows it.** -/
theorem follow_alike (hv : φ * (sd p.q).σ = v) (H : Alike p W h h') (hW : W ≤ U)
    (hh : Gh hk hG F φ w h) (hh' : Gh hk hG F φ w h') {a a' : OffRay}
    (ha : a.continuation p u₀ v h) (ha' : a'.continuation p u₀ v h') {B : ℝ} (hB : 0 < B)
    (hin : ∀ t ∈ Icc 0 B, a.pos t ∈ points W) : ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ Fol a.u a'.u 0 B σ := by
  have ra := reg_of_cont (hk := hk) (hG := hG) hv hh ha
  have ra' := reg_of_cont (hk := hk) (hG := hG) hv hh' ha'
  have e0 : a.u 0 = a'.u 0 := (ra.zero 0 le_rfl).trans (ra'.zero 0 le_rfl).symm
  -- the same beginning, read off a small disk in `W`
  have hw : Complex.exp u₀ ∈ points W := by
    have h1 : Complex.exp (a.u 0) ∈ points W := hin 0 ⟨le_rfl, hB.le⟩
    rwa [ra.zero 0 le_rfl] at h1
  obtain ⟨d, l, hd, hdi, hl0, hl, hlog, -⟩ := exists_travel hw (c := u₀) rfl
  have hdU : d.allowed U :=
    ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.trans fun y hy => ⟨hW hy.1, hy.2⟩⟩
  have hc : d.collar ≤ W := by
    have h1 : points d.collar ⊆ points d.outer := by
      show points (ballWin _ _) ⊆ points (ballWin _ _)
      rw [points_ball, points_ball]
      exact Metric.ball_subset_ball (by linarith [hd.1])
    exact fun y hy => (hd.2.2.2 (subset_closure (h1 hy))).1
  obtain ⟨s, hs, h1⟩ := ha.2.1 d hdU hdi l hl0 hl hlog
  obtain ⟨t, ht, h2⟩ := ha'.2.1 d hdU hdi l hl0 hl hlog
  have he : arc (fun r => Complex.exp (a.u r)) 0 s = arc (fun r => Complex.exp (a'.u r)) 0 t :=
    h1.trans ((read_alike H hW hc _ _ _).trans h2.symm)
  obtain ⟨σ₀, h3, -, h5⟩ := fol_of_arcs hs ht ra.pos_cont.continuousOn
    (fun q hq => (ra.fl q hq.1).locArc) ra'.pos_cont.continuousOn
    (fun q hq => (ra'.fl q hq.1).locArc) he
  -- and afterwards the flow is unique
  obtain ⟨σ, h6, h7⟩ := follow_all (hk := hk) (hG := hG) (F := F) (φ := φ) (w := w) (h := h')
    (x := a.u) (y := a'.u) (B := B) (s₀ := min s B) ra.cont.continuousOn ra'.cont e0
    (fun r hr => fl_alike H hW hh' (hin r ⟨hr.1.le, hr.2.le⟩) (ra.fl r hr.1)) ra'.fl
    (fun r _ => ra'.nolim _ ⟨ra.mem r, Complex.exp_ne_zero _⟩) (lt_min hs hB) (min_le_right _ _) h3
    (h5.mono' le_rfl (min_le_left _ _))
  have h8 : EqOn a.u (fun r => a'.u (σ r)) (Icc 0 B) :=
    log_eqOn isPreconnected_Icc ra.cont.continuousOn (ra'.cont.comp_continuousOn h7.cont)
      (fun r hr => (h7.pos r hr).symm) (a := 0) ⟨le_rfl, hB.le⟩ (by show a.u 0 = a'.u (σ 0); rw [h6, e0])
  exact ⟨σ, h6, h7.cont, h7.mono, fun r hr => (h8 hr).symm⟩

/-! ### Two lines, one of which follows the other up to a time -/

section Upto
variable {a a' : OffRay} {B : ℝ} {σ : ℝ → ℝ}

theorem lifted_fol (ha : Continuous a.u) (ha' : Continuous a'.u) (h0 : σ 0 = 0) (hσ : Fol a.u a'.u 0 B σ)
    {t : ℝ} (ht : t ∈ Icc 0 B) : a'.liftedPart (σ t) = a.liftedPart t := by
  rw [lifted_eq, lifted_eq]
  rcases ht.1.lt_or_eq with h1 | rfl
  · have h2 := arc_of_fol h1 ha.continuousOn ha'.continuousOn (hσ.mono' le_rfl ht.2)
    rw [h0] at h2
    exact h2.symm
  · have h2 := hσ.pos 0 ht
    rw [h0] at h2
    rw [h0]
    refine N17_2Chart.ofFun_congr fun q => ?_
    rw [sub_zero, zero_mul, zero_add, h2]

theorem size_fol (ha : Continuous a.u) (ha' : Continuous a'.u) (h0 : σ 0 = 0) (hσ : Fol a.u a'.u 0 B σ)
    {t : ℝ} (ht : t ∈ Icc 0 B) : a'.size (σ t) = a.size t := by
  unfold OffRay.size
  rw [lifted_fol ha ha' h0 hσ ht]

theorem fol_nonneg (h0 : σ 0 = 0) (hσ : Fol a.u a'.u 0 B σ) {t : ℝ} (ht : t ∈ Icc 0 B) : 0 ≤ σ t := by
  rw [← h0]
  exact hσ.mono.monotoneOn ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

theorem sample_fol (ha : Arcy a) (ha' : Arcy a') (hB : 0 ≤ B) (h0 : σ 0 = 0) (hσ : Fol a.u a'.u 0 B σ)
    {q : ℚ} (hq : (q : ℝ) ≤ a.size B) : a'.sample q = a.sample q := by
  have h1 : ∀ c, a.sample q = some c → a'.sample q = some c := fun c hc => by
    obtain ⟨t, ht, h2, h3⟩ := (sample_iff ha).1 hc
    have h4 : t ∈ Icc 0 B :=
      ⟨ht, not_lt.1 fun h => absurd (size_lt ha hB h) (not_lt.2 (h2.trans_le hq))⟩
    exact (sample_iff ha').2 ⟨σ t, fol_nonneg h0 hσ h4, (size_fol ha.1 ha'.1 h0 hσ h4).trans h2,
      (lifted_fol ha.1 ha'.1 h0 hσ h4).trans h3⟩
  have h2 : ∀ c, a'.sample q = some c → a.sample q = some c := fun c hc => by
    obtain ⟨t', ht', h2, h3⟩ := (sample_iff ha').1 hc
    have hBB : B ∈ Icc 0 B := ⟨hB, le_rfl⟩
    have h4 : t' ≤ σ B := not_lt.1 fun h => by
      have h5 := size_lt ha' (fol_nonneg h0 hσ hBB) h
      rw [size_fol ha.1 ha'.1 h0 hσ hBB, h2] at h5
      exact absurd h5 (not_lt.2 hq)
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hB hσ.cont ⟨by rw [h0]; exact ht', h4⟩
    exact (sample_iff ha).2 ⟨t, ht.1, (size_fol ha.1 ha'.1 h0 hσ ht).symm.trans h2,
      (lifted_fol ha.1 ha'.1 h0 hσ ht).symm.trans h3⟩
  rcases e : a.sample q with _ | c
  · rcases e' : a'.sample q with _ | c
    · rfl
    · rw [h2 c e'] at e; cases e
  · exact h1 c e

theorem past_fol (ha : Arcy a) (ha' : Arcy a') (hB : 0 ≤ B) (h0 : σ 0 = 0) (hσ : Fol a.u a'.u 0 B σ)
    {s : ℝ} (hs : s ≤ a.size B) : offPast a' s = offPast a s := by
  funext q
  unfold offPast
  by_cases hq : (q : ℝ) ≤ s
  · rw [ite_eq_left hq, ite_eq_left hq, sample_fol ha ha' hB h0 hσ (hq.trans hs)]
  · rw [ite_eq_right hq, ite_eq_right hq]

/-- The time at which the size at time `t` is reached is `t`. -/
theorem offTime_size (ha : Arcy a) {t : ℝ} (ht : 0 ≤ t) : offTime a (a.size t) = t := by
  have e : {r : ℝ | 0 ≤ r ∧ a.size r = a.size t} = {t} := by
    ext r
    constructor
    · rintro ⟨h1, h2⟩
      exact N53_1Fin.size_inj ha h1 ht h2
    · rintro rfl
      exact ⟨ht, rfl⟩
  unfold offTime
  rw [e, csInf_singleton]

theorem stopped_fol (ha : Arcy a) (ha' : Arcy a') (h0 : σ 0 = 0) (hσ : Fol a.u a'.u 0 B σ) {t : ℝ}
    (ht : t ∈ Icc 0 B) : offStopped a' (a.size t) = offStopped a (a.size t) := by
  have h1 : offStopped a' (a.size t) = a'.liftedPart (σ t) := by
    unfold offStopped
    rw [← size_fol ha.1 ha'.1 h0 hσ ht, offTime_size ha' (fol_nonneg h0 hσ ht)]
  rw [h1, lifted_fol ha.1 ha'.1 h0 hσ ht]
  unfold offStopped
  rw [offTime_size ha ht.1]

end Upto

/-! ### The stopping time -/

/-- A time which is decided, at rational sizes, by the past of the line. -/
def StopRule (C : ℚ → Set (ℚ → Option Curve)) (a : OffRay) (T : ℝ) : Prop :=
  ∀ s : ℚ, T ≤ s ↔ offPast a s ∈ C s

/-- **A line stopped inside `W` is the same for both fields.** -/
theorem stop_alike (hv : φ * (sd p.q).σ = v) (H : Alike p W h h') (hW : W ≤ U)
    (hh : Gh hk hG F φ w h) (hh' : Gh hk hG F φ w h') {a a' : OffRay}
    (ha : a.continuation p u₀ v h) (ha' : a'.continuation p u₀ v h') {C : ℚ → Set (ℚ → Option Curve)}
    {T T' : ℝ} (hr : StopRule C a T) (hr' : StopRule C a' T') {t : ℝ} (ht : 0 ≤ t) (hT : a.size t = T)
    (hin : ∀ r ∈ Icc 0 t, a.pos r ∈ points W) : T' = T ∧ offStopped a' T' = offStopped a T := by
  -- the line stays in `W` a little longer
  obtain ⟨B, hB, hin'⟩ : ∃ B > t, ∀ r ∈ Icc 0 B, a.pos r ∈ points W := by
    have hc : Continuous a.pos := Complex.continuous_exp.comp ha.1.1
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (W.isOpen.preimage hc) t (hin t ⟨ht, le_rfl⟩)
    refine ⟨t + ε / 2, by linarith, fun r hr => ?_⟩
    rcases le_total r t with h1 | h1
    · exact hin r ⟨hr.1, h1⟩
    · refine hb ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [hr.2]
  have hB0 : 0 ≤ B := ht.trans hB.le
  obtain ⟨σ, h0, hσ⟩ := follow_alike hv H hW hh hh' ha ha' (ht.trans_lt hB) hin'
  have Aa := arcy_of_cont ha
  have Aa' := arcy_of_cont ha'
  have hlt : T < a.size B := hT ▸ size_lt Aa ht hB
  have key : ∀ s : ℚ, (s : ℝ) ≤ a.size B → (T' ≤ s ↔ T ≤ s) := fun s hs => by
    rw [hr s, hr' s, past_fol Aa Aa' hB0 h0 hσ hs]
  have e : T' = T := by
    rcases lt_trichotomy T' T with h1 | h1 | h1
    · obtain ⟨s, h2, h3⟩ := exists_rat_btwn h1
      exact absurd ((key s (h3.le.trans hlt.le)).1 h2.le) (not_le.2 h3)
    · exact h1
    · obtain ⟨s, h2, h3⟩ := exists_rat_btwn (lt_min h1 hlt)
      exact absurd ((key s (h3.le.trans (min_le_right _ _))).2 h2.le)
        (not_le.2 (h3.trans_le (min_le_left _ _)))
  refine ⟨e, ?_⟩
  rw [e, ← hT]
  exact stopped_fol Aa Aa' h0 hσ ⟨ht, hB.le⟩

/-- The points on a stopped line are the points of the line up to its time. -/
theorem offSet_stopped {a : OffRay} (ha : Continuous a.u) (s : ℝ) :
    offSet (offStopped a s) = a.pos '' Icc 0 (offTime a s) := by
  have e : (offStopped a s).finiteTrace = a.u '' Icc 0 (offTime a s) := by
    unfold Curve.finiteTrace offStopped
    rw [N46_1.trace_liftedPart a ha (offTime_nonneg a s)]
    exact preimage_image_eq _ (OnePoint.coe_injective)
  unfold offSet
  rw [e, image_image]
  rfl

end IGBlueprint.PrintedP5
