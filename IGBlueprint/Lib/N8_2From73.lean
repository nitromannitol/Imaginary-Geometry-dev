import IGBlueprint.Lib.N8_2Root
import IGBlueprint.Lib.N8_2Factor
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N8_2PassPrem

/-!
# Node 8.2: the premises supplied by node 7.3

`n73`, `passesMeasurable` and `wordFacts` discharge the 7.3 premises of the 8.2 modules.
`chartCode` is the measurable retained-chart code of a left pass, equal almost surely to
`N8_2Factor.downChart` on the closed half-plane. `n8_2_of_nearTop` is 8.2 from `NearTop` alone.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2From73
open IGBlueprint IGBlueprint.Lib

theorem n73 : N8_2Half.N73 := fun k s u hk hu => N7_3.n7_3_strict k s u hk hu

theorem passesMeasurable {k : ℝ} (hk : ordinary k) : N8_2Root.PassesMeasurable k :=
  fun _ hw => N7_3OnePass.aemeasurable_bothPasses hk hw

theorem wordFacts {k : ℝ} (hk : ordinary k) :
    (Measurable fun p : Side × Wall => passWord k p.1 p.2) ∧
      (Measurable fun w : Word => w.field k) ∧ ∀ w : Word, IsProbabilityMeasure (w.field k) :=
  ⟨N7_3Base.measurable_passWord_joint k, N7_3Base.measurable_word_field k hk.1,
    N7_3Base.isProbabilityMeasure_word_field hk.1⟩

/-- 8.2 from the comparison of the downward marginals alone. -/
theorem n8_2_of_nearTop {k : ℝ} (hk : ordinary k) (hnear : N8_2Root.NearTop k) (M : Curve)
    (hm : Middle M) (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Tendsto b atTop atTop) :
    WeakFor Curve.fd atTop (fun n => shieldLaw k .left (u.changeTop (b n)) M)
      (shieldLaw k .left u M) :=
  N8_2Root.n8_2_of_core n73 k hk (passesMeasurable hk) (N8_2Root.topCore_of_near n73 hk hnear)
    M hm u hu h b hc hb

/-- The exchange `z ↦ -z⁻¹` as a code on the closed half-plane. -/
def exCode : C(N42_1ChartRead.K, Sph) :=
  ⟨fun z => exchange z, N17_2Rev.continuous_exchange.continuousOn.restrict⟩

/-- The measurable code of the retained chart, read from the end data of a left pass. -/
def chartCode (r : N8_2Down.UpData) : C(N42_1ChartRead.K, Sph) :=
  N42_1RecordOperations.compCode
    (N7_3Pocket.wallChartAt Side.left.opp Side.left.opp.sign (N8_2Down.arcOf r.2.1), exCode)

theorem measurable_chartCode : Measurable chartCode := by
  have h1 : Measurable fun r : N8_2Down.UpData => N8_2Down.arcOf r.2.1 :=
    N7_3Geometry.measurable_arcOf.comp (measurable_fst.comp measurable_snd)
  exact N42_1RecordOperations.measurable_compCode.comp
    (((N7_3Pocket.measurable_wallChartAt _ _).comp h1).prodMk measurable_const)

/-- The chart code reads the retained chart of almost every left pass. -/
theorem chartCode_eq {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid) :
    ∀ᵐ h ∂(passWord k .left u).field k, ∀ z : N42_1ChartRead.K,
      chartCode (N8_2Down.upData k u h) z = N8_2Factor.downChart (N8_2Down.upData k u h) z := by
  filter_upwards [(N7_3.n7_3_strict k .left u hk hu).2.2.1] with h hh z
  have h1 := hh.1
  have hspec : N9_8.ispec (upPass k .left u h).arc Side.left.opp.sign (upPass k .left u h).retained :=
    (N7_3Pocket.full_ray_pocket h1.2.2.1 h1.2.1 h1.2.2.2.1).1
  have hfit := (N7_3Pocket.wallChartAt_and_fit (s := Side.left.opp) (x := Side.left.opp.sign)
    (N7_3OnePass.sign_mem_ray _) hspec).1
  have hz := N7_3Pocket.exchange_mem_closure_half z.2
  have h2 := hfit hz
  rw [N7_3Pocket.fill_at _ hz] at h2
  exact (N42_1RecordOperations.compCode_eq
    (fun w => N7_3Pocket.exchange_mem_closure_half w.2) z).trans h2

/-- **The coded arc is the arc of the pass**, for any fresh family of passes on a fixed side with
valid walls: after more steps than the wall has marks the coded pass is finished. -/
theorem ae_codedArc_pass {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side) {prior : Ω → X} (F : Ω → Pass)
    (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s) (hv : ∀ᵐ ω ∂P, (F ω).data.valid)
    (hfr : Pass.fresh P k prior F) :
    ∀ᵐ ω ∂P, ∀ N, (F ω).data.steps.length < N →
      N8_2PassPrem.codedArc k s (passWord k s (F ω).data) N (F ω).field = (F ω).arc := by
  have hdone : ∀ n, AEMeasurable (fun ω => ((F ω).cursor n).done) P := fun n => by
    have hm : Measurable fun z : X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall =>
        (z.2.1 n).2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))))
    exact hm.comp_aemeasurable hfr.2.1
  have hc0 : ∀ ω, (F ω).cursor 0 = Cursor.beginPass k s (F ω).data (F ω).field := fun ω => by
    simp [Pass.cursor, hFk ω, hFs ω]
  have hbase : ∀ n, ∀ᵐ ω ∂P, N7_3Geometry.CursorGeom k s (F ω).data (F ω).field ((F ω).cursor n) ∧
      (((F ω).cursor n).done = false →
        N7_3Base.sepSiteCount s ((F ω).cursor n).w + n ≤ (F ω).data.steps.length) := by
    intro n
    induction n with
    | zero =>
      filter_upwards [hv] with ω hω
      rw [hc0 ω]
      exact ⟨N7_3Geometry.cursorGeom_beginPass hk s hω _, fun _ => by
        simpa [Cursor.beginPass] using N7_3Base.sepSiteCount_passWord_le k s (F ω).data⟩
    | succ n ih =>
      exact (N7_3OnePass.ae_step_geom_and_count hk s F hFk hFs n (hfr.1 n)
        (ih.mono fun _ h => h.1) (ih.mono fun _ h => h.2) (hdone n)).mono fun _ h => ⟨h.1, h.2.1⟩
  have hreg := fun n => N7_3OnePass.ae_step_geom_and_count hk s F hFk hFs n (hfr.1 n)
    ((hbase n).mono fun _ h => h.1) ((hbase n).mono fun _ h => h.2) (hdone n)
  filter_upwards [ae_all_iff.2 hbase, ae_all_iff.2 hreg] with ω hb hr N hN
  have hd : ((F ω).cursor N).done = true := by
    by_contra h
    have := (hb N).2 (Bool.eq_false_iff.2 h)
    omega
  have hm := N7_3Geometry.stepCode_matches_cursor hk (hFk ω) N
    (fun j _ => by rw [hFs ω]; exact (hb j).1)
    (fun j _ h1 h2 => by
      obtain ⟨g, c, w, _, _, _, z, f⟩ := (hr j).2.2 h1 h2
      exact ⟨g, c, w, z, f⟩)
  have hpast := hm.2.2.2.1
  rw [hFs ω] at hpast
  have hle : (F ω).length ≤ N := Nat.sInf_le (s := {n | ((F ω).cursor n).done = true}) hd
  have hl : ((F ω).cursor (F ω).length).done = true :=
    Nat.sInf_mem (s := {n | ((F ω).cursor n).done = true}) ⟨N, hd⟩
  exact hpast.trans (congrArg Cursor.past (N7_3OnePass.cursor_stay hl hle))

/-- The coded arc is jointly measurable in the starting word and the field. -/
theorem measurable_codedArc_joint (k : ℝ) (s : Side) (N : ℕ) :
    Measurable fun q : Word × HField => N8_2PassPrem.codedArc k s q.1 N q.2 := by
  have h0 : Measurable fun q : Word × HField =>
      ((((N7_3Geometry.idCode, q.1, false, Curve.const (pt 0)) : N7_3Geometry.CodedCursor), q.2) :
        N7_3Geometry.CodedCursor × HField) :=
    (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk
      measurable_const))).prodMk measurable_snd
  have h1 := ((N7_3Geometry.measurable_stepCode k s).iterate N).comp h0
  exact (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp h1

theorem countable_side : Countable Side := by
  haveI : Finite Side := Finite.of_injective (fun s : Side => decide (s = Side.left)) fun a b h => by
    cases a <;> cases b <;> simp_all
  infer_instance

attribute [local irreducible] N8_2PassPrem.codedArc

/-- The measurable code of the turned-pass arc, from the upward side, the remaining wall and the
upward noise. -/
def arcCode (k : ℝ) (p : (Side × Wall) × HField) : Curve :=
  N8_2PassPrem.codedArc k p.1.1.opp (passWord k p.1.1.opp p.1.2.flip) (p.1.2.flip.steps.length + 1)
    (N7_3Base.turnedField k p.1.1 p.2)

theorem measurable_arcCode {k : ℝ} (hk : ordinary k) : Measurable (arcCode k) := by
  have hflip : Measurable fun p : (Side × Wall) × HField => p.1.2.flip :=
    N7_3Base.measurable_wall_flip.comp (measurable_snd.comp measurable_fst)
  have hsteps : Measurable fun u : Wall => u.steps :=
    measurable_snd.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))
  haveI := countable_side
  have hn : Measurable fun p : (Side × Wall) × HField => p.1.2.flip.steps.length + 1 :=
    (measurable_of_countable fun n : ℕ => n + 1).comp
      (N7_3Base.measurable_marks_length.comp (hsteps.comp hflip))
  have hG : Measurable fun q : (Wall × HField) × (Side × ℕ) =>
      N8_2PassPrem.codedArc k q.2.1.opp (passWord k q.2.1.opp q.1.1) q.2.2
        (N7_3Base.turnedField k q.2.1 q.1.2) := by
    refine measurable_from_prod_countable_left fun c => ?_
    have hw : Measurable fun q : Wall × HField => passWord k c.1.opp q.1 :=
      (N7_3Base.measurable_passWord k c.1.opp).comp measurable_fst
    have hy : Measurable fun q : Wall × HField => N7_3Base.turnedField k c.1 q.2 :=
      (N7_3Base.measurable_turnedField hk.1 c.1).comp measurable_snd
    exact (measurable_codedArc_joint k c.1.opp c.2).comp (hw.prodMk hy)
  have hM : Measurable fun p : (Side × Wall) × HField => ((p.1.2.flip, p.2),
      (p.1.1, p.1.2.flip.steps.length + 1)) :=
    (hflip.prodMk measurable_snd).prodMk ((measurable_fst.comp measurable_fst).prodMk hn)
  exact hG.comp hM

/-- The arc code reads the turned pass of almost every left pass. -/
theorem arcCode_eq {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid) :
    ∀ᵐ h ∂(passWord k .left u).field k,
      arcCode k (((upPass k .left u h).side, (upPass k .left u h).remaining),
          (upPass k .left u h).noise) =
        N8_2Factor.flipArc k (upPass k .left u h).side (upPass k .left u h).remaining
          (upPass k .left u h).noise := by
  have h73 := N7_3.n7_3_strict k .left u hk hu
  haveI : IsProbabilityMeasure ((passWord k .left u).field k) := h73.2.1
  have hv : ∀ᵐ h ∂(passWord k .left u).field k, (upPass k .left u h).down.data.valid :=
    h73.2.2.1.mono fun h hh => N7_2Algebra.Wall.valid_flip hh.1.2.2.2.2.2.2.1.1
  filter_upwards [ae_codedArc_pass hk Side.left.opp (fun h => (upPass k .left u h).down)
    (fun _ => rfl) (fun _ => rfl) hv h73.2.2.2.2.1] with h hh
  exact hh _ (Nat.lt_succ_self _)

end IGBlueprint.Lib.N8_2From73
