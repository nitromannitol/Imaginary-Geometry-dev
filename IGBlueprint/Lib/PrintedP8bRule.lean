import IGBlueprint.S29Off
import IGBlueprint.S27Common
import IGBlueprint.Lib.N29_12Fin

/-!
# Off-singularity lines: the interaction rule

Theorem 1.7 (ii) for two flow lines of the conic field started away from the singularity:
`conic_off_rule_every_any`, at every meeting, with one integer for all meetings and all turns (the two
starting points may coincide), its form `conic_off_rule_every` for two different points, and its
corollary `conic_off_rule` at fresh meetings.

Each line is followed, near each time, by an ordinary ray of a plane field which agrees with the
conic field up to a whole multiple of the plane period. The exact heights of such a ray are read
from the field near it (`Rd`), so the integer between the angle of the line and the heights read
from the field does not depend on the time (`Rdg.unique`). At a contact both lines are followed by
rays of one plane field, where the contact rule of the plane applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N25_2
open IGBlueprint.Lib.N27_5FinHR (Rd Reads Exit NChart Rg rp heights_of_reads ae_rd)
open IGBlueprint.Lib.N27_5Fin (Foll)

/-! ### Another turn of the logarithm -/

private theorem log_turn (L : Lab) (m : ℤ) (x : ℂ) :
    ({L with N := L.N + m} : Lab).sh.log x = L.sh.log x + (fullTurn * m : ℝ) * Complex.I := by
  show Complex.log _ + Complex.log _ + fullTurn * ((L.N + m : ℤ) : ℂ) * Complex.I =
    Complex.log _ + Complex.log _ + fullTurn * (L.N : ℂ) * Complex.I + _
  push_cast
  ring

private theorem exp_turn (z : ℂ) (m : ℤ) :
    Complex.exp (z + (fullTurn * m : ℝ) * Complex.I) = Complex.exp z := by
  have e : ((fullTurn * m : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * π * Complex.I) := by
    unfold fullTurn
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Another turn of the logarithm changes the conic field of a sheet by a constant. -/
private theorem field_turn (p : Seed) {U : Window} (h : Fld U) {L : Lab} (hL : L.ok U) (m : ℤ) :
    ({L with N := L.N + m} : Lab).sh.field L.win p h =
      shift (L.sh.field L.win p h) (-(p.A * fullTurn * m)) := by
  set L' : Lab := {L with N := L.N + m} with hL'd
  have hL' : L'.ok U := hL
  have hw : L'.win = L.win := rfl
  have hlog : ∀ w, L'.sh.log w = L.sh.log w + (fullTurn * m : ℝ) * Complex.I := log_turn L m
  have hins : ∀ w, L'.sh.insertion p w = L.sh.insertion p w + -(p.A * fullTurn * m) := by
    intro w
    unfold Sheet.insertion
    rw [hlog]
    simp [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re]
    ring
  have hli : ∀ M : Lab, M.ok U → LocallyIntegrableOn (M.sh.insertion p) (points M.win) := by
    intro M hM
    have hc : ContinuousOn M.sh.log (points M.win) := hM.over.1.continuousOn
    refine ContinuousOn.locallyIntegrableOn ?_ M.win.isOpen.measurableSet
    unfold Sheet.insertion
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hc)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hc)))
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  rw [IGBlueprint.Lib.N25_2Pin.shift_apply]
  show restrictField L.win h φ + regular L.win (L'.sh.insertion p) φ =
    restrictField L.win h φ + regular L.win (L.sh.insertion p) φ + _
  have h1 : regular L.win (L'.sh.insertion p) φ = ∫ z, L'.sh.insertion p z * φ z :=
    regular_apply (hli L' hL') φ
  rw [h1, regular_apply (hli L hL) φ, add_assoc]
  congr 1
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  have hsupp : ∀ f : ℂ → ℝ, Function.support (fun z => f z * φ z) ⊆ tsupport (φ : ℂ → ℝ) :=
    fun f z hz => subset_closure fun h0 => hz (by show f z * φ z = 0; rw [h0, mul_zero])
  have hint : Integrable fun z => L.sh.insertion p z * φ z :=
    (integrableOn_iff_integrable_of_support_subset (hsupp _)).1
      (((hli L hL).integrableOn_compact_subset φ.tsupport_subset hK).mul_continuousOn
        φ.contDiff.continuous.continuousOn hK)
  have hφ : Integrable fun z => φ z :=
    φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  simp only [hins, add_mul]
  rw [integral_add hint (hφ.const_mul _), integral_const_mul]
  rfl

/-- **A flow path read on another turn.** -/
private theorem Fl.turn {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}
    {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {w : ℂ} {U : Window} {h : Fld U}
    {u : ℝ → ℂ} {t : ℝ} (H : Fl hk hG F φ w p h u t) (m : ℤ) :
    Fl hk hG F (φ + p.A * fullTurn * m / p.σ) w p h
      (fun r => u r + (fullTurn * m : ℝ) * Complex.I) t := by
  obtain ⟨L, g, j, s, s', hL, hg, hf, hx, hlog, hss, hmem, hgm⟩ := H
  set c : ℝ := p.A * fullTurn * m with hc
  have e2 : ∀ z, ln F (φ + c / p.σ) z (shift g (-c)) = ln F φ z g := fun z =>
    ln_shift (F := F) hk φ c z g
  have hexp : ∀ r, Complex.exp (u r + (fullTurn * m : ℝ) * Complex.I) = Complex.exp (u r) :=
    fun r => exp_turn _ _
  refine ⟨{L with N := L.N + m}, shift g (-c), j, s, s', hL, hg.shift c, ?_, ?_, ?_, hss, ?_, ?_⟩
  · show fieldCongr (sd p.q).r (({L with N := L.N + m} : Lab).sh.field L.win p h)
      (restrictField L.win (shift g (-c)))
    obtain ⟨j', hj⟩ := hf
    refine ⟨j', ?_⟩
    rw [field_turn p h hL m, restrict_shift le_top, hj, IGBlueprint.Lib.N25_2Pin.shift_shift,
      IGBlueprint.Lib.N25_2Pin.shift_shift, add_comm]
  · rw [hexp]; exact hx
  · show ({L with N := L.N + m} : Lab).sh.log (Complex.exp (u t + (fullTurn * m : ℝ) * Complex.I)) =
      u t + (fullTurn * m : ℝ) * Complex.I
    rw [exp_turn, log_turn, hlog]
  · intro q hq
    rw [e2]
    exact hmem q hq
  · rw [e2]
    simpa only [hexp] using hgm

/-! ### Changing the gauge of two passages

A common constant added to the heights of two passages, and whole turns moved from the angle of a
passage to its offset, do not change any clause of the contact rule. -/

private def gauge (k : ℝ) (a : Passage) (δ : ℝ) (e : ℤ) : Passage :=
  ⟨a.I, a.pos, fun r w => a.arg r w + e * fullTurn, a.offset + δ - e * period k⟩

private theorem gauge_gauge (k : ℝ) (a : Passage) (δ : ℝ) (e : ℤ) :
    gauge k (gauge k a δ e) (-δ) (-e) = a := by
  obtain ⟨I, pos, arg, off⟩ := a
  unfold gauge
  simp only [Passage.mk.injEq, true_and]
  refine ⟨?_, by push_cast; ring⟩
  funext r w
  push_cast
  ring

private theorem argOf_turn {x : ℝ} {v : ℂ} (h : ArgOf x v) (e : ℤ) : ArgOf (x + e * fullTurn) v := by
  refine ⟨h.1, ?_⟩
  have : cis (x + e * fullTurn) = cis x := by
    unfold cis
    have h1 := exp_turn ((x : ℂ) * Complex.I) e
    rw [mul_comm (fullTurn : ℝ)] at h1
    rw [← h1]
    congr 1
    push_cast
    ring
  rw [this]
  exact h.2

private theorem localArc_gauge {k : ℝ} {a : Passage} {s δ : ℝ} {e : ℤ} (h : a.localArc s) :
    (gauge k a δ e).localArc s := by
  obtain ⟨d, hd, hI, hc, hi, hs, ha⟩ := h
  exact ⟨d, hd, hI, hc, hi, hs.add continuousOn_const, fun q hq => argOf_turn (ha q hq) e⟩

private theorem path_gauge {k : ℝ} {a : Passage} {δ : ℝ} {e : ℤ} (h : IsPath a) :
    IsPath (gauge k a δ e) :=
  ⟨h.ord, fun s hs => localArc_gauge (h.arc s hs)⟩

private theorem turn_period (k : ℝ) (e : ℤ) : chi k * (e * fullTurn) = e * period k := by
  unfold period fullTurn
  ring

private theorem agrees_gauge {a b : Passage} {k δ s u t v : ℝ} {e e' : ℤ}
    (h : a.agreesOn b k s u t v) : (gauge k a δ e).agreesOn (gauge k b δ e') k s u t v := by
  refine ⟨h.1, fun x hx y hy hxy => ?_⟩
  filter_upwards [h.2 x hx y hy hxy] with z hz
  intro p q h1 h2 h3 h4 h5 h6 h7 h8
  have := hz h1 h2 h3 h4 h5 h6 h7 h8
  show a.offset + δ - e * period k + chi k * (a.arg p.1 q.1 + e * fullTurn) =
    b.offset + δ - e' * period k + chi k * (b.arg p.2 q.2 + e' * fullTurn)
  rw [mul_add, mul_add, turn_period, turn_period]
  linear_combination this

private theorem in_gauge {a b : Passage} {k δ s t : ℝ} {e e' : ℤ} (h : a.matchedIn b k s t) :
    (gauge k a δ e).matchedIn (gauge k b δ e') k s t := by
  obtain ⟨u, hu, v, hv, h1, h2, h3⟩ := h
  exact ⟨u, hu, v, hv, h1, h2, agrees_gauge h3⟩

private theorem out_gauge {a b : Passage} {k δ s t : ℝ} {e e' : ℤ} (h : a.matchedOut b k s t) :
    (gauge k a δ e).matchedOut (gauge k b δ e') k s t := by
  obtain ⟨u, hu, v, hv, h1, h2, h3⟩ := h
  exact ⟨u, hu, v, hv, h1, h2, agrees_gauge h3⟩

private theorem paired_gauge {a b : Passage} {k δ s t : ℝ} {e e' : ℤ} (h : a.pairedAt b s t) :
    (gauge k a δ e).pairedAt (gauge k b δ e') s t :=
  ⟨localArc_gauge h.1, localArc_gauge h.2.1, h.2.2⟩

private theorem signed_gauge {a b : Passage} {k δ s t D : ℝ} {e e' : ℤ} {E : Side}
    (h : a.signed b k s t E D) : (gauge k a δ e).signed (gauge k b δ e') k s t E D := by
  obtain ⟨h1, f, h2, h3, m, n, ⟨h4, h5⟩, h6⟩ := h
  refine ⟨paired_gauge h1, f, h2, h3, m + e, n + e', ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [h4] with u hu
    have hu' : a.arg s u + f.L (a.pos s) (a.pos u) = fullTurn * m := hu
    show a.arg s u + e * fullTurn + f.L (a.pos s) (a.pos u) = fullTurn * ((m + e : ℤ) : ℝ)
    push_cast
    linear_combination hu'
  · filter_upwards [h5] with u hu
    have hu' : b.arg u t + f.L (b.pos u) (b.pos t) =
      Flattening.halfArg E (-f.F (b.pos u)) + fullTurn * n := hu
    show b.arg u t + e' * fullTurn + f.L (b.pos u) (b.pos t) =
      Flattening.halfArg E (-f.F (b.pos u)) + fullTurn * ((n + e' : ℤ) : ℝ)
    push_cast
    linear_combination hu'
  · rw [h6]
    show _ = b.offset + δ - e' * period k - (a.offset + δ - e * period k) +
      (((n + e') - (m + e) : ℤ) : ℝ) * period k
    push_cast
    ring

private theorem raises_gauge {a b : Passage} {k δ D : ℝ} {e e' : ℤ} (h : a.raises b k D) :
    (gauge k a δ e).raises (gauge k b δ e') k D := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j + e' - e, ?_⟩
  show D = b.offset + δ - e' * period k - (a.offset + δ - e * period k) +
    ((j + e' - e : ℤ) : ℝ) * period k
  rw [hj]
  push_cast
  ring

private theorem crosses_gauge {a b : Passage} {k δ s t : ℝ} {e e' : ℤ} {E : Side}
    (h : a.crossesAt b s t E) : (gauge k a δ e).crossesAt (gauge k b δ e') s t E := by
  obtain ⟨h1, f, h2, h3⟩ := h
  exact ⟨paired_gauge h1, f, h2, h3⟩

private theorem onSide_gauge {a b : Passage} {k δ s t : ℝ} {e e' : ℤ} {E : Side}
    (h : a.onSide b s t E) : (gauge k a δ e).onSide (gauge k b δ e') s t E := by
  obtain ⟨h1, f, h2, h3⟩ := h
  exact ⟨paired_gauge h1, f, h2, h3⟩

private theorem rule_gauge {a b : Passage} {k δ s t : ℝ} {e e' : ℤ} (h : a.rule b k s t) :
    (gauge k a δ e).rule (gauge k b δ e') k s t := by
  have ea := gauge_gauge k a δ e
  have eb := gauge_gauge k b δ e'
  have sb : ∀ {E : Side} {D : ℝ}, (gauge k a δ e).signed (gauge k b δ e') k s t E D →
      a.signed b k s t E D := fun hs => by
    have := signed_gauge (δ := -δ) (e := -e) (e' := -e') hs
    rwa [ea, eb] at this
  have cb : ∀ {E : Side}, (gauge k a δ e).crossesAt (gauge k b δ e') s t E →
      a.crossesAt b s t E := fun hs => by
    have := crosses_gauge (k := k) (δ := -δ) (e := -e) (e' := -e') hs
    rwa [ea, eb] at this
  have ob : (gauge k a δ e).matchedOut (gauge k b δ e') k s t → a.matchedOut b k s t := fun hs => by
    have := out_gauge (δ := -δ) (e := -e) (e' := -e') hs
    rwa [ea, eb] at this
  have sdb : ∀ {E : Side}, (gauge k a δ e).onSide (gauge k b δ e') s t E →
      a.onSide b s t E := fun hs => by
    have := onSide_gauge (k := k) (δ := -δ) (e := -e) (e' := -e') hs
    rwa [ea, eb] at this
  obtain ⟨⟨E, D, h1⟩, h2, h3⟩ := h
  refine ⟨⟨E, D, signed_gauge h1⟩, fun E D h4 => ?_, fun E h4 => ?_⟩
  · obtain ⟨h5, h6, h7, h8, h9⟩ := h2 E D (sb h4)
    refine ⟨h5, raises_gauge h6, h7.trans ⟨crosses_gauge, cb⟩, h8.trans ⟨out_gauge, ob⟩,
      h9.trans ⟨fun h10 => ?_, fun h10 => ?_⟩⟩
    · exact ⟨onSide_gauge h10.1, h10.2⟩
    · exact ⟨sdb h10.1, h10.2⟩
  · obtain ⟨D, h5, h6⟩ := h3 E (cb h4)
    exact ⟨D, signed_gauge h5, h6⟩

/-! ### Changing the window and the constant of the height relation -/

private theorem rd_restrict {k : ℝ} {O O' : Window} {h : Fld O'} {a : Passage} {α β α' β' : ℝ}
    (H : Rd k O' h a α β) (hO : O ≤ O') (hα : α ≤ α') (hβ : β' ≤ β)
    (hpos : a.pos '' Icc α' β' ⊆ points O) : Rd k O (restrictField O h) a α' β' := by
  obtain ⟨-, z, hz, H⟩ := H
  refine ⟨hpos, z, hz, fun T q b c w h1 h2 hE => ?_⟩
  have hE' : Exit a O' z T q b c w :=
    ⟨hE.lt, hE.stay, hE.leave, hE.sub.trans hO, hE.start, hE.mem, hE.fresh, hE.next⟩
  obtain ⟨h3, h4⟩ := H T q b c w (hα.trans_lt h1) (h2.trans_le hβ) hE'
  refine ⟨h3, fun Φ hΦ A hA => ?_⟩
  obtain ⟨V, hV, hR⟩ := h4 Φ hΦ A hA
  refine ⟨V, ?_, fun t ht htA t₁ q S ht1 => hR t ht htA t₁ q S (ht1.trans_le hβ)⟩
  have hm : MapsTo Φ (points hWin) (points O) := fun x hx => by
    have h5 : Φ x ∈ Rg a T c (rp w) := hΦ.bij.mapsTo hx
    have h6 := connectedComponentIn_subset _ _ h5
    exact hE.sub (subset_closure h6.1)
  have e : coordField hWin Φ A (chi k) (restrictField O h) = coordField hWin Φ A (chi k) h :=
    IGBlueprint.Lib.N27_1.pullAdd_restrict_input hO hΦ.diff hΦ.bij.injOn hm
      (continuousOn_const.mul hA.1) h
  rw [e]
  exact hV

private theorem rd_shift {k : ℝ} {O : Window} {h : Fld O} {a : Passage} {α β : ℝ}
    (H : Rd k O h a α β) (d : ℝ) :
    Rd k O (shift h d) { a with offset := a.offset + d } α β := by
  obtain ⟨hpos, z, hz, H⟩ := H
  refine ⟨hpos, z, hz, fun T q b c w h1 h2 hE => ?_⟩
  have hE' : Exit a O z T q b c w :=
    ⟨hE.lt, hE.stay, hE.leave, hE.sub, hE.start, hE.mem, hE.fresh, hE.next⟩
  obtain ⟨h3, h4⟩ := H T q b c w h1 h2 hE'
  refine ⟨h3, fun Φ hΦ A hA => ?_⟩
  obtain ⟨V, hV, hR⟩ := h4 Φ hΦ A hA
  refine ⟨V + d, ?_, fun t ht htA t₁ q S ht1 hrun hsec hS r hr => ?_⟩
  · have hm : MapsTo Φ (points hWin) (points O) := fun x hx => by
      have h5 : Φ x ∈ Rg a T c (rp w) := hΦ.bij.mapsTo hx
      have h6 := connectedComponentIn_subset _ _ h5
      exact hE.sub (subset_closure h6.1)
    have e : coordField hWin Φ A (chi k) (shift h d) =
        shift (coordField hWin Φ A (chi k) h) d := by
      have := IGBlueprint.Lib.N21_2Fin.pullAdd_shift (V := hWin) (U := O) (f := Φ)
        (g := fun z => -chi k * A z) (g' := fun z => -chi k * A z) hΦ.diff hΦ.bij.injOn hm
        (continuousOn_const.mul hA.1) d 0 (fun _ _ => (sub_zero _).symm) h
      rwa [sub_zero] at this
    rw [e]
    exact hV.congr (c := d) one_pos fun ψ _ => IGBlueprint.Lib.N25_2Pin.shift_apply _ _ _
  · filter_upwards [hR t ht htA t₁ q S ht1 hrun hsec hS r hr] with y hy y1 y2 y3
    have := hy y1 y2 y3
    show a.offset + d + chi k * a.arg y.1 y.2 = _
    unfold IGBlueprint.Lib.N28_2Fin.hgt at this
    linear_combination this

/-! ### The plane rays from a rational seed -/

section Plane

variable {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F)

/-- A sample of the plane ray of angle `θ` from `z`. -/
private def smp (θ : ℝ) (z : ℂ) : PlaneField → Ray := (exists_ray_sample hk hF θ z).choose

private def pp (θ : ℝ) (z : ℂ) (g : PlaneField) : Passage :=
  Passage.fromRay ⊤ z (smp hk hF θ z g) (sd k) θ 0

/-- The sample is the plane ray, and this ray is regular. -/
private structure Sm (θ : ℝ) (z : ℂ) (g : PlaneField) : Prop where
  eq : ∃ j : ℤ, smp hk hF θ z g = ((ray F θ z g).addIndex j).sequence
  nice : Nice (ray F θ z g)

private theorem ae_sm (θ : ℝ) (z : ℂ) : ∀ᵐ g ∂plaw (sd k), Sm hk hF θ z g := by
  filter_upwards [(exists_ray_sample hk hF θ z).choose_spec.2.2, ae_ray hk hF θ z] with g h1 h2
  exact ⟨h1, h2⟩

variable {hk hF} {θ : ℝ} {z : ℂ} {g : PlaneField}

private theorem Sm.pos (H : Sm hk hF θ z g) : (pp hk hF θ z g).pos = ln F θ z g := by
  obtain ⟨j, hj⟩ := H.eq
  funext t
  unfold pp
  rw [hj]
  exact H.nice.pos_eq t

private theorem Sm.dom (H : Sm hk hF θ z g) : (pp hk hF θ z g).I = univ := by
  obtain ⟨j, hj⟩ := H.eq
  unfold pp
  rw [hj]
  exact H.nice.dom

private theorem Sm.path (H : Sm hk hF θ z g) : IsPath (pp hk hF θ z g) := by
  obtain ⟨j, hj⟩ := H.eq
  unfold pp
  rw [hj]
  exact H.nice.isPath

private theorem Sm.fresh (H : Sm hk hF θ z g) {s : ℝ} (hs : Fr (ln F θ z g) s) :
    (pp hk hF θ z g).fresh s := by
  obtain ⟨j, hj⟩ := H.eq
  unfold pp
  rw [hj]
  exact H.nice.fresh_iff.2 hs

private theorem Sm.offset (θ : ℝ) (z : ℂ) (g : PlaneField) :
    (pp hk hF θ z g).offset = -θ * (sd k).σ := by
  show -θ * (sd k).σ - ((0 : ℤ) : ℝ) * (sd k).r = _
  simp

variable (hk hF)

/-- The heights of the plane ray are read from the field near it, in every small window. -/
private def ReadAll (θ : ℝ) (z : ℂ) (g : PlaneField) : Prop :=
  ∀ L : Lab, 0 < (L.ρ : ℝ) → z ∉ ball (ratC L.q) L.ρ → ∀ α β : ℝ, α < β →
    (pp hk hF θ z g).pos '' Icc α β ⊆ points L.win →
    (∀ s ∈ Icc α β, (discSheet z (ratC L.q) L.N).marked ⊤ (smp hk hF θ z g) s 0) →
    Rd k L.win (restrictField L.win g) (pp hk hF θ z g) α β

private theorem ae_readAll (θ : ℝ) (z : ℂ) : ∀ᵐ g ∂plaw (sd k), ReadAll hk hF θ z g := by
  refine ae_all_iff.2 fun L => ?_
  by_cases hz : 0 < (L.ρ : ℝ) ∧ z ∉ ball (ratC L.q) L.ρ
  swap
  · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hz
  have hid : HasLawOn (plaw (sd k)) (id : PlaneField → PlaneField) (Background.plane (sd k).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have ha : IGBlueprint.OnSheet (plaw (sd k)) k (.plane (sd k).r) (sd k) θ id (smp hk hF θ z)
      L.win (discSheet z (ratC L.q) L.N) :=
    ⟨good hk, rfl, fits_plane hk, hid, (exists_ray_sample hk hF θ z).choose_spec.2.1, le_top,
      discSheet_over hz.1 hz.2 L.N⟩
  filter_upwards [ae_rd hk (plaw (sd k)) (.plane (sd k).r) (sd k) θ id (smp hk hF θ z) L.win
    (discSheet z (ratC L.q) L.N) ha, ae_sm hk hF θ z] with g hg hs _ _ α β hαβ hpos hmk
  have hI : Icc α β ⊆ (pp hk hF θ z g).I := by rw [hs.dom]; exact subset_univ _
  have := hg 0 α β hαβ hI hpos hmk
  have e := flow_field hk.1 (discSheet z (ratC L.q) L.N) L.win g
  exact (congrArg (fun H => Rd k L.win H (pp hk hF θ z g) α β) e).mp this

/-- The clauses of the contact rule at one pair of times. -/
private def PlaneRule (k : ℝ) (a b : Passage) (s t : ℝ) : Prop :=
  (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
  (¬ a.sameIn b s t → a.rule b k s t)

private def RuleAll (θ₁ θ₂ : ℝ) (z w : ℂ) (g : PlaneField) : Prop :=
  ∀ s t, Fr (ln F θ₁ z g) s → Fr (ln F θ₂ w g) t → ln F θ₁ z g s = ln F θ₂ w g t →
    PlaneRule k (pp hk hF θ₁ z g) (pp hk hF θ₂ w g) s t

private theorem ae_ruleAll (h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5) (θ₁ θ₂ : ℝ) (z w : ℂ) :
    ∀ᵐ g ∂plaw (sd k), RuleAll hk hF θ₁ θ₂ z w g := by
  have hprob := isProb_plaw (good hk)
  have hid : HasLawOn (plaw (sd k)) (id : PlaneField → PlaneField) (Background.plane (sd k).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hS := (exists_ray_sample hk hF θ₁ z).choose_spec.2.1
  have hT := (exists_ray_sample hk hF θ₂ w).choose_spec.2.1
  -- all small sheets
  have key : ∀ (m n : ℕ) (N M : ℤ), ∀ᵐ g ∂plaw (sd k),
      let q := TopologicalSpace.denseSeq ℂ m
      z ∉ ball q (1 / ((n : ℝ) + 1)) → w ∉ ball q (1 / ((n : ℝ) + 1)) →
      ∀ s t : ℝ,
        let A := pp hk hF θ₁ z g
        let B := pp hk hF θ₂ w g
        A.freshAt B s t → A.pos s ∈ points (ballWin q (1 / ((n : ℝ) + 1))) →
        (discSheet z q N).marked ⊤ (smp hk hF θ₁ z g) s 0 →
        (discSheet w q M).marked ⊤ (smp hk hF θ₂ w g) t 0 →
          LocalRule k (fun _ => univ) (restrictField (ballWin q (1 / ((n : ℝ) + 1))) g) A B s t := by
    intro m n N M
    set q := TopologicalSpace.denseSeq ℂ m
    have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hz : z ∉ ball q (1 / ((n : ℝ) + 1)) ∧ w ∉ ball q (1 / ((n : ℝ) + 1))
    · have ha : IGBlueprint.OnSheet (plaw (sd k)) k (.plane (sd k).r) (sd k) θ₁ id (smp hk hF θ₁ z)
          (ballWin q (1 / ((n : ℝ) + 1))) (discSheet z q N) :=
        ⟨good hk, rfl, fits_plane hk, hid, hS, le_top, discSheet_over hρ hz.1 N⟩
      have hb : IGBlueprint.OnSheet (plaw (sd k)) k (.plane (sd k).r) (sd k) θ₂ id (smp hk hF θ₂ w)
          (ballWin q (1 / ((n : ℝ) + 1))) (discSheet w q M) :=
        ⟨good hk, rfl, fits_plane hk, hid, hT, le_top, discSheet_over hρ hz.2 M⟩
      have h1 := h27 (plaw (sd k)) k (ballWin q (1 / ((n : ℝ) + 1))) (.plane (sd k).r)
        (.plane (sd k).r) (sd k) (sd k) (discSheet z q N) (discSheet w q M) θ₁ θ₂ id id
        (smp hk hF θ₁ z) (smp hk hF θ₂ w) hk hprob ha hb (fun _ => univ)
        (fun _ _ => ae_of_all _ fun _ => trivial)
      filter_upwards [h1] with g h1
      intro q' _ _ s t A B h2 h3 h4 h5
      have e1 : ∀ l : Sheet, l.field (ballWin q (1 / ((n : ℝ) + 1))) (sd k) (id g : PlaneField) =
          restrictField (ballWin q (1 / ((n : ℝ) + 1))) g := fun l => flow_field hk.1 l _ g
      have h6 := h1 ((e1 _).trans (e1 _).symm) 0 0 s t h2 h3 h4 h5
      exact (congrArg (fun H => LocalRule k (fun _ => univ) H A B s t) (e1 _)).mp h6
    · exact ae_of_all _ fun g h1 h2 => absurd ⟨h1, h2⟩ hz
  simp only [← ae_all_iff] at key
  filter_upwards [key, ae_sm hk hF θ₁ z, ae_sm hk hF θ₂ w] with g h1 hx hy s t hs ht hst
  -- a small disc around the contact point
  set v := ln F θ₁ z g s with hv
  have hvz : v ≠ z := hx.nice.ne_seed s
  have hvw : v ≠ w := by rw [hst]; exact hy.nice.ne_seed t
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (dist v z) (dist v w) / 2 by
    have := dist_pos.2 hvz; have := dist_pos.2 hvw; positivity)
  have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨q, hq, m, rfl⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ) v _ hρ
  have hvq : v ∈ ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := by
    rw [Metric.mem_ball, dist_comm]; exact hq
  have hfar : ∀ u : ℂ, 1 / ((n : ℝ) + 1) < dist v u / 2 →
      u ∉ ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := fun u h2 h3 => by
    rw [Metric.mem_ball] at h3 hvq
    have := dist_triangle_right v u (TopologicalSpace.denseSeq ℂ m)
    linarith
  have hzb := hfar z (hn.trans_le (by linarith [min_le_left (dist v z) (dist v w)]))
  have hwb := hfar w (hn.trans_le (by linarith [min_le_right (dist v z) (dist v w)]))
  obtain ⟨i, hi⟩ := hx.eq
  obtain ⟨j, hj⟩ := hy.eq
  have hfx := hx.nice.fine i z
  have hfy := hy.nice.fine j w
  rw [← hi] at hfx
  rw [← hj] at hfy
  have hsA : s ∈ IGBlueprint.Lib.N25_6Fin.Alive (around ⊤ z) (smp hk hF θ₁ z g) := by
    rw [hi, hx.nice.alive]; trivial
  have htA : t ∈ IGBlueprint.Lib.N25_6Fin.Alive (around ⊤ w) (smp hk hF θ₂ w g) := by
    rw [hj, hy.nice.alive]; trivial
  have hpa : ∀ r, (pp hk hF θ₁ z g).pos r = ln F θ₁ z g r := fun r => congrFun hx.pos r
  have hpb : ∀ r, (pp hk hF θ₂ w g).pos r = ln F θ₂ w g r := fun r => congrFun hy.pos r
  have hmem : v ∈ points (ballWin (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1))) := by
    rw [ballWin, IGBlueprint.Lib.N25_2.points_ballWin]; exact hvq
  obtain ⟨N, hN⟩ := exists_marked hρ hzb hfx hsA
    (by
      rw [hfx.atPoint_eq (p := sd k) (θ := θ₁) (j := 0) hsA]
      show (pp hk hF θ₁ z g).pos s ∈ _
      rw [hpa]; exact hmem) 0
  obtain ⟨M, hM⟩ := exists_marked hρ hwb hfy htA
    (by
      rw [hfy.atPoint_eq (p := sd k) (θ := θ₂) (j := 0) htA]
      show (pp hk hF θ₂ w g).pos t ∈ _
      rw [hpb, ← hst]; exact hmem) 0
  have hfr : (pp hk hF θ₁ z g).freshAt (pp hk hF θ₂ w g) s t :=
    ⟨hx.fresh hs, hy.fresh ht, by rw [hpa, hpb]; exact hst⟩
  have h2 := h1 m n N M hzb hwb s t hfr (by rw [hpa]; exact hmem) hN hM
  exact ⟨h2.1, fun h3 => (h2.2.1 h3).2⟩

end Plane

/-! ### Marks and logarithms near a time -/

private theorem eventually_zero {f : ℝ → ℂ} {v : ℝ} (hc : ContinuousAt f v) (h0 : f v = 0)
    (he : ∀ᶠ s in 𝓝 v, Complex.exp (f s) = 1) : ∀ᶠ s in 𝓝 v, f s = 0 := by
  have h1 : ∀ᶠ s in 𝓝 v, f s ∈ ball (0 : ℂ) 1 := by
    rw [← h0]; exact hc (ball_mem_nhds _ one_pos)
  filter_upwards [he, h1] with s hs hb
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hs
  by_cases h2 : n = 0
  · simp [hn, h2]
  exfalso
  rw [mem_ball_zero_iff, hn] at hb
  have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h2
  have h4 : ‖(n : ℂ) * (2 * π * Complex.I)‖ = |(n : ℝ)| * (2 * π) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [h4] at hb
  have := Real.pi_gt_three
  nlinarith

private theorem marks {k : ℝ} {hk : flowing k} {F : WPField (sd k).r → PlaneRay}
    {hF : PlaneVersion (sd k) F} {θ : ℝ} {z : ℂ} {g : PlaneField} (H : Sm hk hF θ z g) {L : Lab}
    (hρ : 0 < (L.ρ : ℝ)) (hz : z ∉ ball (ratC L.q) L.ρ) {v : ℝ}
    (hv : ln F θ z g v ∈ points L.win) :
    ∃ N : ℤ, ∀ᶠ s in 𝓝 v, ln F θ z g s ∈ points L.win ∧
      (discSheet z (ratC L.q) N).marked ⊤ (smp hk hF θ z g) s 0 := by
  obtain ⟨i, hi⟩ := H.eq
  have hfx := H.nice.fine i z
  rw [← hi] at hfx
  have hA : ∀ s, s ∈ IGBlueprint.Lib.N25_6Fin.Alive (around ⊤ z) (smp hk hF θ z g) := fun s => by
    rw [hi, H.nice.alive]; trivial
  have hat : ∀ s, Ray.atPoint ⊤ z (smp hk hF θ z g) s = ln F θ z g s := fun s => by
    rw [hfx.atPoint_eq (p := sd k) (θ := θ) (j := 0) (hA s)]
    exact congrFun H.pos s
  obtain ⟨N, hN⟩ := exists_marked hρ hz hfx (hA v) (by rw [hat]; exact hv) 0
  have hover : (discSheet z (ratC L.q) N).over L.win := discSheet_over hρ hz N
  have hc : Continuous (ln F θ z g) := by
    have : ContinuousOn (pp hk hF θ z g).pos univ := fun s _ =>
      (localArc_cont (H.path.arc s (by rw [H.dom]; trivial))).continuousWithinAt
    rw [← H.pos]
    exact continuousOn_univ.1 this
  have hmem : ∀ᶠ s in 𝓝 v, ln F θ z g s ∈ points L.win :=
    hc.continuousAt (L.win.isOpen.mem_nhds hv)
  set D : ℝ → ℂ := fun s => (discSheet z (ratC L.q) N).log (ln F θ z g s) -
    Ray.logPath (around ⊤ z) (smp hk hF θ z g) s with hD
  have hdeck : ∀ x : ℂ, deck 0 x = x := fun x => by simp [deck]
  have hD0 : D v = 0 := by
    have : (discSheet z (ratC L.q) N).log (Ray.atPoint ⊤ z (smp hk hF θ z g) v) =
        deck 0 (Ray.logPath (around ⊤ z) (smp hk hF θ z g) v) := hN
    rw [hat, hdeck] at this
    exact sub_eq_zero.2 this
  have hDc : ContinuousAt D v := by
    refine ContinuousAt.sub ?_ ?_
    · exact (hover.1.continuousOn.continuousAt (L.win.isOpen.mem_nhds hv)).comp hc.continuousAt
    · exact hfx.walks.continuousAt_logPath (hA v) (hfx.ne_zero (hA v))
  have hDe : ∀ᶠ s in 𝓝 v, Complex.exp (D s) = 1 := by
    filter_upwards [hmem] with s hs
    have h1 := hover.2 _ hs
    have h2 : Complex.exp (Ray.logPath (around ⊤ z) (smp hk hF θ z g) s) = ln F θ z g s - z := by
      rw [hfx.walks.exp_logPath (hA s) (hfx.ne_zero (hA s))]
      have : Ray.atPoint ⊤ z (smp hk hF θ z g) s =
        IGBlueprint.Lib.N25_6Fin.posAt (around ⊤ z) (smp hk hF θ z g) s + z := rfl
      rw [← hat, this]
      ring
    have h3 : (discSheet z (ratC L.q) N).z = z := rfl
    rw [hD]
    simp only
    rw [Complex.exp_sub, h1, h2, h3, div_self]
    exact sub_ne_zero.2 (H.nice.ne_seed s)
  refine ⟨N, ?_⟩
  filter_upwards [hmem, eventually_zero hDc hD0 hDe] with s hs h0
  refine ⟨hs, ?_⟩
  show (discSheet z (ratC L.q) N).log (Ray.atPoint ⊤ z (smp hk hF θ z g) s) =
    deck 0 (Ray.logPath (around ⊤ z) (smp hk hF θ z g) s)
  rw [hat, hdeck]
  exact sub_eq_zero.1 h0

/-! ### Readings of one line -/

/-- Near the time `t` the line `exp ∘ y`, with the continuous angle of `a`, runs along the passage
`c`, whose heights are read from the conic field on the sheet of `y`; these heights are `κ` plus
`χ` times the angle of the line. -/
private structure Rdg (p : Seed) {U : Window} (h : Fld U) (y : ℝ → ℂ) (a : Passage) (t κ : ℝ) where
  l : Sheet
  O : Window
  c : Passage
  σ : ℝ → ℝ
  α : ℝ
  β : ℝ
  ε : ℝ
  z0 : l.z = 0
  hover : l.over O
  le : O ≤ U
  eps : 0 < ε
  log : ∀ r ∈ Ioo (t - ε) (t + ε), Complex.exp (y r) ∈ points O ∧ l.log (Complex.exp (y r)) = y r
  path : IsPath c
  dom : c.I = univ
  fr : ∀ a b : ℝ, a < b → ∃ r v, a < r ∧ r < v ∧ v < b ∧ ∀ s ∈ Icc r v, Fr c.pos s
  rd : Rd p.q O (l.field O p h) c α β
  cont : ContinuousOn σ (Ioo (t - ε) (t + ε))
  mono : StrictMonoOn σ (Ioo (t - ε) (t + ε))
  maps : ∀ r ∈ Ioo (t - ε) (t + ε), σ r ∈ Ioo α β
  pos : ∀ r ∈ Ioo (t - ε) (t + ε), c.pos (σ r) = Complex.exp (y r)
  height : ∀ r ∈ Ioo (t - ε) (t + ε), ∀ w ∈ Ioo (t - ε) (t + ε), r < w →
    IGBlueprint.Lib.N28_2Fin.hgt c p.q (σ r) (σ w) = κ + chi p.q * a.arg r w

private theorem fresh_of_Fr {c : Passage} (hp : IsPath c) (hI : c.I = univ) {s : ℝ}
    (h : Fr c.pos s) : c.fresh s := by
  unfold Passage.fresh Passage.isolatedIn
  rw [hI, univ_inter]
  exact ⟨hp.arc s (by rw [hI]; trivial), mem_Iic.2 le_rfl, h⟩

/-- **Two readings of one line at one time have the same constant.** -/
private theorem Rdg.unique {p : Seed} {U : Window} {h : Fld U} {y : ℝ → ℂ} {a : Passage}
    {t₁ t₂ κ₁ κ₂ : ℝ} (hy : Continuous y) (D : Rdg p h y a t₁ κ₁) (E : Rdg p h y a t₂ κ₂)
    {t : ℝ} (h1 : t ∈ Ioo (t₁ - D.ε) (t₁ + D.ε)) (h2 : t ∈ Ioo (t₂ - E.ε) (t₂ + E.ε)) :
    κ₁ = κ₂ := by
  have hec : Continuous fun r => Complex.exp (y r) := Complex.continuous_exp.comp hy
  set x₀ := Complex.exp (y t) with hx₀
  -- a common disc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (D.O.isOpen.inter E.O.isOpen) x₀
    ⟨(D.log t h1).1, (E.log t h2).1⟩
  set O := ballWin x₀ r with hOd
  have hOp : points O = ball x₀ r := IGBlueprint.Lib.N25_2.points_ballWin _ _
  have hOD : O ≤ D.O := by
    show points O ⊆ points D.O
    rw [hOp]; exact hball.trans inter_subset_left
  have hOE : O ≤ E.O := by
    show points O ⊆ points E.O
    rw [hOp]; exact hball.trans inter_subset_right
  have hoD : D.l.over O := ⟨D.hover.1.mono hOD, fun w hw => D.hover.2 w (hOD hw)⟩
  have hoE : E.l.over O := ⟨E.hover.1.mono hOE, fun w hw => E.hover.2 w (hOE hw)⟩
  have hxO : x₀ ∈ points O := by rw [hOp]; exact mem_ball_self hr
  have heq : EqOn D.l.log E.l.log (points O) :=
    sheet_eqOn (D.z0.trans E.z0.symm) hoD hoE (by rw [hOp]; exact (convex_ball _ _).isPreconnected)
      hxO ((D.log t h1).2.trans (E.log t h2).2.symm)
  have hfield : E.l.field O p h = D.l.field O p h := (field_eq heq p h).symm
  -- a time interval
  have hnear : ∀ᶠ s in 𝓝 t, s ∈ Ioo (t₁ - D.ε) (t₁ + D.ε) ∧ s ∈ Ioo (t₂ - E.ε) (t₂ + E.ε) ∧
      Complex.exp (y s) ∈ points O := by
    refine Filter.Eventually.and (isOpen_Ioo.mem_nhds h1)
      (Filter.Eventually.and (isOpen_Ioo.mem_nhds h2) ?_)
    exact hec.continuousAt (O.isOpen.mem_nhds hxO)
  obtain ⟨d, hd, hdn⟩ := Metric.eventually_nhds_iff.1 hnear
  set p₀ := t - d / 2 with hp₀
  set q₀ := t + d / 2 with hq₀
  have hpq : p₀ < q₀ := by rw [hp₀, hq₀]; linarith
  have hK : ∀ s ∈ Icc p₀ q₀, s ∈ Ioo (t₁ - D.ε) (t₁ + D.ε) ∧ s ∈ Ioo (t₂ - E.ε) (t₂ + E.ε) ∧
      Complex.exp (y s) ∈ points O := fun s hs => by
    refine hdn ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have cD : ContinuousOn D.σ (Icc p₀ q₀) := D.cont.mono fun s hs => (hK s hs).1
  have cE : ContinuousOn E.σ (Icc p₀ q₀) := E.cont.mono fun s hs => (hK s hs).2.1
  have mD : StrictMonoOn D.σ (Icc p₀ q₀) := D.mono.mono fun s hs => (hK s hs).1
  have mE : StrictMonoOn E.σ (Icc p₀ q₀) := E.mono.mono fun s hs => (hK s hs).2.1
  have p₀m : p₀ ∈ Icc p₀ q₀ := left_mem_Icc.2 hpq.le
  have q₀m : q₀ ∈ Icc p₀ q₀ := right_mem_Icc.2 hpq.le
  -- the height relation on the common disc
  have rdD : Rd p.q O (D.l.field O p h) D.c (D.σ p₀) (D.σ q₀) := by
    have := rd_restrict (O := O) D.rd hOD (D.maps p₀ (hK p₀ p₀m).1).1.le
      (D.maps q₀ (hK q₀ q₀m).1).2.le (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hpq.le cD hx
        rw [D.pos s (hK s hs).1]; exact (hK s hs).2.2)
    rwa [restrict_field hOD D.le D.hover] at this
  have rdE : Rd p.q O (D.l.field O p h) E.c (E.σ p₀) (E.σ q₀) := by
    have := rd_restrict (O := O) E.rd hOE (E.maps p₀ (hK p₀ p₀m).2.1).1.le
      (E.maps q₀ (hK q₀ q₀m).2.1).2.le (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hpq.le cE hx
        rw [E.pos s (hK s hs).2.1]; exact (hK s hs).2.2)
    rwa [restrict_field hOE E.le E.hover, hfield] at this
  -- fresh subintervals
  obtain ⟨r1, v1, a1, a2, a3, f1⟩ := D.fr _ _ (mD p₀m q₀m hpq)
  have ivD : Icc (D.σ p₀) (D.σ q₀) ⊆ D.σ '' Icc p₀ q₀ := intermediate_value_Icc hpq.le cD
  obtain ⟨x1, hx1, ex1⟩ := ivD ⟨a1.le, (a2.trans a3).le⟩
  obtain ⟨y1, hy1, ey1⟩ := ivD ⟨(a1.trans a2).le, a3.le⟩
  have hxy : x1 < y1 := (mD.lt_iff_lt hx1 hy1).1 (by rw [ex1, ey1]; exact a2)
  have px1 : p₀ < x1 := (mD.lt_iff_lt p₀m hx1).1 (by rw [ex1]; exact a1)
  have qy1 : y1 < q₀ := (mD.lt_iff_lt hy1 q₀m).1 (by rw [ey1]; exact a3)
  obtain ⟨r2, v2, b1, b2, b3, f2⟩ := E.fr _ _ (mE hx1 hy1 hxy)
  have sub1 : Icc x1 y1 ⊆ Icc p₀ q₀ := Icc_subset_Icc hx1.1 hy1.2
  have ivE : Icc (E.σ x1) (E.σ y1) ⊆ E.σ '' Icc x1 y1 := intermediate_value_Icc hxy.le (cE.mono sub1)
  obtain ⟨x2, hx2, ex2⟩ := ivE ⟨b1.le, (b2.trans b3).le⟩
  obtain ⟨y2, hy2, ey2⟩ := ivE ⟨(b1.trans b2).le, b3.le⟩
  have hxy2 : x2 < y2 := (mE.lt_iff_lt (sub1 hx2) (sub1 hy2)).1 (by rw [ex2, ey2]; exact b2)
  have sub2 : Icc x2 y2 ⊆ Icc p₀ q₀ := (Icc_subset_Icc hx2.1 hy2.2).trans sub1
  have x2m : x2 ∈ Icc p₀ q₀ := sub1 hx2
  have y2m : y2 ∈ Icc p₀ q₀ := sub1 hy2
  -- the time change from the first passage to the second
  set τ := Function.invFunOn D.σ (Icc p₀ q₀) with hτ
  have τσ : ∀ s ∈ Icc p₀ q₀, τ (D.σ s) = s := fun s hs => mD.injOn.leftInvOn_invFunOn hs
  set s := D.σ x2 with hs
  set v := D.σ y2 with hv
  have hsv : s < v := mD x2m y2m hxy2
  have iv2 : Icc s v ⊆ D.σ '' Icc x2 y2 := intermediate_value_Icc hxy2.le (cD.mono sub2)
  have τm : ∀ x ∈ Icc s v, τ x ∈ Icc x2 y2 ∧ D.σ (τ x) = x := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := iv2 hx
    rw [τσ r (sub2 hr)]; exact ⟨hr, rfl⟩
  have τc : ContinuousOn τ (Icc s v) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨D.σ '' (C ∩ Icc x2 y2), ?_, ?_⟩
    · exact ((isCompact_Icc.inter_left hC).image_of_continuousOn
        (cD.mono (inter_subset_right.trans sub2))).isClosed
    ext x
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨⟨τ x, ⟨h3, (τm x h4).1⟩, (τm x h4).2⟩, h4⟩
    · rintro ⟨⟨r, ⟨h3, h4⟩, rfl⟩, h5⟩
      refine ⟨?_, h5⟩
      show τ (D.σ r) ∈ C
      rw [τσ r (sub2 h4)]; exact h3
  have hF : Foll D.c E.c s v (E.σ ∘ τ) := by
    refine ⟨(cE.mono sub2).comp τc fun x hx => (τm x hx).1, fun x hx x' hx' hlt => ?_,
      fun x hx => ?_⟩
    · refine mE (sub2 (τm x hx).1) (sub2 (τm x' hx').1) ?_
      refine (mD.lt_iff_lt (sub2 (τm x hx).1) (sub2 (τm x' hx').1)).1 ?_
      rw [(τm x hx).2, (τm x' hx').2]; exact hlt
    · have h3 := sub2 (τm x hx).1
      show E.c.pos (E.σ (τ x)) = D.c.pos x
      rw [E.pos _ (hK _ h3).2.1, ← D.pos _ (hK _ h3).1, (τm x hx).2]
  have fa : ∀ x ∈ Icc s v, D.c.fresh x := fun x hx => by
    refine fresh_of_Fr D.path D.dom (f1 x ⟨?_, ?_⟩)
    · rw [← ex1]; exact (mD.monotoneOn hx1 x2m hx2.1).trans hx.1
    · rw [← ey1]; exact hx.2.trans (mD.monotoneOn y2m hy1 hy2.2)
  have fb : ∀ x ∈ Icc s v, E.c.fresh ((E.σ ∘ τ) x) := fun x hx => by
    have h3 := (τm x hx).1
    refine fresh_of_Fr E.path E.dom (f2 _ ⟨?_, ?_⟩)
    · rw [← ex2]; exact mE.monotoneOn x2m (sub2 h3) h3.1
    · rw [← ey2]; exact mE.monotoneOn (sub2 h3) y2m h3.2
  have px2 : p₀ < x2 := px1.trans_le hx2.1
  have qy2 : y2 < q₀ := hy2.2.trans_lt qy1
  have h3 : E.σ p₀ < (E.σ ∘ τ) s := by
    show E.σ p₀ < E.σ (τ (D.σ x2))
    rw [τσ x2 x2m]; exact mE p₀m x2m px2
  have h4 : (E.σ ∘ τ) v < E.σ q₀ := by
    show E.σ (τ (D.σ y2)) < E.σ q₀
    rw [τσ y2 y2m]; exact mE y2m q₀m qy2
  have H := heights_of_reads (σ := E.σ ∘ τ) D.path E.path rdD rdE (mD p₀m x2m px2) hsv
    (mD y2m q₀m qy2) h3 h4 hF fa fb
  obtain ⟨z, z1, z2, zlt, e⟩ := H.exists
  have m1 := (τm z.1 z1).1
  have m2 := (τm z.2 z2).1
  have hlt : τ z.1 < τ z.2 := by
    refine (mD.lt_iff_lt (sub2 m1) (sub2 m2)).1 ?_
    rw [(τm z.1 z1).2, (τm z.2 z2).2]; exact zlt
  have d1 := D.height _ (hK _ (sub2 m1)).1 _ (hK _ (sub2 m2)).1 hlt
  have d2 := E.height _ (hK _ (sub2 m1)).2.1 _ (hK _ (sub2 m2)).2.1 hlt
  rw [(τm z.1 z1).2, (τm z.2 z2).2] at d1
  have e' : IGBlueprint.Lib.N28_2Fin.hgt D.c p.q z.1 z.2 =
      IGBlueprint.Lib.N28_2Fin.hgt E.c p.q (E.σ (τ z.1)) (E.σ (τ z.2)) := e
  linarith

/-! ### A reading from a plane ray -/

private theorem sd_r {k : ℝ} (hk : flowing k) : (sd k).r = period k := by
  have h0 : 0 < √k := Real.sqrt_pos.2 hk.1
  have h1 : √k ^ 2 = k := Real.sq_sqrt hk.1.le
  show ((2 - k + fullTurn * 0 / lam k) + 2) * lam k = period k
  unfold period chi QuantumZipper.chiC lam InteractingSLE.sleLambda fullTurn
  simp only [mul_zero, zero_div, add_zero]
  field_simp
  rw [h1]
  ring

private theorem mk_rdg {p : Seed} {hk : flowing p.q} {F : WPField (sd p.q).r → PlaneRay}
    {hF : PlaneVersion (sd p.q) F} {U : Window} {h : Fld U} {y : ℝ → ℂ} {a : Passage} {t : ℝ}
    (hy : Continuous y) (ha : a.localArc t) (hap : ∀ r, a.pos r = Complex.exp (y r))
    {l : Sheet} {W : Window} (hl0 : l.z = 0) (hl : l.over W) (hW : W ≤ U) {c₀ : ℝ}
    {g : PlaneField} (hfit : restrictField W g = shift (l.field W p h) c₀)
    (hx : Complex.exp (y t) ∈ points W) (hlog : l.log (Complex.exp (y t)) = y t)
    {θ : ℝ} {z : ℂ} (hs : Sm hk hF θ z g) (hr : ReadAll hk hF θ z g) {v : ℝ}
    (hgm : Germ (fun r => Complex.exp (y r)) (ln F θ z g) t v) :
    ∃ (e : ℤ) (σ : ℝ → ℝ) (d : ℝ), 0 < d ∧ σ t = v ∧ ContinuousOn σ (Ioo (t - d) (t + d)) ∧
      StrictMonoOn σ (Ioo (t - d) (t + d)) ∧
      (∀ r ∈ Ioo (t - d) (t + d), (pp hk hF θ z g).pos (σ r) = a.pos r) ∧
      (∀ r ∈ Ioo (t - d) (t + d), ∀ w ∈ Ioo (t - d) (t + d), r < w →
        (pp hk hF θ z g).arg (σ r) (σ w) = a.arg r w + e * fullTurn) ∧
      Nonempty (Rdg p h y a t ((pp hk hF θ z g).offset - c₀ + e * period p.q)) := by
  set c := pp hk hF θ z g with hc
  have hec : Continuous fun r => Complex.exp (y r) := Complex.continuous_exp.comp hy
  obtain ⟨εg, hεg, σ, hσt, hFol⟩ := hgm
  have hcpos : c.pos = ln F θ z g := hs.pos
  set x₀ := Complex.exp (y t) with hx₀
  have hv : ln F θ z g v = x₀ := by
    rw [← hσt]
    exact hFol.pos t ⟨by linarith, by linarith⟩
  -- a small disc around the point, away from the seed
  have hxz : x₀ ≠ z := by rw [← hv]; exact hs.nice.ne_seed v
  obtain ⟨q, ρ, hρ, hsub, hzb, hxb⟩ := exists_ratball W.isOpen hx hxz
  set L : Lab := ⟨q, ρ, 0⟩ with hL
  have hLp : points L.win = ball (ratC q) ρ := L.points_win
  have hOW : L.win ≤ W := by
    show points L.win ⊆ points W
    rw [hLp]; exact hsub
  have hxO : x₀ ∈ points L.win := by rw [hLp]; exact hxb
  obtain ⟨N, hN⟩ := marks hs (L := L) hρ hzb (v := v) (by rw [hv]; exact hxO)
  obtain ⟨δ₁, hδ₁, hN'⟩ := Metric.eventually_nhds_iff.1 hN
  have hmk : ∀ s ∈ Icc (v - δ₁ / 2) (v + δ₁ / 2), ln F θ z g s ∈ points L.win ∧
      (discSheet z (ratC L.q) N).marked ⊤ (smp hk hF θ z g) s 0 := fun s hs' => by
    refine hN' ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs'.1, hs'.2]
  have hrd : Rd p.q L.win (restrictField L.win g) c (v - δ₁ / 2) (v + δ₁ / 2) := by
    refine hr ⟨q, ρ, N⟩ hρ hzb _ _ (by linarith) ?_ (fun s hs' => (hmk s hs').2)
    rintro _ ⟨s, hs', rfl⟩
    rw [← hc, hcpos]; exact (hmk s hs').1
  have hfield : restrictField L.win g = shift (l.field L.win p h) c₀ := by
    have h1 := congrArg (restrictField L.win) hfit
    rwa [restrict_restrict hOW le_top, restrict_shift hOW, restrict_field hOW hW hl] at h1
  have hrd' : Rd p.q L.win (l.field L.win p h) { c with offset := c.offset + -c₀ }
      (v - δ₁ / 2) (v + δ₁ / 2) := by
    have := rd_shift hrd (-c₀)
    rwa [hfield, IGBlueprint.Lib.N25_2Pin.shift_shift, add_neg_cancel,
      IGBlueprint.Lib.N25_2Pin.shift_zero] at this
  -- the angle of the passage against the angle of the line
  obtain ⟨d₁, hd₁, -, -, ha_inj, ha_sec⟩ := ha
  obtain ⟨d₂, hd₂, -, -, -, hc_sec⟩ := hs.path.arc v (by rw [hs.dom]; trivial)
  have hσc : ContinuousAt σ t :=
    hFol.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hnear : ∀ᶠ s in 𝓝 t, σ s ∈ Ioo (v - min d₂ (δ₁ / 2)) (v + min d₂ (δ₁ / 2)) ∧
      Complex.exp (y s) ∈ points L.win ∧ s ∈ Ioo (t - min εg d₁) (t + min εg d₁) := by
    have h1 : 0 < min d₂ (δ₁ / 2) := lt_min hd₂ (by linarith)
    have h2 : 0 < min εg d₁ := lt_min hεg hd₁
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · refine hσc (Ioo_mem_nhds ?_ ?_) <;> rw [hσt] <;> linarith
    · exact hec.continuousAt (L.win.isOpen.mem_nhds hxO)
    · exact Ioo_mem_nhds (by linarith) (by linarith)
  have hlognear : ∀ᶠ s in 𝓝 t, l.log (Complex.exp (y s)) - y s = 0 := by
    have hxW : x₀ ∈ points W := hx
    refine eventually_zero ?_ (sub_eq_zero.2 hlog) ?_
    · refine ContinuousAt.sub ?_ hy.continuousAt
      exact (hl.1.continuousOn.continuousAt (W.isOpen.mem_nhds hxW)).comp
        (f := fun r => Complex.exp (y r)) hec.continuousAt
    · filter_upwards [hec.continuousAt (W.isOpen.mem_nhds hxW)] with s hs'
      rw [Complex.exp_sub, hl.2 _ hs', hl0, sub_zero, div_self (Complex.exp_ne_zero _)]
  obtain ⟨d, hd, hdn⟩ := Metric.eventually_nhds_iff.1 (hnear.and hlognear)
  set S := Ioo (t - d / 2) (t + d / 2) with hS
  have hSn : ∀ s ∈ S, (σ s ∈ Ioo (v - min d₂ (δ₁ / 2)) (v + min d₂ (δ₁ / 2)) ∧
      Complex.exp (y s) ∈ points L.win ∧ s ∈ Ioo (t - min εg d₁) (t + min εg d₁)) ∧
      l.log (Complex.exp (y s)) - y s = 0 := fun s hs' => by
    refine hdn ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs'.1, hs'.2]
  have hSε : S ⊆ Icc (t - εg) (t + εg) := fun s hs' => by
    have h1 := (hSn s hs').1.2.2
    have h2 := min_le_left εg d₁
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hSd : S ⊆ Icc (t - d₁) (t + d₁) := fun s hs' => by
    have h1 := (hSn s hs').1.2.2
    have h2 := min_le_right εg d₁
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hσS : ∀ s ∈ S, σ s ∈ Icc (v - d₂) (v + d₂) := fun s hs' => by
    have h1 := (hSn s hs').1.1
    have h2 := min_le_left d₂ (δ₁ / 2)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have cσ : ContinuousOn σ S := hFol.cont.mono hSε
  have mσ : StrictMonoOn σ S := hFol.mono.mono hSε
  have pσ : ∀ s ∈ S, c.pos (σ s) = a.pos s := fun s hs' => by
    rw [hcpos, hap]; exact hFol.pos s (hSε hs')
  set f : ℝ × ℝ → ℝ := fun q => c.arg (σ q.1) (σ q.2) - a.arg q.1 q.2 with hf
  have hmap : MapsTo (fun q : ℝ × ℝ => (σ q.1, σ q.2)) (secantDomain S)
      (secantDomain (Icc (v - d₂) (v + d₂))) := fun q hq =>
    ⟨hσS _ hq.1, hσS _ hq.2.1, mσ hq.1 hq.2.1 hq.2.2⟩
  have hsubS : secantDomain S ⊆ secantDomain (Icc (t - d₁) (t + d₁)) := fun q hq =>
    ⟨hSd hq.1, hSd hq.2.1, hq.2.2⟩
  have fc : ContinuousOn f (secantDomain S) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => (σ q.1, σ q.2)) (secantDomain S) :=
      (cσ.comp continuousOn_fst fun q hq => hq.1).prodMk
        (cσ.comp continuousOn_snd fun q hq => hq.2.1)
    exact (hc_sec.1.comp h1 hmap).sub (ha_sec.1.mono hsubS)
  have fint : ∀ q ∈ secantDomain S, ∃ j : ℤ, f q = j * fullTurn := fun q hq => by
    have h1 := hc_sec.2 _ (hmap hq)
    have h2 := hsubS hq
    have h3 : ArgOf (a.arg q.1 q.2) (a.pos q.2 - a.pos q.1) := by
      exact ha_sec.2 q h2
    rw [pσ _ hq.1, pσ _ hq.2.1] at h1
    exact IGBlueprint.Lib.N27_1Fin.argOf_diff h1 h3
  have hpre : IsPreconnected (secantDomain S) := by
    have e : secantDomain S = (S ×ˢ S) ∩ {q : ℝ × ℝ | q.1 < q.2} := by
      ext q
      simp only [secantDomain, mem_setOf_eq, mem_inter_iff, mem_prod, and_assoc]
    rw [e]
    refine (Convex.inter ((convex_Ioo _ _).prod (convex_Ioo _ _)) ?_).isPreconnected
    have h1 : Convex ℝ {q : ℝ × ℝ | q.1 - q.2 < 0} :=
      convex_halfSpace_lt ((LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear) 0
    simpa only [sub_neg] using h1
  have q₀m : (t - d / 4, t) ∈ secantDomain S :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨e, he⟩ := fint _ q₀m
  have harg : ∀ r ∈ S, ∀ w ∈ S, r < w → c.arg (σ r) (σ w) = a.arg r w + e * fullTurn := by
    intro r hr' w hw hrw
    have h1 := IGBlueprint.Lib.N29_1.connected_turn_constant hpre fc fint
      (show (r, w) ∈ secantDomain S from ⟨hr', hw, hrw⟩) q₀m
    rw [he] at h1
    simp only [hf] at h1
    linear_combination h1
  refine ⟨e, σ, d / 2, by linarith, hσt, cσ, mσ, pσ, harg, ⟨?_⟩⟩
  refine
    { l := l, O := L.win, c := { c with offset := c.offset + -c₀ }, σ := σ,
      α := v - δ₁ / 2, β := v + δ₁ / 2, ε := d / 2, z0 := hl0,
      hover := ⟨hl.1.mono hOW, fun w hw => hl.2 w (hOW hw)⟩, le := hOW.trans hW,
      eps := by linarith,
      log := fun s hs' => ⟨(hSn s hs').1.2.1, sub_eq_zero.1 (hSn s hs').2⟩,
      path := ⟨hs.path.ord, hs.path.arc⟩, dom := hs.dom, fr := ?_, rd := hrd',
      cont := cσ, mono := mσ, maps := ?_, pos := fun s hs' => (pσ s hs').trans (hap s),
      height := ?_ }
  · intro a' b' hab
    show ∃ r v, a' < r ∧ r < v ∧ v < b' ∧ ∀ s ∈ Icc r v, Fr c.pos s
    rw [hcpos]
    exact IGBlueprint.Lib.N31_2Fin.exists_fr hs.nice z hab
  · intro s hs'
    have h1 := (hSn s hs').1.1
    have h2 := min_le_right d₂ (δ₁ / 2)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · intro r hr' w hw hrw
    show c.offset + -c₀ + chi p.q * c.arg (σ r) (σ w) =
      c.offset - c₀ + e * period p.q + chi p.q * a.arg r w
    rw [harg r hr' w hw hrw, mul_add, turn_period]
    ring

/-! ### One line -/

/-- **The constant of a line does not depend on the time.** -/
private theorem line_const {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}
    {F : WPField (sd p.q).r → PlaneRay} {hF : PlaneVersion (sd p.q) F} {U : Window} {h : Fld U}
    {y : ℝ → ℂ} {a : Passage} {φ : ℝ} {w : ℂ} (hy : Continuous y)
    (ha : ∀ t > 0, a.localArc t) (hap : ∀ r, a.pos r = Complex.exp (y r))
    (hfl : ∀ t > 0, Fl hk hG F φ w p h y t)
    (hlift : ∀ L : Lab, L.ok U → ∃ g, (Gd hk hG F φ w g ∧
      (∀ i, Sm hk hF φ (rs i) g ∧ ReadAll hk hF φ (rs i) g)) ∧ Fits p.q p h L g) :
    ∃ N : ℤ, ∀ t > 0, Nonempty (Rdg p h y a t (-φ * (sd p.q).σ + N * period p.q)) := by
  have hex : ∀ t : ℝ, 0 < t →
      ∃ N : ℤ, Nonempty (Rdg p h y a t (-φ * (sd p.q).σ + N * period p.q)) := by
    intro t ht
    obtain ⟨L, g0, j0, s, s', hL, -, -, hx, hlog, -⟩ := hfl t ht
    obtain ⟨g, ⟨hgd, hsm⟩, n, hn⟩ := hlift L hL
    obtain ⟨j, v, v', -, -, hgm, -⟩ := (hfl t ht).chart hL hgd ⟨n, hn⟩ hx hlog one_pos
    obtain ⟨e, -, -, -, -, -, -, -, -, ⟨D⟩⟩ := mk_rdg (hk := hk) (hF := hF) hy (ha t ht) hap
      (l := L.sh) (W := L.win) rfl hL.over hL.le hn hx hlog (hsm j).1 (hsm j).2 hgm
    refine ⟨e - n, ⟨?_⟩⟩
    have e1 : (pp hk hF φ (rs j) g).offset - n * (sd p.q).r + e * period p.q =
        -φ * (sd p.q).σ + ((e - n : ℤ) : ℝ) * period p.q := by
      rw [Sm.offset, sd_r hk]
      push_cast
      ring
    exact e1 ▸ D
  choose N hN using hex
  set f : ℝ → ℤ := fun t => if ht : 0 < t then N t ht else 0 with hf
  have hper : period p.q ≠ 0 := by
    have h1 : chi p.q ≠ 0 := σ_ne (p := sd p.q) (good hk) hk.2
    unfold period
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) h1
  have hloc : ∀ t ∈ Ioi (0 : ℝ), ∀ᶠ s in 𝓝 t, f s = f t := by
    intro t ht
    obtain ⟨D⟩ := hN t ht
    have h1 : ∀ᶠ s in 𝓝 t, s ∈ Ioo (t - D.ε) (t + D.ε) ∧ 0 < s :=
      Filter.Eventually.and (Ioo_mem_nhds (by linarith [D.eps]) (by linarith [D.eps]))
        (Ioi_mem_nhds ht)
    filter_upwards [h1] with s hs
    obtain ⟨E⟩ := hN s hs.2
    have h2 := Rdg.unique hy D E hs.1 ⟨by linarith [E.eps], by linarith [E.eps]⟩
    have h3 : (N t ht : ℝ) = N s hs.2 := mul_right_cancel₀ hper (add_left_cancel h2)
    have h4 : N t ht = N s hs.2 := by exact_mod_cast h3
    have h5 : 0 < t := ht
    simp only [hf, dif_pos h5, dif_pos hs.2, h4]
  have hcont : ContinuousOn f (Ioi 0) := fun t ht =>
    (ContinuousAt.congr (f := fun _ => f t) continuousAt_const
      ((hloc t ht).mono fun _ h => h.symm)).continuousWithinAt
  refine ⟨f 1, fun t ht => ?_⟩
  have h1 : f t = f 1 :=
    isPreconnected_Ioi.constant hcont ht (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.2 one_pos)
  rw [← h1]
  have h2 : f t = N t ht := by simp only [hf, dif_pos ht]
  rw [h2]
  exact hN t ht

/-! ### The rule -/

/-- The local interaction rule at every meeting, fresh or not, of two flow lines of
the conic field started away from the singularity. The two lines are read on the same
branch of the argument: moving the first line by `m` turns changes its height offset by
the change of the field, `-m (r - period)`; its tangent angle is not relabelled. The
integer `j` normalizes the continuous angle of one line against the other, once for the
pair.

Clause (iii) of Theorem 1.7 is stated here in its reading at the time of the hit: at a
meeting whose height difference is positive, the second line stays on one closed side of
the first near that time and the two run along no common arc near it. Nothing is said here
about later times. -/
theorem conic_off_rule_every_any (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (hu' : Complex.exp u' ∈ points b.U) :
    ∀ᵐ h ∂b.law, ∃ j : ℤ, ∀ m : ℤ,
      let F := offGraph b p u v h
      let G := offGraph b p u' v' h
      let A : Passage := { F.passage with offset := -v - m * (p.r - period p.q) + j * period p.q }
      let B : Passage := { G.passage with offset := -v' }
      ∀ s t, 0 < s → 0 < t → deck m (F.u s) = G.u t →
        (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
        (¬ A.sameIn B s t → A.rule B p.q s t) := by
  have h273 : Frozen27_3 := IGBlueprint.Lib.N29_12Fin.frozen27_3
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := IGBlueprint.Lib.N29_12Fin.frozen27_5
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have hf := flowing_of hp hk
  obtain ⟨hG, ⟨F', hF⟩, -⟩ := graph28_3 h27 h28 hf
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  set φ₁ := v / (sd p.q).σ with hφ₁
  set φ₂ := v' / (sd p.q).σ with hφ₂
  set φm : ℤ → ℝ := fun m => φ₂ + p.A * fullTurn * m / p.σ with hφm
  set w := Complex.exp u with hw
  set w' := Complex.exp u' with hw'
  have hQ : ∀ᵐ g ∂plaw (sd p.q),
      (Gd hf hG F' φ₁ w g ∧ ∀ m, Gd hf hG F' (φm m) w' g) ∧
      (∀ i, Sm hf hF φ₁ (rs i) g ∧ ReadAll hf hF φ₁ (rs i) g) ∧
      (∀ m i, Sm hf hF (φm m) (rs i) g ∧ ReadAll hf hF (φm m) (rs i) g) ∧
      (∀ m i j, RuleAll hf hF φ₁ (φm m) (rs i) (rs j) g) := by
    have a1 := ae_gd h273 h27 h28 hf hG hF φ₁ w
    have a2 := ae_all_iff.2 fun m => ae_gd h273 h27 h28 hf hG hF (φm m) w'
    have a3 := ae_all_iff.2 fun i => (ae_sm hf hF φ₁ (rs i)).and (ae_readAll hf hF φ₁ (rs i))
    have a4 := ae_all_iff.2 fun m => ae_all_iff.2 fun i =>
      (ae_sm hf hF (φm m) (rs i)).and (ae_readAll hf hF (φm m) (rs i))
    have a5 := ae_all_iff.2 fun m => ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ae_ruleAll hf hF h27 φ₁ (φm m) (rs i) (rs j)
    filter_upwards [a1, a2, a3, a4, a5] with g g1 g2 g3 g4 g5
    exact ⟨⟨g1, g2⟩, g3, g4, g5⟩
  filter_upwards [(part_one h273 h27 h28 hp hk hb v hu).2,
    (part_one h273 h27 h28 hp hk hb v' hu').2, ae_gh h273 h27 h28 hp hf hb hG hF φ₁ w,
    ae_gh h273 h27 h28 hp hf hb hG hF φ₂ w', ae_lift hf hp hb hQ] with h c1 c2 g1 g2 gT
  have v1 : φ₁ * (sd p.q).σ = v := div_mul_cancel₀ v hσ
  have v2 : φ₂ * (sd p.q).σ = v' := div_mul_cancel₀ v' hσ
  have r1 := reg_of_cont v1 g1 c1.1
  have r2 := reg_of_cont v2 g2 c2.1
  set F := offGraph b p u v h with hFd
  set G := offGraph b p u' v' h with hGd
  have arcF : ∀ t > 0, F.passage.localArc t := c1.1.1.2.2.2.1
  have arcG : ∀ t > 0, G.passage.localArc t := c2.1.1.2.2.2.1
  have posF : ∀ r, F.passage.pos r = Complex.exp (F.u r) := fun _ => rfl
  have posG : ∀ r, G.passage.pos r = Complex.exp (G.u r) := fun _ => rfl
  have φ0 : φm 0 = φ₂ := by simp [hφm]
  -- the two constants
  obtain ⟨N1, k1⟩ := line_const (hF := hF) r1.cont arcF posF r1.fl fun L hL => by
    obtain ⟨g, q, hfit⟩ := gT L hL
    exact ⟨g, ⟨q.1.1, q.2.1⟩, hfit⟩
  obtain ⟨N2, k2⟩ := line_const (hF := hF) r2.cont arcG posG r2.fl fun L hL => by
    obtain ⟨g, q, hfit⟩ := gT L hL
    have q1 := q.1.2 0
    have q2 := q.2.2.1 0
    rw [φ0] at q1 q2
    exact ⟨g, ⟨q1, q2⟩, hfit⟩
  refine ⟨N1 - N2, fun m => ?_⟩
  intro F0 G0 A B s t hs ht hdk
  have hdk' : F.u s + (fullTurn * m : ℝ) * Complex.I = G.u t := by
    have : deck m (F.u s) = G.u t := hdk
    rw [← this]
    simp [deck]
  set y2 : ℝ → ℂ := fun r => G.u r + (fullTurn * ((-m : ℤ) : ℝ) : ℝ) * Complex.I with hy2
  have hy2t : y2 t = F.u s := by
    simp only [hy2]
    rw [← hdk']
    push_cast
    ring
  -- one chart and one plane field for both lines
  obtain ⟨L, g0, j0, s0, s0', hL, -, -, hx, hlog, -⟩ := r1.fl s hs
  obtain ⟨g, q, n, hn⟩ := gT L hL
  obtain ⟨i, vA, vA', -, frA, gmA, -⟩ := (r1.fl s hs).chart hL q.1.1 ⟨n, hn⟩ hx hlog one_pos
  have hx2 : Complex.exp (y2 t) ∈ points L.win := by rw [hy2t]; exact hx
  have hlog2 : L.sh.log (Complex.exp (y2 t)) = y2 t := by rw [hy2t]; exact hlog
  obtain ⟨j, vB, vB', -, frB, gmB, -⟩ :=
    (Fl.turn (r2.fl t ht) (-m)).chart hL (q.1.2 (-m)) ⟨n, hn⟩ hx2 hlog2 one_pos
  have eA : ln F' φ₁ (rs i) g vA = Complex.exp (F.u s) := gmA.pos
  have eB : ln F' (φm (-m)) (rs j) g vB = Complex.exp (F.u s) := by
    rw [← hy2t]; exact gmB.pos
  have PR := q.2.2.2 (-m) i j vA vB frA frB (eA.trans eB.symm)
  -- the first line
  obtain ⟨eAn, σA, dA, hdA, hσA, cA', mA, pA, aA, ⟨DA⟩⟩ := mk_rdg (hk := hf) (hF := hF) r1.cont
    (arcF s hs) posF (l := L.sh) (W := L.win) rfl hL.over hL.le hn hx hlog (q.2.1 i).1 (q.2.1 i).2
    gmA
  have kA : (pp hf hF φ₁ (rs i) g).offset - n * (sd p.q).r + eAn * period p.q =
      -φ₁ * (sd p.q).σ + N1 * period p.q := by
    obtain ⟨D⟩ := k1 s hs
    exact Rdg.unique r1.cont DA D (t := s) ⟨by linarith [DA.eps], by linarith [DA.eps]⟩
      ⟨by linarith [D.eps], by linarith [D.eps]⟩
  -- the second line
  set L' : Lab := {L with N := L.N + m} with hL'
  have hL'ok : L'.ok b.U := hL
  have hfit2 : restrictField L.win g =
      shift (L'.sh.field L.win p h) (n * (sd p.q).r + p.A * fullTurn * m) := by
    have e1 : L'.sh.field L.win p h = shift (L.sh.field L.win p h) (-(p.A * fullTurn * m)) :=
      field_turn p h hL m
    rw [e1, IGBlueprint.Lib.N25_2Pin.shift_shift, hn]
    congr 1
    ring
  have hxG : Complex.exp (G.u t) ∈ points L.win := by
    rw [← hdk', exp_turn]; exact hx
  have hlogG : L'.sh.log (Complex.exp (G.u t)) = G.u t := by
    rw [← hdk', exp_turn, hL', log_turn, hlog]
  have gmG : Germ (fun r => Complex.exp (G.u r)) (ln F' (φm (-m)) (rs j) g) t vB := by
    have e1 : (fun r => Complex.exp (y2 r)) = fun r => Complex.exp (G.u r) := by
      funext r
      exact exp_turn _ _
    rw [← e1]
    exact gmB
  obtain ⟨eBn, σB, dB, hdB, hσB, cB', mB, pB, aB, ⟨DB⟩⟩ := mk_rdg (hk := hf) (hF := hF) r2.cont
    (arcG t ht) posG (l := L'.sh) (W := L.win) rfl hL'ok.over hL.le hfit2 hxG hlogG
    (q.2.2.1 (-m) j).1 (q.2.2.1 (-m) j).2 gmG
  have kB : (pp hf hF (φm (-m)) (rs j) g).offset - (n * (sd p.q).r + p.A * fullTurn * m) +
      eBn * period p.q = -φ₂ * (sd p.q).σ + N2 * period p.q := by
    obtain ⟨D⟩ := k2 t ht
    exact Rdg.unique r2.cont DB D (t := t) ⟨by linarith [DB.eps], by linarith [DB.eps]⟩
      ⟨by linarith [D.eps], by linarith [D.eps]⟩
  -- the passages in one gauge
  set cA := pp hf hF φ₁ (rs i) g with hcA
  set cB := pp hf hF (φm (-m)) (rs j) g with hcB
  set δ : ℝ := (N2 + n) * period p.q + m * (p.r - period p.q) with hδ
  have hA_turn : p.A * fullTurn * m = m * (p.r - period p.q) := by
    have hσσ : p.σ = chi p.q := rfl
    unfold Seed.A period
    rw [hσσ]
    unfold fullTurn
    field_simp
  have oA : cA.offset = (gauge p.q A δ eAn).offset := by
    show cA.offset = -v - m * (p.r - period p.q) + ((N1 - N2 : ℤ) : ℝ) * period p.q + δ -
      eAn * period p.q
    rw [hδ]
    rw [sd_r hf] at kA
    rw [neg_mul, v1] at kA
    push_cast
    linear_combination kA
  have oB : cB.offset = (gauge p.q B δ eBn).offset := by
    show cB.offset = -v' + δ - eBn * period p.q
    rw [hδ]
    rw [sd_r hf, hA_turn] at kB
    rw [neg_mul, v2] at kB
    linear_combination kB
  have hchi : chi p.q ≠ 0 := σ_ne (p := sd p.q) (good hf) hk
  have pathA : IsPath A := ⟨ordConnected_Ioi, fun x hx' => by
    have := arcF x hx'
    exact this⟩
  have pathB : IsPath B := ⟨ordConnected_Ioi, fun x hx' => by
    have := arcG x hx'
    exact this⟩
  have twin : ∀ {a c : Passage} {x d e0 : ℝ} {σ : ℝ → ℝ} {e : ℤ}, IsPath (gauge p.q a δ e) →
      IsPath c → a.I = Ioi 0 → c.I = univ → 0 < x → 0 < d → σ x = e0 →
      ContinuousOn σ (Ioo (x - d) (x + d)) → StrictMonoOn σ (Ioo (x - d) (x + d)) →
      (∀ r ∈ Ioo (x - d) (x + d), c.pos (σ r) = a.pos r) →
      (∀ r ∈ Ioo (x - d) (x + d), ∀ w ∈ Ioo (x - d) (x + d), r < w →
        c.arg (σ r) (σ w) = a.arg r w + e * fullTurn) →
      c.offset = (gauge p.q a δ e).offset → Twin c (gauge p.q a δ e) e0 x := by
    intro a c x d e0 σ e pa pc haI hcI hx' hd hσ cσ mσ pσ aσ off
    set d' := min d x / 2 with hd'
    have hd'0 : 0 < d' := by have := lt_min hd hx'; positivity
    have hd'd : d' < d := by
      have := min_le_left d x
      have := lt_min hd hx'
      rw [hd']; linarith
    have hd'x : d' < x := by
      have := min_le_right d x
      have := lt_min hd hx'
      rw [hd']; linarith
    have sub : Icc (x - d') (x + d') ⊆ Ioo (x - d) (x + d) := fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have tr : Track (gauge p.q a δ e) c p.q (x - d') (x + d') σ := by
      refine ⟨cσ.mono sub, mσ.mono sub, fun r hr => pσ r (sub hr), fun y hy => ?_⟩
      refine Filter.Eventually.of_forall fun z h1 h2 h3 => ?_
      show (gauge p.q a δ e).offset + chi p.q * (a.arg z.1 z.2 + e * fullTurn) =
        c.offset + chi p.q * c.arg (σ z.1) (σ z.2)
      rw [aσ _ (sub h1) _ (sub h2) h3, off]
    have h1 := Twin.ofInterior hchi tr off.symm (x := x) ⟨by linarith, by linarith⟩ pa pc
      (show Icc (x - d') (x + d') ⊆ a.I by
        rw [haI]
        exact fun r hr => show 0 < r by linarith [hr.1])
      (show MapsTo σ (Icc (x - d') (x + d')) c.I by
        rw [hcI]; exact mapsTo_univ _ _)
    rw [hσ] at h1
    exact h1.symm
  have TA : Twin cA (gauge p.q A δ eAn) vA s :=
    twin (path_gauge pathA) (q.2.1 i).1.path rfl (q.2.1 i).1.dom hs hdA hσA cA' mA pA aA oA
  have TB : Twin cB (gauge p.q B δ eBn) vB t :=
    twin (path_gauge pathB) (q.2.2.1 (-m) j).1.path rfl (q.2.2.1 (-m) j).1.dom ht hdB hσB cB' mB
      pB aB oB
  have back_in : (gauge p.q A δ eAn).matchedIn (gauge p.q B δ eBn) p.q s t →
      A.matchedIn B p.q s t := fun H => by
    have := in_gauge (δ := -δ) (e := -eAn) (e' := -eBn) H
    rwa [gauge_gauge, gauge_gauge] at this
  have back_out : (gauge p.q A δ eAn).matchedOut (gauge p.q B δ eBn) p.q s t →
      A.matchedOut B p.q s t := fun H => by
    have := out_gauge (δ := -δ) (e := -eAn) (e' := -eBn) H
    rwa [gauge_gauge, gauge_gauge] at this
  have back_rule : (gauge p.q A δ eAn).rule (gauge p.q B δ eBn) p.q s t →
      A.rule B p.q s t := fun H => by
    have := rule_gauge (δ := -δ) (e := -eAn) (e' := -eBn) H
    rwa [gauge_gauge, gauge_gauge] at this
  refine ⟨fun hin => ?_, fun hout => ?_⟩
  · have h1 : (gauge p.q A δ eAn).sameIn (gauge p.q B δ eBn) s t := hin
    obtain ⟨m1, m2⟩ := PR.1 (sameIn_tr TA.symm TB.symm h1)
    exact ⟨back_in (in_tr TA TB m1), back_out (out_tr TA TB m2)⟩
  · have h1 : ¬ cA.sameIn cB vA vB := fun H => hout
      (show (gauge p.q A δ eAn).sameIn (gauge p.q B δ eBn) s t from sameIn_tr TA TB H)
    exact back_rule (rule_tr TA TB (PR.2 h1))

/-- `conic_off_rule_every_any` for two different starting points. -/
theorem conic_off_rule_every (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (hu' : Complex.exp u' ∈ points b.U)
    (_hne : Complex.exp u ≠ Complex.exp u') :
    ∀ᵐ h ∂b.law, ∃ j : ℤ, ∀ m : ℤ,
      let F := offGraph b p u v h
      let G := offGraph b p u' v' h
      let A : Passage := { F.passage with offset := -v - m * (p.r - period p.q) + j * period p.q }
      let B : Passage := { G.passage with offset := -v' }
      ∀ s t, 0 < s → 0 < t → deck m (F.u s) = G.u t →
        (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
        (¬ A.sameIn B s t → A.rule B p.q s t) :=
  conic_off_rule_every_any b p u u' v v' hp hk hb h₀ hu hu'

/-- The interaction rule of `conic_off_rule_every` at fresh meetings. Clause (iii) of
Theorem 1.7 is stated in its reading at the time of the hit: the lines bounce off and do not
cross at that meeting. Nothing is said about later times. -/
theorem conic_off_rule (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (hu' : Complex.exp u' ∈ points b.U)
    (hne : Complex.exp u ≠ Complex.exp u') :
    ∀ᵐ h ∂b.law, ∃ j : ℤ, ∀ m : ℤ,
      let F := offGraph b p u v h
      let G := offGraph b p u' v' h
      let A : Passage := { F.passage with offset := -v - m * (p.r - period p.q) + j * period p.q }
      let B : Passage := { G.passage with offset := -v' }
      ∀ s t, A.freshAt B s t → deck m (F.u s) = G.u t →
        (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
        (¬ A.sameIn B s t → A.rule B p.q s t) := by
  filter_upwards [conic_off_rule_every b p u u' v v' hp hk hb h₀ hu hu' hne] with h hh
  obtain ⟨j, hj⟩ := hh
  refine ⟨j, fun m => ?_⟩
  intro F G A B s t hfr hdk
  exact hj m s t hfr.1.2.1.1 hfr.2.1.2.1.1 hdk

end IGBlueprint.PrintedIV
