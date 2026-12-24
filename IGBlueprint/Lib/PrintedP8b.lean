import IGBlueprint.S29Off
import IGBlueprint.S27Common
import IGBlueprint.Lib.N29_12Fin

/-!
# Off-singularity lines: no separation, and the interaction rule

Theorem 1.7 (ii) for two flow lines of the conic field started away from the singularity.

* `conic_off_no_separate`: two such lines which share a stretch do not separate afterwards.
* `conic_no_separate`: the same for the line from the singularity and a line started away from it.

The one new input is `fwd_of_con`: the contact rule of one plane field forces forward following at
every contact with a common incoming arc (`keep`); the library lemma `follow` then runs along the
whole line. For two off-singularity lines the second is moved to the sheet of the first one
(`Fl.deck`). For the line from the singularity a contact is read in a plane field which agrees with
the field of the domain near it; that this line leaves every compact part of the domain gives the
second half from the first.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N25_2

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

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}
  {F : WPField (sd p.q).r → PlaneRay} {φ φ₁ φ₂ : ℝ} {w : ℂ} {U : Window} {h : Fld U}

/-- **A flow path read on another turn.** -/
private theorem Fl.deck {u : ℝ → ℂ} {t : ℝ} (H : Fl hk hG F φ w p h u t) (m : ℤ) :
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

/-- **Forward following from the contact rule near a contact.** `x` and `y` are logarithms of two
lines; the incoming arcs of the two lines at the contact agree. -/
private theorem fwd_of_con {k D ρ : ℝ} {x y : ℝ → ℂ} (cx : Continuous x) (cy : Continuous y)
    {a b : ℝ} (hρ : 0 < ρ)
    (con : ∀ a' b', |a' - a| < ρ → |b' - b| < ρ → x a' = y b' → Con k D (ex x) (ex y) a' b')
    (he : x a = y b) (hin : Co (neg (ex x)) (neg (ex y)) (-a) (-b)) : Co (ex x) (ex y) a b := by
  by_cases hn : ∃ n : ℤ, D = n * period k
  · exact ((con a b (by simpa using hρ) (by simpa using hρ) he).1 hn).keep hin
  -- otherwise the two lines cannot follow each other on the common incoming arc
  exfalso
  obtain ⟨u₀, hu₀, σ, hσa, hσ⟩ := hin
  have hcont : ContinuousWithinAt σ (Icc (-a) u₀) (-a) := hσ.cont _ ⟨le_rfl, hu₀.le⟩
  have hev : ∀ᶠ r in 𝓝[Icc (-a) u₀] (-a), σ r ∈ Metric.ball (-b) ρ :=
    hcont.eventually_mem (by rw [hσa]; exact Metric.ball_mem_nhds _ hρ)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set c := min u₀ (-a + min (δ / 2) (ρ / 2)) with hcd
  have hac : -a < c := lt_min hu₀ (by have := lt_min (half_pos hδ) (half_pos hρ); linarith)
  have hcu : c ≤ u₀ := min_le_left _ _
  have hc1 : c ≤ -a + δ / 2 := (min_le_right _ _).trans (by linarith [min_le_left (δ / 2) (ρ / 2)])
  have hc2 : c ≤ -a + ρ / 2 := (min_le_right _ _).trans (by linarith [min_le_right (δ / 2) (ρ / 2)])
  have hnear : ∀ q ∈ Icc (-c) a, |q - a| < ρ ∧ |(-σ (-q)) - b| < ρ := by
    intro q hq
    refine ⟨by rw [abs_lt]; constructor <;> linarith [hq.1, hq.2], ?_⟩
    have h1 : σ (-q) ∈ Metric.ball (-b) ρ := hsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hq.2])]; linarith [hq.1],
      ⟨by linarith [hq.2], by linarith [hq.1]⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h1
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]
  have hrev : Fol (ex x) (ex y) (-c) a (fun q => -σ (-q)) := by
    have hI : MapsTo (fun q : ℝ => -q) (Icc (-c) a) (Icc (-a) u₀) := fun q hq =>
      ⟨by linarith [hq.2], by linarith [hq.1]⟩
    refine ⟨(hσ.cont.comp continuousOn_neg hI).neg, ?_, ?_⟩
    · intro q hq q' hq' hlt
      exact neg_lt_neg (hσ.mono (hI hq') (hI hq) (neg_lt_neg hlt))
    · intro q hq
      have := hσ.pos (-q) (hI hq)
      simpa [neg] using this
  have hca : -c < a := by linarith
  -- the two logarithms differ by the same turns along the arc
  have hlog : x (-c) = y (-σ (-(-c))) := by
    set d : ℝ → ℂ := fun q => x q - y (-σ (-q)) with hd
    have hdc : ContinuousOn d (Icc (-c) a) :=
      cx.continuousOn.sub (cy.comp_continuousOn hrev.cont)
    have hmem : ∀ q ∈ Icc (-c) a, ∃ n : ℤ, d q = n * (2 * π * Complex.I) := by
      intro q hq
      have h1 : Complex.exp (x q) = Complex.exp (y (-σ (-q))) := (hrev.pos q hq).symm
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨n, by simp [hd, hn]⟩
    have hda : d a = 0 := by
      have e : -σ (-a) = b := by rw [hσa, neg_neg]
      simp only [hd, e]
      rw [he, sub_self]
    have hconst : d (-c) = d a := by
      refine isPreconnected_Icc.constant_of_mapsTo
        (T := (AddSubgroup.zmultiples (2 * π * Complex.I) : Set ℂ))
        (isDiscrete_iff_discreteTopology.2
          (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * π * Complex.I)))))
        hdc (fun q hq => ?_)
        ⟨le_rfl, hca.le⟩ ⟨hca.le, le_rfl⟩
      obtain ⟨n, hn⟩ := hmem q hq
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [hn, zsmul_eq_mul]⟩
    have h0 := hconst.trans hda
    simp only [hd, sub_eq_zero] at h0
    simpa using h0
  have hfwd : Co (ex x) (ex y) (-c) (-σ (-(-c))) := ⟨a, hca, _, rfl, hrev⟩
  have hc3 := hnear (-c) ⟨le_rfl, hca.le⟩
  have h1 := (con (-c) _ hc3.1 hc3.2 hlog).2 hn
  exact h1.out hfwd

/-- **Forward following at a contact of two off-singularity lines.** -/
private theorem both (hT : ∀ m : ℤ, ∀ L : Lab, L.ok U →
      ∃ g, Two hk hG F φ₁ (φ₂ + p.A * fullTurn * m / p.σ) w g ∧ Fits p.q p h L g)
    {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (fu : ∀ t > 0, Fl hk hG F φ₁ w p h u t) (fv : ∀ t > 0, Fl hk hG F φ₂ w p h v t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : Complex.exp (u a) = Complex.exp (v b))
    (hin : Co (neg (ex u)) (neg (ex v)) (-a) (-b)) : Co (ex u) (ex v) a b := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hm' : u a = v b + (fullTurn * m : ℝ) * Complex.I := by
    rw [hm]
    unfold fullTurn
    push_cast
    ring
  set v' : ℝ → ℂ := fun r => v r + (fullTurn * m : ℝ) * Complex.I with hv'
  have hex : ex v' = ex v := funext fun r => exp_turn _ _
  rw [← hex] at hin ⊢
  refine fwd_of_con (k := p.q) (D := (φ₁ - (φ₂ + p.A * fullTurn * m / p.σ)) * chi p.q) hu
    (hv.add continuous_const) (lt_min ha hb) (fun a' b' h1 h2 e => ?_) hm' hin
  rw [abs_lt] at h1 h2
  have ha' : 0 < a' := by linarith [min_le_left a b, h1.1]
  have hb' : 0 < b' := by linarith [min_le_right a b, h2.1]
  exact con_of_fl (hT m) (fu a' ha') (Fl.deck (fv b' hb') m) e

/-- **Two lines from the conic field which share a stretch do not separate afterwards.** -/
theorem conic_off_no_separate (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (hu' : Complex.exp u' ∈ points b.U)
    (hne : Complex.exp u ≠ Complex.exp u') :
    ∀ᵐ h ∂b.law,
      let A := (offGraph b p u v h).passage
      let B := (offGraph b p u' v' h).passage
      ∀ s₀ s₁ t₀ t₁ : ℝ, 0 < s₀ → s₀ < s₁ → 0 < t₀ → t₀ < t₁ →
        A.piece s₀ s₁ = B.piece t₀ t₁ →
          ∀ S, s₁ < S → ∃ T, t₁ < T ∧ A.piece s₀ S = B.piece t₀ T := by
  have h273 : Frozen27_3 := IGBlueprint.Lib.N29_12Fin.frozen27_3
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := IGBlueprint.Lib.N29_12Fin.frozen27_5
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have hf := flowing_of hp hk
  obtain ⟨hG, ⟨F', hF⟩, -⟩ := graph28_3 h27 h28 hf
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  set φ₁ : ℝ := v / (sd p.q).σ with hφ₁
  set φ₂ : ℝ := v' / (sd p.q).σ with hφ₂
  set w : ℂ := Complex.exp u
  filter_upwards [(part_one h273 h27 h28 hp hk hb v hu).2, (part_one h273 h27 h28 hp hk hb v' hu').2,
    ae_gh h273 h27 h28 hp hf hb hG hF φ₁ w, ae_gh h273 h27 h28 hp hf hb hG hF φ₂ w,
    ae_all_iff.2 (fun m : ℤ => ae_lift hf hp hb
      (ae_two h273 h27 h28 hf hG hF φ₁ (φ₂ + p.A * fullTurn * m / p.σ) w))] with h c1 c2 g1 g2 gT
  intro A B s₀ s₁ t₀ t₁ hs₀ hs ht₀ ht he S hS
  have r1 := reg_of_cont (show φ₁ * (sd p.q).σ = v from div_mul_cancel₀ v hσ) g1 c1.1
  have r2 := reg_of_cont (show φ₂ * (sd p.q).σ = v' from div_mul_cancel₀ v' hσ) g2 c2.1
  set x := (offGraph b p u v h).u with hx
  set y := (offGraph b p u' v' h).u with hy
  have he' : arc (ex x) s₀ s₁ = arc (ex y) t₀ t₁ := he
  have cx : Continuous (ex x) := r1.pos_cont
  have cy : Continuous (ex y) := r2.pos_cont
  have lx : ∀ q > 0, LocArc (ex x) q := fun q hq => (r1.fl q hq).locArc
  have ly : ∀ q > 0, LocArc (ex y) q := fun q hq => (r2.fl q hq).locArc
  obtain ⟨ς, ς0, ς1, hς⟩ := fol_of_arcs hs ht cx.continuousOn
    (fun q hq => lx q (hs₀.trans hq.1)) cy.continuousOn (fun q hq => ly q (ht₀.trans hq.1)) he'
  have hya : ∀ q ≥ t₀, LocArc (ex y) q := fun q hq => ly q (ht₀.trans_le hq)
  have nl : ∀ r ∈ Icc s₀ S, ¬Tendsto (ex y) atTop (𝓝 (ex x r)) := fun r _ =>
    r2.nolim _ ⟨r1.mem r, Complex.exp_ne_zero _⟩
  have hr : ∀ a ∈ Ioo s₀ S, ∀ q > t₀, ex x a = ex y q → Co (neg (ex x)) (neg (ex y)) (-a) (-q) →
      Co (ex x) (ex y) a q := fun a ha q hq e hin =>
    both gT r1.cont r2.cont r1.fl r2.fl (hs₀.trans ha.1) (ht₀.trans hq) e hin
  obtain ⟨σ, σ0, hσ'⟩ := follow cx.continuousOn cy hya nl hr ⟨s₁, hs, ς, ς0, hς⟩
  have hσς : EqOn σ ς (Icc s₀ s₁) :=
    fol_eqOn (by rw [σ0]; exact hya) (hσ'.mono' le_rfl hS.le) hς (σ0.trans ς0.symm)
  have h1 : σ s₁ = t₁ := (hσς ⟨hs.le, le_rfl⟩).trans ς1
  refine ⟨σ S, ?_, ?_⟩
  · rw [← h1]
    exact hσ'.mono ⟨hs.le, hS.le⟩ ⟨(hs.trans hS).le, le_rfl⟩ hS
  · have := arc_of_fol (hs.trans hS) cx.continuousOn cy.continuousOn hσ'
    rw [σ0] at this
    exact this

/-- **The line from the singularity and a line started away from it do not separate** after a
shared stretch: each of the two goes wherever the other goes. -/
theorem conic_no_separate (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U) (hu : Complex.exp u ∈ points b.U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (θ : ℝ) (γ : Ω → Ray)
    (hl : HasLawOn P h b.law) (hr : RaySample b p P 0 θ h γ) :
    ∀ᵐ x ∂P,
      let a := Passage.fromRay b.U 0 (γ x) p θ
      let F := (offGraph b p u v (h x)).passage
      ∀ s₀ s₁ t₀ t₁ : ℝ, s₀ < s₁ → s₁ ∈ a.I → 0 < t₀ → t₀ < t₁ →
        a.piece s₀ s₁ = F.piece t₀ t₁ →
          (∀ S ∈ a.I, s₁ < S → ∃ T, t₁ < T ∧ a.piece s₀ S = F.piece t₀ T) ∧
          (∀ T, t₁ < T → ∃ S ∈ a.I, s₁ < S ∧ a.piece s₀ S = F.piece t₀ T) := by
  have h273 : Frozen27_3 := IGBlueprint.Lib.N29_12Fin.frozen27_3
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := IGBlueprint.Lib.N29_12Fin.frozen27_5
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have h29 : IGBlueprint.Lib.N29_11Fin.Frozen29_2 := IGBlueprint.Lib.N29_2Closed.n29_2_of @h27 h28
  have hf := flowing_of hp hk
  obtain ⟨hG, ⟨F', hF⟩, -⟩ := graph28_3 h27 h28 hf
  obtain ⟨Φ, hΦ⟩ := IGBlueprint.Lib.N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk
  choose S₀ hS₀ using fun α => exists_smp hp hk hΦ α
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  set φ : ℝ := v / (sd p.q).σ with hφ
  set w : ℂ := Complex.exp u
  have hreg : ∀ᵐ h' ∂b.law, Reg hf hG F' φ w h' u (offGraph b p u v h').u := by
    filter_upwards [(part_one h273 h27 h28 hp hk hb v hu).2,
      ae_gh h273 h27 h28 hp hf hb hG hF φ w] with h' c1 g1
    exact reg_of_cont (show φ * (sd p.q).σ = v from div_mul_cancel₀ v hσ) g1 c1.1
  have hreg' : ∀ᵐ x ∂P, Reg hf hG F' φ w (h x) u (offGraph b p u v (h x)).u := by
    have h3 := hreg
    rw [← hl.2] at h3
    exact ae_of_ae_map hl.1 h3
  filter_upwards [hreg', ae_rg_one hp hb hr,
    ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hp hk hb hr,
    ae_carry hp hk hΦ hb (ae_pln h273 h27 h28 h29 hp hf hG hF hΦ hS₀ φ θ w) hl hr]
    with x r hrg hfi hnear
  intro a F s₀ s₁ t₀ t₁ hs hs₁ ht₀ ht he
  set y := (offGraph b p u v (h x)).u with hy
  have cy : Continuous (ex y) := r.pos_cont
  have ly : ∀ q > 0, LocArc (ex y) q := fun q hq => (r.fl q hq).locArc
  -- the line from the singularity at its live times
  have lx : ∀ s ∈ a.I, LocArc a.pos s := fun s hs' =>
    locArc_of ((hfi.isPath (p := p) (θ := θ) (j := 0)).arc s hs')
  have cx : ∀ J : Set ℝ, J ⊆ a.I → ContinuousOn a.pos J := fun J hJ s hs' =>
    (lx s (hJ hs')).contAt.continuousWithinAt
  have x0 : ∀ s, a.pos s ≠ 0 := fun s => by
    show Complex.exp _ + 0 ≠ 0
    rw [add_zero]
    exact Complex.exp_ne_zero _
  have hpa : ∀ s ∈ a.I, a.pos s = IGBlueprint.Lib.N25_6Fin.posAt (around b.U 0) (γ x) s :=
    fun s hs' => (hfi.pos_eq hs').trans (add_zero _)
  have hU0 : ∀ z ∈ points (around b.U 0), z ∈ points b.U := fun z hz => by
    have := IGBlueprint.Lib.N25_1Fin.mem_around.1 hz; rwa [add_zero] at this
  have xU : ∀ s ∈ a.I, a.pos s ∈ points b.U := fun s hs' => by
    rw [hpa s hs']
    exact hU0 _ (hfi.walks.pos_mem hs')
  -- contacts: the incoming arcs agree, so the lines go on together
  have key : ∀ c ∈ a.I, ∀ d > 0, a.pos c = ex y d →
      Co (neg a.pos) (neg (ex y)) (-c) (-d) → Co a.pos (ex y) c d := by
    intro c hc d hd e hin
    obtain ⟨c', hc', hcc'⟩ : ∃ c' ∈ a.I, c < c' := by
      have h1 : ∀ᶠ q in 𝓝[>] c, q ∈ a.I :=
        nhdsWithin_le_nhds ((isOpen_alive hfi.walks).mem_nhds hc)
      obtain ⟨c', h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
      exact ⟨c', h2, h3⟩
    have hj : JoinedIn (points b.U) 0 (ex y 0) :=
      (b.U.isOpen.isConnected_iff_isPathConnected.1 hb.2.1).joinedIn 0 h₀ _ (r.mem 0)
    set K : Set ℂ := range hj.somePath ∪ ex y '' Icc 0 (d + 1) with hKd
    have hK : IsCompact K :=
      (isCompact_range hj.somePath.continuous).union (isCompact_Icc.image cy)
    have hKc : IsConnected K :=
      IsConnected.union ⟨ex y 0, ⟨1, hj.somePath.target⟩, 0, ⟨le_rfl, by linarith⟩, rfl⟩
        (isConnected_range hj.somePath.continuous)
        ((isConnected_Icc (by linarith)).image _ cy.continuousOn)
    have hKU : K ⊆ points b.U := union_subset (range_subset_iff.2 hj.somePath_mem)
      (image_subset_iff.2 fun t _ => r.mem t)
    have h0K : (0 : ℂ) ∈ K := Or.inl ⟨0, hj.somePath.source⟩
    obtain ⟨cc, H, hKH, hcc, hH, hfc, T, T', hT, iso, hiso⟩ :=
      near_iso hnear hrg hfi hK hKc hKU h0K hc'
    have hN : cw cc ≤ b.U := fun z hz => hcc.2 (subset_closure hz)
    have hX : 0 < d + 1 := by linarith
    obtain ⟨j, hj'⟩ := Fl.plane hX hN hfc r.fl fun t ht' => hKH (Or.inr ⟨t, ht', rfl⟩)
    obtain ⟨d', hd'⟩ := IGBlueprint.Lib.N29_12Fin.exists_stretch hX (t := d) ⟨hd, by linarith⟩
    set Y : ℝ → ℂ := fun s => y (IGBlueprint.Lib.N29_12Fin.stretch (d + 1) s) with hY
    set X₀ := pl p S₀ H (θ * p.σ) with hX₀
    have hcT : c < T := hcc'.trans hT
    have gx := germ_of_iso (x := a.pos) (y := pos (con Φ θ H) 0) iso hiso ⟨c, hcT.le⟩ hcT
    set c₁ : ℝ := (iso ⟨c, hcT.le⟩ : ℝ) with hc₁
    rw [← hH.path, ← hX₀] at gx
    replace gx : Germ a.pos (ex X₀) c c₁ := gx
    have gy : Germ (ex Y) (ex y) d' d := by
      have := IGBlueprint.Lib.N29_12Fin.germ_stretch hX y d'
      rwa [hd'] at this
    have e1 : ex X₀ c₁ = ex Y d' := by rw [gx.pos, ← gy.pos]; exact e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1.symm
    have ht' : θ * p.σ + n * p.r ∈ Hts p (θ * p.σ) (φ * p.σ) := hts_add (mem_hts₀ _ _) n
    set X := pl p S₀ H (θ * p.σ + n * p.r) with hXd
    have hXs : ∀ s, X s = deck n (X₀ s) := fun s => hH.grid.shift _ (mem_hts₀ _ _) n s
    have hXe : ex X = ex X₀ := funext fun s => by
      show Complex.exp (X s) = Complex.exp (X₀ s)
      rw [hXs, IGBlueprint.Lib.N29_1.exp_deck]
    have hXY : X c₁ = Y d' := by
      rw [hXs, deck_eq, hn]
      push_cast
      ring
    have hfw : Co (ex X) (ex Y) c₁ d' := by
      refine fwd_of_con (k := p.q) (D := θ * p.σ + n * p.r - (φ * p.σ + j * p.r))
        (hH.grid.line _ ht').cont (r.cont.comp (IGBlueprint.Lib.N29_12Fin.stretch_cont _)) one_pos
        (fun a' b' _ _ e' => hH.con hp hj' _ ht' a' b' e') hXY ?_
      rw [hXe]
      exact (Germ.symm gx).co_neg.trans (hin.trans (Germ.symm gy).co_neg)
    rw [hXe] at hfw
    exact gx.co.trans (hfw.trans gy.co)
  have he' : arc a.pos s₀ s₁ = arc (ex y) t₀ t₁ := he
  have sub₁ : Icc s₀ s₁ ⊆ a.I := fun q hq => low_alive hs₁ hq.2
  obtain ⟨ς, ς0, ς1, hς⟩ := fol_of_arcs hs ht (cx _ sub₁)
    (fun q hq => lx q (sub₁ (Ioo_subset_Icc_self hq)))
    cy.continuousOn (fun q hq => ly q (ht₀.trans hq.1)) he'
  -- the line from the singularity is followed by the other line as far as it lives
  have hfol : ∀ S ∈ a.I, s₁ < S →
      ∃ σ : ℝ → ℝ, σ s₀ = t₀ ∧ σ s₁ = t₁ ∧ Fol a.pos (ex y) s₀ S σ := by
    intro S hS hS₁
    have sub : Icc s₀ S ⊆ a.I := fun q hq => low_alive hS hq.2
    have hya : ∀ q ≥ t₀, LocArc (ex y) q := fun q hq => ly q (ht₀.trans_le hq)
    have nl : ∀ q ∈ Icc s₀ S, ¬Tendsto (ex y) atTop (𝓝 (a.pos q)) := fun q hq =>
      r.nolim _ ⟨xU q (sub hq), x0 q⟩
    have hrule : ∀ c ∈ Ioo s₀ S, ∀ q > t₀, a.pos c = ex y q →
        Co (neg a.pos) (neg (ex y)) (-c) (-q) → Co a.pos (ex y) c q := fun c hc q hq e hin =>
      key c (sub ⟨hc.1.le, hc.2.le⟩) q (ht₀.trans hq) e hin
    obtain ⟨σ, σ0, hσ'⟩ := follow (cx _ sub) cy hya nl hrule ⟨s₁, hs, ς, ς0, hς⟩
    have hσς : EqOn σ ς (Icc s₀ s₁) :=
      fol_eqOn (by rw [σ0]; exact hya) (hσ'.mono' le_rfl hS₁.le) hς (σ0.trans ς0.symm)
    exact ⟨σ, σ0, (hσς ⟨hs.le, le_rfl⟩).trans ς1, hσ'⟩
  have harc : ∀ S ∈ a.I, s₀ < S → ∀ σ : ℝ → ℝ, σ s₀ = t₀ → Fol a.pos (ex y) s₀ S σ →
      a.piece s₀ S = F.piece t₀ (σ S) := by
    intro S hS hS₀' σ σ0 hσ'
    have := arc_of_fol hS₀' (cx _ fun q hq => low_alive hS hq.2) cy.continuousOn hσ'
    rw [σ0] at this
    exact this
  refine ⟨fun S hS hS₁ => ?_, fun T hT => ?_⟩
  · obtain ⟨σ, σ0, σ1, hσ'⟩ := hfol S hS hS₁
    refine ⟨σ S, ?_, harc S hS (hs.trans hS₁) σ σ0 hσ'⟩
    rw [← σ1]
    exact hσ'.mono ⟨hs.le, hS₁.le⟩ ⟨(hs.trans hS₁).le, le_rfl⟩ hS₁
  -- the line from the singularity does not stay in a compact part of the domain
  have far : ∃ S ∈ a.I, s₁ < S ∧
      ∃ σ : ℝ → ℝ, σ s₀ = t₀ ∧ σ s₁ = t₁ ∧ Fol a.pos (ex y) s₀ S σ ∧ T ≤ σ S := by
    by_contra hcon
    obtain ⟨n, hn, -, hpos⟩ := hfi.at_live hs₁
    set K : Set ℂ := (γ x n).trace s₁ ∪ ex y '' Icc t₁ T with hKd
    have hK : IsCompact K := ((hrg.adm n).compact_trace s₁).union (isCompact_Icc.image cy)
    have htr : ∀ q ≤ s₁, a.pos q ∈ (γ x n).trace s₁ := fun q hq => by
      rw [hpa q (low_alive hs₁ hq), hpos q hq]
      exact mem_insert_of_mem _ ⟨q, hq, rfl⟩
    have hy1 : ex y t₁ = a.pos s₁ := by
      rw [← ς1]
      exact hς.pos s₁ ⟨hs.le, le_rfl⟩
    have hKc : IsConnected K :=
      IsConnected.union ⟨a.pos s₁, htr s₁ le_rfl, t₁, ⟨le_rfl, hT.le⟩, hy1⟩
        (connected_trace (hrg.adm n).tendsto (hrg.adm n).continuous_η s₁)
        ((isConnected_Icc hT.le).image _ cy.continuousOn)
    have hKU : K ⊆ points b.U := by
      refine union_subset ?_ (image_subset_iff.2 fun t _ => r.mem t)
      rintro _ (rfl | ⟨q, hq, rfl⟩)
      · exact h₀
      · have hq' : q ∈ a.I := low_alive hs₁ hq
        rw [← hpos q hq, ← hpa q hq']
        exact xU q hq'
    obtain ⟨cc, hcc, -, hcl⟩ := exists_cw hK hKc b.U.isOpen hKU
    have hin : insideCompactly (cw cc) (around b.U 0) := ⟨compact_cw cc, fun z hz =>
      IGBlueprint.Lib.N25_1Fin.mem_around.2 (by rw [add_zero]; exact hcl hz)⟩
    obtain ⟨N, hN⟩ := IGBlueprint.Lib.N25_1Fin.exists_level hrg.ex hin
    set τ : ℝ := Ray.endTime (around b.U 0) (γ x) N with hτ
    have hτI : τ ∈ a.I := ⟨N, le_rfl⟩
    have hout : (γ x N).η τ ∉ points (exhauster (around b.U 0) N) := (hrg.adm N).leaves.1
    have hin' : a.pos τ ∈ K := by
      rcases le_or_gt τ s₁ with h1 | h1
      · exact Or.inl (htr τ h1)
      · obtain ⟨σ, σ0, σ1, hσ'⟩ := hfol τ hτI h1
        have hlt : σ τ < T := lt_of_not_ge fun h2 => hcon ⟨τ, hτI, h1, σ, σ0, σ1, hσ', h2⟩
        have hτm : τ ∈ Icc s₀ τ := ⟨(hs.trans h1).le, le_rfl⟩
        have hle : t₁ ≤ σ τ := by
          rw [← σ1]
          exact (hσ'.mono ⟨hs.le, h1.le⟩ hτm h1).le
        exact Or.inr ⟨σ τ, ⟨hle, hlt.le⟩, hσ'.pos τ hτm⟩
    refine hout (hN (subset_closure ?_))
    rw [← (hfi.walks.read le_rfl).2, ← hpa τ hτI]
    exact hcc hin'
  obtain ⟨S, hS, hS₁, σ, σ0, σ1, hσ', hTS⟩ := far
  have hsub : Icc s₁ S ⊆ Icc s₀ S := Icc_subset_Icc hs.le le_rfl
  obtain ⟨S', hS', hST⟩ := intermediate_value_Icc hS₁.le (hσ'.cont.mono hsub)
    (show T ∈ Icc (σ s₁) (σ S) from ⟨by rw [σ1]; exact hT.le, hTS⟩)
  have h1 : s₁ < S' := by
    refine lt_of_le_of_ne hS'.1 fun h2 => ?_
    rw [← h2, σ1] at hST
    exact hT.ne hST
  have hS'I : S' ∈ a.I := low_alive hS hS'.2
  refine ⟨S', hS'I, h1, ?_⟩
  rw [← hST]
  exact harc S' hS'I (hs.trans h1) σ σ0 (hσ'.mono' le_rfl hS'.2)

end IGBlueprint.PrintedIV
