import IGBlueprint.S29Off
import IGBlueprint.S27Common
import IGBlueprint.Lib.N29_12Fin

/-!
# Off-singularity lines: no separation, and the interaction rule

Theorem 1.7 (ii) for two flow lines of the conic field started away from the singularity.

* `conic_off_no_separate`: two such lines which share a stretch do not separate afterwards.

The one new input is `both`: the contact rule read off two charts of one plane field forces forward
following at every contact with a common incoming arc (`keep`); the library lemma `follow` then
runs along the whole line. The second line is moved to the sheet of the first one (`Fl.deck`).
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

/-- **Forward following at a contact with a common incoming arc.** -/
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
  set D : ℝ := (φ₁ - (φ₂ + p.A * fullTurn * m / p.σ)) * chi p.q with hD
  have con : ∀ a' > 0, ∀ b' > 0, u a' = v' b' → Con p.q D (ex u) (ex v) a' b' := by
    intro a' ha' b' hb' e
    have := con_of_fl (hT m) (fu a' ha') (Fl.deck (fv b' hb') m) e
    rwa [← hv', hex] at this
  by_cases hn : ∃ n : ℤ, D = n * period p.q
  · exact ((con a ha b hb hm').1 hn).keep hin
  -- otherwise the two lines cannot follow each other on the common incoming arc
  exfalso
  obtain ⟨u₀, hu₀, σ, hσa, hσ⟩ := hin
  have hcont : ContinuousWithinAt σ (Icc (-a) u₀) (-a) := hσ.cont _ ⟨le_rfl, hu₀.le⟩
  have hev : ∀ᶠ r in 𝓝[Icc (-a) u₀] (-a), σ r < 0 := by
    refine hcont.eventually_lt_const ?_
    rw [hσa]; linarith
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set c := min u₀ (-a + min (δ / 2) (a / 2)) with hcd
  have hac : -a < c := lt_min hu₀ (by have := lt_min (half_pos hδ) (half_pos ha); linarith)
  have hcu : c ≤ u₀ := min_le_left _ _
  have hc1 : c ≤ -a + δ / 2 := (min_le_right _ _).trans (by linarith [min_le_left (δ / 2) (a / 2)])
  have hc2 : c ≤ -a + a / 2 := (min_le_right _ _).trans (by linarith [min_le_right (δ / 2) (a / 2)])
  have hσc : σ c < 0 := hsub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith, ⟨hac.le, hcu⟩⟩
  have hrev : Fol (ex u) (ex v) (-c) a (fun q => -σ (-q)) := by
    have hI : MapsTo (fun q : ℝ => -q) (Icc (-c) a) (Icc (-a) u₀) := fun q hq =>
      ⟨by linarith [hq.2], by linarith [hq.1]⟩
    refine ⟨(hσ.cont.comp continuousOn_neg hI).neg, ?_, ?_⟩
    · intro q hq q' hq' hlt
      exact neg_lt_neg (hσ.mono (hI hq') (hI hq) (neg_lt_neg hlt))
    · intro q hq
      have := hσ.pos (-q) (hI hq)
      simpa [neg] using this
  have hca : -c < a := by linarith
  have hc0 : 0 < -c := by linarith
  have hpos : ∀ q ∈ Icc (-c) a, 0 < -σ (-q) := by
    intro q hq
    have h1 : σ (-q) ≤ σ c :=
      hσ.mono.monotoneOn ⟨by linarith [hq.2], by linarith [hq.1]⟩ ⟨hac.le, hcu⟩ (by linarith [hq.1])
    linarith
  -- the two logarithms differ by the same turns along the arc
  have hlog : u (-c) = v' (-σ (-(-c))) := by
    set d : ℝ → ℂ := fun q => u q - v' (-σ (-q)) with hd
    have hdc : ContinuousOn d (Icc (-c) a) :=
      hu.continuousOn.sub ((hv.add continuous_const).comp_continuousOn hrev.cont)
    have hmem : ∀ q ∈ Icc (-c) a, ∃ n : ℤ, d q = n * (2 * π * Complex.I) := by
      intro q hq
      have h1 : Complex.exp (u q) = Complex.exp (v' (-σ (-q))) :=
        (hrev.pos q hq).symm.trans (congrFun hex _).symm
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨n, by simp [hd, hn]⟩
    have hda : d a = 0 := by
      have e : -σ (-a) = b := by rw [hσa, neg_neg]
      simp only [hd, e, hv']
      rw [hm', sub_self]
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
  have hfwd : Co (ex u) (ex v) (-c) (-σ (-(-c))) := ⟨a, hca, _, rfl, hrev⟩
  have h1 := (con (-c) hc0 _ (hpos (-c) ⟨le_rfl, hca.le⟩) hlog).2 hn
  exact h1.out hfwd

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

end IGBlueprint.PrintedIV
