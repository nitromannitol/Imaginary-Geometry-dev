import IGBlueprint.S29Off
import IGBlueprint.S27Common
import IGBlueprint.Lib.N29_12Fin

/-!
# Two lines started away from the singularity cross in one direction

Theorem 1.7 (i) for two flow lines of the conic field started away from the singularity.

* `conic_off_dir`: a crossing at a meeting with `m` turns has the direction which belongs to the
  height difference `v - v' + 2 π α m`.
* `conic_off_one_side`: for each number of turns all crossings have one side.
* `conic_off_one_side_of_turns`: one side for all numbers of turns when `α` is a multiple of `χ`.

The proofs read the contact rule of one plane field at each meeting.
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

/-- The contact rule of equal angles at one pair of times forbids a crossing there. -/
theorem not_cross_of_CR {a b : Passage} {s t : ℝ} {e : Side} (h : CR a.pos b.pos s t) :
    ¬ a.crossesAt b s t e := by
  rintro ⟨hp, f, hf, h1, h2⟩
  have hsw : ∀ r, f.height e.opp b r = -f.height e b r := fun r => by
    unfold Flattening.height; cases e <;> simp [Side.opp, Side.sign]
  rcases h.side with h3 | ⟨e', f', hf', h3⟩
  · -- after `t` the second path runs on the first one
    obtain ⟨u, hu, σ, h0, hσ⟩ := h3.symm
    obtain ⟨-, -, N, hN, -, hr⟩ := hf
    have hc : Tendsto σ (𝓝[>] t) (𝓝 s) := by
      have h4 := hσ.cont t ⟨le_rfl, hu.le⟩
      rw [ContinuousWithinAt, h0] at h4
      exact h4.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioc_mem_nhdsGT hu)
        Ioc_subset_Icc_self))
    refine h2 ?_
    filter_upwards [hc hN, Ioc_mem_nhdsGT hu] with r h4 h5
    have h6 : f.height e.opp b r = 0 := by
      unfold Flattening.height
      rw [← hσ.pos r ⟨h5.1.le, h5.2⟩, hr _ h4, mul_zero]
    rw [h6]; exact lt_irrefl _
  · have h4 := IGBlueprint.Lib.N27_3Fin.height_congr hf hf' hp e
    have h4' := IGBlueprint.Lib.N27_3Fin.height_congr hf hf' hp e.opp
    have hsw' : ∀ r, f'.height e.opp b r = -f'.height e b r := fun r => by
      unfold Flattening.height; cases e <;> simp [Side.opp, Side.sign]
    have h3' : ∀ᶠ r in 𝓝 t, 0 ≤ f'.height e' b r := h3
    rcases eq_or_ne e' e with rfl | hne
    · refine h2 ?_
      filter_upwards [nhdsWithin_le_nhds h3', nhdsWithin_le_nhds h4'] with r h5 h6 h7
      have := h6.1 h7
      rw [hsw'] at this; linarith
    · have he : e' = e.opp := by cases e <;> cases e' <;> simp_all [Side.opp]
      subst he
      refine h1 ?_
      filter_upwards [nhdsWithin_le_nhds h3', nhdsWithin_le_nhds h4] with r h5 h6 h7
      have := h6.1 h7
      rw [hsw'] at h5; linarith

/-- A crossing of the two lines at a meeting with `m` turns has the direction which belongs to the
height difference `v - v' + 2 π α m`. -/
theorem conic_off_dir (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (hu : Complex.exp u ∈ points b.U) (hu' : Complex.exp u' ∈ points b.U) :
    ∀ᵐ h ∂b.law, ∀ m : ℤ, ∀ s t e', deck m ((offGraph b p u v h).u s) = (offGraph b p u' v' h).u t →
      (offGraph b p u v h).passage.crossesAt (offGraph b p u' v' h).passage s t e' →
        Dir p.q (v - v' + p.A * fullTurn * m) e' := by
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
      (ae_two h273 h27 h28 hf hG hF φ₁ (φ₂ + p.A * fullTurn * ((-m : ℤ) : ℝ) / p.σ) w))]
    with h c1 c2 g1 g2 gT
  intro m
  set A := offGraph b p u v h with hA
  set B := offGraph b p u' v' h with hB
  have r1 := reg_of_cont (show φ₁ * (sd p.q).σ = v from div_mul_cancel₀ v hσ) g1 c1.1
  have r2 := reg_of_cont (show φ₂ * (sd p.q).σ = v' from div_mul_cancel₀ v' hσ) g2 c2.1
  set D : ℝ := (φ₁ - (φ₂ + p.A * fullTurn * ((-m : ℤ) : ℝ) / p.σ)) * chi p.q with hD
  have hχ : chi p.q ≠ 0 := by
    have := σ_ne hp hk
    exact this
  have hDm : v - v' + p.A * fullTurn * m = D := by
    rw [hD, hφ₁, hφ₂]
    show _ = (v / chi p.q - (v' / chi p.q + p.A * fullTurn * ((-m : ℤ) : ℝ) / chi p.q)) * chi p.q
    field_simp
    push_cast
    ring
  rw [hDm]
  -- at every meeting with `m` turns the two lines obey the contact rule of the difference `D`
  intro s t e' hm hc
  have hs : 0 < s := by
    obtain ⟨⟨⟨d, hd, hI, -⟩, -, -⟩, -⟩ := hc
    have : s - d / 2 ∈ Ioi (0 : ℝ) := hI ⟨by linarith, by linarith⟩
    have := mem_Ioi.1 this; linarith
  have ht : 0 < t := by
    obtain ⟨⟨-, ⟨d, hd, hI, -⟩, -⟩, -⟩ := hc
    have : t - d / 2 ∈ Ioi (0 : ℝ) := hI ⟨by linarith, by linarith⟩
    have := mem_Ioi.1 this; linarith
  have he : A.u s = B.u t + (fullTurn * ((-m : ℤ) : ℝ) : ℝ) * Complex.I := by
    rw [← hm]; unfold deck; push_cast; ring
  have hex : ex (fun r => B.u r + (fullTurn * ((-m : ℤ) : ℝ) : ℝ) * Complex.I) = ex B.u :=
    funext fun r => exp_turn _ _
  have hcon : Con p.q D (ex A.u) (ex fun r => B.u r + (fullTurn * ((-m : ℤ) : ℝ) : ℝ) * Complex.I)
      s t :=
    con_of_fl (gT m) (r1.fl s hs) (Fl.deck (r2.fl t ht) (-m)) he
  rw [hex] at hcon
  by_cases hn : ∃ n : ℤ, D = n * period p.q
  · exact absurd hc (not_cross_of_CR (hcon.1 hn))
  · obtain ⟨-, f, hfl, hsw⟩ := hc
    exact (hcon.2 hn).dir e' f hfl hsw

/-- Clause (i): for each number of turns all crossings of the two lines have one side. -/
theorem conic_off_one_side (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (_h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (hu' : Complex.exp u' ∈ points b.U)
    (_hne : Complex.exp u ≠ Complex.exp u') :
    ∀ᵐ h ∂b.law, ∀ m : ℤ,
      let F := offGraph b p u v h
      let G := offGraph b p u' v' h
      ∃ e : Side, ∀ s t e', deck m (F.u s) = G.u t →
        F.passage.crossesAt G.passage s t e' → e' = e := by
  filter_upwards [conic_off_dir b p u u' v v' hp hk hb hu hu'] with h key
  intro m F G
  by_cases hex : ∃ s t e, deck m (F.u s) = G.u t ∧ F.passage.crossesAt G.passage s t e
  · obtain ⟨s, t, e, h1, h2⟩ := hex
    exact ⟨e, fun s' t' e' h1' h2' => (key m s' t' e' h1' h2').unique (key m s t e h1 h2)⟩
  · exact ⟨Side.left, fun s t e' h1 h2 => absurd ⟨s, t, e', h1, h2⟩ hex⟩

/-- One direction for all numbers of turns when `α` is a multiple of `χ`, so for `α = 0`. -/
theorem conic_off_one_side_of_turns (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (hu : Complex.exp u ∈ points b.U) (hu' : Complex.exp u' ∈ points b.U)
    (hα : ∃ n : ℤ, p.A = n * p.σ) :
    ∀ᵐ h ∂b.law,
      let F := offGraph b p u v h
      let G := offGraph b p u' v' h
      ∃ e : Side, ∀ s t e', F.passage.crossesAt G.passage s t e' → e' = e := by
  obtain ⟨n, hn⟩ := hα
  filter_upwards [conic_off_dir b p u u' v v' hp hk hb hu hu'] with h key
  intro F G
  have base : ∀ s t e', F.passage.crossesAt G.passage s t e' → Dir p.q (v - v') e' := by
    intro s t e' hc
    have he : Complex.exp (F.u s) = Complex.exp (G.u t) := hc.1.2.2
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 he.symm
    have hm : deck j (F.u s) = G.u t := by
      rw [hj]
      unfold deck fullTurn
      push_cast
      ring
    obtain ⟨i, hi⟩ := key j s t e' hm hc
    refine ⟨n * j + i, ?_⟩
    have e1 : v - v' + ((n * j + i : ℤ) : ℝ) * period p.q =
        v - v' + p.A * fullTurn * j + (i : ℝ) * period p.q := by
      have e2 : p.A * fullTurn = n * period p.q := by
        rw [hn]
        show (n : ℝ) * chi p.q * (2 * π) = n * (2 * π * chi p.q)
        ring
      rw [e2]
      push_cast
      ring
    rw [e1]
    exact hi
  by_cases hex : ∃ s t e, F.passage.crossesAt G.passage s t e
  · obtain ⟨s, t, e, h2⟩ := hex
    exact ⟨e, fun s' t' e' h2' => (base s' t' e' h2').unique (base s t e h2)⟩
  · exact ⟨Side.left, fun s t e' h2 => absurd ⟨s, t, e', h2⟩ hex⟩

end IGBlueprint.PrintedIV
