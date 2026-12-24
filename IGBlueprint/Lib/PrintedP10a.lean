import IGBlueprint.S72Cone
import IGBlueprint.S72Threshold
import IGBlueprint.Lib.N62_8FinPrSim
import IGBlueprint.Lib.N72_8FinClosed
import IGBlueprint.Lib.N27_5FinHRVal
import IGBlueprint.Lib.N72_8FinRraLed
import IGBlueprint.Lib.N72_8FinGoiSee
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N62_4OrderedSubarc
import IGBlueprint.Lib.N15_1Simple

/-!
Row P10a, the proof. `sheet_led`: every visit of a ray of one point, in a disc away from the point,
is led by a strand. It holds for every good seed: without returns every visit is fresh
(`fresh_sheet`); with returns, node 28.2 follows the visit by an ordinary ray with a fresh visit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P10a

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N72_8Fin.Rra (Led fresh_sheet)

variable {k : ℝ} {C : Set Sample} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A ray with an injective position has only fresh visits. -/
theorem fresh_of_inj' {U : Window} {z : ℂ} {γ : Ray} (h : Fine (around U z) γ) {p : Seed} {θ : ℝ} {j : ℤ}
    (hi : InjOn (Passage.fromRay U z γ p θ j).pos (Passage.fromRay U z γ p θ j).I) {s : ℝ} (hs : s ∈ (Passage.fromRay U z γ p θ j).I) :
    (Passage.fromRay U z γ p θ j).fresh s := by
  have hsub : Iic s ⊆ (Passage.fromRay U z γ p θ j).I := low_alive (V := around U z) (γ := γ) hs
  have hr : s - 1 ∈ (Passage.fromRay U z γ p θ j).I := hsub (by show s - 1 ≤ s; linarith)
  refine fresh_of h.isPath (show s - 1 < s by linarith) hr hs (hi.mono fun y hy => hsub hy.2) fun he => ?_
  rcases h.earlier_subset hr he with h1 | ⟨y, hy, h1⟩
  · rw [h.pos_eq hs] at h1
    exact h.ne_zero hs (by simpa using h1)
  · have hy' : y ≤ s := (show y ≤ s - 1 from hy).trans (by linarith)
    have := hi (hsub hy') hs h1
    have h2 : y ≤ s - 1 := hy
    linarith

/-- **Every visit of a ray to a disc away from its point is led by a strand.** -/
theorem sheet_led (hk : flowing k) (hC : Carrier k C) [IsProbabilityMeasure P] {b : Background} (hbU : b.U ≠ ⊤) {p : Seed}
    (hpq : p.q = k) (hp : p.good) (hb : b.fits p) {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hh : HasLawOn P h b.law)
    (hs : RaySample b p P 0 θ h γ) {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hqU : closedBall q ρ ⊆ points b.U) (h0 : (0 : ℂ) ∉ ball q ρ) (N : ℤ) :
    ∀ᵐ x ∂P, ∀ (m : ℤ) (s : ℝ), s ∈ Alive (around b.U 0) (γ x) → (discSheet 0 q N).marked b.U (γ x) s m →
      (Passage.fromRay b.U 0 (γ x) p θ m).pos s ∈ ball q (ρ / 2) →
      Led C k ((discSheet 0 q N).field (ballWin q (ρ / 2)) p (h x)) (Passage.fromRay b.U 0 (γ x) p θ m) s := by
  subst hpq
  set O := ballWin q (ρ / 2) with hO
  set V := ballWin q ρ with hV
  have hl : (discSheet 0 q N).over V := discSheet_over hρ h0 N
  have hOV : insideCompactly O V := inside_disc (by linarith)
  have hOV' : O ≤ V := fun w hw => hOV.2 (subset_closure hw)
  have hVU : V ≤ b.U := by
    show points (ballWin q ρ) ⊆ points b.U
    rw [points_ball]; exact ball_subset_closedBall.trans hqU
  have hS : OnSheet P p.q b p θ h γ O (discSheet 0 q N) := ⟨hp, rfl, hb, hh, hs, hOV'.trans hVU, over_mono hOV' hl⟩
  have hF := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hk.2 hb hs
  have hOp : ∀ w : ℂ, w ∈ points O ↔ w ∈ ball q (ρ / 2) := fun w => by rw [hO, points_ball]
  by_cases hρp : p.ρ < avoid p.q
  swap
  · have hav : avoid p.q ≤ p.ρ := not_lt.1 hρp
    have hinj : ∀ᵐ x ∂P, ∀ m : ℤ, InjOn (Passage.fromRay b.U 0 (γ x) p θ m).pos (Passage.fromRay b.U 0 (γ x) p θ m).I := by
      obtain ⟨hz, -, hs'⟩ := hs
      rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
      · have hp' := N30_2Around.properData_around (z := (0 : ℂ)) (θ * p.σ) h1 hU h3 h2 hz
        have hs'' := (ite_eq_right hU ▸ hs' : HasLawOn P _ _)
        have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hp'
        have h4 : ∀ᵐ x ∂maximal p (around U 0) (fun w => m (w + 0) + θ * p.σ), ∀ i,
            InjOn (x.1 i).η (Iic ((x.1 i).exitTime (exhauster (around U 0) i))) := ae_all_iff.2 fun i => by
          have h5 := hE.max.2.2 i
          exact ae_of_ae_map h5.1 (h5.2 ▸ N62_8Fin.ae_inj_exit hp hk.2 hav hp' (hE.ex.1 i).1)
        filter_upwards [hF, ae_of_ae_map (f := fun x => (γ x, _)) hs''.1 (hs''.2 ▸ h4)] with x x1 x2 j
        exact N62_8Fin.inj_of_levels x1 x2 _ _ _
      · exact absurd hU hbU
    have hfr := fresh_sheet hk hC (P := P) inferInstance hS
    filter_upwards [hF, hinj, hfr] with x x1 x2 x3 m s hsI hm hsD
    exact x3 m s (fresh_of_inj' x1 (x2 m) hsI) ((hOp _).2 hsD) hm
  · refine ae_all_iff.2 fun m => ?_
    have g := disc_facts (q := q) hρ
    obtain ⟨y, hy⟩ := exists_dense_seeds V g.1.1
    have hyV : ∀ i, y i ∈ points V := fun i => hy.1 (mem_range_self i)
    set φ := (θ * p.σ + m * p.r) / chi p.q with hφ
    have hchi : chi p.q ≠ 0 := (chi_pos' hk).ne'
    have hφ' : -θ * p.σ - m * p.r = -φ * chi p.q := by rw [hφ]; field_simp; ring
    obtain ⟨Λ, J, Cs, -, back, -⟩ := exists_cast N22_1Fin.n22_1_of hk.2 hS hl g.1 g.2.1 g.2.2 hVU
      (disc_facts (half_pos hρ)).1.1 hOV hyV φ (J₀ := P) measurable_id Measure.map_id
    have hJ := Cs.prob
    have hΛ : IsProbabilityMeasure Λ := Cs.fam.2.2.1
    have rp := Cs.rep N22_1Fin.n22_1_of N23_1Fin.n23_1 N27_5Closed.n27_5
      (N28_2Closing.persistence_open hk (N28_2Proof.cone_land hk) (N28_2P9.gate_ahead hk))
      (N27_5Cnl.conicalHelpers hk) hρp rfl hy m hφ'
    have fl := Cs.fine_left N22_1Fin.n22_1_of N23_1Fin.n23_1 hk.2
    have fr := Cs.fine_right N22_1Fin.n22_1_of N23_1Fin.n23_1
    have fitV : (Background.proper V 0).fits (.flow p.q 0 0) :=
      ⟨Or.inl ⟨g.1, g.2.1, InnerProductSpace.harmonicOnNhd_const _, rfl⟩, g.2.2, fun e => absurd e g.2.1⟩
    have key := ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun q' : ℚ × ℚ => ae_all_iff.2 fun r : ℚ =>
      ae_all_iff.2 fun N' : ℤ => ae_all_iff.2 fun hr : 0 < (r : ℝ) =>
      ae_all_iff.2 fun e : ballWin (ratC q') r ≤ O => ae_all_iff.2 fun u : y i ∉ ball (ratC q') r =>
        ae_of_ae_map Cs.mY.aemeasurable (Cs.lY.ae_le (fresh_sheet hk hC hΛ (l := discSheet (y i) (ratC q') N')
          ⟨good hk, rfl, fitV, Cs.fam.2.2.2.1, Cs.fam.2.2.2.2.1 i, e.trans hOV', discSheet_over hr u N'⟩))
    refine (back (fun w => ∀ s, s ∈ Alive (around b.U 0) (γ w.1) → (discSheet 0 q N).marked b.U (γ w.1) s m →
        (Passage.fromRay b.U 0 (γ w.1) p θ m).pos s ∈ ball q (ρ / 2) →
        Led C p.q ((discSheet 0 q N).field O p (h w.1)) (Passage.fromRay b.U 0 (γ w.1) p θ m) s) ?_).mono
      fun x ⟨y', hy'⟩ => hy'
    filter_upwards [rp, fl, fr, Cs.field, key] with w w1 w2 w3 w4 w5 s hsI hm hsD
    have hsO : (Passage.fromRay b.U 0 (γ w.1) p θ m).pos s ∈ points O := (hOp _).2 hsD
    obtain ⟨i, r, t, τ, h1, h2, h3, h4, h5, -⟩ := w1 s hsI hm (points O) O.isOpen subset_rfl hsO
    have T : Twin (Passage.fromRay b.U 0 (γ w.1) p θ m) (Passage.ray V (y i) (raysOf w.2 i) p.q φ) s (τ s) :=
      Twin.ofInterior hchi h4 (show -θ * p.σ - (m : ℝ) * p.r = -φ * chi p.q - ((0 : ℤ) : ℝ) * _ by rw [hφ', Int.cast_zero, zero_mul, sub_zero])
        ⟨h1, h2⟩ w2.isPath (w3 i).isPath h3 (fun z hz => h5.2.1 (h4.maps hz))
    have hfresh : (Passage.ray V (y i) (raysOf w.2 i) p.q φ).fresh (τ s) := h5.2.2 _ (h4.maps ⟨h1.le, h2.le⟩)
    have hsI' : τ s ∈ (Passage.ray V (y i) (raysOf w.2 i) p.q φ).I := h5.2.1 (h4.maps ⟨h1.le, h2.le⟩)
    have hsO' : (Passage.ray V (y i) (raysOf w.2 i) p.q φ).pos (τ s) ∈ points O := T.pos ▸ hsO
    have x0 : (Passage.ray V (y i) (raysOf w.2 i) p.q φ).pos (τ s) ≠ y i := Fine.ray_ne (w3 i) hsI' _ _
    obtain ⟨q', r', hr, r1, r2, r3⟩ := exists_ratball O.isOpen hsO' x0
    have r5 : ballWin (ratC q') r' ≤ O := fun z hz => r1 (by rw [← points_ball]; exact hz)
    have r6 : (Passage.ray V (y i) (raysOf w.2 i) p.q φ).pos (τ s) ∈ points (ballWin (ratC q') r') := by
      rw [points_ball]; exact r3
    obtain ⟨N', hN'⟩ := exists_marked hr r2 (w3 i) hsI' (by rw [Fine.ray_atPoint (w3 i) hsI' p.q φ]; exact r6) 0
    have L := w5 i q' r' N' hr r5 r2 0 (τ s) hfresh r6 hN'
    have E : restrictField (ballWin (ratC q') r') (Prod.fst w.2) =
        restrictField (ballWin (ratC q') r') ((discSheet 0 q N).field O p (h w.1)) := by
      rw [← restrict_restrict r5 Cs.le, w4]; rfl
    have L' : Led C p.q (restrictField (ballWin (ratC q') r') w.2.1) (Passage.ray V (y i) (raysOf w.2 i) p.q φ) (τ s) := by
      have e := flow_field hk.1 (discSheet (y i) (ratC q') N') (ballWin (ratC q') r') w.2.1
      exact e ▸ L
    rw [E] at L'
    exact (L'.up r5).twin T

/-! ### The source ray in the disk -/

/-- **The visits of a source ray to discs away from the singular point are led by strands.** -/
theorem source_led {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) (hC : Carrier (dual p.K) C) (θ : ℝ) :
    ∀ᵐ x ∂p.markedLaw, Fine (around dWin 0) (p.sourceRay θ (-x.2)) ∧
      ∀ (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ), 0 < (ρ : ℝ) → closedBall (ratC q) ρ ⊆ points dWin → (0 : ℂ) ∉ ball (ratC q) ρ →
      ∀ s : ℝ, s ∈ Alive (around dWin 0) (p.sourceRay θ (-x.2)) → (discSheet 0 (ratC q) N).marked dWin (p.sourceRay θ (-x.2)) s 0 →
      (Passage.fromRay dWin 0 (p.sourceRay θ (-x.2)) p.sourceSeed θ 0).pos s ∈ ball (ratC q) ((ρ : ℝ) / 2) →
      Led C (dual p.K) ((discSheet 0 (ratC q) N).field (ballWin (ratC q) ((ρ : ℝ) / 2)) p.sourceSeed (-x.2))
        (Passage.fromRay dWin 0 (p.sourceRay θ (-x.2)) p.sourceSeed θ 0) s := by
  have hs := N72_0Fin.seed_sector hp hr
  have hgood : (N72_0FinSrc.sourceSeed p).good := hs.2.2.1
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hp.1
  have hd := N26_4Fin.disk_data
  have hm : properData dWin (N72_0FinSrc.sourceMean p) := ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, N72_0FinSrc.source_harmonic p⟩
  have hP : IsProbabilityMeasure (gffLaw dWin (N72_0FinSrc.sourceMean p)) :=
    N25_2.isProbabilityMeasure_gffLaw hm.1.2 (N24_3Fin.harm_loc hm.2.2.2.2)
  have hfit : (Background.proper dWin (N72_0FinSrc.sourceMean p)).fits (N72_0FinSrc.sourceSeed p) :=
    ⟨.inl ⟨hm.1, hm.2.2.2.1, hm.2.2.2.2, rfl⟩, hm.2.1, fun h => absurd h hm.2.2.2.1⟩
  have hlaw : (Background.proper dWin (N72_0FinSrc.sourceMean p)).law = gffLaw dWin (N72_0FinSrc.sourceMean p) := ite_eq_right hm.2.2.2.1
  have hR := (N72_0FinSrc.sourceVersion_of_a₀ hp hr θ).2
  have hh : HasLawOn (gffLaw dWin (N72_0FinSrc.sourceMean p)) (id : DiskField → DiskField)
      (Background.proper dWin (N72_0FinSrc.sourceMean p)).law := ⟨aemeasurable_id, Measure.map_id.trans hlaw.symm⟩
  have hF := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hgood (N40_2Rep.sector_q_lt hs) hfit hR
  have key : ∀ᵐ φ ∂gffLaw dWin (N72_0FinSrc.sourceMean p), ∀ (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ), 0 < (ρ : ℝ) →
      closedBall (ratC q) ρ ⊆ points dWin → (0 : ℂ) ∉ ball (ratC q) ρ →
      ∀ (s : ℝ), s ∈ Alive (around dWin 0) (N72_0FinSrc.sourceRay p θ φ) → (discSheet 0 (ratC q) N).marked dWin (N72_0FinSrc.sourceRay p θ φ) s 0 →
      (Passage.fromRay dWin 0 (N72_0FinSrc.sourceRay p θ φ) (N72_0FinSrc.sourceSeed p) θ 0).pos s ∈ ball (ratC q) ((ρ : ℝ) / 2) →
      Led C (dual p.K) ((discSheet 0 (ratC q) N).field (ballWin (ratC q) ((ρ : ℝ) / 2)) (N72_0FinSrc.sourceSeed p) φ)
        (Passage.fromRay dWin 0 (N72_0FinSrc.sourceRay p θ φ) (N72_0FinSrc.sourceSeed p) θ 0) s := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ae_all_iff.2 fun N => ae_all_iff.2 fun hρ =>
      ae_all_iff.2 fun hqU => ae_all_iff.2 fun h0 => ?_
    have hbU : (Background.proper dWin (N72_0FinSrc.sourceMean p)).U ≠ ⊤ := hm.2.2.2.1
    have L := sheet_led (P := gffLaw dWin (N72_0FinSrc.sourceMean p)) (p := N72_0FinSrc.sourceSeed p) hk hC
      (b := .proper dWin (N72_0FinSrc.sourceMean p)) hbU rfl hgood hfit hh hR hρ hqU h0 N
    exact L.mono fun φ h s => h 0 s
  have hmn : AEMeasurable (fun x : DiskPair => -x.2) p.markedLaw := (N72_0Fin.Ltc.meas_neg.comp measurable_snd).aemeasurable
  have h5 := hF.and key
  rw [← show p.markedLaw.map (fun x => -x.2) = gffLaw dWin (N72_0FinSrc.sourceMean p) from
    N72_0Fin.neg_field hp (N72_8Fin.low hp hr)] at h5
  exact ae_of_ae_map hmn h5

/-! ### The source ray in the plane of the banks -/

theorem argOf_of {a r : ℝ} {z : ℂ} (hr : 0 < r) (h : z = r * cis a) : ArgOf a z := by
  have hc : ‖cis a‖ = 1 := by unfold cis; rw [Complex.norm_exp_ofReal_mul_I]
  have hz : ‖z‖ = r := by rw [h, norm_mul, hc, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine ⟨?_, by rw [hz]; exact h⟩
  rw [h]; exact mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)

/-- The argument of the derivative of `coverTurn ∘ log ∘ φ`. -/
theorem argOf_turnLog {α : ℝ} {d L v w : ℂ} (hd : ArgOf α d) (hw : Complex.exp L = w) (hv : v ≠ 0) :
    ArgOf (α - (L.im + π / 2 - 2 * v.arg)) (-Complex.I * v ^ 2 / w * d) := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hnd : 0 < ‖d‖ := norm_pos_iff.2 hd.1
  refine argOf_of (r := ‖v‖ ^ 2 * ‖d‖ / Real.exp L.re) (by positivity) ?_
  have ev : v = (‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I) := (Complex.norm_mul_exp_arg_mul_I v).symm
  have ew : w = (Real.exp L.re : ℂ) * Complex.exp ((L.im : ℂ) * Complex.I) := by
    rw [← hw, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have ed : d = (‖d‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := hd.2
  have e : cis (α - (L.im + π / 2 - 2 * v.arg)) =
      -Complex.I * Complex.exp ((v.arg : ℂ) * Complex.I) ^ 2 / Complex.exp ((L.im : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) := by
    unfold cis
    rw [show (((α - (L.im + π / 2 - 2 * v.arg) : ℝ)) : ℂ) * Complex.I = -((π : ℂ) / 2 * Complex.I) +
        ((2 : ℕ) : ℂ) * ((v.arg : ℂ) * Complex.I) + -((L.im : ℂ) * Complex.I) + (α : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg ((L.im : ℂ) * Complex.I),
      Complex.exp_neg ((π : ℂ) / 2 * Complex.I), Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    ring
  rw [e]
  conv_lhs => rw [ev, ew, ed]
  have hx : (Real.exp L.re : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  push_cast
  field_simp

theorem turn_turn {w : ℂ} (hw : w ≠ 0) : coverTurn (coverTurn w) = w := by
  have hI := Complex.I_ne_zero
  unfold coverTurn; field_simp

/-- The line of a source ray: it is a line of the logarithm of the disk. -/
theorem source_line {p : ConeProfile} {θ : ℝ} {x : DiskPair} (h : Fine (around dWin 0) (p.sourceRay θ (-x.2))) :
    let ℓ := p.sourceLine θ x
    (∀ s ∈ ℓ.I, (ℓ.pos s).re < 0) ∧ (∀ T ∈ ℓ.I, Iic T ⊆ ℓ.I ∧ N72_0Fin.Loc.Lin ℓ.pos T) := by
  intro ℓ
  have hl := h.logArc 0
  refine ⟨fun s hs => ?_, fun T hT => ⟨hl.low T hT, ⟨hl.cont.mono (hl.low T hT), hl.inj.mono (hl.low T hT), hl.far⟩⟩⟩
  have hz : Complex.exp (ℓ.pos s) ∈ points dWin := by
    obtain ⟨n, h1, -, h2⟩ := h.at_live hs
    have h3 := h.walks.inside n s h1
    rw [← h2 s le_rfl] at h3
    have h4 := N25_1Fin.mem_around.1 h3
    have e : (Passage.fromRay dWin 0 (p.sourceRay θ (-x.2)) p.sourceSeed θ 0).pos s = posAt (around dWin 0) (p.sourceRay θ (-x.2)) s + 0 :=
      h.pos_eq hs
    have e' : Complex.exp (ℓ.pos s) + 0 = posAt (around dWin 0) (p.sourceRay θ (-x.2)) s + 0 := e
    rw [← e', add_zero] at h4
    exact h4
  rw [N40_2Rep.points_dWin] at hz
  have h5 : ‖Complex.exp (ℓ.pos s)‖ < 1 := by simpa [D, mem_ball_zero_iff] using hz
  rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp] at h5
  exact h5

/-- **In the plane of the banks the source ray is led by a strand.** -/
theorem plane_led {p : ConeProfile} (hp : p.good) (_hk : flowing (dual p.K)) {x : DiskPair} {θ₀ : ℝ}
    (hF : Fine (around dWin 0) (p.sourceRay (θ₀ + π) (-x.2)))
    (hL : ∀ (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ), 0 < (ρ : ℝ) → closedBall (ratC q) ρ ⊆ points dWin → (0 : ℂ) ∉ ball (ratC q) ρ →
      ∀ s : ℝ, s ∈ Alive (around dWin 0) (p.sourceRay (θ₀ + π) (-x.2)) → (discSheet 0 (ratC q) N).marked dWin (p.sourceRay (θ₀ + π) (-x.2)) s 0 →
      (Passage.fromRay dWin 0 (p.sourceRay (θ₀ + π) (-x.2)) p.sourceSeed (θ₀ + π) 0).pos s ∈ ball (ratC q) ((ρ : ℝ) / 2) →
      Led C (dual p.K) ((discSheet 0 (ratC q) N).field (ballWin (ratC q) ((ρ : ℝ) / 2)) p.sourceSeed (-x.2))
        (Passage.fromRay dWin 0 (p.sourceRay (θ₀ + π) (-x.2)) p.sourceSeed (θ₀ + π) 0) s)
    {s : ℝ} (hs : s ∈ (p.sourceLine (θ₀ + π) x).I) (W : Window) (hW : points W ⊆ H)
    (hWi : InjOn (localCoord coneProjection) (points W)) (hPW : coverTurn ((p.sourceLine (θ₀ + π) x).pos s) ∈ points W) :
    Led C (dual p.K) (N72_8Fin.Goi.plane p x W)
      ⟨(p.sourceLine (θ₀ + π) x).I, fun u => coverTurn ((p.sourceLine (θ₀ + π) x).pos u), (p.sourceLine (θ₀ + π) x).arg,
        -θ₀ * chi (dual p.K)⟩ s := by
  set ℓ := p.sourceLine (θ₀ + π) x with hℓ
  set γ := p.sourceRay (θ₀ + π) (-x.2) with hγ
  set a := Passage.fromRay dWin 0 γ p.sourceSeed (θ₀ + π) 0 with ha
  have hsA : s ∈ Alive (around dWin 0) γ := hs
  have hre := (source_line hF).1
  have hla := hF.logArc 0
  have hapos : ∀ u, a.pos u = Complex.exp (ℓ.pos u) := fun u => add_zero _
  have hℓ0 : ∀ u ∈ ℓ.I, ℓ.pos u ≠ 0 := fun u hu e => by
    have := hre u hu; rw [e] at this; exact lt_irrefl _ this
  -- the disc
  have hzU : a.pos s ∈ points dWin := by
    rw [hapos, N40_2Rep.points_dWin]
    show _ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact hre s hs
  have hz0 : a.pos s ≠ 0 := by rw [hapos]; exact Complex.exp_ne_zero _
  obtain ⟨q, ρ, hρ, r1, r2, -, r4⟩ := N62_8Fin.exists_disc2 dWin.isOpen hzU hz0 hz0
  set O := ballWin (ratC q) ((ρ : ℝ) / 2) with hO
  have hOp : points O = ball (ratC q) ((ρ : ℝ) / 2) := by rw [hO, points_ball]
  have hzO : a.pos s ∈ ball (ratC q) ((ρ : ℝ) / 2) := ball_subset_ball (by linarith) r4
  have hOU : O ≤ dWin := fun y hy => r1 (by
    have : y ∈ ball (ratC q) ((ρ : ℝ) / 2) := by rw [← hOp]; exact hy
    exact ball_subset_closedBall (ball_subset_ball (by linarith) this))
  have hzV : a.pos s ∈ points (ballWin (ratC q) ρ) := by
    rw [points_ball]; exact ball_subset_ball (by linarith) r4
  obtain ⟨N, hN⟩ := exists_marked hρ r2 hF hsA (by rw [hF.atPoint_eq (p := p.sourceSeed) (θ := θ₀ + π) (j := 0) hsA]; exact hzV) 0
  set l := discSheet 0 (ratC q) N with hl
  have hlO : l.over O := over_mono (fun y hy => by
    have : y ∈ ball (ratC q) ((ρ : ℝ) / 2) := by rw [← hOp]; exact hy
    show y ∈ points (ballWin (ratC q) ρ)
    rw [points_ball]; exact ball_subset_ball (by linarith) this) (discSheet_over hρ r2 N)
  have H0 := hL q ρ N hρ r1 r2 s hsA hN hzO
  -- the marks stay near `s`
  have hcl : ContinuousAt ℓ.pos s := hla.cont.continuousAt (hla.op.mem_nhds hs)
  have hca : ContinuousAt a.pos s := by
    rw [show a.pos = fun u => Complex.exp (ℓ.pos u) from funext hapos]
    exact Complex.continuous_exp.continuousAt.comp hcl
  obtain ⟨δ, hδ, hK⟩ := Metric.eventually_nhds_iff_ball.1
    ((show ∀ᶠ u in 𝓝 s, u ∈ ℓ.I from hla.op.mem_nhds hs).and (hca.eventually (isOpen_ball.mem_nhds hzO)))
  have hmk : ∀ u ∈ ball s δ, l.log (a.pos u) = ℓ.pos u := fun u hu => by
    have m := hF.marked_persist (p := p.sourceSeed) (θ := θ₀ + π) (j := 0) (l := l) hlO (K := ball s δ)
      (convex_ball s δ).isPreconnected (fun v hv => (hK v hv).1) (fun v hv => by rw [hOp]; exact (hK v hv).2)
      (mem_ball_self hδ) hu hN
    have m' : l.log (Ray.atPoint dWin 0 γ u) = ℓ.pos u := m
    rwa [hF.atPoint_eq (p := p.sourceSeed) (θ := θ₀ + π) (j := 0) ((hK u hu).1)] at m'
  -- the strand
  obtain ⟨v, X, h', φ, α, s₀, ρ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := H0
  have hzb : X.η s₀ ∈ ball (X.η s₀) ρ₀ := mem_ball_self h4
  have hat : φ (X.η s₀) = a.pos s := by
    have := h11.pos
    simpa using this
  have c1 : ContinuousAt φ (X.η s₀) := (h6.differentiableAt (isOpen_ball.mem_nhds hzb)).continuousAt
  have hlog_s : l.log (φ (X.η s₀)) = ℓ.pos s := by rw [hat]; exact hmk s (mem_ball_self hδ)
  have c2 : ContinuousAt l.log (φ (X.η s₀)) :=
    (hlO.1.differentiableAt (O.isOpen.mem_nhds (h8 hzb))).continuousAt
  have c3 : ContinuousAt (fun z => coverTurn (l.log (φ z))) (X.η s₀) := by
    refine ContinuousAt.div continuousAt_const (c2.comp c1) ?_
    show l.log (φ (X.η s₀)) ≠ 0
    rw [hlog_s]; exact hℓ0 s hs
  have e1 : ∀ᶠ z in 𝓝 (X.η s₀), coverTurn (l.log (φ z)) ∈ points W :=
    c3.eventually (W.isOpen.mem_nhds (by show coverTurn (l.log (φ (X.η s₀))) ∈ points W; rw [hlog_s]; exact hPW))
  obtain ⟨ρ₂, hρ₂, e2⟩ := Metric.eventually_nhds_iff_ball.1 e1
  set ρ' := min ρ₀ ρ₂ with hρ'
  have hρ0 : 0 < ρ' := lt_min h4 hρ₂
  have hsub : ball (X.η s₀) ρ' ⊆ ball (X.η s₀) ρ₀ := ball_subset_ball (min_le_left _ _)
  set φ' : ℂ → ℂ := fun z => coverTurn (l.log (φ z)) with hφ'
  set α' : ℂ → ℝ := fun z => α z - ((l.log (φ z)).im + π / 2 - 2 * (φ' z).arg) with hα'
  have hpts : points (win (ball (X.η s₀) ρ')) = ball (X.η s₀) ρ' := isOpen_ball.interior_eq
  have hpts0 : points (win (ball (X.η s₀) ρ₀)) = ball (X.η s₀) ρ₀ := isOpen_ball.interior_eq
  have hle : win (ball (X.η s₀) ρ') ≤ win (ball (X.η s₀) ρ₀) := by
    show points (win (ball (X.η s₀) ρ')) ⊆ points (win (ball (X.η s₀) ρ₀)); rw [hpts, hpts0]; exact hsub
  have hmW : MapsTo φ' (ball (X.η s₀) ρ') (points W) := fun z hz => e2 z (ball_subset_ball (min_le_right _ _) hz)
  have hmO : MapsTo φ (ball (X.η s₀) ρ') (points O) := h8.mono_left hsub
  have hlog0 : ∀ z ∈ ball (X.η s₀) ρ', l.log (φ z) ≠ 0 := fun z hz e => by
    have := hW (hmW hz)
    simp only [hφ', e, coverTurn, div_zero] at this
    exact lt_irrefl (0 : ℝ) (show (0 : ℂ).im > 0 from this)
  have hev : ∀ z ∈ ball (X.η s₀) ρ', Complex.exp (l.log (φ z)) = φ z := fun z hz => by
    have := hlO.2 _ (hmO hz)
    rwa [show φ z - l.z = φ z from sub_zero _] at this
  have hee : ∀ z ∈ ball (X.η s₀) ρ', localCoord coneProjection (φ' z) = φ z := fun z hz => by
    rw [N72_8Fin.Goi.proj_plane (hW (hmW hz))]
    show Complex.exp (coverTurn (coverTurn (l.log (φ z)))) = φ z
    rw [turn_turn (hlog0 z hz)]; exact hev z hz
  have hdφ : DifferentiableOn ℂ φ (ball (X.η s₀) ρ') := h6.mono hsub
  have hdl : DifferentiableOn ℂ (fun z => l.log (φ z)) (ball (X.η s₀) ρ') := hlO.1.comp hdφ hmO
  have hd' : DifferentiableOn ℂ φ' (ball (X.η s₀) ρ') := (differentiableOn_const _).div hdl hlog0
  have hi' : InjOn φ' (ball (X.η s₀) ρ') := fun y hy z hz e => by
    refine (h7.mono hsub) hy hz ?_
    rw [← hee y hy, ← hee z hz, e]
  have hαc : ContinuousOn α (ball (X.η s₀) ρ') := h9.1.mono hsub
  have hα'c : ContinuousOn α' (ball (X.η s₀) ρ') := by
    refine hαc.sub (ContinuousOn.sub ((Complex.continuous_im.comp_continuousOn hdl.continuousOn).add continuousOn_const)
      (continuousOn_const.mul ?_))
    exact N57_2Fin.arg_contH.comp hd'.continuousOn fun z hz => hW (hmW hz)
  have hlift : Lift (ball (X.η s₀) ρ') φ' α' := by
    refine ⟨hα'c, fun z hz => ?_⟩
    have hz' : ball (X.η s₀) ρ' ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have hw : φ z ∈ points O := hmO hz
    have dφ : HasDerivAt φ (deriv φ z) z := (hdφ.differentiableAt hz').hasDerivAt
    have dl : HasDerivAt l.log (deriv l.log (φ z)) (φ z) := (hlO.1.differentiableAt (O.isOpen.mem_nhds hw)).hasDerivAt
    have dl' : deriv l.log (φ z) = 1 / φ z := by
      have d1 := dl.cexp
      have d2 : HasDerivAt (fun y => Complex.exp (l.log y)) 1 (φ z) := by
        refine ((hasDerivAt_id (φ z)).sub_const l.z).congr_of_eventuallyEq ?_
        filter_upwards [O.isOpen.mem_nhds hw] with y hy using hlO.2 y hy
      have d3 := d1.unique d2
      rw [hev z hz] at d3
      have h0 : φ z ≠ 0 := by rw [← hev z hz]; exact Complex.exp_ne_zero _
      rw [eq_div_iff h0, mul_comm]; exact d3
    have dt : HasDerivAt coverTurn (Complex.I / (l.log (φ z)) ^ 2) (l.log (φ z)) := by
      have := (hasDerivAt_inv (hlog0 z hz)).const_mul (-Complex.I)
      refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      show -Complex.I / y = -Complex.I * y⁻¹
      rw [div_eq_mul_inv]
    have D : HasDerivAt φ' (Complex.I / (l.log (φ z)) ^ 2 * (1 / φ z * deriv φ z)) z := by
      have := dt.comp z (dl.comp z dφ)
      rw [dl'] at this
      exact this
    have hv : φ' z ≠ 0 := N72_8Fin.Goi.ne0 (hW (hmW hz))
    have e : deriv φ' z = -Complex.I * (φ' z) ^ 2 / φ z * deriv φ z := by
      rw [D.deriv]
      have h0 : φ z ≠ 0 := by rw [← hev z hz]; exact Complex.exp_ne_zero _
      have hI := Complex.I_ne_zero
      have h1 := hlog0 z hz
      simp only [hφ', coverTurn]
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      try ring
    rw [e]
    exact argOf_turnLog (h9.2 z (hsub hz)) (hev z hz) hv
  -- the field
  have hχ : ContinuousOn (fun z => -chi (dual p.K) * α z) (points (win (ball (X.η s₀) ρ'))) := by
    rw [hpts]; exact continuousOn_const.mul hαc
  have hχ' : ContinuousOn (fun z => -chi (dual p.K) * α' z) (points (win (ball (X.η s₀) ρ'))) := by
    rw [hpts]; exact continuousOn_const.mul hα'c
  have hdc : DifferentiableOn ℂ φ (points (win (ball (X.η s₀) ρ'))) := by rw [hpts]; exact hdφ
  have hic : InjOn φ (points (win (ball (X.η s₀) ρ'))) := by rw [hpts]; exact h7.mono hsub
  have hmc : MapsTo φ (points (win (ball (X.η s₀) ρ'))) (points O) := by rw [hpts]; exact hmO
  have hdc' : DifferentiableOn ℂ φ' (points (win (ball (X.η s₀) ρ'))) := by rw [hpts]; exact hd'
  have hic' : InjOn φ' (points (win (ball (X.η s₀) ρ'))) := by rw [hpts]; exact hi'
  have hmc' : MapsTo φ' (points (win (ball (X.η s₀) ρ'))) (points W) := by rw [hpts]; exact hmW
  obtain ⟨g1, g2⟩ := N72_8Fin.Goi.proj_facts hW
  set gI : ℂ → ℝ := fun z => l.insertion p.sourceSeed (φ z) + -chi (dual p.K) * α z with hgI
  have hgc : ContinuousOn gI (points (win (ball (X.η s₀) ρ'))) :=
    ((N28_2Fin.continuousOn_insertion hlO p.sourceSeed).comp hdc.continuousOn hmc).add hχ
  have hA : p.sourceSeed.A = p.circular.strength p.K := by
    have h0 : 0 < p.K := by linarith [hp.1]
    have hsq : 0 < Real.sqrt p.K := Real.sqrt_pos.2 h0
    have hr' : p.sourceSeed.r = (p.c + 2) * (π / Real.sqrt p.K) := by
      have e : p.sourceSeed.r = p.r := N72_0Fin.seed_r hp
      have hl : 0 < lam p.K := div_pos Real.pi_pos hsq
      rw [e]
      show p.r = (p.r / lam p.K - 2 + 2) * lam p.K
      field_simp
      ring
    have hσ : p.sourceSeed.σ = -chi p.K := N72_4Fin.chi_neg h0
    have hstr : p.circular.strength p.K = chi p.K + (2 + p.c) / (2 * Real.sqrt p.K) := by
      unfold CircleWord.strength
      rw [N72_4Fin.circular_total]
    rw [hstr]
    show p.sourceSeed.r / fullTurn - p.sourceSeed.σ = _
    rw [hr', hσ]
    unfold fullTurn
    have := Real.pi_ne_zero
    field_simp
    ring
  have key : coordField (win (ball (X.η s₀) ρ')) φ' α' (chi (dual p.K)) (N72_8Fin.Goi.plane p x W) =
      shift (coordField (win (ball (X.η s₀) ρ')) φ α (chi (dual p.K)) (l.field O p.sourceSeed (-x.2))) (π * chi (dual p.K)) := by
    have e1 : coordField (win (ball (X.η s₀) ρ')) φ α (chi (dual p.K)) (l.field O p.sourceSeed (-x.2)) =
        pullAdd (win (ball (X.η s₀) ρ')) φ gI (-x.2) :=
      N27_5FinHR.field_pull hOU hlO p.sourceSeed hdc hic hmc hχ (-x.2)
    have e2 : coordField (win (ball (X.η s₀) ρ')) φ' α' (chi (dual p.K)) (N72_8Fin.Goi.plane p x W) =
        pullAdd (win (ball (X.η s₀) ρ')) φ (fun z => gI z - -(π * chi (dual p.K))) (-x.2) := by
      show pullAdd _ φ' (fun z => -chi (dual p.K) * α' z) (pullAdd W (localCoord coneProjection) (N72_8Fin.Goi.corr p) (-x.2)) = _
      rw [N4_6FieldCompose.pullAdd_comp g1 hWi g2 ((N72_8Fin.Goi.corr_cont (p := p)).mono hW) hdc' hic' hmc' hχ']
      refine N21_2Fin.pullAdd_congr_window _ (fun z hz => hee z (hpts ▸ hz)) fun z hz => ?_
      have hz' : z ∈ ball (X.η s₀) ρ' := hpts ▸ hz
      have hw : coverTurn (φ' z) = l.log (φ z) := turn_turn (hlog0 z hz')
      have hP : period (dual p.K) / 2 = π * chi (dual p.K) := by unfold period; ring
      have hb : p.sourceSeed.b = -p.b := rfl
      show N72_8Fin.Goi.corr p (φ' z) + -chi (dual p.K) * α' z = gI z - -(π * chi (dual p.K))
      simp only [N72_8Fin.Goi.corr, hgI, hα', Sheet.insertion, hw, hP, hA, hb]
      ring
    have e3 : shift (-x.2 : DiskField) 0 = -x.2 :=
      N21_2Fin.fld_ext fun ψ => by rw [N21_2Fin.shift_apply, zero_mul, add_zero]
    rw [e1, e2]
    conv_lhs => rw [← e3]
    rw [N21_2Fin.pullAdd_shift hdc hic (hmc.mono_right hOU) hgc 0 (-(π * chi (dual p.K))) (fun _ _ => rfl) (-x.2),
      zero_sub, neg_neg]
  have hfld : restrictField (win (ball (X.η s₀) ρ')) h' =
      shift (coordField (win (ball (X.η s₀) ρ')) φ' α' (chi (dual p.K)) (N72_8Fin.Goi.plane p x W)) (θ₀ * chi (dual p.K)) := by
    have hup : win (ball (X.η s₀) ρ₀) ≤ hWin := by
      show points (win (ball (X.η s₀) ρ₀)) ⊆ points hWin
      rw [hpts0]; exact h5
    have hc0 : restrictField (win (ball (X.η s₀) ρ')) (coordField (win (ball (X.η s₀) ρ₀)) φ α (chi (dual p.K)) (l.field O p.sourceSeed (-x.2))) =
        coordField (win (ball (X.η s₀) ρ')) φ α (chi (dual p.K)) (l.field O p.sourceSeed (-x.2)) :=
      N21_2.restrictField_pullAdd hle (by rw [hpts0]; exact h6) (by rw [hpts0]; exact h7) (by rw [hpts0]; exact h8)
        (by rw [hpts0]; exact continuousOn_const.mul h9.1) _
    rw [key, ← N21_2.restrictField_trans hle hup h', h10, N29_12Fin.restrict_shift hle, hc0, N21_2Fin.shift_shift]
    congr 1
    show -(-(θ₀ + π) * p.sourceSeed.σ - ((0 : ℤ) : ℝ) * p.sourceSeed.r) = π * chi (dual p.K) + θ₀ * chi (dual p.K)
    rw [show p.sourceSeed.σ = chi (dual p.K) from rfl, Int.cast_zero]
    ring
  -- the germ
  have hgerm : Germ (fun u => coverTurn (ℓ.pos u)) (fun r => φ' (X.η r.toNNReal)) s s₀ := by
    obtain ⟨ε, hε, σ, f0, f1, f2, f3⟩ := h11
    set ε' := min ε (δ / 2) with hε'
    have hε0 : 0 < ε' := lt_min hε (half_pos hδ)
    have hI : Icc (s - ε') (s + ε') ⊆ Icc (s - ε) (s + ε) :=
      Icc_subset_Icc (by linarith [min_le_left ε (δ / 2)]) (by linarith [min_le_left ε (δ / 2)])
    refine ⟨ε', hε0, σ, f0, f1.mono hI, f2.mono hI, fun r hr => ?_⟩
    have hrb : r ∈ ball s δ := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hr.1, min_le_right ε (δ / 2)], by linarith [hr.2, min_le_right ε (δ / 2)]⟩
    show coverTurn (l.log (φ (X.η (σ r).toNNReal))) = coverTurn (ℓ.pos r)
    rw [f3 r (hI hr), hmk r hrb]
  refine ⟨v, X, h', φ', α', s₀, ρ', h1, h2, h3, hρ0, hsub.trans h5, hd', hi', hmW, hlift, ?_, hgerm⟩
  rw [hfld]
  congr 1
  ring

/-! ### Arcs of the source line -/

open IGBlueprint.Lib.N57_2Fin (wp wp_ne wp_inj wp_cont wp_zero)
open IGBlueprint.Lib.N72_0Fin.Loc (Lin)
open IGBlueprint.Lib.N72_8Fin (rayArc arcFun arc_cont)

/-- A simple curve with the germ of a led passage rides, on any window. (ADAPTED COPY of `Rra.rides_of_led`.) -/
theorem rides_of_led' {O : Window} {g : Fld O} {a : Passage} {A : Curve} {θ t s : ℝ} (hO : points O ⊆ H) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hθ : a.offset = -θ * chi k) (hA : Germ (fun r => value (A.run r)) a.pos t s) (H : Led C k g a s) : N72_8Fin.Goi.Rides C k θ g A t := by
  obtain ⟨v, X, h', φ, α, s₀, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := H
  obtain ⟨ε₁, hε₁, σ, e1, e2, e3, e4⟩ := N29_11Fin.Germ.symm (Germ.trans hA h11)
  have hs₀ : (s₀ : ℝ).toNNReal = s₀ := Real.toNNReal_coe
  have hηc : Continuous fun s : ℝ => X.η s.toNNReal := h1.reg.cont.comp continuous_real_toNNReal
  have k1 : ∀ᶠ r : ℝ in 𝓝 (s₀ : ℝ), 0 < r ∧ ENNReal.ofReal r < X.life ∧ X.η r.toNNReal ∈ ball (X.η s₀) ρ ∧ σ r ∈ Ioo (0 : ℝ) 1 := by
    refine (lt_mem_nhds (NNReal.coe_pos.2 h2)).and (((ENNReal.continuous_ofReal.tendsto (s₀ : ℝ)).eventually (Iio_mem_nhds ?_)).and
      ((hηc.continuousAt.eventually ?_).and ((e2.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).eventually ?_)))
    · rw [ENNReal.ofReal_coe_nnreal]; exact h3
    · show ∀ᶠ y in 𝓝 (X.η (s₀ : ℝ).toNNReal), y ∈ ball (X.η s₀) ρ
      rw [hs₀]; exact ball_mem_nhds _ h4
    · rw [e1]; exact Ioo_mem_nhds ht.1 ht.2
  obtain ⟨δ, hδ, k2⟩ := Metric.eventually_nhds_iff_ball.1 k1
  set ε := min ε₁ (δ / 2) with hε
  have hε0 : 0 < ε := lt_min hε₁ (half_pos hδ)
  have hI : Icc ((s₀ : ℝ) - ε) (s₀ + ε) ⊆ Icc ((s₀ : ℝ) - ε₁) (s₀ + ε₁) :=
    Icc_subset_Icc (by linarith [min_le_left ε₁ (δ / 2)]) (by linarith [min_le_left ε₁ (δ / 2)])
  have k3 : ∀ r ∈ Icc ((s₀ : ℝ) - ε) (s₀ + ε), 0 < r ∧ ENNReal.ofReal r < X.life ∧ X.η r.toNNReal ∈ ball (X.η s₀) ρ ∧ σ r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    k2 r (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1, min_le_right ε₁ (δ / 2)], by linarith [hr.2, min_le_right ε₁ (δ / 2)]⟩)
  refine ⟨v, X, h', φ, α, s₀, ρ, ε, σ,
    { ready := h1.ready, reg := h1.reg, rad := h4, eps := hε0, low := by linarith [(k3 _ ⟨le_rfl, by linarith⟩).1], high := (k3 _ ⟨by linarith, le_rfl⟩).2.1
      good := ?_
      up := by rw [hs₀]; exact h5
      diff := by rw [hs₀]; exact h6
      inj := by rw [hs₀]; exact h7
      maps := by rw [hs₀]; exact h8
      lift := by rw [hs₀]; exact h9
      fld := by rw [hs₀, h10, hθ]; congr 1; ring
      cont := e2.mono hI
      mono := e3.mono hI
      mem := fun r hr => (k3 r hr).2.2.2
      at_ := e1
      run := fun r hr => ⟨by rw [hs₀]; exact (k3 r hr).2.2.1, N72_8Fin.Rra.eq_pt_of_value (hO (h8 (k3 r hr).2.2.1)) (e4 r (hI hr))⟩ }⟩
  filter_upwards [h1.ae] with r hr hr'
  obtain ⟨a1, a2, -, -⟩ := k3 r (Ioo_subset_Icc_self hr')
  exact hr (Real.toNNReal_pos.2 a1) a2

theorem wp_turn {v : ℂ} (hv : v ≠ 0) : wp (-Complex.I * v) = pt (coverTurn v) := by
  unfold N57_2Fin.wp
  rw [N33_1Fin.exchange_pt (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hv)]
  congr 1
  have hI := Complex.I_ne_zero
  unfold coverTurn; field_simp
  rw [Complex.I_sq, neg_neg]

variable {T S : ℝ} {ℓ : ℝ → ℂ}

theorem log_le {S t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : S + Real.log t ≤ S := by
  simpa using Real.log_nonpos ht.1 ht.2

theorem arc_inj (h : Lin ℓ T) (hST : S ≤ T) : InjOn (arcFun ℓ S) (Icc 0 1) := by
  intro a ha b hb e
  simp only [N72_8Fin.arcFun] at e
  split_ifs at e with h1 h2 h2
  · exact (le_antisymm h1 ha.1).trans (le_antisymm h2 hb.1).symm
  · exact absurd e.symm (wp_ne _)
  · exact absurd e (wp_ne _)
  · have e1 := h.inj ((log_le ha).trans hST) ((log_le hb).trans hST) (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (wp_inj e))
    exact Real.log_injOn_pos (not_le.1 h1) (not_le.1 h2) (add_left_cancel e1)

theorem arc_at {t : ℝ} (ht : t ≤ S) : Real.exp (t - S) ∈ Ioc (0 : ℝ) 1 ∧ arcFun ℓ S (Real.exp (t - S)) = wp (-Complex.I * ℓ t) := by
  refine ⟨⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
  unfold N72_8Fin.arcFun
  rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, show S + (t - S) = t by ring]

theorem arc_facts (h : Lin ℓ T) (hST : S ≤ T) :
    (rayArc ℓ S).Simple ∧ (rayArc ℓ S).start = pt 0 ∧ (rayArc ℓ S).finish = wp (-Complex.I * ℓ S) ∧
      (∀ t ≤ S, wp (-Complex.I * ℓ t) ∈ (rayArc ℓ S).trace) ∧
      (∀ P ∈ (rayArc ℓ S).trace, P = pt 0 ∨ ∃ t ≤ S, P = wp (-Complex.I * ℓ t)) := by
  have hFc := arc_cont h hST
  have htr : (rayArc ℓ S).trace = arcFun ℓ S '' Icc 0 1 := by
    unfold N72_8Fin.rayArc; rw [N5_2.trace_ofFun hFc]
  refine ⟨N11_3Fin.simple_ofFun hFc (arc_inj h hST), ?_, ?_, fun t ht => ?_, fun P hP => ?_⟩
  · unfold N72_8Fin.rayArc; rw [N4_3Rep.start_ofFun hFc]; exact ite_eq_left le_rfl
  · unfold N72_8Fin.rayArc
    rw [N37_4Fin.finish_ofFun hFc]; unfold N72_8Fin.arcFun; rw [ite_eq_right (by norm_num), Real.log_one, add_zero]
  · rw [htr]
    exact ⟨_, Ioc_subset_Icc_self (arc_at (ℓ := ℓ) ht).1, (arc_at ht).2⟩
  · rw [htr] at hP
    obtain ⟨u, hu, rfl⟩ := hP
    unfold N72_8Fin.arcFun
    split_ifs with h1
    · exact Or.inl rfl
    · exact Or.inr ⟨_, log_le hu, rfl⟩

/-- An arc of a line whose points lie on a simple curve from the source is an initial piece of that curve. -/
theorem arc_of_trace (h : Lin ℓ T) (hST : S ≤ T) (_hne : ℓ S ≠ 0) {X : Curve} (hX : X.Simple) (hs : X.start = pt 0)
    (hf : X.finish ≠ wp (-Complex.I * ℓ S)) (hsub : ∀ t ≤ S, wp (-Complex.I * ℓ t) ∈ X.trace) :
    ∃ v ∈ Ioo (0 : ℝ) 1, X.part 0 v = rayArc ℓ S ∧ X.run v = wp (-Complex.I * ℓ S) := by
  obtain ⟨hdS, hd0, hd1, -, htr⟩ := arc_facts h hST
  have hdt : (rayArc ℓ S).trace ⊆ X.trace := fun P hP => by
    rcases htr P hP with rfl | ⟨t, ht, rfl⟩
    · rw [← hs]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact hsub t ht
  obtain ⟨v, hv, ev⟩ : wp (-Complex.I * ℓ S) ∈ X.trace := hsub S le_rfl
  have hv0 : v ≠ 0 := by rintro rfl; exact wp_ne _ (ev.symm.trans hs)
  have hv1 : v ≠ 1 := by rintro rfl; exact hf ev
  exact ⟨v, ⟨hv.1.lt_of_ne hv0.symm, hv.2.lt_of_ne hv1⟩,
    N62_4.ordered_subarc_of_trace hX hdS hdt le_rfl (hv.1.lt_of_ne hv0.symm) hv.2 (hs.trans hd0.symm) (ev.trans hd1.symm), ev⟩

/-- Near each of its times the arc of a line is a reparametrisation of the line. -/
theorem germ_arc (h : Lin ℓ T) (hne : ∀ t ≤ T, ℓ t ≠ 0) {σ v : ℝ} (hσ : σ < T) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hrun : (rayArc ℓ T).run v = wp (-Complex.I * ℓ σ)) :
    Germ (fun r => value ((rayArc ℓ T).run r)) (fun u => coverTurn (ℓ u)) v σ := by
  have hFc := arc_cont h le_rfl
  have hFi := arc_inj (S := T) h le_rfl
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hFc
  have hrunF : ∀ u ∈ Icc (0 : ℝ) 1, (rayArc ℓ T).run (φ u) = arcFun ℓ T u := hφ.run
  have hmono : StrictMonoOn φ (Icc 0 1) := fun a ha b hb hab =>
    (hφ.mono ha hb hab.le).lt_of_ne fun e => hab.ne (hFi ha hb (by rw [← hrunF a ha, ← hrunF b hb, e]))
  set e : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun u => ⟨φ u, hφ.maps u.2⟩ with he
  have hem : StrictMono e := fun a b hab => hmono a.2 b.2 hab
  have hes : Function.Surjective e := fun b => by
    obtain ⟨a, ha, hab⟩ := hφ.surj b.2
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  set o := StrictMono.orderIsoOfSurjective e hem hes with ho
  set ψ : ℝ → ℝ := fun r => (o.symm (projIcc 0 1 zero_le_one r) : ℝ) with hψ
  have hψc : Continuous ψ := continuous_subtype_val.comp (o.symm.continuous.comp continuous_projIcc)
  have hψm : ∀ r ∈ Icc (0 : ℝ) 1, ψ r ∈ Icc (0 : ℝ) 1 := fun r _ => (o.symm _).2
  have hφψ : ∀ r ∈ Icc (0 : ℝ) 1, φ (ψ r) = r := fun r hr => by
    have h1 : e (o.symm (projIcc 0 1 zero_le_one r)) = projIcc 0 1 zero_le_one r := o.apply_symm_apply _
    rw [projIcc_of_mem _ hr] at h1
    have h2 := congrArg Subtype.val h1
    simpa only [he, hψ, projIcc_of_mem zero_le_one hr] using h2
  have hψs : StrictMonoOn ψ (Icc 0 1) := fun a ha b hb hab => by
    have : projIcc (0 : ℝ) 1 zero_le_one a < projIcc 0 1 zero_le_one b := by
      rw [projIcc_of_mem _ ha, projIcc_of_mem _ hb]; exact hab
    exact o.symm.strictMono this
  set ε := min v (1 - v) / 2 with hε
  have hε0 : 0 < ε := half_pos (lt_min hv.1 (by linarith [hv.2]))
  have hJ : ∀ r ∈ Icc (v - ε) (v + ε), r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨by linarith [hr.1, min_le_left v (1 - v), hv.1], by linarith [hr.2, min_le_right v (1 - v), hv.2]⟩
  have hψ0 : ∀ r ∈ Ioo (0 : ℝ) 1, ψ r ∈ Ioo (0 : ℝ) 1 := fun r hr => by
    have h0 := hψm 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hψm 1 ⟨zero_le_one, le_rfl⟩
    exact ⟨h0.1.trans_lt (hψs ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hr) hr.1),
      (hψs (Ioo_subset_Icc_self hr) ⟨zero_le_one, le_rfl⟩ hr.2).trans_le h1.2⟩
  have hu := arc_at (ℓ := ℓ) (S := T) hσ.le
  have huI := Ioc_subset_Icc_self hu.1
  have hψv : ψ v = Real.exp (σ - T) := by
    have h1 : φ (Real.exp (σ - T)) = v :=
      (arc_facts h le_rfl).1 (hφ.maps huI) (Ioo_subset_Icc_self hv) (by rw [hrunF _ huI, hu.2, hrun])
    exact hmono.injOn (hψm v (Ioo_subset_Icc_self hv)) huI (by rw [hφψ v (Ioo_subset_Icc_self hv), h1])
  refine ⟨ε, hε0, fun r => T + Real.log (ψ r), by simp only [hψv, Real.log_exp]; ring, ?_, ?_, fun r hr => ?_⟩
  · exact continuousOn_const.add (hψc.continuousOn.log fun r hr => (hψ0 r (hJ r hr)).1.ne')
  · intro a ha b hb hab
    have := Real.log_lt_log (hψ0 a (hJ a ha)).1 (hψs (Ioo_subset_Icc_self (hJ a ha)) (Ioo_subset_Icc_self (hJ b hb)) hab)
    show T + Real.log (ψ a) < T + Real.log (ψ b)
    linarith
  · have hr' := Ioo_subset_Icc_self (hJ r hr)
    have h0 := (hψ0 r (hJ r hr)).1
    have e1 : (rayArc ℓ T).run r = wp (-Complex.I * ℓ (T + Real.log (ψ r))) := by
      conv_lhs => rw [← hφψ r hr']
      rw [hrunF _ (hψm r hr')]
      unfold N72_8Fin.arcFun
      rw [ite_eq_right (not_le.2 h0)]
    show coverTurn (ℓ (T + Real.log (ψ r))) = value ((rayArc ℓ T).run r)
    rw [e1, wp_turn (hne _ (log_le (hψm r hr')))]
    rfl

/-- In the packed chart an arc of a line is the packed line. -/
theorem arc_packed (h : Lin ℓ T) (hne : ∀ t ≤ T, ℓ t ≠ 0) {L : Passage} (hL : ∀ t ≤ T, L.pos t = ℓ t) :
    (rayArc ℓ T).map ConeProfile.packedLog = L.packedTo T := by
  have hw : ∀ v : ℂ, v ≠ 0 → ConeProfile.packedLog (wp (-Complex.I * v)) = packed v := fun v hv => N72_0Fin.Grm.packed_wp hv
  have hP : ∀ t ∈ Icc (0 : ℝ) 1, ConeProfile.packedLog (arcFun ℓ T t) = if t ≤ 0 then pt (-1) else packed (ℓ (T + Real.log t)) := fun t ht => by
    unfold N72_8Fin.arcFun
    split_ifs with h1
    · exact ite_eq_left rfl
    · exact hw _ (hne _ (log_le ht))
  have hPc : ContinuousOn (fun t => ConeProfile.packedLog (arcFun ℓ T t)) (Icc 0 1) := by
    refine ContinuousOn.congr (N72_0Fin.Grm.clock_cont (T := T) (g := fun t => packed (ℓ t)) ?_ (N72_0Fin.Grm.packed_low h.low)) hP
    exact (OnePoint.continuous_coe.comp N29_5Fin.continuous_pk).comp_continuousOn h.cont
  unfold N72_8Fin.rayArc
  rw [N62_7Fin.map_ofFun (arc_cont h le_rfl) hPc]
  refine N5_2.ofFun_congr fun u hu => ?_
  rw [hP u hu]
  split_ifs with h1
  · rfl
  · rw [hL _ (log_le hu)]

/-- The arc of the source line rides. -/
theorem rid_arc {p : ConeProfile} (hp : p.good) (hk : flowing (dual p.K)) {x : DiskPair} {s : Side}
    (hF : Fine (around dWin 0) (p.sourceRay (s.θ + π) (-x.2)))
    (hL : ∀ (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ), 0 < (ρ : ℝ) → closedBall (ratC q) ρ ⊆ points dWin → (0 : ℂ) ∉ ball (ratC q) ρ →
      ∀ t : ℝ, t ∈ Alive (around dWin 0) (p.sourceRay (s.θ + π) (-x.2)) → (discSheet 0 (ratC q) N).marked dWin (p.sourceRay (s.θ + π) (-x.2)) t 0 →
      (Passage.fromRay dWin 0 (p.sourceRay (s.θ + π) (-x.2)) p.sourceSeed (s.θ + π) 0).pos t ∈ ball (ratC q) ((ρ : ℝ) / 2) →
      Led C (dual p.K) ((discSheet 0 (ratC q) N).field (ballWin (ratC q) ((ρ : ℝ) / 2)) p.sourceSeed (-x.2))
        (Passage.fromRay dWin 0 (p.sourceRay (s.θ + π) (-x.2)) p.sourceSeed (s.θ + π) 0) t)
    {T σ v : ℝ} (hT : T ∈ (p.sourceLine (s.θ + π) x).I) (hσ : σ < T) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hrun : (rayArc (p.sourceLine (s.θ + π) x).pos T).run v = wp (-Complex.I * (p.sourceLine (s.θ + π) x).pos σ)) :
    N72_8Fin.Rid C p x s (rayArc (p.sourceLine (s.θ + π) x).pos T) v := by
  set ℓ := p.sourceLine (s.θ + π) x with hℓ
  obtain ⟨hre, hlin⟩ := source_line hF
  obtain ⟨hlow, hLin⟩ := hlin T hT
  have hne : ∀ t ≤ T, ℓ.pos t ≠ 0 := fun t ht e => by
    have := hre t (hlow ht); rw [← hℓ, e] at this; exact lt_irrefl _ this
  have hσI : σ ∈ ℓ.I := hlow hσ.le
  intro P hP hrP
  have hPe : P = coverTurn (ℓ.pos σ) := by
    have h1 : pt P = pt (coverTurn (ℓ.pos σ)) := by rw [← hrP, hrun, wp_turn (hne σ hσ.le)]
    exact OnePoint.coe_injective h1
  have hσre : (ℓ.pos σ).re < 0 := hre σ hσI
  -- a disc about `P` on which the projection is injective
  have c1 : ContinuousAt coverTurn P := by
    have : P ≠ 0 := N72_8Fin.Goi.ne0 hP
    exact continuousAt_const.div continuousAt_id this
  have hPt : coverTurn P = ℓ.pos σ := by rw [hPe]; exact turn_turn (hne σ hσ.le)
  have hH : ∀ᶠ z in 𝓝 P, z ∈ H := QuantumZipper.isOpen_H.mem_nhds hP
  have e1 : ∀ᶠ z in 𝓝 P, z ∈ H ∧ dist (coverTurn z) (ℓ.pos σ) < 1 :=
    hH.and (by
      have := c1.eventually (ball_mem_nhds (coverTurn P) one_pos)
      rw [hPt] at this; exact this)
  obtain ⟨δ, hδ, e2⟩ := Metric.eventually_nhds_iff_ball.1 e1
  refine ⟨δ, hδ, fun z hz => (e2 z hz).1, fun y hy z hz e => ?_, fun W hW hPW => ?_⟩
  · rw [N72_8Fin.Goi.proj_plane (e2 y hy).1, N72_8Fin.Goi.proj_plane (e2 z hz).1] at e
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have hd : ‖coverTurn y - coverTurn z‖ < 2 := by
      have := dist_triangle_right (coverTurn y) (coverTurn z) (ℓ.pos σ)
      rw [← dist_eq_norm]; linarith [(e2 y hy).2, (e2 z hz).2]
    have hm0 : m = 0 := by
      by_contra hm0
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have h2 : ‖coverTurn y - coverTurn z‖ = |(m : ℝ)| * (2 * π) := by
        rw [hm, add_sub_cancel_left, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      nlinarith [Real.pi_gt_three]
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    have h3 := congrArg coverTurn hm
    rwa [turn_turn (N72_8Fin.Goi.ne0 (e2 y hy).1), turn_turn (N72_8Fin.Goi.ne0 (e2 z hz).1)] at h3
  · have hWH : points W ⊆ H := fun z hz => (e2 z (hW hz)).1
    have hWi : InjOn (localCoord coneProjection) (points W) := fun y hy z hz e => by
      have hy' := e2 y (hW hy)
      have hz' := e2 z (hW hz)
      rw [N72_8Fin.Goi.proj_plane hy'.1, N72_8Fin.Goi.proj_plane hz'.1] at e
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
      have hd : ‖coverTurn y - coverTurn z‖ < 2 := by
        have := dist_triangle_right (coverTurn y) (coverTurn z) (ℓ.pos σ)
        rw [← dist_eq_norm]; linarith [hy'.2, hz'.2]
      have hm0 : m = 0 := by
        by_contra hm0
        have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        have h2 : ‖coverTurn y - coverTurn z‖ = |(m : ℝ)| * (2 * π) := by
          rw [hm, add_sub_cancel_left, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        nlinarith [Real.pi_gt_three]
      rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
      have h3 := congrArg coverTurn hm
      rwa [turn_turn (N72_8Fin.Goi.ne0 hy'.1), turn_turn (N72_8Fin.Goi.ne0 hz'.1)] at h3
    have L := plane_led (s := σ) hp hk hF hL hσI W hWH hWi (hPe ▸ hPW)
    exact rides_of_led' hWH hv rfl (germ_arc hLin hne hσ hv hrun) L

/-! ### The row -/

/-- **P10a.** Each bank begins with the whole of the flow line of its angle from the singular point,
up to the first hit of the circle. -/
theorem p10a_proof (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    ∀ᵐ x ∂p.markedLaw, ∀ s : Side,
      let L := p.sourceLine (s.θ+π) x
      ∀ T ∈ L.I, ∃ t ∈ Ioo (0 : ℝ) 1,
        (((p.banks x) s).part 0 t).map ConeProfile.packedLog = L.packedTo T := by
  have hk := N47_2Fin.dual_flowing hp.1
  obtain ⟨C, hC⟩ := N72_8Fin.exists_rig hk
  have o := N72_8Fin.rest Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1
  have h1 := N72_8Fin.allHeldC Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1 N72_8Fin.ridOfSeen
    (N72_8Fin.Tp.seamStep Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1 o)
    (N72_8Fin.Tp.innerStep Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1 o) N72_8Fin.mirStep' hC hp hr
    (fun _ _ => univ) (fun _ _ _ _ _ => Eventually.of_forall fun _ => mem_univ _)
  have h2 := N72_8Fin.starts Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1
    (N72_8Fin.startStep Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1) hp hr
  have : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩
  have hsrc := ae_all_iff.2 fun s : Side => source_led (C := C) hp hr hC.carrier (s.θ + π)
  filter_upwards [h1, h2, hsrc] with x hZ hSt hS s L T hT
  obtain ⟨hF, hLed⟩ := hS s
  set Z := (p.banks x) s with hZdef
  set ℓ := L.pos with hℓ
  have hheld : N72_8Fin.HeldC C p (fun _ _ => univ) x s Z := hZ s
  obtain ⟨hre, hlin⟩ := source_line hF
  obtain ⟨hlow, hLin⟩ := hlin T hT
  change Iic T ⊆ L.I at hlow
  change Lin ℓ T at hLin
  change ∀ t ∈ L.I, (ℓ t).re < 0 at hre
  have hne : ∀ t ≤ T, ℓ t ≠ 0 := fun t ht e => by
    have := hre t (hlow ht); rw [e] at this; exact lt_irrefl _ this
  have hZs : Z.start = pt 0 := hheld.half.1
  have hZf : ∀ t ≤ T, Z.finish ≠ wp (-Complex.I * ℓ t) := fun t ht e => by
    have h3 : wp 0 = wp (-Complex.I * ℓ t) := by rw [wp_zero, ← e]; exact hheld.half.2.1.symm
    exact mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (hne t ht) (wp_inj h3).symm
  set A : Set ℝ := {S | S ≤ T ∧ ∀ t ≤ S, wp (-Complex.I * ℓ t) ∈ Z.trace} with hA
  have hAne : A.Nonempty := by
    obtain ⟨S, ⟨w, hw, e1⟩, hST⟩ := ((hSt s).and (Iic_mem_atBot T)).exists
    change Z.part 0 w = rayArc ℓ S at e1
    refine ⟨S, hST, fun t ht => ?_⟩
    have h3 := (arc_facts hLin hST).2.2.2.1 t ht
    rw [← e1, N15_1.trace_part Z le_rfl hw.1.le hw.2.le] at h3
    exact image_mono (Icc_subset_Icc le_rfl hw.2.le) h3
  have hAb : BddAbove A := ⟨T, fun S hS => hS.1⟩
  set σ := sSup A with hσdef
  have hσT : σ ≤ T := csSup_le hAne fun S hS => hS.1
  have hbelow : ∀ t < σ, wp (-Complex.I * ℓ t) ∈ Z.trace := fun t ht => by
    obtain ⟨S, hS, htS⟩ := exists_lt_of_lt_csSup hAne ht
    exact hS.2 t htS.le
  have hσA : σ ∈ A := by
    refine ⟨hσT, fun t ht => ?_⟩
    rcases ht.lt_or_eq with h3 | rfl
    · exact hbelow t h3
    have hc : ContinuousWithinAt (fun u => wp (-Complex.I * ℓ u)) (Iio σ) σ :=
      (wp_cont.comp_continuousOn (continuousOn_const.mul hLin.cont) σ hσT).mono fun u hu => (le_of_lt hu).trans hσT
    have h4 : wp (-Complex.I * ℓ σ) ∈ closure Z.trace :=
      hc.mem_closure (by rw [closure_Iio]; exact self_mem_Iic) fun u hu => hbelow u hu
    have hcl : IsClosed Z.trace := (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run Z)).isClosed
    rwa [hcl.closure_eq] at h4
  have hfull : σ = T := by
    by_contra hcon
    have hlt : σ < T := lt_of_le_of_ne hσT hcon
    obtain ⟨v, hv, eZ, eZr⟩ := arc_of_trace hLin hσT (hne σ hσT) hheld.simple hZs (hZf σ hσT) hσA.2
    obtain ⟨hYs, hY0, hY1, hYt, hYtr⟩ := arc_facts hLin (le_refl T)
    set Y := rayArc ℓ T with hY
    have hYf : Y.finish ≠ wp (-Complex.I * ℓ σ) := fun e => by
      rw [hY1] at e
      have := hLin.inj (le_refl T) hσT (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (wp_inj e))
      exact hlt.ne' this
    obtain ⟨v', hv', eY, eYr⟩ := arc_of_trace hLin hσT (hne σ hσT) hYs hY0 hYf fun t ht => hYt t (ht.trans hσT)
    have hPne : ℓ σ ≠ 0 := hne σ hσT
    have hPH : coverTurn (ℓ σ) ∈ H := by
      show 0 < (coverTurn (ℓ σ)).im
      have h3 : (ℓ σ).re < 0 := hre σ (hlow hσT)
      have h4 : (coverTurn (ℓ σ)).im = -(ℓ σ).re / Complex.normSq (ℓ σ) := by
        simp [coverTurn, Complex.div_im, neg_div]
      rw [h4]; exact div_pos (by linarith) (Complex.normSq_pos.2 hPne)
    have hZr : Z.run v = pt (coverTurn (ℓ σ)) := by rw [eZr, wp_turn hPne]
    have hcone : coneProjection (Z.run v) ∈ onSphere dWin := by
      rw [hZr, N72_6Fin.cone_pt (N72_8Fin.Goi.ne0 hPH), turn_turn hPne]
      refine ⟨_, ?_, rfl⟩
      rw [N40_2Rep.points_dWin]
      show _ ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact hre σ (hlow hσT)
    have hRY : N72_8Fin.Rid C p x s Y v' := rid_arc hp hk hF hLed hT hlt hv' eYr
    obtain ⟨a, ha, b, hb, eAB⟩ := N72_8Fin.Rid.goOfRid p hp C hC x x s Z Y hheld.simple hYs dWin rfl v hv v' hv' (eZ.trans eY.symm)
      (by rw [hZr]; exact ⟨_, hPH, rfl⟩) hcone (hheld.inner v hv) hRY
    have hb0 : 0 ≤ b := hv'.1.le.trans hb.1.le
    have hbI : b ∈ unitInterval := ⟨hb0, hb.2⟩
    have hv'I : v' ∈ unitInterval := Ioo_subset_Icc_self hv'
    have hbY : Y.run b ∈ Y.trace := ⟨b, hbI, rfl⟩
    obtain ⟨t, htT, et⟩ : ∃ t ≤ T, Y.run b = wp (-Complex.I * ℓ t) := by
      refine (hYtr _ hbY).resolve_left fun e => ?_
      have := hYs hbI ⟨le_rfl, zero_le_one⟩ (e.trans hY0.symm)
      linarith [hv'.1, hb.1]
    have htσ : σ < t := by
      by_contra h3
      have h4 := (arc_facts hLin hσT).2.2.2.1 t (not_lt.1 h3)
      rw [← eY, N15_1.trace_part Y le_rfl hv'.1.le hv'.2.le, ← et] at h4
      obtain ⟨c, hc, e⟩ := h4
      have := hYs ⟨hc.1, hc.2.trans hv'.2.le⟩ hbI e
      linarith [hc.2, hb.1]
    have htA : t ∈ A := by
      refine ⟨htT, fun u hu => ?_⟩
      obtain ⟨hdS, hd0, hd1, hdt, hdtr⟩ := arc_facts hLin htT
      have hsub : (rayArc ℓ t).trace ⊆ Y.trace := fun P hP => by
        rcases hdtr P hP with rfl | ⟨w, hw, rfl⟩
        · rw [← hY0]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        · exact hYt w (hw.trans htT)
      have e3 : Y.part 0 b = rayArc ℓ t :=
        N62_4.ordered_subarc_of_trace hYs hdS hsub le_rfl (hv'.1.trans hb.1) hb.2 (hY0.trans hd0.symm) (et.trans hd1.symm)
      have h4 := hdt u hu
      rw [← e3, N15_1.trace_part Y le_rfl hb0 hb.2] at h4
      obtain ⟨c, hc, e⟩ := h4
      rw [← e]
      rcases le_total c v' with h5 | h5
      · have h6 : Y.run c ∈ (Z.part 0 v).trace := by
          rw [eZ.trans eY.symm, N15_1.trace_part Y le_rfl hv'.1.le hv'.2.le]
          exact ⟨c, ⟨hc.1, h5⟩, rfl⟩
        rw [N15_1.trace_part Z le_rfl hv.1.le hv.2.le] at h6
        exact image_mono (Icc_subset_Icc le_rfl hv.2.le) h6
      · have h6 : Y.run c ∈ (Z.part v a).trace := by
          rw [eAB, N15_1.trace_part Y hv'.1.le hb.1.le hb.2]
          exact ⟨c, ⟨h5, hc.2⟩, rfl⟩
        rw [N15_1.trace_part Z hv.1.le ha.1.le ha.2] at h6
        exact image_mono (Icc_subset_Icc hv.1.le ha.2) h6
    exact absurd (le_csSup hAb htA) (not_le.2 htσ)
  have hTA : ∀ t ≤ T, wp (-Complex.I * ℓ t) ∈ Z.trace := fun t ht => hσA.2 t (hfull ▸ ht)
  obtain ⟨v, hv, eZ, -⟩ := arc_of_trace hLin le_rfl (hne T le_rfl) hheld.simple hZs (hZf T le_rfl) hTA
  refine ⟨v, hv, ?_⟩
  rw [eZ]
  exact arc_packed hLin hne fun _ _ => rfl

end IGBlueprint.Lib.P10a

/-!
Row P10a: one sentence of IV Theorems 4.1 and 4.6 (arXiv:1302.4738v2) which node 72.1 does not say.
The print says that the two banks of the counterflow line are the flow lines of the field from the
interior point, of angles `π/2` and `-π/2` (the second is the real angle `3π/2`, see node 72.9).

`ConeProfile.Germs`, part of `n72_1`, gives: each bank and the line `sourceLine` of its angle share
SOME initial piece. `p10a` says it for EVERY live time of the line, that is, up to its first hit of
the circle. What the bank does after that hit is `ConeProfile.Graph`, already in `n72_1`.
-/

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- **P10a.** Each bank begins with the whole of the flow line of its angle from the singular point,
up to the first hit of the circle. After that hit the bank is described by `ConeProfile.Graph`, part
of `n72_1`. -/
theorem p10a (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    ∀ᵐ x ∂p.markedLaw, ∀ s : Side,
      let L := p.sourceLine (s.θ+π) x
      ∀ T ∈ L.I, ∃ t ∈ Ioo (0 : ℝ) 1,
        (((p.banks x) s).part 0 t).map ConeProfile.packedLog = L.packedTo T :=
  Lib.P10a.p10a_proof p hp hr

/-- **A member**: the case of IV 4.1 itself at `κ' = 8` (no singularity: `α = β = 0`, so `r = 2πχ`).
The hypotheses of `p10a` hold, the law is a probability law, and both lines have live times, so the
quantifier over `T` is not empty. -/
theorem p10a_member :
    let p := halfPlaneCone 8 0 0
    p.good ∧ p.a₀ ≤ p.r ∧ IsProbabilityMeasure p.markedLaw ∧
      ∀ᵐ x ∂p.markedLaw, ∀ s : Side, (p.sourceLine (s.θ+π) x).I.Nonempty := by
  intro p
  have h0 := Lib.N72_9Fin.Cut.period_pos
  have he : p = Lib.N72_9Fin.Cut.ex (period (dual 8)) := by
    simp [p, halfPlaneCone, Lib.N72_9Fin.Cut.ex]
  have hp : p.good := he ▸ Lib.N72_9Fin.Cut.ex_good h0
  have hr : p.a₀ ≤ p.r := by
    rw [he]
    show period (dual 8)/2 ≤ period (dual 8)
    linarith
  have hc : -2 < p.c := by
    have h1 : 0 < p.r / lam p.K := by
      refine div_pos ?_ (div_pos Real.pi_pos (Real.sqrt_pos.2 ?_))
      · rw [he]; exact h0
      · rw [he]; show (0 : ℝ) < 8; norm_num
    unfold ConeProfile.c
    linarith
  refine ⟨hp, hr, Lib.N72_8Fin.prob hp hc, ?_⟩
  have hF : WalkTests.Full (dual p.K) (fun _ _ => univ) :=
    fun _ _ _ _ _ => Eventually.of_forall fun _ => mem_univ _
  filter_upwards [(n72_1 p hp hr).2.1 _ hF] with x hx s
  obtain ⟨_, _, T, hT, _⟩ := hx.2.1 s
  exact ⟨T, hT⟩

end IGBlueprint.PrintedIV
