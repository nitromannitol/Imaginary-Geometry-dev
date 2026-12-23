import IGBlueprint.Lib.N53_1FinWCht

/-!
# Node 53.1, landing of the arms: a loop does not close along its own incoming arc

`no_merge`: a simple loop of a flow path, with its base point on the boundary of the outside, does not have a common incoming arc at its two
ends. The rule 27.5 says that the heights would agree there, so the two ends have one branch; but the loop turns by one full turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N28_2FinPer (outer)

variable {z : ℝ → ℂ} {ℓ : ℝ × ℝ → ℂ} {a b t v : ℝ} {c : Passage} {N : ℤ}

/-- The common incoming arc carries the branches. -/
theorem branch_in {k : ℝ} {c c' : Passage} {v v' : ℝ} (hk : chi k ≠ 0) (pa : IsPath c) (pb : IsPath c') (hv : v ∈ c.I) (hv' : v' ∈ c'.I)
    (h0 : c.pos v = c'.pos v') (ho : c.offset = c'.offset) (h : c.matchedIn c' k v v') {f : Flattening} (hf : f.straight c v) {m : ℤ}
    (hm : ∀ᶠ q in 𝓝 (v, v), q.1 < q.2 → f.angle c q.1 q.2 = fullTurn * m) :
    ∀ᶠ r in 𝓝[<] v', f.angle c' r v' = fullTurn * m ∧ (f.F (c'.pos r)).im = 0 ∧ (f.F (c'.pos r)).re < 0 := by
  obtain ⟨u, hu, u', hu', h1, h2, h3, h4⟩ := h
  have h3' : c'.sameIn c v' v := ⟨u', hu', u, hu, h2, h1, h3.symm⟩
  obtain ⟨w, hw, ρ, hρ, hF⟩ := N27_5Fin.fol_in pb pa hv' hv h3'
  have hle : 𝓝[<] v' ≤ 𝓝[Icc w v'] v' := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hw]; exact nhdsWithin_mono _ Ico_subset_Icc_self
  have hρt : Tendsto ρ (𝓝[<] v') (𝓝 v) := by
    have := (hF.cont v' ⟨hw.le, le_rfl⟩).mono_left hle
    rwa [hρ] at this
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] v') (𝓝 v') := tendsto_id.mono_left nhdsWithin_le_nhds
  have hT : Tendsto (fun r => ((ρ r, r), (v, v'))) (𝓝[<] v') (𝓝 ((v, v'), (v, v'))) :=
    (hρt.prodMk_nhds hid).prodMk_nhds tendsto_const_nhds
  have e1 := hT.eventually (h4 v ⟨h1.le, le_rfl⟩ v' ⟨h2.le, le_rfl⟩ h0)
  have e2 : Tendsto (fun r => (ρ r, v)) (𝓝[<] v') (𝓝 (v, v)) := hρt.prodMk_nhds tendsto_const_nhds
  obtain ⟨-, f0, M, hM, hmono, him⟩ := hf
  filter_upwards [e1, e2.eventually hm, hρt.eventually_mem hM, Ioo_mem_nhdsLT (max_lt hw h2), hρt.eventually (lt_mem_nhds h1)]
    with r g1 g2 g3 g4 g5
  have hr : r ∈ Icc w v' := ⟨(le_max_left _ _).trans g4.1.le, g4.2.le⟩
  have hlt : ρ r < v := by rw [← hρ]; exact hF.mono hr ⟨hw.le, le_rfl⟩ g4.2
  have hp : c.pos (ρ r) = c'.pos r := hF.pos r hr
  have g6 := g1 ⟨g5.le, hlt.le⟩ ⟨(le_max_right _ _).trans g4.1.le, g4.2.le⟩ ⟨h1.le, le_rfl⟩ ⟨h2.le, le_rfl⟩ hlt g4.2 hp h0
  have g7 : c.arg (ρ r) v = c'.arg r v' := by
    simp only at g6
    rw [ho] at g6
    exact mul_left_cancel₀ hk (add_left_cancel g6)
  refine ⟨?_, ?_, ?_⟩
  · have := g2 hlt
    unfold Flattening.angle at this ⊢
    rw [← g7, ← hp, ← h0]; exact this
  · rw [← hp]; exact him _ g3
  · rw [← hp]
    have := hmono g3 (mem_of_mem_nhds hM) hlt
    simp only [f0] at this
    simpa using this

/-- The branch of the bent arc. -/
theorem bent_arg (e : Side) {p : ℂ} (h : p.im = 0) (h' : p.re < 0) :
    0 ≤ -e.sign * (shr (-e.sign / 2) p).im ∧ (dqs (-e.sign / 2) p 0).arg = Flattening.halfArg e (-shr (-e.sign / 2) p) := by
  have hK : Kn p = -p.re := max_eq_left (by linarith)
  have hK0 : Kn 0 = 0 := by simp [Kn]
  have hp : p = (p.re : ℂ) := Complex.ext (by simp) (by simp [h])
  have hs : shr (-e.sign / 2) p = ((-p.re : ℝ) : ℂ) * -(1 + ((e.sign / 2 : ℝ) : ℂ) * Complex.I) := by
    unfold shr
    rw [hK]; nth_rewrite 1 [hp]; push_cast; ring
  have hd : dqs (-e.sign / 2) p 0 = 1 + ((e.sign / 2 : ℝ) : ℂ) * Complex.I := by
    unfold dqs
    have h1 : (p.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h'.ne
    rw [hK, hK0, zero_sub, zero_sub]; nth_rewrite 2 [hp]
    field_simp
    push_cast; ring
  have hr : 0 < -p.re := by linarith
  refine ⟨?_, ?_⟩
  · rw [hs, Complex.im_ofReal_mul]
    rcases (show e.sign = 1 ∨ e.sign = -1 by cases e <;> simp [Side.sign]) with h1 | h1 <;> rw [h1] <;> simp <;> nlinarith
  · rw [hd, hs, show -(((-p.re : ℝ) : ℂ) * -(1 + ((e.sign / 2 : ℝ) : ℂ) * Complex.I)) = ((-p.re : ℝ) : ℂ) * (1 + ((e.sign / 2 : ℝ) : ℂ) * Complex.I)
      by ring]
    cases e with
    | right =>
      show _ = (_ : ℂ).arg
      rw [Complex.arg_real_mul _ hr]
    | left =>
      show _ = -(star (_ : ℂ)).arg
      have h1 : star (((-p.re : ℝ) : ℂ) * (1 + ((Side.left.sign / 2 : ℝ) : ℂ) * Complex.I)) =
          ((-p.re : ℝ) : ℂ) * star (1 + ((Side.left.sign / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [star_mul, mul_comm]
        congr 1
        exact Complex.conj_ofReal _
      rw [h1, Complex.arg_real_mul _ hr, show star (1 + ((Side.left.sign / 2 : ℝ) : ℂ) * Complex.I) =
        (starRingEnd ℂ) (1 + ((Side.left.sign / 2 : ℝ) : ℂ) * Complex.I) from rfl, Complex.arg_conj, ite_eq_right, neg_neg]
      intro h2
      have h3 := (Complex.arg_eq_pi_iff.1 h2).1
      simp at h3
      linarith

/-- **The loop is not straight with one branch.** -/
theorem loop_turn (hab : a < b) (hz : Continuous z) (he : z a = z b) (hinj : InjOn z (Ico a b)) (hyc : z a ∈ closure (outer (z '' Icc a b)))
    (hℓ : ContinuousOn ℓ (Dom a b)) (heℓ : ∀ q ∈ Dom a b, Complex.exp (ℓ q) = z q.2 - z q.1) {f : Flattening} (hf : PairLift univ f.F f.L)
    (h0 : f.F (Complex.exp (z a)) = 0) {m : ℤ}
    (h1 : ∀ᶠ u in 𝓝[>] a, (f.F (ex z u)).im = 0 ∧ 0 < (f.F (ex z u)).re)
    (h2 : ∀ᶠ u in 𝓝[<] b, (f.F (ex z u)).im = 0 ∧ (f.F (ex z u)).re < 0)
    (hm : ∀ᶠ u in 𝓝[>] a, yarg z ℓ a u + f.L (ex z a) (ex z u) = fullTurn * m)
    (hn : ∀ᶠ u in 𝓝[<] b, yarg z ℓ u b + f.L (ex z u) (ex z b) = fullTurn * m) : False := by
  have hch := chart_of hf h0
  set C := z '' Icc a b with hC
  have hCc : IsClosed C := (isCompact_Icc.image hz).isClosed
  -- the loop is straight near its base point
  obtain ⟨a', ha1, ha2, ha3⟩ := right_run hab h1
  obtain ⟨b', hb1, hb2, hb3⟩ := left_run ha2 h2
  have hmid : z a ∉ z '' Icc a' b' := by
    rintro ⟨r, hr, h⟩
    exact absurd (hinj ⟨by linarith [hr.1], by linarith [hr.2]⟩ ⟨le_rfl, hab⟩ h) (by linarith [hr.1])
  have hO : (z '' Icc a' b')ᶜ ∈ 𝓝 (z a) := (isCompact_Icc.image hz).isClosed.isOpen_compl.mem_nhds hmid
  have hCO : ∀ w ∈ (z '' Icc a' b')ᶜ, w ∈ C → (f.F (Complex.exp w)).im = 0 := by
    rintro _ hw ⟨r, hr, rfl⟩
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, h0]; rfl
    rcases hr.2.eq_or_lt with h' | h'
    · rw [h', ← he, h0]; rfl
    rcases le_or_gt r a' with h3 | h3
    · exact (ha3 r ⟨h, h3⟩).1
    rcases lt_or_ge r b' with h4 | h4
    · exact absurd ⟨r, ⟨h3.le, h4.le⟩, rfl⟩ hw
    · exact (hb3 r ⟨h4, h'⟩).1
  obtain ⟨ρ, hρ, κ, hκ, hκ0, hκ1, hκ2⟩ := exists_inv h0 hO
  have hCκ : ∀ ζ ∈ ball (0 : ℂ) ρ, κ ζ ∈ C → ζ.im = 0 := fun ζ hζ h => by
    have := hCO _ (hκ1 ζ hζ).1 h
    rwa [(hκ1 ζ hζ).2] at this
  obtain ⟨e₀, he₀⟩ := half_ex (F := f.F) hCc hyc hκ hCκ hκ2
  set e := e₀.opp with hed
  have hes : e₀.sign = -e.sign := by cases e₀ <;> simp [hed, Side.opp, Side.sign]
  have hη : |(-e.sign / 2)| ≤ 1 / 2 := by cases e <;> simp [Side.sign, abs_of_pos, abs_div] 
  have hS : ∀ p : ℂ, p.im = 0 → 0 < p.re → shr (-e.sign / 2) p = p ∧ dqs (-e.sign / 2) 0 p = 1 := fun p hp hp' => by
    have h3 : Kn p = 0 := max_eq_right (by linarith)
    have h4 : Kn 0 = 0 := by simp [Kn]
    exact ⟨by unfold shr; rw [h3]; simp, by unfold dqs; rw [h3, h4]; simp⟩
  have h0' : f.F (ex z a) = 0 := h0
  have h0b : f.F (ex z b) = 0 := by show f.F (Complex.exp (z b)) = 0; rw [← he]; exact h0
  have g := loop_gap (e := e) (m := m) (n := m) hab hz.continuousOn he hinj hℓ heℓ (hch.shear hη) ?_ ?_ ?_ ?_ ?_
  · rw [sub_self] at g
    have h3 : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
    rcases h3 with h3 | h3 <;> rw [h3] at g <;> norm_num at g
  · filter_upwards [h1] with r hr
    show (shr _ (f.F (ex z r))).im = 0 ∧ 0 < (shr _ (f.F (ex z r))).re
    rw [(hS _ hr.1 hr.2).1]; exact hr
  · filter_upwards [h2] with r hr using (bent_arg e hr.1 hr.2).1
  · intro ε hε
    -- a point below the bent half-line
    have hc : ContinuousAt κ 0 := hκ.continuousAt (ball_mem_nhds _ hρ)
    obtain ⟨ε', hε', h3⟩ := Metric.eventually_nhds_iff_ball.1 ((hc.eventually_mem (by rw [hκ0]; exact ball_mem_nhds _ hε)).and (ball_mem_nhds (0 : ℂ) hρ))
    have hx : 0 < ε' / 4 := by linarith
    set ζ : ℂ := -((ε' / 4 : ℝ) : ℂ) + ((e.sign / 2 * (ε' / 4) : ℝ) : ℂ) * Complex.I with hζd
    have hζr : ζ.re = -(ε' / 4) := by simp [hζd]
    have hζi : ζ.im = e.sign / 2 * (ε' / 4) := by simp [hζd]
    have hζ : ζ ∈ ball (0 : ℂ) ε' := by
      rw [mem_ball_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im ζ).trans_lt ?_
      rw [hζr, hζi, abs_neg, abs_mul, abs_of_pos hx]
      have : |e.sign / 2| = 1 / 2 := by cases e <;> simp [Side.sign, abs_div]
      rw [this]; linarith
    obtain ⟨h4, h5⟩ := h3 ζ hζ
    refine ⟨κ ζ, h4, he₀ ⟨ζ, ⟨h5, ?_⟩, rfl⟩, ?_⟩
    · rw [hζi, hes]
      have : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
      have h6 : - -e.sign * (e.sign / 2 * (ε' / 4)) = ε' / 8 := by linear_combination (ε' / 8) * this
      rw [h6]; linarith
    · show (shr _ (f.F (Complex.exp (κ ζ)))).im = 0 ∧ (shr _ (f.F (Complex.exp (κ ζ)))).re < 0
      rw [(hκ1 ζ h5).2]
      have h6 : Kn ζ = ε' / 4 := by unfold Kn; rw [hζr, neg_neg]; exact max_eq_left hx.le
      constructor
      · unfold shr; rw [h6]; simp [hζi]; ring
      · unfold shr; rw [h6]; simp [hζr]; exact hε'
  · filter_upwards [hm, h1] with r hr hr1
    show (ℓ (a, r)).im + (expTurn (z a) (z r) + f.L (ex z a) (ex z r) + (dqs _ (f.F (ex z a)) (f.F (ex z r))).arg) = _
    rw [h0', (hS _ hr1.1 hr1.2).2, Complex.arg_one, ← hr]; unfold yarg; ring
  · filter_upwards [hn, h2] with r hr hr1
    show (ℓ (r, b)).im + (expTurn (z r) (z b) + f.L (ex z r) (ex z b) + (dqs _ (f.F (ex z r)) (f.F (ex z b))).arg) =
      Flattening.halfArg e (-shr _ (f.F (ex z r))) + _
    rw [h0b, ← (bent_arg e hr1.1 hr1.2).2, ← hr]; unfold yarg; ring

/-- **No loop closes along its own incoming arc.** -/
theorem no_merge {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
    {φ : ℝ} {w : ℂ} {H : PlaneField} (h1 : ∀ s : Finset Lab, (∀ L ∈ s, L.ok ⊤) → ∃ f δ, Fam hk hG φ H s f δ)
    (h2 : ∀ L : Lab, L.ok ⊤ → ∃ g, Gd hk hG F φ w g ∧ Fits p.q p H L g) (hz : Continuous z)
    (hfl : ∀ t, Fl hk hG F φ w p H z t) (hab : a < b) (he : z a = z b) (hinj : InjOn z (Ico a b))
    (hyc : z a ∈ closure (outer (z '' Icc a b))) : ¬ Co (neg (ex z)) (neg (ex z)) (-a) (-b) := by
  intro hin
  obtain ⟨s, hs, hcov⟩ := exists_labels hz hfl a b
  obtain ⟨f, δ, hF⟩ := h1 s hs
  obtain ⟨ℓ, hℓ, heℓ⟩ := exists_secant hab hz.continuousOn he hinj
  obtain ⟨N, hN⟩ := exists_phase hF hs hab hz hℓ heℓ fun t ht => by
    obtain ⟨L, hL, ho⟩ := hcov t ht
    obtain ⟨g, hg, hfit⟩ := h2 L (hs L hL)
    exact ⟨L, hL, ho, exists_fw hF hL (hs L hL) hg hfit (hfl t) ho⟩
  obtain ⟨L, hL, ho, n, v, hv, hPa⟩ := hN a ⟨le_rfl, hab.le⟩
  obtain ⟨L', hL', ho', n', v', hv', hPb⟩ := hN b ⟨hab.le, le_rfl⟩
  obtain ⟨O, T, hr⟩ := fw_rule hF hL hL' hv hv' he ho (he.symm ▸ ho')
  have pa := fw_isPath hF hL hv
  have pb := fw_isPath hF hL' hv'
  have hsin : (cp p.q φ L n (δ L n)).sameIn (cp p.q φ L' n' (δ L' n')) v v' :=
    (sameIn_iff pa pb hv.fresh.2.1.1 hv'.fresh.2.1.1).2 (((Germ.symm hv.germ).co_neg.trans hin).trans hv'.germ.co_neg)
  have hmi := (hr.1 hsin).1
  obtain ⟨fl, hst⟩ := exists_flat (hfl a).locArc
  have hstc : fl.straight (cp p.q φ L n (δ L n)) v := (Germ.symm hv.germ).straight (f := fl) hst
  obtain ⟨m, hm⟩ := str_const hstc hv.fresh.1
  have h0 : fl.F (Complex.exp (z a)) = 0 := hst.2.1
  have hb := branch_in (chi_pos' hk).ne' pa pb hv.fresh.2.1.1 hv'.fresh.2.1.1 (by
    rw [hv.germ.pos, hv'.germ.pos]; exact congrArg Complex.exp he) rfl hmi hstc hm
  obtain ⟨M, hM, hmono, him⟩ := hst.2.2
  refine loop_turn (m := m - N) hab hz he hinj hyc hℓ heℓ hst.1 h0 ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hM] with r h6 h7
    refine ⟨him r h7, ?_⟩
    have h8 := hmono (mem_of_mem_nhds hM) h7 h6
    have h9 : (fl.F (ex z a)).re = 0 := by show (fl.F (Complex.exp (z a))).re = 0; rw [h0]; rfl
    exact h9 ▸ h8
  · filter_upwards [hPb.left le_rfl hab hb] with r ⟨r', q1, q2, q3, q4⟩
    rw [← q3]; exact q1.2
  · have hm' : ∀ᶠ r in 𝓝[>] v, fl.angle (cp p.q φ L n (δ L n)) v r = fullTurn * m := by
      have h3 : Tendsto (fun r : ℝ => (v, r)) (𝓝[>] v) (𝓝 (v, v)) :=
        ((continuous_const.prodMk continuous_id).tendsto v).mono_left nhdsWithin_le_nhds
      filter_upwards [h3.eventually hm, self_mem_nhdsWithin] with r h4 h5 using h4 h5
    filter_upwards [hPa.right le_rfl hab hm'] with r ⟨r', q1, q2, q3, q4⟩
    unfold Flattening.angle at q1
    rw [q2, q3, q4] at q1
    push_cast; linarith
  · filter_upwards [hPb.left le_rfl hab hb] with r ⟨r', q1, q2, q3, q4⟩
    have q5 := q1.1
    unfold Flattening.angle at q5
    rw [q2, q3, q4] at q5
    push_cast; linarith

end IGBlueprint.Lib.N53_1Fin
