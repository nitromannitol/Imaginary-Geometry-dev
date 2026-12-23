import IGBlueprint.Lib.N63_3FinCAgn
import IGBlueprint.Lib.N65_3FinMee

/-!
# Node 63.3: the height gap at a corner, with two boundary values

`shift_arg`: a whole number of turns in the secants of the second passage moves the height gap by as many periods. `flanks_two`, `corner_two`, `cor_two`: the
statements of 65.3 for one boundary value (`flanks_signed`, `corner_gap`), for the value `v₁` along the stem and the value `v₂` along the line. The gap is `v₁ - v₂`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit LogLift)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N28_2Fin (Twin)
open IGBlueprint.Lib.N65_3Fin

theorem turn_secants {I : Set ℝ} {v : ℝ → ℂ} {a : ℝ → ℝ → ℝ} (j : ℤ) (h : liftedSecants I v fun s t => a s t - j * fullTurn) : liftedSecants I v a := by
  refine ⟨(h.1.add (continuousOn_const (c := (j : ℝ) * fullTurn))).congr fun p _ => by simp [Function.uncurry], fun p hp => ?_⟩
  have h1 := N27_3Fin.argOf_add_turn (h.2 p hp) j
  simpa using h1

/-- **Turns of the second passage.** -/
theorem shift_arg {A C : Passage} {k s t D : ℝ} {e : Side} (j : ℤ) (h : A.signed ⟨C.I, C.pos, fun u v => C.arg u v - j * fullTurn, C.offset⟩ k s t e D) :
    A.signed C k s t e (D + j * period k) := by
  obtain ⟨⟨h1, ⟨d, hd, h2, h3, h4, h5⟩, h6⟩, f, hf, hs, m, n, ⟨h7, h8⟩, h9⟩ := h
  refine ⟨⟨h1, ⟨d, hd, h2, h3, h4, ?_⟩, h6⟩, f, hf, hs, m, n + j, ⟨h7, ?_⟩, ?_⟩
  · exact turn_secants j h5
  · filter_upwards [h8] with u hu
    have hu : C.arg u t - j * fullTurn + f.L (C.pos u) (C.pos t) = _ := hu
    show C.arg u t + f.L (C.pos u) (C.pos t) = _
    push_cast; linarith
  · rw [h9]; push_cast; ring

variable {U : Window} {f : ℂ → ℂ} {β : ℂ → ℝ} {x δ η k v₁ v₂ r p : ℝ} {P Q A B : Passage} {σ : Side} {b ω : ℝ → ℝ} {h : Fld U}
  {Ψ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ψ : PlaneField} {St : Curve} {z : ℂ} {e : Side → ℝ}

/-- **The height gap of two flanks.** -/
theorem flanks_two {A C : Passage} {a c : ℝ → ℝ} (hk : flowing k) (hT : Cht U r Ψ L α) (hA : Along U h k r v₂ Ψ α A σ σ.opp a)
    (hC : Along U h k r v₁ Ψ α C σ σ c)
    (hsd : ∀ f : Flattening, f.straight A (a 0) → ∃ ρ ∈ Ioc 0 r, ∀ z ∈ base ρ, 0 ≤ σ.opp.sign * (f.F (Ψ z)).im)
    (hsu : ∀ f : Flattening, f.straight A (a 0) → ∃ ρ ∈ Ioc 0 r, ∀ x ∈ Ioo 0 ρ, 0 < σ.opp.sign * (f.F (Ψ ((σ.sign * x : ℝ) : ℂ))).im) :
    A.signed C k (a 0) (c 0) σ (v₁ - v₂) := by
  have hχ := chi_pos hk
  have h0 : ∀ ς, (0 : ℝ) ∈ seg ς r := fun ς => ⟨by simp, by simpa using hT.pos⟩
  have h0b : (0 : ℂ) ∈ base r := by simpa using real_mem_base (r := r) (x := 0) ⟨by linarith [hT.pos], hT.pos⟩
  have e1 := (hA.mem 0 (h0 _)).2
  have e2 := (hC.mem 0 (h0 _)).2
  have hsA := hA.secant hk hT
  have hsC := hC.secant hk hT
  have s1 : {u | 0 < σ.opp.sign * σ.opp.sign * (u - a 0)} = Ioi (a 0) := by
    ext u; cases σ <;> simp [Side.opp, Side.sign]
  have s2 : {u | 0 < σ.opp.sign * σ.sign * (u - c 0)} = Iio (c 0) := by
    ext u; cases σ <;> simp [Side.opp, Side.sign]
  rw [s1] at hsA
  rw [s2] at hsC
  -- the two constants differ by turns
  obtain ⟨j, hj⟩ : ∃ j : ℤ, turn k σ v₁ C.offset - turn k σ v₂ A.offset = j * fullTurn := by
    obtain ⟨d, hd, -, -, -, hds⟩ := hA.arc
    obtain ⟨d', hd', -, -, -, hds'⟩ := hC.arc
    obtain ⟨u, ⟨x, hx, p1, p2⟩, hu⟩ := ((hsA r hT.pos).and (Ioo_mem_nhdsGT (show a 0 < a 0 + d by linarith))).exists
    obtain ⟨u', ⟨x', hx', q1, q2⟩, hu'⟩ := ((hsC r hT.pos).and (Ioo_mem_nhdsLT (show c 0 - d' < c 0 by linarith))).exists
    rw [min_eq_left hu.1.le, max_eq_right hu.1.le] at p2
    rw [min_eq_right hu'.2.le, max_eq_left hu'.2.le] at q2
    have g1 := side_mem σ.opp hx
    have g2 := side_mem σ hx'
    have a1 : ArgOf (A.arg (a 0) u) (A.pos u - A.pos (a 0)) := hds.2 (a 0, u) ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hu.1], hu.2.le⟩, hu.1⟩
    have a2 : ArgOf (C.arg u' (c 0)) (C.pos (c 0) - C.pos u') := hds'.2 (u', c 0) ⟨⟨hu'.1.le, by linarith [hu'.2]⟩, ⟨by linarith, by linarith⟩, hu'.2⟩
    have b1 := (hT.pair.2 0 h0b _ g1.1 g1.2.symm).1
    have b2 := (hT.pair.2 0 h0b _ g2.1 g2.2.symm).1
    rw [p1, ← e1, Complex.ofReal_zero, p2] at a1
    rw [q1, ← e2, Complex.ofReal_zero, q2] at a2
    rw [sub_zero] at b1 b2
    have c1 := N28_2P2b.argOf_diff' (z := (Ψ ((σ.opp.sign * x : ℝ) : ℂ) - Ψ 0) / ((σ.opp.sign * x : ℝ) : ℂ)) (w := ((σ.opp.sign * x : ℝ) : ℂ))
      (by rw [div_mul_cancel₀ _ g1.2]; exact a1) b1
    have c2 := N28_2P2b.argOf_diff' (z := (Ψ ((σ.sign * x' : ℝ) : ℂ) - Ψ 0) / ((σ.sign * x' : ℝ) : ℂ)) (w := -((σ.sign * x' : ℝ) : ℂ))
      (by rw [mul_neg, div_mul_cancel₀ _ g2.2, neg_sub]; exact a2) b2
    have c3 := N27_3Fin.argOf_mul c1 (N27_3Fin.argOf_of_pos (div_pos hx'.1 hx.1))
    have c4 : ((σ.opp.sign * x : ℝ) : ℂ) * ((x' / x : ℝ) : ℂ) = -((σ.sign * x' : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]
      congr 1
      have := hx.1.ne'
      rw [N63_1Fin.sign_opp]; field_simp
    rw [c4] at c3
    obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff c2 c3
    exact ⟨j, by rw [← hj]; ring⟩
  have hper : period k = fullTurn * chi k := by unfold period fullTurn; ring
  have hv : v₁ - v₂ = C.offset - A.offset + j * period k := by
    unfold turn at hj
    rw [hper, ← mul_assoc, ← hj]; field_simp; ring
  rw [hv]
  refine shift_arg j ?_
  have hCa : (⟨C.I, C.pos, fun u v => C.arg u v - j * fullTurn, C.offset⟩ : Passage).localArc (c 0) := by
    obtain ⟨d, hd, h2, h3, h4, h5⟩ := hC.arc
    exact ⟨d, hd, h2, h3, h4, turn_secants (-j) (by simpa using h5)⟩
  exact corner_signed (k := k) (κ := turn k σ v₂ A.offset) hT.pos hT.cont hT.pair hA.arc hCa (e1.symm.trans e2) (by simpa using e1)
    (fun ε hε => by
      filter_upwards [hsA ε hε, self_mem_nhdsWithin] with u ⟨x, hx, p1, p2⟩ hu
      rw [min_eq_left (le_of_lt hu), max_eq_right (le_of_lt hu)] at p2
      exact ⟨x, hx, p1, p2⟩)
    (fun ε hε => by
      filter_upwards [hsC ε hε, self_mem_nhdsWithin] with u ⟨x, hx, p1, p2⟩ hu
      rw [min_eq_right (le_of_lt hu), max_eq_left (le_of_lt hu)] at p2
      exact ⟨x, hx, p1, show C.arg u (c 0) - j * fullTurn = _ by rw [p2]; linarith⟩) hsd hsu

/-- **The height gap at a corner of the opened slit** is the difference of the two boundary values. -/
theorem corner_two {St : Curve} {e : Side → ℝ} {p : ℝ} (hk : flowing k) (hC : Corner U f β St e p x δ σ.opp r L) (hL : Land U f β x δ)
    (hd : DifferentiableOn ℂ (hf St) H) (hi : InjOn (hf St) H) (hm : MapsTo (hf St) H H) (ha : ContinuousOn St.hydroArg H)
    (hW : N65_3Fin.Wall f P σ x δ b) {c : ℝ → ℝ} (c1 : ContinuousOn c (seg σ r)) (c2 : StrictMonoOn (fun y => σ.opp.sign * c y) (seg σ r))
    (c3 : ∀ y ∈ seg σ r, c y ∈ Q.I ∧ f (opened St e σ.opp (y : ℝ)) = Q.pos (c y))
    (c4 : ∀ y : ℝ, σ.sign * y ∈ Ioo 0 r → 0 < (opened St e σ.opp (y : ℝ)).im) {s' t' : ℝ} (tA : Twin P A (b x) s') (tB : Twin Q B (c 0) t')
    (hA : ∀ᶠ t in 𝓝 s', Banked k h A t) (hB : ∀ᶠ t in 𝓝 t', Banked k h B t)
    (v1 : boundaryValue (coordField hWin (fun z => f (hf St z)) (fun z => β (hf St z) + St.hydroArg z) (chi k) h)
      {y | σ.sign * (y - e σ.opp) ∈ Ioo 0 r} v₁)
    (v2 : boundaryValue (coordField hWin (fun z => f (hf St z)) (fun z => β (hf St z) + St.hydroArg z) (chi k) h)
      {y | σ.opp.sign * (y - e σ.opp) ∈ Ioo 0 r} v₂) :
    P.signed Q k (b x) (c 0) σ (v₁ - v₂) := by
  have hr := hC.cht.pos
  have hδ := hL.pos
  set Ψ : ℂ → ℂ := fun z => f (opened St e σ.opp z) with hΨ
  set α : ℂ → ℝ := fun z => β (opened St e σ.opp z) + St.hydroArg ((e σ.opp : ℂ) + z) with hα
  have hval : ∀ (ς : Side) (v : ℝ), boundaryValue (coordField hWin (fun z => f (hf St z)) (fun z => β (hf St z) + St.hydroArg z) (chi k) h)
      {y | ς.sign * (y - e σ.opp) ∈ Ioo 0 r} v → ∀ y, ς.sign * y ∈ Ioo 0 r → ∀ s > 0, Ioo (y - s) (y + s) ⊆ {x | ς.sign * x ∈ Ioo 0 r} →
      boundaryValue (coordField (hCap s) (fun z => Ψ (y + z)) (fun z => α (y + z)) (chi k) h) (Ioo (-s) s) v := fun ς v hv y _ s hs hI => by
    refine bv_local (hL.diff.comp hd hm) (fun z hz w hw e => hi hz hw (hL.inj (Or.inl (hm hz)) (Or.inl (hm hw)) e)) (hL.maps.comp hm)
      ((hL.lift.1.comp hd.continuousOn hm).add ha) hv (c := e σ.opp + y) (s := s) (fun z hz => ?_) (fun z _ => ?_) (fun z _ => ?_)
    · exact hI ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · simp only [hΨ, opened, Complex.ofReal_add, add_assoc]; rfl
    · simp only [hα, opened, Complex.ofReal_add, add_assoc]; rfl
  -- the wall
  set a : ℝ → ℝ := fun y => b (opened St e σ.opp (y : ℝ)).re with hadef
  have hre : ∀ y ∈ seg σ.opp r, (opened St e σ.opp (y : ℝ)).re ∈ Ioo (x - δ) (x + δ) := fun y hy => by
    have h1 := (hC.near _ (seg_base hy)).2
    rw [hC.real y hy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have ha0 : a 0 = b x := by simp only [hadef]; rw [Complex.ofReal_zero, hC.zero, Complex.ofReal_re]
  have h2 : ContinuousOn (fun y : ℝ => opened St e σ.opp (y : ℝ)) (seg σ.opp r) := hC.cont.comp (by fun_prop) fun y hy => seg_base hy
  obtain ⟨r₁, hr₁, a', a0, hAl⟩ := along_twin (A := A) (Ψ := Ψ) (α := α) (h := h) (k := k) (v := v₂) (σ := σ) (ς := σ.opp) (ω := a) (P := P) (s' := s') hr
    (hW.cont.comp (Complex.continuous_re.comp_continuousOn h2) hre)
    (fun y hy z hz hyz => hW.mono (hre y hy) (hre z hz) (hC.mono hy hz hyz))
    (fun y hy => by
      have := hW.mem _ (hre y hy)
      rw [← hC.real y hy] at this
      exact this)
    (by rw [ha0]; exact tA) hA (hval _ _ v2)
  obtain ⟨r₂, hr₂, c', c0, hCl⟩ := along_twin (A := B) (Ψ := Ψ) (α := α) (h := h) (k := k) (v := v₁) (σ := σ) (ς := σ) (ω := c) (P := Q) (s' := t') hr
    c1 c2 c3 tB hB (hval _ _ v1)
  set r' := min r₁ r₂ with hr'
  have hr'0 : 0 < r' := lt_min hr₁.1 hr₂.1
  have hr'r : r' ≤ r := (min_le_left _ _).trans hr₁.2
  have hC' := hC.small hr'0 hr'r
  -- the sides
  have hside : ∀ F : Flattening, F.straight A (a' 0) → ∃ ρ ∈ Ioc 0 r', ∀ z ∈ base ρ, 0 ≤ σ.opp.sign * (F.F (Ψ z)).im ∧
      (0 < (opened St e σ.opp z).im → 0 < σ.opp.sign * (F.F (Ψ z)).im) := fun F hF => by
    rw [a0] at hF
    obtain ⟨ρ, hρ, h3⟩ := wall_upper hL hW (tA.symm.straight hF)
    obtain ⟨η, hη, h4⟩ := Metric.continuousWithinAt_iff.1 (hC'.cont 0 ⟨by simp, by simpa using hr'0⟩) ρ hρ
    refine ⟨min η r', ⟨lt_min hη hr'0, min_le_right _ _⟩, fun z hz => ?_⟩
    have hz' := base_mono (min_le_right η r') hz
    have h5 := h4 hz' (by simpa using hz.2.trans_le (min_le_left _ _))
    rw [hC.zero, dist_eq_norm] at h5
    have h6 := h3 (opened St e σ.opp z - x) ⟨by simpa using (hC'.near z hz').1, h5⟩
    simpa using h6
  have hs := flanks_two hk hC'.cht (hAl.small (min_le_left _ _)) (hCl.small (min_le_right _ _)) (fun F hF => by
      obtain ⟨ρ, h3, h4⟩ := hside F hF
      exact ⟨ρ, h3, fun z hz => (h4 z hz).1⟩) (fun F hF => by
      obtain ⟨ρ, h3, h4⟩ := hside F hF
      refine ⟨ρ, h3, fun y hy => ?_⟩
      have h5 : ((σ.sign * y : ℝ) : ℂ) ∈ base ρ := seg_base (seg_mk ⟨hy.1.le, hy.2⟩)
      exact (h4 _ h5).2 (c4 _ (by rw [sign_sq']; exact ⟨hy.1, hy.2.trans_le (h3.2.trans hr'r)⟩)))
  rw [a0, c0] at hs
  exact N28_2Fin.signed_tr tA.symm tB.symm hs

/-- **The height gap at the landing of a stem** is the difference of the boundary values on the two sides of the corner. -/
theorem cor_two (hk : flowing k) (S : Slit St z x e p) {T : ℝ → ℂ} (hT : LogLift z St T) (hL : Land ⊤ f β x δ) (hW : N65_3Fin.Wall f P σ x δ b)
    (hη : η ∈ Ioo (0 : ℝ) 1) (o1 : ContinuousOn ω (Icc (1 - η) 1)) (o2 : StrictMonoOn ω (Icc (1 - η) 1))
    (o4 : ∀ t ∈ Icc (1 - η) 1, ω t ∈ Q.I ∧ f (value (St.run t)) = Q.pos (ω t)) {s' t' : ℝ} (tA : Twin P A (b x) s') (tB : Twin Q B (ω 1) t')
    (hA : ∀ᶠ t in 𝓝 s', Banked k ψ A t) (hB : ∀ᶠ t in 𝓝 t', Banked k ψ B t) {ε : ℝ} (hε : 0 < ε)
    (v1 : boundaryValue (coordField hWin (fun z => f (hf St z)) (fun z => β (hf St z) + St.hydroArg z) (chi k) ψ)
      {y | σ.sign * (y - e σ.opp) ∈ Ioo 0 ε} v₁)
    (v2 : boundaryValue (coordField hWin (fun z => f (hf St z)) (fun z => β (hf St z) + St.hydroArg z) (chi k) ψ)
      {y | σ.opp.sign * (y - e σ.opp) ∈ Ioo 0 ε} v₂) : P.signed Q k (b x) (ω 1) σ (v₁ - v₂) := by
  have h11 : (1:ℝ) ∈ Icc (1 - η) 1 := ⟨by linarith [hη.1], le_rfl⟩
  have hNr := N63_6Fin.slit_near S
  have hLf := (N63_6Fin.slit_lift S).1
  have hbij := S.bij
  have hup : MapsTo (hf St) H H := fun w hw => (S.ext_sub_H (hbij.mapsTo hw)).1
  obtain ⟨r₀, hr₀, L, hCr⟩ := corner_cht S hNr hLf hL σ.opp
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := bank_clock S (stem_nc hT) σ.opp
  set D := e σ.opp - p with hD
  have hD0 : σ.sign * D < 0 := by
    have key : ∀ s : Side, s.sign * (e s.opp - p) < 0 := fun s => by
      obtain ⟨h3, h4⟩ := S.mid
      cases s with
      | left => show -1 * (e .right - p) < 0; linarith
      | right => show 1 * (e .left - p) < 0; linarith
    exact key σ
  have hDne : D ≠ 0 := by rintro e; rw [e] at hD0; simp at hD0
  have hDa : |D| = -(σ.sign * D) := by
    rcases N64_4Fin.sign_cases σ with e | e <;> rw [e] at hD0 ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hDp : 0 < |D| := abs_pos.2 hDne
  obtain ⟨ρ, hρ, h5⟩ := Metric.continuousWithinAt_iff.1 (k1 1 ⟨zero_le_one, le_rfl⟩) η hη.1
  set r := min r₀ (min ε (min (|D| / 2) (ρ * |D|))) with hrd
  have hr0 : 0 < r := lt_min hr₀ (lt_min hε (lt_min (by linarith) (mul_pos hρ hDp)))
  have r1 : r ≤ r₀ := min_le_left _ _
  have r2 : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r ≤ |D| / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have r4 : r ≤ ρ * |D| := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let m : ℝ → ℝ := fun y => 1 + y / D
  have hmy : ∀ y ∈ seg σ r, y / D = -(σ.sign * y / |D|) := fun y _ => by
    rw [hDa]
    have : σ.sign * D ≠ 0 := hD0.ne
    have hs : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
    field_simp
  have hmI : ∀ y ∈ seg σ r, m y ∈ Icc (0:ℝ) 1 ∧ dist (m y) 1 < ρ := fun y hy => by
    have h6 : σ.sign * y ∈ Ico 0 r := hy
    have h7 : 0 ≤ σ.sign * y / |D| := div_nonneg h6.1 hDp.le
    have h8 : σ.sign * y / |D| < 1 / 2 := by rw [div_lt_iff₀ hDp]; linarith [h6.2]
    have h9 : σ.sign * y / |D| < ρ := by rw [div_lt_iff₀ hDp]; linarith [h6.2]
    simp only [m, hmy y hy]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hκ : ∀ y ∈ seg σ r, κ (m y) ∈ Icc (1 - η) 1 := fun y hy => by
    obtain ⟨h6, h7⟩ := hmI y hy
    have h8 := h5 h6 h7
    rw [k4, Real.dist_eq, abs_lt] at h8
    exact ⟨by linarith [h8.1], (k3 h6).2⟩
  have hst : ∀ y ∈ seg σ r, St.run (κ (m y)) = pt (opened St e σ.opp (y : ℝ)) := fun y hy => by
    rw [k5 _ (hmI y hy).1, S.f_real]
    unfold opened
    congr 2
    rw [← Complex.ofReal_add]
    congr 1
    have h6 : m y * D = D + y := by simp only [m]; field_simp
    show p + m y * D = _
    rw [h6, hD]; ring
  have h00 : (0:ℝ) ∈ seg σ r := by show σ.sign * 0 ∈ Ico 0 r; rw [mul_zero]; exact ⟨le_rfl, hr0⟩
  have m0 : m 0 = 1 := by simp [m]
  have c3 : ∀ y ∈ seg σ r, (ω ∘ κ ∘ m) y ∈ Q.I ∧ f (opened St e σ.opp (y : ℝ)) = Q.pos ((ω ∘ κ ∘ m) y) := fun y hy => by
    obtain ⟨p1, p2⟩ := o4 _ (hκ y hy)
    refine ⟨p1, ?_⟩
    rw [hst y hy] at p2
    exact p2
  have c4 : ∀ y : ℝ, σ.sign * y ∈ Ioo 0 r → 0 < (opened St e σ.opp (y : ℝ)).im := fun y hy => by
    have hy' : y ∈ seg σ r := Ioo_subset_Ico_self hy
    have h6 : m y < 1 := by
      have : 0 < σ.sign * y / |D| := div_pos hy.1 hDp
      simp only [m, hmy y hy']; linarith
    have h7 : κ (m y) < 1 := k4 ▸ k2 (hmI y hy').1 ⟨zero_le_one, le_rfl⟩ h6
    have h8 := S.run_half ⟨(k3 (hmI y hy').1).1, h7⟩
    rw [hst y hy'] at h8
    obtain ⟨w, hw, e⟩ := h8
    exact N65_3Fin.N65_3Fin_pt e ▸ hw
  have c1 : ContinuousOn (ω ∘ κ ∘ m) (seg σ r) := o1.comp (k1.comp (by fun_prop) fun y hy => (hmI y hy).1) hκ
  have c2 : StrictMonoOn (fun y => σ.opp.sign * (ω ∘ κ ∘ m) y) (seg σ r) := fun y hy z hz hyz => by
    have key : ∀ y ∈ seg σ r, ∀ z ∈ seg σ r, m y < m z → ω (κ (m y)) < ω (κ (m z)) := fun y hy z hz hh =>
      o2 (hκ y hy) (hκ z hz) (k2 (hmI y hy).1 (hmI z hz).1 hh)
    show σ.opp.sign * ω (κ (m y)) < σ.opp.sign * ω (κ (m z))
    clear_value D
    cases hs : σ with
    | left =>
      have h6 : 0 < D := by rw [hs] at hD0; simp only [Side.sign] at hD0; linarith
      have := key y hy z hz (by simp only [m]; linarith [div_lt_div_of_pos_right hyz h6])
      simp only [Side.opp, Side.sign]; linarith
    | right =>
      have h6 : D < 0 := by rw [hs] at hD0; simp only [Side.sign] at hD0; linarith
      have := key z hz y hy (by simp only [m]; linarith [div_lt_div_of_neg_of_lt h6 hyz])
      simp only [Side.opp, Side.sign]; linarith
  have t0 : (ω ∘ κ ∘ m) 0 = ω 1 := by show ω (κ (m 0)) = _; rw [m0, k4]
  have hS := corner_two (P := P) (Q := Q) (b := b) hk (hCr.small hr0 r1) hL hNr.diff hNr.inj hup hLf.1 hW c1 c2 c3 c4 tA (t0.symm ▸ tB) hA hB
    (bv_mono v1 fun y hy => ⟨hy.1, hy.2.trans_le r2⟩) (bv_mono v2 fun y hy => ⟨hy.1, hy.2.trans_le r2⟩)
  rwa [t0] at hS

end IGBlueprint.Lib.N63_3Fin
