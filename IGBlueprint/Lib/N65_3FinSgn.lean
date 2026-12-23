import IGBlueprint.Lib.N65_3FinStm
import IGBlueprint.Lib.N63_6FinTpj

/-!
# Node 65.3: the height gap at a corner of the opened slit

`corner_gap`: the wall `P` runs along the reals near the landing point, the passage `Q` comes along the stem. If the field in the opened slit has
one boundary value on the two sides of the corner, then `P` and `Q` meet with the height gap zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N28_2Fin (Twin push_small)

variable {U : Window} {f : ℂ → ℂ} {β : ℂ → ℝ} {x δ k v r : ℝ} {P Q A B : Passage} {σ ς : Side} {b : ℝ → ℝ} {h : Fld U}
  {Ψ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ}

/-- **A boundary value passes to a half disc at any real point.** -/
theorem bv_local {Φ Φ' : ℂ → ℂ} {a a' : ℂ → ℝ} {χ : ℝ} (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) (hm : MapsTo Φ H (points U))
    (ha : ContinuousOn a H) {J : Set ℝ} (hb : boundaryValue (coordField hWin Φ a χ h) J v) {c s : ℝ} (hJ : Ioo (c - s) (c + s) ⊆ J)
    (h1 : ∀ z ∈ halfDisk s, Φ' z = Φ (c + z)) (h2 : ∀ z ∈ halfDisk s, a' z = a (c + z)) :
    boundaryValue (coordField (hCap s) Φ' a' χ h) (Ioo (-s) s) v := by
  have hup : MapsTo (fun w : ℂ => w + (c : ℂ)) (points hWin) (points hWin) := fun z hz => by
    have : 0 < z.im := hz
    show 0 < (z + (c : ℂ)).im
    simpa using this
  have hsub : hCap s ≤ hWin := fun z hz => by
    have : z ∈ points (hCap s) := hz
    rw [cap_pts] at this; exact this.1
  have hsub' : points (hCap s) ⊆ points hWin := fun z hz => hsub hz
  have b1 := N63_6Fin.bv_move (P := c) (J := Ioo (-s) s) (fun y hy => hJ ⟨by linarith [hy.1], by linarith [hy.2]⟩) hb
  have b2 := bv_restrict hsub (q := 0) (ε := s) (by rw [cap_pts, halfDisk, inter_comm, Complex.ofReal_zero]) b1 (Subset.refl _)
    (fun y hy => by simpa using hy)
  have e1 : moveField hWin (c : ℂ) 0 (coordField hWin Φ a χ h) =
      coordField hWin (fun w => w + (c : ℂ)) (fun _ => 0) χ (coordField hWin Φ a χ h) := by
    unfold moveField coordField; congr 1; funext z; ring
  rw [e1, N14_1.coordField_comp_on (j := fun w => Φ (w + c)) (c := fun w => a (w + c)) χ hd hi hm ha (by fun_prop)
    (fun z _ w _ h => add_right_cancel h) hup continuousOn_const (fun _ _ => rfl) (fun _ _ => add_zero _)] at b2
  unfold coordField at b2
  have g1 : DifferentiableOn ℂ (fun w => Φ (w + c)) (points hWin) := hd.comp (by fun_prop) hup
  have g2 : InjOn (fun w => Φ (w + c)) (points hWin) := fun z hz w hw e => add_right_cancel (hi (hup hz) (hup hw) e)
  have g3 : MapsTo (fun w => Φ (w + c)) (points hWin) (points U) := fun z hz => hm (hup hz)
  have g4 : ContinuousOn (fun w => a (w + c)) (points hWin) := ha.comp (by fun_prop) hup
  have g5 : ContinuousOn (fun z => -χ * (fun w => a (w + c)) z) (points hWin) := continuousOn_const.mul g4
  rw [N21_2.restrictField_pullAdd hsub g1 g2 g3 g5] at b2
  have e2 : pullAdd (hCap s) (fun w => Φ (w + c)) (fun z => -χ * a (z + c)) h = coordField (hCap s) Φ' a' χ h := by
    refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) h
    · rw [cap_pts] at hz; show Φ (z + c) = _; rw [h1 z hz, add_comm]
    · rw [cap_pts] at hz; show -χ * a (z + c) = -χ * a' z; rw [h2 z hz, add_comm]
  rwa [e2] at b2

/-- **A twin of a passage runs along the same side.** -/
theorem along_twin {ω : ℝ → ℝ} (h0 : 0 < r) (hc : ContinuousOn ω (seg ς r)) (hm : StrictMonoOn (fun y => σ.opp.sign * ω y) (seg ς r))
    (hP : ∀ y ∈ seg ς r, ω y ∈ P.I ∧ Ψ (y : ℝ) = P.pos (ω y)) {s' : ℝ} (tw : Twin P A (ω 0) s') (hB : ∀ᶠ t in 𝓝 s', Banked k h A t)
    (hv : ∀ y, ς.sign * y ∈ Ioo 0 r → ∀ s > 0, Ioo (y - s) (y + s) ⊆ {x | ς.sign * x ∈ Ioo 0 r} →
      boundaryValue (coordField (hCap s) (fun z => Ψ (y + z)) (fun z => α (y + z)) (chi k) h) (Ioo (-s) s) v) :
    ∃ r' ∈ Ioc 0 r, ∃ ω' : ℝ → ℝ, ω' 0 = s' ∧ Along U h k r' v Ψ α A σ ς ω' := by
  obtain ⟨ε, hε, τ, t0, t1, t2, t3, t4, t5, -⟩ := push_small tw.fwd univ_mem hB
  have h00 : (0 : ℝ) ∈ seg ς r := ⟨by simp, by simpa using h0⟩
  obtain ⟨r', hr', hr1, hr2⟩ : ∃ r' > 0, r' ≤ r ∧ ∀ y ∈ seg ς r', ω y ∈ Icc (ω 0 - ε) (ω 0 + ε) := by
    have h1 := (hc 0 h00).preimage_mem_nhdsWithin (Icc_mem_nhds (by linarith : ω 0 - ε < ω 0) (by linarith : ω 0 < ω 0 + ε))
    obtain ⟨e, he, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min e r, lt_min he h0, min_le_right _ _, fun y hy => h2 ⟨?_, hy.1, hy.2.trans_le (min_le_right _ _)⟩⟩
    have a1 : ς.sign * y ∈ Ico 0 (min e r) := hy
    rw [mem_ball, Real.dist_eq, sub_zero]
    have : |y| = ς.sign * y := by
      rcases le_or_gt 0 y with h0 | h0 <;> cases ς <;> simp only [Side.sign] at a1 ⊢ <;> first
        | (rw [abs_of_nonneg h0]; linarith [a1.1]) | (rw [abs_of_neg h0]; linarith [a1.1])
    rw [this]; exact a1.2.trans_le (min_le_left _ _)
  have hs : seg ς r' ⊆ seg ς r := fun y hy => ⟨hy.1, hy.2.trans_le hr1⟩
  refine ⟨r', ⟨hr', hr1⟩, τ ∘ ω, t0, ?_, t3.comp (hc.mono hs) hr2, fun y hy z hz hyz => ?_, fun y hy => ⟨(t2 (hr2 y hy)).1, ?_⟩,
    fun y hy => (t2 (hr2 y ⟨hy.1.le, hy.2⟩)).2, fun y hy s hs' hI => hv y ⟨hy.1, hy.2.trans_le hr1⟩ s hs' fun z hz => ?_⟩
  · show A.localArc (τ (ω 0)); rw [t0]; exact tw.pb.arc _ tw.hb
  · have h1 := hm (hs hy) (hs hz) hyz
    show σ.opp.sign * τ (ω y) < σ.opp.sign * τ (ω z)
    cases σ <;> simp only [Side.opp, Side.sign] at h1 ⊢
    · have := t4 (hr2 y hy) (hr2 z hz) (by linarith); linarith
    · have := t4 (hr2 z hz) (hr2 y hy) (by linarith); linarith
  · rw [(hP y (hs hy)).2]; exact (t5 _ (hr2 y hy)).symm
  · exact ⟨(hI hz).1, (hI hz).2.trans_le hr1⟩

theorem Corner.small {St : Curve} {e : Side → ℝ} {p r' : ℝ} (hC : Corner U f β St e p x δ ς r L) (h0 : 0 < r') (hr : r' ≤ r) :
    Corner U f β St e p x δ ς r' L := by
  have h1 : seg ς r' ⊆ seg ς r := fun y hy => ⟨hy.1, hy.2.trans_le hr⟩
  exact ⟨hC.cht.mono h0 hr, hC.cont.mono (base_mono hr), hC.zero, fun z hz => hC.near z (base_mono hr hz), fun y hy => hC.real y (h1 hy),
    hC.mono.mono h1, fun y hy => hC.stem y ⟨hy.1, hy.2.trans_le hr⟩⟩

/-- **The height gap at a corner of the opened slit is zero**, if the field has one boundary value `v` on its two sides. -/
theorem corner_gap {St : Curve} {e : Side → ℝ} {p : ℝ} (hk : flowing k) (hC : Corner U f β St e p x δ σ.opp r L) (hL : Land U f β x δ)
    (hd : DifferentiableOn ℂ (hf St) H) (hi : InjOn (hf St) H) (hm : MapsTo (hf St) H H) (ha : ContinuousOn St.hydroArg H)
    (hW : Wall f P σ x δ b) {c : ℝ → ℝ} (c1 : ContinuousOn c (seg σ r)) (c2 : StrictMonoOn (fun y => σ.opp.sign * c y) (seg σ r))
    (c3 : ∀ y ∈ seg σ r, c y ∈ Q.I ∧ f (opened St e σ.opp (y : ℝ)) = Q.pos (c y))
    (c4 : ∀ y : ℝ, σ.sign * y ∈ Ioo 0 r → 0 < (opened St e σ.opp (y : ℝ)).im) {s' t' : ℝ} (tA : Twin P A (b x) s') (tB : Twin Q B (c 0) t')
    (hA : ∀ᶠ t in 𝓝 s', Banked k h A t) (hB : ∀ᶠ t in 𝓝 t', Banked k h B t) (ho : Q.offset = P.offset)
    (v1 : boundaryValue (coordField hWin (fun z => f (hf St z)) (fun z => β (hf St z) + St.hydroArg z) (chi k) h)
      {y | σ.sign * (y - e σ.opp) ∈ Ioo 0 r} v)
    (v2 : boundaryValue (coordField hWin (fun z => f (hf St z)) (fun z => β (hf St z) + St.hydroArg z) (chi k) h)
      {y | σ.opp.sign * (y - e σ.opp) ∈ Ioo 0 r} v) :
    P.signed Q k (b x) (c 0) σ 0 := by
  have hr := hC.cht.pos
  have hδ := hL.pos
  set Ψ : ℂ → ℂ := fun z => f (opened St e σ.opp z) with hΨ
  set α : ℂ → ℝ := fun z => β (opened St e σ.opp z) + St.hydroArg ((e σ.opp : ℂ) + z) with hα
  have hval : ∀ ς : Side, boundaryValue (coordField hWin (fun z => f (hf St z)) (fun z => β (hf St z) + St.hydroArg z) (chi k) h)
      {y | ς.sign * (y - e σ.opp) ∈ Ioo 0 r} v → ∀ y, ς.sign * y ∈ Ioo 0 r → ∀ s > 0, Ioo (y - s) (y + s) ⊆ {x | ς.sign * x ∈ Ioo 0 r} →
      boundaryValue (coordField (hCap s) (fun z => Ψ (y + z)) (fun z => α (y + z)) (chi k) h) (Ioo (-s) s) v := fun ς hv y _ s hs hI => by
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
  obtain ⟨r₁, hr₁, a', a0, hAl⟩ := along_twin (A := A) (Ψ := Ψ) (α := α) (h := h) (k := k) (v := v) (σ := σ) (ς := σ.opp) (ω := a) (P := P) (s' := s') hr
    (hW.cont.comp (Complex.continuous_re.comp_continuousOn h2) hre)
    (fun y hy z hz hyz => hW.mono (hre y hy) (hre z hz) (hC.mono hy hz hyz))
    (fun y hy => by
      have := hW.mem _ (hre y hy)
      rw [← hC.real y hy] at this
      exact this)
    (by rw [ha0]; exact tA) hA (hval _ v2)
  obtain ⟨r₂, hr₂, c', c0, hCl⟩ := along_twin (A := B) (Ψ := Ψ) (α := α) (h := h) (k := k) (v := v) (σ := σ) (ς := σ) (ω := c) (P := Q) (s' := t') hr
    c1 c2 c3 tB hB (hval _ v1)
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
  have hs := flanks_signed hk hC'.cht (hAl.small (min_le_left _ _)) (hCl.small (min_le_right _ _))
    (by rw [← tB.fwd.1, ← tA.fwd.1, ho]) (fun F hF => by
      obtain ⟨ρ, h3, h4⟩ := hside F hF
      exact ⟨ρ, h3, fun z hz => (h4 z hz).1⟩) (fun F hF => by
      obtain ⟨ρ, h3, h4⟩ := hside F hF
      refine ⟨ρ, h3, fun y hy => ?_⟩
      have h5 : ((σ.sign * y : ℝ) : ℂ) ∈ base ρ := seg_base (seg_mk ⟨hy.1.le, hy.2⟩)
      exact (h4 _ h5).2 (c4 _ (by rw [sign_sq']; exact ⟨hy.1, hy.2.trans_le (h3.2.trans hr'r)⟩)))
  rw [a0, c0] at hs
  exact N28_2Fin.signed_tr tA.symm tB.symm hs

end IGBlueprint.Lib.N65_3Fin
