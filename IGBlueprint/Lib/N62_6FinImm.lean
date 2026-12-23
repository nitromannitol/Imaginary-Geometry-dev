import IGBlueprint.Lib.N62_6FinGen
import IGBlueprint.Lib.N63_6FinItr
import IGBlueprint.Lib.N62_8FinDetMrk
import IGBlueprint.Lib.N6_2Germ

/-!
# Node 62.6: a line returns to the real line at once after a landing

`stage_lin`: the path of a stage which runs to infinity, in the clock of its canonical representative.
`ae_right`: almost surely, right after a landing at an interval of weight below `avoid k` the visits of this side accumulate (6.2 for the restarted stage).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg LandingMap)
open IGBlueprint.Lib.N5_3Fin (Good contacts contact_order)
open IGBlueprint.Lib.N3_2 (heightOf)

variable {w : Word} {a : Stage}

theorem proper_of (h : Reg w a) (hl : a.life = ⊤) : IsProperCurve a.η :=
  ⟨h.cont, fun x y hxy => h.inj (by rw [mem_ofPred_eq, hl]; exact le_top) (by rw [mem_ofPred_eq, hl]; exact le_top) hxy,
    fun t => h.gen.2.1 t (by rw [hl]; exact le_top), N27_4Fin.gen_far h.gen hl⟩

theorem eta_zero (h : Reg w a) : a.η 0 = 0 := by
  exact h.gen.1.1

/-- **The path in its clock.** -/
theorem stage_lin (h : Reg w a) (hl : a.life = ⊤) : ∃ τ, Lin a.path a.η τ ∧ τ 0 = 0 := by
  obtain ⟨τ, H⟩ := exists_lin (proper_of h hl) (by rw [eta_zero h]; rfl)
  refine ⟨τ, by rw [N5_2.path_eq_completedTrace hl]; exact H, ?_⟩
  obtain ⟨u, hu, hu0⟩ := H.surj 0
  have h1 : u = 0 := le_antisymm ((H.mono.le_iff_le hu ⟨le_rfl, one_pos⟩).1 (hu0 ▸ zero_le)) hu.1
  rw [← h1]; exact hu0

theorem stage_good (h : Reg w a) (hl : a.life = ⊤) : Good a.path := by
  obtain ⟨τ, H, h0⟩ := stage_lin h hl
  refine ⟨H.simple, ?_, H.last, ?_⟩
  · show a.path.run 0 = _
    rw [H.run 0 ⟨le_rfl, one_pos⟩, h0, eta_zero h]
  · rintro _ ⟨r, hr, rfl⟩
    rcases hr.2.lt_or_eq with h1 | rfl
    · rw [H.run r ⟨hr.1, h1⟩]; exact N4_5.pt_mem_closure_half ((proper_of h hl).2.2.1 _)
    · rw [H.last]; exact N5_2Fin.ray_closure_half .right (N5_2Fin.pole_closure .right)

/-- Returns at once to the open half-line of the side `σ`. -/
def Ret (σ : Side) : Set Curve := {c | ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0:ℝ) (min 1 ε), c.run t ∈ σ.physicalRay}

theorem measurableSet_ret (σ : Side) : MeasurableSet (Ret σ) := N6_2Parts.measurableSet_event σ CurveRepMeasurable.measurable_rep

/-- What is asked of the restarted samples. -/
def RetSet (k : ℝ) : Set (Word × (Curve × HField)) := {p | ∀ σ, p.1.cum σ 0 < avoid k → p.2.1 ∈ Ret σ}

theorem measurableSet_retSet (k : ℝ) : MeasurableSet (RetSet k) := by
  have e : RetSet k = ⋂ σ : Side, ({p | p.1.cum σ 0 < avoid k}ᶜ ∪ {p | p.2.1 ∈ Ret σ}) := by
    ext p; simp only [RetSet, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  refine MeasurableSet.iInter fun σ => ?_
  have h1 : Measurable fun p : Word × (Curve × HField) => p.1.cum σ 0 :=
    (N42_1WordReads.measurable_cum σ).comp (measurable_const.prodMk measurable_fst)
  exact (measurableSet_lt h1 measurable_const).compl.union ((measurable_fst.comp measurable_snd) (measurableSet_ret σ))

theorem ae_retSet {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) : ∀ᵐ x ∂paired k w, (w, x) ∈ RetSet k := by
  have h1 : ∀ σ : Side, ∀ᵐ x ∂paired k w, w.cum σ 0 < avoid k → x.1 ∈ Ret σ := fun σ => by
    by_cases h : w.cum σ 0 < avoid k
    · have h2 := N6_2Germ.n6_2_full k w σ ⟨hk.1, hk.2.le⟩ hw h
      rw [← N15_6.paired_fst hk.1 hw.1] at h2
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with x hx _ using hx
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [h1 .left, h1 .right] with x h2 h3 σ hσ
  cases σ
  · exact h2 hσ
  · exact h3 hσ

/-- **The visits after a landing**, for one stage. -/
theorem right_of_rest {k : ℝ} {g : HField} {σ : Side} (hw : w.ordered) (h : Reg w a) (hl : a.life = ⊤)
    (hr : ∀ e v t, a.landingEnd w e v t → ∃ b, N63_6Fin.Rest k (RetSet k) w a g t b) {s y : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hsy : a.path.run s = realPt y)
    (hy : 0 < σ.sign * y) (hm : y ∉ w.marks) (hc : w.cum σ |y| < avoid k) (h1 : ∃ s' < s, ∀ r ∈ Ioo s' s, ∀ z : ℝ, a.path.run r ≠ realPt z) :
    Right σ a.path s := by
  obtain ⟨τ, H, h0⟩ := stage_lin h hl
  have hG := stage_good h hl
  have hs' : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le, hs.2⟩
  set t := τ s with ht
  have ht0 : 0 < t := h0 ▸ H.mono ⟨le_rfl, one_pos⟩ hs' hs.1
  have hty : a.η t = y := OnePoint.coe_injective ((H.run s hs').symm.trans hsy)
  have ofη : ∀ {u : ℝ≥0}, u < t → ∃ r ∈ Ico 0 s, τ r = u := fun {u} hu => by
    obtain ⟨r, hr, rfl⟩ := H.surj u
    exact ⟨r, ⟨hr.1, (H.mono.lt_iff_lt hr hs').1 hu⟩, rfl⟩
  have hcs : s ∈ contacts σ a.path := ⟨⟨hs.1.le, hs.2.le⟩, by show a.path.run s ∈ N5_3Fin.shore σ; rw [hsy]; exact subset_closure ⟨y, hy, rfl⟩⟩
  have hrec : NewRecord a σ t := by
    refine ⟨by rw [hty]; simp, by rw [hty]; simpa [Side.ray] using hy, fun u hu him => ?_⟩
    rw [hty, Complex.ofReal_re]
    obtain ⟨r, hr, rfl⟩ := ofη hu
    have hr1 : r ∈ Ico (0:ℝ) 1 := ⟨hr.1, hr.2.trans hs.2⟩
    rcases le_or_gt (σ.sign * (a.η (τ r)).re) 0 with h2 | h2
    · exact h2.trans_lt hy
    · have e1 : a.path.run r = realPt (a.η (τ r)).re := by
        rw [H.run r hr1]; exact congrArg pt (Complex.ext rfl (by simp [him]))
      have h3 : r ∈ contacts σ a.path := ⟨⟨hr1.1, hr1.2.le⟩, by show a.path.run r ∈ N5_3Fin.shore σ; rw [e1]; exact subset_closure ⟨_, h2, rfl⟩⟩
      have h4 := contact_order hG h3 hcs hr.2
      simp only [Function.comp_apply, e1, hsy] at h4
      by_contra h5
      push Not at h5
      have h6 : |y| ≤ |(a.η (τ r)).re| := by
        rw [← one_mul |y|, ← one_mul |(a.η (τ r)).re|, ← show |σ.sign| = 1 by cases σ <;> simp [Side.sign], ← abs_mul, ← abs_mul, abs_of_pos hy, abs_of_pos h2]; exact h5
      rcases h6.lt_or_eq with h7 | h7
      · exact absurd (N5_3Fin.height_abs h7) (not_lt.2 h4.le)
      · rw [N3_2.height_real, N3_2.height_real, ← sq_abs y, h7, sq_abs] at h4; exact lt_irrefl _ h4
  have hland : a.landingEnd w σ (w.cum σ |y|) t := by
    refine ⟨by rw [hl]; exact ENNReal.coe_lt_top, hrec, by rwa [hty, Complex.ofReal_re], by rw [hty, Complex.ofReal_re], ?_⟩
    obtain ⟨s₁, hs₁, h2⟩ := h1
    have hm0 : max s₁ 0 ∈ Ico (0:ℝ) 1 := ⟨le_max_right _ _, max_lt (hs₁.trans hs.2) one_pos⟩
    refine ⟨τ (max s₁ 0), H.mono hm0 hs' (max_lt hs₁ hs.1), fun r hr hr0 => ?_⟩
    obtain ⟨q, hq, rfl⟩ := H.surj r
    refine h2 q ⟨(le_max_left _ _).trans_lt ((H.mono.lt_iff_lt hm0 hq).1 hr.1), (H.mono.lt_iff_lt hq hs').1 hr.2⟩ (a.η (τ q)).re ?_
    rw [H.run q hq]; exact congrArg pt (Complex.ext rfl (by simp [hr0]))
  obtain ⟨b, R⟩ := hr _ _ _ hland
  obtain ⟨⟨hv, -⟩, -, -⟩ := N62_8Fin.landing_facts hw h.gen h.fr.1 h.zero h.tr hland
  have hret : b.path ∈ Ret σ := R.mem σ (hv.symm ▸ hc)
  obtain ⟨τ', H', h0'⟩ := stage_lin R.reg R.life
  have L : LandingMap σ.opp (zipMap a t) (zipArg a t) a.η t |(a.η t).re| :=
    N27_4Fin.landing_map h ht0 (by rw [hl]; exact le_top) (by rwa [show σ.opp.opp = σ by cases σ <;> rfl])
  intro ε hε
  -- the time until `s + ε`
  obtain ⟨s₂, hs₂⟩ := exists_between (lt_min hs.2 (show s < s+ε by linarith))
  have hs₂1 : s₂ ∈ Ico (0:ℝ) 1 := ⟨hs.1.le.trans hs₂.1.le, hs₂.2.trans_le (min_le_left _ _)⟩
  have h2 : t < τ s₂ := H.mono hs' hs₂1 hs₂.1
  obtain ⟨u₀, hu₀, hu₀e⟩ := H'.surj (τ s₂ - t)
  have hu₀0 : 0 < u₀ := by
    refine lt_of_le_of_ne hu₀.1 fun e => ?_
    rw [← e, h0'] at hu₀e
    exact (tsub_pos_of_lt h2).ne hu₀e
  obtain ⟨t₁, ht₁, z, hz, hzr⟩ := hret u₀ hu₀0
  have ht₁1 : t₁ ∈ Ico (0:ℝ) 1 := ⟨ht₁.1.le, ht₁.2.trans_le (min_le_left _ _)⟩
  have e1 : b.η (τ' t₁) = z := OnePoint.coe_injective ((H'.run t₁ ht₁1).symm.trans hzr.symm)
  have h3 : 0 < τ' t₁ := h0' ▸ H'.mono ⟨le_rfl, one_pos⟩ ht₁1 ht₁.1
  have h4 : t + τ' t₁ < τ s₂ := by
    have := H'.mono ht₁1 hu₀ (ht₁.2.trans_le (min_le_right _ _))
    rw [hu₀e] at this
    exact lt_tsub_iff_left.1 this
  have e2 := R.tip (τ' t₁)
  rw [e1] at e2
  have hz' : 0 < σ.sign * z := hz
  have e3 : z = -(σ.opp.sign * (σ.sign * z)) := by cases σ <;> simp [Side.sign, Side.opp]
  obtain ⟨s₃, hs₃, h5⟩ := H.surj (t + τ' t₁)
  have h6 : s₃ < s₂ := (H.mono.lt_iff_lt hs₃ hs₂1).1 (h5.symm ▸ h4)
  have h7 : s < s₃ := (H.mono.lt_iff_lt hs' hs₃).1 (h5.symm ▸ lt_add_of_pos_right _ h3)
  refine ⟨s₃, ⟨h7, h6.trans (hs₂.2.trans_le (min_le_right _ _))⟩, ⟨hs₃.1, hs₃.2.le⟩, ?_⟩
  rcases L.bank _ hz' with h8 | ⟨v, hv, h8⟩
  · rw [← e3, e2] at h8
    obtain ⟨q, hq, h9⟩ := h8
    have := (proper_of h hl).2.1 h9
    exact absurd (this ▸ hq.2) (not_le.2 (lt_add_of_pos_right _ h3))
  · rw [← e3, e2] at h8
    show a.path.run s₃ ∈ N5_3Fin.shore σ
    rw [H.run s₃ hs₃, h5, h8]
    have hv0 : 0 < v := lt_of_lt_of_le (by rw [hty, Complex.ofReal_re]; exact abs_pos.2 fun e => by simp [e] at hy) hv
    exact subset_closure ⟨_, show 0 < σ.sign * (-(σ.opp.sign * v)) by cases σ <;> simp [Side.sign, Side.opp, hv0], rfl⟩

/-- **The visits after a landing accumulate**, almost surely. -/
theorem ae_right {k : ℝ} (hk : flowing k) (hw : w.legal) :
    ∀ᵐ x ∂paired k w, Good x.1 ∧ ∀ (σ : Side) (s y : ℝ), s ∈ Ioo (0:ℝ) 1 → x.1.run s = realPt y → 0 < σ.sign * y → y ∉ w.marks →
      w.cum σ |y| < avoid k → (∃ s' < s, ∀ r ∈ Ioo s' s, ∀ z : ℝ, x.1.run r ≠ realPt z) → Right σ x.1 s := by
  obtain ⟨U, -, h1, h2⟩ := N63_6Fin.exists_samples hk (measurableSet_retSet k) fun w hw => ae_retSet hk hw
  filter_upwards [h1 w hw 1 one_pos] with x hx
  obtain ⟨a, hx1, G⟩ := h2 _ hx
  have e : x.1 = a.path := hx1
  rw [e]
  exact ⟨stage_good G.reg G.life, fun σ s y h3 h4 h5 h6 h7 h8 => right_of_rest hw.1 G.reg G.life G.rest h3 h4 h5 h6 h7 h8⟩

end IGBlueprint.Lib.N62_6Fin
