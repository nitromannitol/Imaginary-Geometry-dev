import IGBlueprint.Lib.N72_7FinAcnDefs
import IGBlueprint.Lib.N72_7FinAcnMix
import IGBlueprint.Lib.N72_7FinAcnRed
import IGBlueprint.Lib.N72_7FinAcnThn
import IGBlueprint.Lib.N72_7FinAbf
import IGBlueprint.Lib.N24_2FinRest
import IGBlueprint.Lib.N72_5FinTpi
import IGBlueprint.Lib.N72_4FinFbb
import IGBlueprint.Lib.N72_4FinUseCln

/-!
# Node 72.7, `AbsCut`: the assembly

`absCut_of`: `AbsCut` from `CutFam`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T hK0 marginal ae_all used72)
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N72_7Fin.Abf (ph ad ph_diff ph_inj ph_D mu mu_cont ta_lift field_id Near.le_pi cap_le cut_strength marked_strength)

variable {p : ConeProfile} {x : DiskPair} {v : ℝ≥0} {y ρ : ℝ}

/-- The tip in the coordinate of the chord. -/
theorem circ_tip {w : ℝ} (h : Real.sin ((w - y) / 2) ≠ 0) : circ y (tp y w) pole = cpt w := by
  unfold circ
  rw [ite_eq_left rfl]
  refine congrArg pt ?_
  have hs : (Real.sin ((w - y) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
  have e1 : cis ((w - y) / 2) = Real.cos ((w - y) / 2) + Real.sin ((w - y) / 2) * Complex.I := by
    unfold cis; rw [Complex.exp_mul_I]; push_cast; rfl
  have e2 : cis (-((w - y) / 2)) = Real.cos ((w - y) / 2) - Real.sin ((w - y) / 2) * Complex.I := by
    unfold cis; rw [Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have e3 : ((tp y w : ℝ) + Complex.I) / ((tp y w : ℝ) - Complex.I) = cis ((w - y) / 2) / cis (-((w - y) / 2)) := by
    rw [e1, e2]
    unfold tp
    rw [Complex.ofReal_div]
    generalize (Real.cos ((w - y) / 2) : ℂ) = C at *
    generalize (Real.sin ((w - y) / 2) : ℂ) = S at *
    rw [show C / S + Complex.I = (C + S * Complex.I) / S by field_simp, show C / S - Complex.I = (C - S * Complex.I) / S by field_simp, div_div_div_cancel_right₀ hs]
  rw [e3]
  unfold cis
  rw [← Complex.exp_sub, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem tp_meas (y : ℝ) : Measurable (tp y) := by unfold tp; fun_prop

/-- **The word at the time `v`.** -/
theorem word_ok (hl : (x.1.atCut (markedWord p) v).legal) (hB : Beyond p x v y ρ) : Wd p y ρ (x.1.atCut (markedWord p) v) where
  legal := hl
  tot := by
    rw [← N72_2Fin.marked_total p]
    exact (Fintype.sum_equiv (N21_1Pair.cutLabel x.1 (markedWord p) v) _ _ fun i => (N21_1Pair.cutLabel_ρ x.1 (markedWord p) v i).symm).symm
  trn := fun i => by
    obtain ⟨j, rfl⟩ := (N21_1Pair.cutLabel x.1 (markedWord p) v).surjective i
    rw [N21_1Pair.cutLabel_turns]
    have h := N72_3Fin.all_offset (p := p) j
    unfold CircleWord.offset at h
    exact_mod_cast (mul_eq_zero.1 h).resolve_left Real.two_pi_pos.ne'
  lo := fun i => by
    obtain ⟨j, rfl⟩ := (N21_1Pair.cutLabel x.1 (markedWord p) v).surjective i
    rw [N21_1Pair.cutLabel_v]; exact (hB.1 j).1
  hi := fun i => by
    obtain ⟨j, rfl⟩ := (N21_1Pair.cutLabel x.1 (markedWord p) v).surjective i
    rw [N21_1Pair.cutLabel_v]; exact (hB.1 j).2
  gap := (hB.1 (N72_3Fin.i0 p)).1.trans (hB.1 (N72_3Fin.i0 p)).2
  tip := hB.2

/-- The words at all times are legal. -/
theorem cut_legal (hp : Fit p) : ∀ᵐ x ∂markedLaw p, ∀ v, (x.1.atCut (markedWord p) v).legal := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls (N72_2Fin.marked_legal hp.1 (N72_3Fin.low hp))
  have h1 : ∀ᵐ r ∂N72_3Fin.rad p, ∀ v, (r.atCut (markedWord p) v).legal :=
    (N35_2Fin.ae_good (hK0 hp) hε hcl).mono fun r h v => N24_2Fin.legal_of_cls hε (h.1.cut v)
  exact ae_of_ae_map measurable_fst.aemeasurable (by rw [marginal hp]; exact h1)

/-- The two added functions differ by a constant. -/
theorem ad_const (h0 : 0 < ρ) (hπ : ρ ≤ π) (n m : ℤ) : ∃ c : ℝ, ∀ h : DiskField,
    pullAdd cap (ph y ρ) (ad p y ρ n m) h = shift (pullAdd cap (ph y ρ) (ad p y ρ 0 0) h) c := by
  have hsH : points cap ⊆ H := cap_le
  have d1 : DifferentiableOn ℂ (ph y ρ) (points cap) := ph_diff.mono hsH
  have d2 : InjOn (ph y ρ) (points cap) := (ph_inj h0 hπ).mono hsH
  have d3 : MapsTo (ph y ρ) (points cap) (points dWin) := fun z hz => by rw [N46_1Noise.dpts]; exact ph_D h0 (hsH hz)
  have cmu : ContinuousOn mu (points cap) := mu_cont.mono fun z hz => le_of_lt (show 0 < z.im from hsH hz)
  have d4 : ContinuousOn (ad p y ρ 0 0) (points cap) :=
    ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cmu)))).add
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cmu)))).sub (continuousOn_const.mul ((ta_lift h0).1.mono hsH))
  refine ⟨-p.circular.strength p.K * (2 * π * n) - chi (dual p.K) * (2 * π * m), fun h => ?_⟩
  rw [← N28_2P3.pullAdd_const d1 d2 d3 d4]
  refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => ?_) _
  unfold ad; push_cast; ring

/-- **For one time and one point.** -/
theorem cut_one (hp : Fit p) {y ρ : ℝ} {W : ℕ → CircleWord → Word} {Φ : ℕ → CircleWord × DiskField → HField} {V : ℕ → Set CircleWord}
    (hM : Maps p y ρ W Φ V) (hS : Serve p y ρ W Φ V) {Q : Set ((Word × ℝ) × HField)} (hQ : Wide p.K Q)
    (hf : ∀ (w : Word) (τ : ℝ), w.legal → Clean p w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q) (v : ℝ≥0) :
    ∀ᵐ x ∂markedLaw p, Wd p y ρ (x.1.atCut (markedWord p) v) → ∀ s, Live (x.1.rest v) (x.1.W v) y ρ s →
      ∃ (w : Word) (g : HField), w.legal ∧ Clean p w ρ (tp y (x.1.W v)) ∧ ((w, tp y (x.1.W v)), g) ∈ Q ∧
        Serves p y ρ (x.1.atCut (markedWord p) v) (x.1.rest v, x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2) s w g := by
  have hK := hK0 hp
  have hP := N72_4Fin.prob_marked hp
  have hnd : Nonempty DiskPair := ⟨(default, 0)⟩
  have hspec := N35_2Fin.diskK_spec p.K (-p.b) p.C hK
  obtain ⟨M, h⟩ := N35_2Fin.exists_data hspec (N72_3Fin.marked_ordered hp.1) ((ae_all used72 hp).mono fun r h => h.1.life)
  have hg := h.given _ (N21_2Fin.recordStop_const v)
  rw [marked_strength] at hg
  have hg' : Given (markedLaw p) (fun x : DiskPair => x.1.record (markedWord p) v)
      (fun x => (x.1.rest v, x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2)) (fun z => diskK p.K (-p.b) p.C z.2.2) := hg
  have hβ : Measurable fun z : ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord => z.2.2 := measurable_snd.snd
  have a1 := hS _ _ (markedLaw p) _ _ (fun z : ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord => z.2.2) hP hβ hg'
  have a2 : ∀ n, ∀ᵐ x ∂markedLaw p, x.1.atCut (markedWord p) v ∈ V n →
      ((W n (x.1.atCut (markedWord p) v), tp y (x.1.W v)), Φ n (x.1.atCut (markedWord p) v, x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2)) ∈ Q := by
    intro n
    have ma : Measurable fun z : ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord => (W n z.2.2, tp y z.2.2.w) :=
      ((hM.mW n).comp hβ).prodMk ((tp_meas y).comp (RMk.measurable_cw.comp hβ))
    have mφ : Measurable fun q : (ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord) × DiskPair => Φ n (q.1.2.2, q.2.2) :=
      (hM.mΦ n).comp ((hβ.comp measurable_fst).prodMk measurable_snd.snd)
    have mD : MeasurableSet {z : ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord | z.2.2 ∈ V n} := hβ (hM.mV n)
    refine mix_full hg' ma mφ (N40_1Fin.fk p.K Prod.fst measurable_fst) mD (hQ _ inferInstance ?_) (fun z hz => hf _ _ (hM.legal n _ hz) (hM.clean n _ hz))
      fun z hz => hM.dom n _ hz
    refine (ae_map_iff ma.aemeasurable (measurable_fst N72_4Fin.Use.measurable_legal)).2 ?_
    filter_upwards [ae_restrict_mem mD] with z hz
    exact hM.legal n _ hz
  filter_upwards [a1, ae_all_iff.2 a2] with x b1 b2 hW s hs
  obtain ⟨n, c1, c2⟩ := b1 hW s hs
  exact ⟨_, _, hM.legal n _ c1, hM.clean n _ c1, b2 n c1, c2⟩

/-- **`AbsCut` from the open step.** -/
theorem absCut_of (h : CutFam) : AbsCut := by
  intro p hp hc ρ h0 h1 Q hQ hf
  have h0' : (0:ℝ) < ρ := by exact_mod_cast h0
  have h1' : (ρ:ℝ) < 1 := by exact_mod_cast h1
  have hQ' : Wide p.K (Q ∩ Thn p ρ) := fun μ hμ hl => (hQ μ hμ hl).inter (wide_thn p h0' h1' μ hμ hl)
  have hf' : ∀ (w : Word) (τ : ℝ), w.legal → Clean p w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q ∩ Thn p ρ := fun w τ hw hC =>
    (hf w τ hw hC).and (thn_full hp hc h0' h1' hC)
  have key : ∀ᵐ x ∂markedLaw p, ∀ (v : ℚ≥0) (y : ℚ), Wd p y ρ (x.1.atCut (markedWord p) v) → ∀ s, Live (x.1.rest v) (x.1.W v) y ρ s →
      ∃ (w : Word) (g : HField), w.legal ∧ Clean p w ρ (tp y (x.1.W v)) ∧ ((w, tp y (x.1.W v)), g) ∈ Q ∩ Thn p ρ ∧
        Serves p y ρ (x.1.atCut (markedWord p) v) (x.1.rest v, x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2) s w g := by
    rw [ae_all_iff]; intro v; rw [ae_all_iff]; intro y
    obtain ⟨W, Φ, V, hM, hS⟩ := h p hp hc y ρ h0 h1
    exact cut_one hp hM hS hQ' hf' v
  have hw := ae_of_ae_map measurable_fst.aemeasurable (by rw [marginal hp]; exact ae_all used72 hp : ∀ᵐ r ∂(markedLaw p).map Prod.fst, N72_3Fin.Sol p r ∧ N72_3Fin.Sound p r)
  filter_upwards [key, cut_legal hp, hw] with x b1 b2 b3 v y f s _ hN hB hA
  have hW := word_ok (b2 v) hB
  obtain ⟨w, g, c1, c2, ⟨c3, c4⟩, ⟨σ, hσ, c5⟩, c, c6⟩ := b1 v y hW s hA
  have hsin : Real.sin ((x.1.W v - y) / 2) ≠ 0 := by
    have g1 : x.1.W v < y - ρ := hW.gap
    have g2 := hB.2
    exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
  refine ⟨w, tp y (x.1.W v), g, c1, c2, c3, ⟨circ_tip hsin, σ, hσ, c5⟩, fun a ha hb => reads_of h0' h1' c2.1 ?_⟩
  obtain ⟨n, m, e⟩ := field_id (hK0 hp) b3.2.gen hN (Near.le_pi hN) ha
  obtain ⟨c', e'⟩ := ad_const (p := p) (y := y) h0' (Near.le_pi hN) n m
  rw [e'] at e
  have h5 : rd (dual p.K) ρ (tp y (x.1.W v)) (centeredOut (dual p.K) g) = shift (restrictField cap (passageField p x f a)) (c - c') := by
    rw [e]
    refine c6.trans (N25_2.fld_ext fun φ => ?_)
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring
  exact (lim_unique (lim_bv hb) c4 h5).symm

end IGBlueprint.Lib.N72_7Fin.Acn
