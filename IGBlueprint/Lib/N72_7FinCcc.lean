import IGBlueprint.Lib.N72_7FinCccCut

/-!
# Node 72.7: `CcpCut`

`ccpCut`: at the critical weight the path from a rational time `v` to the collision is the whole chord of a legal word, and in the coordinate of the corner the passage field is the
outward field of this chord. `cut_v` gives this for the path up to the time `T - v`, up to a constant in the field and with an initial part of the chord. The chord is at its target only at its
end, so the initial part is the whole chord (`whole_of`); the limit at the bank below the last mark fixes the constant (`clim_unique`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T hK0 i0 i1 Good marginal used72)
open IGBlueprint.Lib.N72_5Fin (passageField)

namespace Ccc

open IGBlueprint.Lib.N72_7Fin.Ccf (phc adc xi xi_cont up_ne phc_diff phc_inj phc_D twc_lift St)

variable {p : ConeProfile} {x : DiskPair} {v : ℝ≥0} {ρ h : ℝ}

/-- The word at the time `v`. -/
theorem word_cor (hs : St p x.1) (hl : (x.1.atCut (markedWord p) v).legal) (hA : ArcAt p x v ρ) : CWd p (corA p x v) ρ (x.1.atCut (markedWord p) v) where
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
    rw [N21_1Pair.cutLabel_v]; exact (hs.range j v).1
  mark := fun i => by
    obtain ⟨j, rfl⟩ := (N21_1Pair.cutLabel x.1 (markedWord p) v).surjective i
    rw [N21_1Pair.cutLabel_v]; exact hA.mark j
  gap := hA.low
  tip := hA.top

/-- The height of the arc below the last mark. -/
theorem hgt_cor (hp : Fit p) (hc : p.c = crit p.K) (hs : St p x.1) (hv : v < T p x.1) (hl : (x.1.atCut (markedWord p) v).legal) (hA : ArcAt p x v ρ)
    (hh : ArcHeight p (corF p x v ρ) h) : h = beta p + lam p.K * cS (corA p x v) (x.1.atCut (markedWord p) v) := by
  have hpos := hA.pos
  have hlow := hA.low
  have htop := hA.top
  have h1 := (Ccf.cond_of hp hc hs hv hl.1 hA hh).2.2.2.1
  have e : Ccf.lst p (x.1.atCut (markedWord p) v) = corA p x v := Ccf.lst_cut p x.1 v
  rw [e] at h1
  have h2 := h1 (corA p x v - ρ / 2) ⟨by linarith, by linarith⟩
  have hi : ∀ i : (markedWord p).Idx, x.1.V i.val v ≠ corA p x v - ρ / 2 ∧ (x.1.V i.val v ≤ corA p x v - ρ / 2 ↔ x.1.V i.val v ≠ corA p x v) := fun i => by
    rcases hA.mark i with h3 | h3
    · rw [h3]; exact ⟨by linarith, fun h => by linarith, fun h => absurd rfl h⟩
    · exact ⟨by linarith, fun h => by linarith, fun _ => by linarith⟩
  rw [Ccf.bval_eq, Ccf.val_split hp hs ⟨by linarith, by linarith⟩ fun i => (hi i).1] at h2
  rw [← h2]
  congr 2
  unfold cS
  refine Fintype.sum_equiv (N21_1Pair.cutLabel x.1 (markedWord p) v) _ _ fun i => ?_
  rw [N21_1Pair.cutLabel_ρ, N21_1Pair.cutLabel_v]
  by_cases h3 : x.1.V i.val v = corA p x v
  · rw [ite_eq_right fun h => (hi i).2.1 h h3, ite_eq_left h3]
  · rw [ite_eq_left ((hi i).2.2 h3), ite_eq_right h3]

/-- **The passage field near the corner.** (From the proof of `ccpField`.) -/
theorem pas_cor (hp : Fit p) (hs : St p x.1) (hv : v < T p x.1) (hA : ArcAt p x v ρ) {a : ℂ → ℝ} (ha : FlatArg (corF p x v ρ) a) :
    restrictField capWin (passageField p x (corF p x v ρ) a) =
      pullAdd capWin (phc (corA p x v) ρ) (adc p (corA p x v) ρ) (-(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2)) := by
  have hπ : ρ ≤ π := by linarith [hA.one, Real.pi_gt_three]
  have hlo : x.1.V (i0 p) v < corA p x v - ρ := (hA.mark (i0 p)).resolve_left (hs.apart hv).ne
  rw [Ccf.field_cor (hK0 hp) hA.pos hπ hs.snd.gen (Ccf.flat_eq hA.pos hs.snd.gen (fun s hs' => by
    obtain ⟨b, hb, e, -⟩ := hs.arc_order hv (ξ := s) ⟨hlo.trans hs'.1, hs'.2⟩
    exact ⟨b, hb.1, e⟩) ha)]
  have hH : points hWin = H := rfl
  have cx : ContinuousOn (xi (corA p x v) ρ) H := xi_cont.mono up_ne
  refine N53_3Fin.Rd.restr (fun z hz => cw_H hz) (by rw [hH]; exact phc_diff) (by rw [hH]; exact phc_inj hA.pos hπ)
    (by rw [hH, N46_1Noise.dpts]; exact fun z hz => phc_D hA.pos hz) ?_
  rw [hH]
  exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cx))).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cx))).sub (continuousOn_const.mul (twc_lift hA.pos).1)

/-- **One path, no probability.** -/
theorem cut_det (hp : Fit p) (h0 : 0 < ρ) (h1 : ρ < 1) {Q : Set ((Word × ℝ) × HField)} (hs : St p x.1) (hv : v < T p x.1) (hA : ArcAt p x v ρ)
    (ht : (x.1.rest v).tip (T p x.1 - v) = cis (corA p x v))
    (hg : Got p h ρ (Q ∩ (CThn p h ρ ∩ Ccc.End p.K)) (x.1.atCut (markedWord p) v) (x.1.rest v, x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2) (corA p x v) (T p x.1 - v))
    (hF : ∀ a, FlatArg (corF p x v ρ) a → restrictField capWin (passageField p x (corF p x v ρ) a) ∈ CLim h) :
    ∃ (w : Word) (τ : ℝ) (g : HField), w.legal ∧ CorClean p h w ρ τ ∧ ((w, τ), g) ∈ Q ∧ Whole p x v τ w g ∧
        ∀ a, FlatArg (corF p x v ρ) a → CorReads (dual p.K) ρ τ (restrictField capWin (passageField p x (corF p x v ρ) a)) g := by
  obtain ⟨w, g, c1, c2, ⟨c3, c4, c5⟩, c6, c7, ⟨σ, hσ, c8⟩, c, c9⟩ := hg
  have hWh : N47_2Fin.Whole (x.1.rest v) := N61_2Fin.whole_rest ⟨hs.snd.life, hs.snd.valid, hs.snd.zero, hs.snd.cont⟩ hs.snd.gen v
  have hsin : Real.sin ((x.1.W v - corA p x v) / 2) ≠ 0 := by
    have g1 := hA.low
    have g2 := hA.top
    exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
  refine ⟨w, Acn.tp (corA p x v) (x.1.W v), g, c1, c2, c3, ⟨Acn.circ_tip hsin, whole_of hWh c7 c5 hσ c8 ht⟩, fun a ha => corReads_of h0 h1 c6 ?_⟩
  have g3 := hF a ha
  rw [pas_cor hp hs hv hA ha] at g3 ⊢
  have c4' : rcw (dual p.K) ρ (Acn.tp (corA p x v) (x.1.W v)) (centeredOut (dual p.K) g) ∈ CLim h := c4
  have c10 : c = 0 := clim_unique g3 (c9 ▸ c4')
  refine Eq.trans ?_ c9.symm
  rw [c10]
  exact N25_2.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring

end Ccc

open Ccc in
/-- **The cut.** -/
theorem ccpCut : CcpCut := by
  intro p hp hc h ρ r0 r1 Q hQ hf
  have h0 : (0 : ℝ) < ρ := by exact_mod_cast r0
  have h1 : (ρ : ℝ) < 1 := by exact_mod_cast r1
  have hQ' : Wide p.K (Q ∩ (CThn p h ρ ∩ Ccc.End p.K)) := fun μ hμ hl =>
    (hQ μ hμ hl).inter ((wide_cthn p h h0 h1 μ hμ hl).inter (end_meas p.K).nullMeasurableSet)
  have hf' : ∀ (w : Word) (τ : ℝ), w.legal → CorClean p h w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q ∩ (CThn p h ρ ∩ Ccc.End p.K) := fun w τ hw hC =>
    (hf w τ hw hC).and ((chord_lim h0 h1 hC).and (end_full hp.1.1 hw))
  have key := ae_all_iff.2 fun v : ℚ≥0 => cut_v hp hc h0 h1 hQ' hf' v
  have hcor := ccpField p hp hc h {G | restrictField capWin G ∈ CLim h} (corner_lim _ h)
  have hw := ae_of_ae_map measurable_fst.aemeasurable (by
    rw [marginal hp]; exact (Ccf.ae_st hp).and ((N72_3Fin.ae_good used72 hp).and (Ccg.last_land hp hc)) :
      ∀ᵐ r ∂(markedLaw p).map Prod.fst, Ccf.St p r ∧ (r.fullFusion (markedWord p) (T p r) → Good p r) ∧ (r.fullFusion (markedWord p) (T p r) →
        ∀ v₀ < T p r, ∃ q, v₀ < q ∧ q < T p r ∧ N23_1Fin.coverStep r.W q (T p r) (r.W (T p r)) = ((r.V (lst p) q : ℝ) : ℂ)))
  filter_upwards [key, hcor, hw, Acn.cut_legal hp] with x k1 k2 k3 k4 hfull v hv hA hk hh
  obtain ⟨hs, hG, hla⟩ := k3
  obtain ⟨l1, l2, l3⟩ := live_cor (hG hfull) hv hA hk (hla hfull)
  refine cut_det hp h0 h1 hs hv hA l3 (k1 v (corA p x v) (Ccf.lst_cut p x.1 v).symm (word_cor hs (k4 v) hA) (hgt_cor hp hc hs hv (k4 v) hA hh) _ l1 l2) fun a ha => ?_
  obtain ⟨G, g1, g2⟩ := k2 v ρ a hv hA ha hh
  exact g2 ▸ g1

end IGBlueprint.Lib.N72_7Fin
